"""Offline Lean 4 kernel checker for Finite-Volume CHT conservation, TPFA baffles & IEEE-754 Higham rounding.

Clean-room MIT implementation distilled from Apache-2.0 `formal-papers`
(`PaperLib/NumericalAnalysis/FiniteVolume/{WeakConservation,SystemWeakConservation}.lean`,
`PaperLib/NumericalAnalysis/FiniteVolume/TPFA/MeshCalculus.lean`,
`PaperLib/NumericalAnalysis/FloatingPoint/{Binary64,HighamGamma}.lean`, and
`PaperLib/Meta/Linter/ForbidAxioms.lean`).

Provides:
1. Bit-exact IEEE-754 `binary64` dyadic decoding (`decode_binary64_exact`) via `struct.pack('>d')`
   covering normal, subnormal, and signed-zero values without string/Decimal rounding drift.
2. Constructive Finite-Volume discrete Gauss / divergence conservation certificates
   (`compile_fv_conservation_and_higham_certificate`) paired with universal Higham
   `gamma_n = n / (2^53 - n)` floating-point summation rounding soundness.
3. Conjugate Heat Transfer (CHT) Two-Point Flux Approximation (TPFA) solid-TIM-fluid baffle
   harmonic resistance, flux reciprocity, and 2nd-law Fourier monotonicity certificates
   (`compile_cht_tpfa_baffle_certificate`).
4. Two-mesh Roache GCI discretization spread and thermal/pressure ceiling certificates
   (`compile_two_mesh_gci_ceiling_certificate`) aligned with `openreynolds.toolbox.verify` (`r >= 1.1`).
5. Air-gapped `lean` kernel execution + `#print axioms` verification emitting zero-float
   `deslopx.evidence.receipt/v1` and `openreynoldsx.fv-lean4-witness/v1` artifacts.
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory
import time
from typing import Any
import unicodedata

from .lean4_certs import (
    load_orx_fv_kernel_prelude,
    orx_fv_kernel_prelude_sha256,
)

DESLOPX_EVIDENCE_RECEIPT_SCHEMA: str = "deslopx.evidence.receipt/v1"
ORX_FV_WITNESS_SCHEMA: str = "openreynoldsx.fv-lean4-witness/v1"
ORX_FV_CHECKER_PRODUCER: str = "openreynoldsx.formal.lean4_fv_cht_checker/v1"
ORX_FV_CHECKER_METHOD: str = "lean4-init-fv-gauss-higham-tpfa-gci/v1"
DEFAULT_ORX_CLAIM_CEILING: str = "formal_fv_cht_conservation_verified_not_hardware_qualified"

# IEEE-754 binary64 unit roundoff u = 2^-53 => 1/u = 2^53 = 9007199254740992
BINARY64_INV_UNIT_ROUNDOFF: int = 1 << 53

ALLOWED_ORX_LEAN4_AXIOMS: frozenset[str] = frozenset(
    {
        "propext",
        "Classical.choice",
        "Quot.sound",
    }
)

_BANNED_SOURCE_WORDS: frozenset[str] = frozenset(
    {
        "axiom",
        "sorry",
        "admit",
        "native_decide",
        "unsafe",
        "implemented_by",
        "extern",
        "partial",
        "sorryAx",
        "ofReduceBool",
        "trustCompiler",
    }
)

_BANNED_AXIOM_IDS: frozenset[str] = frozenset(
    {
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.trustCompiler",
    }
)

_LEAN_NO_AX_RE: re.Pattern[str] = re.compile(
    r"^'([^']+)'\s+does not depend on any axioms\s*\Z"
)
_LEAN_AX_LIST_RE: re.Pattern[str] = re.compile(
    r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\s*\Z"
)
_LEAN_WORD_RE: re.Pattern[str] = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_NON_IDENT_RE: re.Pattern[str] = re.compile(r"[^A-Za-z0-9_]")
_HEX64_RE: re.Pattern[str] = re.compile(r"^[0-9a-f]{64}\Z")


class OrxFvCertError(ValueError):
    """Raised when a Finite-Volume, Higham binary64, TPFA baffle, or GCI certificate is invalid."""


def _zero_float_json(payload: Any) -> str:
    def _reject_float_value(item: Any) -> None:
        if isinstance(item, float):
            raise OrxFvCertError(f"Floating-point value {item!r} forbidden in canonical receipt JSON")
        if isinstance(item, Mapping):
            for key_str, sub_val in item.items():
                if not isinstance(key_str, str):
                    raise OrxFvCertError("JSON mapping keys must be strings")
                _reject_float_value(sub_val)
        elif isinstance(item, (list, tuple)):
            for elem in item:
                _reject_float_value(elem)

    _reject_float_value(payload)
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False)


def _sha256_zero_float_json(payload: Any) -> str:
    return hashlib.sha256(_zero_float_json(payload).encode("ascii")).hexdigest()


def _validate_scope_dict(scope: Mapping[str, Any]) -> dict[str, str]:
    expected_keys = {"project_id", "revision_id", "access_policy_ref"}
    if not isinstance(scope, Mapping) or set(scope.keys()) != expected_keys:
        raise OrxFvCertError(f"scope must contain exact keys {sorted(expected_keys)}")
    cleaned: dict[str, str] = {}
    for key_name in sorted(expected_keys):
        val = scope[key_name]
        if (
            type(val) is not str
            or not val
            or val != val.strip()
            or any(unicodedata.category(ch) in {"Cc", "Cs"} for ch in val)
        ):
            raise OrxFvCertError(f"scope.{key_name} must be a non-empty unpadded string")
        cleaned[key_name] = val
    return cleaned


@dataclass(frozen=True)
class Binary64ExactDyadic:
    """Exact bit-level decomposition of a finite IEEE-754 `binary64` float `(-1)^sign * significand * 2^exp2`."""

    raw_bits_u64: int
    sign_bit: int
    biased_exponent: int
    significand: int
    exp2: int
    is_subnormal: bool
    exact_fraction: Fraction


def decode_binary64_exact(value: float) -> Binary64ExactDyadic:
    """Decode an IEEE-754 `binary64` float into its exact dyadic `Fraction` via big-endian bit unpacking."""
    if isinstance(value, bool) or not isinstance(value, float):
        raise OrxFvCertError(f"decode_binary64_exact expects an IEEE-754 float, got {type(value).__name__}")
    bits_u64 = struct.unpack(">Q", struct.pack(">d", value))[0]
    sign_bit = (bits_u64 >> 63) & 1
    biased_exp = (bits_u64 >> 52) & 0x7FF
    mantissa_low = bits_u64 & ((1 << 52) - 1)

    if biased_exp == 0x7FF:
        raise OrxFvCertError(f"Non-finite IEEE-754 binary64 value (bits=0x{bits_u64:016x}) rejected")

    if biased_exp == 0:
        if mantissa_low == 0:
            return Binary64ExactDyadic(
                raw_bits_u64=bits_u64,
                sign_bit=sign_bit,
                biased_exponent=0,
                significand=0,
                exp2=0,
                is_subnormal=False,
                exact_fraction=Fraction(0),
            )
        signed_sig = -mantissa_low if sign_bit else mantissa_low
        return Binary64ExactDyadic(
            raw_bits_u64=bits_u64,
            sign_bit=sign_bit,
            biased_exponent=0,
            significand=mantissa_low,
            exp2=-1074,
            is_subnormal=True,
            exact_fraction=Fraction(signed_sig, 1 << 1074),
        )

    full_sig = (1 << 52) | mantissa_low
    exp2 = biased_exp - 1075
    signed_sig = -full_sig if sign_bit else full_sig
    exact_q = Fraction(signed_sig * (1 << exp2)) if exp2 >= 0 else Fraction(signed_sig, 1 << (-exp2))
    return Binary64ExactDyadic(
        raw_bits_u64=bits_u64,
        sign_bit=sign_bit,
        biased_exponent=biased_exp,
        significand=full_sig,
        exp2=exp2,
        is_subnormal=False,
        exact_fraction=exact_q,
    )


def higham_gamma_q(num_ops: int) -> Fraction:
    """Return Higham's exact `binary64` error constant `gamma_n = n * u / (1 - n * u) = n / (2^53 - n)`."""
    if isinstance(num_ops, bool) or not isinstance(num_ops, int) or num_ops < 0:
        raise OrxFvCertError(f"num_ops must be a non-negative int, got {num_ops!r}")
    if num_ops >= BINARY64_INV_UNIT_ROUNDOFF:
        raise OrxFvCertError(f"num_ops ({num_ops}) must be < 2^53 ({BINARY64_INV_UNIT_ROUNDOFF})")
    return Fraction(num_ops, BINARY64_INV_UNIT_ROUNDOFF - num_ops)


def _to_exact_q(val: Any, label: str) -> Fraction:
    """Convert `Fraction`, `int`, `Decimal`, canonical rational/decimal `str`, or `binary64` `float` to exact `Fraction`."""
    if isinstance(val, bool):
        raise OrxFvCertError(f"{label}: booleans are not valid numbers")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val)
    if isinstance(val, float):
        return decode_binary64_exact(val).exact_fraction
    if isinstance(val, Decimal):
        if not val.is_finite():
            raise OrxFvCertError(f"{label}: non-finite Decimal {val!r}")
        return Fraction(val)
    if isinstance(val, str):
        tok = val.strip()
        if not tok:
            raise OrxFvCertError(f"{label}: empty numeric string")
        if "/" in tok:
            try:
                return Fraction(tok)
            except (ValueError, ZeroDivisionError) as exc:
                raise OrxFvCertError(f"{label}: invalid rational string {val!r}") from exc
        try:
            dec = Decimal(tok)
        except InvalidOperation as exc:
            raise OrxFvCertError(f"{label}: invalid decimal string {val!r}") from exc
        if not dec.is_finite():
            raise OrxFvCertError(f"{label}: non-finite decimal string {val!r}")
        return Fraction(dec)
    raise OrxFvCertError(f"{label}: unsupported numeric type {type(val).__name__}")


def _gcd_int(a_val: int, b_val: int) -> int:
    x_abs, y_abs = abs(a_val), abs(b_val)
    while y_abs:
        x_abs, y_abs = y_abs, x_abs % y_abs
    return x_abs


def _lcm_denominators(items: Sequence[Fraction]) -> int:
    lcm_acc = 1
    for q_item in items:
        den = q_item.denominator
        lcm_acc = (lcm_acc // _gcd_int(lcm_acc, den)) * den
    return lcm_acc


def _lean_int_lit(val: int) -> str:
    return f"({val} : Int)" if val < 0 else str(val)


def _lean_int_list(vals: Sequence[int]) -> str:
    return "[" + ", ".join(_lean_int_lit(v) for v in vals) + "]"


def _lean_nat_list(vals: Sequence[int]) -> str:
    return "[" + ", ".join(str(v) for v in vals) + "]"


def _sanitize_thm_ident(raw: str, default_prefix: str) -> str:
    norm = _NON_IDENT_RE.sub("_", raw.strip()).strip("_")
    if not norm:
        return default_prefix
    if norm[0].isdigit():
        return f"{default_prefix}_{norm}"
    return norm


def _scrub_lean_comments_and_literals(src: str) -> str:
    out_buf: list[str] = []
    pos = 0
    end_pos = len(src)
    nesting = 0
    in_quotes = False

    while pos < end_pos:
        cur = src[pos]
        nxt = src[pos + 1] if pos + 1 < end_pos else ""
        if in_quotes:
            if cur == "\\" and pos + 1 < end_pos:
                out_buf.append("  ")
                pos += 2
                continue
            if cur == '"':
                in_quotes = False
            out_buf.append("\n" if cur == "\n" else " ")
            pos += 1
            continue
        if nesting > 0:
            if cur == "/" and nxt == "-":
                nesting += 1
                out_buf.append("  ")
                pos += 2
                continue
            if cur == "-" and nxt == "/":
                nesting -= 1
                out_buf.append("  ")
                pos += 2
                continue
            out_buf.append("\n" if cur == "\n" else " ")
            pos += 1
            continue
        if cur == "-" and nxt == "-":
            while pos < end_pos and src[pos] != "\n":
                out_buf.append(" ")
                pos += 1
            continue
        if cur == "/" and nxt == "-":
            nesting = 1
            out_buf.append("  ")
            pos += 2
            continue
        if cur == '"':
            in_quotes = True
            out_buf.append(" ")
            pos += 1
            continue
        out_buf.append(cur)
        pos += 1

    if nesting != 0:
        raise OrxFvCertError("Unterminated Lean 4 block comment")
    if in_quotes:
        raise OrxFvCertError("Unterminated Lean 4 string literal")
    return "".join(out_buf)


def audit_orx_lean4_source(source: str) -> tuple[bool, tuple[str, ...]]:
    """Enforce zero `import`, zero `sorry`, zero `axiom`, and zero `native_decide` on Lean 4 source."""
    if not isinstance(source, str) or not source.strip():
        return False, ("empty_lean4_source",)
    try:
        scrubbed = _scrub_lean_comments_and_literals(source)
    except OrxFvCertError as exc:
        return False, (f"lexical_error:{exc}",)

    problems: list[str] = []
    for lineno, line_txt in enumerate(scrubbed.splitlines(), start=1):
        if line_txt.lstrip().startswith("import "):
            problems.append(f"line_{lineno}:forbidden_import")
    for m_tok in _LEAN_WORD_RE.finditer(scrubbed):
        word = m_tok.group(0)
        if word in _BANNED_SOURCE_WORDS:
            problems.append(f"forbidden_token:{word}")
    return len(problems) == 0, tuple(dict.fromkeys(problems))


def audit_orx_lean4_axioms(
    stdout_text: str,
    *,
    expected_theorems: Sequence[str],
) -> tuple[bool, dict[str, tuple[str, ...]], str]:
    """Validate `#print axioms` output against `{propext, Classical.choice, Quot.sound}`."""
    if not expected_theorems:
        return False, {}, "empty_expected_theorems"
    parsed_axioms: dict[str, tuple[str, ...]] = {}
    for raw_line in stdout_text.splitlines():
        stripped = raw_line.strip()
        if not stripped:
            continue
        m_zero = _LEAN_NO_AX_RE.match(stripped)
        if m_zero is not None:
            parsed_axioms[m_zero.group(1)] = ()
            continue
        m_some = _LEAN_AX_LIST_RE.match(stripped)
        if m_some is not None:
            thm_id = m_some.group(1)
            ax_tuple = tuple(x.strip() for x in m_some.group(2).split(",") if x.strip())
            parsed_axioms[thm_id] = ax_tuple
            continue
        return False, parsed_axioms, f"unexpected_stdout:{stripped[:140]}"

    for req_thm in expected_theorems:
        if req_thm not in parsed_axioms:
            return False, parsed_axioms, f"missing_axiom_line:{req_thm}"
        for ax_name in parsed_axioms[req_thm]:
            if ax_name in _BANNED_AXIOM_IDS or ax_name.endswith(".megatheoremAx"):
                return False, parsed_axioms, f"banned_axiom:{req_thm}:{ax_name}"
            if ax_name not in ALLOWED_ORX_LEAN4_AXIOMS:
                return False, parsed_axioms, f"unapproved_axiom:{req_thm}:{ax_name}"
    return True, parsed_axioms, ""


@dataclass(frozen=True)
class FvInteriorFaceSpec:
    """Oriented interior Finite-Volume face connecting `owner_cell -> neighbour_cell` with flux `flux`."""

    owner_cell: int
    neighbour_cell: int
    flux: Any


@dataclass(frozen=True)
class ChtCoupledBaffleSpec:
    """Two-Point Flux Approximation (TPFA) solid-TIM-fluid coupled CHT interface patch."""

    baffle_id: str
    area_m2: Any
    solid_half_dist_m: Any
    solid_kappa_w_mk: Any
    fluid_half_dist_m: Any
    fluid_kappa_w_mk: Any
    solid_temp_k: Any
    fluid_temp_k: Any
    flux_solid_to_fluid_w: Any
    flux_fluid_to_solid_w: Any
    tim_thickness_m: Any = "0"
    tim_kappa_w_mk: Any = "1"


@dataclass(frozen=True)
class TwoMeshGciCeilingSpec:
    """Two-mesh OpenReynoldsX grid-refinement and CHT acceptance ceiling witness."""

    h_fine: Any
    h_coarse: Any
    observed_order_p: int
    safety_factor_fs: Any
    u_fine: Any
    u_coarse: Any
    u_ceiling: Any
    monitor_observed: Sequence[Any]
    monitor_ceilings: Sequence[Any]


@dataclass(frozen=True)
class CompiledOrxSection:
    """Compiled Lean 4 section lines and theorem identifiers."""

    theorem_names: tuple[str, ...]
    section_lines: tuple[str, ...]
    summary: dict[str, Any]


def compile_fv_conservation_and_higham_certificate(
    *,
    num_cells: int,
    interior_faces: Sequence[FvInteriorFaceSpec],
    boundary_face_cells: Sequence[int],
    boundary_fluxes: Sequence[Any],
    cell_sources: Sequence[Any],
    conservation_tolerance: Any,
    higham_ops_count: int | None = None,
    cert_prefix: str = "orx_fv",
) -> CompiledOrxSection:
    """Compile discrete Gauss conservation + universal IEEE-754 `binary64` Higham defect theorems."""
    if isinstance(num_cells, bool) or not isinstance(num_cells, int) or num_cells < 1:
        raise OrxFvCertError("num_cells must be a positive integer")
    if len(cell_sources) != num_cells:
        raise OrxFvCertError("cell_sources length must equal num_cells")
    if len(boundary_face_cells) != len(boundary_fluxes) or len(boundary_fluxes) == 0:
        raise OrxFvCertError("boundary_face_cells and boundary_fluxes must be non-empty of equal length")

    owners: list[int] = []
    neighbours: list[int] = []
    int_flux_q: list[Fraction] = []
    for idx_f, face in enumerate(interior_faces):
        if (
            isinstance(face.owner_cell, bool)
            or isinstance(face.neighbour_cell, bool)
            or not (0 <= face.owner_cell < num_cells)
            or not (0 <= face.neighbour_cell < num_cells)
        ):
            raise OrxFvCertError(f"interior_faces[{idx_f}] cell index out of range 0..{num_cells - 1}")
        owners.append(face.owner_cell)
        neighbours.append(face.neighbour_cell)
        int_flux_q.append(_to_exact_q(face.flux, f"interior_faces[{idx_f}].flux"))

    bnd_flux_q: list[Fraction] = []
    cell_bnd_sum_q = [Fraction(0) for _ in range(num_cells)]
    for idx_b, (c_idx, raw_bf) in enumerate(zip(boundary_face_cells, boundary_fluxes)):
        if isinstance(c_idx, bool) or not (0 <= c_idx < num_cells):
            raise OrxFvCertError(f"boundary_face_cells[{idx_b}] out of range")
        qf = _to_exact_q(raw_bf, f"boundary_fluxes[{idx_b}]")
        bnd_flux_q.append(qf)
        cell_bnd_sum_q[c_idx] += qf

    src_q = [_to_exact_q(val, f"cell_sources[{idx}]") for idx, val in enumerate(cell_sources)]
    tol_q = _to_exact_q(conservation_tolerance, "conservation_tolerance")
    if tol_q < 0:
        raise OrxFvCertError("conservation_tolerance must be non-negative")

    obs_res_q = sum(bnd_flux_q, Fraction(0)) - sum(src_q, Fraction(0))
    summation_terms_q = [*bnd_flux_q, *(-val for val in src_q)]
    n_terms = len(summation_terms_q)
    ops_count = max(1, n_terms - 1) if higham_ops_count is None else higham_ops_count
    gamma_q = higham_gamma_q(ops_count)

    abs_terms_sum_q = sum((abs(t) for t in summation_terms_q), Fraction(0))
    worst_case_res_q = abs(obs_res_q) + gamma_q * abs_terms_sum_q
    if worst_case_res_q > tol_q:
        raise OrxFvCertError(
            f"Conservation + Higham gamma_{ops_count} envelope ({worst_case_res_q}) exceeds tolerance ({tol_q})"
        )

    denom_lcm = _lcm_denominators([*int_flux_q, *bnd_flux_q, *cell_bnd_sum_q, *src_q, tol_q, obs_res_q])
    int_flux_i = [int(v * denom_lcm) for v in int_flux_q]
    bnd_flux_i = [int(v * denom_lcm) for v in bnd_flux_q]
    cell_bnd_i = [int(v * denom_lcm) for v in cell_bnd_sum_q]
    src_i = [int(v * denom_lcm) for v in src_q]
    tol_i = int(tol_q * denom_lcm)
    obs_res_i = int(obs_res_q * denom_lcm)
    terms_i = [int(v * denom_lcm) for v in summation_terms_q]

    base = _sanitize_thm_ident(cert_prefix, "orx_fv")
    thm_gauss = f"{base}_gauss_conservation"
    thm_higham = f"{base}_higham_rounding"
    n_int = len(owners)
    n_bnd = len(bnd_flux_i)

    lines = (
        f"def {base}_owner : List Nat := {_lean_nat_list(owners)}",
        f"def {base}_neighbour : List Nat := {_lean_nat_list(neighbours)}",
        f"def {base}_intFlux : List Int := {_lean_int_list(int_flux_i)}",
        f"def {base}_bndFlux : List Int := {_lean_int_list(bnd_flux_i)}",
        f"def {base}_cellBnd : List Int := {_lean_int_list(cell_bnd_i)}",
        f"def {base}_qSrc : List Int := {_lean_int_list(src_i)}",
        f"def {base}_terms : List Int := {_lean_int_list(terms_i)}",
        f"theorem {thm_gauss} :",
        f"    0 < {num_cells} ∧",
        f"    sumN {num_cells} (cellIntFluxSum {n_int} (nthNat {base}_owner) (nthNat {base}_neighbour) (nthInt {base}_intFlux)) = 0 ∧",
        f"    sumN {num_cells} (fun c => cellIntFluxSum {n_int} (nthNat {base}_owner) (nthNat {base}_neighbour) (nthInt {base}_intFlux) c +"
        f" nthInt {base}_cellBnd c - nthInt {base}_qSrc c) = sumN {n_bnd} (nthInt {base}_bndFlux) - sumN {num_cells} (nthInt {base}_qSrc) ∧",
        f"    absInt (sumN {num_cells} (fun c => cellIntFluxSum {n_int} (nthNat {base}_owner) (nthNat {base}_neighbour) (nthInt {base}_intFlux) c +"
        f" nthInt {base}_cellBnd c - nthInt {base}_qSrc c)) <= {_lean_int_lit(tol_i)} :=",
        f"  fv_discrete_gauss_conservation_sound {num_cells} {n_int} {n_bnd}"
        f" {base}_owner {base}_neighbour {base}_intFlux {base}_bndFlux {base}_cellBnd {base}_qSrc {_lean_int_lit(tol_i)}"
        " (by decide) (by decide) (by decide) (by decide) (by decide)",
        f"theorem {thm_higham} :",
        f"    0 < {n_terms} ∧",
        f"    {ops_count} < 9007199254740992 ∧",
        "    ∀ (delta : Nat -> Int),",
        f"      (∀ i, i < {n_terms} -> absInt (delta i) <= Int.ofNat {ops_count} * absInt (nthInt {base}_terms i)) ->",
        f"      absInt ((9007199254740992 - Int.ofNat {ops_count}) * {_lean_int_lit(obs_res_i)} + sumN {n_terms} delta) <=",
        f"        (9007199254740992 - Int.ofNat {ops_count}) * {_lean_int_lit(tol_i)} :=",
        f"  fv_binary64_higham_defect_sound {n_terms} {ops_count} {base}_terms"
        f" {_lean_int_lit(obs_res_i)} {_lean_int_lit(tol_i)}"
        " (by decide) (by decide) (by decide)",
    )
    return CompiledOrxSection(
        theorem_names=(thm_gauss, thm_higham),
        section_lines=lines,
        summary={
            "num_cells": num_cells,
            "num_interior_faces": n_int,
            "num_boundary_faces": n_bnd,
            "higham_ops_count": ops_count,
            "higham_gamma_exact": str(gamma_q),
            "observed_residual_exact": str(obs_res_q),
            "higham_upper_residual_exact": str(worst_case_res_q),
            "tolerance_exact": str(tol_q),
        },
    )


def compile_cht_tpfa_baffle_certificate(
    baffles: Sequence[ChtCoupledBaffleSpec],
    *,
    cert_prefix: str = "orx_cht_baffle",
) -> CompiledOrxSection:
    """Compile TPFA harmonic resistance, solid/fluid flux reciprocity, and 2nd-law Fourier proof."""
    if not baffles:
        raise OrxFvCertError("At least one CHT coupled baffle is required")

    r_harm_i: list[int] = []
    g_num_i: list[int] = []
    t_solid_q: list[Fraction] = []
    t_fluid_q: list[Fraction] = []
    q_s2f_q: list[Fraction] = []
    q_f2s_q: list[Fraction] = []
    r_harm_q_list: list[Fraction] = []
    g_num_q_list: list[Fraction] = []

    for idx_b, baf in enumerate(baffles):
        area_q = _to_exact_q(baf.area_m2, f"baffles[{idx_b}].area_m2")
        ds_q = _to_exact_q(baf.solid_half_dist_m, f"baffles[{idx_b}].solid_half_dist_m")
        ks_q = _to_exact_q(baf.solid_kappa_w_mk, f"baffles[{idx_b}].solid_kappa_w_mk")
        df_q = _to_exact_q(baf.fluid_half_dist_m, f"baffles[{idx_b}].fluid_half_dist_m")
        kf_q = _to_exact_q(baf.fluid_kappa_w_mk, f"baffles[{idx_b}].fluid_kappa_w_mk")
        dtim_q = _to_exact_q(baf.tim_thickness_m, f"baffles[{idx_b}].tim_thickness_m")
        ktim_q = _to_exact_q(baf.tim_kappa_w_mk, f"baffles[{idx_b}].tim_kappa_w_mk")
        ts_val = _to_exact_q(baf.solid_temp_k, f"baffles[{idx_b}].solid_temp_k")
        tf_val = _to_exact_q(baf.fluid_temp_k, f"baffles[{idx_b}].fluid_temp_k")
        qs_val = _to_exact_q(baf.flux_solid_to_fluid_w, f"baffles[{idx_b}].flux_solid_to_fluid_w")
        qf_val = _to_exact_q(baf.flux_fluid_to_solid_w, f"baffles[{idx_b}].flux_fluid_to_solid_w")

        if area_q <= 0 or ds_q <= 0 or ks_q <= 0 or df_q <= 0 or kf_q <= 0 or dtim_q < 0 or ktim_q <= 0:
            raise OrxFvCertError(f"baffles[{idx_b}] geometry/conductivity parameters must be positive")
        if qs_val + qf_val != 0:
            raise OrxFvCertError(f"baffles[{idx_b}] violates interface flux reciprocity: {qs_val} + {qf_val} != 0")

        r_num_q = ds_q * kf_q * ktim_q + dtim_q * ks_q * kf_q + df_q * ks_q * ktim_q
        g_num_q = area_q * ks_q * kf_q * ktim_q
        if r_num_q * qs_val != g_num_q * (ts_val - tf_val):
            raise OrxFvCertError(f"baffles[{idx_b}] flux {qs_val} does not match exact TPFA harmonic conductance")

        r_harm_q_list.append(r_num_q)
        g_num_q_list.append(g_num_q)
        t_solid_q.append(ts_val)
        t_fluid_q.append(tf_val)
        q_s2f_q.append(qs_val)
        q_f2s_q.append(qf_val)

    scale_rg = _lcm_denominators([*r_harm_q_list, *g_num_q_list])
    scale_tq = _lcm_denominators([*t_solid_q, *t_fluid_q, *q_s2f_q, *q_f2s_q])

    r_harm_i = [int(v * scale_rg) for v in r_harm_q_list]
    g_num_i = [int(v * scale_rg) for v in g_num_q_list]
    ts_i = [int(v * scale_tq) for v in t_solid_q]
    tf_i = [int(v * scale_tq) for v in t_fluid_q]
    qs_i = [int(v * scale_tq) for v in q_s2f_q]
    qf_i = [int(v * scale_tq) for v in q_f2s_q]

    base = _sanitize_thm_ident(cert_prefix, "orx_cht")
    thm_baffle = f"{base}_tpfa_sound"
    n_baf = len(baffles)

    lines = (
        f"def {base}_rHarm : List Int := {_lean_int_list(r_harm_i)}",
        f"def {base}_gNum : List Int := {_lean_int_list(g_num_i)}",
        f"def {base}_tSolid : List Int := {_lean_int_list(ts_i)}",
        f"def {base}_tFluid : List Int := {_lean_int_list(tf_i)}",
        f"def {base}_qS2F : List Int := {_lean_int_list(qs_i)}",
        f"def {base}_qF2S : List Int := {_lean_int_list(qf_i)}",
        f"theorem {thm_baffle} :",
        f"    0 < {n_baf} ∧",
        f"    (∀ k, k < {n_baf} -> 0 < nthInt {base}_rHarm k ∧ 0 < nthInt {base}_gNum k ∧"
        f" nthInt {base}_qS2F k + nthInt {base}_qF2S k = 0 ∧"
        f" nthInt {base}_rHarm k * nthInt {base}_qS2F k = nthInt {base}_gNum k * (nthInt {base}_tSolid k - nthInt {base}_tFluid k) ∧"
        f" 0 <= (nthInt {base}_tSolid k - nthInt {base}_tFluid k) * nthInt {base}_qS2F k) ∧",
        f"    sumN {n_baf} (fun k => nthInt {base}_qS2F k + nthInt {base}_qF2S k) = 0 :=",
        f"  cht_baffle_tpfa_harmonic_sound {n_baf} {base}_rHarm {base}_gNum {base}_tSolid {base}_tFluid {base}_qS2F {base}_qF2S"
        " (by decide) (by decide) (by decide) (by decide) (by decide)",
    )
    return CompiledOrxSection(
        theorem_names=(thm_baffle,),
        section_lines=lines,
        summary={
            "num_baffles": n_baf,
            "baffle_ids": [b.baffle_id for b in baffles],
            "total_solid_to_fluid_flux_w_exact": str(sum(q_s2f_q, Fraction(0))),
        },
    )


def compile_two_mesh_gci_ceiling_certificate(
    spec: TwoMeshGciCeilingSpec,
    *,
    cert_prefix: str = "orx_gci",
) -> CompiledOrxSection:
    """Compile two-mesh refinement (`h_coarse / h_fine >= 11/10`), Roache GCI, and ceiling barrier proof."""
    hf_q = _to_exact_q(spec.h_fine, "h_fine")
    hc_q = _to_exact_q(spec.h_coarse, "h_coarse")
    if hf_q <= 0 or Fraction(10) * hc_q < Fraction(11) * hf_q:
        raise OrxFvCertError(f"Two-mesh ladder violates h_coarse/h_fine >= 1.1: hf={hf_q}, hc={hc_q}")
    if isinstance(spec.observed_order_p, bool) or not isinstance(spec.observed_order_p, int) or spec.observed_order_p < 1:
        raise OrxFvCertError("observed_order_p must be an integer >= 1")

    fs_q = _to_exact_q(spec.safety_factor_fs, "safety_factor_fs")
    if fs_q <= 0:
        raise OrxFvCertError("safety_factor_fs must be positive")

    uf_q = _to_exact_q(spec.u_fine, "u_fine")
    uc_q = _to_exact_q(spec.u_coarse, "u_coarse")
    umax_q = _to_exact_q(spec.u_ceiling, "u_ceiling")

    if len(spec.monitor_observed) != len(spec.monitor_ceilings) or len(spec.monitor_observed) == 0:
        raise OrxFvCertError("monitor_observed and monitor_ceilings must be non-empty of equal length")
    obs_mon_q = [_to_exact_q(v, f"monitor_observed[{i}]") for i, v in enumerate(spec.monitor_observed)]
    max_mon_q = [_to_exact_q(v, f"monitor_ceilings[{i}]") for i, v in enumerate(spec.monitor_ceilings)]
    for idx_m, (ov, mv) in enumerate(zip(obs_mon_q, max_mon_q)):
        if ov > mv:
            raise OrxFvCertError(f"Monitor {idx_m} observed {ov} exceeds ceiling {mv}")

    ratio_r_q = hc_q / hf_q
    r_pow_q = ratio_r_q ** spec.observed_order_p
    gci_abs_q = fs_q * abs(uf_q - uc_q) / (r_pow_q - Fraction(1))
    if uf_q + gci_abs_q > umax_q:
        raise OrxFvCertError(f"Asymptotic GCI upper bound {uf_q + gci_abs_q} exceeds ceiling {umax_q}")

    scale_h = _lcm_denominators([hf_q, hc_q])
    hf_i = int(hf_q * scale_h)
    hc_i = int(hc_q * scale_h)

    eff_fs_q = fs_q / (r_pow_q - Fraction(1))
    eff_num = int(eff_fs_q.numerator)
    eff_den = int(eff_fs_q.denominator)

    scale_u = _lcm_denominators([uf_q, uc_q, umax_q])
    uf_i = int(uf_q * scale_u)
    uc_i = int(uc_q * scale_u)
    umax_i = int(umax_q * scale_u)

    scale_mon = _lcm_denominators([*obs_mon_q, *max_mon_q])
    obs_mon_i = [int(v * scale_mon) for v in obs_mon_q]
    max_mon_i = [int(v * scale_mon) for v in max_mon_q]

    base = _sanitize_thm_ident(cert_prefix, "orx_gci")
    thm_gci = f"{base}_ceiling_sound"
    n_mon = len(obs_mon_i)

    lines = (
        f"def {base}_obsMon : List Int := {_lean_int_list(obs_mon_i)}",
        f"def {base}_maxMon : List Int := {_lean_int_list(max_mon_i)}",
        f"theorem {thm_gci} :",
        f"    0 < {n_mon} ∧",
        f"    (0 < {_lean_int_lit(hf_i)} ∧ 11 * {_lean_int_lit(hf_i)} <= 10 * {_lean_int_lit(hc_i)}) ∧",
        f"    ({_lean_int_lit(eff_den)} * (2 - 1) * {_lean_int_lit(uf_i)} + {_lean_int_lit(eff_num)} * absInt ({_lean_int_lit(uf_i)} - {_lean_int_lit(uc_i)}) <="
        f" {_lean_int_lit(eff_den)} * (2 - 1) * {_lean_int_lit(umax_i)}) ∧",
        f"    (∀ k, k < {n_mon} -> 0 <= nthInt {base}_maxMon k - nthInt {base}_obsMon k) :=",
        f"  fv_two_mesh_gci_ceiling_sound {n_mon} {_lean_int_lit(hf_i)} {_lean_int_lit(hc_i)}"
        f" 2 {_lean_int_lit(eff_num)} {_lean_int_lit(eff_den)}"
        f" {_lean_int_lit(uf_i)} {_lean_int_lit(uc_i)} {_lean_int_lit(umax_i)}"
        f" {base}_obsMon {base}_maxMon"
        " (by decide) (by decide) (by decide) (by decide) (by decide)",
    )
    return CompiledOrxSection(
        theorem_names=(thm_gci,),
        section_lines=lines,
        summary={
            "refinement_ratio_exact": str(ratio_r_q),
            "gci_band_exact": str(gci_abs_q),
            "asymptotic_upper_bound_exact": str(uf_q + gci_abs_q),
            "ceiling_exact": str(umax_q),
            "num_monitors": n_mon,
        },
    )


@dataclass(frozen=True)
class OrxFvKernelOutcome:
    """Result of offline Lean 4 kernel execution on a generated OpenReynoldsX FV/CHT module."""

    executed: bool
    accepted: bool
    exit_code: int | None
    lean_version: str
    theorem_axioms: dict[str, tuple[str, ...]]
    hygiene_violations: tuple[str, ...]
    prelude_sha256: str
    source_sha256: str
    kernel_digest: str
    elapsed_sec: float
    diagnostic: str


def _resolve_orx_lean_cmd(lean_cmd: str | Sequence[str] | None) -> list[str] | None:
    if lean_cmd is None or isinstance(lean_cmd, str):
        exe_name = "lean" if lean_cmd is None else lean_cmd
        located = shutil.which(exe_name)
        return [str(Path(located).absolute())] if located is not None else None
    if not lean_cmd:
        return None
    head_exe = shutil.which(lean_cmd[0])
    if head_exe is None:
        return None
    return [str(Path(head_exe).absolute()), *(str(tok) for tok in lean_cmd[1:])]


def run_orx_lean4_kernel(
    lean_source: str,
    *,
    expected_theorems: Sequence[str],
    lean_cmd: str | Sequence[str] | None = None,
    timeout_sec: float = 15.0,
) -> OrxFvKernelOutcome:
    """Run offline `lean` kernel + `#print axioms` verification with air-gapped environment."""
    t_start = time.perf_counter()
    prelude_sha = orx_fv_kernel_prelude_sha256()
    source_sha = (
        hashlib.sha256(lean_source.encode("utf-8", errors="surrogatepass")).hexdigest()
        if isinstance(lean_source, str)
        else ""
    )
    if isinstance(timeout_sec, bool) or not isinstance(timeout_sec, (int, float)) or timeout_sec <= 0:
        return OrxFvKernelOutcome(
            False, False, None, "", {}, (), prelude_sha, source_sha, "", time.perf_counter() - t_start, "invalid_timeout"
        )

    clean_src, viols = audit_orx_lean4_source(lean_source)
    if not clean_src:
        return OrxFvKernelOutcome(
            True,
            False,
            None,
            "",
            {},
            viols,
            prelude_sha,
            source_sha,
            "",
            time.perf_counter() - t_start,
            f"hygiene_rejected:{','.join(viols)}",
        )

    resolved_cmd = _resolve_orx_lean_cmd(lean_cmd)
    if resolved_cmd is None:
        return OrxFvKernelOutcome(
            False,
            False,
            None,
            "",
            {},
            (),
            prelude_sha,
            source_sha,
            "",
            time.perf_counter() - t_start,
            "lean4_binary_unavailable",
        )

    isolated_env: dict[str, str] = {
        "PATH": os.environ.get("PATH", ""),
        "HOME": os.environ.get("HOME", "/tmp"),
        "LANG": os.environ.get("LANG", "C.UTF-8"),
        "LC_ALL": os.environ.get("LC_ALL", "C.UTF-8"),
        "LEAN_PATH": "",
        "LAKE_NO_CACHE": "1",
        "ELAN_OFFLINE": "1",
        "NO_PROXY": "*",
        "HTTP_PROXY": "http://127.0.0.1:0",
        "HTTPS_PROXY": "http://127.0.0.1:0",
    }
    for env_key in ("ELAN_HOME", "SYSTEMROOT", "TEMP", "TMP"):
        if env_key in os.environ:
            isolated_env[env_key] = os.environ[env_key]

    try:
        v_res = subprocess.run(
            [*resolved_cmd, "--version"],
            timeout=min(float(timeout_sec), 5.0),
            check=False,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            env=isolated_env,
        )
        if v_res.returncode != 0:
            return OrxFvKernelOutcome(
                False,
                False,
                v_res.returncode,
                "",
                {},
                (),
                prelude_sha,
                source_sha,
                "",
                time.perf_counter() - t_start,
                f"lean4_version_error:{v_res.returncode}",
            )
        ver_str = (v_res.stdout.splitlines() or ["lean4-unknown"])[0].strip()

        with TemporaryDirectory(prefix="orx-fv-lean4-") as scratch_dir:
            check_file = Path(scratch_dir) / "OrxFvCheck.lean"
            check_file.write_bytes(lean_source.encode("utf-8"))
            k_res = subprocess.run(
                [*resolved_cmd, str(check_file)],
                cwd=scratch_dir,
                timeout=float(timeout_sec),
                check=False,
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
                env=isolated_env,
            )

        if k_res.returncode != 0:
            msg = (k_res.stderr.strip() or k_res.stdout.strip())[:240]
            return OrxFvKernelOutcome(
                True,
                False,
                k_res.returncode,
                ver_str,
                {},
                (),
                prelude_sha,
                source_sha,
                "",
                time.perf_counter() - t_start,
                f"lean4_nonzero_exit:{k_res.returncode}:{msg}",
            )
        if k_res.stderr.strip():
            return OrxFvKernelOutcome(
                True,
                False,
                0,
                ver_str,
                {},
                (),
                prelude_sha,
                source_sha,
                "",
                time.perf_counter() - t_start,
                f"lean4_stderr_output:{k_res.stderr.strip()[:240]}",
            )

        ax_ok, ax_dict, ax_diag = audit_orx_lean4_axioms(k_res.stdout, expected_theorems=expected_theorems)
        if not ax_ok:
            return OrxFvKernelOutcome(
                True,
                False,
                0,
                ver_str,
                ax_dict,
                (),
                prelude_sha,
                source_sha,
                "",
                time.perf_counter() - t_start,
                ax_diag,
            )

        k_digest = _sha256_zero_float_json(
            {
                "producer": ORX_FV_CHECKER_PRODUCER,
                "lean_version": ver_str,
                "prelude_sha256": prelude_sha,
                "source_sha256": source_sha,
                "expected_theorems": list(expected_theorems),
                "theorem_axioms": {k: list(v) for k, v in sorted(ax_dict.items())},
            }
        )
        return OrxFvKernelOutcome(
            True,
            True,
            0,
            ver_str,
            ax_dict,
            (),
            prelude_sha,
            source_sha,
            k_digest,
            time.perf_counter() - t_start,
            "",
        )
    except subprocess.TimeoutExpired:
        return OrxFvKernelOutcome(
            True, False, None, "", {}, (), prelude_sha, source_sha, "", time.perf_counter() - t_start, "lean4_timeout"
        )
    except (OSError, UnicodeDecodeError, ValueError) as exc:
        return OrxFvKernelOutcome(
            False, False, None, "", {}, (), prelude_sha, source_sha, "", time.perf_counter() - t_start, f"lean4_os_error:{exc}"
        )


def verify_orx_fv_cht_and_issue_receipt(
    *,
    scope: Mapping[str, Any],
    fv_section: CompiledOrxSection,
    baffle_section: CompiledOrxSection | None = None,
    gci_section: CompiledOrxSection | None = None,
    upstream_input_sha256: str | None = None,
    lean_cmd: str | Sequence[str] | None = None,
    timeout_sec: float = 15.0,
    allow_analytical_fallback: bool = False,
) -> dict[str, Any]:
    """Assemble a composite OpenReynoldsX FV/CHT Lean 4 proof module, run kernel replay, and emit `receipt/v1`."""
    clean_scope = _validate_scope_dict(scope)
    if upstream_input_sha256 is not None and (
        type(upstream_input_sha256) is not str or _HEX64_RE.fullmatch(upstream_input_sha256) is None
    ):
        raise OrxFvCertError("upstream_input_sha256 must be a 64-char lowercase hex SHA-256")

    sections = [fv_section]
    if baffle_section is not None:
        sections.append(baffle_section)
    if gci_section is not None:
        sections.append(gci_section)

    all_theorems: list[str] = []
    body_lines: list[str] = []
    for sec in sections:
        all_theorems.extend(sec.theorem_names)
        body_lines.extend(sec.section_lines)
        body_lines.append("")

    prelude_src = load_orx_fv_kernel_prelude().rstrip()
    lean_module = "\n".join(
        [
            prelude_src,
            "",
            "section GeneratedOpenReynoldsXFvCht",
            "open OpenReynoldsXFvKernel",
            "",
            *body_lines,
            "end GeneratedOpenReynoldsXFvCht",
            *(f"#print axioms {thm}" for thm in all_theorems),
            "",
        ]
    )

    k_out = run_orx_lean4_kernel(
        lean_module,
        expected_theorems=all_theorems,
        lean_cmd=lean_cmd,
        timeout_sec=timeout_sec,
    )

    if k_out.executed and k_out.accepted:
        exec_cls = "formal"
        verdict = "passed"
        ceiling = DEFAULT_ORX_CLAIM_CEILING
    elif (not k_out.executed) and k_out.diagnostic == "lean4_binary_unavailable" and allow_analytical_fallback:
        exec_cls = "analytical"
        verdict = "passed"
        ceiling = "exact_rational_analytical_precheck_not_kernel_checked"
    elif not k_out.executed:
        exec_cls = "not-executed"
        verdict = "unavailable"
        ceiling = "unverified_lean4_binary_unavailable"
    else:
        exec_cls = "formal"
        verdict = "failed"
        ceiling = "lean4_kernel_rejected"

    input_manifest = {
        "schema": "openreynoldsx.fv-input-manifest/v1",
        "prelude_sha256": k_out.prelude_sha256,
        "lean_source_sha256": k_out.source_sha256,
        "upstream_input_sha256": upstream_input_sha256 or ("0" * 64),
    }
    input_manifest_sha256 = _sha256_zero_float_json(input_manifest)

    witness_payload: dict[str, Any] = {
        "schema": ORX_FV_WITNESS_SCHEMA,
        "scope": clean_scope,
        "producer": ORX_FV_CHECKER_PRODUCER,
        "method": ORX_FV_CHECKER_METHOD,
        "execution_class": exec_cls,
        "verdict": verdict,
        "claim_ceiling": ceiling,
        "prelude_sha256": k_out.prelude_sha256,
        "lean_source_sha256": k_out.source_sha256,
        "kernel_digest": k_out.kernel_digest,
        "lean_version": k_out.lean_version,
        "diagnostic": k_out.diagnostic,
        "expected_theorems": all_theorems,
        "theorem_axioms": {k: list(v) for k, v in sorted(k_out.theorem_axioms.items())},
        "fv_conservation": fv_section.summary,
        "cht_baffle": baffle_section.summary if baffle_section is not None else None,
        "two_mesh_gci": gci_section.summary if gci_section is not None else None,
    }
    witness_sha256 = _sha256_zero_float_json(witness_payload)

    deslopx_receipt: dict[str, Any] = {
        "schema": DESLOPX_EVIDENCE_RECEIPT_SCHEMA,
        "scope": clean_scope,
        "receipt_sha256": witness_sha256,
        "producer": ORX_FV_CHECKER_PRODUCER,
        "method": ORX_FV_CHECKER_METHOD,
        "input_manifest_sha256": input_manifest_sha256,
        "execution_class": exec_cls,
        "verdict": verdict,
        "claim_ceiling": ceiling,
    }
    receipt_record_sha256 = _sha256_zero_float_json(deslopx_receipt)
    return {
        "deslopx_receipt": deslopx_receipt,
        "receipt_record_sha256": receipt_record_sha256,
        "witness_payload": witness_payload,
        "lean_source": lean_module,
        "kernel_outcome": k_out,
    }
