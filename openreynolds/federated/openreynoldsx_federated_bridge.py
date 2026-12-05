"""Minimal federated contract bridging OpenReynoldsX to VibeMechanica & DeslopX.

Wraps:
  1. ``openreynolds.backend.local.LocalBackend`` and ``openreynolds.backend.docker.DockerBackend``
     with deterministic container/kernel teardown, symlink-safe case ladder staging,
     bounded job polling, and content-addressed input manifests.
  2. ``openreynolds.toolbox.verify.verify()`` and ``rungs()`` plus offline-capable
     OpenFOAM ``postProcessing/`` CHT extractors (multi-region patch/volume peak/mean
     temperatures, inlet-to-outlet pressure drops, and patch-keyed ``wallHeatFlux.dat``
     integrals with restart stitching) into exact-Decimal ``VibeMechanica``
     ``TypedQuantity`` observations and ``AcceptanceMeasure`` evaluations.
  3. Zero-float, content-addressed ``DeslopX`` Knowledge Spine receipts
     (``deslopx.evidence.receipt/v1``), preserving fail-closed verdict semantics
     (``NOT DONE`` -> ``inconclusive``, unexecuted -> ``unavailable``) and explicit
     claim ceilings, plus a standalone CLI gate (``0`` pass, ``1`` fail/inconclusive,
     ``2`` unavailable/error).
"""

from __future__ import annotations

import argparse
from collections.abc import Callable, Iterable, Mapping, Sequence
from contextlib import contextmanager
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys
import time
from typing import Any, Iterator, Literal, Protocol, Union
import unicodedata

# ---------------------------------------------------------------------------
# 1. VibeMechanica Contract Bindings (real wheel when present, exact fallback)
# ---------------------------------------------------------------------------

_VM_IDENTIFIER = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:+/-]{0,127}$")
_VM_RELATIONS = frozenset(
    {"less_than", "less_or_equal", "greater_than", "greater_or_equal", "equal"}
)
_VM_REDUCTIONS = frozenset(
    {"field", "minimum", "maximum", "mean", "integral", "sum", "point"}
)

try:
    from vibemechanica_impl.contract_common import MechanicsContractError
    from vibemechanica_impl.scenario import (
        AcceptanceMeasure,
        RequestedOutput,
        TypedQuantity,
    )
except ImportError:

    class MechanicsContractError(ValueError):
        def __init__(self, message: str, *, code: str = "MECHANICS_CONTRACT_INVALID") -> None:
            self.code = code
            super().__init__(message)

    def _vm_text(value: Any, label: str) -> str:
        if (
            not isinstance(value, str)
            or not value.strip()
            or len(value.strip()) > 2048
            or not _VM_IDENTIFIER.fullmatch(value.strip())
        ):
            raise MechanicsContractError(f"{label} is invalid.")
        return value.strip()

    def _vm_decimal(value: Any, label: str) -> str:
        if not isinstance(value, str):
            raise MechanicsContractError(f"{label} must be a canonical decimal string.")
        try:
            number = Decimal(value)
        except InvalidOperation as exc:
            raise MechanicsContractError(f"{label} must be a canonical decimal string.") from exc
        canon = format(number.normalize(), "f")
        canon = canon.rstrip("0").rstrip(".") if "." in canon else canon
        canon = canon or "0"
        if not number.is_finite() or number < 0 or value != canon:
            raise MechanicsContractError(f"{label} must be a canonical decimal string.")
        return value

    @dataclass(frozen=True, slots=True)
    class TypedQuantity:
        quantity_id: str
        values: tuple[str, ...]
        unit_symbol: str
        frame_id: str
        basis_id: str
        sign_convention: str

        def __post_init__(self) -> None:
            for name in ("quantity_id", "unit_symbol", "frame_id", "basis_id", "sign_convention"):
                object.__setattr__(self, name, _vm_text(getattr(self, name), name))
            if not isinstance(self.values, tuple) or not self.values or len(self.values) > 16:
                raise MechanicsContractError("quantity values must be a bounded tuple.")
            object.__setattr__(
                self,
                "values",
                tuple(_vm_decimal(v, "quantity value") for v in self.values),
            )

        def to_mapping(self) -> dict[str, Any]:
            return {
                "quantity_id": self.quantity_id,
                "values": list(self.values),
                "unit_symbol": self.unit_symbol,
                "frame_id": self.frame_id,
                "basis_id": self.basis_id,
                "sign_convention": self.sign_convention,
            }

    @dataclass(frozen=True, slots=True)
    class RequestedOutput:
        output_id: str
        quantity_id: str
        selector_id: str | None
        reduction: str
        unit_symbol: str
        frame_id: str
        basis_id: str
        sign_convention: str

        def __post_init__(self) -> None:
            for name in (
                "output_id",
                "quantity_id",
                "unit_symbol",
                "frame_id",
                "basis_id",
                "sign_convention",
            ):
                object.__setattr__(self, name, _vm_text(getattr(self, name), name))
            if self.selector_id is not None:
                object.__setattr__(self, "selector_id", _vm_text(self.selector_id, "selector_id"))
            if self.reduction not in _VM_REDUCTIONS:
                raise MechanicsContractError("output reduction is unsupported.")

        def to_mapping(self) -> dict[str, Any]:
            return {
                "output_id": self.output_id,
                "quantity_id": self.quantity_id,
                "selector_id": self.selector_id,
                "reduction": self.reduction,
                "unit_symbol": self.unit_symbol,
                "frame_id": self.frame_id,
                "basis_id": self.basis_id,
                "sign_convention": self.sign_convention,
            }

    @dataclass(frozen=True, slots=True)
    class AcceptanceMeasure:
        measure_id: str
        output_id: str
        relation: str
        threshold: TypedQuantity

        def __post_init__(self) -> None:
            object.__setattr__(self, "measure_id", _vm_text(self.measure_id, "measure_id"))
            object.__setattr__(self, "output_id", _vm_text(self.output_id, "output_id"))
            if self.relation not in _VM_RELATIONS:
                raise MechanicsContractError("acceptance relation is unsupported.")
            if not isinstance(self.threshold, TypedQuantity):
                raise MechanicsContractError("threshold must be a TypedQuantity.")

        def to_mapping(self) -> dict[str, Any]:
            return {
                "measure_id": self.measure_id,
                "output_id": self.output_id,
                "relation": self.relation,
                "threshold": self.threshold.to_mapping(),
            }


# ---------------------------------------------------------------------------
# 2. DeslopX Receipt Contract Bindings (deslopx.evidence.receipt/v1)
# ---------------------------------------------------------------------------

DESLOPX_RECEIPT_SCHEMA = "deslopx.evidence.receipt/v1"
DEFAULT_PRODUCER = "openreynoldsx-federated-bridge/v1"
DEFAULT_CLAIM_CEILING = "openfoam_case_code_verified_not_hardware_qualified"
KELVIN_OFFSET = Decimal("273.15")

_SHA256_RE = re.compile(r"[0-9a-f]{64}\Z")
_EXECUTION_CLASSES = frozenset({"native", "formal", "analytical", "retained", "not-executed"})
_VERDICTS = frozenset({"passed", "failed", "inconclusive", "unavailable"})
_RECEIPT_KEYS = frozenset(
    {
        "schema",
        "scope",
        "receipt_sha256",
        "producer",
        "method",
        "input_manifest_sha256",
        "execution_class",
        "verdict",
        "claim_ceiling",
    }
)
_SCOPE_KEYS = frozenset({"project_id", "revision_id", "access_policy_ref"})


class BridgeContractError(ValueError):
    """Raised when an input, backend state, or receipt violates bridge invariants."""


def _dx_canonical_json(obj: Any) -> str:
    """Deterministic zero-float JSON matching deslopx.knowledge.schema.canonical_json."""

    def _check_no_floats(val: Any) -> None:
        if isinstance(val, float):
            raise BridgeContractError(
                f"Floating-point number {val!r} is forbidden in DeslopX evidence JSON; "
                "encode decimals as exact strings."
            )
        if isinstance(val, Mapping):
            for k, v in val.items():
                if not isinstance(k, str):
                    raise BridgeContractError("JSON object keys must be strings.")
                _check_no_floats(v)
        elif isinstance(val, (list, tuple)):
            for item in val:
                _check_no_floats(item)

    _check_no_floats(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def _dx_sha256(obj: Any) -> str:
    return hashlib.sha256(_dx_canonical_json(obj).encode("utf-8")).hexdigest()


def _dx_text(value: Any, label: str) -> None:
    if (
        type(value) is not str
        or not value
        or value != value.strip()
        or any(unicodedata.category(c) in {"Cc", "Cs"} for c in value)
    ):
        raise BridgeContractError(
            f"{label}: expected nonempty, unpadded text without control/surrogate characters."
        )


def validate_deslopx_receipt(record: Mapping[str, Any]) -> dict[str, Any]:
    """Validate exact deslopx.evidence.receipt/v1 schema (delegates to DeslopX if installed)."""
    try:
        from deslopx.knowledge.evidence.contracts import validate_record as _dx_validate

        concrete = dict(record)
        _dx_validate(concrete)
        _dx_canonical_json(concrete)
        return concrete
    except (ImportError, ModuleNotFoundError):
        pass

    if type(record) is not dict or set(record) != _RECEIPT_KEYS:
        raise BridgeContractError(f"receipt: expected exact keys {sorted(_RECEIPT_KEYS)}.")
    if record["schema"] != DESLOPX_RECEIPT_SCHEMA:
        raise BridgeContractError(f"receipt: expected schema {DESLOPX_RECEIPT_SCHEMA!r}.")
    scope = record["scope"]
    if type(scope) is not dict or set(scope) != _SCOPE_KEYS:
        raise BridgeContractError(f"scope: expected exact keys {sorted(_SCOPE_KEYS)}.")
    for k in _SCOPE_KEYS:
        _dx_text(scope[k], f"scope.{k}")
    for digest_key in ("receipt_sha256", "input_manifest_sha256"):
        val = record[digest_key]
        if type(val) is not str or _SHA256_RE.fullmatch(val) is None:
            raise BridgeContractError(f"{digest_key}: expected 64-char lowercase hex SHA-256.")
    for text_key in ("producer", "method", "claim_ceiling"):
        _dx_text(record[text_key], text_key)
    if record["execution_class"] not in _EXECUTION_CLASSES:
        raise BridgeContractError(f"execution_class: unsupported {record['execution_class']!r}.")
    if record["verdict"] not in _VERDICTS:
        raise BridgeContractError(f"verdict: unsupported {record['verdict']!r}.")
    if record["execution_class"] == "not-executed" and record["verdict"] in {"passed", "failed"}:
        raise BridgeContractError("receipt: unexecuted verification cannot declare passed/failed.")
    _dx_canonical_json(record)
    return record


# ---------------------------------------------------------------------------
# 3. OpenReynoldsX Backend & Verify Protocols
# ---------------------------------------------------------------------------

WORKSPACE_ROOT = "/work"
VERIFY_PASS = "pass"
VERIFY_FAIL = "FAIL"
VERIFY_NOT_DONE = "NOT DONE"
DEFAULT_VERIFY_CHECKS: tuple[str, ...] = (
    "solution",
    "mesh",
    "walls",
    "conservation",
    "settled",
    "grid",
)


class OpenReynoldsBackend(Protocol):
    """Structural protocol matching openreynolds.backend.base.Backend + close/shutdown."""

    def exec(
        self,
        cmd: str,
        cwd: str | None = None,
        timeout_s: int = 120,
        *,
        background: bool = False,
    ) -> Any: ...
    def put_tree(self, local_dir: Path, remote_dir: str) -> None: ...
    def get_tree(
        self,
        remote_paths: list[str],
        local_dir: Path,
        *,
        timeout: float = 300.0,
        max_attempts: int | None = None,
        via: str | None = None,
    ) -> list[Path]: ...
    def job_start(
        self,
        cmd: str,
        cwd: str | None = None,
        name: str | None = None,
        kill_on: list[str] | None = None,
    ) -> str: ...
    def job_status(self, job_id: str) -> Any: ...
    def job_kill(self, job_id: str, signal: str = "TERM") -> Any: ...
    def close(self) -> None: ...
    def shutdown(self) -> None: ...


VerifyCallable = Callable[..., dict[str, Any]]
RungsCallable = Callable[[list[Path], str | None], tuple[list[dict[str, Any]], list[str]]]


def _load_default_verify() -> tuple[VerifyCallable, RungsCallable]:
    from openreynolds.toolbox.verify import rungs as _or_rungs
    from openreynolds.toolbox.verify import verify as _or_verify

    return _or_verify, _or_rungs


@contextmanager
def managed_backend(
    mode: Literal["local", "docker"] = "local",
    *,
    root: str | Path | None = None,
    bashrc: str | None = None,
    image: str | None = None,
    docker: str | None = None,
    shutdown_on_exit: bool = True,
) -> Iterator[OpenReynoldsBackend]:
    """Instantiate LocalBackend or DockerBackend with deterministic teardown."""
    if mode == "local":
        from openreynolds.backend.local import LocalBackend

        backend: OpenReynoldsBackend = LocalBackend(root=root, bashrc=bashrc)
    elif mode == "docker":
        from openreynolds.backend.docker import DockerBackend

        backend = DockerBackend(root=root, image=image, docker=docker)
    else:
        raise BridgeContractError(f"Unsupported backend mode: {mode!r}")

    try:
        yield backend
    finally:
        try:
            backend.close()
        finally:
            if shutdown_on_exit:
                backend.shutdown()


# ---------------------------------------------------------------------------
# 4. Exact Decimal Helpers & VibeMechanica Evaluators
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class DeslopXScope:
    project_id: str
    revision_id: str
    access_policy_ref: str

    def __post_init__(self) -> None:
        _dx_text(self.project_id, "scope.project_id")
        _dx_text(self.revision_id, "scope.revision_id")
        _dx_text(self.access_policy_ref, "scope.access_policy_ref")

    def to_mapping(self) -> dict[str, str]:
        return {
            "project_id": self.project_id,
            "revision_id": self.revision_id,
            "access_policy_ref": self.access_policy_ref,
        }


@dataclass(frozen=True, slots=True)
class MeasureEvaluation:
    measure_id: str
    output_id: str
    relation: str
    passed: bool
    observed: TypedQuantity
    threshold: TypedQuantity
    signed_margin_decimal: str

    def to_mapping(self) -> dict[str, Any]:
        return {
            "measure_id": self.measure_id,
            "output_id": self.output_id,
            "relation": self.relation,
            "passed": self.passed,
            "observed": self.observed.to_mapping(),
            "threshold": self.threshold.to_mapping(),
            "signed_margin_decimal": self.signed_margin_decimal,
        }


def _exact_decimal(value: Decimal | int | float | str, label: str = "value") -> Decimal:
    if isinstance(value, bool):
        raise BridgeContractError(f"{label} cannot be a boolean.")
    if isinstance(value, Decimal):
        dec = value
    elif isinstance(value, int):
        dec = Decimal(value)
    elif isinstance(value, float):
        if not math.isfinite(value):
            raise BridgeContractError(f"{label} must be finite, got {value!r}.")
        dec = Decimal(str(value))
    elif isinstance(value, str):
        try:
            dec = Decimal(value.strip())
        except InvalidOperation as exc:
            raise BridgeContractError(f"{label} is not a valid decimal: {value!r}.") from exc
    else:
        raise BridgeContractError(f"{label} has unsupported numeric type {type(value).__name__}.")
    if not dec.is_finite():
        raise BridgeContractError(f"{label} must be finite, got {value!r}.")
    return dec


def format_exact_signed_decimal(value: Decimal | int | float | str, label: str = "value") -> str:
    """Format a finite signed Decimal without scientific notation or float drift."""
    dec = _exact_decimal(value, label)
    if dec == 0:
        return "0"
    sign = "-" if dec < 0 else ""
    mag = format(abs(dec).normalize(), "f")
    mag = mag.rstrip("0").rstrip(".") if "." in mag else mag
    return f"{sign}{mag or '0'}"


def build_observed_typed_quantity(
    output: RequestedOutput,
    raw_value: Decimal | int | float | str,
    *,
    negative_sign_conventions: frozenset[str] = frozenset(
        {"negative_direction", "signed_negative", "suction_negative", "compressive_negative"}
    ),
) -> TypedQuantity:
    """Bind a scalar CFD observation to a VibeMechanica TypedQuantity."""
    dec = _exact_decimal(raw_value, output.quantity_id)
    if output.sign_convention in negative_sign_conventions:
        aligned = -dec
    elif output.sign_convention == "magnitude":
        aligned = abs(dec)
    else:
        aligned = dec

    if aligned < 0:
        raise MechanicsContractError(
            f"Observed {output.quantity_id}={format_exact_signed_decimal(dec)} violates "
            f"nonnegative sign_convention {output.sign_convention!r}.",
            code="QUANTITY_SIGN_VIOLATION",
        )
    canon_str = format_exact_signed_decimal(aligned, output.quantity_id)
    return TypedQuantity(
        quantity_id=output.quantity_id,
        values=(canon_str,),
        unit_symbol=output.unit_symbol,
        frame_id=output.frame_id,
        basis_id=output.basis_id,
        sign_convention=output.sign_convention,
    )


def evaluate_acceptance_measure(
    measure: AcceptanceMeasure,
    output: RequestedOutput,
    observed: TypedQuantity,
) -> MeasureEvaluation:
    """Evaluate a VibeMechanica AcceptanceMeasure in exact Decimal arithmetic."""
    if measure.output_id != output.output_id:
        raise MechanicsContractError("Measure output_id does not match RequestedOutput.")
    expected_sig = (
        output.quantity_id,
        output.unit_symbol,
        output.frame_id,
        output.basis_id,
        output.sign_convention,
    )
    for label, qty in (("threshold", measure.threshold), ("observed", observed)):
        got_sig = (
            qty.quantity_id,
            qty.unit_symbol,
            qty.frame_id,
            qty.basis_id,
            qty.sign_convention,
        )
        if got_sig != expected_sig:
            raise MechanicsContractError(
                f"{label} metadata does not match RequestedOutput {output.output_id!r}."
            )
    if len(observed.values) != 1 or len(measure.threshold.values) != 1:
        raise MechanicsContractError("Scalar CFD acceptance evaluation requires 1-tuple values.")

    obs_dec = Decimal(observed.values[0])
    thr_dec = Decimal(measure.threshold.values[0])
    rel = measure.relation

    if rel == "less_than":
        passed = obs_dec < thr_dec
        margin = thr_dec - obs_dec
    elif rel == "less_or_equal":
        passed = obs_dec <= thr_dec
        margin = thr_dec - obs_dec
    elif rel == "greater_than":
        passed = obs_dec > thr_dec
        margin = obs_dec - thr_dec
    elif rel == "greater_or_equal":
        passed = obs_dec >= thr_dec
        margin = obs_dec - thr_dec
    elif rel == "equal":
        passed = obs_dec == thr_dec
        margin = -abs(obs_dec - thr_dec)
    else:
        raise MechanicsContractError(f"Unsupported relation: {rel!r}")

    return MeasureEvaluation(
        measure_id=measure.measure_id,
        output_id=measure.output_id,
        relation=rel,
        passed=passed,
        observed=observed,
        threshold=measure.threshold,
        signed_margin_decimal=format_exact_signed_decimal(margin, "margin"),
    )


# ---------------------------------------------------------------------------
# 5. Offline-Vendored OpenFOAM postProcessing CHT & Aero Extractors
#    (matches openreynolds/toolbox/results.py, grid.py, and heat.py)
# ---------------------------------------------------------------------------

_RESTART_SUFFIX_RE = re.compile(
    r"^(?P<stem>.+)_(?P<time>[-+]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][-+]?\d+)?)$"
)
_HEADER_GROUP_RE = re.compile(r"([A-Za-z0-9_]*)\(([^()]*)\)")
_FLUX_ALIASES: dict[str, tuple[str, ...]] = {
    "time": ("time",),
    "patch": ("patch", "patchname"),
    "min": ("min", "minimum"),
    "max": ("max", "maximum"),
    "integral": ("integral", "total", "sum"),
    "average": ("average", "mean", "avg"),
}


@dataclass(frozen=True, slots=True)
class CHTTemperatureSpec:
    """Extract settled patch or cellZone temperature from OpenFOAM postProcessing."""

    output: RequestedOutput
    series_column: str
    source_unit: Literal["K", "degC"] = "K"
    tail_rows: int | None = None


@dataclass(frozen=True, slots=True)
class CHTPressureDropSpec:
    """Extract settled upstream-minus-downstream pressure drop across two patches."""

    output: RequestedOutput
    upstream_series_column: str
    downstream_series_column: str
    kinematic_density_kg_m3: str | Decimal | None = None
    tail_rows: int | None = None


@dataclass(frozen=True, slots=True)
class CHTWallHeatFluxSpec:
    """Extract settled per-patch min/max/integral/average from wallHeatFlux.dat."""

    output: RequestedOutput
    patch: str
    metric: Literal["min", "max", "integral", "average"] = "integral"
    region: str | None = None
    tail_rows: int | None = None


CHTExtractionSpec = Union[CHTTemperatureSpec, CHTPressureDropSpec, CHTWallHeatFluxSpec]


def _split_header_names(comment_line: str) -> list[str]:
    """Normalize OpenFOAM .dat comment headers identically to results.split_header_names."""
    body = comment_line.lstrip("#").strip()
    if not body:
        return []

    def _expand(match: re.Match[str]) -> str:
        prefix = match.group(1)
        inner = [tok for tok in match.group(2).replace(",", " ").split() if tok]
        if not inner:
            return prefix
        if prefix:
            return " ".join(f"{prefix}_{tok}" for tok in inner)
        return " ".join(inner)

    prev = None
    cur = body
    while prev != cur:
        prev = cur
        cur = _HEADER_GROUP_RE.sub(_expand, cur)
    return [tok for tok in cur.split() if tok]


def _series_name_and_restart(dat_path: Path) -> tuple[str, Decimal | None]:
    m = _RESTART_SUFFIX_RE.match(dat_path.stem)
    if m:
        try:
            t_dec = Decimal(m.group("time"))
            if t_dec.is_finite():
                return f"{m.group('stem')}{dat_path.suffix}", t_dec
        except InvalidOperation:
            pass
    return dat_path.name, None


def _parse_time_dir(name: str) -> tuple[int, Decimal, str]:
    try:
        dec = Decimal(name)
        if dec.is_finite():
            return (0, dec, name)
    except InvalidOperation:
        pass
    return (1, Decimal(0), name)


def _discover_postprocessing_dat_files(
    case_dir: Path,
    *,
    max_file_bytes: int = 64 * 1024 * 1024,
) -> dict[str, list[Path]]:
    """Walk <case>/postProcessing symlink-safely and group files by <function>/<name>."""
    post_root = case_dir / "postProcessing"
    if post_root.is_symlink():
        raise BridgeContractError(f"Symlink postProcessing directory rejected: {post_root}")
    if not post_root.is_dir():
        return {}

    grouped: dict[str, list[Path]] = {}
    for root_str, dirnames, filenames in os.walk(post_root, followlinks=False):
        dirnames.sort()
        filenames.sort()
        root_p = Path(root_str)
        for d in dirnames:
            if (root_p / d).is_symlink():
                raise BridgeContractError(f"Symlink directory in postProcessing rejected: {root_p / d}")
        for fname in filenames:
            if not fname.endswith(".dat"):
                continue
            fpath = root_p / fname
            if fpath.is_symlink():
                raise BridgeContractError(f"Symlink .dat file rejected: {fpath}")
            st = fpath.stat(follow_symlinks=False)
            if st.st_size > max_file_bytes:
                raise BridgeContractError(f"postProcessing .dat exceeds byte limit: {fpath}")

            canon_name, _ = _series_name_and_restart(fpath)
            rel_parent = fpath.parent.relative_to(post_root)
            parts = rel_parent.parts
            if parts and _parse_time_dir(parts[-1])[0] == 0:
                func_prefix = "/".join(parts[:-1])
            else:
                func_prefix = "/".join(parts)
            series_key = f"{func_prefix}/{canon_name}" if func_prefix else canon_name
            grouped.setdefault(series_key, []).append(fpath)

    for key, paths in grouped.items():
        paths.sort(
            key=lambda p: (
                _parse_time_dir(p.parent.name),
                _series_name_and_restart(p)[1] or Decimal("-Infinity"),
                p.stat(follow_symlinks=False).st_mtime_ns,
                p.name,
            )
        )
    return grouped


def _split_series_and_column(spec: str) -> tuple[str | None, str]:
    norm = spec.strip().replace("\\", "/")
    if ":" in norm:
        series_part, col_part = norm.rsplit(":", 1)
        return (series_part.strip() or None, col_part.strip())
    return (None, norm)


def _match_column_index(columns: Sequence[str], target: str) -> int | None:
    for idx, col in enumerate(columns):
        if col == target:
            return idx
    target_low = target.lower()
    for idx, col in enumerate(columns):
        if col.lower() == target_low:
            return idx
    partial = [idx for idx, col in enumerate(columns) if target_low in col.lower()]
    return partial[0] if len(partial) == 1 else None


def _align_columns(header_names: Sequence[str], width: int) -> list[str]:
    if not header_names:
        return ["Time", *[f"c{i}" for i in range(1, width)]]
    if len(header_names) == width:
        return list(header_names)
    if width > 1 and len(header_names) > 1 and (width - 1) == 3 * (len(header_names) - 1):
        expanded = [header_names[0]]
        for name in header_names[1:]:
            expanded.extend((f"{name}_x", f"{name}_y", f"{name}_z"))
        return expanded
    if len(header_names) < width:
        return [*header_names, *[f"c{i}" for i in range(len(header_names), width)]]
    return list(header_names[:width])


def _read_stitched_numeric_history(paths: Sequence[Path]) -> tuple[list[str], list[list[Decimal]], int]:
    """Read numeric .dat files in order and drop rows superseded by restarts."""
    runs: list[tuple[Decimal | None, list[str], list[list[Decimal]]]] = []
    for path in paths:
        _, suffix_restart = _series_name_and_restart(path)
        t_kind, parent_time, _ = _parse_time_dir(path.parent.name)
        restart_pt = suffix_restart if suffix_restart is not None else (parent_time if t_kind == 0 else None)

        last_header: list[str] = []
        rows: list[list[Decimal]] = []
        for raw_line in path.read_text(encoding="utf-8").splitlines():
            stripped = raw_line.strip()
            if not stripped:
                continue
            if stripped.startswith("#"):
                if not rows:
                    after_hash = stripped.lstrip("#").strip()
                    if ":" in after_hash and len(after_hash.split(":", 1)[0].split()) <= 3:
                        continue
                    parsed_hdr = _split_header_names(stripped)
                    if parsed_hdr:
                        last_header = parsed_hdr
                continue
            tokens = stripped.replace("(", " ").replace(")", " ").replace(",", " ").split()
            if not tokens:
                continue
            dec_row: list[Decimal] = []
            valid = True
            for tok in tokens:
                try:
                    d = Decimal(tok)
                    if not d.is_finite():
                        valid = False
                        break
                    dec_row.append(d)
                except InvalidOperation:
                    valid = False
                    break
            if valid:
                if rows and len(dec_row) != len(rows[0]):
                    continue
                rows.append(dec_row)
        if rows:
            if restart_pt is None:
                restart_pt = rows[0][0]
            runs.append((restart_pt, _align_columns(last_header, len(rows[0])), rows))

    if not runs:
        return ([], [], 0)

    superseded = 0
    stitched: list[list[Decimal]] = []
    columns = runs[-1][1]
    for idx, (_, _, rows) in enumerate(runs):
        next_restarts = [r[0] for r in runs[idx + 1 :] if r[0] is not None]
        cutoff = min(next_restarts) if next_restarts else None
        for row in rows:
            if cutoff is not None and row[0] >= cutoff:
                superseded += 1
            else:
                stitched.append(row)
    return (columns, stitched, superseded)


def extract_postprocessing_series(
    case_dir: str | Path,
    series_column: str,
    *,
    tail_rows: int | None = None,
) -> dict[str, Any]:
    """Extract a settled exact-Decimal scalar from <case>/postProcessing/**/*.dat."""
    root = Path(case_dir).resolve(strict=True)
    wanted_series, wanted_col = _split_series_and_column(series_column)
    if not wanted_col:
        raise BridgeContractError(f"Empty column in series specification: {series_column!r}")

    all_series = _discover_postprocessing_dat_files(root)
    candidates: list[tuple[str, list[Path]]] = []
    for key, paths in sorted(all_series.items()):
        if wanted_series is None or wanted_series.lower() in key.lower():
            candidates.append((key, paths))

    matches: list[dict[str, Any]] = []
    for key, paths in candidates:
        columns, rows, superseded = _read_stitched_numeric_history(paths)
        if not rows:
            continue
        col_idx = _match_column_index(columns, wanted_col)
        if col_idx is None:
            continue
        n_avg = tail_rows if (tail_rows is not None and tail_rows >= 1) else max(1, len(rows) // 10)
        n_avg = min(n_avg, len(rows))
        window = [r[col_idx] for r in rows[-n_avg:]]
        mean_val = sum(window, Decimal(0)) / Decimal(len(window))
        matches.append(
            {
                "value": mean_val,
                "series": key,
                "column": columns[col_idx],
                "files": [p.relative_to(root).as_posix() for p in paths],
                "rows": len(rows),
                "rows_averaged": len(window),
                "superseded": superseded,
            }
        )

    if len(matches) != 1:
        return {
            "value": None,
            "series": wanted_series,
            "column": wanted_col,
            "note": "missing" if not matches else f"ambiguous ({len(matches)} series matched)",
        }
    return matches[0]


def extract_wall_heat_flux(
    case_dir: str | Path,
    *,
    patch: str,
    metric: Literal["min", "max", "integral", "average"] = "integral",
    region: str | None = None,
    tail_rows: int | None = None,
) -> dict[str, Any]:
    """Extract settled patch heat-flux metrics from wallHeatFlux.dat (with string patch column)."""
    if metric not in _FLUX_ALIASES or metric in {"time", "patch"}:
        raise BridgeContractError(f"Unsupported wallHeatFlux metric: {metric!r}")
    target_patch = patch.strip()
    if not target_patch:
        raise BridgeContractError("wallHeatFlux patch name must be nonempty.")

    root = Path(case_dir).resolve(strict=True)
    all_series = _discover_postprocessing_dat_files(root)
    matched_paths: list[Path] = []
    matched_key = ""
    for key, paths in sorted(all_series.items()):
        base_name = key.rsplit("/", 1)[-1].lower()
        if not base_name.startswith("wallheatflux"):
            continue
        if region is not None:
            prefix = key.split("/")[0].lower()
            if prefix != region.strip().lower():
                continue
        matched_key = key
        matched_paths.extend(paths)

    if not matched_paths:
        return {"value": None, "patch": target_patch, "metric": metric, "note": "missing"}

    runs: list[tuple[Decimal, list[tuple[Decimal, Decimal]]]] = []
    for path in matched_paths:
        _, suffix_restart = _series_name_and_restart(path)
        t_kind, parent_time, _ = _parse_time_dir(path.parent.name)
        restart_pt = suffix_restart if suffix_restart is not None else (parent_time if t_kind == 0 else None)
        col_map = {"time": 0, "patch": 1, "min": 2, "max": 3, "integral": 4}
        rows: list[tuple[Decimal, Decimal]] = []

        for raw_line in path.read_text(encoding="utf-8").splitlines():
            stripped = raw_line.strip()
            if not stripped:
                continue
            if stripped.startswith("#"):
                if not rows:
                    hdr = [h.lower() for h in _split_header_names(stripped)]
                    resolved: dict[str, int] = {}
                    for canonical_col, aliases in _FLUX_ALIASES.items():
                        for idx, token in enumerate(hdr):
                            if token in aliases:
                                resolved[canonical_col] = idx
                                break
                    if {"time", "patch"} <= set(resolved):
                        col_map = resolved
                continue
            tokens = stripped.split()
            req_idx = max(col_map.get("time", 0), col_map.get("patch", 1), col_map.get(metric, -1))
            if metric not in col_map or req_idx < 0 or len(tokens) <= req_idx:
                continue
            if tokens[col_map["patch"]] != target_patch:
                continue
            try:
                t_val = Decimal(tokens[col_map["time"]])
                m_val = Decimal(tokens[col_map[metric]])
            except InvalidOperation:
                continue
            if t_val.is_finite() and m_val.is_finite():
                rows.append((t_val, m_val))

        if rows:
            runs.append((restart_pt if restart_pt is not None else rows[0][0], rows))

    if not runs:
        return {"value": None, "patch": target_patch, "metric": metric, "note": "patch_not_found"}

    superseded = 0
    stitched: list[Decimal] = []
    for idx, (_, rows) in enumerate(runs):
        next_restarts = [r[0] for r in runs[idx + 1 :]]
        cutoff = min(next_restarts) if next_restarts else None
        for t_val, m_val in rows:
            if cutoff is not None and t_val >= cutoff:
                superseded += 1
            else:
                stitched.append(m_val)

    if not stitched:
        return {"value": None, "patch": target_patch, "metric": metric, "note": "empty_after_stitch"}

    n_avg = tail_rows if (tail_rows is not None and tail_rows >= 1) else max(1, len(stitched) // 10)
    n_avg = min(n_avg, len(stitched))
    window = stitched[-n_avg:]
    mean_val = sum(window, Decimal(0)) / Decimal(len(window))
    return {
        "value": mean_val,
        "series": matched_key,
        "patch": target_patch,
        "metric": metric,
        "files": [p.relative_to(root).as_posix() for p in matched_paths],
        "rows": len(stitched),
        "rows_averaged": len(window),
        "superseded": superseded,
    }


def _evaluate_cht_extraction(
    case_dir: Path,
    spec: CHTExtractionSpec,
) -> tuple[TypedQuantity | None, dict[str, Any]]:
    """Run one CHT extractor against the finest solved case and convert units."""
    if isinstance(spec, CHTTemperatureSpec):
        res = extract_postprocessing_series(case_dir, spec.series_column, tail_rows=spec.tail_rows)
        if res["value"] is None:
            return None, {"kind": "cht_temperature", "output_id": spec.output.output_id, **res}
        val: Decimal = res["value"]
        target_unit = spec.output.unit_symbol
        if spec.source_unit == "K" and target_unit in {"degC", "C"}:
            val = val - KELVIN_OFFSET
        elif spec.source_unit == "degC" and target_unit == "K":
            val = val + KELVIN_OFFSET
        elif not (
            (spec.source_unit == "K" and target_unit == "K")
            or (spec.source_unit == "degC" and target_unit in {"degC", "C"})
        ):
            raise BridgeContractError(
                f"Unsupported temperature unit conversion {spec.source_unit!r} -> {target_unit!r}"
            )
        qty = build_observed_typed_quantity(spec.output, val)
        return qty, {
            "kind": "cht_temperature",
            "output_id": spec.output.output_id,
            "series": res["series"],
            "column": res["column"],
            "source_unit": spec.source_unit,
            "target_unit": target_unit,
            "value_decimal": format_exact_signed_decimal(val, spec.output.quantity_id),
            "files": res["files"],
            "rows": res["rows"],
            "rows_averaged": res["rows_averaged"],
            "superseded": res["superseded"],
        }

    if isinstance(spec, CHTPressureDropSpec):
        up = extract_postprocessing_series(
            case_dir, spec.upstream_series_column, tail_rows=spec.tail_rows
        )
        dn = extract_postprocessing_series(
            case_dir, spec.downstream_series_column, tail_rows=spec.tail_rows
        )
        if up["value"] is None or dn["value"] is None:
            return None, {
                "kind": "cht_pressure_drop",
                "output_id": spec.output.output_id,
                "note": f"up={up.get('note', 'ok')}, down={dn.get('note', 'ok')}",
            }
        delta_p: Decimal = up["value"] - dn["value"]
        rho_str: str | None = None
        if spec.kinematic_density_kg_m3 is not None:
            rho = _exact_decimal(spec.kinematic_density_kg_m3, "kinematic_density_kg_m3")
            if rho <= 0:
                raise BridgeContractError("kinematic_density_kg_m3 must be strictly positive.")
            delta_p = delta_p * rho
            rho_str = format_exact_signed_decimal(rho, "rho")
        qty = build_observed_typed_quantity(spec.output, delta_p)
        return qty, {
            "kind": "cht_pressure_drop",
            "output_id": spec.output.output_id,
            "upstream_series": up["series"],
            "downstream_series": dn["series"],
            "kinematic_density_kg_m3": rho_str,
            "value_decimal": format_exact_signed_decimal(delta_p, spec.output.quantity_id),
            "upstream_rows_averaged": up["rows_averaged"],
            "downstream_rows_averaged": dn["rows_averaged"],
        }

    if isinstance(spec, CHTWallHeatFluxSpec):
        res = extract_wall_heat_flux(
            case_dir,
            patch=spec.patch,
            metric=spec.metric,
            region=spec.region,
            tail_rows=spec.tail_rows,
        )
        if res["value"] is None:
            return None, {"kind": "cht_wall_heat_flux", "output_id": spec.output.output_id, **res}
        val = res["value"]
        qty = build_observed_typed_quantity(spec.output, val)
        return qty, {
            "kind": "cht_wall_heat_flux",
            "output_id": spec.output.output_id,
            "series": res["series"],
            "patch": res["patch"],
            "metric": res["metric"],
            "value_decimal": format_exact_signed_decimal(val, spec.output.quantity_id),
            "files": res["files"],
            "rows": res["rows"],
            "rows_averaged": res["rows_averaged"],
            "superseded": res["superseded"],
        }

    raise BridgeContractError(f"Unsupported CHTExtractionSpec: {type(spec).__name__}")


# ---------------------------------------------------------------------------
# 6. Case Hashing, Backend Staging, and Main Bridge Entrypoint
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class OpenReynoldsBridgeResult:
    verdict: Literal["passed", "failed", "inconclusive", "unavailable"]
    execution_class: Literal["native", "retained", "not-executed"]
    deslopx_receipt: dict[str, Any]
    deslopx_receipt_record_sha256: str
    witness_payload: dict[str, Any]
    observed_quantities: dict[str, TypedQuantity]
    measure_evaluations: tuple[MeasureEvaluation, ...]
    verify_result: dict[str, Any] | None


def hash_case_ladder(
    cases: Sequence[str | Path], *, max_file_bytes: int = 64 * 1024 * 1024
) -> tuple[list[Path], dict[str, Any], str]:
    """Validate a mesh case ladder (finest first) without following symlinks and compute SHA-256."""
    if not cases:
        raise BridgeContractError("At least one OpenFOAM case directory is required.")
    resolved_cases: list[Path] = []
    seen_real: set[Path] = set()
    ladder_entries: list[dict[str, Any]] = []

    for idx, raw_case in enumerate(cases):
        p = Path(raw_case)
        if p.is_symlink():
            raise BridgeContractError(f"Symlink case directory rejected: {p}")
        if not p.exists() or not p.is_dir():
            raise BridgeContractError(f"Case directory unreadable or missing: {p}")
        real = p.resolve(strict=True)
        if real in seen_real:
            raise BridgeContractError(f"Duplicate case directory in mesh ladder: {p}")
        seen_real.add(real)
        resolved_cases.append(real)

        files_manifest: list[dict[str, Any]] = []
        for root_str, dirnames, filenames in os.walk(real, followlinks=False):
            dirnames.sort()
            filenames.sort()
            root_path = Path(root_str)
            for dname in dirnames:
                if (root_path / dname).is_symlink():
                    raise BridgeContractError(
                        f"Symlink subdirectory rejected in case: {root_path / dname}"
                    )
            for fname in filenames:
                fpath = root_path / fname
                if fpath.is_symlink():
                    raise BridgeContractError(f"Symlink file rejected in case: {fpath}")
                st = fpath.stat(follow_symlinks=False)
                if st.st_size > max_file_bytes:
                    raise BridgeContractError(
                        f"Case file exceeds byte limit ({max_file_bytes}): {fpath}"
                    )
                data = fpath.read_bytes()
                rel_posix = fpath.relative_to(real).as_posix()
                files_manifest.append(
                    {
                        "path": rel_posix,
                        "bytes": len(data),
                        "sha256": hashlib.sha256(data).hexdigest(),
                    }
                )
        ladder_entries.append(
            {
                "rung_index": idx,
                "label": real.name,
                "file_count": len(files_manifest),
                "files": files_manifest,
            }
        )

    manifest = {
        "schema": "openreynoldsx.input-manifest/v1",
        "case_count": len(ladder_entries),
        "cases": ladder_entries,
    }
    return resolved_cases, manifest, _dx_sha256(manifest)


def _stage_and_run_on_backend(
    backend: OpenReynoldsBackend,
    cases: list[Path],
    solve_commands: Sequence[str],
    output_staging_dir: Path,
    *,
    poll_interval_s: float = 0.25,
    job_timeout_s: float = 600.0,
) -> tuple[list[Path], list[dict[str, Any]]]:
    if solve_commands and len(solve_commands) not in {1, len(cases)}:
        raise BridgeContractError(
            "solve_commands must be empty, a single shared command, or one command per case rung."
        )
    output_staging_dir.mkdir(parents=True, exist_ok=True)
    remote_dirs: list[str] = []
    job_records: list[dict[str, Any]] = []

    for idx, case_dir in enumerate(cases):
        remote_dir = f"{WORKSPACE_ROOT}/bridge_rung_{idx:02d}_{case_dir.name}"
        backend.put_tree(case_dir, remote_dir)
        remote_dirs.append(remote_dir)

        if solve_commands:
            cmd = solve_commands[0] if len(solve_commands) == 1 else solve_commands[idx]
            job_id = backend.job_start(cmd, cwd=remote_dir, name=f"rung_{idx:02d}")
            deadline = time.monotonic() + job_timeout_s
            status = backend.job_status(job_id)
            while getattr(status, "status", None) == "running":
                if time.monotonic() >= deadline:
                    backend.job_kill(job_id, signal="TERM")
                    raise TimeoutError(f"Backend job {job_id!r} exceeded {job_timeout_s}s timeout.")
                time.sleep(poll_interval_s)
                status = backend.job_status(job_id)

            exit_code = getattr(status, "exit_code", None)
            end_reason = getattr(status, "end_reason", None)
            job_records.append(
                {
                    "rung_index": idx,
                    "job_id": str(job_id),
                    "status": str(getattr(status, "status", "unknown")),
                    "exit_code": 0 if exit_code == 0 else (int(exit_code) if isinstance(exit_code, int) else -1),
                    "end_reason": str(end_reason or ""),
                }
            )
            if exit_code != 0 or getattr(status, "status", None) != "exited":
                raise RuntimeError(
                    f"Solver job {job_id!r} on {remote_dir} terminated with "
                    f"status={getattr(status, 'status', None)!r}, exit_code={exit_code!r}."
                )

    pulled = backend.get_tree(remote_dirs, output_staging_dir)
    if len(pulled) != len(cases):
        raise RuntimeError("Backend get_tree did not return all staged case directories.")
    return [Path(p).resolve(strict=True) for p in pulled], job_records


def run_and_verify_cfd_contract(
    cases: Sequence[str | Path],
    *,
    scope: DeslopXScope,
    quantity: str | None = None,
    requested_output: RequestedOutput | None = None,
    cht_extractions: Sequence[CHTExtractionSpec] = (),
    extra_outputs: Mapping[str, tuple[RequestedOutput, Decimal | int | float | str]] | None = None,
    acceptance_measures: Sequence[AcceptanceMeasure] = (),
    published_reference: float | None = None,
    within_pct: float = 5.0,
    required_checks: tuple[str, ...] | None = None,
    backend: OpenReynoldsBackend | None = None,
    backend_label: Literal["local", "docker", "retained"] = "retained",
    solve_commands: Sequence[str] = (),
    output_staging_dir: str | Path | None = None,
    job_timeout_s: float = 600.0,
    poll_interval_s: float = 0.25,
    verify_fn: VerifyCallable | None = None,
    rungs_fn: RungsCallable | None = None,
    producer: str = DEFAULT_PRODUCER,
    claim_ceiling: str = DEFAULT_CLAIM_CEILING,
) -> OpenReynoldsBridgeResult:
    """Execute (optional) and verify an OpenFOAM case ladder into VibeMechanica & DeslopX records."""
    method_tag = f"openreynolds.toolbox.verify/v0.6.0+{backend_label}"
    try:
        resolved_cases, input_manifest, input_manifest_sha256 = hash_case_ladder(cases)
    except BridgeContractError as exc:
        witness = {
            "schema": "openreynoldsx.witness/v1",
            "error": str(exc),
            "stage": "input_admission",
        }
        empty_input_sha = _dx_sha256({"unreadable_cases": [str(c) for c in cases]})
        receipt = validate_deslopx_receipt(
            {
                "schema": DESLOPX_RECEIPT_SCHEMA,
                "scope": scope.to_mapping(),
                "receipt_sha256": _dx_sha256(witness),
                "producer": producer,
                "method": method_tag,
                "input_manifest_sha256": empty_input_sha,
                "execution_class": "not-executed",
                "verdict": "unavailable",
                "claim_ceiling": claim_ceiling,
            }
        )
        return OpenReynoldsBridgeResult(
            verdict="unavailable",
            execution_class="not-executed",
            deslopx_receipt=receipt,
            deslopx_receipt_record_sha256=_dx_sha256(receipt),
            witness_payload=witness,
            observed_quantities={},
            measure_evaluations=(),
            verify_result=None,
        )

    execution_class: Literal["native", "retained", "not-executed"] = (
        "native" if backend is not None else "retained"
    )
    job_records: list[dict[str, Any]] = []
    target_cases = resolved_cases

    if backend is not None:
        if output_staging_dir is None:
            raise BridgeContractError("output_staging_dir is required when backend is supplied.")
        try:
            target_cases, job_records = _stage_and_run_on_backend(
                backend,
                resolved_cases,
                solve_commands,
                Path(output_staging_dir),
                poll_interval_s=poll_interval_s,
                job_timeout_s=job_timeout_s,
            )
        except TimeoutError as exc:
            witness = {
                "schema": "openreynoldsx.witness/v1",
                "error": str(exc),
                "stage": "backend_timeout",
                "input_manifest": input_manifest,
            }
            receipt = validate_deslopx_receipt(
                {
                    "schema": DESLOPX_RECEIPT_SCHEMA,
                    "scope": scope.to_mapping(),
                    "receipt_sha256": _dx_sha256(witness),
                    "producer": producer,
                    "method": method_tag,
                    "input_manifest_sha256": input_manifest_sha256,
                    "execution_class": "native",
                    "verdict": "unavailable",
                    "claim_ceiling": claim_ceiling,
                }
            )
            return OpenReynoldsBridgeResult(
                verdict="unavailable",
                execution_class="native",
                deslopx_receipt=receipt,
                deslopx_receipt_record_sha256=_dx_sha256(receipt),
                witness_payload=witness,
                observed_quantities={},
                measure_evaluations=(),
                verify_result=None,
            )
        except Exception as exc:
            witness = {
                "schema": "openreynoldsx.witness/v1",
                "error": str(exc),
                "stage": "backend_execution",
                "jobs": job_records,
                "input_manifest": input_manifest,
            }
            receipt = validate_deslopx_receipt(
                {
                    "schema": DESLOPX_RECEIPT_SCHEMA,
                    "scope": scope.to_mapping(),
                    "receipt_sha256": _dx_sha256(witness),
                    "producer": producer,
                    "method": method_tag,
                    "input_manifest_sha256": input_manifest_sha256,
                    "execution_class": "native",
                    "verdict": "failed" if job_records else "unavailable",
                    "claim_ceiling": claim_ceiling,
                }
            )
            return OpenReynoldsBridgeResult(
                verdict=receipt["verdict"],
                execution_class="native",
                deslopx_receipt=receipt,
                deslopx_receipt_record_sha256=_dx_sha256(receipt),
                witness_payload=witness,
                observed_quantities={},
                measure_evaluations=(),
                verify_result=None,
            )

    if verify_fn is None or rungs_fn is None:
        default_verify, default_rungs = _load_default_verify()
        verify_fn = verify_fn or default_verify
        rungs_fn = rungs_fn or default_rungs

    req_tuple = tuple(required_checks) if required_checks is not None else DEFAULT_VERIFY_CHECKS
    allowed_checks = set(DEFAULT_VERIFY_CHECKS) | {"reference"}
    if any(c not in allowed_checks for c in req_tuple):
        unknown = sorted(set(req_tuple) - allowed_checks)
        witness = {
            "schema": "openreynoldsx.witness/v1",
            "error": f"Unknown required verify check(s): {unknown}",
            "stage": "verify_configuration",
        }
        exec_cls: Literal["native", "retained", "not-executed"] = (
            "native" if job_records else "not-executed"
        )
        receipt = validate_deslopx_receipt(
            {
                "schema": DESLOPX_RECEIPT_SCHEMA,
                "scope": scope.to_mapping(),
                "receipt_sha256": _dx_sha256(witness),
                "producer": producer,
                "method": method_tag,
                "input_manifest_sha256": input_manifest_sha256,
                "execution_class": exec_cls,
                "verdict": "unavailable",
                "claim_ceiling": claim_ceiling,
            }
        )
        return OpenReynoldsBridgeResult(
            verdict="unavailable",
            execution_class=exec_cls,
            deslopx_receipt=receipt,
            deslopx_receipt_record_sha256=_dx_sha256(receipt),
            witness_payload=witness,
            observed_quantities={},
            measure_evaluations=(),
            verify_result=None,
        )

    found = verify_fn(
        target_cases,
        quantity=quantity,
        published=published_reference,
        within=within_pct,
        required=req_tuple,
    )
    rung_rows, dropped_rungs = rungs_fn(target_cases, quantity) if quantity else ([], [])

    outputs_by_id: dict[str, RequestedOutput] = {}
    observed_by_output_id: dict[str, TypedQuantity] = {}
    cht_records: list[dict[str, Any]] = []
    missing_output_observation = False

    if requested_output is not None:
        outputs_by_id[requested_output.output_id] = requested_output
        if rung_rows and "value" in rung_rows[0]:
            observed_by_output_id[requested_output.output_id] = build_observed_typed_quantity(
                requested_output, rung_rows[0]["value"]
            )
        else:
            missing_output_observation = True

    for cht_spec in cht_extractions:
        out_id = cht_spec.output.output_id
        if out_id in outputs_by_id:
            raise MechanicsContractError(f"Duplicate RequestedOutput ID in CHT specs: {out_id!r}.")
        outputs_by_id[out_id] = cht_spec.output
        obs_qty, cht_meta = _evaluate_cht_extraction(target_cases[0], cht_spec)
        cht_records.append(cht_meta)
        if obs_qty is None:
            missing_output_observation = True
        else:
            observed_by_output_id[out_id] = obs_qty

    if extra_outputs:
        for out_id, (out_spec, raw_scalar) in extra_outputs.items():
            if out_spec.output_id != out_id:
                raise MechanicsContractError("extra_outputs key must equal RequestedOutput.output_id.")
            if out_id in outputs_by_id:
                raise MechanicsContractError(f"Duplicate RequestedOutput ID: {out_id!r}.")
            outputs_by_id[out_id] = out_spec
            observed_by_output_id[out_id] = build_observed_typed_quantity(out_spec, raw_scalar)

    evaluations: list[MeasureEvaluation] = []
    for measure in acceptance_measures:
        if measure.output_id not in outputs_by_id:
            raise MechanicsContractError(
                f"AcceptanceMeasure {measure.measure_id!r} references undeclared output {measure.output_id!r}."
            )
        if measure.output_id not in observed_by_output_id:
            missing_output_observation = True
            continue
        evaluations.append(
            evaluate_acceptance_measure(
                measure,
                outputs_by_id[measure.output_id],
                observed_by_output_id[measure.output_id],
            )
        )

    checks_by_name = {c["check"]: c["status"] for c in found.get("checks", [])}
    required_list = list(found.get("required", list(req_tuple)))

    any_verify_fail = any(checks_by_name.get(name) == VERIFY_FAIL for name in required_list)
    any_verify_not_done = any(
        checks_by_name.get(name) != VERIFY_PASS and checks_by_name.get(name) != VERIFY_FAIL
        for name in required_list
    )
    any_measure_fail = any(not ev.passed for ev in evaluations)

    if any_verify_fail or any_measure_fail:
        verdict: Literal["passed", "failed", "inconclusive", "unavailable"] = "failed"
    elif any_verify_not_done or missing_output_observation or not bool(found.get("verified", False)):
        verdict = "inconclusive"
    else:
        verdict = "passed"

    serialized_rungs = [
        {
            "label": str(r["label"]),
            "cells": int(r["cells"]),
            "rows": int(r["rows"]),
            "rows_averaged": int(r["rows_averaged"]),
            "h_decimal": format_exact_signed_decimal(r["h"], "h"),
            "value_decimal": format_exact_signed_decimal(r["value"], "value"),
        }
        for r in rung_rows
    ]

    witness_payload: dict[str, Any] = {
        "schema": "openreynoldsx.witness/v1",
        "case": str(found.get("case", str(target_cases[0]))),
        "quantity": found.get("quantity"),
        "verified": bool(found.get("verified", False)),
        "required": [str(x) for x in required_list],
        "missing": [str(x) for x in found.get("missing", [])],
        "checks": [
            {"check": str(c["check"]), "status": str(c["status"]), "said": str(c["said"])}
            for c in found.get("checks", [])
        ],
        "rungs": serialized_rungs,
        "dropped_rungs": [str(d) for d in dropped_rungs],
        "cht_extractions": cht_records,
        "jobs": job_records,
        "published_reference_decimal": (
            format_exact_signed_decimal(published_reference, "published_reference")
            if published_reference is not None
            else None
        ),
        "within_pct_decimal": format_exact_signed_decimal(within_pct, "within_pct"),
        "observed_quantities": {
            k: v.to_mapping() for k, v in sorted(observed_by_output_id.items())
        },
        "acceptance_evaluations": [ev.to_mapping() for ev in evaluations],
    }

    receipt = validate_deslopx_receipt(
        {
            "schema": DESLOPX_RECEIPT_SCHEMA,
            "scope": scope.to_mapping(),
            "receipt_sha256": _dx_sha256(witness_payload),
            "producer": producer,
            "method": method_tag,
            "input_manifest_sha256": input_manifest_sha256,
            "execution_class": execution_class,
            "verdict": verdict,
            "claim_ceiling": claim_ceiling,
        }
    )

    return OpenReynoldsBridgeResult(
        verdict=verdict,
        execution_class=execution_class,
        deslopx_receipt=receipt,
        deslopx_receipt_record_sha256=_dx_sha256(receipt),
        witness_payload=witness_payload,
        observed_quantities=observed_by_output_id,
        measure_evaluations=tuple(evaluations),
        verify_result=found,
    )


# ---------------------------------------------------------------------------
# 7. CLI Gate Entrypoint
# ---------------------------------------------------------------------------


def _parse_cht_temp_arg(raw: str) -> tuple[CHTTemperatureSpec, AcceptanceMeasure]:
    """Parse OUTPUT_ID=SERIES:COL@SOURCE_UNIT->TARGET_UNIT<=MAX_DEC."""
    m = re.fullmatch(
        r"([A-Za-z0-9._:+/-]+)=(.+)@(K|degC)->(K|degC)<=(.+)",
        raw.strip(),
    )
    if not m:
        raise BridgeContractError(
            f"Invalid --cht-temp spec {raw!r}; expected OUT_ID=SERIES:COL@K->degC<=MAX"
        )
    out_id, series_col, src_u, dst_u, ceiling_str = m.groups()
    canon_ceil = format_exact_signed_decimal(ceiling_str, "temperature ceiling")
    out = RequestedOutput(
        output_id=out_id,
        quantity_id="temperature",
        selector_id=None,
        reduction="maximum",
        unit_symbol=dst_u,
        frame_id="enclosure_frame",
        basis_id="scalar",
        sign_convention="nonnegative",
    )
    measure = AcceptanceMeasure(
        measure_id=f"am_{out_id}",
        output_id=out_id,
        relation="less_or_equal",
        threshold=TypedQuantity(
            quantity_id="temperature",
            values=(canon_ceil,),
            unit_symbol=dst_u,
            frame_id="enclosure_frame",
            basis_id="scalar",
            sign_convention="nonnegative",
        ),
    )
    return CHTTemperatureSpec(output=out, series_column=series_col, source_unit=src_u), measure  # type: ignore[arg-type]


def _parse_pressure_drop_arg(raw: str) -> tuple[CHTPressureDropSpec, AcceptanceMeasure]:
    """Parse OUTPUT_ID=UP_SERIES:COL-DOWN_SERIES:COL[@rho=RHO]<=MAX_PA."""
    m = re.fullmatch(
        r"([A-Za-z0-9._:+/-]+)=([^@<]+)-([^@<]+)(?:@rho=([0-9.]+))?<=(.+)",
        raw.strip(),
    )
    if not m:
        raise BridgeContractError(
            f"Invalid --pressure-drop spec {raw!r}; expected OUT_ID=UP:COL-DOWN:COL[@rho=DENS]<=MAX_PA"
        )
    out_id, up_col, dn_col, rho_raw, ceiling_str = m.groups()
    canon_ceil = format_exact_signed_decimal(ceiling_str, "pressure_drop ceiling")
    out = RequestedOutput(
        output_id=out_id,
        quantity_id="pressure_drop",
        selector_id=None,
        reduction="mean",
        unit_symbol="Pa",
        frame_id="enclosure_frame",
        basis_id="scalar",
        sign_convention="positive_drop",
    )
    measure = AcceptanceMeasure(
        measure_id=f"am_{out_id}",
        output_id=out_id,
        relation="less_or_equal",
        threshold=TypedQuantity(
            quantity_id="pressure_drop",
            values=(canon_ceil,),
            unit_symbol="Pa",
            frame_id="enclosure_frame",
            basis_id="scalar",
            sign_convention="positive_drop",
        ),
    )
    return (
        CHTPressureDropSpec(
            output=out,
            upstream_series_column=up_col.strip(),
            downstream_series_column=dn_col.strip(),
            kinematic_density_kg_m3=rho_raw,
        ),
        measure,
    )


def _write_exclusive_json(path: Path, payload: Mapping[str, Any]) -> None:
    if path.exists() or path.is_symlink():
        raise BridgeContractError(f"Refusing to overwrite existing output artifact: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(_dx_canonical_json(payload) + "\n", encoding="utf-8")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify an OpenReynoldsX case ladder into VibeMechanica & DeslopX receipts."
    )
    parser.add_argument("cases", nargs="+", help="OpenFOAM case ladder (finest first).")
    parser.add_argument("--project-id", required=True)
    parser.add_argument("--revision-id", required=True)
    parser.add_argument("--access-policy-ref", default="internal/federated-v1")
    parser.add_argument("--quantity", default=None, help="Primary verify quantity (e.g. max_T or Cd).")
    parser.add_argument("--published-reference", type=float, default=None)
    parser.add_argument("--within-pct", type=float, default=5.0)
    parser.add_argument("--require", nargs="*", default=None)
    parser.add_argument("--backend", choices=("retained", "local", "docker"), default="retained")
    parser.add_argument("--docker-image", default=None)
    parser.add_argument("--solve-cmd", action="append", default=[])
    parser.add_argument("--staging-dir", default=None)
    parser.add_argument("--cht-temp", action="append", default=[])
    parser.add_argument("--pressure-drop", action="append", default=[])
    parser.add_argument("--out-receipt", type=Path, required=True)
    parser.add_argument("--out-witness", type=Path, default=None)

    args = parser.parse_args(argv)
    try:
        scope = DeslopXScope(
            project_id=args.project_id,
            revision_id=args.revision_id,
            access_policy_ref=args.access_policy_ref,
        )
        cht_specs: list[CHTExtractionSpec] = []
        measures: list[AcceptanceMeasure] = []
        for raw_t in args.cht_temp:
            t_spec, t_am = _parse_cht_temp_arg(raw_t)
            cht_specs.append(t_spec)
            measures.append(t_am)
        for raw_dp in args.pressure_drop:
            p_spec, p_am = _parse_pressure_drop_arg(raw_dp)
            cht_specs.append(p_spec)
            measures.append(p_am)

        req_checks = tuple(args.require) if args.require is not None else None

        if args.backend == "retained":
            res = run_and_verify_cfd_contract(
                args.cases,
                scope=scope,
                quantity=args.quantity,
                cht_extractions=cht_specs,
                acceptance_measures=measures,
                published_reference=args.published_reference,
                within_pct=args.within_pct,
                required_checks=req_checks,
                backend=None,
                backend_label="retained",
            )
        else:
            if not args.staging_dir:
                raise BridgeContractError("--staging-dir is required for --backend local|docker.")
            with managed_backend(args.backend, image=args.docker_image, shutdown_on_exit=True) as be:
                res = run_and_verify_cfd_contract(
                    args.cases,
                    scope=scope,
                    quantity=args.quantity,
                    cht_extractions=cht_specs,
                    acceptance_measures=measures,
                    published_reference=args.published_reference,
                    within_pct=args.within_pct,
                    required_checks=req_checks,
                    backend=be,
                    backend_label=args.backend,
                    solve_commands=args.solve_cmd,
                    output_staging_dir=args.staging_dir,
                )

        _write_exclusive_json(args.out_receipt, res.deslopx_receipt)
        if args.out_witness is not None:
            _write_exclusive_json(args.out_witness, res.witness_payload)

    except (BridgeContractError, MechanicsContractError) as exc:
        print(json.dumps({"error": str(exc)}, sort_keys=True), file=sys.stderr)
        return 2

    if res.verdict == "passed":
        return 0
    if res.verdict == "unavailable":
        return 2
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
