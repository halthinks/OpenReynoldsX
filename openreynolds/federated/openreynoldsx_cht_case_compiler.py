"""Offline OpenFOAM v2512 two-mesh CHT case compiler for OpenReynoldsX.

Compiles a STEP Part-21 assembly path and a JSON component-power / airflow
specification into deterministic ``fine`` and ``coarse`` multi-region OpenFOAM
(``chtMultiRegionSimpleFoam``) case directories wired 1-to-1 for
``openreynoldsx_federated_bridge.py`` and ``openreynolds/toolbox/verify.py``.

Upstream ``openreynolds/toolbox/conjugate.py`` provides 1D analytical conduction
helpers only and notes that OpenReynolds has no ``chtMultiRegionFoam`` /
``chtMultiRegionSimpleFoam`` template yet. This module supplies that deterministic,
zero-LLM, 100% offline case emitter using Python 3.10+ stdlib only.
"""

from __future__ import annotations

import argparse
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation, ROUND_CEILING
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import sys
from typing import Any, Literal

KELVIN_OFFSET = Decimal("273.15")
MIN_REFINEMENT_RATIO = Decimal("1.1")
DEFAULT_REFINEMENT_RATIO = Decimal("1.35")
MAX_STEP_BYTES = 128 * 1024 * 1024
MAX_SPEC_BYTES = 2 * 1024 * 1024

# Strict OpenFOAM identifier guard: blocks ';', '{}', '$', '/', comments, whitespace
_OF_IDENT_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_]{0,63}$")
_BRIDGE_ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:+/-]{0,127}$")


class CHTCompilerError(ValueError):
    """Raised when a STEP file, CHT spec, or target directory violates compiler invariants."""


def _load_bridge_module() -> Any:
    for _key in ("openreynolds.federated.openreynoldsx_federated_bridge", "openreynoldsx_federated_bridge"):
        if _key in sys.modules:
            return sys.modules[_key]
    here = Path(__file__).resolve().parent
    candidates = (
        here / "openreynoldsx_federated_bridge.py",
        here.parent / "openreynolds" / "federated" / "openreynoldsx_federated_bridge.py",
        here.parent / "openreynolds" / "toolbox" / "openreynoldsx_federated_bridge.py",
    )
    for cand in candidates:
        if cand.is_file():
            spec = importlib.util.spec_from_file_location("openreynoldsx_federated_bridge", cand)
            if spec and spec.loader:
                mod = importlib.util.module_from_spec(spec)
                sys.modules["openreynoldsx_federated_bridge"] = mod
                spec.loader.exec_module(mod)
                return mod
    from openreynolds.federated import openreynoldsx_federated_bridge as mod

    return mod


# ---------------------------------------------------------------------------
# 1. Exact Decimal, Identifier, and Symlink-Safe File Validation
# ---------------------------------------------------------------------------


def _require_of_ident(value: Any, label: str) -> str:
    if not isinstance(value, str) or not _OF_IDENT_RE.fullmatch(value):
        raise CHTCompilerError(
            f"{label} must be a safe OpenFOAM identifier matching {_OF_IDENT_RE.pattern!r}, got {value!r}."
        )
    return value


def _require_bridge_id(value: Any, label: str) -> str:
    if not isinstance(value, str) or not _BRIDGE_ID_RE.fullmatch(value):
        raise CHTCompilerError(f"{label} is not a valid contract identifier: {value!r}.")
    return value


def _dec(value: Any, label: str, *, positive: bool = False, nonnegative: bool = False) -> Decimal:
    if isinstance(value, bool) or value is None:
        raise CHTCompilerError(f"{label} must be a finite number, got {value!r}.")
    if isinstance(value, Decimal):
        d = value
    elif isinstance(value, int):
        d = Decimal(value)
    elif isinstance(value, float):
        if not math.isfinite(value):
            raise CHTCompilerError(f"{label} must be finite, got {value!r}.")
        d = Decimal(str(value))
    elif isinstance(value, str):
        stripped = value.strip()
        if not stripped:
            raise CHTCompilerError(f"{label} must be non-empty.")
        try:
            d = Decimal(stripped)
        except InvalidOperation as exc:
            raise CHTCompilerError(f"{label} is not a valid decimal: {value!r}.") from exc
    else:
        raise CHTCompilerError(f"{label} has unsupported type {type(value).__name__}.")
    if not d.is_finite():
        raise CHTCompilerError(f"{label} must be finite, got {value!r}.")
    if positive and d <= 0:
        raise CHTCompilerError(f"{label} must be > 0, got {d}.")
    if nonnegative and d < 0:
        raise CHTCompilerError(f"{label} must be >= 0, got {d}.")
    return d


def _fmt_dec(d: Decimal) -> str:
    if d == 0:
        return "0"
    sign = "-" if d < 0 else ""
    mag = format(abs(d).normalize(), "f")
    mag = mag.rstrip("0").rstrip(".") if "." in mag else mag
    return f"{sign}{mag or '0'}"


def _canonical_json(obj: Any) -> str:
    def _no_float(v: Any) -> None:
        if isinstance(v, float):
            raise CHTCompilerError(f"Forbidden float {v!r} in canonical JSON.")
        if isinstance(v, Mapping):
            for k, val in v.items():
                if not isinstance(k, str):
                    raise CHTCompilerError("JSON keys must be strings.")
                _no_float(val)
        elif isinstance(v, (list, tuple)):
            for item in v:
                _no_float(item)

    _no_float(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _read_regular_nofollow(path: Path, *, max_bytes: int, label: str) -> bytes:
    if path.is_symlink():
        raise CHTCompilerError(f"{label} must not be a symlink: {path}")
    if not path.exists():
        raise CHTCompilerError(f"{label} does not exist: {path}")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_BINARY", 0)
    fd = os.open(path, flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise CHTCompilerError(f"{label} must be a regular file: {path}")
        if st.st_size == 0:
            raise CHTCompilerError(f"{label} is empty: {path}")
        if st.st_size > max_bytes:
            raise CHTCompilerError(f"{label} exceeds {max_bytes}-byte limit: {path}")
        with os.fdopen(fd, "rb") as f:
            fd = -1
            data = f.read(max_bytes + 1)
    finally:
        if fd >= 0:
            os.close(fd)
    if len(data) > max_bytes:
        raise CHTCompilerError(f"{label} exceeds {max_bytes}-byte limit: {path}")
    return data


def validate_step_part21_bytes(raw: bytes, label: str = "STEP file") -> str:
    """Verify bounded ISO-10303-21 lexical envelope and return SHA-256 hex digest."""
    if b"\x00" in raw:
        raise CHTCompilerError(f"{label} contains NUL bytes; expected ISO-10303-21 text.")
    head = raw[:4096].lstrip()
    if not head.startswith(b"ISO-10303-21;"):
        raise CHTCompilerError(f"{label} missing leading 'ISO-10303-21;' Part-21 signature.")
    if b"HEADER;" not in raw or b"DATA;" not in raw or b"END-ISO-10303-21;" not in raw[-4096:]:
        raise CHTCompilerError(
            f"{label} missing required HEADER;/DATA;/END-ISO-10303-21; sections."
        )
    return _sha256_bytes(raw)


def parse_strict_spec_json(raw: bytes) -> dict[str, Any]:
    def _unique_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        out: dict[str, Any] = {}
        for k, v in pairs:
            if k in out:
                raise CHTCompilerError(f"Duplicate JSON key in CHT spec: {k!r}")
            out[k] = v
        return out

    def _bad_const(tok: str) -> Any:
        raise CHTCompilerError(f"Non-finite JSON constant in CHT spec: {tok!r}")

    try:
        parsed = json.loads(
            raw.decode("utf-8"),
            object_pairs_hook=_unique_pairs,
            parse_float=Decimal,
            parse_constant=_bad_const,
        )
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise CHTCompilerError(f"Invalid UTF-8 JSON in CHT spec: {exc}") from exc
    if not isinstance(parsed, dict):
        raise CHTCompilerError("CHT spec root must be a JSON object.")
    return parsed


# ---------------------------------------------------------------------------
# 2. Typed Input Specification Dataclasses
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class SolidHeatSourceSpec:
    region_id: str
    power_w: Decimal
    kappa_w_mk: Decimal
    rho_kg_m3: Decimal
    cp_j_kgk: Decimal
    max_temp_c: Decimal
    monitor_mode: Literal["vol_max", "patch_max"] = "vol_max"
    monitor_patch: str | None = None
    tim_thickness_m: Decimal | None = None
    tim_kappa_w_mk: Decimal | None = None
    selector_id: str | None = None


@dataclass(frozen=True, slots=True)
class AirflowDomainSpec:
    bbox_min_m: tuple[Decimal, Decimal, Decimal]
    bbox_max_m: tuple[Decimal, Decimal, Decimal]
    coarse_cells: tuple[int, int, int]
    inlet_patch: str
    outlet_patch: str
    wall_patch: str
    ambient_temp_c: Decimal
    inlet_flow_m3_s: Decimal | None
    inlet_velocity_xyz_m_s: tuple[Decimal, Decimal, Decimal] | None
    max_pressure_drop_pa: Decimal
    turbulence: Literal["laminar", "kOmegaSST"]
    fluid_mol_weight_g_mol: Decimal
    fluid_cp_j_kgk: Decimal
    fluid_mu_pa_s: Decimal
    fluid_pr: Decimal
    end_time: int
    write_interval: int


@dataclass(frozen=True, slots=True)
class CHTStudySpec:
    study_id: str
    project_id: str
    revision_id: str
    access_policy_ref: str
    airflow: AirflowDomainSpec
    components: tuple[SolidHeatSourceSpec, ...]


def load_cht_study_spec(data: Mapping[str, Any]) -> CHTStudySpec:
    study_id = _require_of_ident(data.get("study_id", "pcb_enclosure_cht"), "study_id")
    project_id = _require_bridge_id(data.get("project_id", "textpcb"), "project_id")
    revision_id = _require_bridge_id(data.get("revision_id", "working"), "revision_id")
    access_policy_ref = _require_bridge_id(
        data.get("access_policy_ref", "internal/federated-v1"), "access_policy_ref"
    )

    af_raw = data.get("airflow")
    if not isinstance(af_raw, Mapping):
        raise CHTCompilerError("CHT spec requires an 'airflow' object.")

    bmin_raw = af_raw.get("bbox_min_m")
    bmax_raw = af_raw.get("bbox_max_m")
    if (
        not isinstance(bmin_raw, list)
        or not isinstance(bmax_raw, list)
        or len(bmin_raw) != 3
        or len(bmax_raw) != 3
    ):
        raise CHTCompilerError("airflow.bbox_min_m and bbox_max_m must be 3-element arrays.")
    bmin = tuple(_dec(bmin_raw[i], f"bbox_min_m[{i}]") for i in range(3))
    bmax = tuple(_dec(bmax_raw[i], f"bbox_max_m[{i}]") for i in range(3))
    for axis, (lo, hi) in zip(("x", "y", "z"), zip(bmin, bmax)):
        if hi <= lo:
            raise CHTCompilerError(f"Inverted or zero domain span on {axis}-axis: {lo} >= {hi}.")

    cc_raw = af_raw.get("coarse_cells", [20, 20, 12])
    if not isinstance(cc_raw, list) or len(cc_raw) != 3:
        raise CHTCompilerError("airflow.coarse_cells must be a 3-element integer array.")
    coarse_cells: list[int] = []
    for i, c in enumerate(cc_raw):
        if isinstance(c, bool) or not isinstance(c, int) or c < 4 or c > 2000:
            raise CHTCompilerError(f"airflow.coarse_cells[{i}] must be an integer in [4, 2000].")
        coarse_cells.append(c)

    inlet_patch = _require_of_ident(af_raw.get("inlet_patch", "inlet"), "inlet_patch")
    outlet_patch = _require_of_ident(af_raw.get("outlet_patch", "outlet"), "outlet_patch")
    wall_patch = _require_of_ident(af_raw.get("wall_patch", "enclosure_walls"), "wall_patch")
    if len({inlet_patch, outlet_patch, wall_patch}) != 3:
        raise CHTCompilerError("inlet_patch, outlet_patch, and wall_patch must be distinct.")

    t_ambient = _dec(af_raw.get("ambient_temp_c", "25"), "ambient_temp_c")
    if t_ambient + KELVIN_OFFSET <= 0:
        raise CHTCompilerError("ambient_temp_c must be above absolute zero (-273.15 degC).")

    flow_raw = af_raw.get("inlet_flow_m3_s")
    vel_raw = af_raw.get("inlet_velocity_xyz_m_s")
    if (flow_raw is None) == (vel_raw is None):
        raise CHTCompilerError(
            "Specify exactly one of airflow.inlet_flow_m3_s or airflow.inlet_velocity_xyz_m_s."
        )
    inlet_flow = _dec(flow_raw, "inlet_flow_m3_s", positive=True) if flow_raw is not None else None
    inlet_vel: tuple[Decimal, Decimal, Decimal] | None = None
    if vel_raw is not None:
        if not isinstance(vel_raw, list) or len(vel_raw) != 3:
            raise CHTCompilerError("inlet_velocity_xyz_m_s must be a 3-element array.")
        v_xyz = tuple(_dec(vel_raw[i], f"inlet_velocity[{i}]") for i in range(3))
        if all(v == 0 for v in v_xyz):
            raise CHTCompilerError("inlet_velocity_xyz_m_s must be non-zero.")
        inlet_vel = (v_xyz[0], v_xyz[1], v_xyz[2])

    max_dp = _dec(af_raw.get("max_pressure_drop_pa"), "max_pressure_drop_pa", positive=True)
    turb = af_raw.get("turbulence", "kOmegaSST")
    if turb not in {"laminar", "kOmegaSST"}:
        raise CHTCompilerError(f"Unsupported turbulence model: {turb!r}")

    mol_w = _dec(af_raw.get("fluid_mol_weight_g_mol", "28.96"), "fluid_mol_weight_g_mol", positive=True)
    cp_f = _dec(af_raw.get("fluid_cp_j_kgk", "1005"), "fluid_cp_j_kgk", positive=True)
    mu_f = _dec(af_raw.get("fluid_mu_pa_s", "0.0000184"), "fluid_mu_pa_s", positive=True)
    pr_f = _dec(af_raw.get("fluid_pr", "0.71"), "fluid_pr", positive=True)

    end_time = af_raw.get("end_time", 1000)
    write_interval = af_raw.get("write_interval", 200)
    if (
        isinstance(end_time, bool)
        or not isinstance(end_time, int)
        or end_time < 20
        or isinstance(write_interval, bool)
        or not isinstance(write_interval, int)
        or write_interval < 1
        or write_interval > end_time
    ):
        raise CHTCompilerError("Invalid end_time / write_interval integers.")

    comps_raw = data.get("components")
    if not isinstance(comps_raw, list) or not comps_raw or len(comps_raw) > 64:
        raise CHTCompilerError("CHT spec requires 1..64 entries in 'components'.")

    seen_regions: set[str] = {"fluid"}
    comps: list[SolidHeatSourceSpec] = []
    for idx, item in enumerate(comps_raw):
        if not isinstance(item, Mapping):
            raise CHTCompilerError(f"components[{idx}] must be an object.")
        reg_id = _require_of_ident(item.get("region_id"), f"components[{idx}].region_id")
        if reg_id in seen_regions:
            raise CHTCompilerError(f"Duplicate solid region_id: {reg_id!r}")
        seen_regions.add(reg_id)

        power_w = _dec(item.get("power_w"), f"{reg_id}.power_w", nonnegative=True)
        kappa = _dec(item.get("kappa_w_mk"), f"{reg_id}.kappa_w_mk", positive=True)
        rho = _dec(item.get("rho_kg_m3", "2700"), f"{reg_id}.rho_kg_m3", positive=True)
        cp = _dec(item.get("cp_j_kgk", "900"), f"{reg_id}.cp_j_kgk", positive=True)
        t_max_comp = _dec(item.get("max_temp_c"), f"{reg_id}.max_temp_c", positive=True)
        if t_max_comp <= t_ambient:
            raise CHTCompilerError(
                f"{reg_id}.max_temp_c ({t_max_comp}) must exceed ambient_temp_c ({t_ambient})."
            )

        mon_mode = item.get("monitor_mode", "vol_max")
        if mon_mode not in {"vol_max", "patch_max"}:
            raise CHTCompilerError(f"Unsupported monitor_mode on {reg_id}: {mon_mode!r}")
        mon_patch_raw = item.get("monitor_patch")
        mon_patch = (
            _require_of_ident(mon_patch_raw, f"{reg_id}.monitor_patch")
            if mon_patch_raw is not None
            else (f"{reg_id}_to_fluid" if mon_mode == "patch_max" else None)
        )

        tim_t_raw = item.get("tim_thickness_m")
        tim_k_raw = item.get("tim_kappa_w_mk")
        if (tim_t_raw is None) != (tim_k_raw is None):
            raise CHTCompilerError(
                f"{reg_id}: tim_thickness_m and tim_kappa_w_mk must be provided together."
            )
        tim_t = _dec(tim_t_raw, f"{reg_id}.tim_thickness_m", positive=True) if tim_t_raw is not None else None
        tim_k = _dec(tim_k_raw, f"{reg_id}.tim_kappa_w_mk", positive=True) if tim_k_raw is not None else None

        sel_raw = item.get("selector_id")
        sel_id = _require_bridge_id(sel_raw, f"{reg_id}.selector_id") if sel_raw is not None else reg_id

        comps.append(
            SolidHeatSourceSpec(
                region_id=reg_id,
                power_w=power_w,
                kappa_w_mk=kappa,
                rho_kg_m3=rho,
                cp_j_kgk=cp,
                max_temp_c=t_max_comp,
                monitor_mode=mon_mode,
                monitor_patch=mon_patch,
                tim_thickness_m=tim_t,
                tim_kappa_w_mk=tim_k,
                selector_id=sel_id,
            )
        )

    return CHTStudySpec(
        study_id=study_id,
        project_id=project_id,
        revision_id=revision_id,
        access_policy_ref=access_policy_ref,
        airflow=AirflowDomainSpec(
            bbox_min_m=(bmin[0], bmin[1], bmin[2]),
            bbox_max_m=(bmax[0], bmax[1], bmax[2]),
            coarse_cells=(coarse_cells[0], coarse_cells[1], coarse_cells[2]),
            inlet_patch=inlet_patch,
            outlet_patch=outlet_patch,
            wall_patch=wall_patch,
            ambient_temp_c=t_ambient,
            inlet_flow_m3_s=inlet_flow,
            inlet_velocity_xyz_m_s=inlet_vel,
            max_pressure_drop_pa=max_dp,
            turbulence=turb,
            fluid_mol_weight_g_mol=mol_w,
            fluid_cp_j_kgk=cp_f,
            fluid_mu_pa_s=mu_f,
            fluid_pr=pr_f,
            end_time=end_time,
            write_interval=write_interval,
        ),
        components=tuple(comps),
    )


# ---------------------------------------------------------------------------
# 3. OpenFOAM ESI v2512 Dictionary Renderers
# ---------------------------------------------------------------------------


def _foam_header(cls: str, obj: str, location: str | None = None) -> str:
    loc_line = f'    location    "{location}";\n' if location else ""
    return (
        "/*--------------------------------*- C++ -*----------------------------------*\\\n"
        "| =========                 |                                                 |\n"
        "| \\\\      /  F ield         | OpenFOAM: The Open Source CFD Toolbox           |\n"
        "|  \\\\    /   O peration     | Version:  v2512                                 |\n"
        "|   \\\\  /    A nd           | Generator: openreynoldsx_cht_case_compiler      |\n"
        "|    \\\\/     M anipulation  |                                                 |\n"
        "\\*---------------------------------------------------------------------------*/\n"
        "FoamFile\n"
        "{\n"
        "    version     2.0;\n"
        "    format      ascii;\n"
        f"    class       {cls};\n"
        f"{loc_line}"
        f"    object      {obj};\n"
        "}\n"
        "// * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * * //\n\n"
    )


def _render_region_properties(solids: Sequence[SolidHeatSourceSpec]) -> str:
    solid_names = " ".join(s.region_id for s in solids)
    return (
        _foam_header("dictionary", "regionProperties", "constant")
        + "regions\n(\n"
        + "    fluid       (fluid)\n"
        + f"    solid       ({solid_names})\n"
        + ");\n"
    )


def _render_block_mesh_dict(af: AirflowDomainSpec, cells: tuple[int, int, int]) -> str:
    x0, y0, z0 = (_fmt_dec(v) for v in af.bbox_min_m)
    x1, y1, z1 = (_fmt_dec(v) for v in af.bbox_max_m)
    nx, ny, nz = cells
    return (
        _foam_header("dictionary", "blockMeshDict", "system")
        + "scale   1;\n\n"
        + "vertices\n(\n"
        + f"    ({x0} {y0} {z0})\n"
        + f"    ({x1} {y0} {z0})\n"
        + f"    ({x1} {y1} {z0})\n"
        + f"    ({x0} {y1} {z0})\n"
        + f"    ({x0} {y0} {z1})\n"
        + f"    ({x1} {y0} {z1})\n"
        + f"    ({x1} {y1} {z1})\n"
        + f"    ({x0} {y1} {z1})\n"
        + ");\n\n"
        + "blocks\n(\n"
        + f"    hex (0 1 2 3 4 5 6 7) ({nx} {ny} {nz}) simpleGrading (1 1 1)\n"
        + ");\n\n"
        + "edges\n(\n);\n\n"
        + "boundary\n(\n"
        + f"    {af.inlet_patch}\n    {{\n        type patch;\n        faces ( (0 4 7 3) );\n    }}\n"
        + f"    {af.outlet_patch}\n    {{\n        type patch;\n        faces ( (1 2 6 5) );\n    }}\n"
        + f"    {af.wall_patch}\n    {{\n        type wall;\n        faces\n        (\n"
        + "            (0 1 5 4)\n            (3 7 6 2)\n            (0 3 2 1)\n            (4 5 6 7)\n"
        + "        );\n    }}\n"
        + ");\n"
    )


def _render_snappy_hex_mesh_dict(
    af: AirflowDomainSpec, solids: Sequence[SolidHeatSourceSpec], surf_level: tuple[int, int]
) -> str:
    mid = tuple((a + b) / Decimal(2) for a, b in zip(af.bbox_min_m, af.bbox_max_m))
    loc_in_mesh = f"({_fmt_dec(af.bbox_min_m[0] + (mid[0] - af.bbox_min_m[0]) * Decimal('0.05'))} {_fmt_dec(mid[1])} {_fmt_dec(mid[2])})"

    geom_entries: list[str] = []
    ref_surfaces: list[str] = []
    for s in solids:
        geom_entries.append(
            f"    {s.region_id}.stl\n    {{\n        type triSurfaceMesh;\n        name {s.region_id};\n    }}"
        )
        ref_surfaces.append(
            f"        {s.region_id}\n        {{\n"
            f"            level ({surf_level[0]} {surf_level[1]});\n"
            f"            faceZone {s.region_id};\n"
            f"            cellZone {s.region_id};\n"
            f"            cellZoneInside inside;\n"
            f"        }}"
        )

    return (
        _foam_header("dictionary", "snappyHexMeshDict", "system")
        + "castellatedMesh true;\n"
        + "snap            true;\n"
        + "addLayers       false;\n\n"
        + "geometry\n{\n"
        + "\n".join(geom_entries)
        + "\n}\n\n"
        + "castellatedMeshControls\n{\n"
        + "    maxLocalCells 2000000;\n"
        + "    maxGlobalCells 8000000;\n"
        + "    minRefinementCells 10;\n"
        + "    nCellsBetweenLevels 2;\n"
        + "    features ();\n"
        + "    refinementSurfaces\n    {\n"
        + "\n".join(ref_surfaces)
        + "\n    }\n"
        + "    resolveFeatureAngle 30;\n"
        + "    refinementRegions {}\n"
        + f"    locationInMesh {loc_in_mesh};\n"
        + "    allowFreeStandingZoneFaces true;\n"
        + "}\n\n"
        + "snapControls\n{\n"
        + "    nSmoothPatch 3;\n    tolerance 2.0;\n    nSolveIter 30;\n    nRelaxIter 5;\n"
        + "}\n\n"
        + "addLayersControls\n{\n    relativeSizes true;\n    layers {}\n"
        + "    expansionRatio 1.2;\n    finalLayerThickness 0.3;\n    minThickness 0.1;\n}\n\n"
        + "meshQualityControls\n{\n    maxNonOrtho 65;\n    maxBoundarySkewness 20;\n"
        + "    maxInternalSkewness 4;\n    maxConcave 80;\n    minVol 1e-13;\n"
        + "    minTetQuality 1e-15;\n    minArea -1;\n    minTwist 0.02;\n"
        + "    minDeterminant 0.001;\n    minFaceWeight 0.05;\n    minVolRatio 0.01;\n"
        + "    minTriangleTwist -1;\n    nSmoothScale 4;\n    errorReduction 0.75;\n}\n\n"
        + "mergeTolerance 1e-6;\n"
    )


def _render_control_dict(spec: CHTStudySpec) -> str:
    af = spec.airflow
    fn_blocks: list[str] = [
        "    inlet_pressure\n    {\n"
        "        type            surfaceFieldValue;\n"
        "        libs            (fieldFunctionObjects);\n"
        "        region          fluid;\n"
        "        writeControl    timeStep;\n"
        "        writeInterval   1;\n"
        "        writeFields     false;\n"
        "        regionType      patch;\n"
        f"        name            {af.inlet_patch};\n"
        "        operation       areaAverage;\n"
        "        fields          (p);\n"
        "    }",
        "    outlet_pressure\n    {\n"
        "        type            surfaceFieldValue;\n"
        "        libs            (fieldFunctionObjects);\n"
        "        region          fluid;\n"
        "        writeControl    timeStep;\n"
        "        writeInterval   1;\n"
        "        writeFields     false;\n"
        "        regionType      patch;\n"
        f"        name            {af.outlet_patch};\n"
        "        operation       areaAverage;\n"
        "        fields          (p);\n"
        "    }",
        "    fluid_wall_heat_flux\n    {\n"
        "        type            wallHeatFlux;\n"
        "        libs            (fieldFunctionObjects);\n"
        "        region          fluid;\n"
        "        writeControl    writeTime;\n"
        "    }",
        "    fluid_yplus\n    {\n"
        "        type            yPlus;\n"
        "        libs            (fieldFunctionObjects);\n"
        "        region          fluid;\n"
        "        writeControl    writeTime;\n"
        "    }",
    ]

    for comp in spec.components:
        if comp.monitor_mode == "vol_max":
            fn_blocks.append(
                f"    temp_{comp.region_id}\n    {{\n"
                "        type            volFieldValue;\n"
                "        libs            (fieldFunctionObjects);\n"
                f"        region          {comp.region_id};\n"
                "        writeControl    timeStep;\n"
                "        writeInterval   1;\n"
                "        writeFields     false;\n"
                "        regionType      all;\n"
                "        operation       max;\n"
                "        fields          (T);\n"
                "    }"
            )
        else:
            if comp.monitor_patch is None:
                raise CHTCompilerError(f"{comp.region_id}: monitor_patch required for patch_max.")
            fn_blocks.append(
                f"    temp_{comp.region_id}\n    {{\n"
                "        type            surfaceFieldValue;\n"
                "        libs            (fieldFunctionObjects);\n"
                f"        region          {comp.region_id};\n"
                "        writeControl    timeStep;\n"
                "        writeInterval   1;\n"
                "        writeFields     false;\n"
                "        regionType      patch;\n"
                f"        name            {comp.monitor_patch};\n"
                "        operation       max;\n"
                "        fields          (T);\n"
                "    }"
            )

    return (
        _foam_header("dictionary", "controlDict", "system")
        + "application     chtMultiRegionSimpleFoam;\n"
        + "startFrom       startTime;\n"
        + "startTime       0;\n"
        + "stopAt          endTime;\n"
        + f"endTime         {af.end_time};\n"
        + "deltaT          1;\n"
        + "writeControl    timeStep;\n"
        + f"writeInterval   {af.write_interval};\n"
        + "purgeWrite      2;\n"
        + "writeFormat     ascii;\n"
        + "writePrecision  8;\n"
        + "writeCompression off;\n"
        + "timeFormat      general;\n"
        + "timePrecision   6;\n"
        + "runTimeModifiable true;\n\n"
        + "functions\n{\n"
        + "\n\n".join(fn_blocks)
        + "\n}\n"
    )


def _render_fluid_thermo(af: AirflowDomainSpec) -> str:
    return (
        _foam_header("dictionary", "thermophysicalProperties", "constant/fluid")
        + "thermoType\n{\n"
        + "    type            heRhoThermo;\n"
        + "    mixture         pureMixture;\n"
        + "    transport       const;\n"
        + "    thermo          hConst;\n"
        + "    equationOfState perfectGas;\n"
        + "    specie          specie;\n"
        + "    energy          sensibleEnthalpy;\n"
        + "}\n\n"
        + "mixture\n{\n"
        + f"    specie          {{ molWeight {_fmt_dec(af.fluid_mol_weight_g_mol)}; }}\n"
        + f"    thermodynamics  {{ Cp {_fmt_dec(af.fluid_cp_j_kgk)}; Hf 0; }}\n"
        + f"    transport       {{ mu {_fmt_dec(af.fluid_mu_pa_s)}; Pr {_fmt_dec(af.fluid_pr)}; }}\n"
        + "}\n"
    )


def _render_fluid_turbulence(af: AirflowDomainSpec) -> str:
    if af.turbulence == "laminar":
        body = "simulationType  laminar;\n"
    else:
        body = (
            "simulationType  RAS;\n\n"
            "RAS\n{\n    RASModel        kOmegaSST;\n    turbulence      on;\n    printCoeffs     on;\n}\n"
        )
    return _foam_header("dictionary", "turbulenceProperties", "constant/fluid") + body


def _render_solid_thermo(comp: SolidHeatSourceSpec) -> str:
    return (
        _foam_header("dictionary", "thermophysicalProperties", f"constant/{comp.region_id}")
        + "thermoType\n{\n"
        + "    type            heSolidThermo;\n"
        + "    mixture         pureMixture;\n"
        + "    transport       constIso;\n"
        + "    thermo          hConst;\n"
        + "    equationOfState rhoConst;\n"
        + "    specie          specie;\n"
        + "    energy          sensibleEnthalpy;\n"
        + "}\n\n"
        + "mixture\n{\n"
        + "    specie          { molWeight 50; }\n"
        + f"    transport       {{ kappa {_fmt_dec(comp.kappa_w_mk)}; }}\n"
        + f"    thermodynamics  {{ Hf 0; Cp {_fmt_dec(comp.cp_j_kgk)}; }}\n"
        + f"    equationOfState {{ rho {_fmt_dec(comp.rho_kg_m3)}; }}\n"
        + "}\n"
    )


def _render_solid_fv_options(comp: SolidHeatSourceSpec) -> str:
    return (
        _foam_header("dictionary", "fvOptions", f"constant/{comp.region_id}")
        + f"joule_heat_{comp.region_id}\n"
        + "{\n"
        + "    type            semiImplicitSource;\n"
        + "    active          true;\n"
        + "    selectionMode   all;\n"
        + "    volumeMode      absolute;\n"
        + "    sources\n"
        + "    {\n"
        + f"        h           {{ explicit {_fmt_dec(comp.power_w)}; implicit 0; }}\n"
        + "    }\n"
        + "}\n"
    )


def _render_fluid_fv_schemes() -> str:
    return (
        _foam_header("dictionary", "fvSchemes", "system/fluid")
        + "ddtSchemes      { default steadyState; }\n"
        + "gradSchemes     { default Gauss linear; }\n"
        + "divSchemes\n{\n"
        + "    default         none;\n"
        + "    div(phi,U)      bounded Gauss upwind;\n"
        + "    div(phi,h)      bounded Gauss upwind;\n"
        + "    div(phi,K)      bounded Gauss upwind;\n"
        + "    div(phi,k)      bounded Gauss upwind;\n"
        + "    div(phi,omega)  bounded Gauss upwind;\n"
        + "    div(((rho*nuEff)*dev2(T(grad(U))))) Gauss linear;\n"
        + "}\n"
        + "laplacianSchemes { default Gauss linear corrected; }\n"
        + "interpolationSchemes { default linear; }\n"
        + "snGradSchemes   { default corrected; }\n"
        + "wallDist        { method meshWave; }\n"
    )


def _render_fluid_fv_solution() -> str:
    return (
        _foam_header("dictionary", "fvSolution", "system/fluid")
        + "solvers\n{\n"
        + "    p_rgh           { solver GAMG; tolerance 1e-7; relTol 0.01; smoother GaussSeidel; }\n"
        + '    "(U|h|k|omega)" { solver PBiCGStab; preconditioner DILU; tolerance 1e-7; relTol 0.1; }\n'
        + "}\n\n"
        + "SIMPLE\n{\n"
        + "    momentumPredictor no;\n"
        + "    nNonOrthogonalCorrectors 1;\n"
        + "    pRefCell        0;\n"
        + "    pRefValue       101325;\n"
        + "    residualControl { p_rgh 1e-4; U 1e-4; h 1e-5; }\n"
        + "}\n\n"
        + "relaxationFactors\n{\n"
        + "    fields          { p_rgh 0.7; rho 1.0; }\n"
        + "    equations       { U 0.7; h 0.7; k 0.7; omega 0.7; }\n"
        + "}\n"
    )


def _render_solid_fv_schemes(region_id: str) -> str:
    return (
        _foam_header("dictionary", "fvSchemes", f"system/{region_id}")
        + "ddtSchemes      { default steadyState; }\n"
        + "gradSchemes     { default Gauss linear; }\n"
        + "divSchemes      { default none; }\n"
        + "laplacianSchemes { default Gauss linear corrected; }\n"
        + "interpolationSchemes { default linear; }\n"
        + "snGradSchemes   { default corrected; }\n"
    )


def _render_solid_fv_solution(region_id: str) -> str:
    return (
        _foam_header("dictionary", "fvSolution", f"system/{region_id}")
        + "solvers\n{\n"
        + "    h               { solver PCG; preconditioner DIC; tolerance 1e-8; relTol 0.01; }\n"
        + "}\n\n"
        + "SIMPLE\n{\n    nNonOrthogonalCorrectors 1;\n    residualControl { h 1e-6; }\n}\n\n"
        + "relaxationFactors\n{\n    equations { h 1.0; }\n}\n"
    )


def _render_coupled_baffle_entry(
    patch_name: str,
    *,
    kappa_method: Literal["fluidThermo", "solidThermo"],
    t_kelvin: str,
    tim_thickness: Decimal | None = None,
    tim_kappa: Decimal | None = None,
) -> str:
    tim_lines = ""
    if tim_thickness is not None and tim_kappa is not None:
        tim_lines = (
            f"        thicknessLayers ({_fmt_dec(tim_thickness)});\n"
            f"        kappaLayers     ({_fmt_dec(tim_kappa)});\n"
        )
    return (
        f"    {patch_name}\n"
        + "    {\n"
        + "        type            compressible::turbulentTemperatureCoupledBaffleMixed;\n"
        + "        Tnbr            T;\n"
        + f"        kappaMethod     {kappa_method};\n"
        + tim_lines
        + f"        value           uniform {t_kelvin};\n"
        + "    }"
    )


def _write_fluid_initial_fields(case_dir: Path, spec: CHTStudySpec, t_amb_k: str) -> None:
    af = spec.airflow
    f0 = case_dir / "0" / "fluid"
    f0.mkdir(parents=True, exist_ok=True)

    if af.inlet_flow_m3_s is not None:
        inlet_u = (
            f"    {af.inlet_patch}\n    {{\n"
            "        type            flowRateInletVelocity;\n"
            f"        volumetricFlowRate constant {_fmt_dec(af.inlet_flow_m3_s)};\n"
            "        value           uniform (0 0 0);\n    }"
        )
    else:
        if af.inlet_velocity_xyz_m_s is None:
            raise CHTCompilerError("airflow.inlet_velocity_xyz_m_s required when volumetric flow is unset.")
        vx, vy, vz = (_fmt_dec(v) for v in af.inlet_velocity_xyz_m_s)
        inlet_u = (
            f"    {af.inlet_patch}\n    {{\n"
            "        type            fixedValue;\n"
            f"        value           uniform ({vx} {vy} {vz});\n    }}"
        )

    coupled_wall_u = "\n".join(
        f"    fluid_to_{c.region_id} {{ type noSlip; }}" for c in spec.components
    )
    (f0 / "U").write_text(
        _foam_header("volVectorField", "U", "0/fluid")
        + "dimensions      [0 1 -1 0 0 0 0];\n"
        + "internalField   uniform (0 0 0);\n\n"
        + "boundaryField\n{\n"
        + inlet_u
        + "\n"
        + f"    {af.outlet_patch} {{ type inletOutlet; inletValue uniform (0 0 0); value uniform (0 0 0); }}\n"
        + f"    {af.wall_patch} {{ type noSlip; }}\n"
        + coupled_wall_u
        + "\n}\n",
        encoding="utf-8",
    )

    coupled_zero_grad = "\n".join(
        f"    fluid_to_{c.region_id} {{ type fixedFluxPressure; value uniform 101325; }}"
        for c in spec.components
    )
    (f0 / "p_rgh").write_text(
        _foam_header("volScalarField", "p_rgh", "0/fluid")
        + "dimensions      [1 -1 -2 0 0 0 0];\n"
        + "internalField   uniform 101325;\n\n"
        + "boundaryField\n{\n"
        + f"    {af.inlet_patch} {{ type fixedFluxPressure; value uniform 101325; }}\n"
        + f"    {af.outlet_patch} {{ type prghPressure; p uniform 101325; value uniform 101325; }}\n"
        + f"    {af.wall_patch} {{ type fixedFluxPressure; value uniform 101325; }}\n"
        + coupled_zero_grad
        + "\n}\n",
        encoding="utf-8",
    )

    (f0 / "p").write_text(
        _foam_header("volScalarField", "p", "0/fluid")
        + "dimensions      [1 -1 -2 0 0 0 0];\n"
        + "internalField   uniform 101325;\n\n"
        + "boundaryField\n{\n    \".*\" { type calculated; value uniform 101325; }\n}\n",
        encoding="utf-8",
    )

    coupled_t_fluid = "\n".join(
        _render_coupled_baffle_entry(
            f"fluid_to_{c.region_id}",
            kappa_method="fluidThermo",
            t_kelvin=t_amb_k,
            tim_thickness=c.tim_thickness_m,
            tim_kappa=c.tim_kappa_w_mk,
        )
        for c in spec.components
    )
    (f0 / "T").write_text(
        _foam_header("volScalarField", "T", "0/fluid")
        + "dimensions      [0 0 0 1 0 0 0];\n"
        + f"internalField   uniform {t_amb_k};\n\n"
        + "boundaryField\n{\n"
        + f"    {af.inlet_patch} {{ type fixedValue; value uniform {t_amb_k}; }}\n"
        + f"    {af.outlet_patch} {{ type inletOutlet; inletValue uniform {t_amb_k}; value uniform {t_amb_k}; }}\n"
        + f"    {af.wall_patch} {{ type zeroGradient; }}\n"
        + coupled_t_fluid
        + "\n}\n",
        encoding="utf-8",
    )

    if af.turbulence == "kOmegaSST":
        for fname, dims, val, wall_bc in (
            ("k", "[0 2 -2 0 0 0 0]", "0.01", "kqRWallFunction"),
            ("omega", "[0 0 -1 0 0 0 0]", "10", "omegaWallFunction"),
            ("nut", "[0 2 -1 0 0 0 0]", "0", "nutkWallFunction"),
            ("alphat", "[1 -1 -1 0 0 0 0]", "0", "compressible::alphatJayatillekeWallFunction"),
        ):
            extra_pr = "Prt 0.85; " if fname == "alphat" else ""
            inlet_bc = (
                f"calculated; value uniform {val}"
                if fname in {"nut", "alphat"}
                else f"fixedValue; value uniform {val}"
            )
            outlet_bc = (
                f"calculated; value uniform {val}"
                if fname in {"nut", "alphat"}
                else f"inletOutlet; inletValue uniform {val}; value uniform {val}"
            )
            coupled_wf = "\n".join(
                f"    fluid_to_{c.region_id} {{ type {wall_bc}; {extra_pr}value uniform {val}; }}"
                for c in spec.components
            )
            (f0 / fname).write_text(
                _foam_header("volScalarField", fname, "0/fluid")
                + f"dimensions      {dims};\n"
                + f"internalField   uniform {val};\n\n"
                + "boundaryField\n{\n"
                + f"    {af.inlet_patch} {{ type {inlet_bc}; }}\n"
                + f"    {af.outlet_patch} {{ type {outlet_bc}; }}\n"
                + f"    {af.wall_patch} {{ type {wall_bc}; {extra_pr}value uniform {val}; }}\n"
                + coupled_wf
                + "\n}\n",
                encoding="utf-8",
            )


def _write_solid_initial_fields(case_dir: Path, comp: SolidHeatSourceSpec, t_amb_k: str) -> None:
    s0 = case_dir / "0" / comp.region_id
    s0.mkdir(parents=True, exist_ok=True)
    coupled_patch = f"{comp.region_id}_to_fluid"
    baffle = _render_coupled_baffle_entry(
        coupled_patch,
        kappa_method="solidThermo",
        t_kelvin=t_amb_k,
        tim_thickness=comp.tim_thickness_m,
        tim_kappa=comp.tim_kappa_w_mk,
    )
    (s0 / "T").write_text(
        _foam_header("volScalarField", "T", f"0/{comp.region_id}")
        + "dimensions      [0 0 0 1 0 0 0];\n"
        + f"internalField   uniform {t_amb_k};\n\n"
        + "boundaryField\n{\n"
        + '    ".*"            { type zeroGradient; }\n'
        + baffle
        + "\n}\n",
        encoding="utf-8",
    )
    (s0 / "p").write_text(
        _foam_header("volScalarField", "p", f"0/{comp.region_id}")
        + "dimensions      [1 -1 -2 0 0 0 0];\n"
        + "internalField   uniform 101325;\n\n"
        + 'boundaryField\n{\n    ".*" { type calculated; value uniform 101325; }\n}\n',
        encoding="utf-8",
    )


def _render_allrun_script(spec: CHTStudySpec, mesh_scale: str) -> str:
    solid_stls = " ".join(f"{c.region_id}" for c in spec.components)
    return (
        "#!/usr/bin/env bash\n"
        "set -euo pipefail\n"
        'cd "${0%/*}"\n\n'
        "# 1. Tessellate STEP solids per declared region if region STLs are not pre-staged\n"
        f"for reg in {solid_stls}; do\n"
        '  if [ ! -s "constant/triSurface/${reg}.stl" ]; then\n'
        f'    gmsh "constant/triSurface/assembly.step" -2 -clscale {mesh_scale} '
        '-format stl -o "constant/triSurface/${reg}.stl" > "log.gmsh.${reg}" 2>&1\n'
        "  fi\n"
        "done\n\n"
        "blockMesh > log.blockMesh 2>&1\n"
        "snappyHexMesh -overwrite > log.snappyHexMesh 2>&1\n"
        "splitMeshRegions -cellZonesOnly -overwrite > log.splitMeshRegions 2>&1\n"
        "chtMultiRegionSimpleFoam > log.chtMultiRegionSimpleFoam 2>&1\n"
        "checkMesh -allRegions > log.checkMesh 2>&1\n"
    )


# ---------------------------------------------------------------------------
# 4. Two-Mesh Case Ladder Compiler & Bridge Contract Binder
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class CompiledCHTLadder:
    fine_dir: Path
    coarse_dir: Path
    manifest_path: Path
    manifest: dict[str, Any]
    step_sha256: str
    spec_sha256: str
    primary_quantity: str
    bridge_cli_args: tuple[str, ...]


def _scale_cells(coarse_cells: tuple[int, int, int], ratio: Decimal) -> tuple[int, int, int]:
    fine_list: list[int] = []
    for n in coarse_cells:
        scaled = int((Decimal(n) * ratio).to_integral_value(rounding=ROUND_CEILING))
        fine_list.append(max(n + 1, scaled))
    return (fine_list[0], fine_list[1], fine_list[2])


def _write_single_rung(
    case_dir: Path,
    *,
    spec: CHTStudySpec,
    step_bytes: bytes,
    cells: tuple[int, int, int],
    surf_level: tuple[int, int],
    gmsh_clscale: str,
) -> None:
    (case_dir / "constant" / "triSurface").mkdir(parents=True, exist_ok=True)
    (case_dir / "constant" / "fluid").mkdir(parents=True, exist_ok=True)
    (case_dir / "system" / "fluid").mkdir(parents=True, exist_ok=True)

    # Copy exact verified STEP bytes into constant/triSurface/assembly.step
    (case_dir / "constant" / "triSurface" / "assembly.step").write_bytes(step_bytes)

    t_amb_k = _fmt_dec(spec.airflow.ambient_temp_c + KELVIN_OFFSET)

    (case_dir / "constant" / "regionProperties").write_text(
        _render_region_properties(spec.components), encoding="utf-8"
    )
    (case_dir / "constant" / "g").write_text(
        _foam_header("uniformDimensionedVectorField", "g", "constant")
        + "dimensions      [0 1 -2 0 0 0 0];\nvalue           (0 0 -9.80665);\n",
        encoding="utf-8",
    )
    (case_dir / "constant" / "fluid" / "thermophysicalProperties").write_text(
        _render_fluid_thermo(spec.airflow), encoding="utf-8"
    )
    (case_dir / "constant" / "fluid" / "turbulenceProperties").write_text(
        _render_fluid_turbulence(spec.airflow), encoding="utf-8"
    )
    (case_dir / "constant" / "fluid" / "radiationProperties").write_text(
        _foam_header("dictionary", "radiationProperties", "constant/fluid")
        + "radiation       off;\nradiationModel  none;\n",
        encoding="utf-8",
    )

    (case_dir / "system" / "blockMeshDict").write_text(
        _render_block_mesh_dict(spec.airflow, cells), encoding="utf-8"
    )
    (case_dir / "system" / "snappyHexMeshDict").write_text(
        _render_snappy_hex_mesh_dict(spec.airflow, spec.components, surf_level), encoding="utf-8"
    )
    (case_dir / "system" / "controlDict").write_text(_render_control_dict(spec), encoding="utf-8")
    (case_dir / "system" / "decomposeParDict").write_text(
        _foam_header("dictionary", "decomposeParDict", "system")
        + "numberOfSubdomains 2;\nmethod          scotch;\n",
        encoding="utf-8",
    )
    (case_dir / "system" / "fluid" / "fvSchemes").write_text(
        _render_fluid_fv_schemes(), encoding="utf-8"
    )
    (case_dir / "system" / "fluid" / "fvSolution").write_text(
        _render_fluid_fv_solution(), encoding="utf-8"
    )

    _write_fluid_initial_fields(case_dir, spec, t_amb_k)

    for comp in spec.components:
        c_const = case_dir / "constant" / comp.region_id
        c_sys = case_dir / "system" / comp.region_id
        c_const.mkdir(parents=True, exist_ok=True)
        c_sys.mkdir(parents=True, exist_ok=True)

        (c_const / "thermophysicalProperties").write_text(
            _render_solid_thermo(comp), encoding="utf-8"
        )
        (c_const / "fvOptions").write_text(_render_solid_fv_options(comp), encoding="utf-8")
        (c_const / "radiationProperties").write_text(
            _foam_header("dictionary", "radiationProperties", f"constant/{comp.region_id}")
            + "radiation       off;\nradiationModel  none;\n",
            encoding="utf-8",
        )
        (c_sys / "fvSchemes").write_text(_render_solid_fv_schemes(comp.region_id), encoding="utf-8")
        (c_sys / "fvSolution").write_text(
            _render_solid_fv_solution(comp.region_id), encoding="utf-8"
        )
        _write_solid_initial_fields(case_dir, comp, t_amb_k)

    allrun = case_dir / "Allrun"
    allrun.write_text(_render_allrun_script(spec, gmsh_clscale), encoding="utf-8")
    allrun.chmod(0o755)


def _component_series_column(comp: SolidHeatSourceSpec) -> str:
    fname = "volFieldValue.dat" if comp.monitor_mode == "vol_max" else "surfaceFieldValue.dat"
    return f"temp_{comp.region_id}/{fname}:max_T"


def compile_cht_case_ladder(
    *,
    step_path: str | Path,
    spec_source: str | Path | Mapping[str, Any],
    output_dir: str | Path,
    refinement_ratio: Decimal | int | float | str = DEFAULT_REFINEMENT_RATIO,
) -> CompiledCHTLadder:
    """Compile a STEP assembly and CHT spec into fine + coarse OpenFOAM cases."""
    ratio = _dec(refinement_ratio, "refinement_ratio", positive=True)
    if ratio < MIN_REFINEMENT_RATIO:
        raise CHTCompilerError(
            f"refinement_ratio ({ratio}) must be >= {MIN_REFINEMENT_RATIO} so "
            "openreynolds.toolbox.verify.REFINEMENT (1.1) accepts the 2-mesh ladder."
        )

    step_p = Path(step_path)
    step_bytes = _read_regular_nofollow(step_p, max_bytes=MAX_STEP_BYTES, label="STEP file")
    step_sha256 = validate_step_part21_bytes(step_bytes, label=str(step_p))

    if isinstance(spec_source, (str, Path)):
        spec_p = Path(spec_source)
        spec_bytes = _read_regular_nofollow(spec_p, max_bytes=MAX_SPEC_BYTES, label="CHT spec JSON")
        spec_dict = parse_strict_spec_json(spec_bytes)
        spec_sha256 = _sha256_bytes(spec_bytes)
    elif isinstance(spec_source, Mapping):
        spec_dict = dict(spec_source)
        spec_sha256 = hashlib.sha256(
            json.dumps(spec_dict, sort_keys=True, default=str).encode("utf-8")
        ).hexdigest()
    else:
        raise CHTCompilerError("spec_source must be a JSON file path or Mapping.")

    study = load_cht_study_spec(spec_dict)

    out_root = Path(output_dir)
    if out_root.is_symlink():
        raise CHTCompilerError(f"Output directory must not be a symlink: {out_root}")
    if out_root.exists() and any(out_root.iterdir()):
        raise CHTCompilerError(f"Refusing to overwrite non-empty output directory: {out_root}")
    out_root.mkdir(parents=True, exist_ok=True)
    out_root = out_root.resolve(strict=True)

    coarse_dir = out_root / "coarse"
    fine_dir = out_root / "fine"
    coarse_cells = study.airflow.coarse_cells
    fine_cells = _scale_cells(coarse_cells, ratio)

    _write_single_rung(
        coarse_dir,
        spec=study,
        step_bytes=step_bytes,
        cells=coarse_cells,
        surf_level=(1, 2),
        gmsh_clscale="1.0",
    )
    _write_single_rung(
        fine_dir,
        spec=study,
        step_bytes=step_bytes,
        cells=fine_cells,
        surf_level=(2, 3),
        gmsh_clscale=_fmt_dec(Decimal("1") / ratio),
    )

    primary_qty = _component_series_column(study.components[0])
    cht_temp_flags = [
        f"t_{c.region_id}={_component_series_column(c)}@K->degC<={_fmt_dec(c.max_temp_c)}"
        for c in study.components
    ]
    dp_flag = (
        "dp_enclosure=inlet_pressure/surfaceFieldValue.dat:areaAverage_p"
        f"-outlet_pressure/surfaceFieldValue.dat:areaAverage_p<={_fmt_dec(study.airflow.max_pressure_drop_pa)}"
    )

    cli_args: list[str] = [
        str(fine_dir),
        str(coarse_dir),
        "--project-id",
        study.project_id,
        "--revision-id",
        study.revision_id,
        "--access-policy-ref",
        study.access_policy_ref,
        "--quantity",
        primary_qty,
    ]
    for flag in cht_temp_flags:
        cli_args.extend(("--cht-temp", flag))
    cli_args.extend(("--pressure-drop", dp_flag))
    cli_args.extend(
        (
            "--out-receipt",
            str(out_root / "cht_receipt.json"),
            "--out-witness",
            str(out_root / "cht_witness.json"),
        )
    )

    manifest: dict[str, Any] = {
        "schema": "openreynoldsx.cht-ladder-manifest/v1",
        "study_id": study.study_id,
        "project_id": study.project_id,
        "revision_id": study.revision_id,
        "access_policy_ref": study.access_policy_ref,
        "step_sha256": step_sha256,
        "spec_sha256": spec_sha256,
        "refinement_ratio_decimal": _fmt_dec(ratio),
        "coarse_cells": list(coarse_cells),
        "fine_cells": list(fine_cells),
        "fine_dir": str(fine_dir),
        "coarse_dir": str(coarse_dir),
        "primary_quantity": primary_qty,
        "components": [
            {
                "region_id": c.region_id,
                "selector_id": c.selector_id,
                "power_w_decimal": _fmt_dec(c.power_w),
                "max_temp_c_decimal": _fmt_dec(c.max_temp_c),
                "series_column": _component_series_column(c),
            }
            for c in study.components
        ],
        "max_pressure_drop_pa_decimal": _fmt_dec(study.airflow.max_pressure_drop_pa),
        "bridge_cli_args": cli_args,
    }
    manifest_path = out_root / "bridge_invocation.json"
    manifest_path.write_text(_canonical_json(manifest) + "\n", encoding="utf-8")

    return CompiledCHTLadder(
        fine_dir=fine_dir,
        coarse_dir=coarse_dir,
        manifest_path=manifest_path,
        manifest=manifest,
        step_sha256=step_sha256,
        spec_sha256=spec_sha256,
        primary_quantity=primary_qty,
        bridge_cli_args=tuple(cli_args),
    )


def build_bridge_contract_kwargs(compiled: CompiledCHTLadder) -> dict[str, Any]:
    """Construct exact kwargs for openreynoldsx_federated_bridge.run_and_verify_cfd_contract()."""
    bridge = _load_bridge_module()
    m = compiled.manifest
    scope = bridge.DeslopXScope(
        project_id=m["project_id"],
        revision_id=m["revision_id"],
        access_policy_ref=m["access_policy_ref"],
    )

    cht_specs: list[Any] = []
    measures: list[Any] = []

    for comp in m["components"]:
        out_id = f"t_{comp['region_id']}"
        out = bridge.RequestedOutput(
            output_id=out_id,
            quantity_id="temperature",
            selector_id=comp["selector_id"],
            reduction="maximum",
            unit_symbol="degC",
            frame_id="enclosure_frame",
            basis_id="scalar",
            sign_convention="nonnegative",
        )
        cht_specs.append(
            bridge.CHTTemperatureSpec(
                output=out,
                series_column=comp["series_column"],
                source_unit="K",
            )
        )
        measures.append(
            bridge.AcceptanceMeasure(
                measure_id=f"am_{out_id}",
                output_id=out_id,
                relation="less_or_equal",
                threshold=bridge.TypedQuantity(
                    quantity_id="temperature",
                    values=(comp["max_temp_c_decimal"],),
                    unit_symbol="degC",
                    frame_id="enclosure_frame",
                    basis_id="scalar",
                    sign_convention="nonnegative",
                ),
            )
        )

    dp_out = bridge.RequestedOutput(
        output_id="dp_enclosure",
        quantity_id="pressure_drop",
        selector_id=None,
        reduction="mean",
        unit_symbol="Pa",
        frame_id="enclosure_frame",
        basis_id="scalar",
        sign_convention="positive_drop",
    )
    cht_specs.append(
        bridge.CHTPressureDropSpec(
            output=dp_out,
            upstream_series_column="inlet_pressure/surfaceFieldValue.dat:areaAverage_p",
            downstream_series_column="outlet_pressure/surfaceFieldValue.dat:areaAverage_p",
            kinematic_density_kg_m3=None,
        )
    )
    measures.append(
        bridge.AcceptanceMeasure(
            measure_id="am_dp_enclosure",
            output_id="dp_enclosure",
            relation="less_or_equal",
            threshold=bridge.TypedQuantity(
                quantity_id="pressure_drop",
                values=(m["max_pressure_drop_pa_decimal"],),
                unit_symbol="Pa",
                frame_id="enclosure_frame",
                basis_id="scalar",
                sign_convention="positive_drop",
            ),
        )
    )

    return {
        "cases": [compiled.fine_dir, compiled.coarse_dir],
        "scope": scope,
        "quantity": compiled.primary_quantity,
        "cht_extractions": tuple(cht_specs),
        "acceptance_measures": tuple(measures),
    }


# ---------------------------------------------------------------------------
# 5. Offline CLI Entrypoint
# ---------------------------------------------------------------------------


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Compile STEP + JSON component-power/airflow spec into fine & coarse OpenFOAM CHT cases."
    )
    parser.add_argument("--step", type=Path, required=True, help="Input STEP Part-21 file path.")
    parser.add_argument("--spec", type=Path, required=True, help="Input CHT JSON specification path.")
    parser.add_argument(
        "--out-dir",
        type=Path,
        required=True,
        help="Target empty/new directory to write fine/, coarse/, and bridge_invocation.json.",
    )
    parser.add_argument(
        "--refinement-ratio",
        default=str(DEFAULT_REFINEMENT_RATIO),
        help="Per-axis fine/coarse cell multiplier (>= 1.1, default 1.35).",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Print canonical compilation manifest JSON to stdout.",
    )

    args = parser.parse_args(argv)
    try:
        compiled = compile_cht_case_ladder(
            step_path=args.step,
            spec_source=args.spec,
            output_dir=args.out_dir,
            refinement_ratio=args.refinement_ratio,
        )
    except CHTCompilerError as exc:
        print(json.dumps({"error": str(exc)}, sort_keys=True), file=sys.stderr)
        return 2

    if args.json:
        print(_canonical_json(compiled.manifest))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
