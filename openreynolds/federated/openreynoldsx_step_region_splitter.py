"""Minimal offline STEP multi-solid region splitter & watertightness verifier.

Splits multi-solid ISO-10303-21 STEP assemblies into named per-region binary STL
files (``<triSurface>/<region_id>.stl``) using OpenReynoldsX's pinned ``[cad]``
extras (``gmsh==4.15.2`` or ``build123d==0.13.0`` in Algebra mode) and verifies
every emitted STL with a zero-dependency topological and geometric auditor:
  - finite IEEE-754 coordinates & non-degenerate triangles
  - zero duplicate faces
  - watertight closure (``open_edges == 0``)
  - 2-manifold edges (``non_manifold_edges == 0``)
  - consistent half-edge winding (``inconsistent_winding_edges == 0``)
  - pinch-vertex fan connectivity (``non_manifold_vertices == 0``)
  - positive origin-shifted divergence signed volume (``outward_normals == True``)

Follows OpenReynoldsX CAD conventions (``cad_convert.py``, ``cad_audit.py``,
``b123d_api.py``):
  - Matches solids by 3D ``CenterOf.MASS`` in metres (never unstable OCC indices).
  - Resets OpenCASCADE static target-unit state in Gmsh via a minimal ``SEED_STEP``
    and uses ``MeshSizeMax``/``MeshSizeMin``/``MeshSizeFromCurvature`` (never
    ``Mesh.StlLinearDeflection``, which only governs STL import).
  - Exports per-region Gmsh STLs via temporary 2D physical groups removed after
    each ``gmsh.write()``.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import stat
import struct
import sys
import tempfile
from typing import Any, Literal, Protocol

MAX_STEP_BYTES = 128 * 1024 * 1024
MAX_SPEC_BYTES = 2 * 1024 * 1024
TOLERANCE_DEFAULT = 1e-8
CURVATURE_DEFAULT = 20.0

_OF_IDENT_RE = re.compile(r"^[A-Za-z][A-Za-z0-9_]{0,63}$")

# Minimal metre-declared Part-21 STEP seed to reset OpenCASCADE's static target-unit
# state across gmsh.initialize()/finalize() cycles (matches cad_convert.py).
_OCC_UNIT_SEED_STEP = (
    "ISO-10303-21;\n"
    "HEADER;\n"
    "FILE_DESCRIPTION(('OpenReynoldsX OCC unit reset seed'),'2;1');\n"
    "FILE_NAME('seed.step','2026-12-05T00:00:00',(''),(''),'','','');\n"
    "FILE_SCHEMA(('AUTOMOTIVE_DESIGN'));\n"
    "ENDSEC;\n"
    "DATA;\n"
    "#1=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT($,.METRE.));\n"
    "#2=CARTESIAN_POINT('',(0.,0.,0.));\n"
    "ENDSEC;\n"
    "END-ISO-10303-21;\n"
)

_UNIT_SCALES_M: dict[str, Decimal] = {
    "m": Decimal("1"),
    "mm": Decimal("0.001"),
    "cm": Decimal("0.01"),
    "um": Decimal("0.000001"),
    "in": Decimal("0.0254"),
    "ft": Decimal("0.3048"),
}


class STEPSplitError(ValueError):
    """Raised when STEP validation, solid matching, tessellation, or STL audit fails."""


# ---------------------------------------------------------------------------
# 1. Exact Decimal, Zero-Float JSON, and Symlink-Safe STEP Helpers
# ---------------------------------------------------------------------------


def _require_ident(value: Any, label: str) -> str:
    if not isinstance(value, str) or not _OF_IDENT_RE.fullmatch(value):
        raise STEPSplitError(
            f"{label} must match {_OF_IDENT_RE.pattern!r}, got {value!r}."
        )
    return value


def _dec(value: Any, label: str, *, positive: bool = False, nonnegative: bool = False) -> Decimal:
    if isinstance(value, bool) or value is None:
        raise STEPSplitError(f"{label} must be a finite number, got {value!r}.")
    if isinstance(value, Decimal):
        d = value
    elif isinstance(value, int):
        d = Decimal(value)
    elif isinstance(value, float):
        if not math.isfinite(value):
            raise STEPSplitError(f"{label} must be finite, got {value!r}.")
        d = Decimal(str(value))
    elif isinstance(value, str):
        s = value.strip()
        if not s:
            raise STEPSplitError(f"{label} must be non-empty.")
        try:
            d = Decimal(s)
        except InvalidOperation as exc:
            raise STEPSplitError(f"{label} is not a valid decimal: {value!r}.") from exc
    else:
        raise STEPSplitError(f"{label} has unsupported numeric type {type(value).__name__}.")
    if not d.is_finite():
        raise STEPSplitError(f"{label} must be finite, got {value!r}.")
    if positive and d <= 0:
        raise STEPSplitError(f"{label} must be > 0, got {d}.")
    if nonnegative and d < 0:
        raise STEPSplitError(f"{label} must be >= 0, got {d}.")
    return d


def _fmt_dec(value: Decimal | float | int, *, sig_digits: int | None = None) -> str:
    d = _dec(round(value, sig_digits) if (isinstance(value, float) and sig_digits) else value, "decimal")
    if d == 0:
        return "0"
    sign = "-" if d < 0 else ""
    mag = format(abs(d).normalize(), "f")
    mag = mag.rstrip("0").rstrip(".") if "." in mag else mag
    return f"{sign}{mag or '0'}"


def _canonical_json(obj: Any) -> str:
    def _check(v: Any) -> None:
        if isinstance(v, float):
            raise STEPSplitError(f"Forbidden float {v!r} in canonical JSON.")
        if isinstance(v, Mapping):
            for k, val in v.items():
                if not isinstance(k, str):
                    raise STEPSplitError("JSON keys must be strings.")
                _check(val)
        elif isinstance(v, (list, tuple)):
            for item in v:
                _check(item)

    _check(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)


def _read_regular_nofollow(path: Path, *, max_bytes: int, label: str) -> bytes:
    if path.is_symlink():
        raise STEPSplitError(f"{label} must not be a symlink: {path}")
    if not path.exists():
        raise STEPSplitError(f"{label} does not exist: {path}")
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_BINARY", 0)
    fd = os.open(path, flags)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise STEPSplitError(f"{label} must be a regular file: {path}")
        if st.st_size == 0:
            raise STEPSplitError(f"{label} is empty: {path}")
        if st.st_size > max_bytes:
            raise STEPSplitError(f"{label} exceeds {max_bytes}-byte limit: {path}")
        with os.fdopen(fd, "rb") as f:
            fd = -1
            data = f.read(max_bytes + 1)
    finally:
        if fd >= 0:
            os.close(fd)
    if len(data) > max_bytes:
        raise STEPSplitError(f"{label} exceeds {max_bytes}-byte limit: {path}")
    return data


def detect_step_length_unit_scale_m(step_bytes: bytes) -> Decimal:
    """Inspect ISO-10303-21 bytes to determine native file length unit in metres."""
    if b"\x00" in step_bytes:
        raise STEPSplitError("STEP file contains NUL bytes.")
    head = step_bytes[:4096].lstrip()
    if not head.startswith(b"ISO-10303-21;"):
        raise STEPSplitError("STEP file missing leading 'ISO-10303-21;' signature.")
    if b"HEADER;" not in step_bytes or b"DATA;" not in step_bytes or b"END-ISO-10303-21;" not in step_bytes[-4096:]:
        raise STEPSplitError("STEP file missing HEADER;/DATA;/END-ISO-10303-21; sections.")

    upper = step_bytes.decode("latin-1").upper()
    if re.search(r"CONVERSION_BASED_UNIT\s*\(\s*'INCH'", upper):
        return _UNIT_SCALES_M["in"]
    if re.search(r"CONVERSION_BASED_UNIT\s*\(\s*'FOOT'", upper):
        return _UNIT_SCALES_M["ft"]
    if re.search(r"SI_UNIT\s*\(\s*\.MILLI\.\s*,\s*\.METRE\.\s*\)", upper):
        return _UNIT_SCALES_M["mm"]
    if re.search(r"SI_UNIT\s*\(\s*\.CENTI\.\s*,\s*\.METRE\.\s*\)", upper):
        return _UNIT_SCALES_M["cm"]
    if re.search(r"SI_UNIT\s*\(\s*\.MICRO\.\s*,\s*\.METRE\.\s*\)", upper):
        return _UNIT_SCALES_M["um"]
    if re.search(r"SI_UNIT\s*\(\s*\$\s*,\s*\.METRE\.\s*\)", upper):
        return _UNIT_SCALES_M["m"]
    # OpenCASCADE default for unitless STEP files is millimetres unless overridden
    return _UNIT_SCALES_M["mm"]


# ---------------------------------------------------------------------------
# 2. Pure-Python STL Parser & Watertightness / Manifoldness / Winding Auditor
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class STLAuditReport:
    format: Literal["stl_binary", "stl_ascii"]
    vertices: int
    triangles: int
    edges: int
    degenerate_triangles: int
    duplicate_faces: int
    open_edges: int
    non_manifold_edges: int
    inconsistent_winding_edges: int
    non_manifold_vertices: int
    connected_components: int
    euler_characteristic: int
    watertight: bool
    manifold: bool
    outward_normals: bool
    passed: bool
    surface_area_m2: float
    signed_volume_m3: float
    bbox_min_m: tuple[float, float, float]
    bbox_max_m: tuple[float, float, float]
    violations: tuple[str, ...]

    def to_zero_float_dict(self) -> dict[str, Any]:
        return {
            "format": self.format,
            "vertices": self.vertices,
            "triangles": self.triangles,
            "edges": self.edges,
            "degenerate_triangles": self.degenerate_triangles,
            "duplicate_faces": self.duplicate_faces,
            "open_edges": self.open_edges,
            "non_manifold_edges": self.non_manifold_edges,
            "inconsistent_winding_edges": self.inconsistent_winding_edges,
            "non_manifold_vertices": self.non_manifold_vertices,
            "connected_components": self.connected_components,
            "euler_characteristic": self.euler_characteristic,
            "watertight": self.watertight,
            "manifold": self.manifold,
            "outward_normals": self.outward_normals,
            "passed": self.passed,
            "surface_area_m2_decimal": _fmt_dec(self.surface_area_m2, sig_digits=12),
            "signed_volume_m3_decimal": _fmt_dec(self.signed_volume_m3, sig_digits=12),
            "bbox_min_m_decimal": [_fmt_dec(v, sig_digits=9) for v in self.bbox_min_m],
            "bbox_max_m_decimal": [_fmt_dec(v, sig_digits=9) for v in self.bbox_max_m],
            "violations": list(self.violations),
        }


def _norm_zero(v: float) -> float:
    return 0.0 if v == 0.0 else v


def _weld_stl_vertices(
    raw_verts: list[tuple[float, float, float]],
    raw_faces: list[tuple[int, int, int]],
    weld_tol: float | None = None,
) -> tuple[list[tuple[float, float, float]], list[tuple[int, int, int]]]:
    welded: list[tuple[float, float, float]] = []
    remap: list[int] = []

    if weld_tol is None or weld_tol <= 0.0:
        idx_by_coord: dict[tuple[float, float, float], int] = {}
        for x, y, z in raw_verts:
            pt = (_norm_zero(x), _norm_zero(y), _norm_zero(z))
            idx = idx_by_coord.get(pt)
            if idx is None:
                idx = len(welded)
                idx_by_coord[pt] = idx
                welded.append(pt)
            remap.append(idx)
    else:
        grid: dict[tuple[int, int, int], list[int]] = defaultdict(list)
        for x, y, z in raw_verts:
            nx, ny, nz = _norm_zero(x), _norm_zero(y), _norm_zero(z)
            gx, gy, gz = math.floor(nx / weld_tol), math.floor(ny / weld_tol), math.floor(nz / weld_tol)
            best_idx: int | None = None
            best_d = weld_tol
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    for dz in (-1, 0, 1):
                        for cand in grid.get((gx + dx, gy + dy, gz + dz), ()):
                            vx, vy, vz = welded[cand]
                            d = math.hypot(nx - vx, ny - vy, nz - vz)
                            if d <= best_d and (best_idx is None or d < best_d or cand < best_idx):
                                best_d = d
                                best_idx = cand
            if best_idx is None:
                best_idx = len(welded)
                welded.append((nx, ny, nz))
                grid[(gx, gy, gz)].append(best_idx)
            remap.append(best_idx)

    faces = [(remap[a], remap[b], remap[c]) for a, b, c in raw_faces]
    return welded, faces


def parse_stl_bytes(
    raw: bytes, *, weld_tol: float | None = None
) -> tuple[Literal["stl_binary", "stl_ascii"], list[tuple[float, float, float]], list[tuple[int, int, int]]]:
    """Parse Binary (exact 84 + 50*N disambiguation) or ASCII STL bytes."""
    if len(raw) >= 84:
        tri_count = struct.unpack_from("<I", raw, 80)[0]
        if len(raw) == 84 + 50 * tri_count:
            # Disambiguate rare 84+50*N ASCII coincidence by checking 'solid ' + ASCII-only text
            is_ascii_coincidence = False
            if raw[:6].lower() == b"solid " and b"facet" in raw[:512].lower():
                try:
                    raw.decode("ascii")
                    is_ascii_coincidence = True
                except UnicodeDecodeError:
                    is_ascii_coincidence = False
            if not is_ascii_coincidence:
                raw_verts: list[tuple[float, float, float]] = []
                raw_faces: list[tuple[int, int, int]] = []
                for i in range(tri_count):
                    vals = struct.unpack_from("<12fH", raw, 84 + 50 * i)
                    if not all(math.isfinite(c) for c in vals[:12]):
                        raise STEPSplitError(f"Non-finite float in binary STL triangle {i}.")
                    b = 3 * i
                    raw_verts.append((vals[3], vals[4], vals[5]))
                    raw_verts.append((vals[6], vals[7], vals[8]))
                    raw_verts.append((vals[9], vals[10], vals[11]))
                    raw_faces.append((b, b + 1, b + 2))
                verts, faces = _weld_stl_vertices(raw_verts, raw_faces, weld_tol=weld_tol)
                return ("stl_binary", verts, faces)

    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise STEPSplitError(f"Truncated binary STL or invalid UTF-8 ASCII STL: {exc}") from exc

    raw_verts = []
    raw_faces = []
    loop_verts: list[tuple[float, float, float]] = []
    state = "OUTSIDE"

    for lineno, raw_line in enumerate(text.splitlines(), start=1):
        line = raw_line.strip()
        if not line:
            continue
        toks = line.split()
        head = toks[0].lower()
        if state == "OUTSIDE":
            if head != "solid":
                raise STEPSplitError(f"ASCII STL line {lineno}: expected 'solid', got {toks[0]!r}.")
            state = "IN_SOLID"
        elif state == "IN_SOLID":
            if head == "facet" and len(toks) == 5 and toks[1].lower() == "normal":
                for c in toks[2:5]:
                    if not math.isfinite(float(c)):
                        raise STEPSplitError(f"Non-finite normal at line {lineno}.")
                state = "IN_FACET"
            elif head == "endsolid":
                state = "OUTSIDE"
            else:
                raise STEPSplitError(f"ASCII STL line {lineno}: unexpected {line!r}.")
        elif state == "IN_FACET":
            if head == "outer" and len(toks) == 2 and toks[1].lower() == "loop":
                loop_verts = []
                state = "IN_LOOP"
            else:
                raise STEPSplitError(f"ASCII STL line {lineno}: expected 'outer loop'.")
        elif state == "IN_LOOP":
            if head == "vertex" and len(toks) == 4:
                vx, vy, vz = float(toks[1]), float(toks[2]), float(toks[3])
                if not (math.isfinite(vx) and math.isfinite(vy) and math.isfinite(vz)):
                    raise STEPSplitError(f"Non-finite vertex at line {lineno}.")
                loop_verts.append((vx, vy, vz))
            elif head == "endloop" and len(loop_verts) == 3:
                b = len(raw_verts)
                raw_verts.extend(loop_verts)
                raw_faces.append((b, b + 1, b + 2))
                state = "END_LOOP"
            else:
                raise STEPSplitError(f"ASCII STL line {lineno}: malformed loop.")
        elif state == "END_LOOP":
            if head == "endfacet":
                state = "IN_SOLID"
            else:
                raise STEPSplitError(f"ASCII STL line {lineno}: expected 'endfacet'.")

    if state != "OUTSIDE":
        raise STEPSplitError("ASCII STL ended before 'endsolid'.")
    verts, faces = _weld_stl_vertices(raw_verts, raw_faces, weld_tol=weld_tol)
    return ("stl_ascii", verts, faces)


def audit_stl_watertightness(
    stl_source: str | Path | bytes,
    *,
    weld_tol: float | None = None,
    min_triangle_area: float = 1e-24,
) -> STLAuditReport:
    """Audit STL watertightness, edge/vertex manifoldness, winding, and positive volume."""
    if isinstance(stl_source, (str, Path)):
        raw = _read_regular_nofollow(Path(stl_source), max_bytes=MAX_STEP_BYTES, label="STL file")
    elif isinstance(stl_source, bytes):
        raw = stl_source
    else:
        raise STEPSplitError(f"Unsupported STL input type: {type(stl_source).__name__}")

    fmt, verts, faces = parse_stl_bytes(raw, weld_tol=weld_tol)
    if not faces:
        return STLAuditReport(
            format=fmt,
            vertices=len(verts),
            triangles=0,
            edges=0,
            degenerate_triangles=0,
            duplicate_faces=0,
            open_edges=0,
            non_manifold_edges=0,
            inconsistent_winding_edges=0,
            non_manifold_vertices=0,
            connected_components=0,
            euler_characteristic=0,
            watertight=False,
            manifold=False,
            outward_normals=False,
            passed=False,
            surface_area_m2=0.0,
            signed_volume_m3=0.0,
            bbox_min_m=(0.0, 0.0, 0.0),
            bbox_max_m=(0.0, 0.0, 0.0),
            violations=("empty_mesh",),
        )

    ox, oy, oz = verts[faces[0][0]]
    vol6_terms: list[float] = []
    area_terms: list[float] = []
    degenerate = 0
    duplicate = 0
    seen_faces: set[tuple[int, int, int]] = set()
    directed_edges: Counter[tuple[int, int]] = Counter()
    undirected_faces: dict[tuple[int, int], list[int]] = defaultdict(list)
    vertex_faces: dict[int, list[int]] = defaultdict(list)
    used_verts: set[int] = set()

    for f_idx, (a, b, c) in enumerate(faces):
        va, vb, vc = verts[a], verts[b], verts[c]
        p0 = (va[0] - ox, va[1] - oy, va[2] - oz)
        p1 = (vb[0] - ox, vb[1] - oy, vb[2] - oz)
        p2 = (vc[0] - ox, vc[1] - oy, vc[2] - oz)
        e1 = (p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2])
        e2 = (p2[0] - p0[0], p2[1] - p0[1], p2[2] - p0[2])
        cx = e1[1] * e2[2] - e1[2] * e2[1]
        cy = e1[2] * e2[0] - e1[0] * e2[2]
        cz = e1[0] * e2[1] - e1[1] * e2[0]
        area = 0.5 * math.hypot(cx, cy, cz)
        if (a == b or b == c or a == c) or area <= min_triangle_area:
            degenerate += 1
        else:
            fkey = (a, b, c) if a <= b <= c else tuple(sorted((a, b, c)))  # type: ignore[assignment]
            if fkey in seen_faces:
                duplicate += 1
            else:
                seen_faces.add(fkey)

        c12x = p1[1] * p2[2] - p1[2] * p2[1]
        c12y = p1[2] * p2[0] - p1[0] * p2[2]
        c12z = p1[0] * p2[1] - p1[1] * p2[0]
        vol6_terms.append(p0[0] * c12x + p0[1] * c12y + p0[2] * c12z)
        area_terms.append(area)

        for v in {a, b, c}:
            used_verts.add(v)
            vertex_faces[v].append(f_idx)
        for u, w in ((a, b), (b, c), (c, a)):
            if u != w:
                directed_edges[(u, w)] += 1
                ekey = (u, w) if u < w else (w, u)
                undirected_faces[ekey].append(f_idx)

    open_edges = 0
    non_manifold_edges = 0
    inconsistent_winding = 0
    face_adj: dict[int, set[int]] = defaultdict(set)

    for (u, w), inc_faces in undirected_faces.items():
        cnt = len(inc_faces)
        if cnt == 1:
            open_edges += 1
        elif cnt > 2:
            non_manifold_edges += 1
        else:
            if directed_edges[(u, w)] != 1 or directed_edges[(w, u)] != 1:
                inconsistent_winding += 1
        if cnt >= 2:
            first = inc_faces[0]
            for other in inc_faces[1:]:
                face_adj[first].add(other)
                face_adj[other].add(first)

    # Pinch-vertex detection: incident faces around every vertex must share edge-connected fan
    non_manifold_vertices = 0
    for v, inc in vertex_faces.items():
        if len(inc) <= 1:
            continue
        inc_set = set(inc)
        visited = {inc[0]}
        queue = deque([inc[0]])
        while queue:
            cur_f = queue.popleft()
            a, b, c = faces[cur_f]
            for u, w in ((a, b), (b, c), (c, a)):
                if v not in (u, w) or u == w:
                    continue
                ekey = (u, w) if u < w else (w, u)
                for nbr in undirected_faces[ekey]:
                    if nbr in inc_set and nbr not in visited:
                        visited.add(nbr)
                        queue.append(nbr)
        if len(visited) != len(inc_set):
            non_manifold_vertices += 1

    # Connected shell components
    seen_comp: set[int] = set()
    components = 0
    for f_idx in range(len(faces)):
        if f_idx in seen_comp:
            continue
        components += 1
        seen_comp.add(f_idx)
        q = deque([f_idx])
        while q:
            cur_f = q.popleft()
            for nbr in face_adj[cur_f]:
                if nbr not in seen_comp:
                    seen_comp.add(nbr)
                    q.append(nbr)

    signed_vol = math.fsum(vol6_terms) / 6.0
    surf_area = math.fsum(area_terms)
    euler = len(used_verts) - len(undirected_faces) + len(faces)

    xs = [verts[v][0] for v in used_verts]
    ys = [verts[v][1] for v in used_verts]
    zs = [verts[v][2] for v in used_verts]
    bmin = (min(xs), min(ys), min(zs))
    bmax = (max(xs), max(ys), max(zs))

    watertight = open_edges == 0 and degenerate == 0
    manifold = (
        watertight
        and duplicate == 0
        and non_manifold_edges == 0
        and inconsistent_winding == 0
        and non_manifold_vertices == 0
    )
    outward = signed_vol > 0.0

    violations: list[str] = []
    if degenerate > 0:
        violations.append(f"degenerate_triangles={degenerate}")
    if duplicate > 0:
        violations.append(f"duplicate_faces={duplicate}")
    if open_edges > 0:
        violations.append(f"open_edges={open_edges}")
    if non_manifold_edges > 0:
        violations.append(f"non_manifold_edges={non_manifold_edges}")
    if inconsistent_winding > 0:
        violations.append(f"inconsistent_winding_edges={inconsistent_winding}")
    if non_manifold_vertices > 0:
        violations.append(f"non_manifold_vertices={non_manifold_vertices}")
    if not outward:
        violations.append(f"non_positive_signed_volume={signed_vol:.6g}")

    passed = manifold and outward
    return STLAuditReport(
        format=fmt,
        vertices=len(used_verts),
        triangles=len(faces),
        edges=len(undirected_faces),
        degenerate_triangles=degenerate,
        duplicate_faces=duplicate,
        open_edges=open_edges,
        non_manifold_edges=non_manifold_edges,
        inconsistent_winding_edges=inconsistent_winding,
        non_manifold_vertices=non_manifold_vertices,
        connected_components=components,
        euler_characteristic=euler,
        watertight=watertight,
        manifold=manifold,
        outward_normals=outward,
        passed=passed,
        surface_area_m2=_norm_zero(surf_area),
        signed_volume_m3=_norm_zero(signed_vol),
        bbox_min_m=bmin,
        bbox_max_m=bmax,
        violations=tuple(violations),
    )


# ---------------------------------------------------------------------------
# 3. Deterministic Solid-to-Region Matching & CAD Kernel Adapters
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class RegionSelector:
    region_id: str
    center_of_mass_m: tuple[Decimal, Decimal, Decimal] | None = None
    tolerance_m: Decimal = Decimal("0.002")
    bbox_contains_m: tuple[Decimal, Decimal, Decimal] | None = None

    def __post_init__(self) -> None:
        _require_ident(self.region_id, "region_id")
        if (self.center_of_mass_m is None) == (self.bbox_contains_m is None):
            raise STEPSplitError(
                f"Region {self.region_id!r} requires exactly one of center_of_mass_m or bbox_contains_m."
            )
        if self.tolerance_m <= 0:
            raise STEPSplitError(f"Region {self.region_id!r} tolerance_m must be > 0.")


@dataclass(frozen=True, slots=True)
class CandidateSolid:
    solid_index: int
    center_of_mass_m: tuple[float, float, float]
    volume_m3: float
    bbox_min_m: tuple[float, float, float]
    bbox_max_m: tuple[float, float, float]
    handle: Any


def load_region_selectors(data: Mapping[str, Any]) -> tuple[tuple[RegionSelector, ...], bool]:
    raw_list = data.get("regions") or data.get("components")
    if not isinstance(raw_list, list) or not raw_list:
        raise STEPSplitError("Spec must provide a non-empty 'regions' or 'components' array.")

    seen: set[str] = set()
    selectors: list[RegionSelector] = []
    for idx, item in enumerate(raw_list):
        if not isinstance(item, Mapping):
            raise STEPSplitError(f"Region entry [{idx}] must be an object.")
        reg_id = _require_ident(item.get("region_id"), f"regions[{idx}].region_id")
        if reg_id in seen:
            raise STEPSplitError(f"Duplicate region_id: {reg_id!r}")
        seen.add(reg_id)

        com_raw = item.get("center_of_mass_m")
        box_raw = item.get("bbox_contains_m")
        tol = _dec(item.get("tolerance_m", "0.002"), f"{reg_id}.tolerance_m", positive=True)

        com: tuple[Decimal, Decimal, Decimal] | None = None
        if com_raw is not None:
            if not isinstance(com_raw, list) or len(com_raw) != 3:
                raise STEPSplitError(f"{reg_id}.center_of_mass_m must be a 3-element array.")
            com = (_dec(com_raw[0], "cx"), _dec(com_raw[1], "cy"), _dec(com_raw[2], "cz"))

        box_pt: tuple[Decimal, Decimal, Decimal] | None = None
        if box_raw is not None:
            if not isinstance(box_raw, list) or len(box_raw) != 3:
                raise STEPSplitError(f"{reg_id}.bbox_contains_m must be a 3-element array.")
            box_pt = (_dec(box_raw[0], "px"), _dec(box_raw[1], "py"), _dec(box_raw[2], "pz"))

        selectors.append(
            RegionSelector(
                region_id=reg_id,
                center_of_mass_m=com,
                tolerance_m=tol,
                bbox_contains_m=box_pt,
            )
        )

    require_exhaustive = bool(data.get("require_exhaustive", False))
    return tuple(selectors), require_exhaustive


def match_solids_to_regions(
    solids: Sequence[CandidateSolid],
    selectors: Sequence[RegionSelector],
    *,
    require_exhaustive: bool = False,
) -> dict[str, CandidateSolid]:
    """Match OCC solids to named regions via strict 1-to-1 geometric bijection."""
    if not solids:
        raise STEPSplitError("STEP file contains zero 3D solids.")
    if require_exhaustive and len(solids) != len(selectors):
        raise STEPSplitError(
            f"require_exhaustive=True but STEP has {len(solids)} solid(s) vs {len(selectors)} selector(s)."
        )

    matched: dict[str, CandidateSolid] = {}
    claimed_indices: dict[int, str] = {}

    for sel in selectors:
        hits: list[CandidateSolid] = []
        if sel.center_of_mass_m is not None:
            tx, ty, tz = (float(c) for c in sel.center_of_mass_m)
            tol = float(sel.tolerance_m)
            for sol in solids:
                sx, sy, sz = sol.center_of_mass_m
                if math.hypot(sx - tx, sy - ty, sz - tz) <= tol:
                    hits.append(sol)
        else:
            if sel.bbox_contains_m is None:
                raise STEPSplitError(f"Region {sel.region_id!r} missing bbox_contains_m selector.")
            px, py, pz = (float(c) for c in sel.bbox_contains_m)
            for sol in solids:
                x0, y0, z0 = sol.bbox_min_m
                x1, y1, z1 = sol.bbox_max_m
                if x0 <= px <= x1 and y0 <= py <= y1 and z0 <= pz <= z1:
                    hits.append(sol)

        if not hits:
            raise STEPSplitError(f"No STEP solid matched region {sel.region_id!r}.")
        if len(hits) > 1:
            raise STEPSplitError(
                f"Ambiguous match for region {sel.region_id!r}: {len(hits)} solids matched."
            )
        winner = hits[0]
        if winner.solid_index in claimed_indices:
            other = claimed_indices[winner.solid_index]
            raise STEPSplitError(
                f"STEP solid #{winner.solid_index} claimed by both {other!r} and {sel.region_id!r}."
            )
        claimed_indices[winner.solid_index] = sel.region_id
        matched[sel.region_id] = winner

    return matched


# ---------------------------------------------------------------------------
# 4. Pinned Gmsh 4.15.2 & build123d 0.13.0 Tessellation Backends
# ---------------------------------------------------------------------------


class TessellationAdapter(Protocol):
    """Protocol allowing injection of mock or custom CAD tessellators in tests."""

    backend_name: str

    def split_and_export(
        self,
        step_path: Path,
        step_bytes: bytes,
        selectors: Sequence[RegionSelector],
        out_dir: Path,
        *,
        clmax_m: float,
        clmin_m: float,
        curvature: float,
        unit_override: str | None,
        conformal_interfaces: bool,
        require_exhaustive: bool,
    ) -> dict[str, CandidateSolid]: ...


def _reset_gmsh_occ_unit(gmsh_mod: Any) -> None:
    """Import a 1-point metre STEP seed to clear OpenCASCADE's static target-unit state."""
    with tempfile.NamedTemporaryFile(suffix=".step", delete=False) as tmp:
        tmp.write(_OCC_UNIT_SEED_STEP.encode("ascii"))
        seed_path = Path(tmp.name)
    try:
        gmsh_mod.model.add("_orx_unit_seed")
        gmsh_mod.option.setString("Geometry.OCCTargetUnit", "M")
        gmsh_mod.model.occ.importShapes(str(seed_path))
        gmsh_mod.model.remove()
    finally:
        seed_path.unlink(missing_ok=True)


class Gmsh415Adapter:
    """Gmsh 4.15.2 OCC solid splitter matching OpenReynoldsX cad_convert.py."""

    backend_name = "gmsh-4.15.2"

    def __init__(self, gmsh_module: Any | None = None) -> None:
        if gmsh_module is None:
            import gmsh as gmsh_module  # type: ignore[import-not-found]
        self._gmsh = gmsh_module

    def split_and_export(
        self,
        step_path: Path,
        step_bytes: bytes,
        selectors: Sequence[RegionSelector],
        out_dir: Path,
        *,
        clmax_m: float,
        clmin_m: float,
        curvature: float,
        unit_override: str | None,
        conformal_interfaces: bool,
        require_exhaustive: bool,
    ) -> dict[str, CandidateSolid]:
        gmsh = self._gmsh
        gmsh.initialize()
        try:
            gmsh.option.setNumber("General.Terminal", 0)
            gmsh.option.setNumber("Geometry.Tolerance", TOLERANCE_DEFAULT)
            _reset_gmsh_occ_unit(gmsh)

            gmsh.model.add(step_path.stem)
            if unit_override is None:
                gmsh.option.setString("Geometry.OCCTargetUnit", "M")
            entities = gmsh.model.occ.importShapes(str(step_path))
            if unit_override is not None:
                scale = float(_UNIT_SCALES_M[unit_override])
                if scale != 1.0:
                    gmsh.model.occ.dilate(entities, 0.0, 0.0, 0.0, scale, scale, scale)

            vol_entities = [(d, t) for (d, t) in gmsh.model.occ.getEntities(3)]
            if conformal_interfaces and len(vol_entities) > 1:
                gmsh.model.occ.fragment(vol_entities, [])

            gmsh.model.occ.synchronize()

            solids_3d = gmsh.model.getEntities(3)
            candidates: list[CandidateSolid] = []
            for idx, (dim, tag) in enumerate(solids_3d):
                com = tuple(float(x) for x in gmsh.model.occ.getCenterOfMass(dim, tag))
                vol = float(gmsh.model.occ.getMass(dim, tag))
                bb = gmsh.model.getBoundingBox(dim, tag)
                bnd = gmsh.model.getBoundary([(dim, tag)], combined=True, oriented=False, recursive=False)
                surf_tags = sorted({abs(s_tag) for (s_dim, s_tag) in bnd if s_dim == 2})
                candidates.append(
                    CandidateSolid(
                        solid_index=idx,
                        center_of_mass_m=(com[0], com[1], com[2]),
                        volume_m3=vol,
                        bbox_min_m=(float(bb[0]), float(bb[1]), float(bb[2])),
                        bbox_max_m=(float(bb[3]), float(bb[4]), float(bb[5])),
                        handle=surf_tags,
                    )
                )

            matched = match_solids_to_regions(
                candidates, selectors, require_exhaustive=require_exhaustive
            )

            gmsh.option.setNumber("Mesh.MeshSizeMax", clmax_m)
            gmsh.option.setNumber("Mesh.MeshSizeMin", clmin_m)
            gmsh.option.setNumber("Mesh.MeshSizeFromCurvature", curvature)
            gmsh.option.setNumber("Mesh.Binary", 1)
            gmsh.model.mesh.generate(2)

            elem_types, _, _ = gmsh.model.mesh.getElements(2)
            for etype in elem_types:
                props = gmsh.model.mesh.getElementProperties(etype)
                if props[3] != 3:
                    raise STEPSplitError(f"Gmsh generated non-3-node surface element type {etype}.")

            out_dir.mkdir(parents=True, exist_ok=True)
            for reg_id, cand in matched.items():
                target_stl = out_dir / f"{reg_id}.stl"
                phys = gmsh.model.addPhysicalGroup(2, cand.handle, name=reg_id)
                try:
                    gmsh.write(str(target_stl))
                finally:
                    gmsh.model.removePhysicalGroups([(2, phys)])

            _reset_gmsh_occ_unit(gmsh)
            return matched
        finally:
            gmsh.finalize()


class Build123d013Adapter:
    """build123d 0.13.0 Algebra-mode solid splitter matching b123d_api.py."""

    backend_name = "build123d-0.13.0"

    def __init__(self, b123d_module: Any | None = None) -> None:
        if b123d_module is None:
            import build123d as b123d_module  # type: ignore[import-not-found]
        self._b123d = b123d_module

    def split_and_export(
        self,
        step_path: Path,
        step_bytes: bytes,
        selectors: Sequence[RegionSelector],
        out_dir: Path,
        *,
        clmax_m: float,
        clmin_m: float,
        curvature: float,
        unit_override: str | None,
        conformal_interfaces: bool,
        require_exhaustive: bool,
    ) -> dict[str, CandidateSolid]:
        b123d = self._b123d
        # build123d.import_step normalizes STEP imports into millimetres (1e-3 m).
        # Allow unit_override when the STEP carried unitless raw coordinates.
        scale_m = float(_UNIT_SCALES_M[unit_override]) if unit_override is not None else 0.001

        shape = b123d.import_step(str(step_path))
        raw_solids = list(shape.solids())

        candidates: list[CandidateSolid] = []
        for idx, raw_sol in enumerate(raw_solids):
            valid_attr = getattr(raw_sol, "is_valid", True)
            is_valid = valid_attr() if callable(valid_attr) else bool(valid_attr)
            if not is_valid:
                raise STEPSplitError(f"build123d reported invalid B-Rep topology on solid #{idx}.")

            sol_m = raw_sol.scale(scale_m) if scale_m != 1.0 else raw_sol
            com_vec = sol_m.center(b123d.CenterOf.MASS)
            bb = sol_m.bounding_box()
            candidates.append(
                CandidateSolid(
                    solid_index=idx,
                    center_of_mass_m=(float(com_vec.X), float(com_vec.Y), float(com_vec.Z)),
                    volume_m3=float(sol_m.volume),
                    bbox_min_m=(float(bb.min.X), float(bb.min.Y), float(bb.min.Z)),
                    bbox_max_m=(float(bb.max.X), float(bb.max.Y), float(bb.max.Z)),
                    handle=sol_m,
                )
            )

        matched = match_solids_to_regions(
            candidates, selectors, require_exhaustive=require_exhaustive
        )

        # Derive linear chordal tolerance from target mesh size & curvature density
        linear_tol = max(1e-6, min(clmax_m * 0.1, clmin_m))
        angular_tol = max(0.05, 2.0 * math.pi / max(8.0, curvature))

        out_dir.mkdir(parents=True, exist_ok=True)
        for reg_id, cand in matched.items():
            target_stl = out_dir / f"{reg_id}.stl"
            ok = b123d.export_stl(
                cand.handle,
                str(target_stl),
                tolerance=linear_tol,
                angular_tolerance=angular_tol,
            )
            if ok is False or not target_stl.is_file():
                raise STEPSplitError(f"build123d export_stl failed for region {reg_id!r}.")

        return matched


def resolve_cad_adapter(
    backend: Literal["auto", "gmsh", "build123d"] = "auto",
) -> TessellationAdapter:
    if backend == "gmsh":
        return Gmsh415Adapter()
    if backend == "build123d":
        return Build123d013Adapter()
    if backend == "auto":
        try:
            return Gmsh415Adapter()
        except ImportError:
            try:
                return Build123d013Adapter()
            except ImportError as exc:
                raise STEPSplitError(
                    "Neither 'gmsh' (4.15.2) nor 'build123d' (0.13.0) is installed; "
                    "install openreynolds[cad] or inject a custom TessellationAdapter."
                ) from exc
    raise STEPSplitError(f"Unsupported CAD backend: {backend!r}")


# ---------------------------------------------------------------------------
# 5. High-Level Multi-Solid Split + Watertightness Gate
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class SplitRegionsResult:
    output_dir: Path
    manifest_path: Path
    manifest: dict[str, Any]
    audits: dict[str, STLAuditReport]


def split_step_into_region_stls(
    *,
    step_path: str | Path,
    spec_source: str | Path | Mapping[str, Any],
    output_dir: str | Path,
    backend: Literal["auto", "gmsh", "build123d"] = "auto",
    adapter: TessellationAdapter | None = None,
    clmax_m: float = 0.002,
    clmin_m: float = 0.0001,
    curvature: float = CURVATURE_DEFAULT,
    unit_override: str | None = None,
    conformal_interfaces: bool = True,
    weld_tol: float | None = None,
) -> SplitRegionsResult:
    """Split a multi-solid STEP into named <region_id>.stl files and enforce watertightness."""
    if not (math.isfinite(clmax_m) and math.isfinite(clmin_m) and 0 < clmin_m <= clmax_m):
        raise STEPSplitError(f"Require 0 < clmin_m <= clmax_m, got clmin={clmin_m}, clmax={clmax_m}.")
    if unit_override is not None and unit_override not in _UNIT_SCALES_M:
        raise STEPSplitError(
            f"Unsupported unit_override {unit_override!r}; expected one of {sorted(_UNIT_SCALES_M)}."
        )

    step_p = Path(step_path)
    step_bytes = _read_regular_nofollow(step_p, max_bytes=MAX_STEP_BYTES, label="STEP file")
    detected_scale = detect_step_length_unit_scale_m(step_bytes)
    step_sha256 = hashlib.sha256(step_bytes).hexdigest()

    if isinstance(spec_source, (str, Path)):
        spec_bytes = _read_regular_nofollow(
            Path(spec_source), max_bytes=MAX_SPEC_BYTES, label="Region spec JSON"
        )
        spec_dict = json.loads(spec_bytes.decode("utf-8"), parse_float=Decimal)
    elif isinstance(spec_source, Mapping):
        spec_dict = dict(spec_source)
    else:
        raise STEPSplitError("spec_source must be a JSON path or Mapping.")

    selectors, require_exhaustive = load_region_selectors(spec_dict)

    out_p = Path(output_dir)
    if out_p.is_symlink():
        raise STEPSplitError(f"Output directory must not be a symlink: {out_p}")
    out_p.mkdir(parents=True, exist_ok=True)
    out_p = out_p.resolve(strict=True)

    for sel in selectors:
        target = out_p / f"{sel.region_id}.stl"
        if target.exists() or target.is_symlink():
            raise STEPSplitError(f"Refusing to overwrite existing STL: {target}")

    cad = adapter if adapter is not None else resolve_cad_adapter(backend)
    staging = Path(tempfile.mkdtemp(prefix="orx_stl_split_"))
    try:
        matched = cad.split_and_export(
            step_p.resolve(strict=True),
            step_bytes,
            selectors,
            staging,
            clmax_m=clmax_m,
            clmin_m=clmin_m,
            curvature=curvature,
            unit_override=unit_override,
            conformal_interfaces=conformal_interfaces,
            require_exhaustive=require_exhaustive,
        )

        audits: dict[str, STLAuditReport] = {}
        region_entries: list[dict[str, Any]] = []
        failed_regions: list[str] = []

        for sel in selectors:
            reg_id = sel.region_id
            staged_stl = staging / f"{reg_id}.stl"
            if not staged_stl.is_file():
                raise STEPSplitError(f"CAD backend did not emit expected STL for {reg_id!r}.")
            stl_bytes = staged_stl.read_bytes()
            audit = audit_stl_watertightness(stl_bytes, weld_tol=weld_tol)
            audits[reg_id] = audit
            if not audit.passed:
                failed_regions.append(f"{reg_id} ({', '.join(audit.violations)})")

            cand = matched[reg_id]
            region_entries.append(
                {
                    "region_id": reg_id,
                    "file": f"{reg_id}.stl",
                    "stl_sha256": hashlib.sha256(stl_bytes).hexdigest(),
                    "stl_bytes": len(stl_bytes),
                    "cad_center_of_mass_m_decimal": [
                        _fmt_dec(c, sig_digits=9) for c in cand.center_of_mass_m
                    ],
                    "cad_volume_m3_decimal": _fmt_dec(cand.volume_m3, sig_digits=12),
                    "audit": audit.to_zero_float_dict(),
                }
            )

        if failed_regions:
            raise STEPSplitError(
                "Watertightness/manifoldness gate failed on emitted STL(s): "
                + "; ".join(failed_regions)
            )

        # Promote verified STLs atomically into output_dir
        for sel in selectors:
            shutil.copyfile(staging / f"{sel.region_id}.stl", out_p / f"{sel.region_id}.stl")

        manifest: dict[str, Any] = {
            "schema": "openreynoldsx.step-regions-manifest/v1",
            "backend": cad.backend_name,
            "source_step": step_p.name,
            "step_sha256": step_sha256,
            "detected_step_unit_metres_decimal": _fmt_dec(detected_scale),
            "unit_override": unit_override,
            "clmax_m_decimal": _fmt_dec(clmax_m, sig_digits=9),
            "clmin_m_decimal": _fmt_dec(clmin_m, sig_digits=9),
            "conformal_interfaces": conformal_interfaces,
            "regions": region_entries,
        }
        manifest_path = out_p / "regions_manifest.json"
        manifest_path.write_text(_canonical_json(manifest) + "\n", encoding="utf-8")

        return SplitRegionsResult(
            output_dir=out_p,
            manifest_path=manifest_path,
            manifest=manifest,
            audits=audits,
        )
    finally:
        shutil.rmtree(staging, ignore_errors=True)


def populate_cht_ladder_trisurfaces(
    *,
    step_path: str | Path,
    spec_source: str | Path | Mapping[str, Any],
    ladder_dir: str | Path,
    coarse_clmax_m: float = 0.002,
    refinement_ratio: float = 1.35,
    clmin_m: float = 0.0001,
    backend: Literal["auto", "gmsh", "build123d"] = "auto",
    adapter: TessellationAdapter | None = None,
    unit_override: str | None = None,
) -> tuple[SplitRegionsResult, SplitRegionsResult]:
    """Populate coarse/constant/triSurface and fine/constant/triSurface for a CHT ladder."""
    if refinement_ratio < 1.1:
        raise STEPSplitError("refinement_ratio must be >= 1.1.")
    root = Path(ladder_dir).resolve(strict=True)
    coarse_tri = root / "coarse" / "constant" / "triSurface"
    fine_tri = root / "fine" / "constant" / "triSurface"
    if not coarse_tri.is_dir() or not fine_tri.is_dir():
        raise STEPSplitError(
            f"Expected compiled CHT ladder with coarse/ and fine/ constant/triSurface under {root}."
        )
    fine_clmax = max(clmin_m, coarse_clmax_m / refinement_ratio)
    coarse_res = split_step_into_region_stls(
        step_path=step_path,
        spec_source=spec_source,
        output_dir=coarse_tri,
        backend=backend,
        adapter=adapter,
        clmax_m=coarse_clmax_m,
        clmin_m=clmin_m,
        unit_override=unit_override,
    )
    fine_res = split_step_into_region_stls(
        step_path=step_path,
        spec_source=spec_source,
        output_dir=fine_tri,
        backend=backend,
        adapter=adapter,
        clmax_m=fine_clmax,
        clmin_m=clmin_m,
        unit_override=unit_override,
    )
    return (fine_res, coarse_res)


# ---------------------------------------------------------------------------
# 6. Offline CLI Entrypoint
# ---------------------------------------------------------------------------


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Split multi-solid STEP assembly into watertight per-region binary STL files."
    )
    parser.add_argument("--step", type=Path, required=True, help="Input STEP Part-21 path.")
    parser.add_argument(
        "--spec",
        type=Path,
        required=True,
        help="JSON spec containing regions/components with center_of_mass_m or bbox_contains_m.",
    )
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out-dir", type=Path, help="Single triSurface output directory.")
    group.add_argument(
        "--case-ladder-dir",
        type=Path,
        help="Compiled CHT ladder root containing fine/ and coarse/ case directories.",
    )
    parser.add_argument("--backend", choices=("auto", "gmsh", "build123d"), default="auto")
    parser.add_argument("--clmax-m", type=float, default=0.002)
    parser.add_argument("--clmin-m", type=float, default=0.0001)
    parser.add_argument("--refinement-ratio", type=float, default=1.35)
    parser.add_argument("--unit", choices=tuple(sorted(_UNIT_SCALES_M)), default=None)
    parser.add_argument("--no-conformal", action="store_true")
    parser.add_argument("--json", action="store_true")

    args = parser.parse_args(argv)
    try:
        if args.out_dir is not None:
            res = split_step_into_region_stls(
                step_path=args.step,
                spec_source=args.spec,
                output_dir=args.out_dir,
                backend=args.backend,
                clmax_m=args.clmax_m,
                clmin_m=args.clmin_m,
                unit_override=args.unit,
                conformal_interfaces=not args.no_conformal,
            )
            if args.json:
                print(_canonical_json(res.manifest))
        else:
            fine_res, coarse_res = populate_cht_ladder_trisurfaces(
                step_path=args.step,
                spec_source=args.spec,
                ladder_dir=args.case_ladder_dir,
                coarse_clmax_m=args.clmax_m,
                refinement_ratio=args.refinement_ratio,
                clmin_m=args.clmin_m,
                backend=args.backend,
                unit_override=args.unit,
            )
            if args.json:
                print(
                    _canonical_json(
                        {"fine": fine_res.manifest, "coarse": coarse_res.manifest}
                    )
                )
    except STEPSplitError as exc:
        print(json.dumps({"error": str(exc)}, sort_keys=True), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
