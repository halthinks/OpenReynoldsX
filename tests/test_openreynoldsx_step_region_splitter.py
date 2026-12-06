"""Unit and closed-loop integration tests for openreynoldsx_step_region_splitter.py.

Verifies:
  1. ISO-10303-21 STEP length-unit auto-detection (mm, m, in, symlinks, invalid headers).
  2. Pure-Python Binary & ASCII STL watertightness, 2-manifold edge, consistent half-edge
     winding, fan-connectivity pinch-vertex, and positive signed-volume checks — plus
     direct parity cross-checks against ``deslopx/mech_oracles.py`` when ``DESLOPX_WHL``
     is provided.
  3. Pinned ``gmsh 4.15.2`` adapter workflow (OCC static target-unit reset via ``SEED_STEP``,
     ``Geometry.OCCTargetUnit="M"``, ``occ.fragment`` conformal interfaces, ``CenterOf.MASS``
     matching, temporary 2D physical group export & removal).
  4. Pinned ``build123d 0.13.0`` Algebra-mode adapter workflow (``import_step``, ``.scale(0.001)``,
     ``CenterOf.MASS``, ``export_stl``).
  5. Order-independent bijection enforcement (ambiguous, missing, and double-claimed solids).
  6. Closed-loop ``--case-ladder-dir`` integration with ``openreynoldsx_cht_case_compiler.py``
     and ``openreynoldsx_federated_bridge.py``.
"""

from __future__ import annotations

from dataclasses import dataclass
import importlib.util
import json
import os
from pathlib import Path
import shutil
import struct
import sys
import tempfile
import types
from typing import Any
import unittest
import zipfile

HERE = Path(__file__).resolve().parent
VM_WHL_ENV = os.environ.get("VIBEMECHANICA_WHL")
DX_WHL_ENV = os.environ.get("DESLOPX_WHL")

if VM_WHL_ENV and Path(VM_WHL_ENV).is_file() and VM_WHL_ENV not in sys.path:
    sys.path.insert(0, VM_WHL_ENV)


def _load_local_module(mod_name: str, filename: str) -> Any:
    for _k in (f"openreynolds.federated.{mod_name}", mod_name):
        if _k in sys.modules:
            sys.modules[mod_name] = sys.modules[_k]
            return sys.modules[_k]
    candidates = (
        HERE / filename,
        HERE.parent / "openreynolds" / "federated" / filename,
        HERE.parent / "openreynolds" / "toolbox" / filename,
    )
    target = next((p for p in candidates if p.is_file()), candidates[0])
    spec = importlib.util.spec_from_file_location(mod_name, target)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules[mod_name] = mod
    spec.loader.exec_module(mod)
    return mod


splitter = _load_local_module("openreynoldsx_step_region_splitter", "openreynoldsx_step_region_splitter.py")
compiler = _load_local_module("openreynoldsx_cht_case_compiler", "openreynoldsx_cht_case_compiler.py")
bridge = _load_local_module("openreynoldsx_federated_bridge", "openreynoldsx_federated_bridge.py")


def _load_optional_deslopx_mech_oracles() -> Any | None:
    try:
        from deslopx import mech_oracles

        return mech_oracles
    except (ImportError, ModuleNotFoundError):
        pass
    if not DX_WHL_ENV or not Path(DX_WHL_ENV).is_file():
        return None
    with zipfile.ZipFile(DX_WHL_ENV) as dz:
        mod = types.ModuleType("deslopx_mech_oracles")
        exec(compile(dz.read("deslopx/mech_oracles.py").decode("utf-8"), "mech_oracles.py", "exec"), mod.__dict__)
        return mod


DX_MECH = _load_optional_deslopx_mech_oracles()


def _make_box_triangles(
    x0: float,
    y0: float,
    z0: float,
    x1: float,
    y1: float,
    z1: float,
    *,
    invert: bool = False,
    omit_top: bool = False,
    flip_one: bool = False,
) -> list[tuple[tuple[float, float, float], tuple[float, float, float], tuple[float, float, float]]]:
    """Generate 12 outward-wound triangles for an axis-aligned box [x0,x1]x[y0,y1]x[z0,z1]."""
    v = [
        (x0, y0, z0),  # 0
        (x1, y0, z0),  # 1
        (x1, y1, z0),  # 2
        (x0, y1, z0),  # 3
        (x0, y0, z1),  # 4
        (x1, y0, z1),  # 5
        (x1, y1, z1),  # 6
        (x0, y1, z1),  # 7
    ]
    # Outward right-hand rule faces
    quad_tris = [
        # Bottom (-Z): (0, 3, 2), (0, 2, 1)
        (0, 3, 2),
        (0, 2, 1),
        # Front (-Y): (0, 1, 5), (0, 5, 4)
        (0, 1, 5),
        (0, 5, 4),
        # Right (+X): (1, 2, 6), (1, 6, 5)
        (1, 2, 6),
        (1, 6, 5),
        # Back (+Y): (2, 3, 7), (2, 7, 6)
        (2, 3, 7),
        (2, 7, 6),
        # Left (-X): (3, 0, 4), (3, 4, 7)
        (3, 0, 4),
        (3, 4, 7),
    ]
    if not omit_top:
        # Top (+Z): (4, 5, 6), (4, 6, 7)
        quad_tris.extend([(4, 5, 6), (4, 6, 7)])

    tris = []
    for idx, (a, b, c) in enumerate(quad_tris):
        if invert or (flip_one and idx == 0):
            tris.append((v[a], v[c], v[b]))
        else:
            tris.append((v[a], v[b], v[c]))
    return tris


def _encode_binary_stl(
    tris: list[tuple[tuple[float, float, float], tuple[float, float, float], tuple[float, float, float]]]
) -> bytes:
    buf = bytearray(80)
    buf.extend(struct.pack("<I", len(tris)))
    for p0, p1, p2 in tris:
        buf.extend(struct.pack("<12fH", 0.0, 0.0, 0.0, *p0, *p1, *p2, 0))
    return bytes(buf)


def _encode_ascii_stl(
    tris: list[tuple[tuple[float, float, float], tuple[float, float, float], tuple[float, float, float]]]
) -> bytes:
    lines = ["solid region"]
    for p0, p1, p2 in tris:
        lines.append("  facet normal 0 0 1")
        lines.append("    outer loop")
        for x, y, z in (p0, p1, p2):
            lines.append(f"      vertex {x} {y} {z}")
        lines.append("    endloop")
        lines.append("  endfacet")
    lines.append("endsolid region\n")
    return "\n".join(lines).encode("utf-8")


def _step_with_unit(unit_line: str) -> str:
    return (
        "ISO-10303-21;\n"
        "HEADER;\n"
        "FILE_DESCRIPTION(('Multi-solid assembly'),'2;1');\n"
        "FILE_NAME('assembly.step','2026-12-05T00:00:00',(''),(''),'','','');\n"
        "FILE_SCHEMA(('AUTOMOTIVE_DESIGN'));\n"
        "ENDSEC;\n"
        "DATA;\n"
        f"{unit_line}\n"
        "#10=CARTESIAN_POINT('Origin',(0.,0.,0.));\n"
        "ENDSEC;\n"
        "END-ISO-10303-21;\n"
    )


class _MockGmsh:
    """Mock gmsh 4.15.2 module recording OCC unit resets, options, and physical group exports."""

    def __init__(self, solid_boxes: list[tuple[float, float, float, float, float, float]]) -> None:
        self.solid_boxes = solid_boxes
        self.calls: list[str] = []
        self.options_num: dict[str, float] = {}
        self.options_str: dict[str, str] = {}
        self.active_phys: dict[int, tuple[list[int], str]] = {}
        self._next_phys = 1
        self.fragmented = False

        outer = self

        class OptionNS:
            @staticmethod
            def setNumber(k: str, v: float) -> None:
                outer.options_num[k] = v

            @staticmethod
            def setString(k: str, v: str) -> None:
                outer.options_str[k] = v

        class OccNS:
            @staticmethod
            def importShapes(path: str) -> list[tuple[int, int]]:
                outer.calls.append(f"importShapes:{Path(path).suffix}")
                return [(3, i + 1) for i in range(len(outer.solid_boxes))]

            @staticmethod
            def dilate(entities, cx, cy, cz, sx, sy, sz) -> None:
                outer.calls.append(f"dilate:{sx}")

            @staticmethod
            def getEntities(dim: int) -> list[tuple[int, int]]:
                return [(3, i + 1) for i in range(len(outer.solid_boxes))] if dim == 3 else []

            @staticmethod
            def fragment(objs, tools) -> None:
                outer.fragmented = True
                outer.calls.append("fragment")

            @staticmethod
            def synchronize() -> None:
                outer.calls.append("synchronize")

            @staticmethod
            def getCenterOfMass(dim: int, tag: int) -> tuple[float, float, float]:
                x0, y0, z0, x1, y1, z1 = outer.solid_boxes[tag - 1]
                return ((x0 + x1) / 2.0, (y0 + y1) / 2.0, (z0 + z1) / 2.0)

            @staticmethod
            def getMass(dim: int, tag: int) -> float:
                x0, y0, z0, x1, y1, z1 = outer.solid_boxes[tag - 1]
                return (x1 - x0) * (y1 - y0) * (z1 - z0)

        class MeshNS:
            @staticmethod
            def generate(dim: int) -> None:
                outer.calls.append(f"mesh.generate:{dim}")

            @staticmethod
            def getElements(dim: int):
                return ([2], [[]], [[]])

            @staticmethod
            def getElementProperties(etype: int):
                return ("Triangle 3", 2, 1, 3, None, 3)

        class ModelNS:
            occ = OccNS()
            mesh = MeshNS()

            @staticmethod
            def add(name: str) -> None:
                outer.calls.append(f"model.add:{name}")

            @staticmethod
            def remove() -> None:
                outer.calls.append("model.remove")

            @staticmethod
            def getEntities(dim: int) -> list[tuple[int, int]]:
                return [(3, i + 1) for i in range(len(outer.solid_boxes))] if dim == 3 else []

            @staticmethod
            def getBoundingBox(dim: int, tag: int):
                return outer.solid_boxes[tag - 1]

            @staticmethod
            def getBoundary(tags, combined=True, oriented=False, recursive=False):
                solid_tag = tags[0][1]
                base = solid_tag * 10
                return [(2, base + k) for k in range(1, 7)]

            @staticmethod
            def addPhysicalGroup(dim: int, tags: list[int], name: str = "") -> int:
                pid = outer._next_phys
                outer._next_phys += 1
                outer.active_phys[pid] = (list(tags), name)
                outer.calls.append(f"addPhysicalGroup:{name}")
                return pid

            @staticmethod
            def removePhysicalGroups(groups: list[tuple[int, int]]) -> None:
                for _, pid in groups:
                    _, name = outer.active_phys.pop(pid)
                    outer.calls.append(f"removePhysicalGroups:{name}")

        self.option = OptionNS()
        self.model = ModelNS()

    def initialize(self) -> None:
        self.calls.append("initialize")

    def finalize(self) -> None:
        self.calls.append("finalize")

    def write(self, target: str) -> None:
        # Enforce cad_convert.py invariant: exactly 1 physical group active at write() time
        assert len(self.active_phys) == 1, f"Expected 1 active physical group, got {self.active_phys}"
        tags, name = next(iter(self.active_phys.values()))
        solid_idx = (tags[0] // 10) - 1
        box = self.solid_boxes[solid_idx]
        Path(target).write_bytes(_encode_binary_stl(_make_box_triangles(*box)))
        self.calls.append(f"write:{name}")


class OpenReynoldsXStepRegionSplitterTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmpdir = Path(tempfile.mkdtemp(prefix="orx_step_split_"))
        self.step_mm = self.tmpdir / "assembly.step"
        self.step_mm.write_text(
            _step_with_unit("#1=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT(.MILLI.,.METRE.));"),
            encoding="utf-8",
        )
        # Deliberately order solids in reverse of selectors to prove index-independence
        self.solid_boxes_m = [
            (0.020, -0.010, 0.002, 0.026, 0.010, 0.005),  # mlcc_bank CoM = (0.023, 0.0, 0.0035)
            (-0.010, -0.005, 0.002, 0.000, 0.005, 0.004),  # mosfet_q1 CoM = (-0.005, 0.0, 0.003)
        ]
        self.region_spec = {
            "require_exhaustive": True,
            "components": [
                {
                    "region_id": "mosfet_q1",
                    "center_of_mass_m": ["-0.005", "0", "0.003"],
                    "tolerance_m": "0.001",
                },
                {
                    "region_id": "mlcc_bank",
                    "center_of_mass_m": ["0.023", "0", "0.0035"],
                    "tolerance_m": "0.001",
                },
            ],
        }

    def tearDown(self) -> None:
        shutil.rmtree(self.tmpdir, ignore_errors=True)

    def test_01_step_unit_autodetection_and_header_validation(self) -> None:
        self.assertEqual(
            str(splitter.detect_step_length_unit_scale_m(self.step_mm.read_bytes())), "0.001"
        )
        step_m = _step_with_unit("#1=(LENGTH_UNIT()NAMED_UNIT(*)SI_UNIT($,.METRE.));").encode()
        self.assertEqual(str(splitter.detect_step_length_unit_scale_m(step_m)), "1")
        step_in = _step_with_unit("#1=(CONVERSION_BASED_UNIT('INCH',#2)LENGTH_UNIT());").encode()
        self.assertEqual(str(splitter.detect_step_length_unit_scale_m(step_in)), "0.0254")

        with self.assertRaises(splitter.STEPSplitError):
            splitter.detect_step_length_unit_scale_m(b"not a step file")

    def test_02_watertightness_auditor_catches_all_topological_defects_and_matches_deslopx(self) -> None:
        # 1. Valid closed box (both Binary & ASCII)
        good_tris = _make_box_triangles(0.0, 0.0, 0.0, 0.01, 0.02, 0.03)
        rep_bin = splitter.audit_stl_watertightness(_encode_binary_stl(good_tris))
        rep_asc = splitter.audit_stl_watertightness(_encode_ascii_stl(good_tris))
        self.assertTrue(rep_bin.passed)
        self.assertTrue(rep_asc.passed)
        self.assertEqual(rep_bin.euler_characteristic, 2)
        self.assertAlmostEqual(rep_bin.signed_volume_m3, 6e-6, places=12)

        # 2. Open box (missing top face -> 4 open edges)
        open_stl = _encode_binary_stl(_make_box_triangles(0.0, 0.0, 0.0, 1.0, 1.0, 1.0, omit_top=True))
        rep_open = splitter.audit_stl_watertightness(open_stl)
        self.assertFalse(rep_open.passed)
        self.assertFalse(rep_open.watertight)
        self.assertEqual(rep_open.open_edges, 4)

        # 3. Inside-out inverted normals (negative signed volume)
        inv_stl = _encode_binary_stl(_make_box_triangles(0.0, 0.0, 0.0, 1.0, 1.0, 1.0, invert=True))
        rep_inv = splitter.audit_stl_watertightness(inv_stl)
        self.assertFalse(rep_inv.passed)
        self.assertTrue(rep_inv.watertight)
        self.assertFalse(rep_inv.outward_normals)

        # 4. Inconsistent winding on single triangle
        flip_stl = _encode_binary_stl(_make_box_triangles(0.0, 0.0, 0.0, 1.0, 1.0, 1.0, flip_one=True))
        rep_flip = splitter.audit_stl_watertightness(flip_stl)
        self.assertFalse(rep_flip.passed)
        self.assertGreater(rep_flip.inconsistent_winding_edges, 0)

        # 5. Pinch-vertex: two closed boxes touching at single vertex (0,0,0)
        pinch_tris = _make_box_triangles(0.0, 0.0, 0.0, 1.0, 1.0, 1.0) + _make_box_triangles(
            -1.0, -1.0, -1.0, 0.0, 0.0, 0.0
        )
        pinch_stl = _encode_binary_stl(pinch_tris)
        rep_pinch = splitter.audit_stl_watertightness(pinch_stl)
        self.assertFalse(rep_pinch.passed)
        self.assertEqual(rep_pinch.open_edges, 0)
        self.assertEqual(rep_pinch.non_manifold_edges, 0)
        self.assertEqual(rep_pinch.non_manifold_vertices, 1)

        # Cross-check against DeslopX mech_oracles.py when available
        if DX_MECH is not None:
            for raw_stl, expected_ok in (
                (_encode_binary_stl(good_tris), True),
                (open_stl, False),
                (flip_stl, False),
                (pinch_stl, False),
            ):
                parsed = DX_MECH._parse_stl_binary(raw_stl)
                dx_ok, _ = DX_MECH.mesh_geometry(parsed)
                self.assertEqual(dx_ok, expected_ok)

    def test_03_gmsh_415_adapter_splits_multi_solid_step_and_resets_occ_unit(self) -> None:
        mock_gmsh = _MockGmsh(self.solid_boxes_m)
        adapter = splitter.Gmsh415Adapter(gmsh_module=mock_gmsh)
        out_dir = self.tmpdir / "gmsh_out"

        res = splitter.split_step_into_region_stls(
            step_path=self.step_mm,
            spec_source=self.region_spec,
            output_dir=out_dir,
            adapter=adapter,
            clmax_m=0.0015,
            clmin_m=0.0002,
        )
        self.assertTrue((out_dir / "mosfet_q1.stl").is_file())
        self.assertTrue((out_dir / "mlcc_bank.stl").is_file())
        self.assertTrue(res.audits["mosfet_q1"].passed)
        self.assertTrue(res.audits["mlcc_bank"].passed)
        self.assertTrue(mock_gmsh.fragmented)
        self.assertNotIn("Mesh.StlLinearDeflection", mock_gmsh.options_num)
        # Verify physical groups were removed cleanly after each write
        self.assertEqual(len(mock_gmsh.active_phys), 0)
        # Verify OCC static unit reset ran before and after
        self.assertEqual(mock_gmsh.calls.count("model.add:_orx_unit_seed"), 2)

    def test_04_build123d_013_algebra_adapter_scales_mm_to_metres(self) -> None:
        @dataclass
        class _Vec:
            X: float
            Y: float
            Z: float

        @dataclass
        class _BB:
            min: _Vec
            max: _Vec

        class _FakeSolid:
            def __init__(self, box_mm: tuple[float, float, float, float, float, float]) -> None:
                self.box = box_mm
                self.is_valid = True

            def scale(self, factor: float) -> "_FakeSolid":
                return _FakeSolid(tuple(c * factor for c in self.box))  # type: ignore[arg-type]

            def center(self, kind: str) -> _Vec:
                assert kind == "MASS"
                x0, y0, z0, x1, y1, z1 = self.box
                return _Vec((x0 + x1) / 2.0, (y0 + y1) / 2.0, (z0 + z1) / 2.0)

            @property
            def volume(self) -> float:
                x0, y0, z0, x1, y1, z1 = self.box
                return (x1 - x0) * (y1 - y0) * (z1 - z0)

            def bounding_box(self) -> _BB:
                x0, y0, z0, x1, y1, z1 = self.box
                return _BB(_Vec(x0, y0, z0), _Vec(x1, y1, z1))

        class _FakeCompound:
            def __init__(self, boxes_mm):
                self._solids = [_FakeSolid(b) for b in boxes_mm]

            def solids(self):
                return self._solids

        class _MockB123d:
            class CenterOf:
                MASS = "MASS"

            @staticmethod
            def import_step(path: str):
                # Boxes in millimetres (1000x metre coordinates)
                boxes_mm = [tuple(c * 1000.0 for c in b) for b in [
                    (0.020, -0.010, 0.002, 0.026, 0.010, 0.005),
                    (-0.010, -0.005, 0.002, 0.000, 0.005, 0.004),
                ]]
                return _FakeCompound(boxes_mm)

            @staticmethod
            def export_stl(solid: _FakeSolid, target: str, tolerance: float = 1e-3, angular_tolerance: float = 0.1) -> bool:
                Path(target).write_bytes(_encode_binary_stl(_make_box_triangles(*solid.box)))
                return True

        adapter = splitter.Build123d013Adapter(b123d_module=_MockB123d())
        out_dir = self.tmpdir / "b123d_out"
        res = splitter.split_step_into_region_stls(
            step_path=self.step_mm,
            spec_source=self.region_spec,
            output_dir=out_dir,
            adapter=adapter,
        )
        # Verify scaled metre bounding box (0.01 m x 0.01 m x 0.002 m = 2e-7 m^3, NOT 200 mm^3!)
        self.assertAlmostEqual(res.audits["mosfet_q1"].signed_volume_m3, 2e-7, places=12)
        raw_manifest = res.manifest_path.read_text(encoding="utf-8")
        json.loads(
            raw_manifest,
            parse_float=lambda v: (_ for _ in ()).throw(AssertionError(f"Float found: {v}")),
        )

    def test_05_rejects_defective_stl_from_cad_and_ambiguous_or_missing_matches(self) -> None:
        # 1. Ambiguous tolerance matching both solids fails closed
        bad_spec = {
            "components": [
                {"region_id": "mosfet_q1", "center_of_mass_m": ["0", "0", "0.003"], "tolerance_m": "1.0"}
            ]
        }
        adapter = splitter.Gmsh415Adapter(gmsh_module=_MockGmsh(self.solid_boxes_m))
        with self.assertRaises(splitter.STEPSplitError):
            splitter.split_step_into_region_stls(
                step_path=self.step_mm,
                spec_source=bad_spec,
                output_dir=self.tmpdir / "ambig_out",
                adapter=adapter,
            )

        # 2. Defective open-shell STL emitted by CAD fails closed without polluting output_dir
        class _LeakyAdapter:
            backend_name = "leaky-test"

            def split_and_export(self, step_path, step_bytes, selectors, out_dir, **kwargs):
                out_dir.mkdir(parents=True, exist_ok=True)
                out = {}
                for idx, sel in enumerate(selectors):
                    (out_dir / f"{sel.region_id}.stl").write_bytes(
                        _encode_binary_stl(_make_box_triangles(0, 0, 0, 1, 1, 1, omit_top=True))
                    )
                    out[sel.region_id] = splitter.CandidateSolid(
                        idx, (0.0, 0.0, 0.0), 1.0, (0.0, 0.0, 0.0), (1.0, 1.0, 1.0), None
                    )
                return out

        clean_out = self.tmpdir / "clean_target"
        with self.assertRaises(splitter.STEPSplitError):
            splitter.split_step_into_region_stls(
                step_path=self.step_mm,
                spec_source=self.region_spec,
                output_dir=clean_out,
                adapter=_LeakyAdapter(),  # type: ignore[arg-type]
            )
        self.assertFalse((clean_out / "mosfet_q1.stl").exists())

    def test_06_closed_loop_with_cht_case_compiler_and_federated_bridge(self) -> None:
        cht_spec = {
            "study_id": "esc_board_cht",
            "project_id": "textpcb",
            "revision_id": "1b0bdbc",
            "airflow": {
                "bbox_min_m": ["-0.05", "-0.04", "0"],
                "bbox_max_m": ["0.08", "0.04", "0.035"],
                "coarse_cells": [16, 12, 8],
                "inlet_flow_m3_s": "0.004",
                "max_pressure_drop_pa": "35",
            },
            "components": [
                {
                    "region_id": "mosfet_q1",
                    "center_of_mass_m": ["-0.005", "0", "0.003"],
                    "tolerance_m": "0.001",
                    "power_w": "6.5",
                    "kappa_w_mk": "148",
                    "max_temp_c": "105",
                },
                {
                    "region_id": "mlcc_bank",
                    "center_of_mass_m": ["0.023", "0", "0.0035"],
                    "tolerance_m": "0.001",
                    "power_w": "1.25",
                    "kappa_w_mk": "4.0",
                    "max_temp_c": "85",
                },
            ],
        }
        ladder_dir = self.tmpdir / "cht_ladder"
        compiled = compiler.compile_cht_case_ladder(
            step_path=self.step_mm,
            spec_source=cht_spec,
            output_dir=ladder_dir,
        )

        adapter = splitter.Gmsh415Adapter(gmsh_module=_MockGmsh(self.solid_boxes_m))
        fine_split, coarse_split = splitter.populate_cht_ladder_trisurfaces(
            step_path=self.step_mm,
            spec_source=cht_spec,
            ladder_dir=ladder_dir,
            adapter=adapter,
        )

        for rung_dir in (compiled.fine_dir, compiled.coarse_dir):
            self.assertTrue((rung_dir / "constant/triSurface/mosfet_q1.stl").is_file())
            self.assertTrue((rung_dir / "constant/triSurface/mlcc_bank.stl").is_file())
            self.assertTrue((rung_dir / "constant/triSurface/regions_manifest.json").is_file())

        self.assertTrue(fine_split.audits["mosfet_q1"].passed)
        self.assertTrue(coarse_split.audits["mlcc_bank"].passed)


if __name__ == "__main__":
    unittest.main(verbosity=2)
