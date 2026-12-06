"""Unit and closed-loop integration tests for openreynoldsx_cht_case_compiler.py.

Verifies:
  1. Offline compilation of ISO-10303-21 STEP + JSON component-power/airflow spec
     into OpenFOAM v2512 ``fine`` and ``coarse`` CHT case directories.
  2. Exact ``regionProperties``, ``heRhoThermo`` / ``heSolidThermo``, ``semiImplicitSource``
     wattage in ``fvOptions``, ``turbulentTemperatureCoupledBaffleMixed`` (with TIM
     layers), mesh ladder scaling (>= 1.1), and ``controlDict`` ``functionObjects``.
  3. End-to-end closed-loop execution into ``openreynoldsx_federated_bridge.py``
     (both Python API ``build_bridge_contract_kwargs`` and CLI ``bridge_cli_args``),
     cross-validated against ``vibemechanica_impl`` and ``deslopx`` wheels when set.
  4. ``patch_max`` surface monitor mode, laminar velocity-vector inlet mode, and
     duplicate JSON key rejection.
  5. Fail-closed rejection of symlinks, malformed STEP headers, OpenFOAM dictionary
     injection strings, under-refined ratios (< 1.1), and directory overwrites.
"""

from __future__ import annotations

import importlib.util
import json
import os
from pathlib import Path
import shutil
import stat
import sys
import tempfile
import types
from typing import Any
import unittest
from unittest import mock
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


bridge = _load_local_module("openreynoldsx_federated_bridge", "openreynoldsx_federated_bridge.py")
compiler = _load_local_module("openreynoldsx_cht_case_compiler", "openreynoldsx_cht_case_compiler.py")


def _load_optional_deslopx_contracts() -> Any | None:
    try:
        from deslopx.knowledge.evidence import contracts as dx_contracts

        return dx_contracts
    except (ImportError, ModuleNotFoundError):
        pass
    if not DX_WHL_ENV or not Path(DX_WHL_ENV).is_file():
        return None
    with zipfile.ZipFile(DX_WHL_ENV) as dz:
        for pkg_name in ("deslopx", "deslopx.knowledge", "deslopx.knowledge.evidence"):
            if pkg_name not in sys.modules:
                pkg = types.ModuleType(pkg_name)
                pkg.__path__ = []  # type: ignore[attr-defined]
                sys.modules[pkg_name] = pkg
        schema_mod = types.ModuleType("deslopx.knowledge.schema")
        schema_mod.__package__ = "deslopx.knowledge"
        sys.modules["deslopx.knowledge.schema"] = schema_mod
        exec(
            compile(dz.read("deslopx/knowledge/schema.py").decode("utf-8"), "schema.py", "exec"),
            schema_mod.__dict__,
        )
        contracts_mod = types.ModuleType("deslopx.knowledge.evidence.contracts")
        contracts_mod.__package__ = "deslopx.knowledge.evidence"
        sys.modules["deslopx.knowledge.evidence.contracts"] = contracts_mod
        exec(
            compile(
                dz.read("deslopx/knowledge/evidence/contracts.py").decode("utf-8"),
                "contracts.py",
                "exec",
            ),
            contracts_mod.__dict__,
        )
        return contracts_mod


DX_CONTRACTS = _load_optional_deslopx_contracts()

MINIMAL_STEP_P21 = (
    "ISO-10303-21;\n"
    "HEADER;\n"
    "FILE_DESCRIPTION(('TextPCB Enclosure CHT Assembly'),'2;1');\n"
    "FILE_NAME('enclosure.step','2026-12-05T00:00:00',('TextPCB'),('TextPCB, Inc.'),'','','');\n"
    "FILE_SCHEMA(('AUTOMOTIVE_DESIGN'));\n"
    "ENDSEC;\n"
    "DATA;\n"
    "#1=CARTESIAN_POINT('Origin',(0.0,0.0,0.0));\n"
    "ENDSEC;\n"
    "END-ISO-10303-21;\n"
)


class OpenReynoldsXCHTCaseCompilerTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmpdir = Path(tempfile.mkdtemp(prefix="orx_cht_compiler_"))
        self.step_file = self.tmpdir / "enclosure.step"
        self.step_file.write_text(MINIMAL_STEP_P21, encoding="utf-8")

        self.spec_data: dict[str, Any] = {
            "study_id": "uav_esc_enclosure_cht",
            "project_id": "textpcb",
            "revision_id": "1b0bdbc",
            "access_policy_ref": "internal/federated-v1",
            "airflow": {
                "bbox_min_m": ["-0.05", "-0.04", "0"],
                "bbox_max_m": ["0.08", "0.04", "0.035"],
                "coarse_cells": [20, 16, 10],
                "inlet_patch": "air_inlet",
                "outlet_patch": "air_outlet",
                "wall_patch": "housing_walls",
                "ambient_temp_c": "25",
                "inlet_flow_m3_s": "0.0045",
                "max_pressure_drop_pa": "35",
                "turbulence": "kOmegaSST",
                "end_time": 800,
                "write_interval": 200,
            },
            "components": [
                {
                    "region_id": "mosfet_q1",
                    "selector_id": "mosfet_q1_die",
                    "power_w": "6.5",
                    "kappa_w_mk": "148",
                    "rho_kg_m3": "2330",
                    "cp_j_kgk": "700",
                    "max_temp_c": "105",
                    "monitor_mode": "vol_max",
                    "tim_thickness_m": "0.00015",
                    "tim_kappa_w_mk": "4.5",
                },
                {
                    "region_id": "mlcc_bank",
                    "selector_id": "mlcc_1210_bank",
                    "power_w": "1.25",
                    "kappa_w_mk": "4.0",
                    "rho_kg_m3": "5800",
                    "cp_j_kgk": "450",
                    "max_temp_c": "85",
                    "monitor_mode": "vol_max",
                },
            ],
        }
        self.spec_file = self.tmpdir / "cht_spec.json"
        self.spec_file.write_text(json.dumps(self.spec_data, indent=2), encoding="utf-8")

    def tearDown(self) -> None:
        shutil.rmtree(self.tmpdir, ignore_errors=True)

    def _populate_solved_outputs(
        self, case_dir: Path, *, mosfet_k: str, mlcc_k: str, p_in: str, p_out: str
    ) -> None:
        for fn_name, fname, hdr, val in (
            ("temp_mosfet_q1", "volFieldValue.dat", "# Time\tmax(T)\n", mosfet_k),
            ("temp_mlcc_bank", "volFieldValue.dat", "# Time\tmax(T)\n", mlcc_k),
            ("inlet_pressure", "surfaceFieldValue.dat", "# Time\tareaAverage(p)\n", p_in),
            ("outlet_pressure", "surfaceFieldValue.dat", "# Time\tareaAverage(p)\n", p_out),
        ):
            pdir = case_dir / "postProcessing" / fn_name / "0"
            pdir.mkdir(parents=True, exist_ok=True)
            (pdir / fname).write_text(f"{hdr}400\t{val}\n800\t{val}\n", encoding="utf-8")

    def test_01_compiles_valid_fine_and_coarse_cht_dictionaries(self) -> None:
        out_dir = self.tmpdir / "compiled_study"
        compiled = compiler.compile_cht_case_ladder(
            step_path=self.step_file,
            spec_source=self.spec_file,
            output_dir=out_dir,
            refinement_ratio="1.5",
        )

        self.assertEqual(compiled.manifest["coarse_cells"], [20, 16, 10])
        self.assertEqual(compiled.manifest["fine_cells"], [30, 24, 15])

        for rung_dir in (compiled.fine_dir, compiled.coarse_dir):
            self.assertTrue((rung_dir / "constant/triSurface/assembly.step").is_file())
            reg_props = (rung_dir / "constant/regionProperties").read_text(encoding="utf-8")
            self.assertIn("fluid       (fluid)", reg_props)
            self.assertIn("solid       (mosfet_q1 mlcc_bank)", reg_props)

            fv_opt = (rung_dir / "constant/mosfet_q1/fvOptions").read_text(encoding="utf-8")
            self.assertIn("semiImplicitSource", fv_opt)
            self.assertIn("explicit 6.5; implicit 0;", fv_opt)

            t_fluid = (rung_dir / "0/fluid/T").read_text(encoding="utf-8")
            self.assertIn("compressible::turbulentTemperatureCoupledBaffleMixed", t_fluid)
            self.assertIn("thicknessLayers (0.00015);", t_fluid)
            self.assertIn("kappaLayers     (4.5);", t_fluid)
            self.assertIn("uniform 298.15", t_fluid)

            ctrl = (rung_dir / "system/controlDict").read_text(encoding="utf-8")
            self.assertIn("application     chtMultiRegionSimpleFoam;", ctrl)
            self.assertIn("temp_mosfet_q1", ctrl)
            self.assertIn("temp_mlcc_bank", ctrl)
            self.assertIn("inlet_pressure", ctrl)
            self.assertIn("outlet_pressure", ctrl)
            self.assertIn("fluid_wall_heat_flux", ctrl)
            self.assertIn("fluid_yplus", ctrl)

            allrun = rung_dir / "Allrun"
            if os.name != "nt":
                self.assertTrue(bool(allrun.stat().st_mode & stat.S_IXUSR))
            self.assertIn("chtMultiRegionSimpleFoam", allrun.read_text(encoding="utf-8"))
            self.assertIn("checkMesh -allRegions", allrun.read_text(encoding="utf-8"))

    def test_02_closed_loop_handoff_to_federated_bridge_api_and_cli(self) -> None:
        out_dir = self.tmpdir / "closed_loop"
        compiled = compiler.compile_cht_case_ladder(
            step_path=self.step_file,
            spec_source=self.spec_file,
            output_dir=out_dir,
            refinement_ratio="1.4",
        )

        self._populate_solved_outputs(
            compiled.fine_dir, mosfet_k="321.80", mlcc_k="326.27", p_in="101349.5", p_out="101325"
        )
        self._populate_solved_outputs(
            compiled.coarse_dir, mosfet_k="322.40", mlcc_k="326.80", p_in="101350.0", p_out="101325"
        )

        def mock_verify(cases, quantity=None, published=None, within=5.0, required=None):
            req = list(required or bridge.DEFAULT_VERIFY_CHECKS)
            return {
                "case": str(cases[0]),
                "quantity": quantity,
                "checks": [{"check": c, "status": "pass", "said": "ok"} for c in req],
                "required": req,
                "missing": [],
                "verified": True,
            }

        def mock_rungs(cases, quantity):
            return (
                [
                    {"label": "fine", "cells": 8788, "rows": 2, "rows_averaged": 1, "h": 0.004, "value": 321.80},
                    {"label": "coarse", "cells": 3200, "rows": 2, "rows_averaged": 1, "h": 0.0056, "value": 322.40},
                ],
                [],
            )

        kwargs = compiler.build_bridge_contract_kwargs(compiled)
        res = bridge.run_and_verify_cfd_contract(
            **kwargs,
            verify_fn=mock_verify,
            rungs_fn=mock_rungs,
        )
        self.assertEqual(res.verdict, "passed")
        self.assertEqual(res.observed_quantities["t_mosfet_q1"].values, ("48.65",))
        self.assertEqual(res.observed_quantities["t_mlcc_bank"].values, ("53.12",))
        self.assertEqual(res.observed_quantities["dp_enclosure"].values, ("24.5",))
        if DX_CONTRACTS is not None:
            DX_CONTRACTS.parse_record(DX_CONTRACTS.canonical_record_bytes(res.deslopx_receipt))

        pkg_or = types.ModuleType("openreynolds")
        pkg_tb = types.ModuleType("openreynolds.toolbox")
        mod_vf = types.ModuleType("openreynolds.toolbox.verify")
        mod_vf.verify = mock_verify  # type: ignore[attr-defined]
        mod_vf.rungs = mock_rungs  # type: ignore[attr-defined]
        pkg_or.toolbox = pkg_tb  # type: ignore[attr-defined]
        pkg_tb.verify = mod_vf  # type: ignore[attr-defined]
        with mock.patch.dict(
            sys.modules,
            {
                "openreynolds": pkg_or,
                "openreynolds.toolbox": pkg_tb,
                "openreynolds.toolbox.verify": mod_vf,
            },
        ):
            rc = bridge.main(compiled.bridge_cli_args)
            self.assertEqual(rc, 0)
            receipt_bytes = (out_dir / "cht_receipt.json").read_bytes()
            if DX_CONTRACTS is not None:
                DX_CONTRACTS.parse_record(receipt_bytes)

    def test_03_patch_max_and_laminar_velocity_inlet_mode(self) -> None:
        alt = json.loads(json.dumps(self.spec_data))
        del alt["airflow"]["inlet_flow_m3_s"]
        alt["airflow"]["inlet_velocity_xyz_m_s"] = ["1.8", "0", "0"]
        alt["airflow"]["turbulence"] = "laminar"
        alt["components"][0]["monitor_mode"] = "patch_max"
        alt["components"][0]["monitor_patch"] = "mosfet_q1_to_fluid"

        out_dir = self.tmpdir / "laminar_patch_study"
        compiled = compiler.compile_cht_case_ladder(
            step_path=self.step_file,
            spec_source=alt,
            output_dir=out_dir,
        )
        self.assertEqual(compiled.primary_quantity, "temp_mosfet_q1/surfaceFieldValue.dat:max_T")
        u_txt = (compiled.fine_dir / "0/fluid/U").read_text(encoding="utf-8")
        self.assertIn("uniform (1.8 0 0);", u_txt)
        turb_txt = (compiled.fine_dir / "constant/fluid/turbulenceProperties").read_text(encoding="utf-8")
        self.assertIn("simulationType  laminar;", turb_txt)
        self.assertFalse((compiled.fine_dir / "0/fluid/k").exists())

    def test_04_rejects_symlink_and_invalid_step_header(self) -> None:
        sym_step = self.tmpdir / "sym.step"
        try:
            sym_step.symlink_to(self.step_file)
        except OSError:
            if os.name != "nt":
                raise
        else:
            with self.assertRaises(compiler.CHTCompilerError):
                compiler.compile_cht_case_ladder(
                    step_path=sym_step, spec_source=self.spec_file, output_dir=self.tmpdir / "out_sym"
                )

        bad_step = self.tmpdir / "bad.step"
        bad_step.write_text("solid not_a_step_file\nendsolid\n", encoding="utf-8")
        with self.assertRaises(compiler.CHTCompilerError):
            compiler.compile_cht_case_ladder(
                step_path=bad_step, spec_source=self.spec_file, output_dir=self.tmpdir / "out_bad"
            )

    def test_05_rejects_openfoam_dictionary_injection_and_low_refinement(self) -> None:
        injected = json.loads(json.dumps(self.spec_data))
        injected["components"][0]["region_id"] = 'mosfet; #include "/etc/passwd"'
        with self.assertRaises(compiler.CHTCompilerError):
            compiler.compile_cht_case_ladder(
                step_path=self.step_file, spec_source=injected, output_dir=self.tmpdir / "out_inj"
            )

        with self.assertRaises(compiler.CHTCompilerError):
            compiler.compile_cht_case_ladder(
                step_path=self.step_file,
                spec_source=self.spec_file,
                output_dir=self.tmpdir / "out_low_ref",
                refinement_ratio="1.05",
            )

    def test_06_rejects_duplicate_json_keys_and_invalid_thermal_bounds(self) -> None:
        dup_spec = self.tmpdir / "dup.json"
        dup_spec.write_text('{"study_id": "a", "study_id": "b"}', encoding="utf-8")
        with self.assertRaises(compiler.CHTCompilerError):
            compiler.compile_cht_case_ladder(
                step_path=self.step_file, spec_source=dup_spec, output_dir=self.tmpdir / "out_dup"
            )

        bad_ceil = json.loads(json.dumps(self.spec_data))
        bad_ceil["components"][0]["max_temp_c"] = "20"  # <= ambient 25 degC
        with self.assertRaises(compiler.CHTCompilerError):
            compiler.compile_cht_case_ladder(
                step_path=self.step_file, spec_source=bad_ceil, output_dir=self.tmpdir / "out_ceil"
            )

    def test_07_cli_main_emits_zero_float_json_and_blocks_overwrite(self) -> None:
        out_dir = self.tmpdir / "cli_out"
        rc = compiler.main(
            [
                "--step",
                str(self.step_file),
                "--spec",
                str(self.spec_file),
                "--out-dir",
                str(out_dir),
                "--refinement-ratio",
                "1.35",
                "--json",
            ]
        )
        self.assertEqual(rc, 0)
        raw_manifest = (out_dir / "bridge_invocation.json").read_text(encoding="utf-8")
        parsed = json.loads(
            raw_manifest,
            parse_float=lambda v: (_ for _ in ()).throw(AssertionError(f"Float found: {v}")),
        )
        self.assertEqual(parsed["schema"], "openreynoldsx.cht-ladder-manifest/v1")

        rc_dup = compiler.main(
            [
                "--step",
                str(self.step_file),
                "--spec",
                str(self.spec_file),
                "--out-dir",
                str(out_dir),
            ]
        )
        self.assertEqual(rc_dup, 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
