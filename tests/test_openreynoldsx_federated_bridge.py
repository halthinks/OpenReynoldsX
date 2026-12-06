"""Standalone regression suite for openreynoldsx_federated_bridge.py.

Runs offline on Python 3.10+ stdlib. When VIBEMECHANICA_WHL or DESLOPX_WHL
environment variables point to wheel archives (or when vibemechanica_impl /
deslopx are installed in PYTHONPATH), additionally cross-validates generated
TypedQuantity, AcceptanceMeasure, and deslopx.evidence.receipt/v1 bytes against
those live implementations.
"""

from __future__ import annotations

from dataclasses import dataclass
from decimal import Decimal
import importlib.util
import json
import os
from pathlib import Path
import shutil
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

_BRIDGE_CANDIDATES = (
    HERE / "openreynoldsx_federated_bridge.py",
    HERE.parent / "openreynolds" / "federated" / "openreynoldsx_federated_bridge.py",
    HERE.parent / "openreynolds" / "toolbox" / "openreynoldsx_federated_bridge.py",
)
BRIDGE_PATH = next((p for p in _BRIDGE_CANDIDATES if p.is_file()), _BRIDGE_CANDIDATES[0])
if "openreynolds.federated.openreynoldsx_federated_bridge" in sys.modules:
    bridge = sys.modules["openreynolds.federated.openreynoldsx_federated_bridge"]
    sys.modules["openreynoldsx_federated_bridge"] = bridge
elif "openreynoldsx_federated_bridge" in sys.modules:
    bridge = sys.modules["openreynoldsx_federated_bridge"]
else:
    _spec = importlib.util.spec_from_file_location("openreynoldsx_federated_bridge", BRIDGE_PATH)
    assert _spec and _spec.loader
    bridge = importlib.util.module_from_spec(_spec)
    sys.modules["openreynoldsx_federated_bridge"] = bridge
    _spec.loader.exec_module(bridge)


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


@dataclass
class _FakeJobStatus:
    job_id: str
    status: str
    exit_code: int | None = 0
    end_reason: str | None = "completed"


class _FakeBackend:
    def __init__(self, *, exit_code: int = 0, hang: bool = False) -> None:
        self.exit_code = exit_code
        self.hang = hang
        self.staged: dict[str, Path] = {}
        self.jobs_started: list[tuple[str, str | None]] = []
        self.killed: list[str] = []
        self.closed = False
        self.shut_down = False

    def exec(self, cmd: str, cwd: str | None = None, timeout_s: int = 120, *, background: bool = False):
        return None

    def put_tree(self, local_dir: Path, remote_dir: str) -> None:
        tmp = Path(tempfile.mkdtemp()) / local_dir.name
        shutil.copytree(local_dir, tmp)
        self.staged[remote_dir] = tmp

    def get_tree(self, remote_paths: list[str], local_dir: Path, **kwargs) -> list[Path]:
        out: list[Path] = []
        for idx, rdir in enumerate(remote_paths):
            dst = local_dir / f"pulled_{idx:02d}_{self.staged[rdir].name}"
            shutil.copytree(self.staged[rdir], dst)
            out.append(dst)
        return out

    def job_start(self, cmd: str, cwd: str | None = None, name: str | None = None, kill_on=None) -> str:
        jid = f"job_{len(self.jobs_started) + 1}"
        self.jobs_started.append((cmd, cwd))
        return jid

    def job_status(self, job_id: str) -> _FakeJobStatus:
        if self.hang:
            return _FakeJobStatus(job_id=job_id, status="running", exit_code=None, end_reason=None)
        return _FakeJobStatus(
            job_id=job_id,
            status="exited",
            exit_code=self.exit_code,
            end_reason="completed" if self.exit_code == 0 else "failed",
        )

    def job_kill(self, job_id: str, signal: str = "TERM") -> _FakeJobStatus:
        self.killed.append(job_id)
        return _FakeJobStatus(job_id=job_id, status="killed", exit_code=-1, end_reason="killed_by_client")

    def close(self) -> None:
        self.closed = True

    def shutdown(self) -> None:
        self.shut_down = True


class OpenReynoldsXFederatedBridgeTest(unittest.TestCase):
    def setUp(self) -> None:
        self.tmpdir = Path(tempfile.mkdtemp(prefix="orx_bridge_test_"))
        self.fine = self.tmpdir / "fine"
        self.coarse = self.tmpdir / "coarse"
        for d, cells in ((self.fine, "31240"), (self.coarse, "12225")):
            (d / "system").mkdir(parents=True)
            (d / "system" / "controlDict").write_text(f"/* cells={cells} */\n", encoding="utf-8")
        self.scope = bridge.DeslopXScope(
            project_id="vibemechanica",
            revision_id="0cffbe7083c1",
            access_policy_ref="internal/federated-v1",
        )
        self.cd_out = bridge.RequestedOutput(
            output_id="out_cd",
            quantity_id="drag_coefficient",
            selector_id="hull_surface",
            reduction="mean",
            unit_symbol="1",
            frame_id="wind_axes",
            basis_id="scalar",
            sign_convention="positive_drag",
        )
        self.cd_max_measure = bridge.AcceptanceMeasure(
            measure_id="am_cd_ceiling",
            output_id="out_cd",
            relation="less_or_equal",
            threshold=bridge.TypedQuantity(
                quantity_id="drag_coefficient",
                values=("1.45",),
                unit_symbol="1",
                frame_id="wind_axes",
                basis_id="scalar",
                sign_convention="positive_drag",
            ),
        )

    def tearDown(self) -> None:
        shutil.rmtree(self.tmpdir, ignore_errors=True)

    def _assert_valid_receipt(self, receipt: dict, expected_sha: str) -> None:
        bridge.validate_deslopx_receipt(receipt)
        if DX_CONTRACTS is not None:
            raw = DX_CONTRACTS.canonical_record_bytes(receipt)
            parsed = DX_CONTRACTS.parse_record(raw)
            self.assertEqual(parsed, receipt)
            self.assertEqual(DX_CONTRACTS.record_sha256(receipt), expected_sha)

    def _mock_verify_pass(self, cases, quantity=None, published=None, within=5.0, required=None):
        req = list(required or bridge.DEFAULT_VERIFY_CHECKS)
        if published is not None and "reference" not in req:
            req.append("reference")
        checks = [{"check": name, "status": "pass", "said": f"{name} ok"} for name in req]
        return {
            "case": str(cases[0]),
            "quantity": quantity,
            "checks": checks,
            "required": req,
            "missing": [],
            "verified": True,
        }

    def _mock_rungs(self, cases, quantity):
        return (
            [
                {"label": "fine", "cells": 31240, "rows": 500, "rows_averaged": 50, "h": 0.0317, "value": 1.3900},
                {"label": "coarse", "cells": 12225, "rows": 500, "rows_averaged": 50, "h": 0.0434, "value": 1.4020},
            ],
            [],
        )

    def _populate_cht_postprocessing(self, case_dir: Path) -> None:
        # 1. Multi-region MOSFET junction temperature with restart at t=100 superseding stale t>=100 rows
        mosfet_dir0 = case_dir / "postProcessing" / "solid" / "mosfet_junction" / "0"
        mosfet_dir0.mkdir(parents=True, exist_ok=True)
        (mosfet_dir0 / "surfaceFieldValue.dat").write_text(
            "# Region : solid\n"
            "# Time\tareaAverage(T)\tmax(T)\n"
            "50\t318.15\t399.15\n"
            "100\t390.00\t450.00\n",  # superseded by restart at 100!
            encoding="utf-8",
        )
        (mosfet_dir0 / "surfaceFieldValue_100.dat").write_text(
            "# Time\tareaAverage(T)\tmax(T)\n"
            "100\t319.15\t321.80\n"
            "200\t320.15\t321.80\n",  # 321.80 K -> 48.65 degC
            encoding="utf-8",
        )

        # 2. MLCC capacitor bank core volume peak temperature (326.27 K -> 53.12 degC)
        mlcc_dir = case_dir / "postProcessing" / "solid" / "mlcc_bank" / "0"
        mlcc_dir.mkdir(parents=True, exist_ok=True)
        (mlcc_dir / "volFieldValue.dat").write_text(
            "# Time\tvolAverage(T)\tmax(T)\n"
            "100\t324.00\t326.27\n"
            "200\t324.10\t326.27\n",
            encoding="utf-8",
        )

        # 3. Inlet & outlet kinematic pressure (m2/s2) -> delta_p * rho(1.2) = (25.0 - 5.0) * 1.2 = 24 Pa
        for name, val in (("inlet_pressure", "25.0"), ("outlet_pressure", "5.0")):
            pdir = case_dir / "postProcessing" / name / "0"
            pdir.mkdir(parents=True, exist_ok=True)
            (pdir / "surfaceFieldValue.dat").write_text(
                f"# Time\tareaAverage(p)\n100\t{val}\n200\t{val}\n",
                encoding="utf-8",
            )

        # 4. wallHeatFlux.dat with non-numeric patch column
        whf_dir = case_dir / "postProcessing" / "fluid" / "wallHeatFlux" / "0"
        whf_dir.mkdir(parents=True, exist_ok=True)
        (whf_dir / "wallHeatFlux.dat").write_text(
            "# Time\tpatch\tmin\tmax\tintegral\n"
            "100\tboard_top\t12.5\t420.0\t18.75\n"
            "100\tchassis_wall\t-5.0\t-1.0\t-18.70\n"
            "200\tboard_top\t12.5\t425.0\t18.80\n",
            encoding="utf-8",
        )

    def test_01_native_pass_roundtrips_wheels(self) -> None:
        backend = _FakeBackend(exit_code=0)
        res = bridge.run_and_verify_cfd_contract(
            [self.fine, self.coarse],
            scope=self.scope,
            quantity="Cd",
            requested_output=self.cd_out,
            acceptance_measures=[self.cd_max_measure],
            published_reference=1.39,
            within_pct=5.0,
            backend=backend,
            backend_label="docker",
            solve_commands=["simpleFoam > log.simpleFoam 2>&1"],
            output_staging_dir=self.tmpdir / "pulled",
            verify_fn=self._mock_verify_pass,
            rungs_fn=self._mock_rungs,
        )
        self.assertEqual(res.verdict, "passed")
        self.assertEqual(res.execution_class, "native")
        self.assertEqual(res.observed_quantities["out_cd"].values, ("1.39",))
        self.assertEqual(res.measure_evaluations[0].signed_margin_decimal, "0.06")
        self._assert_valid_receipt(res.deslopx_receipt, res.deslopx_receipt_record_sha256)

    def test_02_not_done_grid_yields_inconclusive(self) -> None:
        def single_mesh_verify(cases, quantity=None, published=None, within=5.0, required=None):
            checks = [
                {"check": "solution", "status": "pass", "said": "ok"},
                {"check": "mesh", "status": "pass", "said": "ok"},
                {"check": "walls", "status": "pass", "said": "ok"},
                {"check": "conservation", "status": "pass", "said": "0.0004"},
                {"check": "settled", "status": "pass", "said": "0.2%"},
                {"check": "grid", "status": "NOT DONE", "said": "1 mesh supplied"},
            ]
            return {
                "case": str(cases[0]),
                "quantity": quantity,
                "checks": checks,
                "required": list(bridge.DEFAULT_VERIFY_CHECKS),
                "missing": ["grid"],
                "verified": False,
            }

        res = bridge.run_and_verify_cfd_contract(
            [self.fine],
            scope=self.scope,
            quantity="Cd",
            requested_output=self.cd_out,
            acceptance_measures=[self.cd_max_measure],
            verify_fn=single_mesh_verify,
            rungs_fn=lambda c, q: (
                [{"label": "fine", "cells": 31240, "rows": 500, "rows_averaged": 50, "h": 0.03, "value": 1.39}],
                [],
            ),
        )
        self.assertEqual(res.verdict, "inconclusive")
        self._assert_valid_receipt(res.deslopx_receipt, res.deslopx_receipt_record_sha256)

    def test_03_acceptance_measure_violation_flips_verdict_to_failed(self) -> None:
        tight = bridge.AcceptanceMeasure(
            measure_id="am_cd_tight",
            output_id="out_cd",
            relation="less_than",
            threshold=bridge.TypedQuantity(
                quantity_id="drag_coefficient",
                values=("1.35",),
                unit_symbol="1",
                frame_id="wind_axes",
                basis_id="scalar",
                sign_convention="positive_drag",
            ),
        )
        res = bridge.run_and_verify_cfd_contract(
            [self.fine, self.coarse],
            scope=self.scope,
            quantity="Cd",
            requested_output=self.cd_out,
            acceptance_measures=[tight],
            verify_fn=self._mock_verify_pass,
            rungs_fn=self._mock_rungs,
        )
        self.assertEqual(res.verdict, "failed")
        self.assertEqual(res.measure_evaluations[0].signed_margin_decimal, "-0.04")

    def test_04_symlink_case_fails_closed_as_unavailable(self) -> None:
        sym = self.tmpdir / "sym_fine"
        try:
            sym.symlink_to(self.fine, target_is_directory=True)
        except OSError as exc:
            if os.name == "nt":
                self.skipTest(f"Unprivileged Windows runner disables symlinks: {exc}")
            raise
        res = bridge.run_and_verify_cfd_contract([sym], scope=self.scope)
        self.assertEqual(res.verdict, "unavailable")
        self.assertEqual(res.execution_class, "not-executed")
        self._assert_valid_receipt(res.deslopx_receipt, res.deslopx_receipt_record_sha256)

    def test_05_backend_timeout_kills_job_and_returns_unavailable(self) -> None:
        backend = _FakeBackend(hang=True)
        res = bridge.run_and_verify_cfd_contract(
            [self.fine],
            scope=self.scope,
            backend=backend,
            backend_label="docker",
            solve_commands=["simpleFoam"],
            output_staging_dir=self.tmpdir / "pulled_timeout",
            job_timeout_s=0.05,
            poll_interval_s=0.01,
            verify_fn=self._mock_verify_pass,
            rungs_fn=self._mock_rungs,
        )
        self.assertEqual(res.verdict, "unavailable")
        self.assertEqual(backend.killed, ["job_1"])

    def test_06_managed_backend_calls_close_and_shutdown(self) -> None:
        created: list[_FakeBackend] = []

        class StubDocker(_FakeBackend):
            def __init__(self, root=None, image=None, docker=None):
                super().__init__()
                created.append(self)

        pkg_or = types.ModuleType("openreynolds")
        pkg_be = types.ModuleType("openreynolds.backend")
        mod_dk = types.ModuleType("openreynolds.backend.docker")
        mod_dk.DockerBackend = StubDocker  # type: ignore[attr-defined]
        pkg_or.backend = pkg_be  # type: ignore[attr-defined]
        pkg_be.docker = mod_dk  # type: ignore[attr-defined]
        with mock.patch.dict(
            sys.modules,
            {
                "openreynolds": pkg_or,
                "openreynolds.backend": pkg_be,
                "openreynolds.backend.docker": mod_dk,
            },
        ):
            with bridge.managed_backend("docker", image="openreynolds:v2512", shutdown_on_exit=True) as be:
                self.assertIs(be, created[0])
            self.assertTrue(created[0].closed)
            self.assertTrue(created[0].shut_down)

    def test_07_standalone_fallback_matches_wheel_schemas(self) -> None:
        saved_sys_path = list(sys.path)
        saved_mods = {
            k: sys.modules.pop(k)
            for k in list(sys.modules)
            if k.startswith(("vibemechanica_impl", "deslopx"))
        }
        sys.path = [p for p in sys.path if "vibemechanica" not in p]
        try:
            spec2 = importlib.util.spec_from_file_location("bridge_standalone", BRIDGE_PATH)
            assert spec2 and spec2.loader
            mod2 = importlib.util.module_from_spec(spec2)
            sys.modules["bridge_standalone"] = mod2
            spec2.loader.exec_module(mod2)

            sc = mod2.DeslopXScope("vibemechanica", "main", "internal/federated-v1")
            out = mod2.RequestedOutput(
                "out_cd", "drag_coefficient", None, "mean", "1", "wind_axes", "scalar", "positive_drag"
            )
            am = mod2.AcceptanceMeasure(
                "am_cd",
                "out_cd",
                "less_or_equal",
                mod2.TypedQuantity("drag_coefficient", ("1.45",), "1", "wind_axes", "scalar", "positive_drag"),
            )
            res2 = mod2.run_and_verify_cfd_contract(
                [self.fine, self.coarse],
                scope=sc,
                quantity="Cd",
                requested_output=out,
                acceptance_measures=[am],
                verify_fn=self._mock_verify_pass,
                rungs_fn=self._mock_rungs,
            )
            self.assertEqual(res2.verdict, "passed")
            if DX_CONTRACTS is not None:
                DX_CONTRACTS.parse_record(DX_CONTRACTS.canonical_record_bytes(res2.deslopx_receipt))
        finally:
            sys.path = saved_sys_path
            sys.modules.update(saved_mods)
            sys.modules.pop("bridge_standalone", None)

    def test_08_cht_multi_region_peak_temperatures_and_restart_stitching(self) -> None:
        self._populate_cht_postprocessing(self.fine)

        mosfet_out = bridge.RequestedOutput(
            "out_tj_mosfet", "temperature", "mosfet_die", "maximum", "degC", "pcb_frame", "scalar", "nonnegative"
        )
        mlcc_out = bridge.RequestedOutput(
            "out_t_mlcc", "temperature", "mlcc_bank", "maximum", "degC", "pcb_frame", "scalar", "nonnegative"
        )
        measures = [
            bridge.AcceptanceMeasure(
                "am_mosfet_tj",
                "out_tj_mosfet",
                "less_or_equal",
                bridge.TypedQuantity("temperature", ("125",), "degC", "pcb_frame", "scalar", "nonnegative"),
            ),
            bridge.AcceptanceMeasure(
                "am_mlcc_tcore",
                "out_t_mlcc",
                "less_or_equal",
                bridge.TypedQuantity("temperature", ("105",), "degC", "pcb_frame", "scalar", "nonnegative"),
            ),
        ]

        res = bridge.run_and_verify_cfd_contract(
            [self.fine, self.coarse],
            scope=self.scope,
            cht_extractions=[
                bridge.CHTTemperatureSpec(
                    output=mosfet_out,
                    series_column="solid/mosfet_junction/surfaceFieldValue.dat:max_T",
                    source_unit="K",
                ),
                bridge.CHTTemperatureSpec(
                    output=mlcc_out,
                    series_column="solid/mlcc_bank/volFieldValue.dat:max_T",
                    source_unit="K",
                ),
            ],
            acceptance_measures=measures,
            verify_fn=self._mock_verify_pass,
            rungs_fn=self._mock_rungs,
        )
        self.assertEqual(res.verdict, "passed")
        # Superseded 450 K row at t=100 was dropped; 321.80 K - 273.15 = 48.65 degC!
        self.assertEqual(res.observed_quantities["out_tj_mosfet"].values, ("48.65",))
        self.assertEqual(res.observed_quantities["out_t_mlcc"].values, ("53.12",))
        self.assertEqual(res.witness_payload["cht_extractions"][0]["superseded"], 1)
        self._assert_valid_receipt(res.deslopx_receipt, res.deslopx_receipt_record_sha256)

    def test_09_cht_pressure_drop_with_kinematic_density(self) -> None:
        self._populate_cht_postprocessing(self.fine)
        dp_out = bridge.RequestedOutput(
            "out_dp", "pressure_drop", None, "mean", "Pa", "enclosure_frame", "scalar", "positive_drop"
        )
        dp_am = bridge.AcceptanceMeasure(
            "am_dp_fan",
            "out_dp",
            "less_or_equal",
            bridge.TypedQuantity("pressure_drop", ("30",), "Pa", "enclosure_frame", "scalar", "positive_drop"),
        )
        res = bridge.run_and_verify_cfd_contract(
            [self.fine, self.coarse],
            scope=self.scope,
            cht_extractions=[
                bridge.CHTPressureDropSpec(
                    output=dp_out,
                    upstream_series_column="inlet_pressure:areaAverage_p",
                    downstream_series_column="outlet_pressure:areaAverage_p",
                    kinematic_density_kg_m3=Decimal("1.2"),
                )
            ],
            acceptance_measures=[dp_am],
            verify_fn=self._mock_verify_pass,
            rungs_fn=self._mock_rungs,
        )
        self.assertEqual(res.verdict, "passed")
        self.assertEqual(res.observed_quantities["out_dp"].values, ("24",))
        self.assertEqual(res.measure_evaluations[0].signed_margin_decimal, "6")

    def test_10_cht_wall_heat_flux_mixed_string_patch_rows(self) -> None:
        self._populate_cht_postprocessing(self.fine)
        q_out = bridge.RequestedOutput(
            "out_q_board", "heat_rate", "board_top", "integral", "W", "pcb_frame", "scalar", "nonnegative"
        )
        q_am = bridge.AcceptanceMeasure(
            "am_q_min",
            "out_q_board",
            "greater_or_equal",
            bridge.TypedQuantity("heat_rate", ("18",), "W", "pcb_frame", "scalar", "nonnegative"),
        )
        res = bridge.run_and_verify_cfd_contract(
            [self.fine, self.coarse],
            scope=self.scope,
            cht_extractions=[
                bridge.CHTWallHeatFluxSpec(
                    output=q_out,
                    patch="board_top",
                    metric="integral",
                    region="fluid",
                    tail_rows=1,
                )
            ],
            acceptance_measures=[q_am],
            verify_fn=self._mock_verify_pass,
            rungs_fn=self._mock_rungs,
        )
        self.assertEqual(res.verdict, "passed")
        self.assertEqual(res.observed_quantities["out_q_board"].values, ("18.8",))

    def test_11_missing_cht_series_fails_closed_to_inconclusive(self) -> None:
        missing_out = bridge.RequestedOutput(
            "out_missing", "temperature", None, "maximum", "degC", "pcb_frame", "scalar", "nonnegative"
        )
        res = bridge.run_and_verify_cfd_contract(
            [self.fine, self.coarse],
            scope=self.scope,
            cht_extractions=[
                bridge.CHTTemperatureSpec(output=missing_out, series_column="nonexistent:max_T")
            ],
            verify_fn=self._mock_verify_pass,
            rungs_fn=self._mock_rungs,
        )
        self.assertEqual(res.verdict, "inconclusive")

    def test_12_cli_main_writes_receipt_and_witness_with_exit_code_zero(self) -> None:
        self._populate_cht_postprocessing(self.fine)
        receipt_path = self.tmpdir / "receipt.json"
        witness_path = self.tmpdir / "witness.json"

        # Stub openreynolds.toolbox.verify in sys.modules for CLI test
        pkg_or = types.ModuleType("openreynolds")
        pkg_tb = types.ModuleType("openreynolds.toolbox")
        mod_vf = types.ModuleType("openreynolds.toolbox.verify")
        mod_vf.verify = self._mock_verify_pass  # type: ignore[attr-defined]
        mod_vf.rungs = self._mock_rungs  # type: ignore[attr-defined]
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
            rc = bridge.main(
                [
                    str(self.fine),
                    str(self.coarse),
                    "--project-id",
                    "textpcb",
                    "--revision-id",
                    "1b0bdbc",
                    "--cht-temp",
                    "tj_mosfet=solid/mosfet_junction/surfaceFieldValue.dat:max_T@K->degC<=125",
                    "--pressure-drop",
                    "dp_enclosure=inlet_pressure:areaAverage_p-outlet_pressure:areaAverage_p@rho=1.2<=30",
                    "--out-receipt",
                    str(receipt_path),
                    "--out-witness",
                    str(witness_path),
                ]
            )
            self.assertEqual(rc, 0)
            raw_receipt = receipt_path.read_bytes()
            if DX_CONTRACTS is not None:
                DX_CONTRACTS.parse_record(raw_receipt)
            loaded_witness = json.loads(witness_path.read_text(encoding="utf-8"))
            self.assertEqual(loaded_witness["observed_quantities"]["tj_mosfet"]["values"], ["48.65"])
            self.assertEqual(loaded_witness["observed_quantities"]["dp_enclosure"]["values"], ["24"])

            # Refuses to overwrite existing output artifact (exit code 2)
            rc_dup = bridge.main(
                [
                    str(self.fine),
                    str(self.coarse),
                    "--project-id",
                    "textpcb",
                    "--revision-id",
                    "1b0bdbc",
                    "--out-receipt",
                    str(receipt_path),
                ]
            )
            self.assertEqual(rc_dup, 2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
