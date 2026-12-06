"""Regression tests for openreynolds.formal.lean4_fv_cht_checker and OpenReynoldsXFvKernel.lean."""
from __future__ import annotations

import ast
import builtins
from fractions import Fraction
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

import openreynolds.formal.lean4_certs as orx_certs
from openreynolds.formal import (
    BINARY64_INV_UNIT_ROUNDOFF,
    ChtCoupledBaffleSpec,
    DESLOPX_EVIDENCE_RECEIPT_SCHEMA,
    FvInteriorFaceSpec,
    ORX_FV_WITNESS_SCHEMA,
    OrxFvCertError,
    TwoMeshGciCeilingSpec,
    audit_orx_lean4_axioms,
    audit_orx_lean4_source,
    compile_cht_tpfa_baffle_certificate,
    compile_fv_conservation_and_higham_certificate,
    compile_two_mesh_gci_ceiling_certificate,
    decode_binary64_exact,
    higham_gamma_q,
    load_orx_fv_kernel_prelude,
    orx_fv_kernel_prelude_sha256,
    verify_orx_fv_cht_and_issue_receipt,
)
import openreynolds.formal.lean4_fv_cht_checker as orx_fv

TEST_SCOPE = {
    "project_id": "textpcb-enclosure-cht",
    "revision_id": "1b0bdbc7e9",
    "access_policy_ref": "internal/federated-v1",
}


class TestOpenReynoldsXLean4FvChtChecker(unittest.TestCase):
    def test_01_prelude_hygiene_and_sha256(self) -> None:
        prelude = load_orx_fv_kernel_prelude()
        ok, viols = audit_orx_lean4_source(prelude)
        self.assertTrue(ok, msg=f"Unexpected prelude hygiene violations: {viols}")
        self.assertEqual(viols, ())
        self.assertIn("theorem fv_discrete_gauss_conservation_sound", prelude)
        self.assertIn("theorem fv_binary64_higham_defect_sound", prelude)
        self.assertIn("theorem cht_baffle_tpfa_harmonic_sound", prelude)
        self.assertIn("theorem fv_two_mesh_gci_ceiling_sound", prelude)
        self.assertEqual(len(orx_fv_kernel_prelude_sha256()), 64)

    def test_02_exact_ieee754_binary64_dyadic_decoder_and_higham_gamma(self) -> None:
        d01 = decode_binary64_exact(0.1)
        self.assertFalse(d01.is_subnormal)
        self.assertEqual(d01.exact_fraction, Fraction(3602879701896397, 1 << 55))
        self.assertNotEqual(d01.exact_fraction, Fraction(1, 10))

        sub_min = decode_binary64_exact(float.fromhex("0x0.0000000000001p-1022"))
        self.assertTrue(sub_min.is_subnormal)
        self.assertEqual(sub_min.exact_fraction, Fraction(1, 1 << 1074))

        neg_zero = decode_binary64_exact(-0.0)
        self.assertEqual(neg_zero.sign_bit, 1)
        self.assertEqual(neg_zero.exact_fraction, Fraction(0))

        for non_fin in (float("inf"), float("-inf"), float("nan")):
            with self.assertRaises(OrxFvCertError):
                decode_binary64_exact(non_fin)

        g4 = higham_gamma_q(4)
        self.assertEqual(g4, Fraction(4, BINARY64_INV_UNIT_ROUNDOFF - 4))

    def test_03_fv_discrete_gauss_and_higham_rounding_enclosure(self) -> None:
        sec = compile_fv_conservation_and_higham_certificate(
            num_cells=3,
            interior_faces=(
                FvInteriorFaceSpec(owner_cell=0, neighbour_cell=1, flux=4.25),
                FvInteriorFaceSpec(owner_cell=1, neighbour_cell=2, flux=-1.75),
            ),
            boundary_face_cells=(1, 2),
            boundary_fluxes=("4.5", "3.2501"),
            cell_sources=("6.5", "1.25", "0"),
            conservation_tolerance="0.001",
            cert_prefix="mesh_3cell",
        )
        self.assertEqual(len(sec.theorem_names), 2)
        self.assertEqual(sec.summary["observed_residual_exact"], "1/10000")

        with self.assertRaisesRegex(OrxFvCertError, "exceeds tolerance"):
            compile_fv_conservation_and_higham_certificate(
                num_cells=2,
                interior_faces=(FvInteriorFaceSpec(0, 1, "1"),),
                boundary_face_cells=(1,),
                boundary_fluxes=("10",),
                cell_sources=("4", "4"),
                conservation_tolerance="0.5",
            )

    def test_04_cht_tpfa_baffle_series_conduction_matches_conjugate_wall_exact(self) -> None:
        exact_flux = Fraction(480000, 163)
        baf_sec = compile_cht_tpfa_baffle_certificate(
            [
                ChtCoupledBaffleSpec(
                    baffle_id="heater_to_fluid",
                    area_m2="1",
                    solid_half_dist_m="1/100",
                    solid_kappa_w_mk="16",
                    fluid_half_dist_m="1/50",
                    fluid_kappa_w_mk="3/5",
                    solid_temp_k="400",
                    fluid_temp_k="300",
                    flux_solid_to_fluid_w=exact_flux,
                    flux_fluid_to_solid_w=-exact_flux,
                ),
                ChtCoupledBaffleSpec(
                    baffle_id="mosfet_tim_air",
                    area_m2="1/10000",
                    solid_half_dist_m="1/2000",
                    solid_kappa_w_mk="148",
                    fluid_half_dist_m="1/1000",
                    fluid_kappa_w_mk="3/100",
                    tim_thickness_m="3/20000",
                    tim_kappa_w_mk="9/2",
                    solid_temp_k="350",
                    fluid_temp_k="305",
                    flux_solid_to_fluid_w=Fraction(45)
                    / (
                        Fraction(1, 2000) / (Fraction(148) * Fraction(1, 10000))
                        + Fraction(3, 20000) / (Fraction(9, 2) * Fraction(1, 10000))
                        + Fraction(1, 1000) / (Fraction(3, 100) * Fraction(1, 10000))
                    ),
                    flux_fluid_to_solid_w=-Fraction(45)
                    / (
                        Fraction(1, 2000) / (Fraction(148) * Fraction(1, 10000))
                        + Fraction(3, 20000) / (Fraction(9, 2) * Fraction(1, 10000))
                        + Fraction(1, 1000) / (Fraction(3, 100) * Fraction(1, 10000))
                    ),
                ),
            ]
        )
        self.assertEqual(len(baf_sec.theorem_names), 1)

        with self.assertRaisesRegex(OrxFvCertError, "reciprocity"):
            compile_cht_tpfa_baffle_certificate(
                [
                    ChtCoupledBaffleSpec(
                        baffle_id="broken",
                        area_m2="1",
                        solid_half_dist_m="1",
                        solid_kappa_w_mk="1",
                        fluid_half_dist_m="1",
                        fluid_kappa_w_mk="1",
                        solid_temp_k="350",
                        fluid_temp_k="300",
                        flux_solid_to_fluid_w="25",
                        flux_fluid_to_solid_w="-24",
                    )
                ]
            )

    def test_05_two_mesh_gci_and_full_receipt_emission_with_mock_lean(self) -> None:
        fv_sec = compile_fv_conservation_and_higham_certificate(
            num_cells=2,
            interior_faces=(FvInteriorFaceSpec(0, 1, "6.5"),),
            boundary_face_cells=(1,),
            boundary_fluxes=("6.5",),
            cell_sources=("6.5", "0"),
            conservation_tolerance="0.001",
        )
        gci_sec = compile_two_mesh_gci_ceiling_certificate(
            TwoMeshGciCeilingSpec(
                h_fine="0.004",
                h_coarse="0.0056",
                observed_order_p=2,
                safety_factor_fs="1.25",
                u_fine="48.65",
                u_coarse="49.25",
                u_ceiling="105",
                monitor_observed=("48.65", "53.12", "24.5"),
                monitor_ceilings=("105", "85", "35"),
            )
        )

        with self.assertRaisesRegex(OrxFvCertError, "1.1"):
            compile_two_mesh_gci_ceiling_certificate(
                TwoMeshGciCeilingSpec(
                    h_fine="0.005",
                    h_coarse="0.0052",
                    observed_order_p=2,
                    safety_factor_fs="1.25",
                    u_fine="48",
                    u_coarse="49",
                    u_ceiling="105",
                    monitor_observed=("48",),
                    monitor_ceilings=("105",),
                )
            )

        unexec = verify_orx_fv_cht_and_issue_receipt(
            scope=TEST_SCOPE,
            fv_section=fv_sec,
            gci_section=gci_sec,
            lean_cmd="nonexistent-orx-lean4-binary",
        )
        self.assertEqual(unexec["deslopx_receipt"]["execution_class"], "not-executed")
        self.assertEqual(unexec["deslopx_receipt"]["verdict"], "unavailable")

        with TemporaryDirectory() as tmp:
            mock_lean = Path(tmp) / "mock_lean.py"
            mock_lean.write_text(
                "\n".join(
                    [
                        "import pathlib, re, sys",
                        "if '--version' in sys.argv:",
                        "    print('Lean (version 4.36.0, orx-clean-room)')",
                        "    sys.exit(0)",
                        "src = pathlib.Path(sys.argv[-1]).read_text(encoding='utf-8')",
                        "for m in re.finditer(r'^#print axioms\\s+(\\S+)', src, re.M):",
                        "    thm = m.group(1)",
                        "    print(chr(39) + thm + chr(39) + ' does not depend on any axioms')",
                    ]
                )
                + "\n",
                encoding="utf-8",
            )
            formal = verify_orx_fv_cht_and_issue_receipt(
                scope=TEST_SCOPE,
                fv_section=fv_sec,
                gci_section=gci_sec,
                lean_cmd=[sys.executable, str(mock_lean)],
            )
            rec = formal["deslopx_receipt"]
            wit = formal["witness_payload"]
            self.assertEqual(rec["schema"], DESLOPX_EVIDENCE_RECEIPT_SCHEMA)
            self.assertEqual(wit["schema"], ORX_FV_WITNESS_SCHEMA)
            self.assertEqual(rec["execution_class"], "formal")
            self.assertEqual(rec["verdict"], "passed")
            for doc in (rec, wit):
                raw_txt = json.dumps(doc, sort_keys=True, separators=(",", ":"), allow_nan=False)
                json.loads(raw_txt, parse_float=lambda tok: (_ for _ in ()).throw(ValueError(tok)))

            ok_bad, _, diag_bad = audit_orx_lean4_axioms(
                "'orx_fv_gauss_conservation' depends on axioms: [sorryAx]\n",
                expected_theorems=["orx_fv_gauss_conservation"],
            )
            self.assertFalse(ok_bad)
            self.assertIn("banned_axiom", diag_bad)

    def test_06_zero_asserts_python310_grammar_and_no_undefined_names(self) -> None:
        builtin_names = set(dir(builtins))
        for mod in (orx_certs, orx_fv):
            mod_path = Path(mod.__file__).resolve()
            src = mod_path.read_text(encoding="utf-8")
            tree = ast.parse(src, filename=str(mod_path), feature_version=(3, 10))
            self.assertFalse(any(isinstance(n, ast.Assert) for n in ast.walk(tree)))
            top_defined: set[str] = set(builtin_names)
            for node in tree.body:
                if isinstance(node, (ast.Import, ast.ImportFrom)):
                    for alias in node.names:
                        top_defined.add(alias.asname or alias.name.split(".")[0])
                elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                    top_defined.add(node.name)
                elif isinstance(node, ast.Assign):
                    for tgt in node.targets:
                        if isinstance(tgt, ast.Name):
                            top_defined.add(tgt.id)
                elif isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name):
                    top_defined.add(node.target.id)
            for node in ast.walk(tree):
                if isinstance(node, ast.arg) and node.annotation is not None:
                    for sub in ast.walk(node.annotation):
                        if isinstance(sub, ast.Name):
                            self.assertIn(sub.id, top_defined, msg=f"Unimported annotation name {sub.id} in {mod_path.name}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
