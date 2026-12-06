# Offline Lean 4 Finite-Volume CHT Conservation, TPFA & Binary64 Higham Kernel Checker

## Overview

`openreynolds.formal.lean4_fv_cht_checker` and `openreynolds/formal/lean4_certs/OpenReynoldsXFvKernel.lean` distill a 100% air-gapped, zero-`import` (`Init`-only) Lean 4 kernel certificate checker from Apache-2.0 `halthinks/formal-papersX` (`PaperLib/NumericalAnalysis/FiniteVolume/{WeakConservation,SystemWeakConservation}.lean`, `PaperLib/NumericalAnalysis/FiniteVolume/TPFA/MeshCalculus.lean`, `PaperLib/NumericalAnalysis/FloatingPoint/{Binary64,HighamGamma}.lean`, and `PaperLib/Meta/Linter/ForbidAxioms.lean`).

## Certified Obligations

1. **Bit-Exact IEEE-754 `binary64` Dyadic Decoding (`decode_binary64_exact`)**: Unpacks raw 64-bit IEEE-754 floats via `struct.pack('>d')` into exact dyadic rationals $(-1)^s \cdot m \cdot 2^e$ across normal, subnormal ($2^{-1074}$), and signed-zero values with zero decimal string drift.
2. **Discrete Gauss Conservation & Universal Higham $\gamma_n$ Rounding Soundness (`fv_discrete_gauss_conservation_sound`, `fv_binary64_higham_defect_sound`)**: Proves constructively by induction over interior faces that anti-symmetric interior fluxes cancel identically across all cells, and proves universally (`\forall delta`) over all floating-point perturbations bounded by $\gamma_n = n / (2^{53} - n)$ that the true unrounded conservation residual satisfies the required tolerance.
3. **TPFA Conjugate Heat Transfer Baffle Reciprocity (`cht_baffle_tpfa_harmonic_sound`)**: Certifies positive harmonic thermal resistance across solid, optional TIM (`thicknessLayers`/`kappaLayers`), and fluid layers, exact solid/fluid flux reciprocity ($q_{s\to f} + q_{f\to s} = 0$), and 2nd-law Fourier dissipation ($(T_s - T_f) q_{s\to f} \ge 0$), matching `cht_wall.py` / `conjugate.py` series conduction identically ($q = 480000/163\text{ W/m}^2$).
4. **Two-Mesh Roache GCI & Ceiling Barrier (`fv_two_mesh_gci_ceiling_sound`)**: Certifies $10 h_{\mathrm{coarse}} \ge 11 h_{\mathrm{fine}}$ (`openreynolds.toolbox.verify` $r \ge 1.1$), asymptotic Richardson/Roache GCI safety bounds, and zero-float `deslopx.evidence.receipt/v1` emission.

## Local Verification

```bash
python3 -B -m unittest discover -s tests -p 'test_lean4_fv_cht_checker.py' -v
python3 -OO -B -m unittest discover -s tests -p 'test_lean4_fv_cht_checker.py'
```
