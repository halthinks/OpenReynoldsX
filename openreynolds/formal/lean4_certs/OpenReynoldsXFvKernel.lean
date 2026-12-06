/-
Copyright (c) 2026 OpenReynoldsX Contributors. MIT License.
Clean-room core-Lean-4 (`Init`-only) kernel prelude distilled from Apache-2.0
`formal-papers` (`PaperLib/NumericalAnalysis/FiniteVolume/WeakConservation.lean`,
`PaperLib/NumericalAnalysis/FiniteVolume/SystemWeakConservation.lean`,
`PaperLib/NumericalAnalysis/FiniteVolume/TPFA/MeshCalculus.lean`,
`PaperLib/NumericalAnalysis/FloatingPoint/Binary64.lean`,
`PaperLib/NumericalAnalysis/FloatingPoint/HighamGamma.lean`, and
`PaperLib/Meta/Linter/ForbidAxioms.lean`).

Zero external imports (no Mathlib, no Std/Batteries, no Lake, no network).
Zero axioms, zero `sorry`, zero `native_decide` (`Lean.ofReduceBool`).
Certifies:
  1. Finite-Volume Discrete Gauss / Divergence Conservation with constructive
     interior face anti-symmetric flux cancellation (`fv_discrete_gauss_conservation_sound`).
  2. Universal IEEE-754 `binary64` Higham `gamma_n = n / (2^53 - n)` floating-point
     rounding envelope soundness (`fv_binary64_higham_defect_sound`) over all
     admissible rounding perturbations `delta`.
  3. Two-Point Flux Approximation (TPFA) Conjugate Heat Transfer (CHT) coupled
     baffle harmonic-resistance positivity, flux reciprocity, and 2nd-law
     entropy monotonicity (`cht_baffle_tpfa_harmonic_sound`).
  4. Discrete Thermal Ceiling Barrier & Two-Mesh Roache GCI Asymptotic Safety
     (`fv_two_mesh_gci_ceiling_sound`).
-/

namespace OpenReynoldsXFvKernel

def nthInt : List Int -> Nat -> Int
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: t, j + 1 => nthInt t j

def nthNat : List Nat -> Nat -> Nat
  | [], _ => 0
  | h :: _, 0 => h
  | _ :: t, j + 1 => nthNat t j

def absInt (z : Int) : Int :=
  if 0 <= z then z else -z

def sumN : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

def powIntNat : Int -> Nat -> Int
  | _, 0 => 1
  | b, e + 1 => powIntNat b e * b

def checkAllN : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => true
  | n + 1, p => checkAllN n p && p n

/-- Net interior flux contribution exiting cell `c` across `m` interior faces.
Each interior face `f` carries flux `intFlux f` oriented from `owner f` (+1) to `neighbour f` (-1). -/
def cellIntFluxSum (m : Nat) (owner neighbour : Nat -> Nat) (intFlux : Nat -> Int) (c : Nat) : Int :=
  sumN m (fun f =>
    (if owner f = c then intFlux f else 0) +
    (if neighbour f = c then -(intFlux f) else 0))

theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> cases h <;> rfl

theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> cases h <;> rfl

theorem checkAllN_sound : ∀ (n : Nat) (p : Nat -> Bool),
    checkAllN n p = true -> ∀ i, i < n -> p i = true
  | 0, _, _, _, hi => by omega
  | n + 1, p, h, i, hi => by
    have h1 : checkAllN n p = true := bool_and_left h
    have h2 : p n = true := bool_and_right h
    by_cases heq : i = n
    · rw [heq]
      exact h2
    · exact checkAllN_sound n p h1 i (by omega)

theorem sumN_ext : ∀ (n : Nat) (f g : Nat -> Int),
    (∀ i, i < n -> f i = g i) -> sumN n f = sumN n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumN]
    rw [sumN_ext n f g (fun i hi => h i (by omega)), h n (by omega)]

theorem sumN_zero : ∀ (n : Nat) (f : Nat -> Int),
    (∀ i, i < n -> f i = 0) -> sumN n f = 0
  | 0, _, _ => rfl
  | n + 1, f, hz => by
    simp only [sumN]
    rw [sumN_zero n f (fun i hi => hz i (by omega)), hz n (by omega)]
    omega

theorem sumN_add : ∀ (n : Nat) (f g : Nat -> Int),
    sumN n (fun i => f i + g i) = sumN n f + sumN n g
  | 0, _, _ => by simp only [sumN]; omega
  | n + 1, f, g => by
    simp only [sumN]
    rw [sumN_add n f g]
    omega

theorem sumN_sub : ∀ (n : Nat) (f g : Nat -> Int),
    sumN n (fun i => f i - g i) = sumN n f - sumN n g
  | 0, _, _ => by simp only [sumN]; omega
  | n + 1, f, g => by
    simp only [sumN]
    rw [sumN_sub n f g]
    omega

theorem sumN_point_indicator : ∀ (nCells target : Nat) (val : Int),
    target < nCells ->
    sumN nCells (fun c => if target = c then val else 0) = val
  | 0, _, _, ht => by omega
  | n + 1, target, val, ht => by
    simp only [sumN]
    by_cases htn : target = n
    · have hz : sumN n (fun c => if target = c then val else 0) = 0 :=
        sumN_zero n _ (fun c hc => if_neg (by omega))
      rw [hz, if_pos htn]
      omega
    · rw [sumN_point_indicator n target val (by omega), if_neg htn]
      omega

theorem sumN_fubini : ∀ (n m : Nat) (F : Nat -> Nat -> Int),
    sumN n (fun c => sumN m (fun f => F c f)) =
    sumN m (fun f => sumN n (fun c => F c f))
  | 0, m, _ => by
    simp only [sumN]
    exact (sumN_zero m (fun _ => 0) (fun _ _ => rfl)).symm
  | n + 1, m, F => by
    simp only [sumN]
    rw [sumN_fubini n m F]
    rw [<- sumN_add m (fun f => sumN n (fun c => F c f)) (fun f => F n f)]

theorem sumN_cellIntFlux_zero (nCells nInt : Nat) (owner neighbour : Nat -> Nat) (intFlux : Nat -> Int)
    (hOwn : ∀ f, f < nInt -> owner f < nCells)
    (hNbr : ∀ f, f < nInt -> neighbour f < nCells) :
    sumN nCells (cellIntFluxSum nInt owner neighbour intFlux) = 0 := by
  simp only [cellIntFluxSum]
  rw [sumN_fubini nCells nInt (fun c f =>
    (if owner f = c then intFlux f else 0) + (if neighbour f = c then -(intFlux f) else 0))]
  refine sumN_zero nInt _ ?_
  intro f hf
  rw [sumN_add nCells
    (fun c => if owner f = c then intFlux f else 0)
    (fun c => if neighbour f = c then -(intFlux f) else 0)]
  rw [sumN_point_indicator nCells (owner f) (intFlux f) (hOwn f hf)]
  rw [sumN_point_indicator nCells (neighbour f) (-(intFlux f)) (hNbr f hf)]
  omega

theorem absInt_nonneg (z : Int) : 0 <= absInt z := by
  simp only [absInt]
  by_cases h : 0 <= z
  · rw [if_pos h]; exact h
  · rw [if_neg h]; omega

theorem le_absInt (z : Int) : z <= absInt z ∧ -z <= absInt z := by
  simp only [absInt]
  by_cases h : 0 <= z
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem absInt_le_iff {z b : Int} (h1 : z <= b) (h2 : -z <= b) : absInt z <= b := by
  simp only [absInt]
  by_cases h : 0 <= z
  · rw [if_pos h]; exact h1
  · rw [if_neg h]; exact h2

theorem absInt_le_elim {z b : Int} (h : absInt z <= b) : -b <= z ∧ z <= b := by
  simp only [absInt] at h
  by_cases hz : 0 <= z
  · rw [if_pos hz] at h; omega
  · rw [if_neg hz] at h; omega

theorem absInt_triangle (a b : Int) : absInt (a + b) <= absInt a + absInt b := by
  have ha := le_absInt a
  have hb := le_absInt b
  exact absInt_le_iff (by omega) (by omega)

theorem sumN_abs_bound : ∀ (n : Nat) (delta bound : Nat -> Int),
    (∀ i, i < n -> absInt (delta i) <= bound i) ->
    absInt (sumN n delta) <= sumN n bound
  | 0, _, _, _ => by
    simp only [sumN, absInt]
    omega
  | n + 1, delta, bound, h => by
    simp only [sumN]
    have ih := sumN_abs_bound n delta bound (fun i hi => h i (by omega))
    have hn := h n (by omega)
    have htri := absInt_triangle (sumN n delta) (delta n)
    omega

theorem int_ofNat_succ (n : Nat) : Int.ofNat (n + 1) = Int.ofNat n + 1 := by
  omega

theorem int_ofNat_mul_le_of_le {a b : Int} (hab : a <= b) :
    ∀ (m : Nat), Int.ofNat m * a <= Int.ofNat m * b
  | 0 => by
    have h0 : Int.ofNat 0 = (0 : Int) := rfl
    rw [h0, Int.zero_mul, Int.zero_mul]
    omega
  | m + 1 => by
    have ih := int_ofNat_mul_le_of_le hab m
    have ha_step : Int.ofNat (m + 1) * a = Int.ofNat m * a + a := by
      rw [int_ofNat_succ m, Int.add_mul, Int.one_mul]
    have hb_step : Int.ofNat (m + 1) * b = Int.ofNat m * b + b := by
      rw [int_ofNat_succ m, Int.add_mul, Int.one_mul]
    omega

theorem int_mul_nonneg {a b : Int} (ha : 0 <= a) (hb : 0 <= b) : 0 <= a * b := by
  cases a with
  | ofNat m =>
    have hm := int_ofNat_mul_le_of_le hb m
    rw [Int.mul_zero] at hm
    exact hm
  | negSucc _ => omega

theorem int_sq_nonneg (z : Int) : 0 <= z * z := by
  by_cases hz : 0 <= z
  · exact int_mul_nonneg hz hz
  · let w : Int := -z
    have hzw : z + w = 0 := by omega
    have h1 : (z + w) * z = 0 := by rw [hzw, Int.zero_mul]
    rw [Int.add_mul] at h1
    have h2 : w * (z + w) = 0 := by rw [hzw, Int.mul_zero]
    rw [Int.mul_add] at h2
    have hww : 0 <= w * w := int_mul_nonneg (by omega : 0 <= w) (by omega : 0 <= w)
    omega

/-!
### Certificate 1: Finite-Volume Discrete Gauss / Divergence Conservation
Proves constructively that interior face fluxes cancel identically across the mesh,
global net divergence equals total boundary flux, and global imbalance is within `tolCons`.
-/
theorem fv_discrete_gauss_conservation_sound
    (nCells nInt nBnd : Nat)
    (ownerL neighbourL : List Nat)
    (intFluxL bndFluxL cellBndSumL qSrcL : List Int)
    (tolCons : Int)
    (hCellsPos : decide (0 < nCells) = true)
    (hOwnValid : checkAllN nInt (fun f => decide (nthNat ownerL f < nCells)) = true)
    (hNbrValid : checkAllN nInt (fun f => decide (nthNat neighbourL f < nCells)) = true)
    (hBndPart : decide (sumN nCells (nthInt cellBndSumL) = sumN nBnd (nthInt bndFluxL)) = true)
    (hGlobTol : decide (absInt (sumN nBnd (nthInt bndFluxL) - sumN nCells (nthInt qSrcL)) <= tolCons) = true) :
    0 < nCells ∧
    sumN nCells (cellIntFluxSum nInt (nthNat ownerL) (nthNat neighbourL) (nthInt intFluxL)) = 0 ∧
    sumN nCells (fun c =>
      cellIntFluxSum nInt (nthNat ownerL) (nthNat neighbourL) (nthInt intFluxL) c +
      nthInt cellBndSumL c - nthInt qSrcL c) =
      sumN nBnd (nthInt bndFluxL) - sumN nCells (nthInt qSrcL) ∧
    absInt (sumN nCells (fun c =>
      cellIntFluxSum nInt (nthNat ownerL) (nthNat neighbourL) (nthInt intFluxL) c +
      nthInt cellBndSumL c - nthInt qSrcL c)) <= tolCons := by
  have hIntZero : sumN nCells (cellIntFluxSum nInt (nthNat ownerL) (nthNat neighbourL) (nthInt intFluxL)) = 0 :=
    sumN_cellIntFlux_zero nCells nInt (nthNat ownerL) (nthNat neighbourL) (nthInt intFluxL)
      (fun f hf => of_decide_eq_true (checkAllN_sound nInt _ hOwnValid f hf))
      (fun f hf => of_decide_eq_true (checkAllN_sound nInt _ hNbrValid f hf))
  have hBndEq : sumN nCells (nthInt cellBndSumL) = sumN nBnd (nthInt bndFluxL) :=
    of_decide_eq_true hBndPart
  have hGauss :
      sumN nCells (fun c =>
        cellIntFluxSum nInt (nthNat ownerL) (nthNat neighbourL) (nthInt intFluxL) c +
        nthInt cellBndSumL c - nthInt qSrcL c) =
      sumN nBnd (nthInt bndFluxL) - sumN nCells (nthInt qSrcL) := by
    rw [sumN_sub nCells
      (fun c => cellIntFluxSum nInt (nthNat ownerL) (nthNat neighbourL) (nthInt intFluxL) c + nthInt cellBndSumL c)
      (nthInt qSrcL)]
    rw [sumN_add nCells
      (cellIntFluxSum nInt (nthNat ownerL) (nthNat neighbourL) (nthInt intFluxL))
      (nthInt cellBndSumL)]
    rw [hIntZero, hBndEq]
    omega
  refine ⟨of_decide_eq_true hCellsPos, hIntZero, hGauss, ?_⟩
  rw [hGauss]
  exact of_decide_eq_true hGlobTol

/-!
### Certificate 2: Universal IEEE-754 `binary64` Higham `gamma_n` Rounding Defect Soundness
Let `twoPow53 = 9007199254740992` (`2^53`, reciprocal of `u = 2^-53` in IEEE-754 `binary64`).
Under Higham's accumulation theorem (`|fl(sum t_i) - sum t_i| <= gamma_n * sum |t_i|`,
`gamma_n = nOps / (2^53 - nOps)`), every term's scaled perturbation `delta i` satisfies
`|delta i| <= nOps * |t_i|`. This theorem proves universally over ALL perturbation vectors
`delta : Nat -> Int` satisfying that Higham bound that the true unrounded sum satisfies the
certified tolerance `tolScaled`!
-/
theorem fv_binary64_higham_defect_sound
    (nTerms nOps : Nat)
    (termsL : List Int)
    (obsResidual tolScaled : Int)
    (hTermsPos : decide (0 < nTerms) = true)
    (hHighamDenPos : decide (nOps < 9007199254740992) = true)
    (hEncl : decide (
      (9007199254740992 - Int.ofNat nOps) * absInt obsResidual +
      sumN nTerms (fun i => Int.ofNat nOps * absInt (nthInt termsL i)) <=
      (9007199254740992 - Int.ofNat nOps) * tolScaled) = true) :
    0 < nTerms ∧
    nOps < 9007199254740992 ∧
    ∀ (delta : Nat -> Int),
      (∀ i, i < nTerms -> absInt (delta i) <= Int.ofNat nOps * absInt (nthInt termsL i)) ->
      absInt ((9007199254740992 - Int.ofNat nOps) * obsResidual + sumN nTerms delta) <=
        (9007199254740992 - Int.ofNat nOps) * tolScaled := by
  refine ⟨of_decide_eq_true hTermsPos, of_decide_eq_true hHighamDenPos, ?_⟩
  intro delta hDelta
  have hOpsLt : nOps < 9007199254740992 := of_decide_eq_true hHighamDenPos
  have hBudget :
      (9007199254740992 - Int.ofNat nOps) * absInt obsResidual +
      sumN nTerms (fun i => Int.ofNat nOps * absInt (nthInt termsL i)) <=
      (9007199254740992 - Int.ofNat nOps) * tolScaled :=
    of_decide_eq_true hEncl
  have hSumDelta :
      absInt (sumN nTerms delta) <=
      sumN nTerms (fun i => Int.ofNat nOps * absInt (nthInt termsL i)) :=
    sumN_abs_bound nTerms delta (fun i => Int.ofNat nOps * absInt (nthInt termsL i)) hDelta
  have hTri := absInt_triangle ((9007199254740992 - Int.ofNat nOps) * obsResidual) (sumN nTerms delta)
  have hScaledAbs :
      absInt ((9007199254740992 - Int.ofNat nOps) * obsResidual) <=
      (9007199254740992 - Int.ofNat nOps) * absInt obsResidual := by
    have hObs := le_absInt obsResidual
    have hPos : 0 <= 9007199254740992 - Int.ofNat nOps := by omega
    cases hDiff : (9007199254740992 - Int.ofNat nOps) with
    | ofNat m =>
      have hm1 := int_ofNat_mul_le_of_le hObs.1 m
      have hm2 := int_ofNat_mul_le_of_le hObs.2 m
      have hneg : -(Int.ofNat m * obsResidual) = Int.ofNat m * (-obsResidual) := by
        have hz : Int.ofNat m * (obsResidual + (-obsResidual)) = 0 := by
          have hs : obsResidual + (-obsResidual) = 0 := by omega
          rw [hs, Int.mul_zero]
        rw [Int.mul_add] at hz
        omega
      exact absInt_le_iff hm1 (by rw [hneg]; exact hm2)
    | negSucc _ => omega
  omega

/-!
### Certificate 3: TPFA Conjugate Heat Transfer (CHT) Coupled Baffle Harmonic Reciprocity
Certifies for `nBaffles` solid-TIM-fluid interfaces:
  - strictly positive cleared harmonic thermal resistance `rHarmL k > 0`
  - exact flux reciprocity `qSolidToFluidL k + qFluidToSolidL k = 0`
  - exact cleared TPFA constitutive law `rHarmL k * qSolidToFluidL k = gNumL k * (tSolidL k - tFluidL k)`
  - non-negative 2nd-law Fourier entropy production `(tSolidL k - tFluidL k) * qSolidToFluidL k >= 0`
-/
theorem cht_baffle_tpfa_harmonic_sound
    (nBaffles : Nat)
    (rHarmL gNumL tSolidL tFluidL qSolidToFluidL qFluidToSolidL : List Int)
    (hBafPos : decide (0 < nBaffles) = true)
    (hResPos : checkAllN nBaffles (fun k => decide (0 < nthInt rHarmL k ∧ 0 < nthInt gNumL k)) = true)
    (hRecip : checkAllN nBaffles (fun k =>
      decide (nthInt qSolidToFluidL k + nthInt qFluidToSolidL k = 0)) = true)
    (hFourier : checkAllN nBaffles (fun k =>
      decide (nthInt rHarmL k * nthInt qSolidToFluidL k =
        nthInt gNumL k * (nthInt tSolidL k - nthInt tFluidL k))) = true)
    (hFourierSign : checkAllN nBaffles (fun k =>
      decide (0 <= (nthInt tSolidL k - nthInt tFluidL k) * nthInt qSolidToFluidL k)) = true) :
    0 < nBaffles ∧
    (∀ k, k < nBaffles ->
      0 < nthInt rHarmL k ∧
      0 < nthInt gNumL k ∧
      nthInt qSolidToFluidL k + nthInt qFluidToSolidL k = 0 ∧
      nthInt rHarmL k * nthInt qSolidToFluidL k =
        nthInt gNumL k * (nthInt tSolidL k - nthInt tFluidL k) ∧
      0 <= (nthInt tSolidL k - nthInt tFluidL k) * nthInt qSolidToFluidL k) ∧
    sumN nBaffles (fun k => nthInt qSolidToFluidL k + nthInt qFluidToSolidL k) = 0 := by
  refine ⟨of_decide_eq_true hBafPos, ?_, ?_⟩
  · intro k hk
    have hr := of_decide_eq_true (checkAllN_sound nBaffles _ hResPos k hk)
    have hrec := of_decide_eq_true (checkAllN_sound nBaffles _ hRecip k hk)
    have hf := of_decide_eq_true (checkAllN_sound nBaffles _ hFourier k hk)
    have hs := of_decide_eq_true (checkAllN_sound nBaffles _ hFourierSign k hk)
    exact ⟨hr.1, hr.2, hrec, hf, hs⟩
  · exact sumN_zero nBaffles _ (fun k hk =>
      of_decide_eq_true (checkAllN_sound nBaffles _ hRecip k hk))

/-!
### Certificate 4: Two-Mesh Roache GCI Discretization & Thermal/Pressure Ceiling Barrier
Certifies:
  - strict OpenReynoldsX two-mesh grid refinement ratio `10 * hCoarse >= 11 * hFine` (`h_c / h_f >= 1.1`)
  - exact GCI spread `|uFine - uCoarse|` and Richardson safety-factor ceiling
    `(rPow - 1) * uFine + fsNum * |uFine - uCoarse| <= (rPow - 1) * uMax`
  - per-region discrete maximum thermal/pressure barrier `obsValL k <= maxValL k`
-/
theorem fv_two_mesh_gci_ceiling_sound
    (nMonitors : Nat)
    (hFine hCoarse rPow fsNum fsDen uFine uCoarse uMax : Int)
    (obsValL maxValL : List Int)
    (hMonPos : decide (0 < nMonitors) = true)
    (hMeshRatio : decide (0 < hFine ∧ 11 * hFine <= 10 * hCoarse) = true)
    (hRichDen : decide (1 < rPow ∧ 0 < fsNum ∧ 0 < fsDen) = true)
    (hGciBound : decide (
      fsDen * (rPow - 1) * uFine + fsNum * absInt (uFine - uCoarse) <=
      fsDen * (rPow - 1) * uMax) = true)
    (hCeilings : checkAllN nMonitors (fun k =>
      decide (nthInt obsValL k <= nthInt maxValL k)) = true) :
    0 < nMonitors ∧
    (0 < hFine ∧ 11 * hFine <= 10 * hCoarse) ∧
    (fsDen * (rPow - 1) * uFine + fsNum * absInt (uFine - uCoarse) <=
      fsDen * (rPow - 1) * uMax) ∧
    (∀ k, k < nMonitors -> 0 <= nthInt maxValL k - nthInt obsValL k) := by
  refine ⟨of_decide_eq_true hMonPos, of_decide_eq_true hMeshRatio, of_decide_eq_true hGciBound, ?_⟩
  intro k hk
  have hle : nthInt obsValL k <= nthInt maxValL k :=
    of_decide_eq_true (checkAllN_sound nMonitors _ hCeilings k hk)
  omega

end OpenReynoldsXFvKernel
