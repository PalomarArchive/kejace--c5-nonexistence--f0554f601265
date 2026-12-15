/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapN12Loc
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapComponents
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapN12Chain
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# N12 diagonal image prime, height 2, and 7-coordinate Sigma01 restriction from VAN(12)

Given `VAN(12)` (`deltaMap 1 (hatA Q 1) = 0 ∧ deltaMap 1 (hatB Q 1) = 0`) and a layered point `x`
with `eval x (allDegA Q) ≠ 0`, `normC Q x 0 ≠ 0`, `normG Q x 1 ≠ 0`, this module constructs:
1. The generic upper-face-1 rational map `psi1Delta Q : MvPolynomial (Fin 15) K →ₐ[K] Delta12Frac K`
   on the 19-coordinate symmetric locus `Δ₁₂` and its prime kernel `n12DiagPrime Q`.
2. `n12DiagPrime_height_eq_two` (Step 3): `n12DiagPrime Q` contains the coprime pair `(A15, B15)`
   (giving height `≥ 2`), and its `13 × 13` lower-triangular Jacobian minor along
   `(11 direct coords, z₃, z₂)` has nonzero determinant `fracDeriv 1 (z₃) * fracDeriv 15 (z₂) ≠ 0`
   (giving height `≤ 2`).
3. `n12_sigma01_restriction_of_van12` (Steps 2 & 6): the `14 × 14` lower-triangular Jacobian minors
   force `fracDeriv col (z₀) = 0` for all four non-direct variables `col ∈ {0, 3, 4, 11}` of lower
   face 0, yielding `R S : MvPolynomial (Fin 7) K` with:
   - the 7-coordinate `Sigma01` cross identity
     `rename (sigmaProject 0) (-B15) * rename n12ReducedIndex S = rename n12ReducedIndex R * rename (sigmaProject 0) A15`,
   - reduced-denominator regularity `eval (s₀ ∘ n12ReducedIndex) S ≠ 0`, and
   - graph membership `X 11 * rename n12UpperRead S - rename n12UpperRead R ∈ n12DiagPrime Q`.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1Branch2 IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal UnitLinks
open Function hiding eval
variable {K : Type*} [Field K]

/-! ### 19-Variable Coordinate Ring of `Δ₁₂` -/

abbrev Delta12Ring (K : Type*) [Field K] := MvPolynomial (Fin 19) K
abbrev Delta12Frac (K : Type*) [Field K] := FractionRing (Delta12Ring K)

/-- The 19-variable coordinate projection of `InitRing K` onto `Δ₁₂`. -/
def delta12InitHom : InitRing K →ₐ[K] Delta12Ring K :=
  rename fun M : InitialVertex 4 ↦ delta19Index 0 ((v5InitIdx M.val).getD 0)

/-- `delta12InitHom` factors through `deltaMap 1`. -/
theorem delta12InitHom_comp_deltaMap :
    (delta12InitHom (K := K)).comp (deltaMap 1) = delta12InitHom := by
  apply MvPolynomial.algHom_ext
  intro M
  simp only [AlgHom.comp_apply, deltaMap, delta12InitHom, rename_X]
  exact congrArg (X : Fin 19 → Delta12Ring K) (geoDirectionIndex_delta 0 M)

/-- The layered point restricted to the 19 `Δ₁₂` orbit coordinates. -/
def baseDelta12 (x : Fin 4 → K) : Fin 19 → K :=
  fun j ↦ baseInit x (initialColumn (delta19Rep 0 j))

theorem weight_delta19Rep_index : ∀ col : Fin 26,
    weight (v5Init (delta19Rep 0 (delta19Index 0 col))) = weight (v5Init col) := by decide

/-- Evaluating `delta12InitHom P` at `baseDelta12 x` equals evaluating `P` at `baseInit x`. -/
theorem eval_baseDelta12_delta12InitHom (x : Fin 4 → K) (P : InitRing K) :
    eval (baseDelta12 x) (delta12InitHom P) = eval (baseInit x) P := by
  rw [delta12InitHom, eval_rename]
  apply congrArg (fun y : InitialData 4 K ↦ eval y P)
  funext M
  have hM : ∃ col : Fin 26, initialColumn col = M := by
    have hh : ∀ M : InitialVertex 4, ∃ col : Fin 26, initialColumn col = M := by decide
    exact hh M
  obtain ⟨col, rfl⟩ := hM
  simp [comp_apply, baseDelta12, baseInit, layB, w3PerturbInit, initialColumn,
    v5InitIdx_v5Init, weight_delta19Rep_index]

/-- The 15 low-slot coordinates of lower face `m` on `Δ₁₂`. -/
def lowDelta12Col (m : Fin 5) (r : Fin 15) : Fin 19 :=
  delta19Index 0 ((v5InitIdx (Fin.insertNth m false (v4Low r))).getD 0)

/-- Raw 15-variable upper/lower slope polynomial `A15`. -/
def n12A15 (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 15) K :=
  regPsi (0 : Vertex 4 → K) (pderiv top4V Q)

/-- Raw 15-variable upper/lower constant polynomial `B15`. -/
def n12B15 (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 15) K :=
  regPsi (0 : Vertex 4 → K) (killVarBT top4V Q)

private theorem weight_insertNth_false_top4V :
    ∀ m : Fin 5, weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by decide

private theorem weight_insertNth_false_v4Low :
    ∀ (m : Fin 5) (r : Fin 15), weight (Fin.insertNth m false (v4Low r) : Vertex 5) < 4 := by decide

/-- Pulling back `lowerA4 m` to `Delta12Ring K` equals renaming `n12A15 Q` along `lowDelta12Col m`. -/
theorem delta12InitHom_lowerA4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 5) :
    delta12InitHom (lowerA4 (polyFn Q) m) = rename (lowDelta12Col m) (n12A15 Q) := by
  rw [lowerA4_eq_aeval hMA]
  change delta12InitHom (eval₂ C _ _) = _
  rw [algHom_eval₂_C]
  have hreg : rename (lowDelta12Col m) (n12A15 Q) =
      (aeval (R := K)) (fun v : Vertex 4 ↦
        (v4LowIdx v).elim (0 : Delta12Ring K) (fun r ↦ X (lowDelta12Col m r))) (pderiv top4V Q) := by
    rw [n12A15, ← AlgHom.comp_apply, regPsi, comp_aeval]
    apply congrArg (fun f ↦ (aeval (R := K)) f (pderiv top4V Q))
    funext v
    simp only [Pi.zero_apply, map_zero, add_zero, regG15]
    cases v4LowIdx v <;> simp
  rw [hreg]
  change (aeval (R := K)) _ (pderiv top4V Q) = _
  apply congrArg (fun f ↦ (aeval (R := K)) f (pderiv top4V Q))
  funext v
  rw [lowerVec4_zero_code]
  cases hv : v4LowIdx v with
  | none =>
    have htop : v = top4V := by
      by_contra hne
      obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hne
      simp [v4LowIdx_v4Low] at hv
    subst htop
    have hnone : v5InitIdx (Fin.insertNth m false top4V) = none :=
      v5InitIdx_of_wt_ge4 _ (by rw [weight_insertNth_false_top4V])
    simp [hnone]
  | some r =>
    have hvr : v = v4Low r := by
      by_cases htop : v = top4V
      · subst htop; simp [v4LowIdx_top4V] at hv
      · obtain ⟨r', rfl⟩ := v4Low_of_ne_top v htop
        rw [v4LowIdx_v4Low] at hv
        exact congrArg v4Low (Option.some.inj hv)
    subst hvr
    obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ (weight_insertNth_false_v4Low m r)
    have hi : v5InitIdx (Fin.insertNth m false (v4Low r)) = some col := by
      rw [← hcol, v5InitIdx_v5Init]
    simp [hi, delta12InitHom, initialColumn, lowDelta12Col, v5InitIdx_v5Init]

/-- Pulling back `lowerB4 m` to `Delta12Ring K` equals renaming `n12B15 Q` along `lowDelta12Col m`. -/
theorem delta12InitHom_lowerB4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 5) :
    delta12InitHom (lowerB4 (polyFn Q) m) = rename (lowDelta12Col m) (n12B15 Q) := by
  rw [lowerB4_eq_aeval hMA]
  change delta12InitHom (eval₂ C _ _) = _
  rw [algHom_eval₂_C]
  have hreg : rename (lowDelta12Col m) (n12B15 Q) =
      (aeval (R := K)) (fun v : Vertex 4 ↦
        (v4LowIdx v).elim (0 : Delta12Ring K) (fun r ↦ X (lowDelta12Col m r))) (killVarBT top4V Q) := by
    rw [n12B15, ← AlgHom.comp_apply, regPsi, comp_aeval]
    apply congrArg (fun f ↦ (aeval (R := K)) f (killVarBT top4V Q))
    funext v
    simp only [Pi.zero_apply, map_zero, add_zero, regG15]
    cases v4LowIdx v <;> simp
  rw [hreg]
  change (aeval (R := K)) _ (killVarBT top4V Q) = _
  apply congrArg (fun f ↦ (aeval (R := K)) f (killVarBT top4V Q))
  funext v
  rw [lowerVec4_zero_code]
  cases hv : v4LowIdx v with
  | none =>
    have htop : v = top4V := by
      by_contra hne
      obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hne
      simp [v4LowIdx_v4Low] at hv
    subst htop
    have hnone : v5InitIdx (Fin.insertNth m false top4V) = none :=
      v5InitIdx_of_wt_ge4 _ (by rw [weight_insertNth_false_top4V])
    simp [hnone]
  | some r =>
    have hvr : v = v4Low r := by
      by_cases htop : v = top4V
      · subst htop; simp [v4LowIdx_top4V] at hv
      · obtain ⟨r', rfl⟩ := v4Low_of_ne_top v htop
        rw [v4LowIdx_v4Low] at hv
        exact congrArg v4Low (Option.some.inj hv)
    subst hvr
    obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ (weight_insertNth_false_v4Low m r)
    have hi : v5InitIdx (Fin.insertNth m false (v4Low r)) = some col := by
      rw [← hcol, v5InitIdx_v5Init]
    simp [hi, delta12InitHom, initialColumn, lowDelta12Col, v5InitIdx_v5Init]

/-- Every lower slope is nonzero on `Δ₁₂` when `eval x (allDegA Q) ≠ 0`. -/
theorem delta12InitHom_lowerA4_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (m : Fin 5) :
    delta12InitHom (lowerA4 (polyFn Q) m) ≠ 0 := by
  intro hz
  have he := congrArg (eval (baseDelta12 x)) hz
  rw [eval_baseDelta12_delta12InitHom, eval_lowerA4_derivative hMA,
    (eval_layB_A_B hMA x m).1, map_zero] at he
  exact hA he

/-! ### Upper Face 1 Rational Map on `Δ₁₂` and Diagonal Image Prime `n12DiagPrime` -/

/-- The 11 direct `Δ₁₂` variables of upper face 1 (and equivalently upper face 2). -/
def n12Delta12Direct : Fin 11 → Fin 19 :=
  fun r ↦ delta19Index 0 (n12DirectColumn r)

/-- The 15 rational coordinates of upper face 1 on `Δ₁₂`. -/
def psi1DeltaCoord (Q : MvPolynomial (Vertex 4) K) (r : Fin 15) : Delta12Frac K :=
  if hr : r.val < 11 then
    algebraMap (Delta12Ring K) (Delta12Frac K) (X (n12Delta12Direct ⟨r.val, hr⟩))
  else
    let q : Fin 4 := ⟨r.val - 11, by omega⟩
    algebraMap (Delta12Ring K) (Delta12Frac K) (-delta12InitHom (lowerB4 (polyFn Q) (n12Companion q))) /
      algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (lowerA4 (polyFn Q) (n12Companion q)))

/-- Upper face 1 rational pullback `K[X_0..X_14] →ₐ[K] Frac(K[Δ₁₂])`. -/
def psi1Delta (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 15) K →ₐ[K] Delta12Frac K :=
  aeval (psi1DeltaCoord Q)

/-- The diagonal image prime `P_diag = ker(psi1Delta Q)`. -/
def n12DiagPrime (Q : MvPolynomial (Vertex 4) K) : Ideal (MvPolynomial (Fin 15) K) :=
  RingHom.ker (psi1Delta Q).toRingHom

instance (Q : MvPolynomial (Vertex 4) K) : (n12DiagPrime Q).IsPrime :=
  RingHom.ker_isPrime (psi1Delta Q).toRingHom

/-- The `InitRing K →ₐ[K] Delta12Frac K` embedding of `Δ₁₂`. -/
def delta12FracHom : InitRing K →ₐ[K] Delta12Frac K :=
  (IsScalarTower.toAlgHom K (Delta12Ring K) (Delta12Frac K)).comp delta12InitHom

/-- Clearing identity for upper face 1 inside `Delta12Frac K`. -/
theorem delta12FracHom_upper_clearing [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) :
    delta12FracHom (hatA Q 1) =
        (∏ m ∈ Finset.univ.erase (1 : Fin 5), delta12FracHom (lowerA4 (polyFn Q) m)) *
          psi1Delta Q (n12A15 Q) ∧
      delta12FracHom (hatB Q 1) =
        (∏ m ∈ Finset.univ.erase (1 : Fin 5), delta12FracHom (lowerA4 (polyFn Q) m)) *
          psi1Delta Q (n12B15 Q) := by
  let w : (Fin 15 ⊕ Fin 11) → Delta12Frac K :=
    Sum.elim (psi1DeltaCoord Q) (fun r ↦ delta12FracHom (X (initialColumn (chartColumn 1 (.inr (.inr r))))))
  let u : Fin 4 → Delta12Frac K :=
    fun q ↦ delta12FracHom (X (initialColumn (chartColumn 1 (.inr (.inl q)))))
  have hfill : (aeval (R := K)) (chartFill 1 w u) = delta12FracHom (K := K) := by
    ext M
    have hM : ∃ col : Fin 26, initialColumn col = M := by
      have hh : ∀ M : InitialVertex 4, ∃ col : Fin 26, initialColumn col = M := by decide
      exact hh M
    obtain ⟨col, rfl⟩ := hM
    simp only [aeval_X, chartFill, chartInputIndex_initialColumn, delta12FracHom,
      AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', delta12InitHom, rename_X]
    rcases hi : chartIndex 1 col with r | (q | r)
    · have hcol : col = chartColumn 1 (.inl r) := by
        rw [← chartColumn_index 1 col, hi]
      have hdir : chartColumn 1 (.inl r) = n12DirectColumn r := by fin_cases r <;> rfl
      have hlt : (⟨r.val, by omega⟩ : Fin 15).val < 11 := r.isLt
      simp only [chartFillValue, w, Sum.elim_inl, psi1DeltaCoord, hlt, ↓reduceDIte,
        n12Delta12Direct]
      congr 2
      rw [hcol, hdir]
      simp [initialColumn, v5InitIdx_v5Init]
    · have hcol : col = chartColumn 1 (.inr (.inl q)) := by
        rw [← chartColumn_index 1 col, hi]
      simp [chartFillValue, u, hcol, delta12FracHom, delta12InitHom]
    · have hcol : col = chartColumn 1 (.inr (.inr r)) := by
        rw [← chartColumn_index 1 col, hi]
      simp [chartFillValue, w, hcol, delta12FracHom, delta12InitHom]
  have heq (q : Fin 4) :
      (aeval (R := K)) (chartFill 1 w u) (lowerA4 (polyFn Q) ((1 : Fin 5).succAbove q)) *
          w (.inl ⟨q.val + 11, by omega⟩) +
        (aeval (R := K)) (chartFill 1 w u) (lowerB4 (polyFn Q) ((1 : Fin 5).succAbove q)) = 0 := by
    rw [hfill]
    have hf : (1 : Fin 5).succAbove q = n12Companion q := by fin_cases q <;> rfl
    rw [hf]
    have hlt : ¬ (q.val + 11 < 11) := by omega
    have hsub : (⟨q.val + 11 - 11, by omega⟩ : Fin 4) = q := Fin.ext (show q.val + 11 - 11 = q.val by omega)
    have hne : algebraMap (Delta12Ring K) (Delta12Frac K)
        (delta12InitHom (lowerA4 (polyFn Q) (n12Companion q))) ≠ 0 := by
      intro hz
      exact delta12InitHom_lowerA4_ne_zero hMA hA (n12Companion q)
        (IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa using hz))
    simp only [w, Sum.elim_inl, psi1DeltaCoord, hlt, ↓reduceDIte, hsub, delta12FracHom,
      AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', map_neg]
    field_simp [hne]
    ring
  have hscale := chartFill_upper_scaled 1 w u heq
  have hraw (P : MvPolynomial (Vertex 4) K) :
      (aeval (R := K)) (chartRawProfile w) P = psi1Delta Q (regPsi (0 : Vertex 4 → K) P) := by
    rw [psi1Delta, ← AlgHom.comp_apply, regPsi, comp_aeval]
    apply congrArg (fun f ↦ (aeval (R := K)) f P)
    funext v
    simp only [Pi.zero_apply, map_zero, add_zero, chartRawProfile, regG15]
    cases v4LowIdx v <;> simp [w]
  obtain ⟨hcA, hcB⟩ := regular_upper_clearing hMA ((aeval (R := K)) (chartFill 1 w u)) 1
    (chartRawProfile w) (by simp [chartRawProfile, v4LowIdx_top4V]) hscale
  rw [hfill, hraw] at hcA hcB
  exact ⟨hcA, hcB⟩

/-- Under `VAN(12)`, both `n12A15 Q` and `n12B15 Q` lie in `n12DiagPrime Q`. -/
theorem n12A15_n12B15_mem_diagPrime [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (hvanA : deltaMap 1 (hatA Q 1) = 0) (hvanB : deltaMap 1 (hatB Q 1) = 0) :
    n12A15 Q ∈ n12DiagPrime Q ∧ n12B15 Q ∈ n12DiagPrime Q := by
  obtain ⟨hcA, hcB⟩ := delta12FracHom_upper_clearing hMA hA
  have hprod : (∏ m ∈ Finset.univ.erase (1 : Fin 5),
      delta12FracHom (lowerA4 (polyFn Q) m)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro m _ hz
    exact delta12InitHom_lowerA4_ne_zero hMA hA m
      (IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa [delta12FracHom] using hz))
  have h0A : delta12FracHom (hatA Q 1) = 0 := by
    change algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (hatA Q 1)) = 0
    rw [← AlgHom.congr_fun delta12InitHom_comp_deltaMap (hatA Q 1), AlgHom.comp_apply,
      hvanA, map_zero, map_zero]
  have h0B : delta12FracHom (hatB Q 1) = 0 := by
    change algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (hatB Q 1)) = 0
    rw [← AlgHom.congr_fun delta12InitHom_comp_deltaMap (hatB Q 1), AlgHom.comp_apply,
      hvanB, map_zero, map_zero]
  rw [h0A] at hcA
  rw [h0B] at hcB
  exact ⟨(mul_eq_zero.mp hcA.symm).resolve_left hprod,
    (mul_eq_zero.mp hcB.symm).resolve_left hprod⟩

/-! ### Exact `fracDeriv` Computations on `Δ₁₂` -/

/-- If `t` does not appear in `lowDelta12Col (n12Companion q)`, then `fracDeriv t` kills lag `q`. -/
theorem fracDeriv_psi1Lag_eq_zero_of_notMem [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (q : Fin 4) (t : Fin 19) (ht : ∀ r : Fin 15, lowDelta12Col (n12Companion q) r ≠ t) :
    fracDeriv t (psi1DeltaCoord Q ⟨q.val + 11, by omega⟩) = 0 := by
  have hlt : ¬ (q.val + 11 < 11) := by omega
  have hsub : (⟨q.val + 11 - 11, by omega⟩ : Fin 4) = q :=
    Fin.ext (show q.val + 11 - 11 = q.val by omega)
  simp only [psi1DeltaCoord, hlt, ↓reduceDIte, hsub]
  rw [fracDeriv_div t _ _ (delta12InitHom_lowerA4_ne_zero hMA hA (n12Companion q))]
  rw [delta12InitHom_lowerA4 hMA, delta12InitHom_lowerB4 hMA, map_neg,
    pderiv_rename_sum, pderiv_rename_sum]
  have hsum (P : MvPolynomial (Fin 15) K) :
      (∑ i : Fin 15, if lowDelta12Col (n12Companion q) i = t then
        rename (lowDelta12Col (n12Companion q)) (pderiv i P) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [ht i]
  rw [hsum, hsum]
  simp

/-- Evaluating a `regPsi 0` polynomial at `lower4 (baseInit x) m ∘ v4Low` equals evaluating
the original `Vertex 4` polynomial at `lower4 (baseInit x) m` when `degreeOf top4V = 0`. -/
theorem eval_regPsi_lower4 (P : MvPolynomial (Vertex 4) K)
    (hd : P.degreeOf top4V = 0) (y : InitialData 4 K) (m : Fin 5) :
    eval (fun r : Fin 15 ↦ lower4 y m (v4Low r)) (regPsi (0 : Vertex 4 → K) P) =
      eval (lower4 y m) P := by
  have h1 : eval (fun r : Fin 15 ↦ lower4 y m (v4Low r)) (regPsi (0 : Vertex 4 → K) P) =
      eval (fun v : Vertex 4 ↦ (v4LowIdx v).elim 0 (fun r ↦ lower4 y m (v4Low r))) P := by
    rw [regPsi, RegCascade.eval_aeval_rc]
    apply congrArg (fun f ↦ eval f P)
    funext v
    simp only [Pi.zero_apply, map_zero, add_zero, regG15]
    cases v4LowIdx v <;> simp
  rw [h1]
  have he := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd
    (f := fun v : Vertex 4 ↦ (v4LowIdx v).elim 0 (fun r ↦ lower4 y m (v4Low r)))
    (g := lower4 y m) (fun v hv ↦ by
      obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      simp [v4LowIdx_v4Low])
  simpa only [eval₂_id] using he

/-- `pderiv r (regPsi 0 P) = regPsi 0 (pderiv (v4Low r) P)` when `degreeOf top4V P = 0`. -/
theorem pderiv_regPsi_zero (P : MvPolynomial (Vertex 4) K) (r : Fin 15) :
    pderiv r (regPsi (0 : Vertex 4 → K) P) = regPsi (0 : Vertex 4 → K) (pderiv (v4Low r) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [regPsi]
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X P v ih =>
    simp only [map_mul, pderiv_mul, ih]
    have hX : pderiv r (regPsi (0 : Vertex 4 → K) (X v)) =
        regPsi (0 : Vertex 4 → K) (pderiv (v4Low r) (X v)) := by
      simp only [regPsi, aeval_X, Pi.zero_apply, map_zero, add_zero, regG15, pderiv_X]
      by_cases hv : v = v4Low r
      · subst hv
        simp [v4LowIdx_v4Low]
      · cases hvi : v4LowIdx v with
        | none =>
          simp [hv]
        | some r' =>
          have hne : r' ≠ r := by
            intro heq; subst heq
            apply hv
            by_cases ht : v = top4V
            · subst ht; simp [v4LowIdx_top4V] at hvi
            · obtain ⟨r'', rfl⟩ := v4Low_of_ne_top v ht
              rw [v4LowIdx_v4Low] at hvi
              exact congrArg v4Low (Option.some.inj hvi)
          simp [hv, hne]
    rw [hX]
    simp only [map_add, map_mul]

/-- `baseDelta12 x ∘ lowDelta12Col m = lower4 (baseInit x) m ∘ v4Low`. -/
theorem baseDelta12_comp_lowDelta12Col (x : Fin 4 → K) (m : Fin 5) :
    baseDelta12 x ∘ lowDelta12Col m = fun r : Fin 15 ↦ lower4 (baseInit x) m (v4Low r) := by
  funext r
  have hw : weight (Fin.insertNth m false (v4Low r) : Vertex 5) < 4 := by
    revert m r; decide
  obtain ⟨col, hcol⟩ := v5Init_of_wt_lt4 _ hw
  have hi : v5InitIdx (Fin.insertNth m false (v4Low r)) = some col := by
    rw [← hcol, v5InitIdx_v5Init]
  simp only [comp_apply, baseDelta12, lowDelta12Col, hi, Option.getD_some,
    lower4, ext0, hw, ↓reduceDIte, baseInit, layB, w3PerturbInit, initialColumn]
  simp [weight_delta19Rep_index col, hcol]

/-- `rationalNormal (-n12B15 Q) (n12A15 Q) (baseDelta12 x ∘ lowDelta12Col m) r = lowGrad Q (baseInit x) m r`. -/
theorem rationalNormal_lower_eq_lowGrad {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (m : Fin 5) (r : Fin 15) :
    rationalNormal (-n12B15 Q) (n12A15 Q) (baseDelta12 x ∘ lowDelta12Col m) r =
      lowGrad Q (baseInit x) m r := by
  rw [baseDelta12_comp_lowDelta12Col]
  have hdA := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hdB := degreeOf_killVarBT_self top4V Q
  have hdAp : (pderiv (v4Low r) (pderiv top4V Q)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt (v4Low r) top4V _).trans hdA.le)
  have hdBp : (pderiv (v4Low r) (killVarBT top4V Q)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt (v4Low r) top4V _).trans hdB.le)
  simp only [rationalNormal, lowGrad, n12A15, n12B15, map_neg, pderiv_regPsi_zero,
    eval_regPsi_lower4 _ hdA, eval_regPsi_lower4 _ hdB,
    eval_regPsi_lower4 _ hdAp, eval_regPsi_lower4 _ hdBp]
  ring

/-- If `t` appears uniquely at slot `s` in `lowDelta12Col (n12Companion q)` and
`lowGrad Q (baseInit x) (n12Companion q) s ≠ 0`, then `fracDeriv t` of lag `q` is nonzero. -/
theorem fracDeriv_psi1Lag_ne_zero_of_unique [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (q : Fin 4) (t : Fin 19) (s : Fin 15)
    (huniq : ∀ r : Fin 15, lowDelta12Col (n12Companion q) r = t ↔ r = s)
    (hgrad : lowGrad Q (baseInit x) (n12Companion q) s ≠ 0) :
    fracDeriv t (psi1DeltaCoord Q ⟨q.val + 11, by omega⟩) ≠ 0 := by
  have hlt : ¬ (q.val + 11 < 11) := by omega
  have hsub : (⟨q.val + 11 - 11, by omega⟩ : Fin 4) = q :=
    Fin.ext (show q.val + 11 - 11 = q.val by omega)
  simp only [psi1DeltaCoord, hlt, ↓reduceDIte, hsub]
  rw [fracDeriv_div t _ _ (delta12InitHom_lowerA4_ne_zero hMA hA (n12Companion q))]
  have hden0 : algebraMap (Delta12Ring K) (Delta12Frac K)
      (delta12InitHom (lowerA4 (polyFn Q) (n12Companion q))) ≠ 0 := by
    intro hz
    exact delta12InitHom_lowerA4_ne_zero hMA hA (n12Companion q)
      (IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa using hz))
  apply div_ne_zero _ (pow_ne_zero 2 hden0)
  intro hnum
  have hpoly : pderiv t (-delta12InitHom (lowerB4 (polyFn Q) (n12Companion q))) *
      delta12InitHom (lowerA4 (polyFn Q) (n12Companion q)) -
      (-delta12InitHom (lowerB4 (polyFn Q) (n12Companion q))) *
        pderiv t (delta12InitHom (lowerA4 (polyFn Q) (n12Companion q))) = 0 :=
    IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa using hnum)
  rw [delta12InitHom_lowerA4 hMA, delta12InitHom_lowerB4 hMA, ← map_neg,
    pderiv_rename_sum, pderiv_rename_sum] at hpoly
  have hsum (P : MvPolynomial (Fin 15) K) :
      (∑ i : Fin 15, if lowDelta12Col (n12Companion q) i = t then
        rename (lowDelta12Col (n12Companion q)) (pderiv i P) else 0) =
        rename (lowDelta12Col (n12Companion q)) (pderiv s P) := by
    rw [Finset.sum_eq_single s]
    · simp [(huniq s).mpr rfl]
    · intro i _ his
      simp [show lowDelta12Col (n12Companion q) i ≠ t from fun hi ↦ his ((huniq i).mp hi)]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [hsum, hsum] at hpoly
  have hev := congrArg (eval (baseDelta12 x)) hpoly
  simp only [map_sub, map_mul, eval_rename, map_zero] at hev
  have hAev : eval (baseDelta12 x ∘ lowDelta12Col (n12Companion q)) (n12A15 Q) =
      eval x (allDegA Q) := by
    rw [baseDelta12_comp_lowDelta12Col, n12A15,
      eval_regPsi_lower4 _ (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)),
      (eval_layB_A_B hMA x (n12Companion q)).1]
  have hrat := rationalNormal_lower_eq_lowGrad hMA x (n12Companion q) s
  apply hgrad
  rw [← hrat, rationalNormal, hAev]
  have hnum0 : eval (baseDelta12 x ∘ lowDelta12Col (n12Companion q)) (n12A15 Q) *
        eval (baseDelta12 x ∘ lowDelta12Col (n12Companion q)) (pderiv s (-n12B15 Q)) -
      eval (baseDelta12 x ∘ lowDelta12Col (n12Companion q)) (-n12B15 Q) *
        eval (baseDelta12 x ∘ lowDelta12Col (n12Companion q)) (pderiv s (n12A15 Q)) = 0 := by
    linear_combination hev
  rw [hAev] at hnum0
  rw [hnum0, zero_div]

/-! ### Step 3 (`height = 2`) and Steps 2 & 6 (7-Coordinate `Sigma01` Restriction) -/

/-- The 13 independent target coordinates `(11 direct, z₂=lag 13, z₁=lag 12)`. -/
def n12Indep13Rows : Fin 13 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 12]

/-- The 13 matching `Δ₁₂` columns `(11 direct, col 1 = y₀, col 15 = y₀₃₄)`. -/
def n12Indep13Cols : Fin 13 → Fin 19 := ![2, 5, 8, 9, 10, 18, 17, 16, 14, 13, 12, 1, 15]

/-- The 14 dependent target coordinates `(11 direct, z₀=lag 11, z₂=lag 13, z₁=lag 12)`. -/
def n12Dep14Rows : Fin 14 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 12]

/-- The 14 `Δ₁₂` columns parametrized by `col ∈ {0, 3, 4, 11}` for lower face 0. -/
def n12Dep14Cols (col : Fin 19) : Fin 14 → Fin 19 :=
  ![2, 5, 8, 9, 10, 18, 17, 16, 14, 13, 12, col, 1, 15]

/-- The 11 `Δ₁₂` orbit variables appearing in lower face 0, matching `sigmaProject 0`. -/
def sigma11ToDelta19 : Fin 11 → Fin 19 := ![0, 2, 3, 4, 11, 10, 9, 8, 18, 17, 16]

/-- The 7 direct upper-face slots matching `n12ReadA` (on face 1) and `n12ReadB` (on face 2). -/
def n12UpperRead : Fin 7 → Fin 15 := ![0, 2, 3, 4, 5, 6, 7]

theorem lowDelta12Col_zero_eq :
    ∀ r : Fin 15, lowDelta12Col 0 r = sigma11ToDelta19 (sigmaProject 0 r) := by decide

theorem sigma11ToDelta19_injective : Function.Injective sigma11ToDelta19 := by decide

theorem n12ReducedIndex_injective : Function.Injective n12ReducedIndex := by decide

theorem n12UpperRead_delta19 :
    ∀ i : Fin 7, n12Delta12Direct ⟨(n12UpperRead i).val, by fin_cases i <;> decide⟩ =
      sigma11ToDelta19 (n12ReducedIndex i) := by decide

private theorem n12_col15_not_in_face0 : ∀ r : Fin 15, lowDelta12Col (n12Companion 0) r ≠ 15 := by decide
private theorem n12_col1_not_in_face0 : ∀ r : Fin 15, lowDelta12Col (n12Companion 0) r ≠ 1 := by decide
private theorem n12_col15_not_in_face3 : ∀ r : Fin 15, lowDelta12Col (n12Companion 2) r ≠ 15 := by decide
private theorem n12_col15_unique_face2 :
    ∀ r : Fin 15, lowDelta12Col (n12Companion 1) r = 15 ↔ r = 12 := by decide
private theorem n12_col1_unique_face3 :
    ∀ r : Fin 15, lowDelta12Col (n12Companion 2) r = 1 ↔ r = 1 := by decide

/-- Helper: `fracDeriv t (algebraMap (X u)) = if t = u then 1 else 0`. -/
private theorem fracDeriv_X (t u : Fin 19) :
    fracDeriv t (algebraMap (Delta12Ring K) (Delta12Frac K) (X u)) =
      if t = u then 1 else 0 := by
  rw [fracDeriv_algebraMap, pderiv_X]
  by_cases h : t = u
  · subst h; simp
  · simp [h, Ne.symm h]

/-- **Step 3**: Under `VAN(12)` and `A, c0, g1 ≠ 0`, the diagonal image prime `n12DiagPrime Q`
has exact height `2`. -/
theorem n12DiagPrime_height_eq_two [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hI : Irreducible Q) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hc0 : normC Q x 0 ≠ 0) (hg1 : normG Q x 1 ≠ 0)
    (hvanA : deltaMap 1 (hatA Q 1) = 0) (hvanB : deltaMap 1 (hatB Q 1) = 0) :
    (n12DiagPrime Q).height = 2 := by
  have hp : pderiv top4V Q ≠ 0 := by
    intro hz
    have he := (eval_layB_A_B hMA x (0 : Fin 5)).1
    rw [hz, map_zero] at he
    exact hA he.symm
  have hdA := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hdB := degreeOf_killVarBT_self top4V Q
  have hA15_ne : n12A15 Q ≠ 0 := by
    intro hz
    have he := congrArg (regIota (0 : Vertex 4 → K)) hz
    rw [n12A15, regIota_regPsi _ hdA, map_zero] at he
    exact hp he
  have hcop15 : IsRelPrime (n12A15 Q) (n12B15 Q) :=
    isRelPrime_regPsi (0 : Vertex 4 → K) hdA hdB (isRelPrime_pderiv_killVarBT (hMA top4V) hI hp)
  obtain ⟨hAmem, hBmem⟩ := n12A15_n12B15_mem_diagPrime hMA hA hvanA hvanB
  have hge2 : 2 ≤ (n12DiagPrime Q).height :=
    two_le_height_of_coprime_mem hA15_ne hcop15 (n12DiagPrime Q) hAmem hBmem
  -- Upper bound `height ≤ 2` via 13-coordinate lower-triangular Jacobian minor
  have hgrad1 : lowGrad Q (baseInit x) (n12Companion 1) 12 ≠ 0 := by
    rw [lowGrad_layB_eq hMA hΔ hα hA, show v4Low 12 = lagW3 1 by decide]; exact hg1
  have hgrad2 : lowGrad Q (baseInit x) (n12Companion 2) 1 ≠ 0 := by
    rw [lowGrad_layB_eq hMA hΔ hα hA, show v4Low 1 = singV 0 by decide]; exact hc0
  have hd15_1 : fracDeriv 15 (psi1DeltaCoord Q 12) ≠ 0 :=
    fracDeriv_psi1Lag_ne_zero_of_unique hMA hA 1 15 12 n12_col15_unique_face2 hgrad1
  have hd1_2 : fracDeriv 1 (psi1DeltaCoord Q 13) ≠ 0 :=
    fracDeriv_psi1Lag_ne_zero_of_unique hMA hA 2 1 1 n12_col1_unique_face3 hgrad2
  have hd15_2 : fracDeriv 15 (psi1DeltaCoord Q 13) = 0 :=
    fracDeriv_psi1Lag_eq_zero_of_notMem hMA hA 2 15 n12_col15_not_in_face3
  let J : Matrix (Fin 13) (Fin 13) (Delta12Frac K) :=
    Matrix.of fun i j ↦ fracDeriv (n12Indep13Cols j) (psi1DeltaCoord Q (n12Indep13Rows i))
  have htri : J.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    by_cases hi : i.val < 11
    · have hrow : psi1DeltaCoord Q (n12Indep13Rows i) =
          algebraMap (Delta12Ring K) (Delta12Frac K) (X (n12Indep13Cols i)) := by
        fin_cases i <;> first | (simp [n12Indep13Rows, n12Indep13Cols, psi1DeltaCoord, n12Delta12Direct]; rfl) | (simp at hi)
      simp only [J, Matrix.of_apply, hrow, fracDeriv_X]
      have hne : n12Indep13Cols j ≠ n12Indep13Cols i := by
        have hinj : Function.Injective n12Indep13Cols := by decide
        exact hinj.ne (ne_of_gt hlt)
      simp [hne]
    · have hi11 : i = 11 := by
        ext; have := j.isLt; have := hlt; omega
      have hj12 : j = 12 := by
        ext; have := j.isLt; have := hlt; omega
      subst hi11; subst hj12
      exact hd15_2
  have hdet_eq : J.det = ∏ i : Fin 13, J i i := Matrix.det_of_isLowerTriangular J htri
  have hdet_ne : J.det ≠ 0 := by
    rw [hdet_eq]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases hi : i.val < 11
    · have hrow : psi1DeltaCoord Q (n12Indep13Rows i) =
          algebraMap (Delta12Ring K) (Delta12Frac K) (X (n12Indep13Cols i)) := by
        fin_cases i <;> first | (simp [n12Indep13Rows, n12Indep13Cols, psi1DeltaCoord, n12Delta12Direct]; rfl) | (simp at hi)
      simp [J, Matrix.of_apply, hrow, fracDeriv_X]
    · have hi11 : i = 11 ∨ i = 12 := by omega
      rcases hi11 with rfl | rfl
      · exact hd1_2
      · exact hd15_1
  -- Apply `algIndep_of_jacobian_det_ne_zero` and `height_le_card_compl_of_disjoint_subring`
  let S : Finset (Fin 15) := Finset.univ.image n12Indep13Rows
  have hScard : S.card = 13 := by decide
  have hdisj : ∀ f : MvPolynomial S K, rename Subtype.val f ∈ n12DiagPrime Q → f = 0 := by
    intro f hf
    let eS : Fin 13 ≃ S := Equiv.ofBijective
      (fun i ↦ ⟨n12Indep13Rows i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ by
        have hinj : Function.Injective n12Indep13Rows := by decide
        exact hinj (congrArg Subtype.val h),
       fun ⟨r, hr⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨i, rfl⟩⟩
    let g : MvPolynomial (Fin 13) K := rename eS.symm f
    have hcomp : psi1Delta Q (rename Subtype.val f) =
        aeval (fun i : Fin 13 ↦ psi1DeltaCoord Q (n12Indep13Rows i)) g := by
      rw [psi1Delta, aeval_rename, aeval_rename]
      apply congrArg (fun h ↦ (aeval (R := K)) h f)
      funext s
      simp only [comp_apply]
      have hs : n12Indep13Rows (eS.symm s) = s.val :=
        congrArg Subtype.val (eS.apply_symm_apply s)
      rw [hs]
    have hg0 : aeval (fun i : Fin 13 ↦ psi1DeltaCoord Q (n12Indep13Rows i)) g = 0 := by
      rw [← hcomp]
      exact hf
    have hg : g = 0 := algIndep_of_jacobian_det_ne_zero _ n12Indep13Cols hdet_ne g hg0
    exact (rename_injective eS.symm eS.symm.injective) (by simpa [g] using hg)
  have hle2 : (n12DiagPrime Q).height ≤ 2 := by
    have h := height_le_card_compl_of_disjoint_subring S (n12DiagPrime Q) hdisj
    rw [Fintype.card_fin, hScard] at h
    simpa using h
  exact le_antisymm hle2 hge2

/-- **Steps 2 & 6**: From `VAN(12)` and `A, c0, g1 ≠ 0`, derive the 7-coordinate `Sigma01`
restriction cross identity, denominator regularity at `s₀`, and graph membership in
`n12DiagPrime Q`. -/
theorem n12_sigma01_restriction_of_van12 [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hI : Irreducible Q) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hc0 : normC Q x 0 ≠ 0) (hg1 : normG Q x 1 ≠ 0)
    (hvanA : deltaMap 1 (hatA Q 1) = 0) (hvanB : deltaMap 1 (hatB Q 1) = 0) :
    ∃ R S : MvPolynomial (Fin 7) K,
      rename (sigmaProject 0) (-n12B15 Q) * rename n12ReducedIndex S =
        rename n12ReducedIndex R * rename (sigmaProject 0) (n12A15 Q) ∧
      eval ((baseDelta12 x ∘ sigma11ToDelta19) ∘ n12ReducedIndex) S ≠ 0 ∧
      X 11 * rename n12UpperRead S - rename n12UpperRead R ∈ n12DiagPrime Q := by
  have hh2 := n12DiagPrime_height_eq_two hMA hI hΔ hα hA hc0 hg1 hvanA hvanB
  -- Get a nonzero algebraic dependence among the 14 coordinates `n12Dep14Rows`
  let S₁₄ : Finset (Fin 15) := Finset.univ.image n12Dep14Rows
  have hS14card : S₁₄.card = 14 := by decide
  have hlt14 : ((Fintype.card (Fin 15) - S₁₄.card : ℕ) : ℕ∞) < (n12DiagPrime Q).height := by
    rw [Fintype.card_fin, hS14card, hh2]
    norm_num
  obtain ⟨f, hf0, hfmem⟩ := exists_nonzero_dep_of_height_ge S₁₄ (n12DiagPrime Q) hlt14
  let e14 : Fin 14 ≃ S₁₄ := Equiv.ofBijective
    (fun i ↦ ⟨n12Dep14Rows i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j h ↦ by
      have hinj : Function.Injective n12Dep14Rows := by decide
      exact hinj (congrArg Subtype.val h),
     fun ⟨r, hr⟩ ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨i, rfl⟩⟩
  let g : MvPolynomial (Fin 14) K := rename e14.symm f
  have hg0 : g ≠ 0 := fun hz ↦ hf0 ((rename_injective e14.symm e14.symm.injective) (by simpa [g] using hz))
  have hgz : aeval (fun i : Fin 14 ↦ psi1DeltaCoord Q (n12Dep14Rows i)) g = 0 := by
    have hcomp : psi1Delta Q (rename Subtype.val f) =
        aeval (fun i : Fin 14 ↦ psi1DeltaCoord Q (n12Dep14Rows i)) g := by
      rw [psi1Delta, aeval_rename, aeval_rename]
      apply congrArg (fun h ↦ (aeval (R := K)) h f)
      funext s
      simp only [comp_apply]
      have hs : n12Dep14Rows (e14.symm s) = s.val :=
        congrArg Subtype.val (e14.apply_symm_apply s)
      rw [hs]
    rw [← hcomp]
    exact hfmem
  -- Key nonvanishing & vanishing derivatives
  have hgrad1 : lowGrad Q (baseInit x) (n12Companion 1) 12 ≠ 0 := by
    rw [lowGrad_layB_eq hMA hΔ hα hA, show v4Low 12 = lagW3 1 by decide]; exact hg1
  have hgrad2 : lowGrad Q (baseInit x) (n12Companion 2) 1 ≠ 0 := by
    rw [lowGrad_layB_eq hMA hΔ hα hA, show v4Low 1 = singV 0 by decide]; exact hc0
  have hd15_1 : fracDeriv 15 (psi1DeltaCoord Q 12) ≠ 0 :=
    fracDeriv_psi1Lag_ne_zero_of_unique hMA hA 1 15 12 n12_col15_unique_face2 hgrad1
  have hd1_2 : fracDeriv 1 (psi1DeltaCoord Q 13) ≠ 0 :=
    fracDeriv_psi1Lag_ne_zero_of_unique hMA hA 2 1 1 n12_col1_unique_face3 hgrad2
  have hd15_2 : fracDeriv 15 (psi1DeltaCoord Q 13) = 0 :=
    fracDeriv_psi1Lag_eq_zero_of_notMem hMA hA 2 15 n12_col15_not_in_face3
  have hd1_0 : fracDeriv 1 (psi1DeltaCoord Q 11) = 0 :=
    fracDeriv_psi1Lag_eq_zero_of_notMem hMA hA 0 1 n12_col1_not_in_face0
  have hd15_0 : fracDeriv 15 (psi1DeltaCoord Q 11) = 0 :=
    fracDeriv_psi1Lag_eq_zero_of_notMem hMA hA 0 15 n12_col15_not_in_face0
  -- For any `col ∈ {0, 3, 4, 11}`, the `14 × 14` lower-triangular Jacobian det forces `fracDeriv col (z₀) = 0`!
  have hkill_extra (col : Fin 19) (hcol : col = 0 ∨ col = 3 ∨ col = 4 ∨ col = 11) :
      fracDeriv col (psi1DeltaCoord Q 11) = 0 := by
    let J : Matrix (Fin 14) (Fin 14) (Delta12Frac K) :=
      Matrix.of fun i j ↦ fracDeriv (n12Dep14Cols col j) (psi1DeltaCoord Q (n12Dep14Rows i))
    have hdet0 : J.det = 0 := jacobian_det_eq_zero_of_algDep _ ⟨g, hg0, hgz⟩ (n12Dep14Cols col)
    have hinj : Function.Injective (n12Dep14Cols col) := by
      rcases hcol with rfl | rfl | rfl | rfl <;> decide
    have htri : J.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      by_cases hi : i.val < 11
      · have hrow : psi1DeltaCoord Q (n12Dep14Rows i) =
            algebraMap (Delta12Ring K) (Delta12Frac K) (X (n12Dep14Cols col i)) := by
          fin_cases i <;> first | (simp [n12Dep14Rows, n12Dep14Cols, psi1DeltaCoord, n12Delta12Direct]; rfl) | (simp at hi)
        simp only [J, Matrix.of_apply, hrow, fracDeriv_X]
        simp [hinj.ne (ne_of_gt hlt)]
      · have hic : i = 11 ∨ i = 12 := by
          have := j.isLt; have := hlt; omega
        rcases hic with rfl | rfl
        · have hjc : j = 12 ∨ j = 13 := by
            have := j.isLt; have := hlt; omega
          rcases hjc with rfl | rfl
          · dsimp only [J, Matrix.of_apply]
            rw [show n12Dep14Rows 11 = 11 by decide,
              show n12Dep14Cols col 12 = 1 by rcases hcol with rfl | rfl | rfl | rfl <;> decide]
            exact hd1_0
          · dsimp only [J, Matrix.of_apply]
            rw [show n12Dep14Rows 11 = 11 by decide,
              show n12Dep14Cols col 13 = 15 by rcases hcol with rfl | rfl | rfl | rfl <;> decide]
            exact hd15_0
        · have hj13 : j = 13 := by
            ext; have := j.isLt; have := hlt; omega
          subst hj13
          dsimp only [J, Matrix.of_apply]
          rw [show n12Dep14Rows 12 = 13 by decide,
            show n12Dep14Cols col 13 = 15 by rcases hcol with rfl | rfl | rfl | rfl <;> decide]
          exact hd15_2
    have hprod0 : (∏ i : Fin 14, J i i) = 0 := by
      rw [← Matrix.det_of_isLowerTriangular J htri]
      exact hdet0
    obtain ⟨i, _, hi0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    by_cases hi : i.val < 11
    · have hrow : psi1DeltaCoord Q (n12Dep14Rows i) =
          algebraMap (Delta12Ring K) (Delta12Frac K) (X (n12Dep14Cols col i)) := by
        fin_cases i <;> first | (simp [n12Dep14Rows, n12Dep14Cols, psi1DeltaCoord, n12Delta12Direct]; rfl) | (simp at hi)
      have h1 : J i i = 1 := by simp [J, Matrix.of_apply, hrow, fracDeriv_X]
      exact absurd (h1.symm.trans hi0) one_ne_zero
    · have hic : i = 11 ∨ i = 12 ∨ i = 13 := by omega
      rcases hic with rfl | rfl | rfl
      · dsimp only [J, Matrix.of_apply] at hi0
        rw [show n12Dep14Rows 11 = 11 by decide,
          show n12Dep14Cols col 11 = col by rcases hcol with rfl | rfl | rfl | rfl <;> decide] at hi0
        exact hi0
      · dsimp only [J, Matrix.of_apply] at hi0
        rw [show n12Dep14Rows 12 = 13 by decide,
          show n12Dep14Cols col 12 = 1 by rcases hcol with rfl | rfl | rfl | rfl <;> decide] at hi0
        exact (hd1_2 hi0).elim
      · dsimp only [J, Matrix.of_apply] at hi0
        rw [show n12Dep14Rows 13 = 12 by decide,
          show n12Dep14Cols col 13 = 15 by rcases hcol with rfl | rfl | rfl | rfl <;> decide] at hi0
        exact (hd15_1 hi0).elim
  -- Show `fracDeriv t (z₀) = 0` for ALL `t ∉ Set.range (sigma11ToDelta19 ∘ n12ReducedIndex)`
  let ι : Fin 7 → Fin 19 := sigma11ToDelta19 ∘ n12ReducedIndex
  have hι : Function.Injective ι := sigma11ToDelta19_injective.comp n12ReducedIndex_injective
  have hzero_outside : ∀ t : Fin 19, t ∉ Set.range ι → fracDeriv t (psi1DeltaCoord Q 11) = 0 := by
    intro t ht
    by_cases hmem : ∃ r : Fin 15, lowDelta12Col 0 r = t
    · have hcase : t = 0 ∨ t = 3 ∨ t = 4 ∨ t = 11 := by
        obtain ⟨r, rfl⟩ := hmem
        have h7 : ∀ r : Fin 15, (∃ i : Fin 7, ι i = lowDelta12Col 0 r) ∨
            (lowDelta12Col 0 r = 0 ∨ lowDelta12Col 0 r = 3 ∨ lowDelta12Col 0 r = 4 ∨
              lowDelta12Col 0 r = 11) := by decide
        rcases h7 r with ⟨i, hi⟩ | h4
        · exact (ht ⟨i, hi⟩).elim
        · exact h4
      exact hkill_extra t hcase
    · push Not at hmem
      exact fracDeriv_psi1Lag_eq_zero_of_notMem hMA hA 0 t hmem
  -- Extract globally coprime 7-variable fraction `rename ι R / rename ι S`
  obtain ⟨R, S, hS0, hrel, hfrac⟩ :=
    exists_rename_reduced_fraction_of_fracDeriv_eq_zero ι hι (psi1DeltaCoord Q 11) hzero_outside
  have hA0_ne : delta12InitHom (lowerA4 (polyFn Q) 0) ≠ 0 :=
    delta12InitHom_lowerA4_ne_zero hMA hA 0
  have hmapA0 : algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (lowerA4 (polyFn Q) 0)) ≠ 0 := by
    intro hz
    exact hA0_ne (IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa using hz))
  have hmapS : algebraMap (Delta12Ring K) (Delta12Frac K) (rename ι S) ≠ 0 := by
    intro hz
    exact hS0 ((rename_injective ι hι)
      (IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa using hz)))
  -- Clear fractions to polynomial identity in `Delta12Ring K`
  have hcross19 : (-delta12InitHom (lowerB4 (polyFn Q) 0)) * rename ι S =
      rename ι R * delta12InitHom (lowerA4 (polyFn Q) 0) := by
    have hpsi11 : psi1DeltaCoord Q 11 =
        algebraMap (Delta12Ring K) (Delta12Frac K) (-delta12InitHom (lowerB4 (polyFn Q) 0)) /
          algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (lowerA4 (polyFn Q) 0)) := by
      unfold psi1DeltaCoord
      rw [dif_neg (by decide : ¬ (11 : Fin 15).val < 11)]
      refine congrArg (fun m : Fin 5 ↦
        algebraMap (Delta12Ring K) (Delta12Frac K) (-delta12InitHom (lowerB4 (polyFn Q) m)) /
          algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (lowerA4 (polyFn Q) m))) ?_
      decide
    have he := hfrac
    rw [hpsi11] at he
    have hmul : algebraMap (Delta12Ring K) (Delta12Frac K) (-delta12InitHom (lowerB4 (polyFn Q) 0)) *
        algebraMap (Delta12Ring K) (Delta12Frac K) (rename ι S) =
        algebraMap (Delta12Ring K) (Delta12Frac K) (rename ι R) *
          algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (lowerA4 (polyFn Q) 0)) := by
      field_simp [hmapA0, hmapS] at he
      linear_combination he
    exact IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa only [map_mul] using hmul)
  -- Rewrite in terms of `rename sigma11ToDelta19`
  have hlow0A : delta12InitHom (lowerA4 (polyFn Q) 0) =
      rename sigma11ToDelta19 (rename (sigmaProject 0) (n12A15 Q)) := by
    rw [delta12InitHom_lowerA4 hMA 0, rename_rename]
    exact congrArg (fun g ↦ rename g (n12A15 Q)) (funext lowDelta12Col_zero_eq)
  have hlow0B : -delta12InitHom (lowerB4 (polyFn Q) 0) =
      rename sigma11ToDelta19 (rename (sigmaProject 0) (-n12B15 Q)) := by
    rw [delta12InitHom_lowerB4 hMA 0, map_neg, map_neg, rename_rename]
    exact congrArg (fun g ↦ -rename g (n12B15 Q)) (funext lowDelta12Col_zero_eq)
  have hrenR : rename ι R = rename sigma11ToDelta19 (rename n12ReducedIndex R) := by
    rw [rename_rename]
  have hrenS : rename ι S = rename sigma11ToDelta19 (rename n12ReducedIndex S) := by
    rw [rename_rename]
  refine ⟨R, S, ?_, ?_, ?_⟩
  · -- Step 2: 7-coordinate `Sigma01` cross identity
    apply rename_injective sigma11ToDelta19 sigma11ToDelta19_injective
    rw [map_mul, map_mul, ← hlow0B, ← hlow0A, ← hrenR, ← hrenS]
    exact hcross19
  · -- Step 6: reduced-denominator regularity at `baseDelta12 x`
    have hdvd : rename ι S ∣ delta12InitHom (lowerA4 (polyFn Q) 0) :=
      hrel.symm.dvd_of_dvd_mul_left ⟨-delta12InitHom (lowerB4 (polyFn Q) 0), by
        linear_combination -hcross19⟩
    obtain ⟨U, hU⟩ := hdvd
    intro hSz
    have hev := congrArg (eval (baseDelta12 x)) hU
    rw [eval_baseDelta12_delta12InitHom, eval_lowerA4_derivative hMA, (eval_layB_A_B hMA x 0).1,
      map_mul, eval_rename] at hev
    have hpt : baseDelta12 x ∘ ι = (baseDelta12 x ∘ sigma11ToDelta19) ∘ n12ReducedIndex := rfl
    rw [hpt, hSz, zero_mul] at hev
    exact hA hev
  · -- Graph equation in `n12DiagPrime Q`
    change psi1Delta Q (X 11 * rename n12UpperRead S - rename n12UpperRead R) = 0
    have hupper (P : MvPolynomial (Fin 7) K) :
        psi1Delta Q (rename n12UpperRead P) =
          algebraMap (Delta12Ring K) (Delta12Frac K) (rename ι P) := by
      have h1 : (IsScalarTower.toAlgHom K (Delta12Ring K) (Delta12Frac K)).comp (rename ι) =
          (aeval (R := K)) (fun i : Fin 7 ↦ algebraMap (Delta12Ring K) (Delta12Frac K) (X (ι i))) := by
        ext i; simp
      rw [psi1Delta, aeval_rename]
      change _ = ((IsScalarTower.toAlgHom K (Delta12Ring K) (Delta12Frac K)).comp (rename ι)) P
      rw [h1]
      apply congrArg (fun f ↦ (aeval (R := K)) f P)
      funext i
      have hlt : (n12UpperRead i).val < 11 := by fin_cases i <;> decide
      simp only [comp_apply, psi1DeltaCoord, hlt, ↓reduceDIte]
      exact congrArg (fun j ↦ algebraMap (Delta12Ring K) (Delta12Frac K) (X j))
        (n12UpperRead_delta19 i)
    rw [map_sub, map_mul, hupper S, hupper R, psi1Delta, aeval_X]
    rw [hfrac, div_mul_cancel₀ _ hmapS, sub_self]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
