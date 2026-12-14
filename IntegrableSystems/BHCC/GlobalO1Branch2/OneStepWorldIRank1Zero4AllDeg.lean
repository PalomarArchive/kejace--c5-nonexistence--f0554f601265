module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepWorldIRank1AllDeg

/-!
# World I Rank-1 Closure — `M₁ = 0`, Case (C3) (`n₀ = 0, R_bot = 0`), and Master Rank-≤ 1 → Rank-0 Theorem (`d ≤ 16`)

This module finishes the complete reduction of World I from Rank ≤ 1 to Rank 0 (`∀ i, L_i = 0`)
for every `AllDegCandidate P` in arbitrary degree `d ≤ 16` over any characteristic-zero field `K`:

1. **`sum_h1_singV_and_w2_eq`**: exact `clearedA1 = 0` directional derivative sum identities:
   - `∑ k, h1 (singV k) = (∑ q, h1 (lagW3 q)) * (∑ v ∈ wt 2, g v)`,
   - `∑ v ∈ wt 2, h1 v = (∑ q, h1 (lagW3 q)) * (∑ q, g (lagW3 q))`.
2. **`all_L_eq_zero_of_rank_le_one_and_M1_zero_K`**: when `singletonBlock r p = 0` (`M₁ = 0`)
   and `L_i = s_i L₀`, proves `∀ i, L_i = 0`, `h1(singV) = 0`, `g(pairV) = 0`,
   `h1(pairV) = 0`, and `g(lagW3) = 0`.
3. **`not_worldI_rank1_zero_four`**: excludes Case (C3) (`s = (u, 0, 0, 0, 0)`,
   `p = (0, a, -a, a)`, `r = (0, a⁻¹, -a⁻¹, a⁻¹)`) in all degrees `d ≤ 16` via
   `s`-independence of `g_s, L_0(s)`, recursive `δ = O(t²)` on `singInitK 0`, `botTop_grand_identity`,
   and `s = 1` vs `s = 2` pole extraction via `coeff_genUpASer_xShift0_le_r`.
4. **`all_L_eq_zero_of_worldI_rank_le_one`**: wires all 5 Rank-1 cases + `M₁ = 0` to prove
   `∀ i, L_i = 0` AND `h1(singV) = 0, g(pairV) = 0, h1(pairV) = 0, g(lagW3) = 0` at every
   good World I point `x`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
  (singV pairV ell zeroDiagMat singletonBlock singletonBlock_row_sub
   revVertex revInitVertex singInit revDirPoly revDirPoly_involutive
   eval_revDirPoly pderiv_revDirPoly degreeOf_revDirPoly isMultiAffine_revDirPoly
   revVertex_singV revVertex_lagW3 revVertex_involutive weight_revVertex
   consistent5_revDirPoly)
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. `clearedA1 = 0` Derivative Sum Identities & `M₁ = 0` Closure -/

section M1ZeroClosure

variable {K : Type*} [Field K]

/-- Local `PowerSeries K` evaluation of `clearX4 (allDegAlpha P) (allDegBeta P) Q`. -/
private theorem eval₂_PS_clearX4_z4 (P : MvPolynomial (Vertex 4) K) (f_in : Fin 4 → PowerSeries K)
    (hα_in : MvPolynomial.eval (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f_in i.succ)) (allDegAlpha P) ≠ 0)
    (Q : MvPolynomial (Fin 5) K) :
    let α_in := eval₂ PowerSeries.C (f_in ∘ (Fin.succ : Fin 3 → Fin 4)) (allDegAlpha P)
    let β_in := eval₂ PowerSeries.C (f_in ∘ (Fin.succ : Fin 3 → Fin 4)) (allDegBeta P)
    let φ_in := -β_in * α_in⁻¹
    eval₂ PowerSeries.C f_in (clearX4 (allDegAlpha P) (allDegBeta P) Q) =
      α_in ^ Q.totalDegree * eval₂ PowerSeries.C ![f_in 0, f_in 1, f_in 2, f_in 3, φ_in] Q := by
  intro α_in β_in φ_in
  have hu : α_in * α_in⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_eval₂_PS_bt]; exact hα_in)
  unfold clearX4
  conv_rhs => rw [Q.as_sum]
  rw [eval₂_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [eval₂_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_neg, eval₂_rename, eval₂_X]
  have hs4 : s 4 ≤ Q.totalDegree := by
    have hle := Finset.le_sup (f := fun m : Fin 5 →₀ ℕ ↦ m.sum fun _ e ↦ e) hs
    have h1' : s 4 ≤ s.sum (fun _ e ↦ e) := by
      rw [Finsupp.sum]
      by_cases h4' : (4 : Fin 5) ∈ s.support
      · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h4'
      · have : s 4 = 0 := Finsupp.notMem_support_iff.mp h4'; omega
    exact h1'.trans hle
  have hpr2 : (Finsupp.prod s fun i e ↦ (![f_in 0, f_in 1, f_in 2, f_in 3, φ_in] : Fin 5 → PowerSeries K) i ^ e) =
      (f_in 0 ^ s 0 * f_in 1 ^ s 1 * f_in 2 ^ s 2 * f_in 3 ^ s 3) * φ_in ^ s 4 := by
    rw [Finsupp.prod_of_support_subset s (Finset.subset_univ s.support) _ (fun _ _ ↦ pow_zero _),
      Fin.prod_univ_five]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hpow_φ : α_in ^ Q.totalDegree * φ_in ^ s 4 = α_in ^ (Q.totalDegree - s 4) * (-β_in) ^ s 4 := by
    have hmul_φ : α_in * φ_in = -β_in := by dsimp only [φ_in]; linear_combination -β_in * hu
    conv_lhs => rw [show Q.totalDegree = (Q.totalDegree - s 4) + s 4 from (Nat.sub_add_cancel hs4).symm]
    rw [pow_add, mul_assoc, ← mul_pow, hmul_φ]
  rw [hpr2]
  have hα_eq : eval₂ PowerSeries.C (f_in ∘ Fin.succ) (allDegAlpha P) = α_in := rfl
  have hβ_eq : eval₂ PowerSeries.C (f_in ∘ Fin.succ) (allDegBeta P) = β_in := rfl
  rw [hα_eq, hβ_eq]
  calc _ = PowerSeries.C (Q.coeff s) * (f_in 0 ^ s 0 * f_in 1 ^ s 1 * f_in 2 ^ s 2 * f_in 3 ^ s 3) *
        (α_in ^ (Q.totalDegree - s 4) * (-β_in) ^ s 4) := by ring
    _ = PowerSeries.C (Q.coeff s) * (f_in 0 ^ s 0 * f_in 1 ^ s 1 * f_in 2 ^ s 2 * f_in 3 ^ s 3) *
        (α_in ^ Q.totalDegree * φ_in ^ s 4) := by rw [← hpow_φ]
    _ = _ := by rw [← Q.as_sum]; ring

/-- General `clearedA1 = 0` directional derivative sum identities (without assuming `W₁ = 0`):
- `∑ k : Fin 4, h1 (singV k) = (∑ q : Fin 4, h1 (lagW3 q)) * (∑ v ∈ wt 2, g v)`,
- `∑ v ∈ wt 2, h1 v = (∑ q : Fin 4, h1 (lagW3 q)) * (∑ q : Fin 4, g (lagW3 q))`. -/
theorem sum_h1_singV_and_w2_eq {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0) :
    let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
    let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    (∑ k : Fin 4, h1 (singV k) =
      (∑ q : Fin 4, h1 (lagW3 q)) *
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2), g v) ∧
    (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2), h1 v =
      (∑ q : Fin 4, h1 (lagW3 q)) * ∑ q : Fin 4, g (lagW3 q)) := by
  intro g h1
  have hdir (d : Fin 4 → K) (hd0 : d 0 = 0) :
      let f4 : Fin 4 → PowerSeries K := fun j ↦ PowerSeries.C (x j) + PowerSeries.C (d j) * PowerSeries.X
      let f3 : Fin 3 → PowerSeries K := f4 ∘ (Fin.succ : Fin 3 → Fin 4)
      let φS : PowerSeries K := -eval₂ PowerSeries.C f3 (allDegBeta P) * (eval₂ PowerSeries.C f3 (allDegAlpha P))⁻¹
      ((∑ k : Fin 4, g (singV k)) * d 1 +
        (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2), g v) * d 2 +
        (∑ q : Fin 4, g (lagW3 q)) * d 3 + PowerSeries.coeff 1 φS = 0) ∧
      (h1 bot4V * d 1 + (∑ k : Fin 4, h1 (singV k)) * d 2 +
        (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2), h1 v) * d 3 +
        (∑ q : Fin 4, h1 (lagW3 q)) * PowerSeries.coeff 1 φS = 0) := by
    intro f4 f3 φS
    have hf3_0 : (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f3 i)) = midTriple x := by
      funext i; fin_cases i <;> simp [f3, f4, midTriple]
    let αS := eval₂ PowerSeries.C f3 (allDegAlpha P)
    let βS := eval₂ PowerSeries.C f3 (allDegBeta P)
    let γS := eval₂ PowerSeries.C f3 (allDegGamma P)
    let δS := eval₂ PowerSeries.C f3 (allDegDelta P)
    have hαS_0 : PowerSeries.coeff 0 αS = MvPolynomial.eval (midTriple x) (allDegAlpha P) := by
      dsimp only [αS]; rw [coeff_zero_eval₂_PS_bt, hf3_0]
    have hαS_unit : IsUnit αS := PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hαS_0]; exact isUnit_iff_ne_zero.mpr hα)
    have hαS_mul_inv : αS * αS⁻¹ = 1 := PowerSeries.mul_inv_cancel αS (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, hαS_0]; exact hα)
    have hαφ_eq : αS * φS = -βS := by
      dsimp only [φS, αS, βS]; linear_combination -βS * hαS_mul_inv
    have hφS_0 : PowerSeries.coeff 0 φS = x4Val P x := by
      have h0 := congrArg (PowerSeries.coeff 0) hαφ_eq
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, hαS_0] at h0
      have hβ0 : PowerSeries.coeff 0 (-βS) = -MvPolynomial.eval (midTriple x) (allDegBeta P) := by
        rw [map_neg, coeff_zero_eval₂_PS_bt, hf3_0]
      rw [hβ0] at h0; unfold x4Val; field_simp [hα]; linear_combination h0
    have hpart : (Finset.univ : Finset (Vertex 4)) =
        (Finset.univ : Finset (Fin 5)).biUnion (fun k ↦ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k)) := by
      ext v; simp
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 5))
        (fun k ↦ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k)) := fun k₁ _ k₂ _ hne ↦
      Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ hne (h1'.symm.trans h2')
    have hf0 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 0) = {bot4V} := by ext v; revert v; decide
    have hf1 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) = {singV 0, singV 1, singV 2, singV 3} := by ext v; revert v; decide
    have hf2 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2) =
        Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2) := by ext v; revert v; decide
    have hf3 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) = {lagW3 0, lagW3 1, lagW3 2, lagW3 3} := by ext v; revert v; decide
    have hf4 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 4) = {top4V} := by ext v; revert v; decide
    constructor
    · -- Part 1: `P(fX) = 0` from `allDegDisc P = 0`!
      let fX : Vertex 4 → PowerSeries K := fun v ↦ (![f4 0, f4 1, f4 2, f4 3, φS] : Fin 5 → PowerSeries K) (weightFin5 v)
      have hfX_0 : (fun v ↦ PowerSeries.coeff 0 (fX v)) = splitProfX P x := by
        funext v; rw [splitProfX_eq_weightFin5]; dsimp only [fX]
        generalize weightFin5 v = k; fin_cases k <;> simp [f4, hφS_0]
      have hPX0 : eval₂ PowerSeries.C fX P = 0 := by
        have hlay : eval₂ PowerSeries.C fX P = eval₂ PowerSeries.C ![f4 0, f4 1, f4 2, f4 3, φS] (layerPoly P) := by
          unfold layerPoly; rw [eval₂_rename]; rfl
        rw [hlay, layerPoly_eq_allDegDecomp hMA]
        have hren (Q : MvPolynomial (Fin 3) K) :
            eval₂ PowerSeries.C ![f4 0, f4 1, f4 2, f4 3, φS] (rename midToFin5 Q) =
            eval₂ PowerSeries.C f3 Q := by
          rw [eval₂_rename]; congr 1; funext i; fin_cases i <;> rfl
        simp only [eval₂_add, eval₂_mul, eval₂_X, hren, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        change αS * f4 0 * φS + βS * f4 0 + γS * φS + δS = 0
        have hΔS : αS * δS - βS * γS = 0 := by
          have h := congrArg (eval₂ PowerSeries.C f3) hΔ
          simpa [allDegDisc, map_sub, map_mul, αS, βS, γS, δS] using h
        have hmul : αS * (αS * f4 0 * φS + βS * f4 0 + γS * φS + δS) = 0 := by
          calc αS * (αS * f4 0 * φS + βS * f4 0 + γS * φS + δS)
              = αS * f4 0 * (αS * φS) + αS * βS * f4 0 + γS * (αS * φS) + αS * δS := by ring
            _ = αS * f4 0 * (-βS) + αS * βS * f4 0 + γS * (-βS) + αS * δS := by rw [hαφ_eq]
            _ = αS * δS - βS * γS := by ring
            _ = 0 := hΔS
        exact (hαS_unit.mul_right_eq_zero).mp hmul
      have hc1 := congrArg (PowerSeries.coeff 1) hPX0
      rw [map_zero, coeff_one_eval₂_PS_w1, hfX_0, hpart, Finset.sum_biUnion hdisj, Fin.sum_univ_five,
        hf0, hf1, hf2, hf3, hf4, Finset.sum_singleton, Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hc1
      have hc0 : PowerSeries.coeff 1 (fX bot4V) = 0 := by simp [fX, show weightFin5 bot4V = 0 by decide, f4, hd0]
      have hc1v (k : Fin 4) : PowerSeries.coeff 1 (fX (singV k)) = d 1 := by
        simp [fX, show weightFin5 (singV k) = 1 by revert k; decide, f4]
      have hc2v (v : Vertex 4) (hv : weight v = 2) : PowerSeries.coeff 1 (fX v) = d 2 := by
        have hw2 : weightFin5 v = 2 := Fin.ext hv
        simp [fX, hw2, f4]
      have hc3v (q : Fin 4) : PowerSeries.coeff 1 (fX (lagW3 q)) = d 3 := by
        simp [fX, show weightFin5 (lagW3 q) = 3 by revert q; decide, f4]
      have hc4v : PowerSeries.coeff 1 (fX top4V) = PowerSeries.coeff 1 φS := by
        simp [fX, show weightFin5 top4V = 4 by decide]
      have htop_A : MvPolynomial.eval (splitProfX P x) (pderiv top4V P) = MvPolynomial.eval x (allDegA P) :=
        eval_pderiv_top4V_splitProfX hMA x
      have h2sum : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2),
            MvPolynomial.eval (splitProfX P x) (pderiv v P) * PowerSeries.coeff 1 (fX v)) =
          (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2),
            MvPolynomial.eval (splitProfX P x) (pderiv v P)) * d 2 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v hv ↦ by rw [hc2v v (Finset.mem_filter.mp hv).2]
      simp only [hc0, hc1v, hc3v, hc4v, htop_A, mul_zero, zero_add] at hc1
      rw [h2sum] at hc1
      have hdiv := congrArg (· / MvPolynomial.eval x (allDegA P)) hc1
      dsimp only [g]
      rw [Fin.sum_univ_four, Fin.sum_univ_four, ← Finset.sum_div]
      field_simp [hA] at hdiv ⊢
      linear_combination hdiv
    · -- Part 2: `clearedA1 P = 0` at `f4`!
      have hA1_PS : eval₂ PowerSeries.C f4 (clearedA1 P) = 0 := by rw [hA1, eval₂_zero]
      unfold clearedA1 at hA1_PS
      have hα_ne' : MvPolynomial.eval (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f4 i.succ)) (allDegAlpha P) ≠ 0 := by
        change MvPolynomial.eval (fun i : Fin 3 ↦ PowerSeries.coeff 0 (f3 i)) (allDegAlpha P) ≠ 0
        rw [hf3_0]; exact hα
      rw [eval₂_PS_clearX4_z4 P f4 hα_ne'] at hA1_PS
      have hA_PS_0 : eval₂ PowerSeries.C ![f4 1, f4 2, f4 3, φS] (allDegA P) = 0 := by
        have h1' := (mul_eq_zero.mp hA1_PS).resolve_left (pow_ne_zero _ hαS_unit.ne_zero)
        rw [eval₂_rename] at h1'
        have hcomp : ((![f4 0, f4 1, f4 2, f4 3, φS] : Fin 5 → PowerSeries K) ∘ (Fin.succ : Fin 4 → Fin 5)) =
            ![f4 1, f4 2, f4 3, φS] := by funext i; fin_cases i <;> simp
        rwa [hcomp] at h1'
      let fV : Vertex 4 → PowerSeries K := fun v ↦ (![f4 1, f4 2, f4 3, φS, 0] : Fin 5 → PowerSeries K) (weightFin5 v)
      have hA_eq_V : eval₂ PowerSeries.C fV (pderiv top4V P) =
          eval₂ PowerSeries.C ![f4 1, f4 2, f4 3, φS] (allDegA P) := by
        have hlay_top : layerPoly (pderiv top4V P) =
            rename midToFin5 (allDegAlpha P) * X 0 + rename midToFin5 (allDegGamma P) := by
          have hp4 : pderiv (4 : Fin 5) (layerPoly P) = layerPoly (pderiv top4V P) := by
            unfold layerPoly
            generalize P = R
            induction R using MvPolynomial.induction_on with
            | C a => simp
            | add p q hp hq => simp only [map_add]; rw [hp, hq]
            | mul_X p v ih =>
              simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
              by_cases hv : v = top4V
              · subst hv
                have h4 : weightFin5 top4V = 4 := by decide
                rw [h4, Pi.single_eq_same, Pi.single_eq_same]; simp
              · have hne4 : weightFin5 v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp h4)
                rw [Pi.single_eq_of_ne hne4, Pi.single_eq_of_ne hv]; simp
          rw [← hp4, layerPoly_eq_allDegDecomp hMA, map_add, map_add, map_add]
          have h0m (Q : MvPolynomial (Fin 3) K) : pderiv (4 : Fin 5) (rename midToFin5 Q) = 0 := by
            apply pderiv_eq_zero_of_notMem_vars
            intro hmem
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename midToFin5 Q hmem)
            fin_cases i <;> simp [midToFin5] at hi
          simp only [Derivation.leibniz, pderiv_X, Pi.single_apply, Fin.reduceEq, ite_true, ite_false,
            smul_eq_mul, mul_one, mul_zero, add_zero, h0m]
        have hlayer : eval₂ PowerSeries.C fV (pderiv top4V P) =
            eval₂ PowerSeries.C ![f4 1, f4 2, f4 3, φS, 0] (layerPoly (pderiv top4V P)) := by
          unfold layerPoly; rw [eval₂_rename]; rfl
        rw [hlayer, hlay_top, allDegA, eval₂_add, eval₂_add, eval₂_mul, eval₂_mul,
          eval₂_X, eval₂_X, eval₂_rename, eval₂_rename, eval₂_rename, eval₂_rename]
        have hmid_eq : ((![f4 1, f4 2, f4 3, φS, 0] : Fin 5 → PowerSeries K) ∘ midToFin5) =
            ((![f4 1, f4 2, f4 3, φS] : Fin 4 → PowerSeries K) ∘ Fin.succ) := by
          funext i; fin_cases i <;> simp [midToFin5]
        rw [hmid_eq]; simp only [Matrix.cons_val_zero]
      rw [← hA_eq_V] at hA_PS_0
      have hc1 := congrArg (PowerSeries.coeff 1) hA_PS_0
      have hfV0 : (fun w ↦ PowerSeries.coeff 0 (fV w)) = oneStepProfY P x 0 := by
        funext w; rw [oneStepProfY_eq_weightFin5_bt]; dsimp only [fV]
        generalize weightFin5 w = k; fin_cases k <;> simp [f4, hφS_0]
      rw [map_zero, coeff_one_eval₂_PS_w1, hfV0, hpart, Finset.sum_biUnion hdisj, Fin.sum_univ_five,
        hf0, hf1, hf2, hf3, hf4, Finset.sum_singleton, Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at hc1
      have hc0 : PowerSeries.coeff 1 (fV bot4V) = d 1 := by simp [fV, show weightFin5 bot4V = 0 by decide, f4]
      have hc1v (k : Fin 4) : PowerSeries.coeff 1 (fV (singV k)) = d 2 := by
        simp [fV, show weightFin5 (singV k) = 1 by revert k; decide, f4]
      have hc2v (v : Vertex 4) (hv : weight v = 2) : PowerSeries.coeff 1 (fV v) = d 3 := by
        have hw2 : weightFin5 v = 2 := Fin.ext hv
        simp [fV, hw2, f4]
      have hc3v (q : Fin 4) : PowerSeries.coeff 1 (fV (lagW3 q)) = PowerSeries.coeff 1 φS := by
        simp [fV, show weightFin5 (lagW3 q) = 3 by revert q; decide]
      have hc4v : PowerSeries.coeff 1 (fV top4V) = 0 := by simp [fV, show weightFin5 top4V = 4 by decide]
      have h2sum : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2),
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P)) * PowerSeries.coeff 1 (fV v)) =
          (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2),
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) * d 3 := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v hv ↦ by rw [hc2v v (Finset.mem_filter.mp hv).2]
      simp only [hc0, hc1v, hc3v, hc4v, mul_zero, add_zero] at hc1
      rw [h2sum] at hc1
      dsimp only [h1]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      linear_combination hc1
  have h1' := hdir ![0, 0, 1, 0] rfl
  have h2' := hdir ![0, 0, 0, 1] rfl
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, mul_one, zero_add, add_zero] at h1' h2'
  constructor
  · linear_combination h1'.2 - (∑ q : Fin 4, h1 (lagW3 q)) * h1'.1
  · linear_combination h2'.2 - (∑ q : Fin 4, h1 (lagW3 q)) * h2'.1

private theorem vertex4_weight2_cases_z4 (w : Vertex 4) (hw : weight w = 2) :
    w = pairV 0 1 ∨ w = pairV 0 2 ∨ w = pairV 0 3 ∨
    w = pairV 1 2 ∨ w = pairV 1 3 ∨ w = pairV 2 3 := by
  revert w hw; decide

private def M2z4 (a b : Fin 5) : Cube.InitialVertex 4 :=
  ⟨fun k ↦ decide (k = a ∨ k = b), by revert a b; decide⟩

private def M3z4 (a b : Fin 5) : Cube.InitialVertex 4 :=
  if h : a < b then ⟨fun k ↦ decide (k ≠ a ∧ k ≠ b), by revert a b h; decide⟩ else singInitK 0

private theorem m1_zero_wt2_rowsA {g h1 : Vertex 4 → K} {c ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hh_lag : ∀ q : Fin 4, h1 (lagW3 q) = c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) q) :
    let val (i a b : Fin 5) : K := (LFormK g h1 i).coeff (Finsupp.single (M2z4 a b) 1)
    let p01 := pairV 0 1; let p03 := pairV 0 3; let p12 := pairV 1 2; let p23 := pairV 2 3
    (∀ i : Fin 5, val i 0 1 = match i with | 0 => h1 (singV 0) | 1 => h1 (singV 0) | _ => c * (-(ζ + 1)) * g p01) ∧
    (∀ i : Fin 5, val i 3 4 = match i with | 3 => h1 (singV 3) | 4 => h1 (singV 3) | _ => c * ζ * g p23) ∧
    (∀ i : Fin 5, val i 0 4 = match i with | 0 => h1 (singV 3) | 4 => h1 (singV 0) | _ => c * g p03) ∧
    (∀ i : Fin 5, val i 2 3 = match i with
      | 0 => c * (-g p12 - g p23) | 1 => c * (-g p12 - g p23)
      | 2 => h1 (singV 2) + c * (ζ * g p12 - g p23) | 3 => h1 (singV 2) + c * (ζ * g p12 - g p23)
      | 4 => c * ζ * g p12) ∧
    (∀ i : Fin 5, val i 1 2 = match i with
      | 0 => c * (-(ζ + 1)) * g p12 | 1 => h1 (singV 1) + c * (-g p01 - (ζ + 1) * g p12)
      | 2 => h1 (singV 1) + c * (-g p01 - (ζ + 1) * g p12) | 3 => c * (-g p01 - g p12)
      | 4 => c * (-g p01 - g p12)) := by
  intro val p01 p03 p12 p23
  have hζ2 : ζ ^ 2 = -(ζ + 1) := by linear_combination hζ
  let M2 := M2z4
  have hform (i a b : Fin 5) :
      val i a b =
        (if i = a ∨ i = b then h1 (Fin.removeNth i (M2 a b).val) else 0) -
        ∑ j ∈ Finset.univ.erase i,
          if j ≠ a ∧ j ≠ b then c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell i j) * g (Fin.removeNth j (M2 a b).val) else 0 := by
    dsimp only [val]; rw [coeff_LFormK_general]; congr 1
    · simp [M2, M2z4]
    · refine Finset.sum_congr rfl fun j _ ↦ by simp [M2, M2z4, hh_lag]
  -- Precompute key row formulas (using `ζ² = -ζ - 1`):
  have h01 (i : Fin 5) : val i 0 1 =
      match i with | 0 => h1 (singV 0) | 1 => h1 (singV 0) | _ => c * (-(ζ + 1)) * g p01 := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
        show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
        show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
        show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 0 (M2 0 1).val) = singV 0 by decide,
        show (Fin.removeNth 1 (M2 0 1).val) = singV 0 by decide,
        show (Fin.removeNth 2 (M2 0 1).val) = p01 by decide,
        show (Fin.removeNth 3 (M2 0 1).val) = p01 by decide,
        show (Fin.removeNth 4 (M2 0 1).val) = p01 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h34 (i : Fin 5) : val i 3 4 =
      match i with | 3 => h1 (singV 3) | 4 => h1 (singV 3) | _ => c * ζ * g p23 := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide,
        show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide,
        show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide,
        show (Fin.removeNth 3 (M2 3 4).val) = singV 3 by decide,
        show (Fin.removeNth 4 (M2 3 4).val) = singV 3 by decide,
        show (Fin.removeNth 0 (M2 3 4).val) = p23 by decide,
        show (Fin.removeNth 1 (M2 3 4).val) = p23 by decide,
        show (Fin.removeNth 2 (M2 3 4).val) = p23 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h04 (i : Fin 5) : val i 0 4 =
      match i with | 0 => h1 (singV 3) | 4 => h1 (singV 0) | _ => c * g p03 := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide,
        show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide,
        show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide,
        show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide,
        show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 0 (M2 0 4).val) = singV 3 by decide,
        show (Fin.removeNth 4 (M2 0 4).val) = singV 0 by decide,
        show (Fin.removeNth 1 (M2 0 4).val) = p03 by decide,
        show (Fin.removeNth 2 (M2 0 4).val) = p03 by decide,
        show (Fin.removeNth 3 (M2 0 4).val) = p03 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h23 (i : Fin 5) : val i 2 3 =
      match i with
      | 0 => c * (-g p12 - g p23)
      | 1 => c * (-g p12 - g p23)
      | 2 => h1 (singV 2) + c * (ζ * g p12 - g p23)
      | 3 => h1 (singV 2) + c * (ζ * g p12 - g p23)
      | 4 => c * ζ * g p12 := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 4 = 3 by decide,
        show ell 1 0 = 0 by decide, show ell 1 4 = 3 by decide,
        show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide, show ell 2 4 = 3 by decide,
        show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide, show ell 3 4 = 3 by decide,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide,
        show (Fin.removeNth 2 (M2 2 3).val) = singV 2 by decide,
        show (Fin.removeNth 3 (M2 2 3).val) = singV 2 by decide,
        show (Fin.removeNth 0 (M2 2 3).val) = p12 by decide,
        show (Fin.removeNth 1 (M2 2 3).val) = p12 by decide,
        show (Fin.removeNth 4 (M2 2 3).val) = p23 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h12 (i : Fin 5) : val i 1 2 =
      match i with
      | 0 => c * (-(ζ + 1)) * g p12
      | 1 => h1 (singV 1) + c * (-g p01 - (ζ + 1) * g p12)
      | 2 => h1 (singV 1) + c * (-g p01 - (ζ + 1) * g p12)
      | 3 => c * (-g p01 - g p12)
      | 4 => c * (-g p01 - g p12) := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 0 = 0 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
        show ell 2 0 = 0 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
        show ell 3 0 = 0 by decide, show ell 3 4 = 3 by decide,
        show ell 4 0 = 0 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 1 (M2 1 2).val) = singV 1 by decide,
        show (Fin.removeNth 2 (M2 1 2).val) = singV 1 by decide,
        show (Fin.removeNth 0 (M2 1 2).val) = p01 by decide,
        show (Fin.removeNth 3 (M2 1 2).val) = p12 by decide,
        show (Fin.removeNth 4 (M2 1 2).val) = p12 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  exact ⟨h01, h34, h04, h23, h12⟩

private theorem m1_zero_wt2_rowsB {g h1 : Vertex 4 → K} {c ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hh_lag : ∀ q : Fin 4, h1 (lagW3 q) = c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) q) :
    let val (i a b : Fin 5) : K := (LFormK g h1 i).coeff (Finsupp.single (M2z4 a b) 1)
    let p01 := pairV 0 1; let p02 := pairV 0 2; let p03 := pairV 0 3
    let p12 := pairV 1 2; let p13 := pairV 1 3; let p23 := pairV 2 3
    (∀ i : Fin 5, val i 2 4 = match i with
      | 0 => c * (-g p13 - ζ * g p23) | 1 => c * (-g p13 - ζ * g p23)
      | 2 => h1 (singV 3) + c * ζ * (g p13 - g p23) | 3 => c * ζ * g p13
      | 4 => h1 (singV 2) + c * (ζ * g p13 - g p23)) ∧
    (∀ i : Fin 5, val i 0 2 = match i with
      | 0 => h1 (singV 1) + c * (-g p01 - (ζ + 1) * g p02) | 1 => c * (-(ζ + 1)) * g p02
      | 2 => h1 (singV 0) + c * (ζ + 1) * (g p01 - g p02) | 3 => c * ((ζ + 1) * g p01 - g p02)
      | 4 => c * ((ζ + 1) * g p01 - g p02)) ∧
    (∀ i : Fin 5, val i 0 3 = match i with
      | 0 => h1 (singV 2) + c * (ζ * g p02 - g p03) | 1 => c * ((ζ + 1) * g p02 - g p03)
      | 2 => c * ((ζ + 1) * g p02 - g p03) | 3 => h1 (singV 0) + c * (g p02 - g p03)
      | 4 => c * g p02) ∧
    (∀ i : Fin 5, val i 1 4 = match i with
      | 0 => c * g p13 | 1 => h1 (singV 3) + c * (-g p03 + g p13)
      | 2 => c * (-g p03 - ζ * g p13) | 3 => c * (-g p03 - ζ * g p13)
      | 4 => h1 (singV 1) + c * (-g p03 - (ζ + 1) * g p13)) ∧
    (∀ i : Fin 5, val i 1 3 = match i with
      | 0 => c * ((ζ + 1) * g p12 - g p13) | 1 => h1 (singV 2) + c * (-g p02 + (ζ + 1) * g p12 - g p13)
      | 2 => c * (-g p02 - g p13) | 3 => h1 (singV 1) + c * (-g p02 - ζ * g p12 - g p13)
      | 4 => c * (-g p02 - ζ * g p12)) := by
  intro val p01 p02 p03 p12 p13 p23
  have hζ2 : ζ ^ 2 = -(ζ + 1) := by linear_combination hζ
  let M2 := M2z4
  have hform (i a b : Fin 5) :
      val i a b =
        (if i = a ∨ i = b then h1 (Fin.removeNth i (M2 a b).val) else 0) -
        ∑ j ∈ Finset.univ.erase i,
          if j ≠ a ∧ j ≠ b then c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell i j) * g (Fin.removeNth j (M2 a b).val) else 0 := by
    dsimp only [val]; rw [coeff_LFormK_general]; congr 1
    · simp [M2, M2z4]
    · refine Finset.sum_congr rfl fun j _ ↦ by simp [M2, M2z4, hh_lag]
  have h24 (i : Fin 5) : val i 2 4 =
      match i with
      | 0 => c * (-g p13 - ζ * g p23)
      | 1 => c * (-g p13 - ζ * g p23)
      | 2 => h1 (singV 3) + c * ζ * (g p13 - g p23)
      | 3 => c * ζ * g p13
      | 4 => h1 (singV 2) + c * (ζ * g p13 - g p23) := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 3 = 2 by decide,
        show ell 1 0 = 0 by decide, show ell 1 3 = 2 by decide,
        show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide,
        show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 2 (M2 2 4).val) = singV 3 by decide,
        show (Fin.removeNth 4 (M2 2 4).val) = singV 2 by decide,
        show (Fin.removeNth 0 (M2 2 4).val) = p13 by decide,
        show (Fin.removeNth 1 (M2 2 4).val) = p13 by decide,
        show (Fin.removeNth 3 (M2 2 4).val) = p23 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h02 (i : Fin 5) : val i 0 2 =
      match i with
      | 0 => h1 (singV 1) + c * (-g p01 - (ζ + 1) * g p02)
      | 1 => c * (-(ζ + 1)) * g p02
      | 2 => h1 (singV 0) + c * (ζ + 1) * (g p01 - g p02)
      | 3 => c * ((ζ + 1) * g p01 - g p02)
      | 4 => c * ((ζ + 1) * g p01 - g p02) := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
        show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
        show ell 3 1 = 1 by decide, show ell 3 4 = 3 by decide,
        show ell 4 1 = 1 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 0 (M2 0 2).val) = singV 1 by decide,
        show (Fin.removeNth 2 (M2 0 2).val) = singV 0 by decide,
        show (Fin.removeNth 1 (M2 0 2).val) = p01 by decide,
        show (Fin.removeNth 3 (M2 0 2).val) = p02 by decide,
        show (Fin.removeNth 4 (M2 0 2).val) = p02 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h03 (i : Fin 5) : val i 0 3 =
      match i with
      | 0 => h1 (singV 2) + c * (ζ * g p02 - g p03)
      | 1 => c * ((ζ + 1) * g p02 - g p03)
      | 2 => c * ((ζ + 1) * g p02 - g p03)
      | 3 => h1 (singV 0) + c * (g p02 - g p03)
      | 4 => c * g p02 := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 4 = 3 by decide,
        show ell 1 2 = 1 by decide, show ell 1 4 = 3 by decide,
        show ell 2 1 = 1 by decide, show ell 2 4 = 3 by decide,
        show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
        show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide,
        show (Fin.removeNth 0 (M2 0 3).val) = singV 2 by decide,
        show (Fin.removeNth 3 (M2 0 3).val) = singV 0 by decide,
        show (Fin.removeNth 1 (M2 0 3).val) = p02 by decide,
        show (Fin.removeNth 2 (M2 0 3).val) = p02 by decide,
        show (Fin.removeNth 4 (M2 0 3).val) = p03 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h14 (i : Fin 5) : val i 1 4 =
      match i with
      | 0 => c * g p13
      | 1 => h1 (singV 3) + c * (-g p03 + g p13)
      | 2 => c * (-g p03 - ζ * g p13)
      | 3 => c * (-g p03 - ζ * g p13)
      | 4 => h1 (singV 1) + c * (-g p03 - (ζ + 1) * g p13) := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide,
        show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide,
        show ell 2 0 = 0 by decide, show ell 2 3 = 2 by decide,
        show ell 3 0 = 0 by decide, show ell 3 2 = 2 by decide,
        show ell 4 0 = 0 by decide, show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 1 (M2 1 4).val) = singV 3 by decide,
        show (Fin.removeNth 4 (M2 1 4).val) = singV 1 by decide,
        show (Fin.removeNth 0 (M2 1 4).val) = p03 by decide,
        show (Fin.removeNth 2 (M2 1 4).val) = p13 by decide,
        show (Fin.removeNth 3 (M2 1 4).val) = p13 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h13 (i : Fin 5) : val i 1 3 =
      match i with
      | 0 => c * ((ζ + 1) * g p12 - g p13)
      | 1 => h1 (singV 2) + c * (-g p02 + (ζ + 1) * g p12 - g p13)
      | 2 => c * (-g p02 - g p13)
      | 3 => h1 (singV 1) + c * (-g p02 - ζ * g p12 - g p13)
      | 4 => c * (-g p02 - ζ * g p12) := by
    rw [hform]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 2 = 1 by decide, show ell 0 4 = 3 by decide,
        show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 4 = 3 by decide,
        show ell 2 0 = 0 by decide, show ell 2 4 = 3 by decide,
        show ell 3 0 = 0 by decide, show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
        show ell 4 0 = 0 by decide, show ell 4 2 = 2 by decide,
        show (Fin.removeNth 1 (M2 1 3).val) = singV 2 by decide,
        show (Fin.removeNth 3 (M2 1 3).val) = singV 1 by decide,
        show (Fin.removeNth 0 (M2 1 3).val) = p02 by decide,
        show (Fin.removeNth 2 (M2 1 3).val) = p12 by decide,
        show (Fin.removeNth 4 (M2 1 3).val) = p13 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  exact ⟨h24, h02, h03, h14, h13⟩

/-- Weight-2 `M₁ = 0` kill for ANY non-constant `s : Fin 5 → K`: -/
private theorem m1_zero_wt2_of_nonconst_s {g h1 : Vertex 4 → K}
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL : ∀ i : Fin 5, LFormK g h1 i = C (s i) * L₀)
    {c ζ : K} (hc_ne : c ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hh_lag : ∀ q : Fin 4, h1 (lagW3 q) = c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) q)
    (hnonconst : ¬ (s 0 = s 1 ∧ s 1 = s 2 ∧ s 2 = s 3 ∧ s 3 = s 4)) :
    (∀ k : Fin 4, h1 (singV k) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → g v = 0) := by
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hζ1_ne : ζ + 1 ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination hζ - ζ * h0)
  obtain ⟨h01, h34, h04, h23, h12⟩ := m1_zero_wt2_rowsA (g := g) hζ hh_lag
  obtain ⟨h24, h02, h03, h14, h13⟩ := m1_zero_wt2_rowsB (g := g) hζ hh_lag
  dsimp only at h01 h34 h04 h23 h12 h24 h02 h03 h14 h13
  set p01 := pairV 0 1; set p02 := pairV 0 2; set p03 := pairV 0 3
  set p12 := pairV 1 2; set p13 := pairV 1 3; set p23 := pairV 2 3
  let val (i a b : Fin 5) : K := (LFormK g h1 i).coeff (Finsupp.single (M2z4 a b) 1)
  have hval_eq (i a b : Fin 5) : val i a b = s i * L₀.coeff (Finsupp.single (M2z4 a b) 1) := by
    dsimp only [val]; rw [hL i, coeff_C_mul]
  have hkill_M (a b : Fin 5) (i₁ i₂ : Fin 5) (hsne : s i₁ ≠ s i₂)
      (heq : val i₁ a b = val i₂ a b) :
      ∀ i : Fin 5, val i a b = 0 := by
    rw [hval_eq i₁ a b, hval_eq i₂ a b] at heq
    have hfac : (s i₁ - s i₂) * L₀.coeff (Finsupp.single (M2z4 a b) 1) = 0 := by linear_combination heq
    have hc0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hsne)
    intro i; rw [hval_eq i a b, hc0, mul_zero]
  have hkill_zero (a b : Fin 5) (i₀ : Fin 5) (hsi₀ : s i₀ ≠ 0) (hv0 : val i₀ a b = 0) :
      ∀ i : Fin 5, val i a b = 0 := by
    rw [hval_eq i₀ a b] at hv0
    have hc0 := (mul_eq_zero.mp hv0).resolve_left hsi₀
    intro i; rw [hval_eq i a b, hc0, mul_zero]
  change ∀ i : Fin 5, val i 0 1 = _ at h01; change ∀ i : Fin 5, val i 3 4 = _ at h34
  change ∀ i : Fin 5, val i 0 4 = _ at h04; change ∀ i : Fin 5, val i 2 3 = _ at h23
  change ∀ i : Fin 5, val i 1 2 = _ at h12; change ∀ i : Fin 5, val i 2 4 = _ at h24
  change ∀ i : Fin 5, val i 0 2 = _ at h02; change ∀ i : Fin 5, val i 0 3 = _ at h03
  change ∀ i : Fin 5, val i 1 4 = _ at h14; change ∀ i : Fin 5, val i 1 3 = _ at h13
  -- Helper: finish once all 4 `h1(singV)` and all 6 `g(pairV)` are 0!
  have hfinish (hs0 : h1 (singV 0) = 0) (hs1 : h1 (singV 1) = 0) (hs2 : h1 (singV 2) = 0) (hs3 : h1 (singV 3) = 0)
      (hg01 : g p01 = 0) (hg02 : g p02 = 0) (hg03 : g p03 = 0)
      (hg12 : g p12 = 0) (hg13 : g p13 = 0) (hg23 : g p23 = 0) :
      (∀ k : Fin 4, h1 (singV k) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → g v = 0) :=
    ⟨fun k ↦ by fin_cases k <;> assumption,
     fun v hv ↦ by rcases vertex4_weight2_cases_z4 v hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  have hcases : s 0 ≠ s 1 ∨ s 1 ≠ s 2 ∨ s 2 ≠ s 3 ∨ s 3 ≠ s 4 := by
    by_contra hall; push Not at hall; exact hnonconst hall
  rcases hcases with hne01 | hne12 | hne23 | hne34
  · -- Case `s 0 ≠ s 1`: kills `01, 23, 24, 34` immediately!
    have k01 := hkill_M 0 1 0 1 hne01 (by rw [h01 0, h01 1]; try rfl)
    have k23 := hkill_M 2 3 0 1 hne01 (by rw [h23 0, h23 1]; try rfl)
    have k24 := hkill_M 2 4 0 1 hne01 (by rw [h24 0, h24 1]; try rfl)
    have k34 := hkill_M 3 4 0 1 hne01 (by rw [h34 0, h34 1]; try rfl)
    have hs0 : h1 (singV 0) = 0 := by simpa [h01 0] using k01 0
    have hg01 : g p01 = 0 := by
      have h := k01 2; rw [h01 2] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc_ne (neg_ne_zero.mpr hζ1_ne))
    have hs3 : h1 (singV 3) = 0 := by simpa [h34 3] using k34 3
    have hg23 : g p23 = 0 := by
      have h := k34 0; rw [h34 0] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc_ne hζ_ne)
    have hg12 : g p12 = 0 := by
      have h := k23 4; rw [h23 4] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc_ne hζ_ne)
    have hs2 : h1 (singV 2) = 0 := by
      have h := k23 2; rw [h23 2, hg12, hg23] at h; simpa using h
    have hg13 : g p13 = 0 := by
      have h := k24 3; rw [h24 3] at h
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc_ne hζ_ne)
    by_cases hs0_nz : s 0 ≠ 0
    · have k04 := hkill_zero 0 4 0 hs0_nz (by rw [h04 0]; exact hs3)
      have hg03 : g p03 = 0 := (mul_eq_zero.mp (by simpa [h04 1] using k04 1)).resolve_left hc_ne
      have k14 := hkill_zero 1 4 0 hs0_nz (by rw [h14 0]; try dsimp only; rw [hg13, mul_zero])
      have hs1 : h1 (singV 1) = 0 := by
        have h := k14 4; rw [h14 4, hg03, hg13] at h; simpa using h
      have k02 := hkill_M 0 2 0 1 hne01 (by rw [h02 0, h02 1, hs1, hg01]; ring)
      have hg02 : g p02 = 0 := by
        have h := k02 1; rw [h02 1] at h
        exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc_ne (neg_ne_zero.mpr hζ1_ne))
      exact hfinish hs0 hs1 hs2 hs3 hg01 hg02 hg03 hg12 hg13 hg23
    · push Not at hs0_nz
      have h03_0 : val 0 0 3 = 0 := by rw [hval_eq 0, hs0_nz, zero_mul]
      have h02_0 : val 0 0 2 = 0 := by rw [hval_eq 0, hs0_nz, zero_mul]
      by_cases hs4_nz : s 4 ≠ 0
      · have k04 := hkill_zero 0 4 4 hs4_nz (by rw [h04 4]; exact hs0)
        have hg03 : g p03 = 0 := (mul_eq_zero.mp (by simpa [h04 1] using k04 1)).resolve_left hc_ne
        have hg02 : g p02 = 0 := by
          rw [h03 0, hs2, hg03] at h03_0
          exact (mul_eq_zero.mp (by linear_combination h03_0)).resolve_left (mul_ne_zero hc_ne hζ_ne)
        have hs1 : h1 (singV 1) = 0 := by rw [h02 0, hg01, hg02] at h02_0; simpa using h02_0
        exact hfinish hs0 hs1 hs2 hs3 hg01 hg02 hg03 hg12 hg13 hg23
      · push Not at hs4_nz
        have h03_4 : val 4 0 3 = 0 := by rw [hval_eq 4, hs4_nz, zero_mul]
        have hg02 : g p02 = 0 := (mul_eq_zero.mp (by simpa [h03 4] using h03_4)).resolve_left hc_ne
        have hg03 : g p03 = 0 := by
          rw [h03 0, hs2, hg02] at h03_0
          exact (mul_eq_zero.mp (by linear_combination -h03_0)).resolve_left hc_ne
        have hs1 : h1 (singV 1) = 0 := by rw [h02 0, hg01, hg02] at h02_0; simpa using h02_0
        exact hfinish hs0 hs1 hs2 hs3 hg01 hg02 hg03 hg12 hg13 hg23
  · -- Case `s 1 ≠ s 2`: kills `03, 04, 12, 34` immediately!
    have k03 := hkill_M 0 3 1 2 hne12 (by rw [h03 1, h03 2]; try rfl)
    have k04 := hkill_M 0 4 1 2 hne12 (by rw [h04 1, h04 2]; try rfl)
    have k12 := hkill_M 1 2 1 2 hne12 (by rw [h12 1, h12 2]; try rfl)
    have k34 := hkill_M 3 4 1 2 hne12 (by rw [h34 1, h34 2]; try rfl)
    have hs3 : h1 (singV 3) = 0 := by simpa [h04 0] using k04 0
    have hs0 : h1 (singV 0) = 0 := by simpa [h04 4] using k04 4
    have hg03 : g p03 = 0 := (mul_eq_zero.mp (by simpa [h04 1] using k04 1)).resolve_left hc_ne
    have hg02 : g p02 = 0 := (mul_eq_zero.mp (by simpa [h03 4] using k03 4)).resolve_left hc_ne
    have hs2 : h1 (singV 2) = 0 := by
      have h := k03 0; rw [h03 0, hg02, hg03] at h; simpa using h
    have hg23 : g p23 = 0 := (mul_eq_zero.mp (by simpa [h34 0] using k34 0)).resolve_left (mul_ne_zero hc_ne hζ_ne)
    have hg12 : g p12 = 0 := (mul_eq_zero.mp (by simpa [h12 0] using k12 0)).resolve_left (mul_ne_zero hc_ne (neg_ne_zero.mpr hζ1_ne))
    have hg01 : g p01 = 0 := by
      have h := k12 3; rw [h12 3, hg12] at h
      exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hs1 : h1 (singV 1) = 0 := by
      have h := k12 1; rw [h12 1, hg01, hg12] at h; simpa using h
    have k13 := hkill_M 1 3 1 2 hne12 (by rw [h13 1, h13 2, hs2, hg02, hg12]; ring)
    have hg13 : g p13 = 0 := by
      have h := k13 2; rw [h13 2, hg02] at h
      exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    exact hfinish hs0 hs1 hs2 hs3 hg01 hg02 hg03 hg12 hg13 hg23
  · -- Case `s 2 ≠ s 3`: kills `01, 04, 14, 23` immediately!
    have k01 := hkill_M 0 1 2 3 hne23 (by rw [h01 2, h01 3]; try rfl)
    have k04 := hkill_M 0 4 2 3 hne23 (by rw [h04 2, h04 3]; try rfl)
    have k14 := hkill_M 1 4 2 3 hne23 (by rw [h14 2, h14 3]; try rfl)
    have k23 := hkill_M 2 3 2 3 hne23 (by rw [h23 2, h23 3]; try rfl)
    have hs0 : h1 (singV 0) = 0 := by simpa [h01 0] using k01 0
    have hg01 : g p01 = 0 := (mul_eq_zero.mp (by simpa [h01 2] using k01 2)).resolve_left (mul_ne_zero hc_ne (neg_ne_zero.mpr hζ1_ne))
    have hs3 : h1 (singV 3) = 0 := by simpa [h04 0] using k04 0
    have hg03 : g p03 = 0 := (mul_eq_zero.mp (by simpa [h04 1] using k04 1)).resolve_left hc_ne
    have hg13 : g p13 = 0 := (mul_eq_zero.mp (by simpa [h14 0] using k14 0)).resolve_left hc_ne
    have hs1 : h1 (singV 1) = 0 := by
      have h := k14 4; rw [h14 4, hg03, hg13] at h; simpa using h
    have hg12 : g p12 = 0 := (mul_eq_zero.mp (by simpa [h23 4] using k23 4)).resolve_left (mul_ne_zero hc_ne hζ_ne)
    have hg23 : g p23 = 0 := by
      have h := k23 0; rw [h23 0, hg12] at h
      exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hs2 : h1 (singV 2) = 0 := by
      have h := k23 2; rw [h23 2, hg12, hg23] at h; simpa using h
    have k13 := hkill_M 1 3 2 3 hne23 (by rw [h13 2, h13 3, hs1, hg12, hg13]; ring)
    have hg02 : g p02 = 0 := by
      have h := k13 2; rw [h13 2, hg13] at h
      exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    exact hfinish hs0 hs1 hs2 hs3 hg01 hg02 hg03 hg12 hg13 hg23
  · -- Case `s 3 ≠ s 4`: kills `01, 02, 12, 34` immediately!
    have k01 := hkill_M 0 1 3 4 hne34 (by rw [h01 3, h01 4]; try rfl)
    have k02 := hkill_M 0 2 3 4 hne34 (by rw [h02 3, h02 4]; try rfl)
    have k12 := hkill_M 1 2 3 4 hne34 (by rw [h12 3, h12 4]; try rfl)
    have k34 := hkill_M 3 4 3 4 hne34 (by rw [h34 3, h34 4]; try rfl)
    have hs0 : h1 (singV 0) = 0 := by simpa [h01 0] using k01 0
    have hg01 : g p01 = 0 := (mul_eq_zero.mp (by simpa [h01 2] using k01 2)).resolve_left (mul_ne_zero hc_ne (neg_ne_zero.mpr hζ1_ne))
    have hs3 : h1 (singV 3) = 0 := by simpa [h34 3] using k34 3
    have hg23 : g p23 = 0 := (mul_eq_zero.mp (by simpa [h34 0] using k34 0)).resolve_left (mul_ne_zero hc_ne hζ_ne)
    have hg02 : g p02 = 0 := (mul_eq_zero.mp (by simpa [h02 1] using k02 1)).resolve_left (mul_ne_zero hc_ne (neg_ne_zero.mpr hζ1_ne))
    have hs1 : h1 (singV 1) = 0 := by
      have h := k02 0; rw [h02 0, hg01, hg02] at h; simpa using h
    have hg12 : g p12 = 0 := (mul_eq_zero.mp (by simpa [h12 0] using k12 0)).resolve_left (mul_ne_zero hc_ne (neg_ne_zero.mpr hζ1_ne))
    by_cases hs4_nz : s 4 ≠ 0
    · have k04 := hkill_zero 0 4 4 hs4_nz (by rw [h04 4]; exact hs0)
      have hg03 : g p03 = 0 := (mul_eq_zero.mp (by simpa [h04 1] using k04 1)).resolve_left hc_ne
      have k03 := hkill_zero 0 3 4 hs4_nz (by rw [h03 4]; try dsimp only; rw [hg02, mul_zero])
      have hs2 : h1 (singV 2) = 0 := by
        have h := k03 0; rw [h03 0, hg02, hg03] at h; simpa using h
      have k24 := hkill_M 2 4 3 4 hne34 (by rw [h24 3, h24 4, hs2, hg23]; ring)
      have hg13 : g p13 = 0 := (mul_eq_zero.mp (by simpa [h24 3] using k24 3)).resolve_left (mul_ne_zero hc_ne hζ_ne)
      exact hfinish hs0 hs1 hs2 hs3 hg01 hg02 hg03 hg12 hg13 hg23
    · push Not at hs4_nz
      have h14_4 : val 4 1 4 = 0 := by rw [hval_eq 4, hs4_nz, zero_mul]
      have h24_4 : val 4 2 4 = 0 := by rw [hval_eq 4, hs4_nz, zero_mul]
      by_cases hs0_nz : s 0 ≠ 0
      · have k04 := hkill_zero 0 4 0 hs0_nz (by rw [h04 0]; exact hs3)
        have hg03 : g p03 = 0 := (mul_eq_zero.mp (by simpa [h04 1] using k04 1)).resolve_left hc_ne
        have hg13 : g p13 = 0 := by
          rw [h14 4, hs1, hg03] at h14_4
          exact (mul_eq_zero.mp (by linear_combination -h14_4)).resolve_left (mul_ne_zero hc_ne hζ1_ne)
        have hs2 : h1 (singV 2) = 0 := by rw [h24 4, hg13, hg23] at h24_4; simpa using h24_4
        exact hfinish hs0 hs1 hs2 hs3 hg01 hg02 hg03 hg12 hg13 hg23
      · push Not at hs0_nz
        have h14_0 : val 0 1 4 = 0 := by rw [hval_eq 0, hs0_nz, zero_mul]
        have hg13 : g p13 = 0 := (mul_eq_zero.mp (by simpa [h14 0] using h14_0)).resolve_left hc_ne
        have hg03 : g p03 = 0 := by
          rw [h14 4, hs1, hg13] at h14_4
          exact (mul_eq_zero.mp (by linear_combination -h14_4)).resolve_left hc_ne
        have hs2 : h1 (singV 2) = 0 := by rw [h24 4, hg13, hg23] at h24_4; simpa using h24_4
        exact hfinish hs0 hs1 hs2 hs3 hg01 hg02 hg03 hg12 hg13 hg23


private theorem m1_zero_wt3_rowsA {g h1 : Vertex 4 → K} {c ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hh_lag : ∀ q : Fin 4, h1 (lagW3 q) = c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) q) :
    let val (i a b : Fin 5) : K := (LFormK g h1 i).coeff (Finsupp.single (M3z4 a b) 1)
    let p01 := pairV 0 1; let p12 := pairV 1 2; let p13 := pairV 1 3; let p23 := pairV 2 3
    (∀ i : Fin 5, val i 0 1 = match i with | 0 => -c * g (lagW3 0) | 1 => -c * g (lagW3 0) | _ => h1 p23 + c * ζ * g (lagW3 0)) ∧
    (∀ i : Fin 5, val i 3 4 = match i with | 3 => -c * g (lagW3 3) | 4 => -c * g (lagW3 3) | _ => h1 p01 - c * (ζ + 1) * g (lagW3 3)) ∧
    (∀ i : Fin 5, val i 0 4 = match i with | 0 => -c * g (lagW3 0) | 4 => -c * g (lagW3 3) | _ => h1 p12 - c * (g (lagW3 0) + g (lagW3 3))) ∧
    (∀ i : Fin 5, val i 0 2 = match i with
      | 0 => c * (ζ + 1) * g (lagW3 0) | 1 => h1 p23 + c * ((ζ + 1) * g (lagW3 0) - g (lagW3 1))
      | 2 => -c * g (lagW3 1) | _ => h1 p13 + c * (-ζ * g (lagW3 0) - g (lagW3 1))) ∧
    (∀ i : Fin 5, val i 0 3 = match i with
      | 0 => -c * ζ * g (lagW3 0) | 1 => h1 p13 + c * (-ζ * g (lagW3 0) - g (lagW3 2))
      | 2 => h1 p13 + c * (-ζ * g (lagW3 0) - g (lagW3 2)) | 3 => -c * g (lagW3 2)
      | 4 => h1 p12 + c * (-g (lagW3 0) - g (lagW3 2))) := by
  intro val p01 p12 p13 p23
  have hζ2 : ζ ^ 2 = -(ζ + 1) := by linear_combination hζ
  let M3 := M3z4
  have hform (i a b : Fin 5) (hab : a < b) :
      val i a b =
        (if i ≠ a ∧ i ≠ b then h1 (Fin.removeNth i (M3 a b).val) else 0) -
        ∑ j ∈ Finset.univ.erase i,
          if j = a ∨ j = b then c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell i j) * g (Fin.removeNth j (M3 a b).val) else 0 := by
    dsimp only [val]; rw [coeff_LFormK_general]; congr 1
    · simp [M3, M3z4, hab]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : ((M3 a b).val j = false) ↔ (j = a ∨ j = b) := by
        simp only [M3, M3z4, dif_pos hab, decide_eq_false_iff_not, not_and_or, not_ne_iff]
      by_cases h : j = a ∨ j = b
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, hh_lag]
      · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]
  have h01 (i : Fin 5) : val i 0 1 =
      match i with
      | 0 => -c * g (lagW3 0)
      | 1 => -c * g (lagW3 0)
      | _ => h1 p23 + c * ζ * g (lagW3 0) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 1 0 = 0 by decide,
        show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide,
        show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide,
        show (Fin.removeNth 0 (M3 0 1).val) = lagW3 0 by decide,
        show (Fin.removeNth 1 (M3 0 1).val) = lagW3 0 by decide,
        show (Fin.removeNth 2 (M3 0 1).val) = p23 by decide,
        show (Fin.removeNth 3 (M3 0 1).val) = p23 by decide,
        show (Fin.removeNth 4 (M3 0 1).val) = p23 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h34 (i : Fin 5) : val i 3 4 =
      match i with
      | 3 => -c * g (lagW3 3)
      | 4 => -c * g (lagW3 3)
      | _ => h1 p01 - c * (ζ + 1) * g (lagW3 3) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
        show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
        show ell 3 4 = 3 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 3 (M3 3 4).val) = lagW3 3 by decide,
        show (Fin.removeNth 4 (M3 3 4).val) = lagW3 3 by decide,
        show (Fin.removeNth 0 (M3 3 4).val) = p01 by decide,
        show (Fin.removeNth 1 (M3 3 4).val) = p01 by decide,
        show (Fin.removeNth 2 (M3 3 4).val) = p01 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h04 (i : Fin 5) : val i 0 4 =
      match i with
      | 0 => -c * g (lagW3 0)
      | 4 => -c * g (lagW3 3)
      | _ => h1 p12 - c * (g (lagW3 0) + g (lagW3 3)) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 4 = 3 by decide, show ell 4 0 = 0 by decide,
        show ell 1 0 = 0 by decide, show ell 1 4 = 3 by decide,
        show ell 2 0 = 0 by decide, show ell 2 4 = 3 by decide,
        show ell 3 0 = 0 by decide, show ell 3 4 = 3 by decide,
        show (Fin.removeNth 0 (M3 0 4).val) = lagW3 3 by decide,
        show (Fin.removeNth 4 (M3 0 4).val) = lagW3 0 by decide,
        show (Fin.removeNth 1 (M3 0 4).val) = p12 by decide,
        show (Fin.removeNth 2 (M3 0 4).val) = p12 by decide,
        show (Fin.removeNth 3 (M3 0 4).val) = p12 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h02 (i : Fin 5) : val i 0 2 =
      match i with
      | 0 => c * (ζ + 1) * g (lagW3 0)
      | 1 => h1 p23 + c * ((ζ + 1) * g (lagW3 0) - g (lagW3 1))
      | 2 => -c * g (lagW3 1)
      | _ => h1 p13 + c * (-ζ * g (lagW3 0) - g (lagW3 1)) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 2 = 1 by decide, show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide,
        show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 3 2 = 2 by decide,
        show ell 4 0 = 0 by decide, show ell 4 2 = 2 by decide,
        show (Fin.removeNth 0 (M3 0 2).val) = lagW3 1 by decide,
        show (Fin.removeNth 2 (M3 0 2).val) = lagW3 0 by decide,
        show (Fin.removeNth 1 (M3 0 2).val) = p23 by decide,
        show (Fin.removeNth 3 (M3 0 2).val) = p13 by decide,
        show (Fin.removeNth 4 (M3 0 2).val) = p13 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h03 (i : Fin 5) : val i 0 3 =
      match i with
      | 0 => -c * ζ * g (lagW3 0)
      | 1 => h1 p13 + c * (-ζ * g (lagW3 0) - g (lagW3 2))
      | 2 => h1 p13 + c * (-ζ * g (lagW3 0) - g (lagW3 2))
      | 3 => -c * g (lagW3 2)
      | 4 => h1 p12 + c * (-g (lagW3 0) - g (lagW3 2)) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 3 = 2 by decide, show ell 1 0 = 0 by decide, show ell 1 3 = 2 by decide,
        show ell 2 0 = 0 by decide, show ell 2 3 = 2 by decide, show ell 3 0 = 0 by decide,
        show ell 4 0 = 0 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 0 (M3 0 3).val) = lagW3 2 by decide,
        show (Fin.removeNth 3 (M3 0 3).val) = lagW3 0 by decide,
        show (Fin.removeNth 1 (M3 0 3).val) = p13 by decide,
        show (Fin.removeNth 2 (M3 0 3).val) = p13 by decide,
        show (Fin.removeNth 4 (M3 0 3).val) = p12 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  exact ⟨h01, h34, h04, h02, h03⟩

private theorem m1_zero_wt3_rowsB {g h1 : Vertex 4 → K} {c ζ : K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hh_lag : ∀ q : Fin 4, h1 (lagW3 q) = c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) q) :
    let val (i a b : Fin 5) : K := (LFormK g h1 i).coeff (Finsupp.single (M3z4 a b) 1)
    let p01 := pairV 0 1; let p02 := pairV 0 2; let p03 := pairV 0 3
    let p12 := pairV 1 2; let p13 := pairV 1 3; let p23 := pairV 2 3
    (∀ i : Fin 5, val i 1 2 = match i with
      | 0 => h1 p23 + c * ζ * g (lagW3 1) | 1 => c * (ζ + 1) * g (lagW3 1)
      | 2 => c * (ζ + 1) * g (lagW3 1) | _ => h1 p03 + c * g (lagW3 1)) ∧
    (∀ i : Fin 5, val i 2 3 = match i with
      | 0 => h1 p03 + c * g (lagW3 2) | 1 => h1 p03 + c * g (lagW3 2)
      | 2 => -c * ζ * g (lagW3 2) | 3 => -c * ζ * g (lagW3 2)
      | 4 => h1 p01 - c * (ζ + 1) * g (lagW3 2)) ∧
    (∀ i : Fin 5, val i 1 4 = match i with
      | 0 => h1 p12 + c * (-g (lagW3 1) - g (lagW3 3)) | 1 => -c * g (lagW3 1)
      | 2 => h1 p02 + c * (-g (lagW3 1) + (ζ + 1) * g (lagW3 3))
      | 3 => h1 p02 + c * (-g (lagW3 1) + (ζ + 1) * g (lagW3 3))
      | 4 => c * (ζ + 1) * g (lagW3 3)) ∧
    (∀ i : Fin 5, val i 2 4 = match i with
      | 0 => h1 p02 + c * (-g (lagW3 2) + (ζ + 1) * g (lagW3 3))
      | 1 => h1 p02 + c * (-g (lagW3 2) + (ζ + 1) * g (lagW3 3))
      | 2 => -c * g (lagW3 2) | 3 => h1 p01 + c * (-g (lagW3 2) - ζ * g (lagW3 3))
      | 4 => -c * ζ * g (lagW3 3)) ∧
    (∀ i : Fin 5, val i 1 3 = match i with
      | 0 => h1 p13 + c * (-ζ * g (lagW3 1) - g (lagW3 2)) | 1 => -c * ζ * g (lagW3 1)
      | 2 => h1 p03 + c * (-ζ * g (lagW3 1) + (ζ + 1) * g (lagW3 2))
      | 3 => c * (ζ + 1) * g (lagW3 2) | 4 => h1 p02 + c * (-g (lagW3 1) + (ζ + 1) * g (lagW3 2))) := by
  intro val p01 p02 p03 p12 p13 p23
  have hζ2 : ζ ^ 2 = -(ζ + 1) := by linear_combination hζ
  let M3 := M3z4
  have hform (i a b : Fin 5) (hab : a < b) :
      val i a b =
        (if i ≠ a ∧ i ≠ b then h1 (Fin.removeNth i (M3 a b).val) else 0) -
        ∑ j ∈ Finset.univ.erase i,
          if j = a ∨ j = b then c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) (ell i j) * g (Fin.removeNth j (M3 a b).val) else 0 := by
    dsimp only [val]; rw [coeff_LFormK_general]; congr 1
    · simp [M3, M3z4, hab]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : ((M3 a b).val j = false) ↔ (j = a ∨ j = b) := by
        simp only [M3, M3z4, dif_pos hab, decide_eq_false_iff_not, not_and_or, not_ne_iff]
      by_cases h : j = a ∨ j = b
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, hh_lag]
      · rw [ite_eq_right (fun h' ↦ h (hiff.mp h')), ite_eq_right h]
  have h12 (i : Fin 5) : val i 1 2 =
      match i with
      | 0 => h1 p23 + c * ζ * g (lagW3 1)
      | 1 => c * (ζ + 1) * g (lagW3 1)
      | 2 => c * (ζ + 1) * g (lagW3 1)
      | _ => h1 p03 + c * g (lagW3 1) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 1 2 = 1 by decide, show ell 2 1 = 1 by decide,
        show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide,
        show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide,
        show (Fin.removeNth 1 (M3 1 2).val) = lagW3 1 by decide,
        show (Fin.removeNth 2 (M3 1 2).val) = lagW3 1 by decide,
        show (Fin.removeNth 0 (M3 1 2).val) = p23 by decide,
        show (Fin.removeNth 3 (M3 1 2).val) = p03 by decide,
        show (Fin.removeNth 4 (M3 1 2).val) = p03 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h23 (i : Fin 5) : val i 2 3 =
      match i with
      | 0 => h1 p03 + c * g (lagW3 2)
      | 1 => h1 p03 + c * g (lagW3 2)
      | 2 => -c * ζ * g (lagW3 2)
      | 3 => -c * ζ * g (lagW3 2)
      | 4 => h1 p01 - c * (ζ + 1) * g (lagW3 2) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide,
        show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide,
        show ell 2 3 = 2 by decide, show ell 3 2 = 2 by decide,
        show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 2 (M3 2 3).val) = lagW3 2 by decide,
        show (Fin.removeNth 3 (M3 2 3).val) = lagW3 2 by decide,
        show (Fin.removeNth 0 (M3 2 3).val) = p03 by decide,
        show (Fin.removeNth 1 (M3 2 3).val) = p03 by decide,
        show (Fin.removeNth 4 (M3 2 3).val) = p01 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h14 (i : Fin 5) : val i 1 4 =
      match i with
      | 0 => h1 p12 + c * (-g (lagW3 1) - g (lagW3 3))
      | 1 => -c * g (lagW3 1)
      | 2 => h1 p02 + c * (-g (lagW3 1) + (ζ + 1) * g (lagW3 3))
      | 3 => h1 p02 + c * (-g (lagW3 1) + (ζ + 1) * g (lagW3 3))
      | 4 => c * (ζ + 1) * g (lagW3 3) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 4 = 3 by decide, show ell 1 4 = 3 by decide,
        show ell 2 1 = 1 by decide, show ell 2 4 = 3 by decide,
        show ell 3 1 = 1 by decide, show ell 3 4 = 3 by decide, show ell 4 1 = 1 by decide,
        show (Fin.removeNth 1 (M3 1 4).val) = lagW3 3 by decide,
        show (Fin.removeNth 4 (M3 1 4).val) = lagW3 1 by decide,
        show (Fin.removeNth 0 (M3 1 4).val) = p12 by decide,
        show (Fin.removeNth 2 (M3 1 4).val) = p02 by decide,
        show (Fin.removeNth 3 (M3 1 4).val) = p02 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h24 (i : Fin 5) : val i 2 4 =
      match i with
      | 0 => h1 p02 + c * (-g (lagW3 2) + (ζ + 1) * g (lagW3 3))
      | 1 => h1 p02 + c * (-g (lagW3 2) + (ζ + 1) * g (lagW3 3))
      | 2 => -c * g (lagW3 2)
      | 3 => h1 p01 + c * (-g (lagW3 2) - ζ * g (lagW3 3))
      | 4 => -c * ζ * g (lagW3 3) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 2 = 1 by decide, show ell 0 4 = 3 by decide,
        show ell 1 2 = 1 by decide, show ell 1 4 = 3 by decide, show ell 2 4 = 3 by decide,
        show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide, show ell 4 2 = 2 by decide,
        show (Fin.removeNth 2 (M3 2 4).val) = lagW3 3 by decide,
        show (Fin.removeNth 4 (M3 2 4).val) = lagW3 2 by decide,
        show (Fin.removeNth 0 (M3 2 4).val) = p02 by decide,
        show (Fin.removeNth 1 (M3 2 4).val) = p02 by decide,
        show (Fin.removeNth 3 (M3 2 4).val) = p01 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  have h13 (i : Fin 5) : val i 1 3 =
      match i with
      | 0 => h1 p13 + c * (-ζ * g (lagW3 1) - g (lagW3 2))
      | 1 => -c * ζ * g (lagW3 1)
      | 2 => h1 p03 + c * (-ζ * g (lagW3 1) + (ζ + 1) * g (lagW3 2))
      | 3 => c * (ζ + 1) * g (lagW3 2)
      | 4 => h1 p02 + c * (-g (lagW3 1) + (ζ + 1) * g (lagW3 2)) := by
    rw [hform _ _ _ (by decide)]; fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
        or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
        ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 3 = 2 by decide, show ell 1 3 = 2 by decide,
        show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide, show ell 3 1 = 1 by decide,
        show ell 4 1 = 1 by decide, show ell 4 3 = 3 by decide,
        show (Fin.removeNth 1 (M3 1 3).val) = lagW3 2 by decide,
        show (Fin.removeNth 3 (M3 1 3).val) = lagW3 1 by decide,
        show (Fin.removeNth 0 (M3 1 3).val) = p13 by decide,
        show (Fin.removeNth 2 (M3 1 3).val) = p03 by decide,
        show (Fin.removeNth 4 (M3 1 3).val) = p02 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hζ2]; ring)
  exact ⟨h12, h23, h14, h24, h13⟩

/-- Weight-3 `M₁ = 0` kill for ANY non-constant `s : Fin 5 → K`: -/
private theorem m1_zero_wt3_of_nonconst_s {g h1 : Vertex 4 → K}
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL : ∀ i : Fin 5, LFormK g h1 i = C (s i) * L₀)
    {c ζ : K} (hc_ne : c ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hh_lag : ∀ q : Fin 4, h1 (lagW3 q) = c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) q)
    (hnonconst : ¬ (s 0 = s 1 ∧ s 1 = s 2 ∧ s 2 = s 3 ∧ s 3 = s 4)) :
    (∀ q : Fin 4, g (lagW3 q) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → h1 v = 0) := by
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hζ1_ne : ζ + 1 ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination hζ - ζ * h0)
  obtain ⟨h01, h34, h04, h02, h03⟩ := m1_zero_wt3_rowsA (g := g) hζ hh_lag
  obtain ⟨h12, h23, h14, h24, h13⟩ := m1_zero_wt3_rowsB (g := g) hζ hh_lag
  dsimp only at h01 h34 h04 h02 h03 h12 h23 h14 h24 h13
  set p01 := pairV 0 1; set p02 := pairV 0 2; set p03 := pairV 0 3
  set p12 := pairV 1 2; set p13 := pairV 1 3; set p23 := pairV 2 3
  let val (i a b : Fin 5) : K := (LFormK g h1 i).coeff (Finsupp.single (M3z4 a b) 1)
  have hval_eq (i a b : Fin 5) : val i a b = s i * L₀.coeff (Finsupp.single (M3z4 a b) 1) := by
    dsimp only [val]; rw [hL i, coeff_C_mul]
  have hkill_M (a b : Fin 5) (i₁ i₂ : Fin 5) (hsne : s i₁ ≠ s i₂)
      (heq : val i₁ a b = val i₂ a b) :
      ∀ i : Fin 5, val i a b = 0 := by
    rw [hval_eq i₁ a b, hval_eq i₂ a b] at heq
    have hfac : (s i₁ - s i₂) * L₀.coeff (Finsupp.single (M3z4 a b) 1) = 0 := by linear_combination heq
    have hc0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hsne)
    intro i; rw [hval_eq i a b, hc0, mul_zero]
  have hkill_zero (a b : Fin 5) (i₀ : Fin 5) (hsi₀ : s i₀ ≠ 0) (hv0 : val i₀ a b = 0) :
      ∀ i : Fin 5, val i a b = 0 := by
    rw [hval_eq i₀ a b] at hv0
    have hc0 := (mul_eq_zero.mp hv0).resolve_left hsi₀
    intro i; rw [hval_eq i a b, hc0, mul_zero]
  change ∀ i : Fin 5, val i 0 1 = _ at h01; change ∀ i : Fin 5, val i 3 4 = _ at h34
  change ∀ i : Fin 5, val i 0 4 = _ at h04; change ∀ i : Fin 5, val i 0 2 = _ at h02
  change ∀ i : Fin 5, val i 0 3 = _ at h03; change ∀ i : Fin 5, val i 1 2 = _ at h12
  change ∀ i : Fin 5, val i 2 3 = _ at h23; change ∀ i : Fin 5, val i 1 4 = _ at h14
  change ∀ i : Fin 5, val i 2 4 = _ at h24; change ∀ i : Fin 5, val i 1 3 = _ at h13
  have hfinish (hg0 : g (lagW3 0) = 0) (hg1 : g (lagW3 1) = 0) (hg2 : g (lagW3 2) = 0) (hg3 : g (lagW3 3) = 0)
      (hp01 : h1 p01 = 0) (hp02 : h1 p02 = 0) (hp03 : h1 p03 = 0)
      (hp12 : h1 p12 = 0) (hp13 : h1 p13 = 0) (hp23 : h1 p23 = 0) :
      (∀ q : Fin 4, g (lagW3 q) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → h1 v = 0) :=
    ⟨fun q ↦ by fin_cases q <;> assumption,
     fun v hv ↦ by rcases vertex4_weight2_cases_z4 v hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption⟩
  have hcases : s 0 ≠ s 1 ∨ s 1 ≠ s 2 ∨ s 2 ≠ s 3 ∨ s 3 ≠ s 4 := by
    by_contra hall; push Not at hall; exact hnonconst hall
  rcases hcases with hne01 | hne12 | hne23 | hne34
  · -- Case `s 0 ≠ s 1`: kills `(0,1), (2,3), (2,4), (3,4)`!
    have k01 := hkill_M 0 1 0 1 hne01 (by rw [h01 0, h01 1]; try rfl)
    have k23 := hkill_M 2 3 0 1 hne01 (by rw [h23 0, h23 1]; try rfl)
    have k24 := hkill_M 2 4 0 1 hne01 (by rw [h24 0, h24 1]; try rfl)
    have k34 := hkill_M 3 4 0 1 hne01 (by rw [h34 0, h34 1]; try rfl)
    have hg0 : g (lagW3 0) = 0 := by have h := k01 0; rw [h01 0] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp23 : h1 p23 = 0 := by have h := k01 2; rw [h01 2, hg0] at h; simpa using h
    have hg3 : g (lagW3 3) = 0 := by have h := k34 3; rw [h34 3] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp01 : h1 p01 = 0 := by have h := k34 0; rw [h34 0, hg3] at h; simpa using h
    have hg2 : g (lagW3 2) = 0 := by have h := k24 2; rw [h24 2] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp02 : h1 p02 = 0 := by have h := k24 0; rw [h24 0, hg2, hg3] at h; simpa using h
    have hp03 : h1 p03 = 0 := by have h := k23 0; rw [h23 0, hg2] at h; simpa using h
    by_cases hs0_nz : s 0 ≠ 0
    · have k02 := hkill_zero 0 2 0 hs0_nz (by rw [h02 0]; simp only [hg0, mul_zero])
      have hg1 : g (lagW3 1) = 0 := by have h := k02 2; rw [h02 2] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
      have hp13 : h1 p13 = 0 := by have h := k02 3; rw [h02 3, hg0, hg1] at h; simpa using h
      have k04 := hkill_zero 0 4 0 hs0_nz (by rw [h04 0]; simp only [hg0, mul_zero])
      have hp12 : h1 p12 = 0 := by have h := k04 1; rw [h04 1, hg0, hg3] at h; simpa using h
      exact hfinish hg0 hg1 hg2 hg3 hp01 hp02 hp03 hp12 hp13 hp23
    · push Not at hs0_nz
      have h14_0 : val 0 1 4 = 0 := by rw [hval_eq 0, hs0_nz, zero_mul]
      have h13_0 : val 0 1 3 = 0 := by rw [hval_eq 0, hs0_nz, zero_mul]
      by_cases hs4_nz : s 4 ≠ 0
      · have k04 := hkill_zero 0 4 4 hs4_nz (by rw [h04 4]; simp only [hg3, mul_zero])
        have hp12 : h1 p12 = 0 := by have h := k04 1; rw [h04 1, hg0, hg3] at h; simpa using h
        have hg1 : g (lagW3 1) = 0 := by
          rw [h14 0, hp12, hg3] at h14_0
          exact (mul_eq_zero.mp (by linear_combination -h14_0)).resolve_left hc_ne
        have hp13 : h1 p13 = 0 := by rw [h13 0, hg1, hg2] at h13_0; simpa using h13_0
        exact hfinish hg0 hg1 hg2 hg3 hp01 hp02 hp03 hp12 hp13 hp23
      · push Not at hs4_nz
        have h13_4 : val 4 1 3 = 0 := by rw [hval_eq 4, hs4_nz, zero_mul]
        have hg1 : g (lagW3 1) = 0 := by
          rw [h13 4, hp02, hg2] at h13_4
          exact (mul_eq_zero.mp (by linear_combination -h13_4)).resolve_left hc_ne
        have hp12 : h1 p12 = 0 := by rw [h14 0, hg1, hg3] at h14_0; simpa using h14_0
        have hp13 : h1 p13 = 0 := by rw [h13 0, hg1, hg2] at h13_0; simpa using h13_0
        exact hfinish hg0 hg1 hg2 hg3 hp01 hp02 hp03 hp12 hp13 hp23
  · -- Case `s 1 ≠ s 2`: kills `(0,3), (0,4), (1,2), (3,4)`!
    have k03 := hkill_M 0 3 1 2 hne12 (by rw [h03 1, h03 2]; try rfl)
    have k04 := hkill_M 0 4 1 2 hne12 (by rw [h04 1, h04 2]; try rfl)
    have k12 := hkill_M 1 2 1 2 hne12 (by rw [h12 1, h12 2]; try rfl)
    have k34 := hkill_M 3 4 1 2 hne12 (by rw [h34 1, h34 2]; try rfl)
    have hg0 : g (lagW3 0) = 0 := by have h := k04 0; rw [h04 0] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hg3 : g (lagW3 3) = 0 := by have h := k04 4; rw [h04 4] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp12 : h1 p12 = 0 := by have h := k04 1; rw [h04 1, hg0, hg3] at h; simpa using h
    have hg2 : g (lagW3 2) = 0 := by have h := k03 3; rw [h03 3] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp13 : h1 p13 = 0 := by have h := k03 1; rw [h03 1, hg0, hg2] at h; simpa using h
    have hg1 : g (lagW3 1) = 0 := (mul_eq_zero.mp (by simpa [h12 1] using k12 1)).resolve_left (mul_ne_zero hc_ne hζ1_ne)
    have hp23 : h1 p23 = 0 := by have h := k12 0; rw [h12 0, hg1] at h; simpa using h
    have hp03 : h1 p03 = 0 := by have h := k12 3; rw [h12 3, hg1] at h; simpa using h
    have hp01 : h1 p01 = 0 := by have h := k34 0; rw [h34 0, hg3] at h; simpa using h
    have hp02 : h1 p02 = 0 := by
      by_cases hs1_nz : s 1 ≠ 0
      · have k14 := hkill_zero 1 4 1 hs1_nz (by rw [h14 1]; simp only [hg1, mul_zero])
        have h := k14 2; rw [h14 2, hg1, hg3] at h; simpa using h
      · push Not at hs1_nz
        have hs2_nz : s 2 ≠ 0 := fun h ↦ hne12 (hs1_nz.trans h.symm)
        have k24 := hkill_zero 2 4 2 hs2_nz (by rw [h24 2]; simp only [hg2, mul_zero])
        have h := k24 0; rw [h24 0, hg2, hg3] at h; simpa using h
    exact hfinish hg0 hg1 hg2 hg3 hp01 hp02 hp03 hp12 hp13 hp23
  · -- Case `s 2 ≠ s 3`: kills `(0,1), (0,4), (1,4), (2,3)`!
    have k01 := hkill_M 0 1 2 3 hne23 (by rw [h01 2, h01 3]; try rfl)
    have k04 := hkill_M 0 4 2 3 hne23 (by rw [h04 2, h04 3]; try rfl)
    have k14 := hkill_M 1 4 2 3 hne23 (by rw [h14 2, h14 3]; try rfl)
    have k23 := hkill_M 2 3 2 3 hne23 (by rw [h23 2, h23 3]; try rfl)
    have hg0 : g (lagW3 0) = 0 := by have h := k01 0; rw [h01 0] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp23 : h1 p23 = 0 := by have h := k01 2; rw [h01 2, hg0] at h; simpa using h
    have hg3 : g (lagW3 3) = 0 := by have h := k04 4; rw [h04 4] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp12 : h1 p12 = 0 := by have h := k04 1; rw [h04 1, hg0, hg3] at h; simpa using h
    have hg1 : g (lagW3 1) = 0 := by have h := k14 1; rw [h14 1] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp02 : h1 p02 = 0 := by have h := k14 2; rw [h14 2, hg1, hg3] at h; simpa using h
    have hg2 : g (lagW3 2) = 0 := by have h := k23 2; rw [h23 2] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left (mul_ne_zero hc_ne hζ_ne)
    have hp03 : h1 p03 = 0 := by have h := k23 0; rw [h23 0, hg2] at h; simpa using h
    have hp01 : h1 p01 = 0 := by have h := k23 4; rw [h23 4, hg2] at h; simpa using h
    have hp13 : h1 p13 = 0 := by
      by_cases hs2_nz : s 2 ≠ 0
      · have k02 := hkill_zero 0 2 2 hs2_nz (by rw [h02 2]; simp only [hg1, mul_zero])
        have h := k02 3; rw [h02 3, hg0, hg1] at h; simpa using h
      · push Not at hs2_nz
        have hs3_nz : s 3 ≠ 0 := fun h ↦ hne23 (hs2_nz.trans h.symm)
        have k03 := hkill_zero 0 3 3 hs3_nz (by rw [h03 3]; simp only [hg2, mul_zero])
        have h := k03 1; rw [h03 1, hg0, hg2] at h; simpa using h
    exact hfinish hg0 hg1 hg2 hg3 hp01 hp02 hp03 hp12 hp13 hp23
  · -- Case `s 3 ≠ s 4`: kills `(0,1), (0,2), (1,2), (3,4)`!
    have k01 := hkill_M 0 1 3 4 hne34 (by rw [h01 3, h01 4]; try rfl)
    have k02 := hkill_M 0 2 3 4 hne34 (by rw [h02 3, h02 4]; try rfl)
    have k12 := hkill_M 1 2 3 4 hne34 (by rw [h12 3, h12 4]; try rfl)
    have k34 := hkill_M 3 4 3 4 hne34 (by rw [h34 3, h34 4]; try rfl)
    have hg0 : g (lagW3 0) = 0 := by have h := k01 0; rw [h01 0] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp23 : h1 p23 = 0 := by have h := k01 2; rw [h01 2, hg0] at h; simpa using h
    have hg3 : g (lagW3 3) = 0 := by have h := k34 3; rw [h34 3] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp01 : h1 p01 = 0 := by have h := k34 0; rw [h34 0, hg3] at h; simpa using h
    have hg1 : g (lagW3 1) = 0 := by have h := k02 2; rw [h02 2] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
    have hp13 : h1 p13 = 0 := by have h := k02 3; rw [h02 3, hg0, hg1] at h; simpa using h
    have hp03 : h1 p03 = 0 := by have h := k12 3; rw [h12 3, hg1] at h; simpa using h
    by_cases hs4_nz : s 4 ≠ 0
    · have k04 := hkill_zero 0 4 4 hs4_nz (by rw [h04 4]; simp only [hg3, mul_zero])
      have hp12 : h1 p12 = 0 := by have h := k04 1; rw [h04 1, hg0, hg3] at h; simpa using h
      have k14 := hkill_zero 1 4 4 hs4_nz (by rw [h14 4]; simp only [hg3, mul_zero])
      have hp02 : h1 p02 = 0 := by have h := k14 2; rw [h14 2, hg1, hg3] at h; simpa using h
      have k24 := hkill_zero 2 4 4 hs4_nz (by rw [h24 4]; simp only [hg3, mul_zero])
      have hg2 : g (lagW3 2) = 0 := by have h := k24 2; rw [h24 2] at h; simp only at h; exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
      exact hfinish hg0 hg1 hg2 hg3 hp01 hp02 hp03 hp12 hp13 hp23
    · push Not at hs4_nz
      have h03_4 : val 4 0 3 = 0 := by rw [hval_eq 4, hs4_nz, zero_mul]
      have h13_4 : val 4 1 3 = 0 := by rw [hval_eq 4, hs4_nz, zero_mul]
      by_cases hs0_nz : s 0 ≠ 0
      · have k04 := hkill_zero 0 4 0 hs0_nz (by rw [h04 0]; simp only [hg0, mul_zero])
        have hp12 : h1 p12 = 0 := by have h := k04 1; rw [h04 1, hg0, hg3] at h; simpa using h
        have hg2 : g (lagW3 2) = 0 := by
          rw [h03 4, hp12, hg0] at h03_4
          exact (mul_eq_zero.mp (by linear_combination -h03_4)).resolve_left hc_ne
        have hp02 : h1 p02 = 0 := by rw [h13 4, hg1, hg2] at h13_4; simpa using h13_4
        exact hfinish hg0 hg1 hg2 hg3 hp01 hp02 hp03 hp12 hp13 hp23
      · push Not at hs0_nz
        have h13_0 : val 0 1 3 = 0 := by rw [hval_eq 0, hs0_nz, zero_mul]
        have hg2 : g (lagW3 2) = 0 := by
          rw [h13 0, hp13, hg1] at h13_0
          exact (mul_eq_zero.mp (by linear_combination -h13_0)).resolve_left hc_ne
        have hp12 : h1 p12 = 0 := by rw [h03 4, hg0, hg2] at h03_4; simpa using h03_4
        have hp02 : h1 p02 = 0 := by rw [h13 4, hg1, hg2] at h13_4; simpa using h13_4
        exact hfinish hg0 hg1 hg2 hg3 hp01 hp02 hp03 hp12 hp13 hp23

/-- Constant-`s` `M₁ = 0` kill (`∀ i, L_i = L_0`):
uses `m1_zero_wt2_rowsA/B`, `m1_zero_wt3_rowsA/B`, and `sum_h1_singV_and_w2_eq` to kill ALL of WT2 and WT3! -/
private theorem m1_zero_of_const_s {g h1 : Vertex 4 → K}
    (hL_eq : ∀ i : Fin 5, LFormK g h1 i = LFormK g h1 0)
    {c ζ : K} (hc_ne : c ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hh_lag : ∀ q : Fin 4, h1 (lagW3 q) = c * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) q)
    (hsum1 : ∑ k : Fin 4, h1 (singV k) =
      (∑ q : Fin 4, h1 (lagW3 q)) *
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2), g v)
    (hsum2 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2), h1 v =
      (∑ q : Fin 4, h1 (lagW3 q)) * ∑ q : Fin 4, g (lagW3 q)) :
    (∀ k : Fin 4, h1 (singV k) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → g v = 0) ∧
    (∀ q : Fin 4, g (lagW3 q) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → h1 v = 0) := by
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hζ1_ne : ζ + 1 ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination hζ - ζ * h0)
  let p01 := pairV 0 1; let p02 := pairV 0 2; let p03 := pairV 0 3
  let p12 := pairV 1 2; let p13 := pairV 1 3; let p23 := pairV 2 3
  have hsum_hlag : ∑ q : Fin 4, h1 (lagW3 q) = c := by
    rw [Fin.sum_univ_four]; simp only [hh_lag, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination c * hζ
  have hw2_set : Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 2) = {p01, p02, p03, p12, p13, p23} := by
    ext v; revert v; decide
  -- Part A (WT2):
  obtain ⟨h01, h34, _, h23, h12⟩ := m1_zero_wt2_rowsA (g := g) hζ hh_lag
  obtain ⟨h24, h02, _, h14, _⟩ := m1_zero_wt2_rowsB (g := g) hζ hh_lag
  dsimp only at h01 h34 h23 h12 h24 h02 h14
  have h2eq (i₁ i₂ a b : Fin 5) :
      (LFormK g h1 i₁).coeff (Finsupp.single (M2z4 a b) 1) =
      (LFormK g h1 i₂).coeff (Finsupp.single (M2z4 a b) 1) := by
    rw [hL_eq i₁, hL_eq i₂]
  have hgp01 : g p01 = ζ * g p12 := by
    have h := h2eq 0 3 1 2; rw [h12 0, h12 3] at h; simp only at h
    have h' : c * (g p01 - ζ * g p12) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc_ne)
  have hgp23 : g p23 = -(ζ + 1) * g p12 := by
    have h := h2eq 0 4 2 3; rw [h23 0, h23 4] at h; simp only at h
    have h' : c * (g p23 + (ζ + 1) * g p12) = 0 := by linear_combination -h
    linear_combination (mul_eq_zero.mp h').resolve_left hc_ne
  have hgp13 : g p13 = ζ * g p12 := by
    have h := h2eq 0 3 2 4; rw [h24 0, h24 3, hgp23] at h; simp only at h
    have h' : c * (ζ + 1) * (g p13 - ζ * g p12) = 0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero hc_ne hζ1_ne))
  have hgp03 : g p03 = g p12 := by
    have h := h2eq 0 2 1 4; rw [h14 0, h14 2, hgp13] at h; simp only at h
    have h' : c * (g p03 - g p12) = 0 := by linear_combination h - c * g p12 * hζ
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc_ne)
  have hgp02 : g p02 = -(ζ + 1) * g p12 := by
    have h := h2eq 1 3 0 2; rw [h02 1, h02 3, hgp01] at h; simp only at h
    have h' : c * ζ * (g p02 + (ζ + 1) * g p12) = 0 := by linear_combination -h
    linear_combination (mul_eq_zero.mp h').resolve_left (mul_ne_zero hc_ne hζ_ne)
  have hhs0 : h1 (singV 0) = c * g p12 := by
    have h := h2eq 0 2 0 1; rw [h01 0, h01 2, hgp01] at h; simp only at h
    linear_combination h - c * g p12 * hζ
  have hhs1 : h1 (singV 1) = c * ζ * g p12 := by
    have h := h2eq 1 0 1 2; rw [h12 1, h12 0, hgp01] at h; simp only at h
    linear_combination h
  have hhs2 : h1 (singV 2) = -c * (ζ + 1) * g p12 := by
    have h := h2eq 2 0 2 3; rw [h23 2, h23 0, hgp23] at h; simp only at h
    linear_combination h
  have hhs3 : h1 (singV 3) = c * g p12 := by
    have h := h2eq 3 0 3 4; rw [h34 3, h34 0, hgp23] at h; simp only at h
    linear_combination h - c * g p12 * hζ
  have hgp12_0 : g p12 = 0 := by
    rw [Fin.sum_univ_four, hw2_set, hsum_hlag,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hhs0, hhs1, hhs2, hhs3, hgp01, hgp02, hgp03, hgp13, hgp23] at hsum1
    have h' : c * g p12 = 0 := by linear_combination hsum1
    exact (mul_eq_zero.mp h').resolve_left hc_ne
  -- Part B (WT3):
  obtain ⟨k01, k34, k04, k02, k03⟩ := m1_zero_wt3_rowsA (g := g) hζ hh_lag
  obtain ⟨_, k23, k14, _, _⟩ := m1_zero_wt3_rowsB (g := g) hζ hh_lag
  dsimp only at k01 k34 k04 k02 k03 k23 k14
  have h3eq (i₁ i₂ a b : Fin 5) :
      (LFormK g h1 i₁).coeff (Finsupp.single (M3z4 a b) 1) =
      (LFormK g h1 i₂).coeff (Finsupp.single (M3z4 a b) 1) := by
    rw [hL_eq i₁, hL_eq i₂]
  have hgl1 : g (lagW3 1) = -(ζ + 1) * g (lagW3 0) := by
    have h := h3eq 0 2 0 2; rw [k02 0, k02 2] at h; simp only at h
    have h' : c * (g (lagW3 1) + (ζ + 1) * g (lagW3 0)) = 0 := by linear_combination h
    linear_combination (mul_eq_zero.mp h').resolve_left hc_ne
  have hgl2 : g (lagW3 2) = ζ * g (lagW3 0) := by
    have h := h3eq 0 3 0 3; rw [k03 0, k03 3] at h; simp only at h
    have h' : c * (g (lagW3 2) - ζ * g (lagW3 0)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc_ne)
  have hgl3 : g (lagW3 3) = g (lagW3 0) := by
    have h := h3eq 0 4 0 4; rw [k04 0, k04 4] at h; simp only at h
    have h' : c * (g (lagW3 3) - g (lagW3 0)) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hc_ne)
  have hhp23 : h1 p23 = -c * (ζ + 1) * g (lagW3 0) := by
    have h := h3eq 2 0 0 1; rw [k01 2, k01 0] at h; simp only at h; linear_combination h
  have hhp13 : h1 p13 = c * ζ * g (lagW3 0) := by
    have h := h3eq 3 2 0 2; rw [k02 3, k02 2] at h; simp only at h; linear_combination h
  have hhp12 : h1 p12 = c * g (lagW3 0) := by
    have h := h3eq 1 0 0 4; rw [k04 1, k04 0, hgl3] at h; simp only at h; linear_combination h
  have hhp03 : h1 p03 = c * g (lagW3 0) := by
    have h := h3eq 0 2 2 3; rw [k23 0, k23 2, hgl2] at h; simp only at h
    linear_combination h - c * g (lagW3 0) * hζ
  have hhp02 : h1 p02 = -c * (ζ + 1) * g (lagW3 0) := by
    have h := h3eq 2 1 1 4; rw [k14 2, k14 1, hgl3] at h; simp only at h; linear_combination h
  have hhp01 : h1 p01 = c * ζ * g (lagW3 0) := by
    have h := h3eq 0 3 3 4; rw [k34 0, k34 3, hgl3] at h; simp only at h; linear_combination h
  have hgl0_0 : g (lagW3 0) = 0 := by
    rw [hw2_set, hsum_hlag, Fin.sum_univ_four,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hhp01, hhp02, hhp03, hhp12, hhp13, hhp23, hgl1, hgl2, hgl3] at hsum2
    have h' : c * g (lagW3 0) = 0 := by linear_combination -hsum2
    exact (mul_eq_zero.mp h').resolve_left hc_ne
  refine ⟨fun k ↦ by fin_cases k <;> simp [hhs0, hhs1, hhs2, hhs3, hgp12_0],
          fun v hv ↦ by rcases vertex4_weight2_cases_z4 v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [p01, p02, p03, p12, p13, p23, hgp01, hgp02, hgp03, hgp13, hgp23, hgp12_0] at *,
          fun q ↦ by fin_cases q <;> simp [hgl1, hgl2, hgl3, hgl0_0],
          fun v hv ↦ by rcases vertex4_weight2_cases_z4 v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [p01, p02, p03, p12, p13, p23, hhp01, hhp02, hhp03, hhp12, hhp13, hhp23, hgl0_0] at *⟩

/-- **Complete `M₁ = 0` Closure (`d ≤ 16`, any field `K`):**
whenever `singletonBlock r p = 0` and `L_i = s_i L₀`, ALL FIVE `L_i` vanish identically,
and `h1(singV) = 0`, `g(wt 2) = 0`, `g(lagW3) = 0`, `h1(wt 2) = 0`! -/
theorem all_L_eq_zero_of_rank_le_one_and_M1_zero_K {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL : ∀ i : Fin 5, LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀)
    (hM1 : singletonBlock
      (fun q ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 q) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))
      (fun k ↦ MvPolynomial.eval (splitProfX P x) (pderiv (singV k) P) / MvPolynomial.eval x (allDegA P)) = 0) :
    let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
    let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    (∀ i : Fin 5, LFormK g h1 i = 0) ∧
    (∀ k : Fin 4, h1 (singV k) = 0) ∧
    (∀ v : Vertex 4, weight v = 2 → g v = 0) ∧
    (∀ q : Fin 4, g (lagW3 q) = 0) ∧
    (∀ v : Vertex 4, weight v = 2 → h1 v = 0) := by
  intro g h1
  have hhb : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  set r : Fin 4 → K := fun q ↦ h1 (lagW3 q) / h1 bot4V
  set p : Fin 4 → K := fun k ↦ g (singV k)
  obtain ⟨hp0_ne, ζ, hζ, hp_eq, hr_eq⟩ := singletonBlock_eq_zero_cubeRoot_K hM1
  have hc_ne : h1 bot4V * (p 0)⁻¹ ≠ 0 := mul_ne_zero hhb (inv_ne_zero hp0_ne)
  have hh_lag (q : Fin 4) : h1 (lagW3 q) = (h1 bot4V * (p 0)⁻¹) * (![1, ζ ^ 2, ζ, 1] : Fin 4 → K) q := by
    have hrq : h1 (lagW3 q) = h1 bot4V * r q := by dsimp only [r]; field_simp [hhb]
    rw [hrq]; fin_cases q <;> simp [hr_eq.1, hr_eq.2.1, hr_eq.2.2.1, hr_eq.2.2.2] <;> ring
  have hvan :
      (∀ k : Fin 4, h1 (singV k) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → g v = 0) ∧
      (∀ q : Fin 4, g (lagW3 q) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → h1 v = 0) := by
    by_cases hconst : s 0 = s 1 ∧ s 1 = s 2 ∧ s 2 = s 3 ∧ s 3 = s 4
    · have hL_eq (i : Fin 5) : LFormK g h1 i = LFormK g h1 0 := by
        rw [hL i, hL 0]; congr 2; fin_cases i <;> simp [hconst.1, hconst.2.1, hconst.2.2.1, hconst.2.2.2]
      obtain ⟨hsum1, hsum2⟩ := sum_h1_singV_and_w2_eq hMA hΔ hA1 hα hA
      exact m1_zero_of_const_s hL_eq hc_ne hζ hh_lag hsum1 hsum2
    · obtain ⟨h1s, hg2⟩ := m1_zero_wt2_of_nonconst_s hL hc_ne hζ hh_lag hconst
      obtain ⟨hg3, hh2⟩ := m1_zero_wt3_of_nonconst_s hL hc_ne hζ hh_lag hconst
      exact ⟨h1s, hg2, hg3, hh2⟩
  obtain ⟨hhs0, hgw2, hgl3, hhw2⟩ := hvan
  have hgbot : g bot4V = 0 := by
    dsimp only [g]; rw [eval_pderiv_bot4V_splitProfX_eq_zero hMA hα, zero_div]
  refine ⟨fun i ↦ ?_, hhs0, hgw2, hgl3, hhw2⟩
  -- Every linear coefficient of `LFormK g h1 i` is 0!
  rw [(LFormK_isLinear g h1 i).eq_sum_single]
  refine Finset.sum_eq_zero fun M _ ↦ ?_
  suffices h0 : (LFormK g h1 i).coeff (Finsupp.single M 1) = 0 by rw [h0, map_zero, zero_mul]
  have hlt4 := M.property
  interval_cases hw : weight M.val
  · -- weight 0: `M.val = fun _ ↦ false`
    rw [coeff_LFormK_general]
    have hMf (k : Fin 5) : M.val k = false := by
      have : ∀ (v : Vertex 5), weight v = 0 → ∀ k, v k = false := by decide
      exact this M.val hw k
    rw [if_neg (by rw [hMf i]; decide), zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [if_pos (hMf j)]
    have hrem : (Fin.removeNth j M.val : Vertex 4) = bot4V := by
      funext m; simp [Fin.removeNth, hMf, bot4V]
    rw [hrem, hgbot, mul_zero]
  · -- weight 1: `M = singInitK m` → `singletonBlock r p i m = 0`!
    obtain ⟨m, hm⟩ : ∃ m : Fin 5, M = singInitK m := by
      have : ∀ (N : Cube.InitialVertex 4), weight N.val = 1 → ∃ m : Fin 5, N = singInitK m := by decide
      exact this M hw
    rw [hm, coeff_LFormK_singInitK_eq_singletonBlock hhb]
    have hm0 : singletonBlock r p i m = 0 := by rw [hM1]; rfl
    rw [hm0, mul_zero]
  · -- weight 2: `h1(singV) = 0` and `g(wt 2) = 0`!
    rw [coeff_LFormK_general]
    have hterm1 : (if M.val i = true then h1 (Fin.removeNth i M.val) else 0) = 0 := by
      split_ifs with hMi
      · have hw1 : weight (Fin.removeNth i M.val : Vertex 4) = 1 := by
          have : ∀ (i' : Fin 5) (v : Vertex 5), weight v = 2 → v i' = true → weight (Fin.removeNth i' v : Vertex 4) = 1 := by decide
          exact this i M.val hw hMi
        obtain ⟨k, hk⟩ : ∃ k : Fin 4, (Fin.removeNth i M.val : Vertex 4) = singV k := by
          have : ∀ (v : Vertex 4), weight v = 1 → ∃ k : Fin 4, v = singV k := by decide
          exact this _ hw1
        rw [hk, hhs0 k]
      · rfl
    have hterm2 : ∑ j ∈ Finset.univ.erase i,
        (if M.val j = false then h1 (lagW3 (ell i j)) * g (Fin.removeNth j M.val) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hMj
      · have hw2 : weight (Fin.removeNth j M.val : Vertex 4) = 2 := by
          have : ∀ (j' : Fin 5) (v : Vertex 5), weight v = 2 → v j' = false → weight (Fin.removeNth j' v : Vertex 4) = 2 := by decide
          exact this j M.val hw hMj
        rw [hgw2 _ hw2, mul_zero]
      · rfl
    rw [hterm1, hterm2, sub_zero]
  · -- weight 3: `h1(wt 2) = 0` and `g(lagW3) = 0`!
    rw [coeff_LFormK_general]
    have hterm1 : (if M.val i = true then h1 (Fin.removeNth i M.val) else 0) = 0 := by
      split_ifs with hMi
      · have hw2 : weight (Fin.removeNth i M.val : Vertex 4) = 2 := by
          have : ∀ (i' : Fin 5) (v : Vertex 5), weight v = 3 → v i' = true → weight (Fin.removeNth i' v : Vertex 4) = 2 := by decide
          exact this i M.val hw hMi
        exact hhw2 _ hw2
      · rfl
    have hterm2 : ∑ j ∈ Finset.univ.erase i,
        (if M.val j = false then h1 (lagW3 (ell i j)) * g (Fin.removeNth j M.val) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hMj
      · have hw3 : weight (Fin.removeNth j M.val : Vertex 4) = 3 := by
          have : ∀ (j' : Fin 5) (v : Vertex 5), weight v = 3 → v j' = false → weight (Fin.removeNth j' v : Vertex 4) = 3 := by decide
          exact this j M.val hw hMj
        obtain ⟨q, hq⟩ : ∃ q : Fin 4, (Fin.removeNth j M.val : Vertex 4) = lagW3 q := by
          have : ∀ (v : Vertex 4), weight v = 3 → ∃ q : Fin 4, v = lagW3 q := by decide
          exact this _ hw3
        rw [hq, hgl3 q, mul_zero]
      · rfl
    rw [hterm1, hterm2, sub_zero]

end M1ZeroClosure


/-! ## 2. Exclusion of Case (C3) (`s = (u, 0, 0, 0, 0)`, `p = (0, a, -a, a)`, `r = (0, a⁻¹, -a⁻¹, a⁻¹)`) -/

section Rank1ZeroFour

variable {K : Type*} [Field K]

/-- In Case (C3) (`L_1 = L_2 = L_3 = L_4 = 0` and `h1(lagW3) = h1 bot4V * (0, a⁻¹, -a⁻¹, a⁻¹)`),
EVERY weight-2 and weight-3 entry of `g` is uniquely determined in terms of `(a, h1)`! -/
private theorem rank1_zero_four_g_formula {g h1 : Vertex 4 → K}
    (hL1 : LFormK g h1 1 = 0) (hL2 : LFormK g h1 2 = 0)
    (hL3 : LFormK g h1 3 = 0) (hL4 : LFormK g h1 4 = 0)
    (hhb : h1 bot4V ≠ 0) {a : K} (ha_ne : a ≠ 0)
    (hr0 : h1 (lagW3 0) = 0)
    (hr1 : h1 (lagW3 1) = h1 bot4V * a⁻¹)
    (hr2 : h1 (lagW3 2) = -(h1 bot4V * a⁻¹))
    (hr3 : h1 (lagW3 3) = h1 bot4V * a⁻¹) :
    g (pairV 0 1) = a * h1 (singV 0) / h1 bot4V ∧
    g (pairV 0 2) = -(a * h1 (singV 0) / h1 bot4V) ∧
    g (pairV 0 3) = a * h1 (singV 0) / h1 bot4V ∧
    g (pairV 1 2) = 0 ∧ g (pairV 1 3) = 0 ∧ g (pairV 2 3) = 0 ∧
    g (lagW3 0) = a * h1 (pairV 2 3) / h1 bot4V ∧
    g (lagW3 1) = 0 ∧ g (lagW3 2) = 0 ∧ g (lagW3 3) = 0 := by
  have hc_ne : h1 bot4V * a⁻¹ ≠ 0 := mul_ne_zero hhb (inv_ne_zero ha_ne)
  let p01 := pairV 0 1; let p02 := pairV 0 2; let p03 := pairV 0 3
  let p12 := pairV 1 2; let p13 := pairV 1 3; let p23 := pairV 2 3
  have ext2 (i a' b' : Fin 5) (hab : a' < b') (hi : LFormK g h1 i = 0) :
      let M : Cube.InitialVertex 4 := ⟨fun k ↦ decide (k = a' ∨ k = b'), by revert a' b' hab; decide⟩
      (if i = a' ∨ i = b' then h1 (Fin.removeNth i M.val) else 0) -
      (∑ j ∈ Finset.univ.erase i,
        if j ≠ a' ∧ j ≠ b' then h1 (lagW3 (ell i j)) * g (Fin.removeNth j M.val) else 0) = 0 := by
    intro M
    have h0 := coeff_LFormK_general g h1 i M
    rw [hi, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    refine Eq.trans ?_ h0.symm
    congr 1
    · simp [M]
    · refine Finset.sum_congr rfl fun j _ ↦ by simp [M]
  have ext3 (i a' b' : Fin 5) (hab : a' < b') (hi : LFormK g h1 i = 0) :
      let M : Cube.InitialVertex 4 := ⟨fun k ↦ decide (k ≠ a' ∧ k ≠ b'), by revert a' b' hab; decide⟩
      (if i ≠ a' ∧ i ≠ b' then h1 (Fin.removeNth i M.val) else 0) -
      (∑ j ∈ Finset.univ.erase i,
        if j = a' ∨ j = b' then h1 (lagW3 (ell i j)) * g (Fin.removeNth j M.val) else 0) = 0 := by
    intro M
    have h0 := coeff_LFormK_general g h1 i M
    rw [hi, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    refine Eq.trans ?_ h0.symm
    congr 1
    · simp [M]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiff : (M.val j = false) ↔ (j = a' ∨ j = b') := by
        simp only [M, decide_eq_false_iff_not, not_and_or, not_ne_iff]
      by_cases h : j = a' ∨ j = b'
      · rw [ite_eq_left h, ite_eq_left (hiff.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mp h'))]
  -- Weight-2 formulas:
  have hgp01 : g p01 = a * h1 (singV 0) / h1 bot4V := by
    have h := ext2 1 0 1 (by decide) hL1; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
      show (Fin.removeNth 1 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 1))) = singV 0 by decide,
      show (Fin.removeNth 2 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 1))) = p01 by decide,
      show (Fin.removeNth 3 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 1))) = p01 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 1))) = p01 by decide,
      hr1, hr2, hr3] at h
    field_simp [hhb, ha_ne] at h ⊢; linear_combination -h
  have hgp02 : g p02 = -(a * h1 (singV 0) / h1 bot4V) := by
    have h := ext2 3 0 2 (by decide) hL3; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 3 1 = 1 by decide, show ell 3 4 = 3 by decide,
      show (Fin.removeNth 1 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 2))) = p01 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 2))) = p02 by decide,
      hr1, hr3] at h
    have hsum : (h1 bot4V * a⁻¹) * (g p01 + g p02) = 0 := by linear_combination -h
    have h0 := (mul_eq_zero.mp hsum).resolve_left hc_ne
    rw [hgp01] at h0; linear_combination h0
  have hgp03 : g p03 = a * h1 (singV 0) / h1 bot4V := by
    have h := ext2 4 0 4 (by decide) hL4; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 4))) = singV 0 by decide,
      show (Fin.removeNth 1 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 4))) = p03 by decide,
      show (Fin.removeNth 2 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 4))) = p03 by decide,
      show (Fin.removeNth 3 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 4))) = p03 by decide,
      hr1, hr2, hr3] at h
    field_simp [hhb, ha_ne] at h ⊢; linear_combination -h
  have hgp12 : g p12 = 0 := by
    have h := ext2 3 1 2 (by decide) hL3; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 3 0 = 0 by decide, show ell 3 4 = 3 by decide,
      show (Fin.removeNth 0 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = p01 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = p12 by decide,
      hr0, hr3, zero_mul] at h
    exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
  have hgp13 : g p13 = 0 := by
    have h := ext2 2 1 3 (by decide) hL2; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 2 0 = 0 by decide, show ell 2 4 = 3 by decide,
      show (Fin.removeNth 0 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 3))) = p02 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 3))) = p13 by decide,
      hr0, hr3, zero_mul] at h
    exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
  have hgp23 : g p23 = 0 := by
    have h := ext2 1 2 3 (by decide) hL1; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 1 0 = 0 by decide, show ell 1 4 = 3 by decide,
      show (Fin.removeNth 0 (fun k : Fin 5 ↦ decide (k = 2 ∨ k = 3))) = p12 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 2 ∨ k = 3))) = p23 by decide,
      hr0, hr3, zero_mul] at h
    exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
  -- Weight-3 formulas:
  have hgl0 : g (lagW3 0) = a * h1 p23 / h1 bot4V := by
    have h := ext3 2 0 1 (by decide) hL2; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide,
      show (Fin.removeNth 2 (fun k : Fin 5 ↦ decide (k ≠ 0 ∧ k ≠ 1))) = p23 by decide,
      show (Fin.removeNth 0 (fun k : Fin 5 ↦ decide (k ≠ 0 ∧ k ≠ 1))) = lagW3 0 by decide,
      show (Fin.removeNth 1 (fun k : Fin 5 ↦ decide (k ≠ 0 ∧ k ≠ 1))) = lagW3 0 by decide,
      hr0, hr1, zero_mul] at h
    field_simp [hhb, ha_ne] at h ⊢; linear_combination -h
  have hgl1 : g (lagW3 1) = 0 := by
    have h := ext3 1 1 2 (by decide) hL1; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 1 2 = 1 by decide,
      show (Fin.removeNth 2 (fun k : Fin 5 ↦ decide (k ≠ 1 ∧ k ≠ 2))) = lagW3 1 by decide,
      hr1] at h
    exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
  have hgl2 : g (lagW3 2) = 0 := by
    have h := ext3 2 2 3 (by decide) hL2; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 2 3 = 2 by decide,
      show (Fin.removeNth 3 (fun k : Fin 5 ↦ decide (k ≠ 2 ∧ k ≠ 3))) = lagW3 2 by decide,
      hr2] at h
    exact (mul_eq_zero.mp (by linear_combination h)).resolve_left hc_ne
  have hgl3 : g (lagW3 3) = 0 := by
    have h := ext3 3 3 4 (by decide) hL3; dsimp only at h
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 3 4 = 3 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k ≠ 3 ∧ k ≠ 4))) = lagW3 3 by decide,
      hr3] at h
    exact (mul_eq_zero.mp (by linear_combination -h)).resolve_left hc_ne
  exact ⟨hgp01, hgp02, hgp03, hgp12, hgp13, hgp23, hgl0, hgl1, hgl2, hgl3⟩

/-- Evaluation congruence on `p.vars` (direct via `eval₂_eq`). -/
theorem eval₂_eq_of_eq_on_vars {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {g₁ g₂ : σ → S} {p : MvPolynomial σ R}
    (h : ∀ v ∈ p.vars, g₁ v = g₂ v) :
    eval₂ f g₁ p = eval₂ f g₂ p := by
  classical
  rw [eval₂_eq, eval₂_eq]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [h v ((mem_vars_iff_mem_support v).mpr ⟨c, hc, hv⟩)]

/-- `PowerSeries.C`-specialized `eval₂` congruence on `p.vars` (avoids `CommSemiring` diamond `whnf`). -/
theorem eval₂_PS_eq_of_eq_on_vars {σ R : Type*} [CommRing R]
    {g₁ g₂ : σ → PowerSeries R} {p : MvPolynomial σ R}
    (h : ∀ v ∈ p.vars, g₁ v = g₂ v) :
    eval₂ PowerSeries.C g₁ p = eval₂ PowerSeries.C g₂ p := by
  classical
  rw [eval₂_eq, eval₂_eq]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  rw [h v ((mem_vars_iff_mem_support v).mpr ⟨c, hc, hv⟩)]

/-- If `Q.degreeOf v = 0`, then every homogeneous part `(homogPartBT d Q).degreeOf v = 0`. -/
theorem degreeOf_homogPartBT_eq_zero {d : ℕ}
    {Q : MvPolynomial (Vertex 4) K} {v : Vertex 4} (hQ : Q.degreeOf v = 0) :
    (homogPartBT d Q).degreeOf v = 0 := by
  rw [degreeOf_eq_sup]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ by
    have hc := mem_support_iff.mp hm
    rw [coeff_homogPartBT] at hc
    split_ifs at hc with hmd
    · exact (monomial_le_degreeOf v (mem_support_iff.mpr hc)).trans_eq hQ
    · exact absurd rfl hc)

private lemma UFormK_congr_on_ne_top {g₁ g₂ : Vertex 4 → K}
    (hg : ∀ w, w ≠ top4V → g₁ w = g₂ w) (i : Fin 5) (v : Vertex 4) :
    UFormK g₁ i v = UFormK g₂ i v := by
  unfold UFormK; split_ifs with hlt heq
  · rfl
  · unfold ZFormK
    refine congrArg Neg.neg (Finset.sum_congr rfl fun w _ ↦ ?_)
    split_ifs with hwt
    · rw [hg w hwt]
    · rfl
  · rfl

private lemma LFormK_congr_on_ne_top {g₁ g₂ h₁ h₂ : Vertex 4 → K}
    (hg : ∀ w, w ≠ top4V → g₁ w = g₂ w) (hh : ∀ v, h₁ v = h₂ v) (i : Fin 5) :
    LFormK g₁ h₁ i = LFormK g₂ h₂ i := by
  rw [LFormK_eq_sum_UFormK, LFormK_eq_sum_UFormK]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg₂ (· * ·) (congrArg C (hh v)) (UFormK_congr_on_ne_top hg i v)

private lemma not_weight_insertNth_false_top4V_lt (j : Fin 5) :
    ¬ weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by
  revert j; decide

private lemma not_weight_insertNth_true_top4V_lt (i : Fin 5) :
    ¬ weight (Fin.insertNth i true top4V : Vertex 5) < 4 := by
  revert i; decide

private lemma weight_insertNth_true_top4V_ne_four (i : Fin 5) :
    weight (Fin.insertNth i true top4V : Vertex 5) ≠ 4 := by
  revert i; decide

private lemma coe_aeval_oneStepCur_eq (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u₁ : Cube.InitialVertex 4 → K) (Q : MvPolynomial (Cube.InitialVertex 4) K) :
    ((aeval (oneStepCur P x u₁) Q : Polynomial K) : PowerSeries K) =
      eval₂ PowerSeries.C
        (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + PowerSeries.C (u₁ M) * PowerSeries.X) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, Polynomial.algebraMap_eq, Polynomial.coe_C, eval₂_C]
  | add p q hp hq =>
    rw [map_add, Polynomial.coe_add, eval₂_add, hp, hq]
  | mul_X p M ih =>
    rw [map_mul, aeval_X, Polynomial.coe_mul, eval₂_mul, eval₂_X, ih]
    congr 1
    unfold oneStepCur
    simp [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]

/-- First-order coefficient of `genLowerZ P x u j` equals `eval (coeff 1 u) (ZFormK g j)`. -/
theorem coeff_one_genLowerZ [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (j : Fin 5) :
    PowerSeries.coeff 1 (genLowerZ P x u j) =
      MvPolynomial.eval (fun M ↦ PowerSeries.coeff 1 (u M))
        (ZFormK (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)) j) := by
  let u₁ : Cube.InitialVertex 4 → K := fun M ↦ PowerSeries.coeff 1 (u M)
  have heq : PowerSeries.coeff 1 (genLowerZ P x u j) = PowerSeries.coeff 1 (oneStepLowerZ P x u₁ j) := by
    unfold genLowerZ oneStepLowerZ
    rw [coe_aeval_oneStepCur_eq, coe_aeval_oneStepCur_eq]
    have hcoeff (Q : MvPolynomial (Cube.InitialVertex 4) K) (k : ℕ) (hk : k ≤ 1) :
        PowerSeries.coeff k (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M) Q) =
        PowerSeries.coeff k (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + PowerSeries.C (u₁ M) * PowerSeries.X) Q) := by
      have hc0 : (fun N ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 P x N) + u N)) =
          (fun N ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 P x N) + PowerSeries.C (u₁ N) * PowerSeries.X)) := by
        funext N
        rw [map_add, map_add, PowerSeries.coeff_zero_C, hu0 N, PowerSeries.coeff_zero_mul_X]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · rw [coeff_zero_eval₂_PS_bt, coeff_zero_eval₂_PS_bt, hc0]
      · rw [coeff_one_eval₂_PS_w1, coeff_one_eval₂_PS_w1, hc0]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        rw [map_add, map_add, PowerSeries.coeff_C, ite_eq_right one_ne_zero, zero_add, zero_add,
          PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_C]
    set sA := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M) (lowerA4 (polyFn P) j)
    set sB := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M) (lowerB4 (polyFn P) j)
    set tA := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + PowerSeries.C (u₁ M) * PowerSeries.X) (lowerA4 (polyFn P) j)
    set tB := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + PowerSeries.C (u₁ M) * PowerSeries.X) (lowerB4 (polyFn P) j)
    have hA0 : PowerSeries.coeff 0 sA = PowerSeries.coeff 0 tA := hcoeff _ 0 (by omega)
    have hA1 : PowerSeries.coeff 1 sA = PowerSeries.coeff 1 tA := hcoeff _ 1 le_rfl
    have hB0 : PowerSeries.coeff 0 sB = PowerSeries.coeff 0 tB := hcoeff _ 0 (by omega)
    have hB1 : PowerSeries.coeff 1 sB = PowerSeries.coeff 1 tB := hcoeff _ 1 le_rfl
    have htA0_ne : PowerSeries.coeff 0 tA ≠ 0 := by
      have h0 : PowerSeries.coeff 0 tA = MvPolynomial.eval x (allDegA P) := by
        dsimp only [tA]; rw [coeff_zero_eval₂_PS_bt]
        have hc : (fun M ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 P x M) + PowerSeries.C (u₁ M) * PowerSeries.X)) =
            oneStepBg5 P x := funext fun M ↦ by simp
        rw [hc, eval_lowerA4 (multiAffine4_polyFn hMA)]
        have hsp : lower4 (oneStepBg5 P x) j = Function.update (splitProfX P x) top4V 0 := by
          funext v; by_cases hv : v = top4V
          · subst hv; simp only [Function.update_self, lower4, ext0]
            rw [dite_eq_right (not_weight_insertNth_false_top4V_lt j)]
          · rw [Function.update_of_ne hv, lower4, ext0, dite_eq_left (lower4_of_ne_top j hv),
              splitProfX_eq_weightFin5, oneStepBg5]
            dsimp only
            have hwf : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v' := by decide
            have hfin : (⟨weight (Fin.insertNth j false v : Vertex 5), by have := lower4_of_ne_top j hv; omega⟩ : Fin 5) = weightFin5 v :=
              Fin.ext (hwf j v)
            rw [hfin]
        rw [hsp]
        have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX P x) 1
        unfold slope4 polyFn
        simp only [Function.update_idem, eval_pderiv_top4V_splitProfX hMA] at h1 ⊢
        linear_combination h1
      rw [h0]; exact hA
    have hsA0_ne : PowerSeries.coeff 0 sA ≠ 0 := by rw [hA0]; exact htA0_ne
    have hinv0 : PowerSeries.coeff 0 (sA⁻¹) = PowerSeries.coeff 0 (tA⁻¹) := by
      have h1 := congrArg PowerSeries.constantCoeff (PowerSeries.mul_inv_cancel sA (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff]))
      have h2 := congrArg PowerSeries.constantCoeff (PowerSeries.mul_inv_cancel tA (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff]))
      rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff] at h1 h2
      rw [hA0] at h1
      exact mul_left_cancel₀ htA0_ne (h1.trans h2.symm)
    have hinv1 : PowerSeries.coeff 1 (sA⁻¹) = PowerSeries.coeff 1 (tA⁻¹) := by
      have h1 := congrArg (PowerSeries.coeff 1) (PowerSeries.mul_inv_cancel sA (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff]))
      have h2 := congrArg (PowerSeries.coeff 1) (PowerSeries.mul_inv_cancel tA (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff]))
      rw [PowerSeries.coeff_one_mul, PowerSeries.coeff_one, ite_eq_right one_ne_zero,
        ← PowerSeries.coeff_zero_eq_constantCoeff] at h1 h2
      rw [hA0, hA1, hinv0] at h1
      have hsub : PowerSeries.coeff 0 tA * (PowerSeries.coeff 1 sA⁻¹ - PowerSeries.coeff 1 tA⁻¹) = 0 := by
        linear_combination h1 - h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left htA0_ne)
    rw [PowerSeries.coeff_one_mul, PowerSeries.coeff_one_mul, map_neg, map_neg, map_neg, map_neg,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hB0, hB1, hinv0, hinv1]
  rw [heq, coeff_one_oneStepLowerZ hMA hΔ hα hA u₁ j]

/-- First-order coefficient of `genUpSer P x u i c v` (`v ≠ top4V`) equals `eval (coeff 1 u) (UFormK g i v)`. -/
theorem coeff_one_genUpSer [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (i : Fin 5) (c : K) (v : Vertex 4) (hvt : v ≠ top4V) :
    PowerSeries.coeff 1 (genUpSer P x u i c v) =
      MvPolynomial.eval (fun M ↦ PowerSeries.coeff 1 (u M))
        (UFormK (fun w ↦ MvPolynomial.eval (splitProfX P x) (pderiv w P) / MvPolynomial.eval x (allDegA P)) i v) := by
  unfold genUpSer UFormK
  split_ifs with hlt heq
  · simp
  · exact coeff_one_genLowerZ hMA hΔ hα hA hu0 _
  · exfalso
    have hwt_ins : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
    have hle := Cube.CountingCompletion.weight_le v
    have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
    have := hwt_ins i v
    omega

/-- First-order coefficient of `genUpASer P x u i` equals `eval (coeff 1 u) (LFormK g h1 i)`. -/
theorem coeff_one_genUpASer [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (i : Fin 5) :
    PowerSeries.coeff 1 (genUpASer P x u i) =
      MvPolynomial.eval (fun M ↦ PowerSeries.coeff 1 (u M))
        (LFormK (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
          (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i) := by
  unfold genUpASer
  rw [coeff_one_eval₂_PS_w1, LFormK_eq_sum_UFormK, map_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
  have hc0 : (fun v ↦ PowerSeries.coeff 0 (genUpSer P x u i 0 v)) = oneStepProfY P x 0 :=
    funext fun v ↦ coeff_zero_genUpSer hMA hΔ hα hA hu0 i 0 v
  rw [hc0]
  have htop0 : PowerSeries.coeff 1 (genUpSer P x u i 0 top4V) = 0 := by
    unfold genUpSer
    rw [dite_eq_right (not_weight_insertNth_true_top4V_lt i),
      ite_eq_right (weight_insertNth_true_top4V_ne_four i),
      PowerSeries.coeff_C, ite_eq_right one_ne_zero]
  rw [htop0, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [map_mul, eval_C, coeff_one_genUpSer hMA hΔ hα hA hu0 i 0 v (Finset.ne_of_mem_erase hv)]

private theorem lowerA4_lowerB4_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (j : Fin 5) :
    lowerA4 (polyFn P) j =
      eval₂ C (fun v ↦ if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) (pderiv top4V P) ∧
    lowerB4 (polyFn P) j =
      eval₂ C (fun v ↦ if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) (killVarBT top4V P) := by
  have hlower4_top (z : Cube.InitialVertex 4 → K) : lower4 z j top4V = 0 := by
    unfold lower4 ext0
    rw [dite_eq_right (not_weight_insertNth_false_top4V_lt j)]
  constructor
  · refine MvPolynomial.funext fun z ↦ ?_
    rw [eval_lowerA4 (multiAffine4_polyFn hMA), MvPolynomial.eval_eval₂,
      show (MvPolynomial.eval z).comp C = RingHom.id K from by ext a; simp]
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 z j) 1
    have h0' : Function.update (lower4 z j) top4V 0 = lower4 z j := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [Function.update_self, hlower4_top z]
      · exact Function.update_of_ne hv _ _
    have hs : slope4 (polyFn P) (lower4 z j) = MvPolynomial.eval (lower4 z j) (pderiv top4V P) := by
      unfold slope4 polyFn; linear_combination h1
    rw [hs]
    refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun v hv ↦ ?_
    have hvt : v ≠ top4V := fun h ↦ by
      subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
    simp [lower4, ext0, hvt, lower4_of_ne_top j hvt]
  · refine MvPolynomial.funext fun z ↦ ?_
    rw [eval_lowerB4 (multiAffine4_polyFn hMA), MvPolynomial.eval_eval₂,
      show (MvPolynomial.eval z).comp C = RingHom.id K from by ext a; simp]
    have hP := congrArg (MvPolynomial.eval (lower4 z j)) (eq_killVarBT_add_X_mul_pderiv (hMA top4V))
    simp only [map_add, map_mul, eval_X, hlower4_top z, zero_mul, add_zero] at hP
    change MvPolynomial.eval (lower4 z j) P = _
    rw [hP]
    refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun v hv ↦ ?_
    have hvt : v ≠ top4V := fun h ↦ by
      subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv (degreeOf_killVarBT_self top4V P)
    simp [lower4, ext0, hvt, lower4_of_ne_top j hvt]

private noncomputable def lowerFSer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (j : Fin 5) (w : Cube.InitialVertex 4 → PowerSeries K) (v : Vertex 4) : PowerSeries K :=
  if hv : v ≠ top4V then
    PowerSeries.C (oneStepBg5 P x ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) +
    w ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩
  else genLowerZ P x w j

private theorem eval₂_lowerFSer_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x : Fin 4 → K}
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (j : Fin 5) (w : Cube.InitialVertex 4 → PowerSeries K)
    (hw0 : ∀ M, PowerSeries.coeff 0 (w M) = 0) :
    eval₂ PowerSeries.C (lowerFSer P x j w) P = 0 := by
  obtain ⟨hlowA_eq, hlowB_eq⟩ := lowerA4_lowerB4_eq hMA j
  have hP := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hev := congrArg (eval₂ PowerSeries.C (lowerFSer P x j w)) hP
  rw [eval₂_add, eval₂_mul, eval₂_X] at hev
  have htop_f : lowerFSer P x j w top4V = genLowerZ P x w j := by
    unfold lowerFSer; rw [dite_eq_right (not_not.mpr rfl)]
  let cur : Cube.InitialVertex 4 → PowerSeries K := fun M ↦ PowerSeries.C (oneStepBg5 P x M) + w M
  have hcomp (Q : MvPolynomial (Vertex 4) K) (hQt : Q.degreeOf top4V = 0) :
      eval₂ PowerSeries.C (lowerFSer P x j w) Q =
        eval₂ PowerSeries.C cur (eval₂ C (fun v ↦ if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) Q) := by
    have h1 (R : MvPolynomial (Vertex 4) K) :
        eval₂ PowerSeries.C cur (eval₂ C (fun v ↦ if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) R) =
        eval₂ PowerSeries.C (fun v ↦ if hv : v ≠ top4V then cur ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) R := by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, hp, hq]
      | mul_X p v ih => simp only [eval₂_mul, eval₂_X, ih]; split_ifs <;> simp
    rw [h1 Q]
    refine eval₂_PS_eq_of_eq_on_vars fun v hv ↦ ?_
    have hvt : v ≠ top4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hQt
    simp [lowerFSer, cur, hvt]
  rw [hev, htop_f, hcomp (killVarBT top4V P) (degreeOf_killVarBT_self top4V P),
    hcomp (pderiv top4V P) (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)), ← hlowA_eq, ← hlowB_eq]
  unfold genLowerZ
  set sA := eval₂ PowerSeries.C cur (lowerA4 (polyFn P) j)
  set sB := eval₂ PowerSeries.C cur (lowerB4 (polyFn P) j)
  have hsA_0 : PowerSeries.coeff 0 sA = MvPolynomial.eval x (allDegA P) := by
    dsimp only [sA]; rw [coeff_zero_eval₂_PS_bt]
    have hc0 : (fun M ↦ PowerSeries.coeff 0 (cur M)) = oneStepBg5 P x := by
      funext M; rw [map_add, PowerSeries.coeff_zero_C, hw0 M, add_zero]
    rw [hc0, hlowA_eq, MvPolynomial.eval_eval₂,
      show (MvPolynomial.eval (oneStepBg5 P x)).comp C = RingHom.id K from by ext a; simp]
    have hsp : eval₂ (RingHom.id K) (fun v ↦ MvPolynomial.eval (oneStepBg5 P x)
          (if hv : v ≠ top4V then X ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0)) (pderiv top4V P) =
        MvPolynomial.eval (splitProfX P x) (pderiv top4V P) := by
      refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun v hv ↦ ?_
      have hvt : v ≠ top4V := fun h ↦ by
        subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
      rw [dite_eq_left hvt, eval_X, splitProfX_eq_weightFin5, oneStepBg5]
      dsimp only
      have hwf : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v' := by decide
      have hfin : (⟨weight (Fin.insertNth j false v : Vertex 5), by have := lower4_of_ne_top j hvt; omega⟩ : Fin 5) = weightFin5 v :=
        Fin.ext (hwf j v)
      rw [hfin]
    rw [hsp, eval_pderiv_top4V_splitProfX hMA]
  have hmul : sA * sA⁻¹ = 1 := PowerSeries.mul_inv_cancel sA
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hsA_0]; exact hA)
  calc sB + (-sB * sA⁻¹) * sA = sB - sB * (sA * sA⁻¹) := by ring
    _ = sB - sB * 1 := by rw [hmul]
    _ = 0 := by ring

/-- In Case (C3), shifting `u (singInitK 0)` at order `n ≥ 2` by `d * X^n` leaves
`genLowerZ P x' u j` unchanged at all orders `≤ n` (for all `j : Fin 5`) because `g(singV 0) = 0`,
and shifts `coeff n (genUpASer P x' u 0)` by `h1 bot4V * d`! -/
private theorem coeff_genLowerZ_shift_singInit0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hg0 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 0) P) = 0)
    {u u' : Cube.InitialVertex 4 → PowerSeries K}
    (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (hu'0 : ∀ M, PowerSeries.coeff 0 (u' M) = 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hlt : ∀ M, ∀ k < n, PowerSeries.coeff k (u M) = PowerSeries.coeff k (u' M))
    (hother : ∀ M, M ≠ singInitK 0 → PowerSeries.coeff n (u M) = PowerSeries.coeff n (u' M))
    (j : Fin 5) :
    (∀ k < n, PowerSeries.coeff k (genLowerZ P x u j) = PowerSeries.coeff k (genLowerZ P x u' j)) ∧
    PowerSeries.coeff n (genLowerZ P x u j) = PowerSeries.coeff n (genLowerZ P x u' j) := by
  let fSer := lowerFSer P x j
  have hf_zero (w : Cube.InitialVertex 4 → PowerSeries K) (hw0 : ∀ M, PowerSeries.coeff 0 (w M) = 0) :
      eval₂ PowerSeries.C (fSer w) P = 0 := eval₂_lowerFSer_eq_zero hMA hA j w hw0
  have hf_c0 (w : Cube.InitialVertex 4 → PowerSeries K) (hw0 : ∀ M, PowerSeries.coeff 0 (w M) = 0) (v : Vertex 4) :
      PowerSeries.coeff 0 (fSer w v) = splitProfX P x v := by
    dsimp only [fSer, lowerFSer]; split_ifs with hvt
    · rw [map_add, PowerSeries.coeff_zero_C, hw0, add_zero, splitProfX_eq_weightFin5, oneStepBg5]
      dsimp only
      have hwf : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v' := by decide
      have hfin : (⟨weight (Fin.insertNth j false v : Vertex 5), by have := lower4_of_ne_top j hvt; omega⟩ : Fin 5) = weightFin5 v :=
        Fin.ext (hwf j v)
      rw [hfin]
    · push Not at hvt; rw [hvt, coeff_zero_genLowerZ hMA hΔ hα hA hw0, splitProfX_eq_weightFin5]
      dsimp only; rw [show weightFin5 top4V = 4 by decide]; rfl
  have hlt_z : ∀ k < n, PowerSeries.coeff k (genLowerZ P x u j) = PowerSeries.coeff k (genLowerZ P x u' j) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k'
      · rw [coeff_zero_genLowerZ hMA hΔ hα hA hu0, coeff_zero_genLowerZ hMA hΔ hα hA hu'0]
      · have hk1 : 1 ≤ k' + 1 := by omega
        have hf_lt (v : Vertex 4) (m : ℕ) (hm : m < k' + 1) :
            PowerSeries.coeff m (fSer u v) = PowerSeries.coeff m (fSer u' v) := by
          dsimp only [fSer, lowerFSer]
          split_ifs with hvt
          · rw [map_add, map_add, hlt _ m (by omega)]
          · exact ih m hm (by omega)
        have hdiff := (coeff_eval₂_PS_diff_le_r P hk1 hf_lt).2
        have hP1 := congrArg (PowerSeries.coeff (k' + 1)) (hf_zero u hu0)
        have hP2 := congrArg (PowerSeries.coeff (k' + 1)) (hf_zero u' hu'0)
        rw [hP1, hP2, map_zero, sub_self] at hdiff
        have hg0_eq : (fun v ↦ PowerSeries.coeff 0 (fSer u' v)) = splitProfX P x := funext (hf_c0 u' hu'0)
        rw [hg0_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at hdiff
        have hrest : ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            MvPolynomial.eval (splitProfX P x) (pderiv v P) *
              (PowerSeries.coeff (k' + 1) (fSer u v) - PowerSeries.coeff (k' + 1) (fSer u' v)) = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
          dsimp only [fSer, lowerFSer]
          rw [dite_eq_left hvt, dite_eq_left hvt, map_add, map_add, hlt _ (k' + 1) hk, sub_self, mul_zero]
        rw [hrest, add_zero, eval_pderiv_top4V_splitProfX hMA] at hdiff
        dsimp only [fSer, lowerFSer] at hdiff
        rw [dite_eq_right (not_not.mpr rfl), dite_eq_right (not_not.mpr rfl)] at hdiff
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left hA)
  refine ⟨hlt_z, ?_⟩
  have hf_lt (v : Vertex 4) (m : ℕ) (hm : m < n) :
      PowerSeries.coeff m (fSer u v) = PowerSeries.coeff m (fSer u' v) := by
    dsimp only [fSer, lowerFSer]
    split_ifs with hvt
    · rw [map_add, map_add, hlt _ m hm]
    · exact hlt_z m hm
  have hdiff := (coeff_eval₂_PS_diff_le_r P hn hf_lt).2
  have hP1 := congrArg (PowerSeries.coeff n) (hf_zero u hu0)
  have hP2 := congrArg (PowerSeries.coeff n) (hf_zero u' hu'0)
  rw [hP1, hP2, map_zero, sub_self] at hdiff
  have hg0_eq : (fun v ↦ PowerSeries.coeff 0 (fSer u' v)) = splitProfX P x := funext (hf_c0 u' hu'0)
  rw [hg0_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at hdiff
  have hrest : ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
      MvPolynomial.eval (splitProfX P x) (pderiv v P) *
        (PowerSeries.coeff n (fSer u v) - PowerSeries.coeff n (fSer u' v)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
    by_cases hM : (⟨Fin.insertNth j false v, lower4_of_ne_top j hvt⟩ : Cube.InitialVertex 4) = singInitK 0
    · have hv0 : v = singV 0 := by
        have : ∀ (j' : Fin 5) (v' : Vertex 4), (Fin.insertNth j' false v' : Vertex 5) = (singInitK 0).val → v' = singV 0 := by decide
        exact this j v (congrArg Subtype.val hM)
      rw [hv0, hg0, zero_mul]
    · dsimp only [fSer, lowerFSer]
      rw [dite_eq_left hvt, dite_eq_left hvt, map_add, map_add, hother _ hM, sub_self, mul_zero]
  rw [hrest, add_zero, eval_pderiv_top4V_splitProfX hMA] at hdiff
  dsimp only [fSer, lowerFSer] at hdiff
  rw [dite_eq_right (not_not.mpr rfl), dite_eq_right (not_not.mpr rfl)] at hdiff
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff.symm).resolve_left hA)

/-- Shifting `u (singInitK 0)` at order `n ≥ 1` by `d * X^n` shifts `coeff n (genUpASer P x u 0)` by `h1 bot4V * d`! -/
private theorem coeff_genUpASer0_shift_singInit0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hg0 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 0) P) = 0)
    {u u' : Cube.InitialVertex 4 → PowerSeries K}
    (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (hu'0 : ∀ M, PowerSeries.coeff 0 (u' M) = 0)
    {n : ℕ} (hn : 1 ≤ n)
    (hlt : ∀ M, ∀ k < n, PowerSeries.coeff k (u M) = PowerSeries.coeff k (u' M))
    (hother : ∀ M, M ≠ singInitK 0 → PowerSeries.coeff n (u M) = PowerSeries.coeff n (u' M)) :
    (∀ k < n, PowerSeries.coeff k (genUpASer P x u 0) = PowerSeries.coeff k (genUpASer P x u' 0)) ∧
    PowerSeries.coeff n (genUpASer P x u 0) - PowerSeries.coeff n (genUpASer P x u' 0) =
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) *
        (PowerSeries.coeff n (u (singInitK 0)) - PowerSeries.coeff n (u' (singInitK 0))) := by
  have hz (j : Fin 5) := coeff_genLowerZ_shift_singInit0 hMA hΔ hα hA hg0 hu0 hu'0 hn hlt hother j
  have hf_lt (v : Vertex 4) (k : ℕ) (hk : k < n) :
      PowerSeries.coeff k (genUpSer P x u 0 0 v) = PowerSeries.coeff k (genUpSer P x u' 0 0 v) := by
    unfold genUpSer
    split_ifs with hlt4 heq4
    · rw [map_add, map_add, hlt _ k hk]
    · exact (hz _).1 k hk
    · rfl
  obtain ⟨hltA, hnA⟩ := coeff_eval₂_PS_diff_le_r (pderiv top4V P) hn hf_lt
  have hg0_eq : (fun v ↦ PowerSeries.coeff 0 (genUpSer P x u' 0 0 v)) = oneStepProfY P x 0 := by
    funext v; exact coeff_zero_genUpSer hMA hΔ hα hA hu'0 0 0 v
  refine ⟨hltA, ?_⟩
  rw [hg0_eq] at hnA
  change PowerSeries.coeff n (genUpASer P x u 0) - PowerSeries.coeff n (genUpASer P x u' 0) = _ at hnA
  rw [hnA, ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V)]
  have hrest : ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase bot4V,
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P)) *
        (PowerSeries.coeff n (genUpSer P x u 0 0 v) - PowerSeries.coeff n (genUpSer P x u' 0 0 v)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvb : v ≠ bot4V := Finset.ne_of_mem_erase hv
    unfold genUpSer
    split_ifs with hlt4 heq4
    · have hne : (⟨Fin.insertNth 0 true v, hlt4⟩ : Cube.InitialVertex 4) ≠ singInitK 0 := by
        intro h0; apply hvb
        have : ∀ v' : Vertex 4, (Fin.insertNth 0 true v' : Vertex 5) = (singInitK 0).val → v' = bot4V := by decide
        exact this v (congrArg Subtype.val h0)
      rw [map_add, map_add, hother _ hne, sub_self, mul_zero]
    · rw [(hz _).2, sub_self, mul_zero]
    · rw [sub_self, mul_zero]
  rw [hrest, add_zero]
  have hlt_bot : weight (Fin.insertNth 0 true bot4V : Vertex 5) < 4 := by decide
  have hbot_eq : (⟨Fin.insertNth 0 true bot4V, hlt_bot⟩ : Cube.InitialVertex 4) = singInitK 0 := by
    apply Subtype.ext; show (Fin.insertNth 0 true bot4V : Vertex 5) = (singInitK 0).val; decide
  unfold genUpSer
  rw [dite_eq_left hlt_bot, dite_eq_left hlt_bot, hbot_eq, map_add, map_add]
  ring

/-- Recursive lift of `u₀ ∈ ker L_0` on `singInitK 0` killing `genUpASer P x' u_lift 0 = 0` at ALL orders! -/
private theorem exists_kill_genUpASer0_of_C3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hg0 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 0) P) = 0)
    {u₀ : Cube.InitialVertex 4 → K}
    (hL0_u0 : MvPolynomial.eval u₀ (LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) 0) = 0) :
    ∃ u : Cube.InitialVertex 4 → PowerSeries K,
      (∀ M, PowerSeries.coeff 0 (u M) = 0) ∧
      (∀ M, PowerSeries.coeff 1 (u M) = u₀ M) ∧
      (∀ M, M ≠ singInitK 0 → u M = PowerSeries.C (u₀ M) * PowerSeries.X) ∧
      genUpASer P x u 0 = 0 := by
  classical
  set hb : K := MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P))
  have hhb : hb ≠ 0 := by
    dsimp only [hb]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  let mkU (δ : ℕ → K) : Cube.InitialVertex 4 → PowerSeries K := fun M ↦
    if M = singInitK 0 then
      PowerSeries.mk fun n ↦ if n = 0 then 0 else if n = 1 then u₀ (singInitK 0) else δ n
    else PowerSeries.C (u₀ M) * PowerSeries.X
  have hmkU_0 (δ : ℕ → K) (M : Cube.InitialVertex 4) : PowerSeries.coeff 0 (mkU δ M) = 0 := by
    dsimp only [mkU]; split_ifs <;> simp
  have hmkU_1 (δ : ℕ → K) (M : Cube.InitialVertex 4) : PowerSeries.coeff 1 (mkU δ M) = u₀ M := by
    dsimp only [mkU]; split_ifs with h
    · subst h; simp
    · simp
  -- Define `δ : ℕ → K` by `Nat.strongRec`:
  let δ : ℕ → K := Nat.strongRec fun n rec ↦
    if hn : 2 ≤ n then
      -(hb⁻¹ * PowerSeries.coeff n (genUpASer P x (mkU (fun k ↦ if hk : k < n then rec k hk else 0)) 0))
    else 0
  have hδ_def (n : ℕ) (hn : 2 ≤ n) :
      δ n = -(hb⁻¹ * PowerSeries.coeff n (genUpASer P x (mkU (fun k ↦ if k < n then δ k else 0)) 0)) := by
    have h := Nat.strongRec_eq (fun n rec ↦
      if hn : 2 ≤ n then
        -(hb⁻¹ * PowerSeries.coeff n (genUpASer P x (mkU (fun k ↦ if hk : k < n then rec k hk else 0)) 0))
      else 0) n
    dsimp only [δ] at h ⊢
    rw [h, dite_eq_left hn]
    refine congrArg (fun f ↦ -(hb⁻¹ * PowerSeries.coeff n (genUpASer P x f 0))) ?_
    funext M; dsimp only [mkU]; split_ifs with hM <;> rfl
  refine ⟨mkU δ, hmkU_0 δ, hmkU_1 δ, fun M hM ↦ by simp [mkU, hM], ?_⟩
  ext n
  rw [map_zero]
  match n with
  | 0 =>
    rw [genUpASer, coeff_zero_eval₂_PS_bt]
    have hg0_eq : (fun v ↦ PowerSeries.coeff 0 (genUpSer P x (mkU δ) 0 0 v)) = oneStepProfY P x 0 := by
      funext v; exact coeff_zero_genUpSer hMA hΔ hα hA (hmkU_0 δ) 0 0 v
    rw [hg0_eq, eval_pderiv_top4V_oneStepProfY hMA]
    have h0 := congrArg (MvPolynomial.eval x) hA1
    rw [eval_clearedA1 P x hα, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα)
  | 1 =>
    rw [coeff_one_genUpASer hMA hΔ hα hA (hmkU_0 δ) 0]
    have heq : (fun M ↦ PowerSeries.coeff 1 (mkU δ M)) = u₀ := funext (hmkU_1 δ)
    rw [heq]; exact hL0_u0
  | n + 2 =>
    let δ_prev : ℕ → K := fun k ↦ if k < n + 2 then δ k else 0
    have hlt : ∀ M, ∀ k < n + 2, PowerSeries.coeff k (mkU δ M) = PowerSeries.coeff k (mkU δ_prev M) := by
      intro M k hk; dsimp only [mkU, δ_prev]; split_ifs <;> simp_all
    have hother : ∀ M, M ≠ singInitK 0 → PowerSeries.coeff (n + 2) (mkU δ M) = PowerSeries.coeff (n + 2) (mkU δ_prev M) := by
      intro M hM; simp [mkU, hM]
    have hsh := (coeff_genUpASer0_shift_singInit0 hMA hΔ hα hA hg0 (hmkU_0 δ) (hmkU_0 δ_prev)
      (by omega) hlt hother).2
    have hc_δ : PowerSeries.coeff (n + 2) (mkU δ (singInitK 0)) = δ (n + 2) := by simp [mkU]
    have hc_p : PowerSeries.coeff (n + 2) (mkU δ_prev (singInitK 0)) = 0 := by simp [mkU, δ_prev]
    rw [hc_δ, hc_p, sub_zero, hδ_def (n + 2) (by omega)] at hsh
    change PowerSeries.coeff (n + 2) (genUpASer P x (mkU δ) 0) -
      PowerSeries.coeff (n + 2) (genUpASer P x (mkU δ_prev) 0) =
      hb * -(hb⁻¹ * PowerSeries.coeff (n + 2) (genUpASer P x (mkU δ_prev) 0)) at hsh
    have hmul : hb * -(hb⁻¹ * PowerSeries.coeff (n + 2) (genUpASer P x (mkU δ_prev) 0)) =
        -PowerSeries.coeff (n + 2) (genUpASer P x (mkU δ_prev) 0) := by
      field_simp [hhb]
    rw [hmul] at hsh
    linear_combination hsh

/-- Step 1 of Case (C3) exclusion: for every `sv ≠ 0`, at `x' = xShift0 P x sv`,
`g' = g` on all `v ≠ top4V`! -/
private theorem rank1_zero_four_s_indep [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hCand : AllDegCandidate P)
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    (hrank_all : ∀ x' : Fin 4 → K,
      MvPolynomial.eval (midTriple x') (allDegAlpha P) ≠ 0 →
      MvPolynomial.eval x' (allDegA P) ≠ 0 →
      ∃ (L₀' : MvPolynomial (Cube.InitialVertex 4) K) (s' : Fin 5 → K),
        ∀ i : Fin 5, LFormK
          (fun v ↦ MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P))
          (fun v ↦ MvPolynomial.eval (oneStepProfY P x' 0) (pderiv v (pderiv top4V P))) i = C (s' i) * L₀')
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hW0 : MvPolynomial.eval (midTriple x) (wronskian0 P) ≠ 0)
    (hW0sh : MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) ≠ 0)
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL : ∀ i : Fin 5, LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀)
    (hs1 : s 1 = 0) (hs2 : s 2 = 0) (hs3 : s 3 = 0) (hs4 : s 4 = 0)
    (hp0 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 0) P) / MvPolynomial.eval x (allDegA P) = 0)
    (hp1_ne : MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P) ≠ 0)
    (hp2 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 2) P) / MvPolynomial.eval x (allDegA P) =
      -(MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P)))
    (hp3 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 3) P) / MvPolynomial.eval x (allDegA P) =
      MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))
    (hr0 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 0) (pderiv top4V P)) /
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) = 0)
    (hr1 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 1) (pderiv top4V P)) /
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
      (MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))⁻¹)
    (hr2 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
      -(MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))⁻¹)
    (hr3 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
      (MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))⁻¹)
    (sv : K) (hsv : sv ≠ 0) :
    let x' := xShift0 P x sv
    MvPolynomial.eval x' (allDegA P) ≠ 0 ∧
    (∀ v : Vertex 4, v ≠ top4V →
      MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P) =
      MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)) := by
  intro x'
  have hMA := hCand.multiAffine
  have hc := hCand.consistent
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
  set a : K := g (singV 1)
  have ha_ne : a ≠ 0 := hp1_ne
  have hhb : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  have hh1_0 : h1 (lagW3 0) = 0 := by
    have h := hr0; change h1 (lagW3 0) / h1 bot4V = 0 at h; exact (div_eq_zero_iff.mp h).resolve_right hhb
  have hh1_1 : h1 (lagW3 1) = h1 bot4V * a⁻¹ := by
    have h := hr1; change h1 (lagW3 1) / h1 bot4V = a⁻¹ at h; field_simp [hhb, ha_ne] at h ⊢; linear_combination h
  have hh1_2 : h1 (lagW3 2) = -(h1 bot4V * a⁻¹) := by
    have h := hr2; change h1 (lagW3 2) / h1 bot4V = -a⁻¹ at h; field_simp [hhb, ha_ne] at h ⊢; linear_combination h
  have hh1_3 : h1 (lagW3 3) = h1 bot4V * a⁻¹ := by
    have h := hr3; change h1 (lagW3 3) / h1 bot4V = a⁻¹ at h; field_simp [hhb, ha_ne] at h ⊢; linear_combination h
  have hg_f := rank1_zero_four_g_formula (by rw [hL 1, hs1, map_zero, zero_mul])
    (by rw [hL 2, hs2, map_zero, zero_mul]) (by rw [hL 3, hs3, map_zero, zero_mul])
    (by rw [hL 4, hs4, map_zero, zero_mul]) hhb ha_ne hh1_0 hh1_1 hh1_2 hh1_3
  have hgbot : g bot4V = 0 := by dsimp only [g]; rw [eval_pderiv_bot4V_splitProfX_eq_zero hMA hα, zero_div]
  let g' : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P)
  have hmid' : midTriple x' = midTriple x := midTriple_xShift0 P x sv
  have hα' : MvPolynomial.eval (midTriple x') (allDegAlpha P) ≠ 0 := by rw [hmid']; exact hα
  have hA' : MvPolynomial.eval x' (allDegA P) ≠ 0 := by
    rw [eval_allDegA_xShift0 P hα sv]; exact mul_ne_zero hα hsv
  have hsh' : shift4Val P x' = shift4Val P x := by
    unfold shift4Val x4Val
    exact congrArg (fun t : Fin 3 → K ↦
      ![t 0, t 1, t 2, -(MvPolynomial.eval t (allDegBeta P)) / MvPolynomial.eval t (allDegAlpha P)]) hmid'
  have hY' : oneStepProfY P x' 0 = oneStepProfY P x 0 := by
    funext v; rw [oneStepProfY_eq_weightFin5_bt, oneStepProfY_eq_weightFin5_bt]
    dsimp only
    have hx4' : x4Val P x' = x4Val P x := by unfold x4Val; rw [hmid']
    rw [hx4']
    exact congrArg (fun t : Fin 3 → K ↦ ![t 0, t 1, t 2, x4Val P x, 0] (weightFin5 v)) hmid'
  have hh1_eq : (fun v ↦ MvPolynomial.eval (oneStepProfY P x' 0) (pderiv v (pderiv top4V P))) = h1 := by
    funext v; rw [hY']
  obtain ⟨L₀', s', hL'⟩ := hrank_all x' hα' hA'
  rw [hh1_eq] at hL'
  set r : Fin 4 → K := fun q ↦ h1 (lagW3 q) / h1 bot4V
  set p' : Fin 4 → K := fun k ↦ g' (singV k)
  have hr0' : r 0 = 0 := hr0
  have hsub0 : singletonBlock r p' 0 0 - singletonBlock r p' 1 0 = 1 := by
    have h := singletonBlock_row_sub r p' 0 0
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.reduceEq, ite_true, ite_false,
      hr0', zero_mul, sub_zero, mul_one] at h
    exact h
  have hM1'_ne : singletonBlock r p' ≠ 0 := fun h0 ↦ by
    rw [h0] at hsub0; simp at hsub0
  have hs01_ne : s' 0 ≠ s' 1 := by
    intro heq
    have h0 := coeff_LFormK_singInitK_eq_singletonBlock (g := g') hhb 0 0
    have h1' := coeff_LFormK_singInitK_eq_singletonBlock (g := g') hhb 1 0
    rw [hL' 0, coeff_C_mul] at h0; rw [hL' 1, coeff_C_mul, ← heq] at h1'
    have heq_m : h1 bot4V * singletonBlock r p' 0 0 = h1 bot4V * singletonBlock r p' 1 0 := h0.symm.trans h1'
    have : singletonBlock r p' 0 0 - singletonBlock r p' 1 0 = 0 := sub_eq_zero.mpr (mul_left_cancel₀ hhb heq_m)
    rw [hsub0] at this; exact one_ne_zero this
  have hW0' : MvPolynomial.eval (midTriple x') (wronskian0 P) ≠ 0 := by rw [hmid']; exact hW0
  have hsum_p'' : g' (singV 0) + g' (singV 1) + g' (singV 2) + g' (singV 3) ≠ 0 := by
    have hsum := sum_w1_pderiv_splitProfX_eq_wronskian0 hMA hΔ hα'
    intro h0
    have h1' : ∑ k : Fin 4, MvPolynomial.eval (splitProfX P x') (pderiv (singV k) P) = 0 := by
      have : ∑ k : Fin 4, MvPolynomial.eval (splitProfX P x') (pderiv (singV k) P) =
          (g' (singV 0) + g' (singV 1) + g' (singV 2) + g' (singV 3)) * MvPolynomial.eval x' (allDegA P) := by
        rw [Fin.sum_univ_four]; dsimp only [g']; field_simp [hA']
      rw [this, h0, zero_mul]
    rw [h1', mul_zero] at hsum
    rcases mul_eq_zero.mp hsum.symm with h2' | h2'
    · exact hA' h2'
    · exact hW0' h2'
  rcases rank1_M1_cases hhb hsum_p'' hL' hM1'_ne with hC1 | hC2 | hC2' | hC3 | hC3'
  · exfalso
    have hL0'_ne : L₀' ≠ 0 := fun h0 ↦ hM1'_ne (by
      ext i m
      have hc0 := coeff_LFormK_singInitK_eq_singletonBlock (g := g') hhb i m
      rw [hL' i, h0, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
      exact (mul_eq_zero.mp hc0.symm).resolve_left hhb)
    have hL'' := hL'; rw [← hh1_eq] at hL''
    exact not_worldI_rank1_all_nonzero hMA hc hΔ hA1 hB1 hα' hA'
      (by rw [hsh']; exact hα1) hW0' (by rw [hsh']; exact hW0sh) hL0'_ne hL'' hC1.1 hC1.2.1 hC1.2.2
  · exact absurd (hC2.1.trans hC2.2.1.symm) hs01_ne
  · exact absurd (hC2'.2.2.2.2.trans hC2'.2.2.2.1.symm) hs01_ne
  · obtain ⟨_, hs1', hs2', hs3', hs4', hp0', hp2', hp3', _, _, hr1', _, _⟩ := hC3
    dsimp only at hp0' hp2' hp3' hr1'
    have hp1'_eq : g' (singV 1) = a := by
      have h1' : a⁻¹ = (g' (singV 1))⁻¹ := hr1.symm.trans hr1'
      exact inv_injective h1'.symm
    have hg'_f := rank1_zero_four_g_formula (by rw [hL' 1, hs1', map_zero, zero_mul])
      (by rw [hL' 2, hs2', map_zero, zero_mul]) (by rw [hL' 3, hs3', map_zero, zero_mul])
      (by rw [hL' 4, hs4', map_zero, zero_mul]) hhb ha_ne hh1_0 hh1_1 hh1_2 hh1_3
    have hg'bot : g' bot4V = 0 := by dsimp only [g']; rw [eval_pderiv_bot4V_splitProfX_eq_zero hMA hα', zero_div]
    refine ⟨hA', fun v hv ↦ ?_⟩
    have hlt4 : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
      omega
    interval_cases hw : weight v
    · have hv_eq : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hw)
      rw [hv_eq]; exact hg'bot.trans hgbot.symm
    · obtain ⟨k, rfl⟩ : ∃ k : Fin 4, v = singV k := by
        have : ∀ w : Vertex 4, weight w = 1 → ∃ k : Fin 4, w = singV k := by decide
        exact this v hw
      fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hp0'.trans hp0.symm
      · exact hp1'_eq
      · exact hp2'.trans ((congrArg Neg.neg hp1'_eq).trans hp2.symm)
      · exact hp3'.trans (hp1'_eq.trans hp3.symm)
    · rcases vertex4_weight2_cases_z4 v hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hg'_f.1.trans hg_f.1.symm
      · exact hg'_f.2.1.trans hg_f.2.1.symm
      · exact hg'_f.2.2.1.trans hg_f.2.2.1.symm
      · exact hg'_f.2.2.2.1.trans hg_f.2.2.2.1.symm
      · exact hg'_f.2.2.2.2.1.trans hg_f.2.2.2.2.1.symm
      · exact hg'_f.2.2.2.2.2.1.trans hg_f.2.2.2.2.2.1.symm
    · obtain ⟨q, rfl⟩ : ∃ q : Fin 4, v = lagW3 q := by
        have : ∀ w : Vertex 4, weight w = 3 → ∃ q : Fin 4, w = lagW3 q := by decide
        exact this v hw
      fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact hg'_f.2.2.2.2.2.2.1.trans hg_f.2.2.2.2.2.2.1.symm
      · exact hg'_f.2.2.2.2.2.2.2.1.trans hg_f.2.2.2.2.2.2.2.1.symm
      · exact hg'_f.2.2.2.2.2.2.2.2.1.trans hg_f.2.2.2.2.2.2.2.2.1.symm
      · exact hg'_f.2.2.2.2.2.2.2.2.2.trans hg_f.2.2.2.2.2.2.2.2.2.symm
  · exact absurd (hC3'.2.1.trans hC3'.2.2.1.symm) hs01_ne

/-- Step 3 of Case (C3) exclusion: for any `u₀ ∈ ker L_0` with `Dry(U₀(u₀)) ≠ 0`,
`Drx(u₀_low 1) = 0` via recursive `genUpASer 0 = 0` lift and `s = 1` vs `s = 2` subtraction! -/
private theorem rank1_zero_four_kill_d1 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hp0 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 0) P) / MvPolynomial.eval x (allDegA P) = 0)
    (hp1_ne : MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P) ≠ 0)
    (hh1_0 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 0) (pderiv top4V P)) = 0)
    (hh1_1 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 1) (pderiv top4V P)) =
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) *
        (MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))⁻¹)
    (hh1_2 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) =
      -(MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) *
        (MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))⁻¹))
    (hh1_3 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) =
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) *
        (MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))⁻¹)
    (hxs_prop : ∀ sv : K, sv ≠ 0 →
      MvPolynomial.eval (xShift0 P x sv) (allDegA P) ≠ 0 ∧
      (∀ v : Vertex 4, v ≠ top4V →
        MvPolynomial.eval (splitProfX P (xShift0 P x sv)) (pderiv v P) / MvPolynomial.eval (xShift0 P x sv) (allDegA P) =
        MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)))
    {rx ry : ℕ} (hrx_ge1 : 1 ≤ rx) (hry_ge1 : 1 ≤ ry)
    (hvan_x : ∀ k < rx, homogPartBT k (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    (hvan_y : ∀ k < ry, homogPartBT k (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P)) = 0)
    (u₀ : Cube.InitialVertex 4 → K)
    (hu0_ker : MvPolynomial.eval u₀ (LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) 0) = 0)
    (hDry_nz : MvPolynomial.eval (fun v ↦ if v ≠ top4V then MvPolynomial.eval u₀ (UFormK
      (fun w ↦ MvPolynomial.eval (splitProfX P x) (pderiv w P) / MvPolynomial.eval x (allDegA P)) 0 v) else 0)
      (homogPartBT ry (shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P))) ≠ 0) :
    MvPolynomial.eval (fun v ↦ if hv : v ≠ top4V then u₀ ⟨Fin.insertNth 1 false v, lower4_of_ne_top 1 hv⟩ else 0)
      (homogPartBT rx (shiftPolyBT (midProf (midTriple x)) (botTopDisc P))) = 0 := by
  classical
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
  set a : K := g (singV 1)
  have ha_ne : a ≠ 0 := hp1_ne
  have hhb : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  let Qx := shiftPolyBT (midProf (midTriple x)) (botTopDisc P)
  let Qy := shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P)
  let Drx := homogPartBT rx Qx
  let Dry := homogPartBT ry Qy
  have hkill_s (sv : K) (hsv : sv ≠ 0) :
      ∃ u : Cube.InitialVertex 4 → PowerSeries K,
        (∀ M, PowerSeries.coeff 0 (u M) = 0) ∧
        (∀ M, PowerSeries.coeff 1 (u M) = u₀ M) ∧
        (∀ M, M ≠ singInitK 0 → u M = PowerSeries.C (u₀ M) * PowerSeries.X) ∧
        (∀ i : Fin 5, genUpASer P (xShift0 P x sv) u i = 0) := by
    let x' := xShift0 P x sv
    have hmid' : midTriple x' = midTriple x := midTriple_xShift0 P x sv
    have hα' : MvPolynomial.eval (midTriple x') (allDegAlpha P) ≠ 0 := by rw [hmid']; exact hα
    have hsh' : shift4Val P x' = shift4Val P x := by
      unfold shift4Val x4Val
      exact congrArg (fun t : Fin 3 → K ↦
        ![t 0, t 1, t 2, -(MvPolynomial.eval t (allDegBeta P)) / MvPolynomial.eval t (allDegAlpha P)]) hmid'
    have hα1' : MvPolynomial.eval (midTriple (shift4Val P x')) (allDegAlpha P) ≠ 0 := by rw [hsh']; exact hα1
    have hY' : oneStepProfY P x' 0 = oneStepProfY P x 0 := by
      funext v; rw [oneStepProfY_eq_weightFin5_bt, oneStepProfY_eq_weightFin5_bt]
      dsimp only
      have hx4' : x4Val P x' = x4Val P x := by unfold x4Val; rw [hmid']
      rw [hx4']
      exact congrArg (fun t : Fin 3 → K ↦ ![t 0, t 1, t 2, x4Val P x, 0] (weightFin5 v)) hmid'
    obtain ⟨hA', hg'_eq⟩ := hxs_prop sv hsv
    have hg0' : MvPolynomial.eval (splitProfX P x') (pderiv (singV 0) P) = 0 := by
      have h0 := hg'_eq (singV 0) (by decide)
      rw [hp0] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right hA'
    have hL0_eq : LFormK (fun v ↦ MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P))
        (fun v ↦ MvPolynomial.eval (oneStepProfY P x' 0) (pderiv v (pderiv top4V P))) 0 = LFormK g h1 0 :=
      LFormK_congr_on_ne_top hg'_eq (fun v ↦ by dsimp only [h1]; rw [hY']) 0
    obtain ⟨u, hu0, hu1, hu_other, hA0_zero⟩ :=
      exists_kill_genUpASer0_of_C3 hMA hΔ hA1 hα' hA' hα1' hg0' (by rw [hL0_eq]; exact hu0_ker)
    have hB0_ne : genUpBSer P x' u 0 0 ≠ 0 := by
      intro hB0_zero
      have hgid := congrArg (eval₂ PowerSeries.C (genUpSer P x' u 0 0)) (botTop_grand_identity hMA)
      simp only [eval₂_mul, eval₂_add] at hgid
      change eval₂ PowerSeries.C (genUpSer P x' u 0 0) (botTopC11 P) * genUpBSer P x' u 0 0 =
        genUpASer P x' u 0 * eval₂ PowerSeries.C (genUpSer P x' u 0 0) (pderiv bot4V P) +
        eval₂ PowerSeries.C (genUpSer P x' u 0 0) (botTopDisc P) at hgid
      rw [hB0_zero, hA0_zero, mul_zero, zero_mul, zero_add] at hgid
      have hcr := congrArg (PowerSeries.coeff ry) hgid.symm
      rw [map_zero] at hcr
      have hbase : ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V →
          PowerSeries.coeff 0 (genUpSer P x' u 0 0 v) = midProf (midTriple (shift4Val P x)) v := by
        intro v hvb hvt
        rw [coeff_zero_genUpSer hMA hΔ hα' hA' hu0 0 0 v, hY', oneStepProfY_eq_weightFin5_bt, midProf]
        dsimp only
        have hw0 : weightFin5 v ≠ 0 := fun h ↦ hvb ((weightFin5_eq_zero_iff v).mp h)
        have hw4 : weightFin5 v ≠ 4 := fun h ↦ hvt ((weightFin5_eq_four_iff v).mp h)
        generalize hk : weightFin5 v = k; rw [hk] at hw0 hw4
        fin_cases k <;> simp_all [shift4Val, midTriple]
      let f_mid : Vertex 4 → PowerSeries K := fun v ↦
        if v ≠ bot4V ∧ v ≠ top4V then genUpSer P x' u 0 0 v else 0
      have heq_disc : eval₂ PowerSeries.C (genUpSer P x' u 0 0) (botTopDisc P) =
          eval₂ PowerSeries.C f_mid (botTopDisc P) := by
        refine eval₂_PS_eq_of_eq_on_vars fun v hv ↦ ?_
        have hdeg_bt := botTopDisc_deg_bot_top hMA
        have hvb : v ≠ bot4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hdeg_bt.1
        have hvt : v ≠ top4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hdeg_bt.2
        simp [f_mid, hvb, hvt]
      rw [heq_disc] at hcr
      have hf_mid_0 : (fun v ↦ PowerSeries.coeff 0 (f_mid v)) = midProf (midTriple (shift4Val P x)) := by
        funext v; dsimp only [f_mid]; split_ifs with h
        · exact hbase v h.1 h.2
        · rw [map_zero, midProf]
          rcases not_and_or.mp h with hvb | hvt
          · push Not at hvb; rw [hvb, show weightFin5 bot4V = 0 by decide]; rfl
          · push Not at hvt; rw [hvt, show weightFin5 top4V = 4 by decide]; rfl
      let δ_mid : Vertex 4 → PowerSeries K := fun v ↦ f_mid v - PowerSeries.C (midProf (midTriple (shift4Val P x)) v)
      have hf_eq_add : f_mid = fun v ↦ PowerSeries.C (midProf (midTriple (shift4Val P x)) v) + δ_mid v := by
        funext v; dsimp only [δ_mid]; ring
      have hδ0 : ∀ v : Vertex 4, PowerSeries.coeff 0 (δ_mid v) = 0 := fun v ↦ by
        dsimp only [δ_mid]; rw [map_sub, PowerSeries.coeff_zero_C, congrFun hf_mid_0 v, sub_self]
      have hδ1 : (fun v ↦ PowerSeries.coeff 1 (δ_mid v)) = fun v ↦ PowerSeries.coeff 1 (f_mid v) := by
        funext v; dsimp only [δ_mid]; rw [map_sub, PowerSeries.coeff_C, ite_eq_right one_ne_zero, sub_zero]
      rw [hf_eq_add, eval₂_PS_eq_shiftPolyBT] at hcr
      have hcoeff_ry := (coeff_eval₂_PS_of_minOrder hvan_y hδ0).2
      rw [hcoeff_ry, hδ1] at hcr
      have hev_eq : MvPolynomial.eval (fun v ↦ PowerSeries.coeff 1 (f_mid v)) Dry =
          MvPolynomial.eval (fun v ↦ if v ≠ top4V then MvPolynomial.eval u₀ (UFormK g 0 v) else 0) Dry := by
        refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun v hv ↦ ?_
        have hdeg_Qy := botTopDisc_deg_bot_top hMA
        have hvb : v ≠ bot4V := fun h ↦ by
          subst h
          exact mem_vars_iff_degreeOf_ne_zero.mp hv
            (degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ hdeg_Qy.1))
        have hvt : v ≠ top4V := fun h ↦ by
          subst h
          exact mem_vars_iff_degreeOf_ne_zero.mp hv
            (degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ hdeg_Qy.2))
        dsimp only [f_mid]
        rw [if_pos ⟨hvb, hvt⟩, if_pos hvt,
          coeff_one_genUpSer hMA hΔ hα' hA' hu0 0 0 v hvt, UFormK_congr_on_ne_top hg'_eq 0 v,
          show (fun M ↦ PowerSeries.coeff 1 (u M)) = u₀ from funext hu1]
      rw [hev_eq] at hcr
      exact hDry_nz hcr
    refine ⟨u, hu0, hu1, hu_other, fun i ↦ ?_⟩
    have hcr := allDeg_oneStep_general_series_cross_eq hMA hc hA' u hu0 0 i 0
    rw [hA0_zero, mul_zero] at hcr
    exact (mul_eq_zero.mp hcr).resolve_left hB0_ne
  obtain ⟨u₁, hu₁0, hu₁1, hu₁_other, hA₁_0⟩ := hkill_s 1 one_ne_zero
  obtain ⟨u₂, hu₂0, hu₂1, hu₂_other, hA₂_0⟩ := hkill_s 2 (two_ne_zero (α := K))
  have hu12_lt : ∀ k < rx, ∀ M : Cube.InitialVertex 4, PowerSeries.coeff k (u₁ M) = PowerSeries.coeff k (u₂ M) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro M
      by_cases hM : M = singInitK 0
      · subst hM
        match k with
        | 0 => rw [hu₁0, hu₂0]
        | 1 => rw [hu₁1, hu₂1]
        | m + 2 =>
          have hc1 := (coeff_genUpASer_xShift0_le_r hMA hΔ hα hrx_ge1 hvan_x one_ne_zero hu₁0 0).1 (m + 2) hk
          have hc2 := (coeff_genUpASer_xShift0_le_r hMA hΔ hα hrx_ge1 hvan_x (two_ne_zero (α := K)) hu₂0 0).1 (m + 2) hk
          rw [hA₁_0 0, map_zero] at hc1; rw [hA₂_0 0, map_zero] at hc2
          have hlt' : ∀ N, ∀ t < m + 2, PowerSeries.coeff t (u₁ N) = PowerSeries.coeff t (u₂ N) :=
            fun N t ht ↦ ih t ht (by omega) N
          have hoth' : ∀ N, N ≠ singInitK 0 → PowerSeries.coeff (m + 2) (u₁ N) = PowerSeries.coeff (m + 2) (u₂ N) := by
            intro N hN; rw [hu₁_other N hN, hu₂_other N hN]
          have hA1' := (hxs_prop 1 one_ne_zero).1
          have hg0_1 : MvPolynomial.eval (splitProfX P (xShift0 P x 1)) (pderiv (singV 0) P) = 0 := by
            have h0 := (hxs_prop 1 one_ne_zero).2 (singV 0) (by decide)
            rw [hp0] at h0
            exact (div_eq_zero_iff.mp h0).resolve_right hA1'
          have hsh := (coeff_genUpASer0_shift_singInit0 hMA hΔ (by rw [midTriple_xShift0]; exact hα) hA1' hg0_1
            hu₁0 hu₂0 (by omega) hlt' hoth').2
          have hinf2 := (coeff_genUpASer_xShift0_le_r hMA hΔ hα hrx_ge1 hvan_x one_ne_zero hu₂0 0).1 (m + 2) hk
          rw [hA₁_0 0, map_zero, hinf2, ← hc2, sub_self] at hsh
          have hY1 : oneStepProfY P (xShift0 P x 1) 0 = oneStepProfY P x 0 := by
            funext v; rw [oneStepProfY_eq_weightFin5_bt, oneStepProfY_eq_weightFin5_bt]
            dsimp only
            have hmid1 : midTriple (xShift0 P x 1) = midTriple x := midTriple_xShift0 P x 1
            have hx4' : x4Val P (xShift0 P x 1) = x4Val P x := by unfold x4Val; rw [hmid1]
            rw [hx4']
            exact congrArg (fun t : Fin 3 → K ↦ ![t 0, t 1, t 2, x4Val P x, 0] (weightFin5 v)) hmid1
          rw [hY1] at hsh
          exact sub_eq_zero.mp ((mul_eq_zero.mp hsh.symm).resolve_left hhb)
      · rw [hu₁_other M hM, hu₂_other M hM]
  have hinf_eq (i : Fin 5) (hi0 : i ≠ 0) :
      PowerSeries.coeff rx (infUpASer P x u₁ i) = PowerSeries.coeff rx (infUpASer P x u₂ i) := by
    have hinfZ_eq (j : Fin 5) (k : ℕ) (hk : k ≤ rx) :
        PowerSeries.coeff k (infLowerZ P x u₁ j) = PowerSeries.coeff k (infLowerZ P x u₂ j) := by
      have hA1' := (hxs_prop 1 one_ne_zero).1
      have hg0_1 : MvPolynomial.eval (splitProfX P (xShift0 P x 1)) (pderiv (singV 0) P) = 0 := by
        have h0 := (hxs_prop 1 one_ne_zero).2 (singV 0) (by decide)
        rw [hp0] at h0
        exact (div_eq_zero_iff.mp h0).resolve_right hA1'
      have hz12 := coeff_genLowerZ_shift_singInit0 hMA hΔ (by rw [midTriple_xShift0]; exact hα) hA1' hg0_1
        hu₁0 hu₂0 hrx_ge1 (fun M t ht ↦ hu12_lt t ht M)
        (fun M hM ↦ by rw [hu₁_other M hM, hu₂_other M hM]) j
      rcases lt_or_eq_of_le hk with hlt_k | rfl
      · rw [← (coeff_genLowerZ_xShift0_le_r hMA hα hvan_x one_ne_zero hu₁0 j).1 k hlt_k,
            ← (coeff_genLowerZ_xShift0_le_r hMA hα hvan_x one_ne_zero hu₂0 j).1 k hlt_k]
        exact hz12.1 k hlt_k
      · have h1' := (coeff_genLowerZ_xShift0_le_r hMA hα hvan_x one_ne_zero hu₁0 j).2
        have h2' := (coeff_genLowerZ_xShift0_le_r hMA hα hvan_x one_ne_zero hu₂0 j).2
        have hlow_eq : (fun v : Vertex 4 ↦ if hv : v ≠ top4V then PowerSeries.coeff 1 (u₁ ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) else 0) =
            (fun v : Vertex 4 ↦ if hv : v ≠ top4V then PowerSeries.coeff 1 (u₂ ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) else 0) := by
          funext v; split_ifs with hv
          · rw [hu₁1, hu₂1]
          · rfl
        rw [hlow_eq] at h1'
        linear_combination -h1' + h2' + hz12.2
    have hser_eq (v : Vertex 4) (k : ℕ) (hk : k ≤ rx) :
        PowerSeries.coeff k (infUpSer P x u₁ i 0 v) = PowerSeries.coeff k (infUpSer P x u₂ i 0 v) := by
      unfold infUpSer
      split_ifs with hlt4 heq4
      · have hne_s0 : (⟨Fin.insertNth i true v, hlt4⟩ : Cube.InitialVertex 4) ≠ singInitK 0 := by
          intro h0; apply hi0
          have hbit := congrArg (fun M : Cube.InitialVertex 4 ↦ M.val i) h0
          simp only [Fin.insertNth_apply_same, singInitK] at hbit
          have : decide (i = 0) = true := hbit.symm
          exact of_decide_eq_true this
        rw [hu₁_other _ hne_s0, hu₂_other _ hne_s0]
      · exact hinfZ_eq _ k hk
      · rfl
    have hdiff := (coeff_eval₂_PS_diff_le_r (pderiv top4V P) hrx_ge1
      (fun v k hk ↦ hser_eq v k (le_of_lt hk))).2
    have hsum0 : ∑ v : Vertex 4,
        MvPolynomial.eval (fun w ↦ PowerSeries.coeff 0 (infUpSer P x u₂ i 0 w)) (pderiv v (pderiv top4V P)) *
          (PowerSeries.coeff rx (infUpSer P x u₁ i 0 v) - PowerSeries.coeff rx (infUpSer P x u₂ i 0 v)) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by rw [hser_eq v rx le_rfl, sub_self, mul_zero]
    rw [hsum0] at hdiff
    exact sub_eq_zero.mp hdiff
  let d (j : Fin 5) : K := MvPolynomial.eval
    (fun v ↦ if hv : v ≠ top4V then u₀ ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) Drx
  have hd_eq (i : Fin 5) (hi0 : i ≠ 0) :
      d (i.succAbove 1) - d (i.succAbove 2) + d (i.succAbove 3) = 0 := by
    have hc1 := (coeff_genUpASer_xShift0_le_r hMA hΔ hα hrx_ge1 hvan_x one_ne_zero hu₁0 i).2
    have hc2 := (coeff_genUpASer_xShift0_le_r hMA hΔ hα hrx_ge1 hvan_x (two_ne_zero (α := K)) hu₂0 i).2
    rw [hA₁_0 i, map_zero] at hc1; rw [hA₂_0 i, map_zero] at hc2
    have hlow1 (j : Fin 5) : (fun v : Vertex 4 ↦ if hv : v ≠ top4V then PowerSeries.coeff 1 (u₁ ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) else 0) =
        (fun v : Vertex 4 ↦ if hv : v ≠ top4V then u₀ ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) := by
      funext v; split_ifs with hv <;> [exact hu₁1 _; rfl]
    have hlow2 (j : Fin 5) : (fun v : Vertex 4 ↦ if hv : v ≠ top4V then PowerSeries.coeff 1 (u₂ ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩) else 0) =
        (fun v : Vertex 4 ↦ if hv : v ≠ top4V then u₀ ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) := by
      funext v; split_ifs with hv <;> [exact hu₂1 _; rfl]
    simp only [hlow1] at hc1; simp only [hlow2] at hc2
    rw [hinf_eq i hi0] at hc1
    change (0 : K) = PowerSeries.coeff rx (infUpASer P x u₂ i) -
        (1 : K)⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
          ∑ q : Fin 4, h1 (lagW3 q) * d (i.succAbove q) at hc1
    change (0 : K) = PowerSeries.coeff rx (infUpASer P x u₂ i) -
        (2 : K)⁻¹ * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
          ∑ q : Fin 4, h1 (lagW3 q) * d (i.succAbove q) at hc2
    have hsub : ((1 : K)⁻¹ - (2 : K)⁻¹) * ((MvPolynomial.eval (midTriple x) (allDegAlpha P)) ^ 2)⁻¹ *
        ∑ q : Fin 4, h1 (lagW3 q) * d (i.succAbove q) = 0 := by
      linear_combination hc1 - hc2
    have hhalf_ne : (1 : K)⁻¹ - (2 : K)⁻¹ ≠ 0 := by
      intro h0
      rw [inv_one, sub_eq_zero] at h0
      have h2 : (2 : K) = 1 := by simpa using congrArg Inv.inv h0.symm
      exact one_ne_zero (by linear_combination h2)
    have hsum0 := (mul_eq_zero.mp hsub).resolve_left (mul_ne_zero hhalf_ne (inv_ne_zero (pow_ne_zero 2 hα)))
    rw [Fin.sum_univ_four] at hsum0
    dsimp only [h1] at hsum0
    rw [hh1_0, hh1_1, hh1_2, hh1_3] at hsum0
    have hfac : (h1 bot4V * a⁻¹) * (d (i.succAbove 1) - d (i.succAbove 2) + d (i.succAbove 3)) = 0 := by
      dsimp only [h1, a, g]
      linear_combination hsum0
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hhb (inv_ne_zero ha_ne))
  have he1 := hd_eq 1 (by decide); have he2 := hd_eq 2 (by decide)
  have he3 := hd_eq 3 (by decide); have he4 := hd_eq 4 (by decide)
  simp only [show (1 : Fin 5).succAbove 1 = 2 by decide, show (1 : Fin 5).succAbove 2 = 3 by decide,
    show (1 : Fin 5).succAbove 3 = 4 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
    show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
    show (3 : Fin 5).succAbove 1 = 1 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide,
    show (3 : Fin 5).succAbove 3 = 4 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
    show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide] at he1 he2 he3 he4
  exact by linear_combination he2 + he4 - he3

private def singDataZ4 (w : Fin 5 → K) : Cube.InitialData 4 K :=
  fun M ↦ ∑ m : Fin 5, if M = singInitK m then w m else 0

private theorem singDataZ4_singInitK (w : Fin 5 → K) (m : Fin 5) :
    singDataZ4 w (singInitK m) = w m := by
  unfold singDataZ4
  rw [Finset.sum_eq_single m]
  · simp
  · intro k _ hkm
    have hne : singInitK m ≠ singInitK k := fun h ↦ hkm (Eq.symm (by
      have h' := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val k) h
      have hk : ∀ k' : Fin 5, (singInitK k').val k' = true := by decide
      have hm : ∀ k' m' : Fin 5, k' ≠ m' → (singInitK m').val k' = false := by decide
      rw [hk k, hm k m hkm] at h'
      exact Bool.noConfusion h'))
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private theorem singDataZ4_of_weight_ne_one (w : Fin 5 → K) {M : Cube.InitialVertex 4}
    (hw : weight M.val ≠ 1) : singDataZ4 w M = 0 := by
  unfold singDataZ4
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hne : M ≠ singInitK m := fun h ↦ hw (by
    rw [h]
    have hw1 : ∀ m' : Fin 5, weight (singInitK m').val = 1 := by decide
    exact hw1 m)
  simp [hne]

private theorem eval_ZFormK_singDataZ4 (g : Vertex 4 → K) (w : Fin 5 → K) (j : Fin 5) :
    MvPolynomial.eval (singDataZ4 w) (ZFormK g j) =
      -(∑ m ∈ Finset.univ.erase j, g (singV (ell j m)) * w m) := by
  rw [eval_ZFormK, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V),
    dite_eq_right (not_not.mpr rfl), zero_add, ← Finset.sum_neg_distrib]
  have hsplit : (Finset.univ : Finset (Vertex 4)).erase top4V =
      Finset.image singV Finset.univ ∪
      ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 1) := by
    ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter]
    revert v; decide
  have hdisj : Disjoint (Finset.image singV Finset.univ)
      (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 1)) := by decide
  rw [hsplit, Finset.sum_union hdisj]
  have hrest0 : ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 1),
      -(if hv : v ≠ top4V then g v * singDataZ4 w ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
    have hwf : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v' := by decide
    have hw1 : weight (Fin.insertNth j false v : Vertex 5) ≠ 1 := by
      rw [hwf j v]; exact (Finset.mem_filter.mp hv).2
    rw [dite_eq_left hvt, singDataZ4_of_weight_ne_one w hw1, mul_zero, neg_zero]
  have hinj : Function.Injective singV := by decide
  rw [hrest0, add_zero]
  rw [Finset.sum_image (f := fun v : Vertex 4 ↦ -(if hv : v ≠ top4V then g v * singDataZ4 w ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else (0 : K))) (fun a _ b _ hab ↦ hinj hab)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun k _ ↦ j.succAbove k)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩)
    (fun _ _ _ _ he ↦ Fin.succAbove_right_injective he)
    (fun m hm ↦ ⟨ell j m, Finset.mem_univ _, by
      have hmj := Finset.ne_of_mem_erase hm
      have : ∀ (j' m' : Fin 5), m' ≠ j' → j'.succAbove (ell j' m') = m' := by decide
      exact this j m hmj⟩)
    (fun k _ ↦ ?_)
  have hvt : singV k ≠ top4V := by revert k; decide
  have hell : ∀ (j' : Fin 5) (k' : Fin 4), ell j' (j'.succAbove k') = k' := by decide
  have hins : ∀ (j' : Fin 5) (k' : Fin 4),
      (Fin.insertNth j' false (singV k') : Vertex 5) = (singInitK (j'.succAbove k')).val := by decide
  have hsub : (⟨Fin.insertNth j false (singV k), lower4_of_ne_top j hvt⟩ : Cube.InitialVertex 4) =
      singInitK (j.succAbove k) := Subtype.ext (hins j k)
  rw [dite_eq_left hvt, hell j k, hsub, singDataZ4_singInitK]

/-- **Exclusion of Case (C3) (`s = (u, 0, 0, 0, 0)`, ALL degrees `d ≤ 16`, `[CharZero K]`):**
proves `False` using `s`-independence of `g_s`, recursive `genUpASer 0 = 0` lift,
`botTop_grand_identity` (`genUpBSer 0 ≠ 0`), and `s = 1` vs `s = 2` order-`r` pole extraction! -/
theorem not_worldI_rank1_zero_four [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hCand : AllDegCandidate P)
    (hα_ne : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    (hrank_all : ∀ x' : Fin 4 → K,
      MvPolynomial.eval (midTriple x') (allDegAlpha P) ≠ 0 →
      MvPolynomial.eval x' (allDegA P) ≠ 0 →
      ∃ (L₀' : MvPolynomial (Cube.InitialVertex 4) K) (s' : Fin 5 → K),
        ∀ i : Fin 5, LFormK
          (fun v ↦ MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P))
          (fun v ↦ MvPolynomial.eval (oneStepProfY P x' 0) (pderiv v (pderiv top4V P))) i = C (s' i) * L₀')
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hW0 : MvPolynomial.eval (midTriple x) (wronskian0 P) ≠ 0)
    (hW0sh : MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) ≠ 0)
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL : ∀ i : Fin 5, LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀)
    (hs1 : s 1 = 0) (hs2 : s 2 = 0) (hs3 : s 3 = 0) (hs4 : s 4 = 0)
    (hp0 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 0) P) / MvPolynomial.eval x (allDegA P) = 0)
    (hp1_ne : MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P) ≠ 0)
    (hp2 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 2) P) / MvPolynomial.eval x (allDegA P) =
      -(MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P)))
    (hp3 : MvPolynomial.eval (splitProfX P x) (pderiv (singV 3) P) / MvPolynomial.eval x (allDegA P) =
      MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))
    (hr0 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 0) (pderiv top4V P)) /
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) = 0)
    (hr1 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 1) (pderiv top4V P)) /
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
      (MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))⁻¹)
    (hr2 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
      -(MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))⁻¹)
    (hr3 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
      MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
      (MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P))⁻¹) :
    False := by
  classical
  have hMA := hCand.multiAffine
  have hc := hCand.consistent
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
  set a : K := g (singV 1)
  have ha_ne : a ≠ 0 := hp1_ne
  have hhb : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  have hh1_0 : h1 (lagW3 0) = 0 := by
    have h := hr0; change h1 (lagW3 0) / h1 bot4V = 0 at h; exact (div_eq_zero_iff.mp h).resolve_right hhb
  have hh1_1 : h1 (lagW3 1) = h1 bot4V * a⁻¹ := by
    have h := hr1; change h1 (lagW3 1) / h1 bot4V = a⁻¹ at h; field_simp [hhb, ha_ne] at h ⊢; linear_combination h
  have hh1_2 : h1 (lagW3 2) = -(h1 bot4V * a⁻¹) := by
    have h := hr2; change h1 (lagW3 2) / h1 bot4V = -a⁻¹ at h; field_simp [hhb, ha_ne] at h ⊢; linear_combination h
  have hh1_3 : h1 (lagW3 3) = h1 bot4V * a⁻¹ := by
    have h := hr3; change h1 (lagW3 3) / h1 bot4V = a⁻¹ at h; field_simp [hhb, ha_ne] at h ⊢; linear_combination h
  have hxs_prop := rank1_zero_four_s_indep hCand hΔ hA1 hB1 hrank_all hα hA hα1 hW0 hW0sh hL
    hs1 hs2 hs3 hs4 hp0 hp1_ne hp2 hp3 hr0 hr1 hr2 hr3
  have hΔBT_ne : botTopDisc P ≠ 0 := botTopDisc_ne_zero hCand
  let Qx := shiftPolyBT (midProf (midTriple x)) (botTopDisc P)
  let Qy := shiftPolyBT (midProf (midTriple (shift4Val P x))) (botTopDisc P)
  have hQx_ne : Qx ≠ 0 := shiftPolyBT_ne_zero _ hΔBT_ne
  have hQy_ne : Qy ≠ 0 := shiftPolyBT_ne_zero _ hΔBT_ne
  let rx : ℕ := Nat.find (exists_homogPartBT_ne_zero hQx_ne)
  let ry : ℕ := Nat.find (exists_homogPartBT_ne_zero hQy_ne)
  have hDrx_ne : homogPartBT rx Qx ≠ 0 := Nat.find_spec (exists_homogPartBT_ne_zero hQx_ne)
  have hDry_ne : homogPartBT ry Qy ≠ 0 := Nat.find_spec (exists_homogPartBT_ne_zero hQy_ne)
  have hvan_x (k : ℕ) (hk : k < rx) : homogPartBT k Qx = 0 := by
    by_contra h0; exact Nat.find_min (exists_homogPartBT_ne_zero hQx_ne) hk h0
  have hvan_y (k : ℕ) (hk : k < ry) : homogPartBT k Qy = 0 := by
    by_contra h0; exact Nat.find_min (exists_homogPartBT_ne_zero hQy_ne) hk h0
  have hQx0 : homogPartBT 0 Qx = 0 := by
    ext m; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]
    split_ifs with hm0
    · have hm_eq : m = 0 := Finsupp.ext fun v ↦ Nat.eq_zero_of_le_zero (by
        have : m v ≤ m.sum (fun _ e ↦ e) := by
          rw [Finsupp.sum]
          by_cases hv : v ∈ m.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
          · simp [Finsupp.notMem_support_iff.mp hv]
        omega)
      subst hm_eq
      have h0 := eval_botTopDisc_splitProfX hMA hΔ hα
      have hmid_ev : MvPolynomial.eval (midProf (midTriple x)) (botTopDisc P) =
          MvPolynomial.eval (splitProfX P x) (botTopDisc P) := by
        refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun v hv ↦ ?_
        have hdeg_bt := botTopDisc_deg_bot_top hMA
        have hvb : v ≠ bot4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hdeg_bt.1
        have hvt : v ≠ top4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hdeg_bt.2
        exact (splitProfX_eq_midProf_of_ne P x hvb hvt).symm
      rw [← hmid_ev] at h0
      have hc0 : Qx.coeff 0 = MvPolynomial.eval 0 Qx := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      rw [hc0]; dsimp only [Qx, shiftPolyBT]; rw [MvPolynomial.eval_eval₂]; simpa using h0
    · rfl
  have hrx_ge1 : 1 ≤ rx := by
    by_contra h0; push Not at h0
    have : rx = 0 := by omega
    rw [this] at hDrx_ne; exact hDrx_ne hQx0
  have hQy0 : homogPartBT 0 Qy = 0 := by
    ext m; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero]
    split_ifs with hm0
    · have hm_eq : m = 0 := Finsupp.ext fun v ↦ Nat.eq_zero_of_le_zero (by
        have : m v ≤ m.sum (fun _ e ↦ e) := by
          rw [Finsupp.sum]
          by_cases hv : v ∈ m.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hv
          · simp [Finsupp.notMem_support_iff.mp hv]
        omega)
      subst hm_eq
      have h0 := eval_botTopDisc_splitProfX hMA hΔ hα1
      have hmid_ev : MvPolynomial.eval (midProf (midTriple (shift4Val P x))) (botTopDisc P) =
          MvPolynomial.eval (splitProfX P (shift4Val P x)) (botTopDisc P) := by
        refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun v hv ↦ ?_
        have hdeg_bt := botTopDisc_deg_bot_top hMA
        have hvb : v ≠ bot4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hdeg_bt.1
        have hvt : v ≠ top4V := fun h ↦ by subst h; exact mem_vars_iff_degreeOf_ne_zero.mp hv hdeg_bt.2
        exact (splitProfX_eq_midProf_of_ne P (shift4Val P x) hvb hvt).symm
      rw [← hmid_ev] at h0
      have hc0 : Qy.coeff 0 = MvPolynomial.eval 0 Qy := by
        rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      rw [hc0]; dsimp only [Qy, shiftPolyBT]; rw [MvPolynomial.eval_eval₂]; simpa using h0
    · rfl
  have hry_ge1 : 1 ≤ ry := by
    by_contra h0; push Not at h0
    have : ry = 0 := by omega
    rw [this] at hDry_ne; exact hDry_ne hQy0
  let Drx := homogPartBT rx Qx
  let Dry := homogPartBT ry Qy
  have hmain_u0 (u₀ : Cube.InitialVertex 4 → K)
      (hu0_ker : MvPolynomial.eval u₀ (LFormK g h1 0) = 0)
      (hDry_nz : MvPolynomial.eval (fun v ↦ if v ≠ top4V then MvPolynomial.eval u₀ (UFormK g 0 v) else 0) Dry ≠ 0) :
      MvPolynomial.eval (fun v ↦ if hv : v ≠ top4V then u₀ ⟨Fin.insertNth 1 false v, lower4_of_ne_top 1 hv⟩ else 0) Drx = 0 :=
    rank1_zero_four_kill_d1 hMA hc hΔ hA1 hα hA hα1 hp0 hp1_ne hh1_0 hh1_1 hh1_2 hh1_3 hxs_prop
      hrx_ge1 hry_ge1 hvan_x hvan_y u₀ hu0_ker hDry_nz
  -- Step 4: Express `ker L_0` parametrically by solving for `u₀ (singInitK 0)`!
  -- Wait: `L_0[singInitK 0] = h1 bot4V ≠ 0`, and `singInitK 0` has bit `1 = false`...
  -- Instead solve `L_0(u₀) = 0` for `u₀ (singInitK 1)` (coeff `-h1 bot4V ≠ 0`!), because
  -- `singInitK 1` has bit `1 = true` so it NEVER appears in `lower_1`!
  -- Even better: define a polynomial identity on ALL `u_free : InitialVertex 4 → K`:
  -- `eval (proj_ker u_free) (P_ry * P_rx) = 0`, where `proj_ker` adjusts ONLY `u_free (singInitK 1)` (to put `u₀ ∈ ker L_0`),
  -- wait: `singInitK 0` doesn't appear in `U₀|_{mid4}` AND `singInitK 1` doesn't appear in `lower_1`!
  -- So define TWO polynomial maps:
  -- For ANY `w : InitialVertex 4 → K`, adjust `w (singInitK 0)` so `eval (adj0 w) L_0 = 0`!
  -- Check: `L_0[singInitK 0] = h1 bot4V ≠ 0`, AND `L_0[singInitK 1] = -h1 bot4V ≠ 0`!
  -- Let `P_L0 : InitialVertex 4 → MvPolynomial (InitialVertex 4) K` be the linear map
  -- `P_L0 M := if M = singInitK 0 then X M - C (h1 bot4V)⁻¹ * LFormK g h1 0 else X M`!
  -- Wait: does `adj0 w` keep `lower_1` free? `singInitK 0` sits at `singV 0` in `lower_1`!
  -- Instead adjust `singInitK 1`: `adj1 w := update w (singInitK 1) (w (singInitK 1) + (h1 bot4V)⁻¹ * eval w (LFormK g h1 0))`!
  -- 1. `eval (adj1 w) (LFormK g h1 0) = 0` for ALL `w`!
  -- 2. `(adj1 w)_low 1 = w_low 1` for ALL `w` (since `(singInitK 1).val 1 = true`, so `singInitK 1` is NOT in `lower_1`!)!
  -- 3. `U₀|_{mid4}(adj1 w)` is STILL surjective onto `mid4 → K` (in fact `adj1` equals `adj0` on the hyperplane `L_0 = 0`,
  --    so `∃ w_y, Dry(U₀(adj1 w_y)) ≠ 0`, AND `∃ w_x, Drx(w_x_low 1) ≠ 0`)!
  -- 4. Since `K` is an infinite integral domain, the product of two nonzero polynomials `F_y * F_x ≠ 0` has a nonvanishing point `w`!
  have hL0_s0 : (LFormK g h1 0).coeff (Finsupp.single (singInitK 0) 1) = h1 bot4V := by
    rw [coeff_LFormK_singInitK_eq_singletonBlock hhb]
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_five,
      zeroDiagMat, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show g (singV 0) = 0 from hp0, sub_zero, mul_one]
  have hL0_s1 : (LFormK g h1 0).coeff (Finsupp.single (singInitK 1) 1) = -h1 bot4V := by
    rw [coeff_LFormK_singInitK_eq_singletonBlock hhb]
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_five,
      zeroDiagMat, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add,
      show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
      show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide]
    rw [hh1_1, hh1_2, hh1_3]
    change h1 bot4V * (0 - (h1 bot4V * a⁻¹ / h1 bot4V * a + -(h1 bot4V * a⁻¹) / h1 bot4V * a + h1 bot4V * a⁻¹ / h1 bot4V * a)) = -h1 bot4V
    field_simp [hhb, ha_ne]; ring
  let adj1Poly (M : Cube.InitialVertex 4) : MvPolynomial (Cube.InitialVertex 4) K :=
    if M = singInitK 1 then X (singInitK 1) + C (h1 bot4V)⁻¹ * LFormK g h1 0 else X M
  have hadj1_ker (w : Cube.InitialVertex 4 → K) :
      MvPolynomial.eval (fun M ↦ MvPolynomial.eval w (adj1Poly M)) (LFormK g h1 0) = 0 := by
    have hlin := LFormK_isLinear g h1 0
    rw [hlin.eq_sum_single, map_sum]
    have hsplit : ∑ M : Cube.InitialVertex 4,
        MvPolynomial.eval (fun N ↦ MvPolynomial.eval w (adj1Poly N))
          (C ((LFormK g h1 0).coeff (Finsupp.single M 1)) * X M) =
        MvPolynomial.eval w (LFormK g h1 0) +
          (LFormK g h1 0).coeff (Finsupp.single (singInitK 1) 1) *
            ((h1 bot4V)⁻¹ * MvPolynomial.eval w (LFormK g h1 0)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (singInitK 1))]
      conv_rhs => lhs; rw [hlin.eq_sum_single, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (singInitK 1))]
      have hrest : ∑ M ∈ (Finset.univ : Finset (Cube.InitialVertex 4)).erase (singInitK 1),
          MvPolynomial.eval (fun N ↦ MvPolynomial.eval w (adj1Poly N))
            (C ((LFormK g h1 0).coeff (Finsupp.single M 1)) * X M) =
          ∑ M ∈ (Finset.univ : Finset (Cube.InitialVertex 4)).erase (singInitK 1),
            MvPolynomial.eval w (C ((LFormK g h1 0).coeff (Finsupp.single M 1)) * X M) := by
        refine Finset.sum_congr rfl fun M hM ↦ ?_
        simp [adj1Poly, Finset.ne_of_mem_erase hM]
      rw [hrest]; simp only [adj1Poly, ite_true, map_mul, eval_C, eval_X, map_add]; ring
    rw [hsplit, hL0_s1]; field_simp [hhb]; ring
  let Fy : MvPolynomial (Cube.InitialVertex 4) K :=
    eval₂ C (fun v ↦ if v ≠ top4V then eval₂ C adj1Poly (UFormK g 0 v) else 0) Dry
  let Fx : MvPolynomial (Cube.InitialVertex 4) K :=
    eval₂ C (fun v ↦ if hv : v ≠ top4V then X ⟨Fin.insertNth 1 false v, lower4_of_ne_top 1 hv⟩ else 0) Drx
  have hcomp_id (w : Cube.InitialVertex 4 → K) : (MvPolynomial.eval w).comp C = RingHom.id K := by ext a; simp
  have hprod_zero (w : Cube.InitialVertex 4 → K) : MvPolynomial.eval w (Fy * Fx) = 0 := by
    rw [map_mul]
    by_cases hFy : MvPolynomial.eval w Fy = 0
    · rw [hFy, zero_mul]
    · have hDry_nz : MvPolynomial.eval
          (fun v ↦ if v ≠ top4V then MvPolynomial.eval (fun M ↦ MvPolynomial.eval w (adj1Poly M)) (UFormK g 0 v) else 0) Dry ≠ 0 := by
        intro h0; apply hFy
        dsimp only [Fy]; rw [MvPolynomial.eval_eval₂, hcomp_id w]
        change MvPolynomial.eval _ Dry = 0
        refine (congrArg (fun φ ↦ MvPolynomial.eval φ Dry) ?_).trans h0
        funext v; split_ifs with hv
        · rw [MvPolynomial.eval_eval₂, hcomp_id w]; rfl
        · simp
      have hDrx_0 := hmain_u0 (fun M ↦ MvPolynomial.eval w (adj1Poly M)) (hadj1_ker w) hDry_nz
      have hFx_0 : MvPolynomial.eval w Fx = 0 := by
        dsimp only [Fx]; rw [MvPolynomial.eval_eval₂, hcomp_id w]
        change MvPolynomial.eval _ Drx = 0
        refine (congrArg (fun φ ↦ MvPolynomial.eval φ Drx) ?_).trans hDrx_0
        funext v; split_ifs with hv
        · have hne1 : (⟨Fin.insertNth 1 false v, lower4_of_ne_top 1 hv⟩ : Cube.InitialVertex 4) ≠ singInitK 1 := by
            intro h0
            have hbit := congrArg (fun M : Cube.InitialVertex 4 ↦ M.val 1) h0
            simp [singInitK] at hbit
          simp [adj1Poly, hne1]
        · simp
      rw [hFx_0, mul_zero]
  have hFyFx_zero : Fy * Fx = 0 := MvPolynomial.funext fun w ↦ by rw [hprod_zero w, map_zero]
  -- Contradict `Fy ≠ 0` and `Fx ≠ 0`!
  have hFx_ne : Fx ≠ 0 := by
    obtain ⟨v0, hv0_ne⟩ : ∃ v0 : Vertex 4 → K, MvPolynomial.eval v0 Drx ≠ 0 := by
      by_contra hall; push Not at hall
      exact hDrx_ne (MvPolynomial.funext fun v0 ↦ by rw [hall v0, map_zero])
    intro h0
    let w : Cube.InitialVertex 4 → K := fun M ↦ if M.val 1 = false then v0 (Fin.removeNth 1 M.val) else 0
    have hev := congrArg (MvPolynomial.eval w) h0
    rw [map_zero] at hev
    dsimp only [Fx] at hev; rw [MvPolynomial.eval_eval₂, hcomp_id w] at hev
    have heq : eval₂ (RingHom.id K) (fun v ↦ MvPolynomial.eval w (if hv : v ≠ top4V then X ⟨Fin.insertNth 1 false v, lower4_of_ne_top 1 hv⟩ else 0)) Drx =
        MvPolynomial.eval v0 Drx := by
      refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun v hv ↦ ?_
      have hvt : v ≠ top4V := fun h ↦ by
        subst h
        exact mem_vars_iff_degreeOf_ne_zero.mp hv
          (degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMA).2))
      rw [dite_eq_left hvt, eval_X]
      simp [w]
    rw [heq] at hev; exact hv0_ne hev
  have hFy_ne : Fy ≠ 0 := by
    obtain ⟨y0, hy0_ne⟩ : ∃ y0 : Vertex 4 → K, MvPolynomial.eval y0 Dry ≠ 0 := by
      by_contra hall; push Not at hall
      exact hDry_ne (MvPolynomial.funext fun y0 ↦ by rw [hall y0, map_zero])
    let u_base : Cube.InitialVertex 4 → K := fun M ↦
      if M.val 0 = true ∧ 2 ≤ weight M.val then y0 (Fin.removeNth 0 M.val) else 0
    let t (q : Fin 4) : K := y0 (lagW3 q) - MvPolynomial.eval u_base (ZFormK g q.succ)
    let ws : Fin 5 → K := fun m ↦
      match m with
      | 0 => 0
      | 1 => a⁻¹ * (-t 1 + t 2 - t 3)
      | 2 => a⁻¹ * (-t 0 + t 2 - t 3)
      | 3 => a⁻¹ * (-t 0 + t 1 - t 3)
      | 4 => a⁻¹ * (-t 0 + t 1 - t 2)
    let u_pre : Cube.InitialVertex 4 → K := fun M ↦ u_base M + singDataZ4 ws M
    let u_target : Cube.InitialVertex 4 → K :=
      Function.update u_pre (singInitK 0) (u_pre (singInitK 0) - (h1 bot4V)⁻¹ * MvPolynomial.eval u_pre (LFormK g h1 0))
    have hu_ker : MvPolynomial.eval u_target (LFormK g h1 0) = 0 := by
      have hlin := LFormK_isLinear g h1 0
      rw [hlin.eq_sum_single, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (singInitK 0))]
      have hrest : ∑ M ∈ (Finset.univ : Finset (Cube.InitialVertex 4)).erase (singInitK 0),
          MvPolynomial.eval u_target (C ((LFormK g h1 0).coeff (Finsupp.single M 1)) * X M) =
          ∑ M ∈ (Finset.univ : Finset (Cube.InitialVertex 4)).erase (singInitK 0),
          MvPolynomial.eval u_pre (C ((LFormK g h1 0).coeff (Finsupp.single M 1)) * X M) := by
        refine Finset.sum_congr rfl fun M hM ↦ ?_
        simp [u_target, Function.update_of_ne (Finset.ne_of_mem_erase hM)]
      rw [hrest]
      have hpre_sum := congrArg (MvPolynomial.eval u_pre) (hlin.eq_sum_single)
      rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (singInitK 0))] at hpre_sum
      simp only [map_mul, eval_C, eval_X, u_target, Function.update_self, hL0_s0] at hpre_sum ⊢
      have hmul : h1 bot4V * (u_pre (singInitK 0) - (h1 bot4V)⁻¹ * MvPolynomial.eval u_pre (LFormK g h1 0)) =
          h1 bot4V * u_pre (singInitK 0) - MvPolynomial.eval u_pre (LFormK g h1 0) := by
        field_simp [hhb]
      rw [hmul]; linear_combination -hpre_sum
    have hadj_fix : (fun M ↦ MvPolynomial.eval u_target (adj1Poly M)) = u_target := by
      funext M; dsimp only [adj1Poly]; split_ifs with hM
      · subst hM; simp [hu_ker]
      · simp
    have hU_hit (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) :
        MvPolynomial.eval u_target (UFormK g 0 v) = y0 v := by
      have hlt4 : weight v < 4 := by
        have hle := Cube.CountingCompletion.weight_le v
        have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
        omega
      have hge1 : 1 ≤ weight v := by
        have hne0 : weight v ≠ 0 := fun h0 ↦ hvb ((weightFin5_eq_zero_iff v).mp (Fin.ext h0))
        omega
      have hwt_ins : ∀ v' : Vertex 4, weight (Fin.insertNth 0 true v' : Vertex 5) = weight v' + 1 := by decide
      unfold UFormK
      by_cases hw3 : weight v = 3
      · have hlt' : ¬ weight (Fin.insertNth 0 true v : Vertex 5) < 4 := by rw [hwt_ins v, hw3]; omega
        have heq' : weight (Fin.insertNth 0 true v : Vertex 5) = 4 := by rw [hwt_ins v, hw3]
        rw [dite_eq_right hlt', ite_eq_left heq']
        obtain ⟨q, rfl⟩ : ∃ q : Fin 4, v = lagW3 q := by
          have : ∀ w : Vertex 4, weight w = 3 → ∃ q : Fin 4, w = lagW3 q := by decide
          exact this v hw3
        have hmiss : missCoord (Fin.insertNth 0 true (lagW3 q)) = q.succ := by revert q; decide
        rw [hmiss]
        have hZ_eq : MvPolynomial.eval u_target (ZFormK g q.succ) = MvPolynomial.eval u_pre (ZFormK g q.succ) := by
          rw [eval_ZFormK, eval_ZFormK]; congr 1
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hwt
          · by_cases hM : (⟨Fin.insertNth q.succ false w, lower4_of_ne_top q.succ hwt⟩ : Cube.InitialVertex 4) = singInitK 0
            · have hw0 : w = singV 0 := by
                have : ∀ (q' : Fin 4) (w' : Vertex 4), (Fin.insertNth q'.succ false w' : Vertex 5) = (singInitK 0).val → w' = singV 0 := by decide
                exact this q w (congrArg Subtype.val hM)
              have hgw0 : g w = 0 := by rw [hw0]; exact hp0
              rw [hgw0, zero_mul, zero_mul]
            · rw [show u_target _ = u_pre _ from Function.update_of_ne hM _ _]
          · rfl
        rw [hZ_eq]
        have hZ_add : MvPolynomial.eval u_pre (ZFormK g q.succ) =
            MvPolynomial.eval u_base (ZFormK g q.succ) + MvPolynomial.eval (singDataZ4 ws) (ZFormK g q.succ) := by
          rw [eval_ZFormK, eval_ZFormK, eval_ZFormK, ← neg_add, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
          split_ifs with hwt
          · dsimp only [u_pre]; ring
          · ring
        rw [hZ_add, eval_ZFormK_singDataZ4]
        have hhit : -(∑ m ∈ Finset.univ.erase q.succ, g (singV (ell q.succ m)) * ws m) = t q := by
          fin_cases q <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
               show (0 : Fin 4).succ = 1 by decide, show (1 : Fin 4).succ = 2 by decide,
               show (2 : Fin 4).succ = 3 by decide, show (3 : Fin 4).succ = 4 by decide];
             rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five];
             simp only [ws, show g (singV 0) = 0 from hp0, show g (singV 1) = a from rfl,
               show g (singV 2) = -a from hp2, show g (singV 3) = a from hp3,
               show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
               show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
               show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
               show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide,
               zero_mul, mul_zero, add_zero, zero_add, sub_self, sub_zero];
             field_simp [ha_ne]; ring)
        rw [hhit]; dsimp only [t]; ring
      · have hlt' : weight (Fin.insertNth 0 true v : Vertex 5) < 4 := by rw [hwt_ins v]; omega
        rw [dite_eq_left hlt', eval_X]
        have hge2 : 2 ≤ weight (Fin.insertNth 0 true v : Vertex 5) := by rw [hwt_ins v]; omega
        have hne_s0 : (⟨Fin.insertNth 0 true v, hlt'⟩ : Cube.InitialVertex 4) ≠ singInitK 0 := fun h0 ↦ by
          have hwv : weight (Fin.insertNth 0 true v : Vertex 5) = weight (singInitK 0).val :=
            congrArg (fun M : Cube.InitialVertex 4 ↦ weight M.val) h0
          rw [show weight (singInitK 0).val = 1 by decide] at hwv; omega
        rw [show u_target _ = u_pre _ from Function.update_of_ne hne_s0 _ _]
        dsimp only [u_pre]
        rw [singDataZ4_of_weight_ne_one ws (show weight (Fin.insertNth 0 true v : Vertex 5) ≠ 1 by omega), add_zero]
        dsimp only [u_base]
        rw [ite_eq_left ⟨Fin.insertNth_apply_same _ _ _, hge2⟩, Fin.removeNth_insertNth]
    intro h0
    have hev := congrArg (MvPolynomial.eval u_target) h0
    rw [map_zero] at hev
    dsimp only [Fy] at hev; rw [MvPolynomial.eval_eval₂, hcomp_id u_target] at hev
    have heq : eval₂ (RingHom.id K) (fun v ↦ MvPolynomial.eval u_target (if v ≠ top4V then eval₂ C adj1Poly (UFormK g 0 v) else 0)) Dry =
        MvPolynomial.eval y0 Dry := by
      refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun v hv ↦ ?_
      have hdeg_Qy := botTopDisc_deg_bot_top hMA
      have hvb : v ≠ bot4V := fun h ↦ by
        subst h
        exact mem_vars_iff_degreeOf_ne_zero.mp hv
          (degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ hdeg_Qy.1))
      have hvt : v ≠ top4V := fun h ↦ by
        subst h
        exact mem_vars_iff_degreeOf_ne_zero.mp hv
          (degreeOf_homogPartBT_eq_zero (degreeOf_shiftPolyBT_eq_zero _ hdeg_Qy.2))
      rw [ite_eq_left hvt, MvPolynomial.eval_eval₂, hcomp_id u_target]
      change MvPolynomial.eval (fun M ↦ MvPolynomial.eval u_target (adj1Poly M)) (UFormK g 0 v) = y0 v
      rw [hadj_fix]
      exact hU_hit v hvb hvt
    rw [heq] at hev; exact hy0_ne hev
  exact mul_ne_zero hFy_ne hFx_ne hFyFx_zero

end Rank1ZeroFour

/-! ## 3. Direction-Reversal Symmetry & Master World I Rank-≤ 1 → Rank-0 Theorem -/

section MasterRankLeOneToRankZero

variable {K : Type*} [Field K]

theorem layerPoly_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    layerPoly (revDirPoly P) = layerPoly P := by
  unfold layerPoly revDirPoly
  rw [MvPolynomial.rename_rename]
  have hcomp : (weightFin5 ∘ revVertex) = weightFin5 := funext fun v ↦ Fin.ext (weight_revVertex v)
  rw [hcomp]

theorem wronskian0_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    wronskian0 (revDirPoly P) = wronskian0 P := by
  unfold wronskian0; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]

theorem clearedAlpha1_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    clearedAlpha1 (revDirPoly P) = clearedAlpha1 P := by
  unfold clearedAlpha1; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]

theorem clearedA1_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    clearedA1 (revDirPoly P) = clearedA1 P := by
  unfold clearedA1; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly, allDegA_revDirPoly]

theorem clearedB1_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    clearedB1 (revDirPoly P) = clearedB1 P := by
  unfold clearedB1 allDegB; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly, allDegDelta_revDirPoly]

/-- Action of `revVertex` on `LFormK`:
`LFormK (g ∘ revVertex) (h ∘ revVertex) i = rename revInitVertex (LFormK g h (Fin.rev i))`! -/
theorem LFormK_comp_revVertex (g h : Vertex 4 → K) (i : Fin 5) :
    LFormK (g ∘ revVertex) (h ∘ revVertex) i =
      MvPolynomial.rename revInitVertex (LFormK g h (Fin.rev i)) := by
  have hrev_top (w : Vertex 4) (h0 : revVertex w = top4V) : w = top4V := by
    have h1 := congrArg revVertex h0
    rw [revVertex_involutive w] at h1
    exact h1.trans (by decide)
  have hU (v : Vertex 4) (hv : v ≠ top4V) :
      UFormK (g ∘ revVertex) i (revVertex v) =
        MvPolynomial.rename revInitVertex (UFormK g (Fin.rev i) v) := by
    unfold UFormK
    have hrev_ins : ∀ (i' : Fin 5) (v' : Vertex 4),
        (Fin.insertNth i' true (revVertex v') : Vertex 5) =
          fun k ↦ (Fin.insertNth (Fin.rev i') true v' : Vertex 5) (Fin.rev k) := by decide
    have hwt_eq : weight (Fin.insertNth i true (revVertex v) : Vertex 5) =
        weight (Fin.insertNth (Fin.rev i) true v : Vertex 5) := by
      have : ∀ (i' : Fin 5) (v' : Vertex 4),
          weight (Fin.insertNth i' true (revVertex v') : Vertex 5) =
          weight (Fin.insertNth (Fin.rev i') true v' : Vertex 5) := by decide
      exact this i v
    by_cases hlt : weight (Fin.insertNth (Fin.rev i) true v : Vertex 5) < 4
    · rw [dite_eq_left (hwt_eq ▸ hlt), dite_eq_left hlt, rename_X]
      congr 1; apply Subtype.ext; exact hrev_ins i v
    · rw [dite_eq_right (hwt_eq ▸ hlt), dite_eq_right hlt]
      by_cases heq4 : weight (Fin.insertNth (Fin.rev i) true v : Vertex 5) = 4
      · rw [ite_eq_left (hwt_eq ▸ heq4), ite_eq_left heq4]
        have hmiss : missCoord (Fin.insertNth i true (revVertex v)) =
            Fin.rev (missCoord (Fin.insertNth (Fin.rev i) true v)) := by
          have : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth (Fin.rev i') true v' : Vertex 5) = 4 →
              missCoord (Fin.insertNth i' true (revVertex v')) =
              Fin.rev (missCoord (Fin.insertNth (Fin.rev i') true v')) := by decide
          exact this i v heq4
        rw [hmiss]
        set j := missCoord (Fin.insertNth (Fin.rev i) true v)
        unfold ZFormK
        rw [map_neg, map_sum]; congr 1
        refine Finset.sum_bij (fun w _ ↦ revVertex w)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ hab ↦ by rw [← revVertex_involutive a, ← revVertex_involutive b, hab])
          (fun w _ ↦ ⟨revVertex w, Finset.mem_univ _, revVertex_involutive w⟩)
          (fun w _ ↦ ?_)
        by_cases hwt : w = top4V
        · subst hwt
          rw [dite_eq_right (not_not.mpr rfl), dite_eq_right (not_not.mpr (by decide)), map_zero]
        · have hrev_ne : revVertex w ≠ top4V := fun h0 ↦ hwt (hrev_top w h0)
          rw [dite_eq_left hwt, dite_eq_left hrev_ne]
          simp only [Function.comp_apply, revVertex_involutive, map_mul, rename_C, rename_X]
          congr 2; apply Subtype.ext
          have : ∀ (j' : Fin 5) (w' : Vertex 4),
              (Fin.insertNth (Fin.rev j') false w' : Vertex 5) =
                fun k ↦ (Fin.insertNth j' false (revVertex w') : Vertex 5) (Fin.rev k) := by decide
          exact this j w
      · rw [ite_eq_right (hwt_eq ▸ heq4), ite_eq_right heq4, map_zero]
  rw [LFormK_eq_sum_UFormK, LFormK_eq_sum_UFormK, map_sum]
  refine (Finset.sum_bij (fun v _ ↦ revVertex v)
    (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase hv (hrev_top v h0), Finset.mem_univ _⟩)
    (fun a _ b _ hab ↦ by rw [← revVertex_involutive a, ← revVertex_involutive b, hab])
    (fun v hv ↦ ⟨revVertex v, Finset.mem_erase.mpr ⟨fun h0 ↦ Finset.ne_of_mem_erase hv (hrev_top v h0), Finset.mem_univ _⟩, revVertex_involutive v⟩)
    (fun v hv ↦ ?_)).symm
  simp only [Function.comp_apply, map_mul, rename_C, revVertex_involutive]
  rw [hU v (Finset.ne_of_mem_erase hv)]

/-- **MASTER WORLD I RANK-≤ 1 → RANK-0 THEOREM (`AllDegCandidate`, ALL degrees `d ≤ 16`, `[CharZero K]`):**
if `P` is a World I `AllDegCandidate` with `rank(LFormK) ≤ 1` at every good point `x`, then at EVERY
point `x` with `α(midTriple x) ≠ 0`, `A(x) ≠ 0`, `α(midTriple (shift4Val P x)) ≠ 0`,
`W₀(midTriple x) ≠ 0`, and `W₀(midTriple (shift4Val P x)) ≠ 0`:
1. ALL FIVE `LFormK g h1 i = 0` (`Rank 0`),
2. `h1(singV k) = 0`, `g(wt 2) = 0`, `g(lagW3 q) = 0`, `h1(wt 2) = 0`,
3. `singletonBlock r p = 0`, i.e., `g(singV) = a * (1, ζ, ζ², 1)` and `h1(lagW3) = (h1 bot4V / a) * (1, ζ², ζ, 1)`
   with `ζ² + ζ + 1 = 0`! -/
theorem all_L_eq_zero_of_worldI_rank_le_one [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hCand : AllDegCandidate P)
    (hα_ne : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    (hrank_all : ∀ x' : Fin 4 → K,
      MvPolynomial.eval (midTriple x') (allDegAlpha P) ≠ 0 →
      MvPolynomial.eval x' (allDegA P) ≠ 0 →
      ∃ (L₀' : MvPolynomial (Cube.InitialVertex 4) K) (s' : Fin 5 → K),
        ∀ i : Fin 5, LFormK
          (fun v ↦ MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P))
          (fun v ↦ MvPolynomial.eval (oneStepProfY P x' 0) (pderiv v (pderiv top4V P))) i = C (s' i) * L₀')
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hW0 : MvPolynomial.eval (midTriple x) (wronskian0 P) ≠ 0)
    (hW0sh : MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) ≠ 0) :
    let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
    let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    (∀ i : Fin 5, LFormK g h1 i = 0) ∧
    (∀ k : Fin 4, h1 (singV k) = 0) ∧
    (∀ v : Vertex 4, weight v = 2 → g v = 0) ∧
    (∀ q : Fin 4, g (lagW3 q) = 0) ∧
    (∀ v : Vertex 4, weight v = 2 → h1 v = 0) ∧
    singletonBlock (fun q ↦ h1 (lagW3 q) / h1 bot4V) (fun k ↦ g (singV k)) = 0 := by
  intro g h1
  have hMA := hCand.multiAffine
  have hc := hCand.consistent
  have hhb : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  obtain ⟨L₀, s, hL⟩ := hrank_all x hα hA
  set r : Fin 4 → K := fun q ↦ h1 (lagW3 q) / h1 bot4V
  set p : Fin 4 → K := fun k ↦ g (singV k)
  by_cases hM1 : singletonBlock r p = 0
  · obtain ⟨hL0, h1s, hg2, hgl, hh2⟩ :=
      all_L_eq_zero_of_rank_le_one_and_M1_zero_K hMA hΔ hA1 hα hA hα1 hL hM1
    exact ⟨hL0, h1s, hg2, hgl, hh2, hM1⟩
  · exfalso
    have hL0_ne : L₀ ≠ 0 := fun h0 ↦ hM1 (by
      ext i m
      have hc0 := coeff_LFormK_singInitK_eq_singletonBlock (g := g) hhb i m
      rw [hL i, h0, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc0
      exact (mul_eq_zero.mp hc0.symm).resolve_left hhb)
    have hsum_p : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) ≠ 0 := by
      have hsum := sum_w1_pderiv_splitProfX_eq_wronskian0 hMA hΔ hα
      intro h0
      have h1' : ∑ k : Fin 4, MvPolynomial.eval (splitProfX P x) (pderiv (singV k) P) = 0 := by
        have : ∑ k : Fin 4, MvPolynomial.eval (splitProfX P x) (pderiv (singV k) P) =
            (g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3)) * MvPolynomial.eval x (allDegA P) := by
          rw [Fin.sum_univ_four]; dsimp only [g]; field_simp [hA]
        rw [this, h0, zero_mul]
      rw [h1'] at hsum
      rw [mul_zero] at hsum
      rcases mul_eq_zero.mp hsum.symm with h2 | h2
      · exact hA h2
      · exact hW0 h2
    -- Helper: `revDirPoly P` inherits all hypotheses, with `s_R i = s (Fin.rev i)` and `L₀_R = rename revInitVertex L₀`!
    have hrev_rank (x' : Fin 4 → K)
        (hα' : MvPolynomial.eval (midTriple x') (allDegAlpha (revDirPoly P)) ≠ 0)
        (hA' : MvPolynomial.eval x' (allDegA (revDirPoly P)) ≠ 0) :
        ∃ (L₀' : MvPolynomial (Cube.InitialVertex 4) K) (s' : Fin 5 → K),
          ∀ i : Fin 5, LFormK
            (fun v ↦ MvPolynomial.eval (splitProfX (revDirPoly P) x') (pderiv v (revDirPoly P)) /
              MvPolynomial.eval x' (allDegA (revDirPoly P)))
            (fun v ↦ MvPolynomial.eval (oneStepProfY (revDirPoly P) x' 0) (pderiv v (pderiv top4V (revDirPoly P)))) i =
            C (s' i) * L₀' := by
      rw [allDegAlpha_revDirPoly] at hα'; rw [allDegA_revDirPoly] at hA'
      obtain ⟨L₀', s', hL'⟩ := hrank_all x' hα' hA'
      refine ⟨MvPolynomial.rename revInitVertex L₀', fun i ↦ s' (Fin.rev i), fun i ↦ ?_⟩
      have hg_eq : (fun v ↦ MvPolynomial.eval (splitProfX (revDirPoly P) x') (pderiv v (revDirPoly P)) /
            MvPolynomial.eval x' (allDegA (revDirPoly P))) =
          (fun v ↦ MvPolynomial.eval (splitProfX P x') (pderiv v P) / MvPolynomial.eval x' (allDegA P)) ∘ revVertex := by
        funext v
        rw [splitProfX_revDirPoly, allDegA_revDirPoly, pderiv_revDirPoly, eval_revDirPoly]
        congr 1; refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun w _ ↦ ?_
        rw [splitProfX_eq_weightFin5]
        dsimp only
        have : weightFin5 (revVertex w) = weightFin5 w := Fin.ext (weight_revVertex w)
        simp [this]
      have hh_eq : (fun v ↦ MvPolynomial.eval (oneStepProfY (revDirPoly P) x' 0) (pderiv v (pderiv top4V (revDirPoly P)))) =
          (fun v ↦ MvPolynomial.eval (oneStepProfY P x' 0) (pderiv v (pderiv top4V P))) ∘ revVertex := by
        funext v
        rw [oneStepProfY_revDirPoly, pderiv_revDirPoly, show revVertex top4V = top4V by decide,
          pderiv_revDirPoly, eval_revDirPoly]
        refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun w _ ↦ ?_
        rw [oneStepProfY_eq_weightFin5_bt]
        dsimp only
        have : weightFin5 (revVertex w) = weightFin5 w := Fin.ext (weight_revVertex w)
        simp [this]
      rw [hg_eq, hh_eq, LFormK_comp_revVertex, hL' (Fin.rev i), map_mul, rename_C]
    rcases rank1_M1_cases hhb hsum_p hL hM1 with hC1 | hC2 | hC2' | hC3 | hC3'
    · exact not_worldI_rank1_all_nonzero hMA hc hΔ hA1 hB1 hα hA hα1 hW0 hW0sh hL0_ne hL hC1.1 hC1.2.1 hC1.2.2
    · obtain ⟨hs0, hs1, hs2, hs3, hs4, hr2_ne, hr3_ne, hr0_eq, hr1_eq, hp0_eq, hp1_eq, hp2_eq, hp3_eq⟩ := hC2
      exact not_worldI_rank1_zero_two hMA hc hΔ hA1 hB1 hα hA hα1 hW0sh hL0_ne hL
        hs0 hs1 hs2 hs3 hs4 hr2_ne hr3_ne hr0_eq hr1_eq hp0_eq hp1_eq hp2_eq hp3_eq
    · -- Mirror `(C2')` → apply `rank1_M1_cases` + `not_worldI_rank1_zero_two` to `R := revDirPoly P`!
      let R := revDirPoly P
      have hR := allDegCandidate_revDirPoly hCand
      have hαR : MvPolynomial.eval (midTriple x) (allDegAlpha R) ≠ 0 := by rw [allDegAlpha_revDirPoly]; exact hα
      have hAR : MvPolynomial.eval x (allDegA R) ≠ 0 := by rw [allDegA_revDirPoly]; exact hA
      have hα1R : MvPolynomial.eval (midTriple (shift4Val R x)) (allDegAlpha R) ≠ 0 := by
        have hsh : shift4Val R x = shift4Val P x := by
          unfold shift4Val x4Val; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]
        rw [hsh, allDegAlpha_revDirPoly]; exact hα1
      have hW0shR : MvPolynomial.eval (midTriple (shift4Val R x)) (wronskian0 R) ≠ 0 := by
        have hsh : shift4Val R x = shift4Val P x := by
          unfold shift4Val x4Val; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]
        rw [hsh, wronskian0_revDirPoly]; exact hW0sh
      have hgR : (fun v ↦ MvPolynomial.eval (splitProfX R x) (pderiv v R) / MvPolynomial.eval x (allDegA R)) = g ∘ revVertex := by
        funext v; dsimp only [R, g]; rw [splitProfX_revDirPoly, allDegA_revDirPoly, pderiv_revDirPoly, eval_revDirPoly]
        congr 1; refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun w _ ↦ ?_
        rw [splitProfX_eq_weightFin5]; dsimp only
        have : weightFin5 (revVertex w) = weightFin5 w := Fin.ext (weight_revVertex w); simp [this]
      have hhR : (fun v ↦ MvPolynomial.eval (oneStepProfY R x 0) (pderiv v (pderiv top4V R))) = h1 ∘ revVertex := by
        funext v; dsimp only [R, h1]
        rw [oneStepProfY_revDirPoly, pderiv_revDirPoly, show revVertex top4V = top4V by decide,
          pderiv_revDirPoly, eval_revDirPoly]
        refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun w _ ↦ ?_
        rw [oneStepProfY_eq_weightFin5_bt]; dsimp only
        have : weightFin5 (revVertex w) = weightFin5 w := Fin.ext (weight_revVertex w); simp [this]
      let L₀R := MvPolynomial.rename revInitVertex L₀
      let sR : Fin 5 → K := fun i ↦ s (Fin.rev i)
      have hLR (i : Fin 5) : LFormK (g ∘ revVertex) (h1 ∘ revVertex) i = C (sR i) * L₀R := by
        rw [LFormK_comp_revVertex, hL (Fin.rev i), map_mul, rename_C]
      have hL0R_ne : L₀R ≠ 0 := fun h0 ↦ hL0_ne (by
        have hinj : Function.Injective revInitVertex := by
          intro a b hab; have : ∀ x y : Cube.InitialVertex 4, revInitVertex x = revInitVertex y → x = y := by decide
          exact this a b hab
        exact MvPolynomial.rename_injective revInitVertex hinj (by simpa [L₀R] using h0))
      have hhbR : (h1 ∘ revVertex) bot4V ≠ 0 := by simpa [show revVertex bot4V = bot4V by decide] using hhb
      have hsum_pR : (g ∘ revVertex) (singV 0) + (g ∘ revVertex) (singV 1) + (g ∘ revVertex) (singV 2) + (g ∘ revVertex) (singV 3) ≠ 0 := by
        simp only [Function.comp_apply, revVertex_singV, show Fin.rev (0 : Fin 4) = 3 by decide,
          show Fin.rev (1 : Fin 4) = 2 by decide, show Fin.rev (2 : Fin 4) = 1 by decide,
          show Fin.rev (3 : Fin 4) = 0 by decide]
        intro h0; exact hsum_p (by linear_combination h0)
      have hM1R_ne : singletonBlock (fun n ↦ (h1 ∘ revVertex) (lagW3 n) / (h1 ∘ revVertex) bot4V)
          (fun n ↦ (g ∘ revVertex) (singV n)) ≠ 0 := fun h0 ↦ hM1 (by
        ext i m
        have h := congrFun (congrFun h0 (Fin.rev i)) (Fin.rev m)

        have hM_rev : singletonBlock (fun n ↦ (h1 ∘ revVertex) (lagW3 n) / (h1 ∘ revVertex) bot4V)
            (fun n ↦ (g ∘ revVertex) (singV n)) (Fin.rev i) (Fin.rev m) = singletonBlock r p i m := by
          simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, zeroDiagMat,
            Function.comp_apply, revVertex_lagW3, revVertex_singV, show revVertex bot4V = bot4V by decide]
          congr 1
          · by_cases him : i = m
            · subst him; simp
            · rw [if_neg him, if_neg (fun h' ↦ him (Fin.rev_injective h'))]
          · refine (Finset.sum_bij (fun k _ ↦ Fin.rev k) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ he ↦ Fin.rev_injective he) (fun k _ ↦ ⟨Fin.rev k, Finset.mem_univ _, Fin.rev_rev k⟩)
              (fun k _ ↦ ?_)).symm
            have h1' : ∀ (a b : Fin 5), a ≠ b → ell (Fin.rev a) (Fin.rev b) = Fin.rev (ell a b) := by decide
            by_cases hik : i = k
            · subst hik; simp
            · by_cases hkm : k = m
              · subst hkm; simp [hik]
              · rw [if_neg hik, if_neg hkm, if_neg (fun h' ↦ hik (Fin.rev_injective h')),
                  if_neg (fun h' ↦ hkm (Fin.rev_injective h')), h1' i k hik, h1' k m hkm,
                  Fin.rev_rev, Fin.rev_rev]
        rw [← hM_rev, h]; rfl)
      rcases rank1_M1_cases hhbR hsum_pR hLR hM1R_ne with h1' | h2' | h2'' | h3' | h3''
      · exact h1'.1 0 (by simpa [sR, show Fin.rev (0 : Fin 5) = 4 by decide] using hC2'.1)
      · obtain ⟨hs0R, hs1R, hs2R, hs3R, hs4R, hr2R, hr3R, hr0R, hr1R, hp0R, hp1R, hp2R, hp3R⟩ := h2'
        dsimp only at hr2R hr3R hr0R hr1R hp0R hp1R hp2R hp3R
        rw [← hhR] at hLR hr2R hr3R hr0R hr1R hp0R hp1R hp2R hp3R
        rw [← hgR] at hLR hp0R hp1R hp2R hp3R
        exact not_worldI_rank1_zero_two hR.multiAffine hR.consistent
          (by rw [allDegDisc_revDirPoly]; exact hΔ) (by rw [clearedA1_revDirPoly]; exact hA1)
          (by rw [clearedB1_revDirPoly]; exact hB1) hαR hAR hα1R hW0shR hL0R_ne hLR
          hs0R hs1R hs2R hs3R hs4R hr2R hr3R hr0R hr1R hp0R hp1R hp2R hp3R
      · exact h2''.2.2.1 (by
          have : sR 0 = sR 2 := h2''.2.2.2.2
          have h0 : sR 0 = 0 := by simpa [sR, show Fin.rev (0 : Fin 5) = 4 by decide] using hC2'.1
          exact this.symm.trans h0)
      · exact h3'.1 (by simpa [sR, show Fin.rev (0 : Fin 5) = 4 by decide] using hC2'.1)
      · have hsR2_ne : sR 2 ≠ 0 := by simpa [sR, show Fin.rev (2 : Fin 5) = 2 by decide] using hC2'.2.2.1
        exact hsR2_ne h3''.2.2.2.1
    · obtain ⟨_, hs1, hs2, hs3, hs4, hp0, hp2, hp3, hp1_ne, hr0, hr1, hr2, hr3⟩ := hC3
      exact not_worldI_rank1_zero_four hCand hα_ne hΔ hA1 hB1 hrank_all hα hA hα1 hW0 hW0sh hL
        hs1 hs2 hs3 hs4 hp0 hp1_ne hp2 hp3 hr0 hr1 hr2 hr3
    · -- Mirror `(C3')` → apply `rank1_M1_cases` + `not_worldI_rank1_zero_four` to `R := revDirPoly P`!
      let R := revDirPoly P
      have hR := allDegCandidate_revDirPoly hCand
      have hαR : MvPolynomial.eval (midTriple x) (allDegAlpha R) ≠ 0 := by rw [allDegAlpha_revDirPoly]; exact hα
      have hAR : MvPolynomial.eval x (allDegA R) ≠ 0 := by rw [allDegA_revDirPoly]; exact hA
      have hsh : shift4Val R x = shift4Val P x := by
        unfold shift4Val x4Val; rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]
      have hα1R : MvPolynomial.eval (midTriple (shift4Val R x)) (allDegAlpha R) ≠ 0 := by
        rw [hsh, allDegAlpha_revDirPoly]; exact hα1
      have hW0R : MvPolynomial.eval (midTriple x) (wronskian0 R) ≠ 0 := by rw [wronskian0_revDirPoly]; exact hW0
      have hW0shR : MvPolynomial.eval (midTriple (shift4Val R x)) (wronskian0 R) ≠ 0 := by
        rw [hsh, wronskian0_revDirPoly]; exact hW0sh
      have hgR : (fun v ↦ MvPolynomial.eval (splitProfX R x) (pderiv v R) / MvPolynomial.eval x (allDegA R)) = g ∘ revVertex := by
        funext v; dsimp only [R, g]; rw [splitProfX_revDirPoly, allDegA_revDirPoly, pderiv_revDirPoly, eval_revDirPoly]
        congr 1; refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun w _ ↦ ?_
        rw [splitProfX_eq_weightFin5]; dsimp only
        have : weightFin5 (revVertex w) = weightFin5 w := Fin.ext (weight_revVertex w); simp [this]
      have hhR : (fun v ↦ MvPolynomial.eval (oneStepProfY R x 0) (pderiv v (pderiv top4V R))) = h1 ∘ revVertex := by
        funext v; dsimp only [R, h1]
        rw [oneStepProfY_revDirPoly, pderiv_revDirPoly, show revVertex top4V = top4V by decide,
          pderiv_revDirPoly, eval_revDirPoly]
        refine eval₂_eq_of_eq_on_vars (RingHom.id K) fun w _ ↦ ?_
        rw [oneStepProfY_eq_weightFin5_bt]; dsimp only
        have : weightFin5 (revVertex w) = weightFin5 w := Fin.ext (weight_revVertex w); simp [this]
      let L₀R := MvPolynomial.rename revInitVertex L₀
      let sR : Fin 5 → K := fun i ↦ s (Fin.rev i)
      have hLR (i : Fin 5) : LFormK (g ∘ revVertex) (h1 ∘ revVertex) i = C (sR i) * L₀R := by
        rw [LFormK_comp_revVertex, hL (Fin.rev i), map_mul, rename_C]
      have hhbR : (h1 ∘ revVertex) bot4V ≠ 0 := by simpa [show revVertex bot4V = bot4V by decide] using hhb
      have hsum_pR : (g ∘ revVertex) (singV 0) + (g ∘ revVertex) (singV 1) + (g ∘ revVertex) (singV 2) + (g ∘ revVertex) (singV 3) ≠ 0 := by
        simp only [Function.comp_apply, revVertex_singV, show Fin.rev (0 : Fin 4) = 3 by decide,
          show Fin.rev (1 : Fin 4) = 2 by decide, show Fin.rev (2 : Fin 4) = 1 by decide,
          show Fin.rev (3 : Fin 4) = 0 by decide]
        intro h0; exact hsum_p (by linear_combination h0)
      have hM1R_ne : singletonBlock (fun n ↦ (h1 ∘ revVertex) (lagW3 n) / (h1 ∘ revVertex) bot4V)
          (fun n ↦ (g ∘ revVertex) (singV n)) ≠ 0 := fun h0 ↦ hM1 (by
        ext i m
        have h := congrFun (congrFun h0 (Fin.rev i)) (Fin.rev m)
        have hM_rev : singletonBlock (fun n ↦ (h1 ∘ revVertex) (lagW3 n) / (h1 ∘ revVertex) bot4V)
            (fun n ↦ (g ∘ revVertex) (singV n)) (Fin.rev i) (Fin.rev m) = singletonBlock r p i m := by
          simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, zeroDiagMat,
            Function.comp_apply, revVertex_lagW3, revVertex_singV, show revVertex bot4V = bot4V by decide]
          congr 1
          · by_cases him : i = m
            · subst him; simp
            · rw [if_neg him, if_neg (fun h' ↦ him (Fin.rev_injective h'))]
          · refine (Finset.sum_bij (fun k _ ↦ Fin.rev k) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ he ↦ Fin.rev_injective he) (fun k _ ↦ ⟨Fin.rev k, Finset.mem_univ _, Fin.rev_rev k⟩)
              (fun k _ ↦ ?_)).symm
            have h1' : ∀ (a b : Fin 5), a ≠ b → ell (Fin.rev a) (Fin.rev b) = Fin.rev (ell a b) := by decide
            by_cases hik : i = k
            · subst hik; simp
            · by_cases hkm : k = m
              · subst hkm; simp [hik]
              · rw [if_neg hik, if_neg hkm, if_neg (fun h' ↦ hik (Fin.rev_injective h')),
                  if_neg (fun h' ↦ hkm (Fin.rev_injective h')), h1' i k hik, h1' k m hkm,
                  Fin.rev_rev, Fin.rev_rev]
        rw [← hM_rev, h]; rfl)
      rcases rank1_M1_cases hhbR hsum_pR hLR hM1R_ne with h1' | h2' | h2'' | h3' | h3''
      · exact h1'.1 4 (by simpa [sR, show Fin.rev (4 : Fin 5) = 0 by decide] using hC3'.2.1)
      · have hsR0_ne : sR 0 ≠ 0 := by simpa [sR, show Fin.rev (0 : Fin 5) = 4 by decide] using hC3'.1
        exact hsR0_ne h2'.1
      · exact h2''.2.2.1 (by simpa [sR, show Fin.rev (2 : Fin 5) = 2 by decide] using hC3'.2.2.2.1)
      · obtain ⟨_, hs1R, hs2R, hs3R, hs4R, hp0R, hp2R, hp3R, hp1R_ne, hr0R, hr1R, hr2R, hr3R⟩ := h3'
        dsimp only at hp0R hp2R hp3R hp1R_ne hr0R hr1R hr2R hr3R
        rw [← hhR] at hLR hr0R hr1R hr2R hr3R
        rw [← hgR] at hLR hp0R hp2R hp3R hp1R_ne hr1R hr2R hr3R
        exact not_worldI_rank1_zero_four hR (by rw [allDegAlpha_revDirPoly]; exact hα_ne)
          (by rw [allDegDisc_revDirPoly]; exact hΔ) (by rw [clearedA1_revDirPoly]; exact hA1)
          (by rw [clearedB1_revDirPoly]; exact hB1) hrev_rank hαR hAR hα1R hW0R hW0shR hLR
          hs1R hs2R hs3R hs4R hp0R hp1R_ne hp2R hp3R hr0R hr1R hr2R hr3R
      · exact h3''.1 (by simpa [sR, show Fin.rev (4 : Fin 5) = 0 by decide] using hC3'.2.1)

end MasterRankLeOneToRankZero

end IntegrableSystems.BHCC.GlobalO1Branch2

end
