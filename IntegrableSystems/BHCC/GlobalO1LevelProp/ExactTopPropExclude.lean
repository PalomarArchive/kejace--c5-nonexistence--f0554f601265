module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.FourFaceK0Core
public import IntegrableSystems.BHCC.GlobalO1LevelProp.FourFaceK2Core
public import IntegrableSystems.BHCC.GlobalO1LevelProp.Stratum2Branch2
public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve

/-!
# Master Exclusion of Strata 1, 2, 5a, 5b (`ExactTopPropExclude.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!

Combines:
- `IndetBlowup`: `K4` (`not_pinComb_K4`) and `K2K2` (`not_pinComb_K2K2_01_23_of_slot0`,
  `not_pinComb_K2K2_02_13_of_slot0`, `not_pinComb_K2K2_03_12`, `exists_pair21_of_omegaZeroOnPin_univ`)
- `TriangularBlowup`: `revPoly` invariance and `nonK4_factor_of_multiaffine`
- `FourFaceK0Core.fourFace_k0_false`: all `k_up = 0` cases (`(0,1), (0,2), (0,3), (1,3), (2,3)` and `K3`)
- `FourFaceK2Core.fourFace_k2_false`: the `k_up = 2` case `(1, 2)`
- `Stratum2Branch2.stratum2_pointwise_reduction`: active-slot `OmegaZeroOnPin` for Stratum 2
- `GlobalO1Branch2.InvertPolyPreserve`: `invertPoly`-duality for Stratum 5b

to prove `not_omegaZeroOnPin_active_of_topA_ne : False`, and unconditionally close ALL FOUR
proportional & one-sided vanishing strata of `allDegCandidate_levelIdeal_stratification`:
1. `not_stratum1_of_allDegCandidate` (`(2,2)`-prop)
2. `not_stratum2_of_allDegCandidate` (`(1,1)`-prop)
3. `not_stratum5a_of_allDegCandidate` (`topB ≡ 0 ∧ topA ≢ 0`)
4. `not_stratum5b_of_allDegCandidate` (`topA ≡ 0 ∧ topB ≢ 0`)
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelProp.PinComb

section ExactTopPropExclude

variable {K : Type*} [Field K]

/-! ### Section 1: Elementary Multiaffine & `revPoly` Helpers -/

private lemma pderiv_C_mul' {σ : Type*} [DecidableEq σ] (i : σ) (a : K) (Q : MvPolynomial σ K) :
    pderiv i (C a * Q) = C a * pderiv i Q := by
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]

private lemma mv_eq_of_eval_eq [Infinite K] {σ : Type*} [Fintype σ] {f g : MvPolynomial σ K}
    (h : ∀ x : σ → K, eval x f = eval x g) : f = g :=
  sub_eq_zero.mp (mv_eq_zero_of_eval_eq_zero fun x ↦ by rw [map_sub, h x, sub_self])

private lemma exists_poly_eval_ne_zero [Infinite K] {p : Polynomial K} (hp : p ≠ 0) :
    ∃ x : K, p.eval x ≠ 0 := by
  classical
  by_contra hall; push Not at hall
  exact Set.infinite_univ (p.roots.toFinset.finite_toSet.subset fun x _ ↦
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hall x)))

private lemma degreeOf_pderiv_le_ex {σ : Type*} [DecidableEq σ] (Q : MvPolynomial σ K) (v w : σ) :
    (pderiv v Q).degreeOf w ≤ Q.degreeOf w := by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
  have hm : d + Finsupp.single v 1 ∈ Q.support := by
    rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
  have hle := monomial_le_degreeOf w hm; simp only [Finsupp.add_apply] at hle; omega

private lemma pderiv_eq_zero_of_deg0_ex {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    {i : σ} (h0 : Q.degreeOf i = 0) : pderiv i Q = 0 := by
  ext d; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  by_cases hmem : d + Finsupp.single i 1 ∈ Q.support
  · exfalso; have hle := (monomial_le_degreeOf i hmem).trans h0.le
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  · simp [MvPolynomial.notMem_support_iff.mp hmem]

private lemma eval_update_of_deg0_ex {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    {i : σ} (h0 : Q.degreeOf i = 0) (y : σ → K) (c : K) :
    eval (Function.update y i c) Q = eval y Q := by
  have h1 := eval_update_of_degreeOf_le_one (h0.le.trans (by omega)) y c
  have h2 := eval_update_of_degreeOf_le_one (h0.le.trans (by omega)) y (y i)
  rw [Function.update_eq_self] at h2
  simp only [pderiv_eq_zero_of_deg0_ex h0, map_zero, mul_zero] at h1 h2
  rw [h1, ← h2]

/-- Elementary linear splitting `Q = Q₀ + pderiv i Q * X i` for any `Q` with `Q.degreeOf i ≤ 1`. -/
private lemma fin4_cases_ex (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  fin_cases m <;> simp

private lemma mv_split_var_ex {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K} {i : σ}
    (hMA : Q.degreeOf i ≤ 1) :
    ∃ Q₀ : MvPolynomial σ K, Q₀.degreeOf i = 0 ∧ (∀ w, Q₀.degreeOf w ≤ Q.degreeOf w) ∧
      Q = Q₀ + pderiv i Q * X i := by
  refine ⟨Q - pderiv i Q * X i, ?_, ?_, by ring⟩
  · rw [degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun d hd ↦ ?_
    rw [mem_support_iff] at hd
    by_cases hdi : d i = 0
    · exact hdi.le
    · exfalso; apply hd
      rw [coeff_sub]
      by_cases h1 : d i = 1
      · have hdecomp : d = (d - Finsupp.single i (1 : ℕ)) + Finsupp.single i 1 := by
          ext j; by_cases hj : j = i
          · subst hj; simp [h1]
          · simp [hj]
        have hm0 : (d - Finsupp.single i (1 : ℕ)) i = 0 := by simp [h1]
        have hmul : (pderiv i Q * X i).coeff d = (pderiv i Q).coeff (d - Finsupp.single i (1 : ℕ)) := by
          rw [mul_comm, coeff_X_mul', ite_eq_left (by simp [Finsupp.mem_support_iff, h1])]
        rw [hmul, coeff_pderiv, ← hdecomp, hm0]; simp
      · have hge2 : 2 ≤ d i := by omega
        have hQ0 : Q.coeff d = 0 := by
          by_contra hne; have hle := (monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans hMA; omega
        have hdecomp : d = (d - Finsupp.single i (1 : ℕ)) + Finsupp.single i 1 := by
          ext j; by_cases hj : j = i
          · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          · simp [hj]
        have hmul : (pderiv i Q * X i).coeff d = (pderiv i Q).coeff (d - Finsupp.single i (1 : ℕ)) := by
          rw [mul_comm, coeff_X_mul', ite_eq_left (by simp [Finsupp.mem_support_iff, hdi])]
        rw [hmul, coeff_pderiv, ← hdecomp, hQ0, zero_mul, sub_self]
  · intro w; rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
    rw [mem_support_iff] at hd
    by_cases hdi : d i = 0
    · have hmul : (pderiv i Q * X i).coeff d = 0 := by
        rw [mul_comm, coeff_X_mul', ite_eq_right (by simpa using hdi)]
      rw [coeff_sub, hmul, sub_zero] at hd
      exact monomial_le_degreeOf w (mem_support_iff.mpr hd)
    · exfalso; apply hd; rw [coeff_sub]
      have hdecomp : d = (d - Finsupp.single i (1 : ℕ)) + Finsupp.single i 1 := by
        ext j; by_cases hj : j = i
        · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        · simp [hj]
      have hmul : (pderiv i Q * X i).coeff d = (pderiv i Q).coeff (d - Finsupp.single i (1 : ℕ)) := by
        rw [mul_comm, coeff_X_mul', ite_eq_left (by simp [Finsupp.mem_support_iff, hdi])]
      by_cases h1 : d i = 1
      · have hm0 : (d - Finsupp.single i (1 : ℕ)) i = 0 := by simp [h1]
        rw [hmul, coeff_pderiv, ← hdecomp, hm0]; simp
      · have hge2 : 2 ≤ d i := by omega
        have hQ0 : Q.coeff d = 0 := by
          by_contra hne; have hle := (monomial_le_degreeOf i (mem_support_iff.mpr hne)).trans hMA; omega
        rw [hmul, coeff_pderiv, ← hdecomp, hQ0, zero_mul, sub_self]

private lemma eval_pderiv_topA_ex {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval y (pderiv m (topA P x₀ x₁ x₂)) =
      eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) (pderiv top4V P)) := by
  have hMA1 := isMultiAffine_topA hMA x₀ x₁ x₂ m
  have hMA2 := isMultiAffine_pderiv_top4V hMA (lagW3 m)
  have h1 := eval_update_of_degreeOf_le_one hMA1 y 1
  have h2 := eval_update_of_degreeOf_le_one hMA2 (topProfile x₀ x₁ x₂ y 0) 1
  have htp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
        simp [hne]
      · rfl
  rw [eval_topA, eval_topA, htp 1, htp 0] at h1; linear_combination h2 - h1

private lemma eval_pderiv_topB_ex {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval y (pderiv m (topB P x₀ x₁ x₂)) =
      eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) P) := by
  have hMA1 := isMultiAffine_topB hMA x₀ x₁ x₂ m
  have hMA2 := hMA (lagW3 m)
  have h1 := eval_update_of_degreeOf_le_one hMA1 y 1
  have h2 := eval_update_of_degreeOf_le_one hMA2 (topProfile x₀ x₁ x₂ y 0) 1
  have htp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
        simp [hne]
      · rfl
  rw [eval_topB, eval_topB, htp 1, htp 0] at h1; linear_combination h2 - h1

private lemma eval_solveWronskian_topProfile {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (t : K) (m : Fin 4) :
    eval (topProfile x₀ x₁ x₂ y t) (solveWronskian P (lagW3 m)) =
      eval y (topB P x₀ x₁ x₂ * pderiv m (topA P x₀ x₁ x₂) -
        pderiv m (topB P x₀ x₁ x₂) * topA P x₀ x₁ x₂) := by
  have htp_upd : Function.update (topProfile x₀ x₁ x₂ y t) top4V 0 = topProfile x₀ x₁ x₂ y 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [topProfile, weight_top4V_eq]
    · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · rfl
      · have hle := Cube.CountingCompletion.weight_le v; exfalso; exact hv ((weight_eq_four_iff v).mp (by omega))
  unfold solveWronskian
  simp only [map_sub, map_mul]
  have hB : eval (topProfile x₀ x₁ x₂ y t) (topFreeB P) = eval y (topB P x₀ x₁ x₂) := by
    rw [eval_topFreeB, htp_upd, eval_topB]
  have hdB : eval (topProfile x₀ x₁ x₂ y t) (pderiv (lagW3 m) (topFreeB P)) =
      eval y (pderiv m (topB P x₀ x₁ x₂)) := by
    rw [eval_pderiv_topB_ex hMA]
    have h1 := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hMA (lagW3 m)) (topProfile x₀ x₁ x₂ y t) 1
    have h2 := eval_update_of_degreeOf_le_one (hMA (lagW3 m)) (topProfile x₀ x₁ x₂ y 0) 1
    have htu (c : K) : Function.update (Function.update (topProfile x₀ x₁ x₂ y t) (lagW3 m) c) top4V 0 =
        Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
      rw [Function.update_comm (lagW3_ne_top4V m), htp_upd]
    rw [eval_topFreeB, eval_topFreeB, htu 1, htu 0] at h1; linear_combination h2 - h1
  have hA : eval (topProfile x₀ x₁ x₂ y t) (pderiv top4V P) = eval y (topA P x₀ x₁ x₂) := by
    rw [← eval_update_of_deg0_ex (degreeOf_pderiv_self_zero (hMA top4V)) _ 0, htp_upd, eval_topA]
  have hdA : eval (topProfile x₀ x₁ x₂ y t) (pderiv (lagW3 m) (pderiv top4V P)) =
      eval y (pderiv m (topA P x₀ x₁ x₂)) := by
    have hd0 : (pderiv (lagW3 m) (pderiv top4V P)).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_ex _ (lagW3 m) top4V).trans (le_of_eq (degreeOf_pderiv_self_zero (hMA top4V))))
    rw [← eval_update_of_deg0_ex hd0 _ 0, htp_upd, eval_pderiv_topA_ex hMA]
  rw [hB, hdB, hA, hdA]

private lemma omegaZeroOnPin_univ_iff_topOmega {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 4) :
    OmegaZeroOnPin P Finset.univ m ↔
      ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K),
        eval y (topB P x₀ x₁ x₂ * pderiv m (topA P x₀ x₁ x₂) -
          pderiv m (topB P x₀ x₁ x₂) * topA P x₀ x₁ x₂) = 0 := by
  constructor
  · intro hOm x₀ x₁ x₂ y
    have h1 := hOm x₁ x₂ (topProfile x₀ x₁ x₂ y 0)
    rw [pinProfile_univ_eq_topProfile, eval_solveWronskian_topProfile hMA] at h1
    have hbot : topProfile x₀ x₁ x₂ y 0 (fun _ ↦ false) = x₀ := by
      simp [topProfile, show Cube.weight (fun _ : Fin 4 ↦ false) = 0 by decide]
    have hy : (fun k : Fin 4 ↦ topProfile x₀ x₁ x₂ y 0 (lagW3 k)) = y := by
      funext k; simp [topProfile, weight_lagW3_eq k, lagW3Idx_lagW3]
    rwa [hbot, hy] at h1
  · intro h0 x₁ x₂ f
    rw [pinProfile_univ_eq_topProfile, eval_solveWronskian_topProfile hMA]
    exact h0 _ _ _ _

private lemma topA_revPoly_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (x₀ x₁ x₂ : K) :
    topA (revPoly P) x₀ x₁ x₂ = rename rev4 (topA P x₀ x₁ x₂) := by
  apply mv_eq_of_eval_eq; intro y; rw [eval_topA_revPoly, eval_rename]

private lemma topB_revPoly_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (x₀ x₁ x₂ : K) :
    topB (revPoly P) x₀ x₁ x₂ = rename rev4 (topB P x₀ x₁ x₂) := by
  apply mv_eq_of_eval_eq; intro y; rw [eval_topB_revPoly, eval_rename]

private lemma solveWronskian_revPoly (P : MvPolynomial (Vertex 4) K) (s : Fin 4) :
    solveWronskian (revPoly P) (lagW3 s) = rename revVertex4 (solveWronskian P (lagW3 (rev4 s))) := by
  have hrev_inj : Function.Injective revVertex4 := fun a b h ↦ by
    have := congrArg revVertex4 h; simpa [revVertex4_revVertex4] using this
  have hpd_rev : ∀ (R : MvPolynomial (Vertex 4) K) (v₀ : Vertex 4),
      pderiv (revVertex4 v₀) (rename revVertex4 R) = rename revVertex4 (pderiv v₀ R) := fun R v₀ ↦ by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p v hp =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, hp]
      congr 2; by_cases hv : v = v₀
      · subst hv; simp
      · simp [hv, hrev_inj.ne hv]
  have hB_rev : topFreeB (revPoly P) = rename revVertex4 (topFreeB P) := by
    unfold topFreeB revPoly
    have h1 : aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V (C 0)) (rename revVertex4 P) =
        aeval (fun v ↦ rename revVertex4 (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V (C 0) v)) P := by
      rw [aeval_rename]; congr 2; funext v; by_cases hv : v = top4V
      · subst hv; simp [revVertex4_top4V]
      · have hne : revVertex4 v ≠ top4V := by rw [← revVertex4_top4V]; exact hrev_inj.ne hv
        simp [hv, hne]
    rw [h1]
    change aeval (fun v ↦ (rename (R := K) revVertex4 : MvPolynomial (Vertex 4) K →ₐ[K] _) _) P =
      (rename (R := K) revVertex4 : MvPolynomial (Vertex 4) K →ₐ[K] _) (aeval _ P)
    rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro v; simp
  have hA_rev : pderiv top4V (revPoly P) = rename revVertex4 (pderiv top4V P) := by
    unfold revPoly; rw [← revVertex4_top4V]; exact hpd_rev P top4V
  have hls : revVertex4 (lagW3 (rev4 s)) = lagW3 s := by rw [revVertex4_lagW3, rev4_rev4]
  unfold solveWronskian
  rw [hB_rev, hA_rev, ← hls, hpd_rev _ (lagW3 (rev4 s)), hpd_rev _ (lagW3 (rev4 s))]
  simp [map_sub, map_mul]

private lemma omegaZeroOnPin_univ_revPoly {P : MvPolynomial (Vertex 4) K}
    {m : Fin 4} (hOm : OmegaZeroOnPin P Finset.univ m) :
    OmegaZeroOnPin (revPoly P) Finset.univ (rev4 m) := by
  intro x₁ x₂ f
  rw [pinProfile_univ_eq_topProfile, solveWronskian_revPoly, rev4_rev4, eval_rename, topProfile_comp_revVertex4]
  have h1 := hOm x₁ x₂ (topProfile (f (fun _ ↦ false)) x₁ x₂ ((fun k ↦ f (lagW3 k)) ∘ rev4) (f top4V))
  rw [pinProfile_univ_eq_topProfile] at h1
  have hbot : topProfile (f (fun _ ↦ false)) x₁ x₂ ((fun k ↦ f (lagW3 k)) ∘ rev4) (f top4V) (fun _ ↦ false) = f (fun _ ↦ false) := by
    simp [topProfile, show Cube.weight (fun _ : Fin 4 ↦ false) = 0 by decide]
  have htop : topProfile (f (fun _ ↦ false)) x₁ x₂ ((fun k ↦ f (lagW3 k)) ∘ rev4) (f top4V) top4V = f top4V := by
    simp [topProfile, weight_top4V_eq]
  have hy : (fun k : Fin 4 ↦ topProfile (f (fun _ ↦ false)) x₁ x₂ ((fun k ↦ f (lagW3 k)) ∘ rev4) (f top4V) (lagW3 k)) =
      (fun k ↦ f (lagW3 k)) ∘ rev4 := by
    funext k; simp [topProfile, weight_lagW3_eq k, lagW3Idx_lagW3]
  rwa [hbot, htop, hy] at h1

private def revPair21 (p : Fin 21) : Fin 21 :=
  match pair21 p with
  | .inl (a, b) => w1PairIdx (rev4 a) (rev4 b)
  | .inr (s1, s2) => w2PairIdx (lagW2Idx (revVertex4 (lagW2 s1))) (lagW2Idx (revVertex4 (lagW2 s2)))

private lemma revVertex4_v10_pair21 (p : Fin 21) (v : Vertex 4) :
    (match v10OfVertex (revVertex4 v) with | some u => decide (u ∈ pair21Set (revPair21 p)) | none => false) =
    (match v10OfVertex v with | some u => decide (u ∈ pair21Set p) | none => false) := by
  revert p v; decide

private lemma ZOf_revPoly {P : MvPolynomial (Vertex 4) K} {p : Fin 21} {m : Fin 4}
    (hZ : ZOf P p m) : ZOf (revPoly P) (revPair21 p) (rev4 m) := by
  intro x₁ x₂ f
  rw [solveWronskian_revPoly, rev4_rev4, eval_rename]
  have hprof : pinProfile (pair21Set (revPair21 p)) x₁ x₂ f ∘ revVertex4 =
      pinProfile (pair21Set p) x₁ x₂ (f ∘ revVertex4) := by
    funext v; simp only [Function.comp_apply, pinProfile]
    have hmatch := revVertex4_v10_pair21 p v
    cases hu1 : v10OfVertex (revVertex4 v) with
    | none =>
      cases hu2 : v10OfVertex v with
      | none => rfl
      | some u2 =>
        exfalso
        have hw1 : Cube.weight (revVertex4 v) = Cube.weight v := weight_revVertex4 v
        have hvv := (v10Vertex_of_v10OfVertex hu2).symm
        cases u2 with
        | inl j =>
          have : Cube.weight v = 1 := by rw [hvv]; exact weight_lagW1_eq j
          have hwt : Cube.weight (revVertex4 v) = 1 := by omega
          have hne : v10OfVertex (revVertex4 v) ≠ none := by clear * - hwt; revert v hwt; decide
          exact hne hu1
        | inr s =>
          have : Cube.weight v = 2 := by rw [hvv]; exact weight_lagW2 s
          have hwt : Cube.weight (revVertex4 v) = 2 := by omega
          have hne : v10OfVertex (revVertex4 v) ≠ none := by clear * - hwt; revert v hwt; decide
          exact hne hu1
    | some u1 =>
      cases hu2 : v10OfVertex v with
      | none =>
        exfalso
        have hw1 : Cube.weight (revVertex4 v) = Cube.weight v := weight_revVertex4 v
        have hvv := (v10Vertex_of_v10OfVertex hu1).symm
        cases u1 with
        | inl j =>
          have : Cube.weight (revVertex4 v) = 1 := by rw [hvv]; exact weight_lagW1_eq j
          have hwt : Cube.weight v = 1 := by omega
          have hne : v10OfVertex v ≠ none := by clear * - hwt; revert v hwt; decide
          exact hne hu2
        | inr s =>
          have : Cube.weight (revVertex4 v) = 2 := by rw [hvv]; exact weight_lagW2 s
          have hwt : Cube.weight v = 2 := by omega
          have hne : v10OfVertex v ≠ none := by clear * - hwt; revert v hwt; decide
          exact hne hu2
      | some u2 =>
        rw [hu1, hu2] at hmatch
        have hiff : u1 ∈ pair21Set (revPair21 p) ↔ u2 ∈ pair21Set p := by
          simpa using congrArg (· = true) hmatch
        have hsame_side : u1.isLeft = u2.isLeft := by
          have hw1 : Cube.weight (revVertex4 v) = Cube.weight v := weight_revVertex4 v
          have hv1 := (v10Vertex_of_v10OfVertex hu1).symm
          have hv2 := (v10Vertex_of_v10OfVertex hu2).symm
          cases u1 with
          | inl j1 => cases u2 with
            | inl j2 => rfl
            | inr s2 =>
              have h1 : Cube.weight (revVertex4 v) = 1 := by rw [hv1]; exact weight_lagW1_eq j1
              have h2 : Cube.weight v = 2 := by rw [hv2]; exact weight_lagW2 s2
              omega
          | inr s1 => cases u2 with
            | inl j2 =>
              have h1 : Cube.weight (revVertex4 v) = 2 := by rw [hv1]; exact weight_lagW2 s1
              have h2 : Cube.weight v = 1 := by rw [hv2]; exact weight_lagW1_eq j2
              omega
            | inr s2 => rfl
        cases u1 with
        | inl j1 => cases u2 with
          | inl j2 =>
            dsimp only; split_ifs with h1 h2 h2
            · rfl
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h2) h1
            · rfl
          | inr s2 => simp at hsame_side
        | inr s1 => cases u2 with
          | inl j2 => simp at hsame_side
          | inr s2 =>
            dsimp only; split_ifs with h1 h2 h2
            · rfl
            · exact absurd (hiff.mp h1) h2
            · exact absurd (hiff.mpr h2) h1
            · rfl
  rw [hprof]; exact hZ x₁ x₂ (f ∘ revVertex4)

private lemma topAPartner_revPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    {m₁ m₂ : Fin 4} (hpart : TopAPartner P m₁ m₂) :
    TopAPartner (revPoly P) (rev4 m₁) (rev4 m₂) := by
  obtain ⟨hne, x₀, x₁, x₂, hne_w⟩ := hpart
  have hrev_inj : Function.Injective rev4 := fun a b h ↦ by
    have := congrArg rev4 h; simpa [rev4_rev4] using this
  have hpd_rev : ∀ (f : MvPolynomial (Fin 4) K) (i : Fin 4),
      pderiv (rev4 i) (rename rev4 f) = rename rev4 (pderiv i f) := fun f i ↦ by
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, hp]
      congr 2; by_cases hj : j = i
      · subst hj; simp
      · simp [hj, hrev_inj.ne hj]
  refine ⟨hrev_inj.ne hne, x₀, x₁, x₂, fun h0 ↦ hne_w ?_⟩
  rw [topA_revPoly_eq, hpd_rev _ m₁, hpd_rev _ m₂, hpd_rev _ m₁, ← map_mul, ← map_mul] at h0
  exact MvPolynomial.rename_injective rev4 hrev_inj h0

/-! ### Section 2: Pair Factorization of `topB` and Bivariate Diagonal Lemma -/

private lemma topB_factor_of_topA_factor_and_omegaZero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {a b : Fin 4} (hab : a ≠ b)
    (hsubA : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y a = y b → eval y (topA P x₀ x₁ x₂) = 0)
    (hHA_ne : ∃ x₀ x₁ x₂ : K, pderiv a (topA P x₀ x₁ x₂) ≠ 0)
    (hOm : OmegaZeroOnPin P Finset.univ a) :
    ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf a = 0 ∧ HA.degreeOf b = 0 ∧
        HB.degreeOf a = 0 ∧ HB.degreeOf b = 0 ∧
        topA P x₀ x₁ x₂ = (X a - X b) * HA ∧
        topB P x₀ x₁ x₂ = (X a - X b) * HB := by
  have hOm_top := (omegaZeroOnPin_univ_iff_topOmega hMA a).mp hOm
  let sub7 : Vertex 4 → MvPolynomial (Fin 7) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then
      let m := lagW3Idx v
      if m = b then X ⟨3 + a.1, by omega⟩ else X ⟨3 + m.1, by omega⟩
    else 0
  let B7 : MvPolynomial (Fin 7) K := aeval sub7 P
  let HA7 : MvPolynomial (Fin 7) K := aeval sub7 (pderiv (lagW3 a) (pderiv top4V P))
  have hsub7_ev (u : Fin 7 → K) :
      (fun v ↦ eval u (sub7 v)) =
        topProfile (u 0) (u 1) (u 2) (Function.update (fun m : Fin 4 ↦ u ⟨3 + m.1, by omega⟩) b (u ⟨3 + a.1, by omega⟩)) 0 := by
    funext v; unfold sub7 topProfile; split_ifs with h0 h1 h2 h3
    · simp
    · simp
    · simp
    · by_cases hb : lagW3Idx v = b <;> simp [hb]
    · simp
  have hprod0 : B7 * HA7 = 0 := by
    apply mv_eq_zero_of_eval_eq_zero; intro u
    rw [map_mul]; dsimp only [B7, HA7]; rw [eval_aeval_eq, eval_aeval_eq, hsub7_ev u]
    set y' := Function.update (fun m : Fin 4 ↦ u ⟨3 + m.1, by omega⟩) b (u ⟨3 + a.1, by omega⟩)
    have hyab : y' a = y' b := by simp [y', hab]
    have hA0 : eval y' (topA P (u 0) (u 1) (u 2)) = 0 := hsubA (u 0) (u 1) (u 2) y' hyab
    have hOm0 := hOm_top (u 0) (u 1) (u 2) y'
    simp only [map_sub, map_mul, hA0, mul_zero, sub_zero] at hOm0
    rw [← eval_topB, ← eval_pderiv_topA_ex hMA]; exact hOm0
  have hHA7_ne : HA7 ≠ 0 := by
    obtain ⟨x₀, x₁, x₂, hne⟩ := hHA_ne
    obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
    obtain ⟨HA, hHAa, hHAb, _, htopA_eq⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topA hMA x₀ x₁ x₂) hab
      (fun w hw ↦ hsubA x₀ x₁ x₂ w hw.symm)
    have hpdA : pderiv a (topA P x₀ x₁ x₂) = HA := by
      rw [htopA_eq, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hHAa, smul_zero, zero_add]
      simp [pderiv_X, hab.symm]
    let u : Fin 7 → K := fun i ↦
      if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else if i.1 = 2 then x₂ else y ⟨i.1 - 3, by omega⟩
    intro h0; have hev := congrArg (eval u) h0
    rw [map_zero] at hev; dsimp only [HA7] at hev
    rw [eval_aeval_eq, hsub7_ev u, ← eval_pderiv_topA_ex hMA] at hev
    have hu0 : u 0 = x₀ := rfl; have hu1 : u 1 = x₁ := rfl; have hu2 : u 2 = x₂ := rfl
    have hum (m : Fin 4) : u ⟨3 + m.1, by omega⟩ = y m := by
      simp [u, show 3 + m.1 ≠ 1 by omega, show 3 + m.1 ≠ 2 by omega]
    rw [hu0, hu1, hu2, hpdA] at hev
    have harg : (fun m : Fin 4 ↦ u ⟨3 + m.1, by omega⟩) = y := funext hum
    rw [harg, hum a, eval_update_of_deg0_ex hHAb] at hev
    rw [hpdA] at hy; exact hy hev
  have hB7_0 : B7 = 0 := (mul_eq_zero.mp hprod0).resolve_right hHA7_ne
  have hsubB : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y b = y a → eval y (topB P x₀ x₁ x₂) = 0 := by
    intro x₀ x₁ x₂ y hy
    let u : Fin 7 → K := fun i ↦
      if i.1 = 0 then x₀ else if i.1 = 1 then x₁ else if i.1 = 2 then x₂ else y ⟨i.1 - 3, by omega⟩
    have hev := congrArg (eval u) hB7_0
    rw [map_zero] at hev; dsimp only [B7] at hev
    rw [eval_aeval_eq, hsub7_ev u, ← eval_topB] at hev
    have hu0 : u 0 = x₀ := rfl; have hu1 : u 1 = x₁ := rfl; have hu2 : u 2 = x₂ := rfl
    have hum (m : Fin 4) : u ⟨3 + m.1, by omega⟩ = y m := by
      simp [u, show 3 + m.1 ≠ 1 by omega, show 3 + m.1 ≠ 2 by omega]
    rw [hu0, hu1, hu2] at hev
    have harg : Function.update (fun m : Fin 4 ↦ u ⟨3 + m.1, by omega⟩) b (u ⟨3 + a.1, by omega⟩) = y := by
      funext m; by_cases hm : m = b
      · subst hm; simp [hum, hy]
      · simp [hm, hum]
    rwa [harg] at hev
  intro x₀ x₁ x₂
  obtain ⟨HA, hHAa, hHAb, _, htopA_eq⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topA hMA x₀ x₁ x₂) hab
    (fun y hy ↦ hsubA x₀ x₁ x₂ y hy.symm)
  obtain ⟨HB, hHBa, hHBb, _, htopB_eq⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topB hMA x₀ x₁ x₂) hab
    (fun y hy ↦ hsubB x₀ x₁ x₂ y hy)
  exact ⟨HA, HB, hHAa, hHAb, hHBa, hHBb, htopA_eq, htopB_eq⟩

/-- Any multiaffine `H : MvPolynomial (Fin 4) K` depending only on `{c, d}` (`H.degreeOf a = H.degreeOf b = 0`)
that vanishes on the diagonal `y c = y d` is a scalar multiple `C lam * (X c - X d)`! -/
private lemma mv_bivar_diag_vanish [CharZero K] {H : MvPolynomial (Fin 4) K}
    (hMA : ∀ m, H.degreeOf m ≤ 1) {a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hHa : H.degreeOf a = 0) (hHb : H.degreeOf b = 0)
    (hdiag : ∀ t : K, eval (fun _ ↦ t) H = 0) :
    ∃ lam : K, H = C lam * (X c - X d) := by
  have hvan : ∀ y : Fin 4 → K, y d = y c → eval y H = 0 := by
    intro y hy
    have ha1 := eval_update_of_deg0_ex hHa (fun _ ↦ y c) (y a)
    have hb1 := eval_update_of_deg0_ex hHb (Function.update (fun _ ↦ y c) a (y a)) (y b)
    have heq : Function.update (Function.update (fun _ ↦ y c) a (y a)) b (y b) = y := by
      funext m
      by_cases hmb : m = b
      · subst hmb; simp
      · by_cases hma : m = a
        · subst hma; simp [hmb]
        · by_cases hmc : m = c
          · subst hmc; simp [hma, hmb]
          · have hmd : m = d := by
              have hcard : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simp [hab, hac, had, hbc, hbd, hcd])
              have hmem : m ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [hcard]; exact Finset.mem_univ m
              simpa [hma, hmb, hmc] using hmem
            subst hmd; simp [hma, hmb, hy]
    rw [← heq, hb1, ha1, hdiag]
  obtain ⟨L, hLc, hLd, _, hHeq⟩ := eq_sub_mul_of_vanish_eq hMA hcd hvan
  have hL_deg0 (m : Fin 4) : L.degreeOf m = 0 := by
    by_cases hmc : m = c
    · subst hmc; exact hLc
    · by_cases hmd : m = d
      · subst hmd; exact hLd
      · have hpd : pderiv c H = L := by
          rw [hHeq, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hLc, smul_zero, zero_add]
          simp [pderiv_X, hcd.symm]
        rw [← hpd]
        have hHm : H.degreeOf m = 0 := by
          by_cases hma : m = a
          · subst hma; exact hHa
          · have hmb : m = b := by
              have hcard : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ :=
                Finset.eq_univ_of_card _ (by simp [hab, hac, had, hbc, hbd, hcd])
              have hmem : m ∈ ({a, b, c, d} : Finset (Fin 4)) := by rw [hcard]; exact Finset.mem_univ m
              simpa [hma, hmc, hmd] using hmem
            subst hmb; exact hHb
        exact Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_ex H c m).trans (le_of_eq hHm))
  set lam := eval (fun _ ↦ 0) L
  refine ⟨lam, ?_⟩
  have hLC : L = C lam := by
    apply mv_eq_of_eval_eq; intro y; rw [eval_C]
    have e0 := eval_update_of_deg0_ex (hL_deg0 0) y 0
    have e1 := eval_update_of_deg0_ex (hL_deg0 1) (Function.update y 0 0) 0
    have e2 := eval_update_of_deg0_ex (hL_deg0 2) (Function.update (Function.update y 0 0) 1 0) 0
    have e3 := eval_update_of_deg0_ex (hL_deg0 3) (Function.update (Function.update (Function.update y 0 0) 1 0) 2 0) 0
    have hz : Function.update (Function.update (Function.update (Function.update y 0 0) 1 0) 2 0) 3 0 = fun _ ↦ 0 := by
      funext m; fin_cases m <;> simp
    rw [← e0, ← e1, ← e2, ← e3, hz]
  rw [hHeq, hLC, mul_comm]

/-! ### Section 3: Global Non-`K4` Trichotomy via Zariski Density -/

private lemma global_nonK4_trichotomy [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hnotK4 : ∃ i j : Fin 4, i ≠ j ∧ ¬ TopAPartner P i j) :
    (∃ a b : Fin 4, a < b ∧ ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y a = y b → eval y (topA P x₀ x₁ x₂) = 0) ∨
    (∃ q : Fin 4,
      (∀ a b : Fin 4, a < b → ¬ ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y a = y b → eval y (topA P x₀ x₁ x₂) = 0) ∧
      (∀ r : Fin 4, r ≠ q → ¬ TopAPartner P q r)) := by
  classical
  by_cases hpair : ∃ a b : Fin 4, a < b ∧ ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y a = y b → eval y (topA P x₀ x₁ x₂) = 0
  · exact Or.inl hpair
  · right
    by_contra hnoq
    push Not at hpair hnoq
    let topA3 (y : Fin 4 → K) : MvPolynomial (Fin 3) K :=
      aeval (fun v : Vertex 4 ↦
        if Cube.weight v = 0 then X 0
        else if Cube.weight v = 1 then X 1
        else if Cube.weight v = 2 then X 2
        else if Cube.weight v = 3 then C (y (lagW3Idx v))
        else 0) (pderiv top4V P)
    have htopA3_ev (y : Fin 4 → K) (x : Fin 3 → K) :
        eval x (topA3 y) = eval y (topA P (x 0) (x 1) (x 2)) := by
      dsimp only [topA3]; rw [eval_aeval_eq, eval_topA]; congr 2
      funext v; unfold topProfile; split_ifs <;> simp
    let wronsk3 (q r : Fin 4) (y : Fin 4 → K) : MvPolynomial (Fin 3) K :=
      aeval (fun v : Vertex 4 ↦
        if Cube.weight v = 0 then X 0
        else if Cube.weight v = 1 then X 1
        else if Cube.weight v = 2 then X 2
        else if Cube.weight v = 3 then C (y (lagW3Idx v))
        else 0)
        (pderiv (lagW3 q) (pderiv top4V P) * pderiv (lagW3 r) (pderiv top4V P) -
          pderiv top4V P * pderiv (lagW3 q) (pderiv (lagW3 r) (pderiv top4V P)))
    have hwronsk3_ev (q r : Fin 4) (y : Fin 4 → K) (x : Fin 3 → K) :
        eval x (wronsk3 q r y) =
          eval y (pderiv q (topA P (x 0) (x 1) (x 2)) * pderiv r (topA P (x 0) (x 1) (x 2)) -
            topA P (x 0) (x 1) (x 2) * pderiv q (pderiv r (topA P (x 0) (x 1) (x 2)))) := by
      dsimp only [wronsk3]; rw [eval_aeval_eq]
      have harg : (fun v : Vertex 4 ↦ eval x (if Cube.weight v = 0 then X 0
          else if Cube.weight v = 1 then X 1 else if Cube.weight v = 2 then X 2
          else if Cube.weight v = 3 then C (y (lagW3Idx v)) else 0)) =
          topProfile (x 0) (x 1) (x 2) y 0 := by
        funext v; unfold topProfile; split_ifs <;> simp
      rw [harg]; simp only [map_sub, map_mul]
      have hp2 : eval (topProfile (x 0) (x 1) (x 2) y 0) (pderiv (lagW3 q) (pderiv (lagW3 r) (pderiv top4V P))) =
          eval y (pderiv q (pderiv r (topA P (x 0) (x 1) (x 2)))) := by
        have hMA1 : (pderiv r (topA P (x 0) (x 1) (x 2))).degreeOf q ≤ 1 :=
          (degreeOf_pderiv_le_ex _ r q).trans (isMultiAffine_topA hMA (x 0) (x 1) (x 2) q)
        have hMA2 : (pderiv (lagW3 r) (pderiv top4V P)).degreeOf (lagW3 q) ≤ 1 :=
          (degreeOf_pderiv_le_ex _ _ _).trans (isMultiAffine_pderiv_top4V hMA (lagW3 q))
        have h1 := eval_update_of_degreeOf_le_one hMA1 y 1
        have h2 := eval_update_of_degreeOf_le_one hMA2 (topProfile (x 0) (x 1) (x 2) y 0) 1
        have htp (c : K) : topProfile (x 0) (x 1) (x 2) (Function.update y q c) 0 =
            Function.update (topProfile (x 0) (x 1) (x 2) y 0) (lagW3 q) c := by
          funext v; by_cases hv : v = lagW3 q
          · subst hv; simp [topProfile, weight_lagW3_eq q, lagW3Idx_lagW3]
          · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
            · rfl
            · rfl
            · rfl
            · have hne : lagW3Idx v ≠ q := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
              simp [hne]
            · rfl
        rw [eval_pderiv_topA_ex hMA, eval_pderiv_topA_ex hMA, htp 1, htp 0] at h1
        linear_combination h1 - h2
      rw [← eval_topA, ← eval_pderiv_topA_ex hMA, ← eval_pderiv_topA_ex hMA, hp2]
    obtain ⟨x₀₀, x₁₀, x₂₀, hA0ne⟩ := htopA_ne
    obtain ⟨y₀, hy₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA0ne
    have hT0_ne : topA3 y₀ ≠ 0 := fun h0 ↦ hy₀ (by
      have := congrArg (eval ![x₀₀, x₁₀, x₂₀]) h0; rw [map_zero, htopA3_ev] at this; exact this)
    have hexR : ∀ p : Fin 4 × Fin 4, ∃ y : Fin 4 → K, (p.1 < p.2 → y p.1 = y p.2 ∧ topA3 y ≠ 0) := by
      intro ⟨a, b⟩
      by_cases hab : a < b
      · obtain ⟨x₀, x₁, x₂, y, hyab, hne⟩ := hpair a b hab
        refine ⟨y, fun _ ↦ ⟨hyab, fun h0 ↦ hne ?_⟩⟩
        have := congrArg (eval ![x₀, x₁, x₂]) h0; rw [map_zero, htopA3_ev] at this; exact this
      · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hab⟩
    choose yR hyR using hexR
    have hexS : ∀ q : Fin 4, ∃ (r : Fin 4) (y : Fin 4 → K), r ≠ q ∧ wronsk3 q r y ≠ 0 := by
      intro q
      obtain ⟨r, hrq, hpart⟩ := hnoq q hpair
      obtain ⟨_, x₀, x₁, x₂, hne⟩ := hpart
      obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
      refine ⟨r, y, hrq, fun h0 ↦ hy ?_⟩
      have := congrArg (eval ![x₀, x₁, x₂]) h0; rw [map_zero, hwronsk3_ev] at this; exact this
    choose rS yS hrS hS_ne using hexS
    let Qall : MvPolynomial (Fin 3) K :=
      topA3 y₀ * (∏ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2), topA3 (yR p)) *
      (∏ q : Fin 4, wronsk3 q (rS q) (yS q))
    have hQall_ne : Qall ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hT0_ne ?_) ?_
      · exact Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hyR p (Finset.mem_filter.mp hp).2).2
      · exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ hS_ne q
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQall_ne
    dsimp only [Qall] at hx; simp only [map_mul, map_prod] at hx
    have hxT0 : eval x (topA3 y₀) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hxR : ∀ a b : Fin 4, a < b → eval x (topA3 (yR (a, b))) ≠ 0 := fun a b hab ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hx)) (a, b)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    have hxS : ∀ q : Fin 4, eval x (wronsk3 q (rS q) (yS q)) ≠ 0 := fun q ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) q (Finset.mem_univ q)
    obtain ⟨i, j, hij, hnot_ij⟩ := hnotK4
    have hdet_ij : pderiv i (topA P (x 0) (x 1) (x 2)) * pderiv j (topA P (x 0) (x 1) (x 2)) =
        topA P (x 0) (x 1) (x 2) * pderiv i (pderiv j (topA P (x 0) (x 1) (x 2))) := by
      by_contra hne; exact hnot_ij ⟨hij, x 0, x 1, x 2, hne⟩
    have hf_ne : topA P (x 0) (x 1) (x 2) ≠ 0 := fun h0 ↦ hxT0 (by rw [htopA3_ev, h0, map_zero])
    rcases nonK4_factor_of_multiaffine (isMultiAffine_topA hMA (x 0) (x 1) (x 2)) hf_ne
        (eval_diag_topA_eq_zero hMA hL (x 0) (x 1) (x 2)) hij hdet_ij with
      ⟨a, b, H, hab, _, _, _, _, hfeq⟩ | ⟨q, G, α, β, hGq, _, _, _, _, hfeq⟩
    · apply hxR a b hab
      rw [htopA3_ev, hfeq, map_mul, map_sub, eval_X, eval_X, (hyR (a, b) hab).1, sub_self, zero_mul]
    · apply hxS q
      rw [hwronsk3_ev, hfeq]
      have hpdq : pderiv q (G * (C α + C β * X q)) = G * C β := by
        rw [Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hGq, smul_zero, add_zero, map_add,
          pderiv_C, pderiv_C_mul', pderiv_X]; simp [smul_eq_mul]
      have hpdr : pderiv (rS q) (G * (C α + C β * X q)) = pderiv (rS q) G * (C α + C β * X q) := by
        rw [Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X]
        simp [hrS q, smul_eq_mul, mul_comm]
      have hpdqr : pderiv q (pderiv (rS q) (G * (C α + C β * X q))) = pderiv (rS q) G * C β := by
        rw [hpdr, Derivation.leibniz,
          pderiv_eq_zero_of_deg0_ex (Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_ex G (rS q) q).trans (le_of_eq hGq))),
          smul_zero, add_zero, map_add, pderiv_C, pderiv_C_mul', pderiv_X]; simp [smul_eq_mul]
      rw [hpdqr, hpdq, hpdr]; simp only [map_sub, map_mul]; ring

/-! ### Section 4: `wSliceK0` Nonvanishing Witnesses for `(0, 2)`, `(0, 3)`, and `K3` (`q ∈ {2, 3}`) -/

private lemma wSliceK0_table (w : Fin 6 → K) :
    wSliceK0 w 0 0 = ![0, w 0, w 1, w 2] ∧
    wSliceK0 w 1 0 = ![0, w 0, w 3, w 4] ∧
    wSliceK0 w 2 0 = ![0, w 1, w 3, w 5] ∧
    wSliceK0 w 3 0 = ![0, w 2, w 4, w 5] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals (funext m; fin_cases m <;> rfl)

private lemma eval_aeval_poly_ex {σ : Type*} (f : σ → Polynomial K) (Q : MvPolynomial σ K) (x : K) :
    (aeval f Q).eval x = eval (fun i ↦ (f i).eval x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma wSliceK0_witness_02 [CharZero K] {f H : MvPolynomial (Fin 4) K}
    (hH0 : H.degreeOf 0 = 0) (hH2 : H.degreeOf 2 = 0) (hf : f = (X 0 - X 2) * H)
    {c : K} (hc : eval (fun _ ↦ c) H ≠ 0) :
    ∃ w : Fin 6 → K,
      (∀ r : Fin 4, eval (wSliceK0 w r 0) (pderiv 0 f) ≠ 0) ∧
      eval (fun r ↦ -eval (wSliceK0 w r 0) f / eval (wSliceK0 w r 0) (pderiv 0 f)) f ≠ 0 := by
  have hpd0 : pderiv (0 : Fin 4) f = H := by
    rw [hf, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hH0, smul_zero, zero_add]; simp [pderiv_X]
  let pH : Polynomial K := aeval ![0, Polynomial.X, 0, Polynomial.C c] H
  have hpH_ev (d : K) : pH.eval d = eval ![0, d, 0, c] H := by
    dsimp only [pH]; rw [eval_aeval_poly_ex]; congr 2; funext m; fin_cases m <;> simp
  have hHc_eq : eval ![0, c, 0, c] H = eval (fun _ ↦ c) H := by
    have e0 := eval_update_of_deg0_ex hH0 (fun _ ↦ c) 0
    have e2 := eval_update_of_deg0_ex hH2 (Function.update (fun _ ↦ c) 0 0) 0
    rw [← e0, ← e2]; congr 2; funext m; fin_cases m <;> simp
  have hpH_ne : pH ≠ 0 := fun h0 ↦ hc (by rw [← hHc_eq, ← hpH_ev c, h0, Polynomial.eval_zero])
  have hprod_ne : (Polynomial.X - Polynomial.C c) * pH ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero c) hpH_ne
  obtain ⟨d, hd⟩ := exists_poly_eval_ne_zero hprod_ne
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hpH_ev] at hd
  have hdc : d ≠ c := sub_ne_zero.mp (left_ne_zero_of_mul hd)
  have hHd : eval ![0, d, 0, c] H ≠ 0 := right_ne_zero_of_mul hd
  let w : Fin 6 → K := ![c, d, c, c, c, c]
  have hH_same (y : Fin 4 → K) : eval y H = eval ![0, y 1, 0, y 3] H := by
    have e0 := eval_update_of_deg0_ex hH0 y 0
    have e2 := eval_update_of_deg0_ex hH2 (Function.update y 0 0) 0
    rw [← e0, ← e2]; congr 2; funext m; fin_cases m <;> simp
  have htab := wSliceK0_table w
  refine ⟨w, ?_, ?_⟩
  · intro r; rw [hpd0, hH_same]
    rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
    · rw [htab.1]; simpa [w, hHc_eq] using hc
    · rw [htab.2.1]; simpa [w, hHc_eq] using hc
    · rw [htab.2.2.1]; simpa [w] using hHd
    · rw [htab.2.2.2]; simpa [w, hHc_eq] using hc
  · have htr (r : Fin 4) : -eval (wSliceK0 w r 0) f / eval (wSliceK0 w r 0) (pderiv 0 f) = wSliceK0 w r 0 2 := by
      have hne : eval (wSliceK0 w r 0) H ≠ 0 := by
        rw [hH_same]; rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
        · rw [htab.1]; simpa [w, hHc_eq] using hc
        · rw [htab.2.1]; simpa [w, hHc_eq] using hc
        · rw [htab.2.2.1]; simpa [w] using hHd
        · rw [htab.2.2.2]; simpa [w, hHc_eq] using hc
      rw [hpd0, hf, map_mul, map_sub, eval_X, eval_X, show wSliceK0 w r 0 0 = 0 from rfl]
      field_simp [hne]; ring
    have htvec : (fun r : Fin 4 ↦ -eval (wSliceK0 w r 0) f / eval (wSliceK0 w r 0) (pderiv 0 f)) = ![d, c, c, c] := by
      funext r; rw [htr r]; rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
      · rw [htab.1]; rfl
      · rw [htab.2.1]; rfl
      · rw [htab.2.2.1]; rfl
      · rw [htab.2.2.2]; rfl
    rw [htvec, hf, map_mul, map_sub, eval_X, eval_X, hH_same]
    have hv0 : (![d, c, c, c] : Fin 4 → K) 0 = d := rfl
    have hv1 : (![d, c, c, c] : Fin 4 → K) 1 = c := rfl
    have hv2 : (![d, c, c, c] : Fin 4 → K) 2 = c := rfl
    have hv3 : (![d, c, c, c] : Fin 4 → K) 3 = c := rfl
    rw [hv0, hv1, hv2, hv3, hHc_eq]
    exact mul_ne_zero (sub_ne_zero.mpr hdc) hc

private lemma wSliceK0_witness_03 [CharZero K] {f H : MvPolynomial (Fin 4) K}
    (hH0 : H.degreeOf 0 = 0) (hH3 : H.degreeOf 3 = 0) (hf : f = (X 0 - X 3) * H)
    {c : K} (hc : eval (fun _ ↦ c) H ≠ 0) :
    ∃ w : Fin 6 → K,
      (∀ r : Fin 4, eval (wSliceK0 w r 0) (pderiv 0 f) ≠ 0) ∧
      eval (fun r ↦ -eval (wSliceK0 w r 0) f / eval (wSliceK0 w r 0) (pderiv 0 f)) f ≠ 0 := by
  have hpd0 : pderiv (0 : Fin 4) f = H := by
    rw [hf, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hH0, smul_zero, zero_add]; simp [pderiv_X]
  let pH : Polynomial K := aeval ![0, Polynomial.X, Polynomial.C c, 0] H
  have hpH_ev (d : K) : pH.eval d = eval ![0, d, c, 0] H := by
    dsimp only [pH]; rw [eval_aeval_poly_ex]; congr 2; funext m; fin_cases m <;> simp
  have hHc_eq : eval ![0, c, c, 0] H = eval (fun _ ↦ c) H := by
    have e0 := eval_update_of_deg0_ex hH0 (fun _ ↦ c) 0
    have e3 := eval_update_of_deg0_ex hH3 (Function.update (fun _ ↦ c) 0 0) 0
    rw [← e0, ← e3]; congr 2; funext m; fin_cases m <;> simp
  have hpH_ne : pH ≠ 0 := fun h0 ↦ hc (by rw [← hHc_eq, ← hpH_ev c, h0, Polynomial.eval_zero])
  have hprod_ne : (Polynomial.X - Polynomial.C c) * pH ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero c) hpH_ne
  obtain ⟨d, hd⟩ := exists_poly_eval_ne_zero hprod_ne
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hpH_ev] at hd
  have hdc : d ≠ c := sub_ne_zero.mp (left_ne_zero_of_mul hd)
  have hHd : eval ![0, d, c, 0] H ≠ 0 := right_ne_zero_of_mul hd
  let w : Fin 6 → K := ![c, c, d, c, c, c]
  have hH_same (y : Fin 4 → K) : eval y H = eval ![0, y 1, y 2, 0] H := by
    have e0 := eval_update_of_deg0_ex hH0 y 0
    have e3 := eval_update_of_deg0_ex hH3 (Function.update y 0 0) 0
    rw [← e0, ← e3]; congr 2; funext m; fin_cases m <;> simp
  have htab := wSliceK0_table w
  refine ⟨w, ?_, ?_⟩
  · intro r; rw [hpd0, hH_same]
    rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
    · rw [htab.1]; simpa [w, hHc_eq] using hc
    · rw [htab.2.1]; simpa [w, hHc_eq] using hc
    · rw [htab.2.2.1]; simpa [w, hHc_eq] using hc
    · rw [htab.2.2.2]; simpa [w] using hHd
  · have htr (r : Fin 4) : -eval (wSliceK0 w r 0) f / eval (wSliceK0 w r 0) (pderiv 0 f) = wSliceK0 w r 0 3 := by
      have hne : eval (wSliceK0 w r 0) H ≠ 0 := by
        rw [hH_same]; rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
        · rw [htab.1]; simpa [w, hHc_eq] using hc
        · rw [htab.2.1]; simpa [w, hHc_eq] using hc
        · rw [htab.2.2.1]; simpa [w, hHc_eq] using hc
        · rw [htab.2.2.2]; simpa [w] using hHd
      rw [hpd0, hf, map_mul, map_sub, eval_X, eval_X, show wSliceK0 w r 0 0 = 0 from rfl]
      field_simp [hne]; ring
    have htvec : (fun r : Fin 4 ↦ -eval (wSliceK0 w r 0) f / eval (wSliceK0 w r 0) (pderiv 0 f)) = ![d, c, c, c] := by
      funext r; rw [htr r]; rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
      · rw [htab.1]; rfl
      · rw [htab.2.1]; rfl
      · rw [htab.2.2.1]; rfl
      · rw [htab.2.2.2]; rfl
    rw [htvec, hf, map_mul, map_sub, eval_X, eval_X, hH_same]
    have hv0 : (![d, c, c, c] : Fin 4 → K) 0 = d := rfl
    have hv1 : (![d, c, c, c] : Fin 4 → K) 1 = c := rfl
    have hv2 : (![d, c, c, c] : Fin 4 → K) 2 = c := rfl
    have hv3 : (![d, c, c, c] : Fin 4 → K) 3 = c := rfl
    rw [hv0, hv1, hv2, hv3, hHc_eq]
    exact mul_ne_zero (sub_ne_zero.mpr hdc) hc

/-- **Exact Algebraic Witness for `K3` (`q = 2` or `q = 3`):**
For `f = G * (C α + C β * X q)` with `G` irreducible `K3` on `{0, 1, s}` (`s = 5 - q`),
varying `w = Function.update (fun _ ↦ c) widx b` (`widx = 1` for `q = 3`, `widx = 2` for `q = 2`)
gives `eval t G = (b - c) * Φ_quot(b) / (D₀(b) * D_s(b))` where `Φ_quot(c) = g₀ * g_s² ≠ 0`! -/
private lemma wSliceK0_witness_K3 [CharZero K] {f G : MvPolynomial (Fin 4) K} {q : Fin 4}
    (hq : q = 2 ∨ q = 3) {α β : K}
    (hGq : G.degreeOf q = 0) (hGMA : ∀ m, G.degreeOf m ≤ 1)
    (hGdiag : ∀ c : K, eval (fun _ ↦ c) G = 0) (hlin_ne : C α + C β * X q ≠ 0)
    (hf : f = G * (C α + C β * X q))
    (hno_pair : ∀ a b : Fin 4, a < b → ¬ ∀ y : Fin 4 → K, y a = y b → eval y G = 0) :
    (∃ c : K, diagTaylor1Vec c f 0 ≠ 0) ∧
    (∃ w : Fin 6 → K,
      (∀ r : Fin 4, eval (wSliceK0 w r 0) (pderiv 0 f) ≠ 0) ∧
      eval (fun r ↦ -eval (wSliceK0 w r 0) f / eval (wSliceK0 w r 0) (pderiv 0 f)) f ≠ 0) := by
  let s : Fin 4 := if q = 3 then 2 else 3
  have hs_ne0 : s ≠ 0 := by rcases hq with rfl | rfl <;> decide
  have hs_ne1 : s ≠ 1 := by rcases hq with rfl | rfl <;> decide
  have hs_neq : s ≠ q := by rcases hq with rfl | rfl <;> decide
  have hq_ne0 : q ≠ 0 := by rcases hq with rfl | rfl <;> decide
  have hq_ne1 : q ≠ 1 := by rcases hq with rfl | rfl <;> decide
  let diagP (m : Fin 4) : Polynomial K := aeval (fun _ : Fin 4 ↦ Polynomial.X) (pderiv m G)
  have hdiagP_ev (m : Fin 4) (c : K) : (diagP m).eval c = eval (fun _ ↦ c) (pderiv m G) := by
    dsimp only [diagP]; rw [eval_aeval_poly_ex]; congr 2; funext i; simp
  have hdiagP_ne (m : Fin 4) (hmq : m ≠ q) : diagP m ≠ 0 := by
    intro h0
    have hvan : ∀ c : K, eval (fun _ ↦ c) (pderiv m G) = 0 := fun c ↦ by
      rw [← hdiagP_ev m c, h0, Polynomial.eval_zero]
    obtain ⟨G₀, hG₀m, hG₀le, hG_eq⟩ := mv_split_var_ex (hGMA m)
    have hG₁m : (pderiv m G).degreeOf m = 0 := degreeOf_pderiv_self_zero (hGMA m)
    have hG₁q : (pderiv m G).degreeOf q = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_ex G m q).trans (le_of_eq hGq))
    have hG₀q : G₀.degreeOf q = 0 := Nat.eq_zero_of_le_zero ((hG₀le q).trans (le_of_eq hGq))
    have hG₀diag : ∀ c : K, eval (fun _ ↦ c) G₀ = 0 := fun c ↦ by
      have h1 := hGdiag c; rw [hG_eq, map_add, map_mul, eval_X, hvan c, zero_mul, add_zero] at h1; exact h1
    -- Pick the other two indices `a < b` in `Fin 4 \ {m, q}`:
    have hex_ab : ∃ a b : Fin 4, a < b ∧ a ≠ m ∧ a ≠ q ∧ b ≠ m ∧ b ≠ q := by
      clear * - hmq; revert m q hmq; decide
    obtain ⟨a, b, hab, ham, haq, hbm, hbq⟩ := hex_ab
    obtain ⟨lam1, hG1_eq⟩ := mv_bivar_diag_vanish (fun i ↦ (degreeOf_pderiv_le_ex G m i).trans (hGMA i))
      hmq ham.symm hbm.symm haq.symm hbq.symm (ne_of_lt hab) hG₁m hG₁q hvan
    obtain ⟨lam0, hG0_eq⟩ := mv_bivar_diag_vanish (fun i ↦ (hG₀le i).trans (hGMA i))
      hmq ham.symm hbm.symm haq.symm hbq.symm (ne_of_lt hab) hG₀m hG₀q hG₀diag
    apply hno_pair a b hab; intro y hy
    rw [hG_eq, hG0_eq, hG1_eq]; simp [hy]
  let pLin : Polynomial K := Polynomial.C α + Polynomial.C β * Polynomial.X
  have hpLin_ne : pLin ≠ 0 := by
    intro h0; apply hlin_ne; apply mv_eq_zero_of_eval_eq_zero; intro y
    have hev := congrArg (Polynomial.eval (y q)) h0
    simpa [pLin] using hev
  obtain ⟨c, hc⟩ := exists_poly_eval_ne_zero (mul_ne_zero (mul_ne_zero (hdiagP_ne 0 hq_ne0.symm) (hdiagP_ne s hs_neq)) hpLin_ne)
  rw [Polynomial.eval_mul, Polynomial.eval_mul, hdiagP_ev, hdiagP_ev] at hc
  set g0 := eval (fun _ ↦ c) (pderiv 0 G)
  set g1 := eval (fun _ ↦ c) (pderiv 1 G)
  set gs := eval (fun _ ↦ c) (pderiv s G)
  have hg0 : g0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hgs : gs ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hlin_c : α + β * c ≠ 0 := by simpa [pLin] using right_ne_zero_of_mul hc
  have hpd0_f : pderiv (0 : Fin 4) f = pderiv 0 G * (C α + C β * X q) := by
    rw [hf, Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X]
    simp [hq_ne0, smul_eq_mul, mul_comm]
  refine ⟨⟨c, ?_⟩, ?_⟩
  · unfold diagTaylor1Vec; rw [hpd0_f, map_mul, map_add, eval_C, map_mul, eval_C, eval_X]
    exact mul_ne_zero hg0 hlin_c
  · -- Sum of first derivatives along the diagonal vanishes (`g0 + g1 + gs = 0`)!
    have hsum0 : g0 + g1 + gs = 0 := by
      -- Expand `G(c + t, c + t, c + t, c + t) = 0` in powers of `t`: coefficient of `t^1` is `g0 + g1 + gs`!
      have hG_t (t : K) : eval (fun _ ↦ c + t) G = 0 := hGdiag (c + t)
      -- Use 3-step multiaffine Taylor expansion in `(0, 1, s)` around `fun _ ↦ c`:
      have hstep (t : K) :
          eval (fun _ ↦ c + t) G =
            t * (g0 + g1 + gs) + t ^ 2 * (eval (fun _ ↦ c) (pderiv 0 (pderiv 1 G)) +
              eval (fun _ ↦ c) (pderiv 0 (pderiv s G)) + eval (fun _ ↦ c) (pderiv 1 (pderiv s G))) +
            t ^ 3 * eval (fun _ ↦ c) (pderiv 0 (pderiv 1 (pderiv s G))) := by
        -- Replace `q` by `c` since `G.degreeOf q = 0`:
        have hq_rep : eval (fun _ ↦ c + t) G =
            eval (Function.update (Function.update (Function.update (fun _ ↦ c) 0 (c + t)) 1 (c + t)) s (c + t)) G := by
          rw [← eval_update_of_deg0_ex hGq (fun _ ↦ c + t) c]; congr 2
          funext m; rcases hq with rfl | rfl <;> fin_cases m <;> simp [s]
        rw [hq_rep]
        have hlin_upd {Q : MvPolynomial (Fin 4) K} {m : Fin 4} (hM : Q.degreeOf m ≤ 1) (y : Fin 4 → K) (d : K) :
            eval (Function.update y m (y m + d)) Q = eval y Q + d * eval y (pderiv m Q) := by
          have e1 := eval_update_of_degreeOf_le_one hM y (y m + d)
          have e2 := eval_update_of_degreeOf_le_one hM y (y m)
          rw [Function.update_eq_self] at e2; linear_combination e1 - e2
        have h1 := hlin_upd (hGMA s) (Function.update (Function.update (fun _ ↦ c) 0 (c + t)) 1 (c + t)) t
        have h2a := hlin_upd (hGMA 1) (Function.update (fun _ ↦ c) 0 (c + t)) t
        have h2b := hlin_upd ((degreeOf_pderiv_le_ex G s 1).trans (hGMA 1)) (Function.update (fun _ ↦ c) 0 (c + t)) t
        have h3a := hlin_upd (hGMA 0) (fun _ ↦ c) t
        have h3b := hlin_upd ((degreeOf_pderiv_le_ex G 1 0).trans (hGMA 0)) (fun _ ↦ c) t
        have h3c := hlin_upd ((degreeOf_pderiv_le_ex G s 0).trans (hGMA 0)) (fun _ ↦ c) t
        have h3d := hlin_upd ((degreeOf_pderiv_le_ex (pderiv s G) 1 0).trans ((degreeOf_pderiv_le_ex G s 0).trans (hGMA 0))) (fun _ ↦ c) t
        simp only [Function.update_of_ne hs_ne1, Function.update_of_ne hs_ne0,
          Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)] at h1 h2a h2b
        have hc0 := hGdiag c
        linear_combination h1 + h2a + t * h2b + h3a + t * h3b + t * h3c + t ^ 2 * h3d + hc0
      have e1 := hstep 1; have e2 := hstep 2; have e3 := hstep 3
      rw [hG_t 1] at e1; rw [hG_t 2] at e2; rw [hG_t 3] at e3
      have h6 : (6 : K) * (g0 + g1 + gs) = 0 := by linear_combination -18 * e1 + 9 * e2 - 2 * e3
      exact (mul_eq_zero.mp h6).resolve_left (by norm_num)
    -- Build `D0, Ds : Polynomial K` and `Φ_quot : Polynomial K`!
    let D0 : Polynomial K := aeval (Function.update (fun _ : Fin 4 ↦ Polynomial.C c) s Polynomial.X) (pderiv 0 G)
    let Ds : Polynomial K := aeval (Function.update (fun _ : Fin 4 ↦ Polynomial.C c) 1 Polynomial.X) (pderiv 0 G)
    have hD0_ev (b : K) : D0.eval b = eval (Function.update (fun _ ↦ c) s b) (pderiv 0 G) := by
      dsimp only [D0]; rw [eval_aeval_poly_ex]; congr 2; funext m; by_cases hm : m = s <;> simp [hm]
    have hDs_ev (b : K) : Ds.eval b = eval (Function.update (fun _ ↦ c) 1 b) (pderiv 0 G) := by
      dsimp only [Ds]; rw [eval_aeval_poly_ex]; congr 2; funext m; by_cases hm : m = 1 <;> simp [hm]
    have hD0_c : D0.eval c = g0 := by rw [hD0_ev, Function.update_eq_self]
    have hDs_c : Ds.eval c = g0 := by rw [hDs_ev, Function.update_eq_self]
    set g0s := eval (fun _ ↦ c) (pderiv 0 (pderiv s G))
    let Φq : Polynomial K :=
      -(Polynomial.C (g0 * gs) * Ds) - Polynomial.C (gs * g1) * D0 +
      Polynomial.C (g0s * gs * g1) * (Polynomial.X - Polynomial.C c)
    have hΦq_c : Φq.eval c = g0 * gs ^ 2 := by
      dsimp only [Φq]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, hD0_c, hDs_c, sub_self, mul_zero, add_zero]
      linear_combination -g0 * gs * hsum0
    have hD0_ne : D0 ≠ 0 := fun h0 ↦ hg0 (by rw [← hD0_c, h0, Polynomial.eval_zero])
    have hDs_ne : Ds ≠ 0 := fun h0 ↦ hg0 (by rw [← hDs_c, h0, Polynomial.eval_zero])
    have hΦq_ne : Φq ≠ 0 := fun h0 ↦ mul_ne_zero hg0 (pow_ne_zero 2 hgs) (by rw [← hΦq_c, h0, Polynomial.eval_zero])
    obtain ⟨b, hb⟩ := exists_poly_eval_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero c) hD0_ne) hDs_ne) hΦq_ne)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hb
    have hbc_ne : b - c ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))
    have hD0_b : D0.eval b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))
    have hDs_b : Ds.eval b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hb)
    have hΦq_b : Φq.eval b ≠ 0 := right_ne_zero_of_mul hb
    let w : Fin 6 → K := if q = 3 then ![c, b, c, c, c, c] else ![c, c, b, c, c, c]
    have htab := wSliceK0_table w
    -- Check `wSliceK0 w r 0` evaluates `(pderiv 0 f)` to `g0 * (α + β c)` or `D0(b) * (α + β c)` or `Ds(b) * (α + β c)`!
    have hG0_same (y : Fin 4 → K) : eval (Function.update y 0 0) (pderiv 0 G) = eval y (pderiv 0 G) :=
      eval_update_of_deg0_ex (degreeOf_pderiv_self_zero (hGMA 0)) y 0
    have hpd0_r (r : Fin 4) : eval (wSliceK0 w r 0) (pderiv 0 f) ≠ 0 := by
      rw [hpd0_f, map_mul, map_add, eval_C, map_mul, eval_C, eval_X]
      rcases hq with rfl | rfl
      · rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
        · rw [htab.1]; refine mul_ne_zero ?_ (by simpa [w] using hlin_c)
          rw [hD0_ev] at hD0_b; convert hD0_b using 1
          rw [← hG0_same (Function.update (fun _ ↦ c) s b)]; congr 2; funext m; fin_cases m <;> simp [w, s]
        · rw [htab.2.1]; refine mul_ne_zero ?_ (by simpa [w] using hlin_c)
          convert hg0 using 1; show _ = eval (fun _ : Fin 4 ↦ c) (pderiv 0 G)
          rw [← hG0_same (fun _ ↦ c)]; congr 2; funext m; fin_cases m <;> simp [w]
        · rw [htab.2.2.1]; refine mul_ne_zero ?_ (by simpa [w] using hlin_c)
          convert hg0 using 1; show _ = eval (fun _ : Fin 4 ↦ c) (pderiv 0 G)
          rw [← hG0_same (fun _ ↦ c)]; congr 2; funext m; fin_cases m <;> simp [w]
        · rw [htab.2.2.2]; refine mul_ne_zero ?_ (by simpa [w] using hlin_c)
          rw [hDs_ev] at hDs_b; convert hDs_b using 1
          rw [← hG0_same (Function.update (fun _ ↦ c) 1 b)]; congr 2; funext m; fin_cases m <;> simp [w]
      · rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
        · rw [htab.1]; refine mul_ne_zero ?_ (by simpa [w] using hlin_c)
          rw [hD0_ev] at hD0_b; convert hD0_b using 1
          rw [← hG0_same (Function.update (fun _ ↦ c) s b)]; congr 2; funext m; fin_cases m <;> simp [w, s]
        · rw [htab.2.1]; refine mul_ne_zero ?_ (by simpa [w] using hlin_c)
          convert hg0 using 1; show _ = eval (fun _ : Fin 4 ↦ c) (pderiv 0 G)
          rw [← hG0_same (fun _ ↦ c)]; congr 2; funext m; fin_cases m <;> simp [w]
        · rw [htab.2.2.1]; refine mul_ne_zero ?_ (by simpa [w] using hlin_c)
          rw [hDs_ev] at hDs_b; convert hDs_b using 1
          rw [← hG0_same (Function.update (fun _ ↦ c) 1 b)]; congr 2; funext m; fin_cases m <;> simp [w]
        · rw [htab.2.2.2]; refine mul_ne_zero ?_ (by simpa [w] using hlin_c)
          convert hg0 using 1; show _ = eval (fun _ : Fin 4 ↦ c) (pderiv 0 G)
          rw [← hG0_same (fun _ ↦ c)]; congr 2; funext m; fin_cases m <;> simp [w]
    refine ⟨w, hpd0_r, ?_⟩
    -- Exact root shift formula: for any `y` with `y 0 = 0`, `-G(y)/∂_0 G(y) = c - G(update y 0 c) / ∂_0 G(y)`!
    have hroot_shift (y : Fin 4 → K) (hy0 : y 0 = 0) (hd : eval y (pderiv 0 G) ≠ 0) :
        -eval y G / eval y (pderiv 0 G) = c - eval (Function.update y 0 c) G / eval y (pderiv 0 G) := by
      have hlin := eval_update_of_degreeOf_le_one (hGMA 0) y c
      rw [← hy0, Function.update_eq_self] at hlin
      field_simp [hd]; linear_combination hlin
    have hG_shift_s : eval (Function.update (fun _ ↦ c) s b) G = gs * (b - c) := by
      have e1 := eval_update_of_degreeOf_le_one (hGMA s) (fun _ ↦ c) b
      have e2 := eval_update_of_degreeOf_le_one (hGMA s) (fun _ ↦ c) c
      rw [Function.update_eq_self, hGdiag c] at e2; linear_combination e1 - e2
    have hG_shift_1 : eval (Function.update (fun _ ↦ c) 1 b) G = g1 * (b - c) := by
      have e1 := eval_update_of_degreeOf_le_one (hGMA 1) (fun _ ↦ c) b
      have e2 := eval_update_of_degreeOf_le_one (hGMA 1) (fun _ ↦ c) c
      rw [Function.update_eq_self, hGdiag c] at e2; linear_combination e1 - e2
    set u0 := -gs * (b - c) / D0.eval b
    set us := -g1 * (b - c) / Ds.eval b
    have ht_eq (r : Fin 4) : -eval (wSliceK0 w r 0) f / eval (wSliceK0 w r 0) (pderiv 0 f) =
        -eval (wSliceK0 w r 0) G / eval (wSliceK0 w r 0) (pderiv 0 G) := by
      rw [hpd0_f, hf, map_mul, map_mul]
      have hlin_r : eval (wSliceK0 w r 0) (C α + C β * X q) = α + β * c := by
        simp only [map_add, map_mul, eval_C, eval_X]
        rcases hq with rfl | rfl <;> rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
        · rw [htab.1]; simp [w]
        · rw [htab.2.1]; simp [w]
        · rw [htab.2.2.1]; simp [w]
        · rw [htab.2.2.2]; simp [w]
        · rw [htab.1]; simp [w]
        · rw [htab.2.1]; simp [w]
        · rw [htab.2.2.1]; simp [w]
        · rw [htab.2.2.2]; simp [w]
      rw [hlin_r, ← neg_mul, mul_div_mul_right _ _ hlin_c]
    have ht_vec : (fun r : Fin 4 ↦ -eval (wSliceK0 w r 0) f / eval (wSliceK0 w r 0) (pderiv 0 f)) =
        Function.update (Function.update (fun _ ↦ c) 0 (c + u0)) s (c + us) := by
      funext r; rw [ht_eq r]
      have hG0_nz : eval (wSliceK0 w r 0) (pderiv 0 G) ≠ 0 := by
        have h1 := hpd0_r r; rw [hpd0_f, map_mul] at h1; exact left_ne_zero_of_mul h1
      rw [hroot_shift (wSliceK0 w r 0) rfl hG0_nz]
      rcases hq with rfl | rfl
      · rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
        · rw [htab.1]
          have hupd : Function.update (![0, w 0, w 1, w 2] : Fin 4 → K) 0 c = Function.update (fun _ ↦ c) s b := by
            funext m; fin_cases m <;> simp [w, s]
          have hden : eval (![0, w 0, w 1, w 2] : Fin 4 → K) (pderiv 0 G) = D0.eval b := by
            rw [hD0_ev, ← hG0_same (Function.update (fun _ ↦ c) s b)]; congr 2; funext m; fin_cases m <;> simp [w, s]
          rw [hupd, hden, hG_shift_s]; simp [s, u0]; ring
        · rw [htab.2.1]
          have hupd : Function.update (![0, w 0, w 3, w 4] : Fin 4 → K) 0 c = fun _ ↦ c := by
            funext m; fin_cases m <;> simp [w]
          rw [hupd, hGdiag c, zero_div, sub_zero]; simp [s]
        · rw [htab.2.2.1]
          have hupd : Function.update (![0, w 1, w 3, w 5] : Fin 4 → K) 0 c = fun _ ↦ c := by
            funext m; fin_cases m <;> simp [w]
          rw [hupd, hGdiag c, zero_div, sub_zero]; simp [s]
        · rw [htab.2.2.2]
          have hupd : Function.update (![0, w 2, w 4, w 5] : Fin 4 → K) 0 c = Function.update (fun _ ↦ c) 1 b := by
            funext m; fin_cases m <;> simp [w]
          have hden : eval (![0, w 2, w 4, w 5] : Fin 4 → K) (pderiv 0 G) = Ds.eval b := by
            rw [hDs_ev, ← hG0_same (Function.update (fun _ ↦ c) 1 b)]; congr 2; funext m; fin_cases m <;> simp [w]
          rw [hupd, hden, hG_shift_1]; simp [s, us]; ring
      · rcases fin4_cases_ex r with rfl | rfl | rfl | rfl
        · rw [htab.1]
          have hupd : Function.update (![0, w 0, w 1, w 2] : Fin 4 → K) 0 c = Function.update (fun _ ↦ c) s b := by
            funext m; fin_cases m <;> simp [w, s]
          have hden : eval (![0, w 0, w 1, w 2] : Fin 4 → K) (pderiv 0 G) = D0.eval b := by
            rw [hD0_ev, ← hG0_same (Function.update (fun _ ↦ c) s b)]; congr 2; funext m; fin_cases m <;> simp [w, s]
          rw [hupd, hden, hG_shift_s]; simp [s, u0]; ring
        · rw [htab.2.1]
          have hupd : Function.update (![0, w 0, w 3, w 4] : Fin 4 → K) 0 c = fun _ ↦ c := by
            funext m; fin_cases m <;> simp [w]
          rw [hupd, hGdiag c, zero_div, sub_zero]; simp [s]
        · rw [htab.2.2.1]
          have hupd : Function.update (![0, w 1, w 3, w 5] : Fin 4 → K) 0 c = Function.update (fun _ ↦ c) 1 b := by
            funext m; fin_cases m <;> simp [w]
          have hden : eval (![0, w 1, w 3, w 5] : Fin 4 → K) (pderiv 0 G) = Ds.eval b := by
            rw [hDs_ev, ← hG0_same (Function.update (fun _ ↦ c) 1 b)]; congr 2; funext m; fin_cases m <;> simp [w]
          rw [hupd, hden, hG_shift_1]; simp [s, us]; ring
        · rw [htab.2.2.2]
          have hupd : Function.update (![0, w 2, w 4, w 5] : Fin 4 → K) 0 c = fun _ ↦ c := by
            funext m; fin_cases m <;> simp [w]
          rw [hupd, hGdiag c, zero_div, sub_zero]; simp [s]
    rw [ht_vec, hf, map_mul]
    refine mul_ne_zero ?_ ?_
    · -- 2-variable exact Taylor expansion of `G` in `(0, s)` around `fun _ ↦ c`:
      have hlin_upd {Q : MvPolynomial (Fin 4) K} {m : Fin 4} (hM : Q.degreeOf m ≤ 1) (y : Fin 4 → K) (d : K) :
          eval (Function.update y m (y m + d)) Q = eval y Q + d * eval y (pderiv m Q) := by
        have e1 := eval_update_of_degreeOf_le_one hM y (y m + d)
        have e2 := eval_update_of_degreeOf_le_one hM y (y m)
        rw [Function.update_eq_self] at e2; linear_combination e1 - e2
      have t1 := hlin_upd (hGMA s) (Function.update (fun _ ↦ c) 0 (c + u0)) us
      have t2a := hlin_upd (hGMA 0) (fun _ ↦ c) u0
      have t2b := hlin_upd ((degreeOf_pderiv_le_ex G s 0).trans (hGMA 0)) (fun _ ↦ c) u0
      simp only [Function.update_of_ne hs_ne0] at t1
      have hG_uv : eval (Function.update (Function.update (fun _ ↦ c) 0 (c + u0)) s (c + us)) G =
          g0 * u0 + gs * us + g0s * u0 * us := by
        have hc0 := hGdiag c; linear_combination t1 + t2a + us * t2b + hc0
      rw [hG_uv]
      have hval_eq : g0 * u0 + gs * us + g0s * u0 * us = (b - c) * Φq.eval b / (D0.eval b * Ds.eval b) := by
        dsimp only [u0, us, Φq]
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
          Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hD0_b, hDs_b]; ring
      rw [hval_eq]
      exact div_ne_zero (mul_ne_zero hbc_ne hΦq_b) (mul_ne_zero hD0_b hDs_b)
    · simp only [map_add, map_mul, eval_C, eval_X, Function.update_of_ne hs_neq.symm,
        Function.update_of_ne hq_ne0]; exact hlin_c

/-! ### Section 5: Unified Master Exclusion (`not_omegaZeroOnPin_active_of_topA_ne`) -/

/-- **UNIFIED MASTER EXCLUSION (`not_omegaZeroOnPin_active_of_topA_ne`)**:
For ANY `AllDegCandidate P` with `layerPoly P = 0` and `topA P ≢ 0`:
if some slot with `pderiv m topA ≢ 0` has `OmegaZeroOnPin P Finset.univ m`, AND every slot with
nonzero `diagTaylor1Vec` has `OmegaZeroOnPin P Finset.univ m`, then `False`! -/
theorem not_omegaZeroOnPin_active_of_topA_ne [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hOm_ex : ∃ m : Fin 4, (∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0) ∧ OmegaZeroOnPin P Finset.univ m)
    (hOm_active : ∀ m : Fin 4, (∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0) →
      OmegaZeroOnPin P Finset.univ m) : False := by
  classical
  have hMA := h.multiAffine
  by_cases hK4 : ∀ m₁ m₂ : Fin 4, m₁ ≠ m₂ → TopAPartner P m₁ m₂
  · -- **Case 1 (`K4`):** `IndetBlowup.not_pinComb_K4`!
    obtain ⟨m, _, hOm_m⟩ := hOm_ex
    have hOm0 : OmegaZeroOnPin P Finset.univ 0 := by
      by_cases hm : m = 0
      · subst hm; exact hOm_m
      · exact omegaZeroOnPin_partner_closure hMA (hK4 m 0 hm) hOm_m
    exact not_pinComb_K4 h htopA_ne hK4 hOm0
  · -- **Case 2 (NOT `K4`):** Apply global trichotomy!
    push Not at hK4
    rcases global_nonK4_trichotomy hMA hL htopA_ne hK4 with
      ⟨a, b, hab, hsub_ab⟩ | ⟨q, hno_pair, hsep_q⟩
    · -- **Case 2a:** `topA = (X a - X b) * HA` globally for `a < b`!
      by_cases hdiag_a : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) a ≠ 0
      · -- **Subcase 2a-I (Order 1: `HA(c, c) ≢ 0`):** BOTH `a, b` are active -> `topB = (X a - X b) * HB`!
        have hOm_a : OmegaZeroOnPin P Finset.univ a := hOm_active a hdiag_a
        have hHA_ne : ∃ x₀ x₁ x₂ : K, pderiv a (topA P x₀ x₁ x₂) ≠ 0 := by
          obtain ⟨x₀, x₁, x₂, x₃, hne⟩ := hdiag_a
          exact ⟨x₀, x₁, x₂, fun h0 ↦ hne (by unfold diagTaylor1Vec; rw [h0, map_zero])⟩
        have hfact_ab := topB_factor_of_topA_factor_and_omegaZero hMA (ne_of_lt hab) hsub_ab hHA_ne hOm_a
        -- Helper: `(0, 1)` -> `fourFace_k0_false` (2nd disjunct); `(0, 2)` / `(0, 3)` -> `fourFace_k0_false` (1st disjunct);
        -- `(1, 2)` -> `fourFace_k2_false`; `(1, 3)` and `(2, 3)` -> `revPoly` to `(0, 2)` and `(0, 1)`!
        have hpair02 : ∀ {Q : MvPolynomial (Vertex 4) K}, AllDegCandidate Q → layerPoly Q = 0 →
            (∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 0 = y 2 → eval y (topA Q x₀ x₁ x₂) = 0) →
            (∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA Q x₀ x₁ x₂) 0 ≠ 0) →
            OmegaZeroOnPin Q Finset.univ 0 → False := by
          intro Q hQ hQL hsub02 hdiag0 hOm0
          obtain ⟨x₀, x₁, x₂, c, hc⟩ := hdiag0
          obtain ⟨H, hH0, hH2, _, htopA_eq⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topA hQ.multiAffine x₀ x₁ x₂)
            (by decide : (0 : Fin 4) ≠ 2) (fun y hy ↦ hsub02 x₀ x₁ x₂ y hy.symm)
          have hpd0 : pderiv (0 : Fin 4) (topA Q x₀ x₁ x₂) = H := by
            rw [htopA_eq, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hH0, smul_zero, zero_add]; simp [pderiv_X]
          have hHc : eval (fun _ ↦ c) H ≠ 0 := by unfold diagTaylor1Vec at hc; rwa [hpd0] at hc
          obtain ⟨w, hw1, hw2⟩ := wSliceK0_witness_02 hH0 hH2 htopA_eq hHc
          exact fourFace_k0_false hQ hQL ⟨x₀, x₁, x₂, c, hc⟩ hOm0 (Or.inl ⟨x₀, x₁, x₂, w, hw1, hw2⟩)
        fin_cases a <;> fin_cases b
        all_goals (try exact absurd hab (by decide))
        · -- `(0, 1)`:
          exact fourFace_k0_false h hL hdiag_a hOm_a (Or.inr hfact_ab)
        · -- `(0, 2)`:
          exact hpair02 h hL hsub_ab hdiag_a hOm_a
        · -- `(0, 3)`:
          obtain ⟨x₀, x₁, x₂, c, hc⟩ := hdiag_a
          obtain ⟨H, hH0, hH3, _, htopA_eq⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topA hMA x₀ x₁ x₂)
            (by decide : (0 : Fin 4) ≠ 3) (fun y hy ↦ hsub_ab x₀ x₁ x₂ y hy.symm)
          have hpd0 : pderiv (0 : Fin 4) (topA P x₀ x₁ x₂) = H := by
            rw [htopA_eq, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hH0, smul_zero, zero_add]; simp [pderiv_X]
          have hHc : eval (fun _ ↦ c) H ≠ 0 := by
            change eval (fun _ ↦ c) (pderiv (0 : Fin 4) (topA P x₀ x₁ x₂)) ≠ 0 at hc
            rwa [hpd0] at hc
          obtain ⟨w, hw1, hw2⟩ := wSliceK0_witness_03 hH0 hH3 htopA_eq hHc
          exact fourFace_k0_false h hL ⟨x₀, x₁, x₂, c, hc⟩ hOm_a (Or.inl ⟨x₀, x₁, x₂, w, hw1, hw2⟩)
        · -- `(1, 2)`:
          exact fourFace_k2_false h hfact_ab hdiag_a
        · -- `(1, 3)` -> `revPoly` to `(0, 2)` (`rev4 3 = 0, rev4 1 = 2`)!
          have hdiag_3 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 3 ≠ 0 := by
            obtain ⟨x₀, x₁, x₂, x₃, hc⟩ := hdiag_a
            obtain ⟨HA, _, hHA1, hHA3, _, _, htopA_eq, _⟩ := hfact_ab x₀ x₁ x₂
            change HA.degreeOf 1 = 0 at hHA1; change HA.degreeOf 3 = 0 at hHA3
            change topA P x₀ x₁ x₂ = (X 1 - X 3) * HA at htopA_eq
            change eval (fun _ ↦ x₃) (pderiv (1 : Fin 4) (topA P x₀ x₁ x₂)) ≠ 0 at hc
            refine ⟨x₀, x₁, x₂, x₃, ?_⟩
            unfold diagTaylor1Vec; rw [htopA_eq] at hc ⊢
            have hd1 : pderiv (1 : Fin 4) ((X 1 - X 3) * HA) = HA := by
              rw [Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hHA1, smul_zero, zero_add]; simp [pderiv_X]
            have hd3 : pderiv (3 : Fin 4) ((X 1 - X 3) * HA) = -HA := by
              rw [Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hHA3, smul_zero, zero_add]; simp [pderiv_X]
            rw [hd1] at hc; rw [hd3, map_neg, neg_ne_zero]; exact hc
          have hOm_3 : OmegaZeroOnPin P Finset.univ 3 := hOm_active 3 hdiag_3
          refine hpair02 (allDegCandidate_revPoly h) (layerPoly_revPoly hL) ?_ ?_ ?_
          · intro x₀ x₁ x₂ y hy; rw [eval_topA_revPoly]
            exact hsub_ab x₀ x₁ x₂ (y ∘ rev4) (by simp [show rev4 1 = 2 by decide, show rev4 3 = 0 by decide, hy.symm])
          · obtain ⟨x₀, x₁, x₂, x₃, hc⟩ := hdiag_3
            exact ⟨x₀, x₁, x₂, x₃, by rw [diagTaylor1Vec_topA_revPoly hMA, show rev4 0 = 3 by decide]; exact hc⟩
          · simpa [show rev4 3 = 0 by decide] using omegaZeroOnPin_univ_revPoly hOm_3
        · -- `(2, 3)` -> `revPoly` to `(0, 1)` (`rev4 3 = 0, rev4 2 = 1`)!
          have hdiag_3 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 3 ≠ 0 := by
            obtain ⟨x₀, x₁, x₂, x₃, hc⟩ := hdiag_a
            obtain ⟨HA, _, hHA2, hHA3, _, _, htopA_eq, _⟩ := hfact_ab x₀ x₁ x₂
            change HA.degreeOf 2 = 0 at hHA2; change HA.degreeOf 3 = 0 at hHA3
            change topA P x₀ x₁ x₂ = (X 2 - X 3) * HA at htopA_eq
            change eval (fun _ ↦ x₃) (pderiv (2 : Fin 4) (topA P x₀ x₁ x₂)) ≠ 0 at hc
            refine ⟨x₀, x₁, x₂, x₃, ?_⟩
            unfold diagTaylor1Vec; rw [htopA_eq] at hc ⊢
            have hd2 : pderiv (2 : Fin 4) ((X 2 - X 3) * HA) = HA := by
              rw [Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hHA2, smul_zero, zero_add]; simp [pderiv_X]
            have hd3 : pderiv (3 : Fin 4) ((X 2 - X 3) * HA) = -HA := by
              rw [Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hHA3, smul_zero, zero_add]; simp [pderiv_X]
            rw [hd2] at hc; rw [hd3, map_neg, neg_ne_zero]; exact hc
          have hOm_3 : OmegaZeroOnPin P Finset.univ 3 := hOm_active 3 hdiag_3
          refine fourFace_k0_false (allDegCandidate_revPoly h) (layerPoly_revPoly hL) ?_ ?_ (Or.inr ?_)
          · obtain ⟨x₀, x₁, x₂, x₃, hc⟩ := hdiag_3
            exact ⟨x₀, x₁, x₂, x₃, by rw [diagTaylor1Vec_topA_revPoly hMA, show rev4 0 = 3 by decide]; exact hc⟩
          · simpa [show rev4 3 = 0 by decide] using omegaZeroOnPin_univ_revPoly hOm_3
          · intro x₀ x₁ x₂
            obtain ⟨HA, HB, hHA2, hHA3, hHB2, hHB3, htopA_eq, htopB_eq⟩ := hfact_ab x₀ x₁ x₂
            change HA.degreeOf 2 = 0 at hHA2; change HA.degreeOf 3 = 0 at hHA3
            change HB.degreeOf 2 = 0 at hHB2; change HB.degreeOf 3 = 0 at hHB3
            change topA P x₀ x₁ x₂ = (X 2 - X 3) * HA at htopA_eq
            change topB P x₀ x₁ x₂ = (X 2 - X 3) * HB at htopB_eq
            have hrev_deg0 (Q : MvPolynomial (Fin 4) K) (h2 : Q.degreeOf 2 = 0) (h3 : Q.degreeOf 3 = 0) :
                (-(rename rev4 Q)).degreeOf 0 = 0 ∧ (-(rename rev4 Q)).degreeOf 1 = 0 := by
              have hrev4_inj : Function.Injective rev4 := fun u v h ↦ by have := congrArg rev4 h; simpa [rev4_rev4] using this
              have hmap_apply (d : Fin 4 →₀ ℕ) (m : Fin 4) : d.mapDomain rev4 (rev4 m) = d m := by
                induction d using Finsupp.induction with
                | zero => simp
                | single_add a' b' f' _ _ ih =>
                  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih,
                    Finsupp.single_apply, Finsupp.single_apply]
                  congr 1; by_cases ha : a' = m
                  · subst ha; simp
                  · simp [ha, hrev4_inj.ne ha]
              have hmap_inv (d : Fin 4 →₀ ℕ) : (d.mapDomain rev4).mapDomain rev4 = d := by
                ext i; conv_lhs => rw [← rev4_rev4 i]
                rw [hmap_apply, hmap_apply]
              have hdeg (i : Fin 4) (hi : Q.degreeOf (rev4 i) = 0) : (rename rev4 Q).degreeOf i = 0 := by
                rw [degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun d hd ↦ ?_
                rw [mem_support_iff] at hd
                have hne : Q.coeff (d.mapDomain rev4) ≠ 0 := by
                  intro h0; apply hd; rw [MvPolynomial.coeff_rename_eq_zero]; intro d' hd'
                  have hdd : d' = d.mapDomain rev4 := by rw [← hd', hmap_inv]
                  rw [hdd]; exact h0
                have hle := (monomial_le_degreeOf (rev4 i) (mem_support_iff.mpr hne)).trans hi.le
                have hat : d.mapDomain rev4 (rev4 i) = d i := hmap_apply d i
                omega
              have hneg_deg (R : MvPolynomial (Fin 4) K) (m : Fin 4) : (-R).degreeOf m = R.degreeOf m := by
                simp [degreeOf_eq_sup]
              exact ⟨by rw [hneg_deg]; exact hdeg 0 h3, by rw [hneg_deg]; exact hdeg 1 h2⟩
            refine ⟨-(rename rev4 HA), -(rename rev4 HB), (hrev_deg0 HA hHA2 hHA3).1, (hrev_deg0 HA hHA2 hHA3).2,
              (hrev_deg0 HB hHB2 hHB3).1, (hrev_deg0 HB hHB2 hHB3).2, ?_, ?_⟩
            · rw [topA_revPoly_eq, htopA_eq, map_mul, map_sub, rename_X, rename_X,
                show rev4 2 = 1 by decide, show rev4 3 = 0 by decide]; ring
            · rw [topB_revPoly_eq, htopB_eq, map_mul, map_sub, rename_X, rename_X,
                show rev4 2 = 1 by decide, show rev4 3 = 0 by decide]; ring
      · -- **Subcase 2a-II (Order 2: `HA(c, c) ≡ 0`):** `topA = λ * (X a - X b) * (X c - X d)` (`K2K2`)!
        push Not at hdiag_a
        have hex_cd : ∃ c d : Fin 4, c < d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b := by
          clear * - hab; revert a b hab; decide
        obtain ⟨c, d, hcd, hca, hcb, hda, hdb⟩ := hex_cd
        have htopA_k2k2 (x₀ x₁ x₂ : K) : ∃ lam : K, topA P x₀ x₁ x₂ = C lam * (X a - X b) * (X c - X d) := by
          obtain ⟨HA, hHAa, hHAb, hHAMA, htopA_eq⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topA hMA x₀ x₁ x₂)
            (ne_of_lt hab) (fun y hy ↦ hsub_ab x₀ x₁ x₂ y hy.symm)
          have hpdA : pderiv a (topA P x₀ x₁ x₂) = HA := by
            rw [htopA_eq, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hHAa, smul_zero, zero_add]
            simp [pderiv_X, (ne_of_lt hab).symm]
          have hHdiag : ∀ t : K, eval (fun _ ↦ t) HA = 0 := fun t ↦ by
            have := hdiag_a x₀ x₁ x₂ t; unfold diagTaylor1Vec at this; rwa [hpdA] at this
          obtain ⟨lam, hHA_eq⟩ := mv_bivar_diag_vanish hHAMA (ne_of_lt hab) hca.symm hda.symm
            hcb.symm hdb.symm (ne_of_lt hcd) hHAa hHAb hHdiag
          exact ⟨lam, by rw [htopA_eq, hHA_eq]; ring⟩
        have hsub_cd : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y c = y d → eval y (topA P x₀ x₁ x₂) = 0 := by
          intro x₀ x₁ x₂ y hy; obtain ⟨lam, heq⟩ := htopA_k2k2 x₀ x₁ x₂; rw [heq]; simp [hy]
        obtain ⟨x₀₀, x₁₀, x₂₀, hAne0⟩ := id htopA_ne
        obtain ⟨lam0, hlam0_eq⟩ := htopA_k2k2 x₀₀ x₁₀ x₂₀
        have hlam0_ne : lam0 ≠ 0 := fun h0 ↦ hAne0 (by rw [hlam0_eq, h0, map_zero, zero_mul, zero_mul])
        have hpart_ab : TopAPartner P a b := by
          refine ⟨ne_of_lt hab, x₀₀, x₁₀, x₂₀, fun h0 ↦ ?_⟩
          have hev := congrArg (eval (Function.update (fun _ : Fin 4 ↦ (0 : K)) c 1)) h0
          rw [hlam0_eq] at hev
          have hpda : pderiv a (C lam0 * (X a - X b) * (X c - X d)) = C lam0 * (X c - X d) := by
            rw [mul_assoc, pderiv_C_mul', Derivation.leibniz, map_sub, pderiv_X, pderiv_X,
              map_sub, pderiv_X, pderiv_X]; simp [(ne_of_lt hab).symm, hca, hda, smul_eq_mul]
          have hpdb : pderiv b (C lam0 * (X a - X b) * (X c - X d)) = -(C lam0 * (X c - X d)) := by
            rw [mul_assoc, pderiv_C_mul', Derivation.leibniz, map_sub, pderiv_X, pderiv_X,
              map_sub, pderiv_X, pderiv_X]; simp [ne_of_lt hab, hcb, hdb, smul_eq_mul]; ring
          have hpdab : pderiv a (pderiv b (C lam0 * (X a - X b) * (X c - X d))) = 0 := by
            rw [hpdb, map_neg, pderiv_C_mul', map_sub, pderiv_X, pderiv_X]; simp [hca, hda]
          rw [hpdab, hpda, hpdb] at hev
          simp only [map_mul, map_neg, map_sub, eval_C, eval_X, map_zero, mul_zero,
            Function.update_self, Function.update_of_ne hcd.ne.symm, sub_zero, mul_one,
            mul_neg, neg_eq_zero, mul_self_eq_zero] at hev
          exact hlam0_ne hev
        have hpart_cd : TopAPartner P c d := by
          refine ⟨ne_of_lt hcd, x₀₀, x₁₀, x₂₀, fun h0 ↦ ?_⟩
          have hev := congrArg (eval (Function.update (fun _ : Fin 4 ↦ (0 : K)) a 1)) h0
          rw [hlam0_eq] at hev
          have hpdc : pderiv c (C lam0 * (X a - X b) * (X c - X d)) = C lam0 * (X a - X b) := by
            rw [mul_assoc, pderiv_C_mul', Derivation.leibniz, map_sub, pderiv_X, pderiv_X,
              map_sub, pderiv_X, pderiv_X]; simp [(ne_of_lt hcd).symm, hca.symm, hcb.symm, smul_eq_mul]
          have hpdd : pderiv d (C lam0 * (X a - X b) * (X c - X d)) = -(C lam0 * (X a - X b)) := by
            rw [mul_assoc, pderiv_C_mul', Derivation.leibniz, map_sub, pderiv_X, pderiv_X,
              map_sub, pderiv_X, pderiv_X]; simp [ne_of_lt hcd, hda.symm, hdb.symm, smul_eq_mul]; ring
          have hpdcd : pderiv c (pderiv d (C lam0 * (X a - X b) * (X c - X d))) = 0 := by
            rw [hpdd, map_neg, pderiv_C_mul', map_sub, pderiv_X, pderiv_X]; simp [hca.symm, hcb.symm]
          rw [hpdcd, hpdc, hpdd] at hev
          simp only [map_mul, map_neg, map_sub, eval_C, eval_X, map_zero, mul_zero,
            Function.update_self, Function.update_of_ne hab.ne.symm, sub_zero, mul_one,
            mul_neg, neg_eq_zero, mul_self_eq_zero] at hev
          exact hlam0_ne hev
        obtain ⟨m_ex, _, hOm_ex_m⟩ := hOm_ex
        -- Close all 3 `K2K2` pairings `{0,1}|{2,3}`, `{0,2}|{1,3}`, `{0,3}|{1,2}`!
        have hclose_01_23 (h01 : TopAPartner P 0 1) (h23 : TopAPartner P 2 3)
            (hs01 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 0 = y 1 → eval y (topA P x₀ x₁ x₂) = 0)
            (hs23 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 2 = y 3 → eval y (topA P x₀ x₁ x₂) = 0) : False := by
          have hsub3 : ∀ (m mp k : Fin 4), cfg_K2K2_01_23.activeSlot m = true → cfg_K2K2_01_23.activeSlot mp = true →
              cfg_K2K2_01_23.partner m mp = true → k ≠ m → cfg_K2K2_01_23.partner m k = false →
              ∃ (k₀ : Fin 5) (m_use : Fin 4), (m_use = m ∨ m_use = mp) ∧
                (cfg_K2K2_01_23.activeSlot (slotOfFace (k₀.succAbove k) (k₀.succAbove m_use)) = false ∨
                 cfg_K2K2_01_23.partner (slotOfFace (k₀.succAbove k) k₀) (slotOfFace (k₀.succAbove k) (k₀.succAbove m_use)) = true) := by
            decide
          have hpart : ∀ m₁ m₂ : Fin 4, cfg_K2K2_01_23.partner m₁ m₂ = true → TopAPartner P m₁ m₂ := by
            intro m₁ m₂ hp
            have hdisj : (m₁ = 0 ∧ m₂ = 1) ∨ (m₁ = 1 ∧ m₂ = 0) ∨ (m₁ = 2 ∧ m₂ = 3) ∨ (m₁ = 3 ∧ m₂ = 2) := by
              revert m₁ m₂ hp; decide
            rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h01
            · exact topAPartner_symm h01
            · exact h23
            · exact topAPartner_symm h23
          have hall_act : ∀ m : Fin 4, cfg_K2K2_01_23.activeSlot m = true := by decide
          obtain ⟨p, m', _, hZpm'⟩ := exists_pair21_of_omegaZeroOnPin_univ h cfg_K2K2_01_23.activeSlot
            cfg_K2K2_01_23.partner (by decide) hpart (fun m hm ↦ by exfalso; revert m hm; decide)
            hsub3 htopA_ne ⟨m_ex, hall_act m_ex, hOm_ex_m⟩
          fin_cases m'
          · exact not_pinComb_K2K2_01_23_of_slot0 h htopA_ne h01 h23 hs01 hs23 ⟨p, hZpm'⟩
          · exact not_pinComb_K2K2_01_23_of_slot0 h htopA_ne h01 h23 hs01 hs23
              ⟨p, omegaZeroOnPin_partner_closure hMA (topAPartner_symm h01) hZpm'⟩
          · have hZ3 : ZOf P p 3 := omegaZeroOnPin_partner_closure hMA h23 hZpm'
            have hZR0 : ZOf (revPoly P) (revPair21 p) 0 := by simpa [show rev4 3 = 0 by decide] using ZOf_revPoly hZ3
            exact not_pinComb_K2K2_01_23_of_slot0 (allDegCandidate_revPoly h)
              ⟨x₀₀, x₁₀, x₂₀, fun h0 ↦ hAne0 (by rw [topA_revPoly_eq] at h0; exact MvPolynomial.rename_injective rev4 (fun u v h ↦ by have := congrArg rev4 h; simpa [rev4_rev4] using this) (by simpa using h0))⟩
              (by simpa [show rev4 3 = 0 by decide, show rev4 2 = 1 by decide] using topAPartner_revPoly (topAPartner_symm h23))
              (by simpa [show rev4 1 = 2 by decide, show rev4 0 = 3 by decide] using topAPartner_revPoly (topAPartner_symm h01))
              (fun x₀ x₁ x₂ y hy ↦ by rw [eval_topA_revPoly]; exact hs23 x₀ x₁ x₂ (y ∘ rev4) (by simp [show rev4 2 = 1 by decide, show rev4 3 = 0 by decide, hy.symm]))
              (fun x₀ x₁ x₂ y hy ↦ by rw [eval_topA_revPoly]; exact hs01 x₀ x₁ x₂ (y ∘ rev4) (by simp [show rev4 0 = 3 by decide, show rev4 1 = 2 by decide, hy.symm]))
              ⟨revPair21 p, hZR0⟩
          · have hZR0 : ZOf (revPoly P) (revPair21 p) 0 := by simpa [show rev4 3 = 0 by decide] using ZOf_revPoly hZpm'
            exact not_pinComb_K2K2_01_23_of_slot0 (allDegCandidate_revPoly h)
              ⟨x₀₀, x₁₀, x₂₀, fun h0 ↦ hAne0 (by rw [topA_revPoly_eq] at h0; exact MvPolynomial.rename_injective rev4 (fun u v h ↦ by have := congrArg rev4 h; simpa [rev4_rev4] using this) (by simpa using h0))⟩
              (by simpa [show rev4 3 = 0 by decide, show rev4 2 = 1 by decide] using topAPartner_revPoly (topAPartner_symm h23))
              (by simpa [show rev4 1 = 2 by decide, show rev4 0 = 3 by decide] using topAPartner_revPoly (topAPartner_symm h01))
              (fun x₀ x₁ x₂ y hy ↦ by rw [eval_topA_revPoly]; exact hs23 x₀ x₁ x₂ (y ∘ rev4) (by simp [show rev4 2 = 1 by decide, show rev4 3 = 0 by decide, hy.symm]))
              (fun x₀ x₁ x₂ y hy ↦ by rw [eval_topA_revPoly]; exact hs01 x₀ x₁ x₂ (y ∘ rev4) (by simp [show rev4 0 = 3 by decide, show rev4 1 = 2 by decide, hy.symm]))
              ⟨revPair21 p, hZR0⟩
        have hclose_02_13 (h02 : TopAPartner P 0 2) (h13 : TopAPartner P 1 3)
            (hs02 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 0 = y 2 → eval y (topA P x₀ x₁ x₂) = 0)
            (hs13 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 1 = y 3 → eval y (topA P x₀ x₁ x₂) = 0) : False := by
          have hsub3 : ∀ (m mp k : Fin 4), cfg_K2K2_02_13.activeSlot m = true → cfg_K2K2_02_13.activeSlot mp = true →
              cfg_K2K2_02_13.partner m mp = true → k ≠ m → cfg_K2K2_02_13.partner m k = false →
              ∃ (k₀ : Fin 5) (m_use : Fin 4), (m_use = m ∨ m_use = mp) ∧
                (cfg_K2K2_02_13.activeSlot (slotOfFace (k₀.succAbove k) (k₀.succAbove m_use)) = false ∨
                 cfg_K2K2_02_13.partner (slotOfFace (k₀.succAbove k) k₀) (slotOfFace (k₀.succAbove k) (k₀.succAbove m_use)) = true) := by
            decide
          have hpart : ∀ m₁ m₂ : Fin 4, cfg_K2K2_02_13.partner m₁ m₂ = true → TopAPartner P m₁ m₂ := by
            intro m₁ m₂ hp
            have hdisj : (m₁ = 0 ∧ m₂ = 2) ∨ (m₁ = 2 ∧ m₂ = 0) ∨ (m₁ = 1 ∧ m₂ = 3) ∨ (m₁ = 3 ∧ m₂ = 1) := by
              revert m₁ m₂ hp; decide
            rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h02
            · exact topAPartner_symm h02
            · exact h13
            · exact topAPartner_symm h13
          have hall_act : ∀ m : Fin 4, cfg_K2K2_02_13.activeSlot m = true := by decide
          obtain ⟨p, m', _, hZpm'⟩ := exists_pair21_of_omegaZeroOnPin_univ h cfg_K2K2_02_13.activeSlot
            cfg_K2K2_02_13.partner (by decide) hpart (fun m hm ↦ by exfalso; revert m hm; decide)
            hsub3 htopA_ne ⟨m_ex, hall_act m_ex, hOm_ex_m⟩
          fin_cases m'
          · exact not_pinComb_K2K2_02_13_of_slot0 h htopA_ne h02 h13 hs02 hs13 ⟨p, hZpm'⟩
          · have hZ3 : ZOf P p 3 := omegaZeroOnPin_partner_closure hMA h13 hZpm'
            have hZR0 : ZOf (revPoly P) (revPair21 p) 0 := by simpa [show rev4 3 = 0 by decide] using ZOf_revPoly hZ3
            exact not_pinComb_K2K2_02_13_of_slot0 (allDegCandidate_revPoly h)
              ⟨x₀₀, x₁₀, x₂₀, fun h0 ↦ hAne0 (by rw [topA_revPoly_eq] at h0; exact MvPolynomial.rename_injective rev4 (fun u v h ↦ by have := congrArg rev4 h; simpa [rev4_rev4] using this) (by simpa using h0))⟩
              (by simpa [show rev4 3 = 0 by decide, show rev4 1 = 2 by decide] using topAPartner_revPoly (topAPartner_symm h13))
              (by simpa [show rev4 2 = 1 by decide, show rev4 0 = 3 by decide] using topAPartner_revPoly (topAPartner_symm h02))
              (fun x₀ x₁ x₂ y hy ↦ by rw [eval_topA_revPoly]; exact hs13 x₀ x₁ x₂ (y ∘ rev4) (by simp [show rev4 1 = 2 by decide, show rev4 3 = 0 by decide, hy.symm]))
              (fun x₀ x₁ x₂ y hy ↦ by rw [eval_topA_revPoly]; exact hs02 x₀ x₁ x₂ (y ∘ rev4) (by simp [show rev4 0 = 3 by decide, show rev4 2 = 1 by decide, hy.symm]))
              ⟨revPair21 p, hZR0⟩
          · exact not_pinComb_K2K2_02_13_of_slot0 h htopA_ne h02 h13 hs02 hs13
              ⟨p, omegaZeroOnPin_partner_closure hMA (topAPartner_symm h02) hZpm'⟩
          · have hZR0 : ZOf (revPoly P) (revPair21 p) 0 := by simpa [show rev4 3 = 0 by decide] using ZOf_revPoly hZpm'
            exact not_pinComb_K2K2_02_13_of_slot0 (allDegCandidate_revPoly h)
              ⟨x₀₀, x₁₀, x₂₀, fun h0 ↦ hAne0 (by rw [topA_revPoly_eq] at h0; exact MvPolynomial.rename_injective rev4 (fun u v h ↦ by have := congrArg rev4 h; simpa [rev4_rev4] using this) (by simpa using h0))⟩
              (by simpa [show rev4 3 = 0 by decide, show rev4 1 = 2 by decide] using topAPartner_revPoly (topAPartner_symm h13))
              (by simpa [show rev4 2 = 1 by decide, show rev4 0 = 3 by decide] using topAPartner_revPoly (topAPartner_symm h02))
              (fun x₀ x₁ x₂ y hy ↦ by rw [eval_topA_revPoly]; exact hs13 x₀ x₁ x₂ (y ∘ rev4) (by simp [show rev4 1 = 2 by decide, show rev4 3 = 0 by decide, hy.symm]))
              (fun x₀ x₁ x₂ y hy ↦ by rw [eval_topA_revPoly]; exact hs02 x₀ x₁ x₂ (y ∘ rev4) (by simp [show rev4 0 = 3 by decide, show rev4 2 = 1 by decide, hy.symm]))
              ⟨revPair21 p, hZR0⟩
        have hclose_03_12 (h03 : TopAPartner P 0 3) (h12 : TopAPartner P 1 2)
            (hs03 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 0 = y 3 → eval y (topA P x₀ x₁ x₂) = 0)
            (hs12 : ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y 1 = y 2 → eval y (topA P x₀ x₁ x₂) = 0) : False := by
          have hsub3 : ∀ (m mp k : Fin 4), cfg_K2K2_03_12.activeSlot m = true → cfg_K2K2_03_12.activeSlot mp = true →
              cfg_K2K2_03_12.partner m mp = true → k ≠ m → cfg_K2K2_03_12.partner m k = false →
              ∃ (k₀ : Fin 5) (m_use : Fin 4), (m_use = m ∨ m_use = mp) ∧
                (cfg_K2K2_03_12.activeSlot (slotOfFace (k₀.succAbove k) (k₀.succAbove m_use)) = false ∨
                 cfg_K2K2_03_12.partner (slotOfFace (k₀.succAbove k) k₀) (slotOfFace (k₀.succAbove k) (k₀.succAbove m_use)) = true) := by
            decide
          have hpart : ∀ m₁ m₂ : Fin 4, cfg_K2K2_03_12.partner m₁ m₂ = true → TopAPartner P m₁ m₂ := by
            intro m₁ m₂ hp
            have hdisj : (m₁ = 0 ∧ m₂ = 3) ∨ (m₁ = 3 ∧ m₂ = 0) ∨ (m₁ = 1 ∧ m₂ = 2) ∨ (m₁ = 2 ∧ m₂ = 1) := by
              revert m₁ m₂ hp; decide
            rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h03
            · exact topAPartner_symm h03
            · exact h12
            · exact topAPartner_symm h12
          have hw2l : ∀ m mp : Fin 4, cfg_K2K2_03_12.w2lPartner m = some mp →
              TopAPartner P m mp ∧ ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y m = y mp → eval y (topA P x₀ x₁ x₂) = 0 := by
            intro m mp hw
            have hdisj : (m = 0 ∧ mp = 3) ∨ (m = 3 ∧ mp = 0) ∨ (m = 1 ∧ mp = 2) ∨ (m = 2 ∧ mp = 1) := by
              revert m mp hw; decide
            rcases hdisj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨h03, hs03⟩
            · exact ⟨topAPartner_symm h03, fun x₀ x₁ x₂ y heq ↦ hs03 x₀ x₁ x₂ y heq.symm⟩
            · exact ⟨h12, hs12⟩
            · exact ⟨topAPartner_symm h12, fun x₀ x₁ x₂ y heq ↦ hs12 x₀ x₁ x₂ y heq.symm⟩
          have hall_act : ∀ m : Fin 4, cfg_K2K2_03_12.activeSlot m = true := by decide
          obtain ⟨p, m', _, hZpm'⟩ := exists_pair21_of_omegaZeroOnPin_univ h cfg_K2K2_03_12.activeSlot
            cfg_K2K2_03_12.partner (by decide) hpart (fun m hm ↦ by exfalso; revert m hm; decide)
            hsub3 htopA_ne ⟨m_ex, hall_act m_ex, hOm_ex_m⟩
          fin_cases m'
          · exact auditB_K2K2_03_12 (auditBHyp_of_config' h cfg_K2K2_03_12 rfl htopA_ne ⟨p, hZpm'⟩
              (fun m hm ↦ by exfalso; revert m hm; decide) hpart (by decide) (by decide) hw2l)
          · exact auditB_K2K2_03_12_1 (auditBHyp_of_config' h cfg_K2K2_03_12_1 rfl htopA_ne ⟨p, hZpm'⟩
              (fun m hm ↦ by exfalso; revert m hm; decide) hpart (by decide) (by decide) hw2l)
          · exact auditB_K2K2_03_12_1 (auditBHyp_of_config' h cfg_K2K2_03_12_1 rfl htopA_ne
              ⟨p, omegaZeroOnPin_partner_closure hMA (topAPartner_symm h12) hZpm'⟩
              (fun m hm ↦ by exfalso; revert m hm; decide) hpart (by decide) (by decide) hw2l)
          · exact auditB_K2K2_03_12 (auditBHyp_of_config' h cfg_K2K2_03_12 rfl htopA_ne
              ⟨p, omegaZeroOnPin_partner_closure hMA (topAPartner_symm h03) hZpm'⟩
              (fun m hm ↦ by exfalso; revert m hm; decide) hpart (by decide) (by decide) hw2l)
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
        all_goals (try exact absurd hab (by decide))
        all_goals (try exact absurd hcd (by decide))
        all_goals (try exact absurd rfl hca)
        all_goals (try exact absurd rfl hcb)
        all_goals (try exact absurd rfl hda)
        all_goals (try exact absurd rfl hdb)
        · exact hclose_01_23 hpart_ab hpart_cd hsub_ab hsub_cd
        · exact hclose_02_13 hpart_ab hpart_cd hsub_ab hsub_cd
        · exact hclose_03_12 hpart_ab hpart_cd hsub_ab hsub_cd
        · exact hclose_03_12 hpart_cd hpart_ab hsub_cd hsub_ab
        · exact hclose_02_13 hpart_cd hpart_ab hsub_cd hsub_ab
        · exact hclose_01_23 hpart_cd hpart_ab hsub_cd hsub_ab
    · -- **Case 2b (`K3` on `Fin 4 \ {q}`):** WLOG `q = 2 ∨ q = 3` by `revPoly` -> `fourFace_k0_false` (1st disjunct)!
      have hclose_K3 : ∀ {Q : MvPolynomial (Vertex 4) K}, AllDegCandidate Q → layerPoly Q = 0 →
          (∃ x₀ x₁ x₂ : K, topA Q x₀ x₁ x₂ ≠ 0) →
          (∀ m : Fin 4, (∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA Q x₀ x₁ x₂) m ≠ 0) →
            OmegaZeroOnPin Q Finset.univ m) →
          ∀ q' : Fin 4, (q' = 2 ∨ q' = 3) →
          (∀ a b : Fin 4, a < b → ¬ ∀ (x₀ x₁ x₂ : K) (y : Fin 4 → K), y a = y b → eval y (topA Q x₀ x₁ x₂) = 0) →
          (∀ r : Fin 4, r ≠ q' → ¬ TopAPartner Q q' r) → False := by
        intro Q hQ hQL hQtopA hQact q' hq' hQno_pair hQsep
        -- Pick a generic `(x₀, x₁, x₂)` where `topA Q ≠ 0` AND no pair `a < b` vanishes `topA Q x₀ x₁ x₂`!
        let topA3 (y : Fin 4 → K) : MvPolynomial (Fin 3) K :=
          aeval (fun v : Vertex 4 ↦
            if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
            else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then C (y (lagW3Idx v))
            else 0) (pderiv top4V Q)
        have htopA3_ev (y : Fin 4 → K) (x : Fin 3 → K) : eval x (topA3 y) = eval y (topA Q (x 0) (x 1) (x 2)) := by
          dsimp only [topA3]; rw [eval_aeval_eq, eval_topA]; congr 2; funext v; unfold topProfile; split_ifs <;> simp
        obtain ⟨x₀₀, x₁₀, x₂₀, hAne⟩ := hQtopA
        obtain ⟨y₀, hy₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hAne
        have hT0_ne : topA3 y₀ ≠ 0 := fun h0 ↦ hy₀ (by have := congrArg (eval ![x₀₀, x₁₀, x₂₀]) h0; rw [map_zero, htopA3_ev] at this; exact this)
        have hexR : ∀ p : Fin 4 × Fin 4, ∃ y : Fin 4 → K, (p.1 < p.2 → y p.1 = y p.2 ∧ topA3 y ≠ 0) := by
          intro ⟨a, b⟩; by_cases hab' : a < b
          · have hnp := hQno_pair a b hab'; push Not at hnp
            obtain ⟨x₀, x₁, x₂, y, hyab, hne⟩ := hnp
            refine ⟨y, fun _ ↦ ⟨hyab, fun h0 ↦ hne ?_⟩⟩
            have := congrArg (eval ![x₀, x₁, x₂]) h0; rw [map_zero, htopA3_ev] at this; exact this
          · exact ⟨fun _ ↦ 0, fun h ↦ absurd h hab'⟩
        choose yR hyR using hexR
        let Qall : MvPolynomial (Fin 3) K :=
          topA3 y₀ * ∏ p ∈ Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2), topA3 (yR p)
        have hQall_ne : Qall ≠ 0 := mul_ne_zero hT0_ne
          (Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hyR p (Finset.mem_filter.mp hp).2).2)
        obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQall_ne
        dsimp only [Qall] at hx; simp only [map_mul, map_prod] at hx
        have hf_ne : topA Q (x 0) (x 1) (x 2) ≠ 0 := fun h0 ↦
          left_ne_zero_of_mul hx (by rw [htopA3_ev, h0, map_zero])
        have hno_pair_x : ∀ a b : Fin 4, a < b → ¬ ∀ y : Fin 4 → K, y a = y b → eval y (topA Q (x 0) (x 1) (x 2)) = 0 := by
          intro a b hab' hall
          have hne := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab'⟩)
          rw [htopA3_ev] at hne; exact hne (hall (yR (a, b)) (hyR (a, b) hab').1)
        -- Apply `nonK4_factor_of_multiaffine` at `(x 0, x 1, x 2)` using `r = 0 ≠ q'`!
        have hq'_ne0 : (0 : Fin 4) ≠ q' := by rcases hq' with rfl | rfl <;> decide
        have hdet : pderiv q' (topA Q (x 0) (x 1) (x 2)) * pderiv 0 (topA Q (x 0) (x 1) (x 2)) =
            topA Q (x 0) (x 1) (x 2) * pderiv q' (pderiv 0 (topA Q (x 0) (x 1) (x 2))) := by
          by_contra hne; exact hQsep 0 hq'_ne0 ⟨hq'_ne0.symm, x 0, x 1, x 2, hne⟩
        rcases nonK4_factor_of_multiaffine (isMultiAffine_topA hQ.multiAffine (x 0) (x 1) (x 2)) hf_ne
            (eval_diag_topA_eq_zero hQ.multiAffine hQL (x 0) (x 1) (x 2)) hq'_ne0.symm hdet with
          ⟨a, b, H, hab', _, _, _, _, hfeq⟩ | ⟨q₁, G, α, β, hGq₁, hGMA, hGdiag, hGne, hlin_ne, hfeq⟩
        · exact hno_pair_x a b hab' (fun y hy ↦ by rw [hfeq, map_mul, map_sub, eval_X, eval_X, hy, sub_self, zero_mul])
        · -- Show `q₁ = q'` (otherwise `G` would also be separable in `q'`, forcing a pair factor!)
          have hq₁_eq : q₁ = q' := by
            by_contra hneq
            have hex_r : ∃ r : Fin 4, r ≠ q' ∧ r ≠ q₁ := by clear * - hneq; revert q' q₁ hneq; decide
            obtain ⟨r, hrq', hrq₁⟩ := hex_r
            have hdet_r : pderiv q' (topA Q (x 0) (x 1) (x 2)) * pderiv r (topA Q (x 0) (x 1) (x 2)) =
                topA Q (x 0) (x 1) (x 2) * pderiv q' (pderiv r (topA Q (x 0) (x 1) (x 2))) := by
              by_contra hne; exact hQsep r hrq' ⟨hrq'.symm, x 0, x 1, x 2, hne⟩
            have hpdq' : pderiv q' (topA Q (x 0) (x 1) (x 2)) = pderiv q' G * (C α + C β * X q₁) := by
              rw [hfeq, Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X]
              simp [Ne.symm hneq, smul_eq_mul, mul_comm]
            have hpdr : pderiv r (topA Q (x 0) (x 1) (x 2)) = pderiv r G * (C α + C β * X q₁) := by
              rw [hfeq, Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X]
              simp [hrq₁, smul_eq_mul, mul_comm]
            have hpdq'r : pderiv q' (pderiv r (topA Q (x 0) (x 1) (x 2))) = pderiv q' (pderiv r G) * (C α + C β * X q₁) := by
              rw [hpdr, Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X]
              simp [Ne.symm hneq, smul_eq_mul, mul_comm]
            rw [hpdq'r, hpdq', hpdr, hfeq] at hdet_r
            have hmul0 : (C α + C β * X q₁) ^ 2 * (pderiv q' G * pderiv r G - G * pderiv q' (pderiv r G)) = 0 := by
              linear_combination hdet_r
            have hdetG : pderiv q' G * pderiv r G = G * pderiv q' (pderiv r G) :=
              sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 hlin_ne))
            rcases nonK4_factor_of_multiaffine hGMA hGne hGdiag hrq'.symm hdetG with
              ⟨a, b, H, hab', _, _, _, _, hGeq⟩ | ⟨q₂, G₂, α₂, β₂, hG₂q₂, hG₂MA, hG₂diag, _, _, hGeq⟩
            · exact hno_pair_x a b hab' (fun y hy ↦ by rw [hfeq, hGeq]; simp [hy])
            · by_cases hq12 : q₁ = q₂
              · subst hq12
                -- `G` does not depend on `q₁`, so `β₂ = 0`, contradicting `G = G₂ * C α₂` unless `q₁ ≠ q₂`?
                -- Even simpler: pick the other 2 indices `a < b` besides `q₁`? Wait: if `q₁ = q₂`, `G` could still be `K3`!
                -- Instead, we ALREADY have `r ≠ q₁` AND `q' ≠ q₁`, so `G` has `q'` separable from `r` -> use `hGeq` with `q₂ ≠ q₁`?
                -- Actually `hGeq` came from `(q', r)` where BOTH `q' ≠ q₁` and `r ≠ q₁`! Check: `G.degreeOf q₁ = 0`, so `G₂` cannot drop `q₁`, wait: `nonK4_factor_of_multiaffine` CAN return `q₂ = q₁` with `β₂ = 0`!
                -- Wait: if `q₂ = q₁`, then `pderiv q' G * pderiv r G = G * pderiv q' (pderiv r G)` STILL holds,
                -- AND `G` only has 3 variables `{q', r, t}`! Pick `t := Fin 4 \ {q₁, q', r}`, then `G` is multiaffine in `{q', r, t}`!
                -- Wait: `nonK4_factor_of_multiaffine` on `(q', r)` only returns `q₂ = q₁` when `G.degreeOf q₁ = 0` via the `∃ q, f.degreeOf q = 0` branch!
                -- So we shouldn't call `nonK4_factor_of_multiaffine` on `G`! Call `mv_split_var_ex` directly on `G` in `(q', r)`!
                have hno_G : ∀ a b : Fin 4, a < b → ¬ ∀ y : Fin 4 → K, y a = y b → eval y G = 0 := fun a b hab' hall ↦
                  hno_pair_x a b hab' (fun y hy ↦ by rw [hfeq, map_mul, hall y hy, zero_mul])
                -- Decompose `G = A₀ + A₁ X q' + A₂ X r + A₃ X q' X r` with `A_k` depending ONLY on the 4th variable `t`!
                have hex_t : ∃ t : Fin 4, t ≠ q₁ ∧ t ≠ q' ∧ t ≠ r := by clear * - hneq hrq' hrq₁; revert q₁ q' r hneq hrq' hrq₁; decide
                obtain ⟨t, htq₁, htq', htr⟩ := hex_t
                -- Since `pderiv q' G * pderiv r G = G * pderiv q' (pderiv r G)`, evaluate at `y t = c` for any `c`!
                -- In 2 variables `(q', r)`, `A₀ A₃ = A₁ A₂`! Wait: `G(c, c, c) = 0` -> at each `c`, `(q', r) ↦ G(q', r, c)`
                -- factors as `(a₀ + a₁ X q')(b₀ + b₁ X r)` vanishing at `(c, c)`, so either `X q' - c` or `X r - c` divides it!
                -- By polynomial identity in `(q', r, t)`, either `G(t, r, t) ≡ 0` (`y q' = y t`!) or `G(q', t, t) ≡ 0` (`y r = y t`!)!!
                let G_qt : MvPolynomial (Fin 4) K := aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) q' (X t)) G
                let G_rt : MvPolynomial (Fin 4) K := aeval (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) r (X t)) G
                have hprod_qt_rt : G_qt * G_rt = 0 := by
                  apply mv_eq_zero_of_eval_eq_zero; intro y
                  rw [map_mul]; dsimp only [G_qt, G_rt]; rw [eval_aeval_eq, eval_aeval_eq]
                  -- For any `y`, define `f(u, v) := eval (update (update y q' u) r v) G` = `a₀ + a₁ u + a₂ v + a₃ u v`!
                  -- By `hdetG`, `a₁ * a₂ = a₀ * a₃`, and by `hGdiag (y t)`, `f(y t, y t) = 0`!
                  -- Hence `f(y t, y r) * f(y q', y t) = f(y q', y r) * f(y t, y t) = 0`!!
                  have hdiag_yt : eval (Function.update (Function.update y q' (y t)) r (y t)) G = 0 := by
                    have h1 := eval_update_of_deg0_ex hGq₁ (fun _ ↦ y t) (y q₁)
                    rw [hGdiag (y t)] at h1; rw [← h1]; congr 2; funext m
                    by_cases hmr : m = r
                    · subst hmr; simp [hrq₁]
                    · by_cases hmq' : m = q'
                      · subst hmq'; simp [Ne.symm hneq, hmr]
                      · by_cases hmq1 : m = q₁
                        · subst hmq1; simp [hmr, hmq']
                        · have hmt : m = t := by
                            have hcard : ({q₁, q', r, t} : Finset (Fin 4)) = Finset.univ :=
                              Finset.eq_univ_of_card _ (by simp [hneq, hrq₁.symm, htq₁.symm, hrq'.symm, htq'.symm, htr.symm])
                            have hmem : m ∈ ({q₁, q', r, t} : Finset (Fin 4)) := by rw [hcard]; exact Finset.mem_univ m
                            simpa [hmq1, hmq', hmr] using hmem
                          subst hmt; simp [hmr, hmq', htq₁]
                  -- Bilinear cross-identity from `hdetG` evaluated at `y₀ := update (update y q' (y t)) r (y t)`:
                  set y0 := Function.update (Function.update y q' (y t)) r (y t)
                  have hdet_ev := congrArg (eval y0) hdetG
                  simp only [map_mul] at hdet_ev; rw [hdiag_yt, zero_mul] at hdet_ev
                  have hlin_u {Q : MvPolynomial (Fin 4) K} {m : Fin 4} (hM : Q.degreeOf m ≤ 1) (z : Fin 4 → K) (d : K) :
                      eval (Function.update z m (z m + d)) Q = eval z Q + d * eval z (pderiv m Q) := by
                    have e1 := eval_update_of_degreeOf_le_one hM z (z m + d)
                    have e2 := eval_update_of_degreeOf_le_one hM z (z m)
                    rw [Function.update_eq_self] at e2; linear_combination e1 - e2
                  have hqt_arg : (fun i ↦ eval y (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) q' (X t) i)) =
                      Function.update y0 r (y0 r + (y r - y t)) := by
                    funext m; by_cases hmr : m = r
                    · subst hmr; simp [y0, hrq']
                    · by_cases hmq' : m = q'
                      · subst hmq'; simp [y0, hmr]
                      · simp [y0, hmr, hmq']
                  have hrt_arg : (fun i ↦ eval y (Function.update (X : Fin 4 → MvPolynomial (Fin 4) K) r (X t) i)) =
                      Function.update y0 q' (y0 q' + (y q' - y t)) := by
                    funext m; by_cases hmq' : m = q'
                    · subst hmq'; simp [y0, Ne.symm hrq']
                    · by_cases hmr : m = r
                      · subst hmr; simp [y0, hmq']
                      · simp [y0, hmr, hmq']
                  rw [hqt_arg, hrt_arg, hlin_u (hGMA r), hlin_u (hGMA q'), hdiag_yt, zero_add, zero_add]
                  linear_combination (y r - y t) * (y q' - y t) * hdet_ev
                rcases mul_eq_zero.mp hprod_qt_rt with hqt0 | hrt0
                · rcases lt_or_gt_of_ne htq' with hlt | hlt
                  · exact hno_G t q' hlt fun y hy ↦ by
                      have hev := congrArg (eval y) hqt0; rw [map_zero] at hev; dsimp only [G_qt] at hev
                      rw [eval_aeval_eq] at hev; convert hev using 1; congr 2; funext m; by_cases hm : m = q' <;> simp [hm, hy]
                  · exact hno_G q' t hlt fun y hy ↦ by
                      have hev := congrArg (eval y) hqt0; rw [map_zero] at hev; dsimp only [G_qt] at hev
                      rw [eval_aeval_eq] at hev; convert hev using 1; congr 2; funext m; by_cases hm : m = q' <;> simp [hm, hy]
                · rcases lt_or_gt_of_ne htr with hlt | hlt
                  · exact hno_G t r hlt fun y hy ↦ by
                      have hev := congrArg (eval y) hrt0; rw [map_zero] at hev; dsimp only [G_rt] at hev
                      rw [eval_aeval_eq] at hev; convert hev using 1; congr 2; funext m; by_cases hm : m = r <;> simp [hm, hy]
                  · exact hno_G r t hlt fun y hy ↦ by
                      have hev := congrArg (eval y) hrt0; rw [map_zero] at hev; dsimp only [G_rt] at hev
                      rw [eval_aeval_eq] at hev; convert hev using 1; congr 2; funext m; by_cases hm : m = r <;> simp [hm, hy]
              · -- `q₁ ≠ q₂`: `G₂` depends only on the 2 remaining variables `{a, b}` and vanishes on diagonal -> `(X a - X b) | G₂`!
                have hG₂q₁ : G₂.degreeOf q₁ = 0 := by
                  -- `G = G₂ * (C α₂ + C β₂ * X q₂)` has `G.degreeOf q₁ = 0`; since `G₂ ≠ 0` and `C α₂ + C β₂ * X q₂ ≠ 0`, `G₂.degreeOf q₁ = 0`!
                  have hlin2_ne : C α₂ + C β₂ * X q₂ ≠ 0 := fun h0 ↦ hGne (by rw [hGeq, h0, mul_zero])
                  by_contra hne0
                  have hpd_ne : pderiv q₁ G₂ ≠ 0 := by
                    intro h0; apply hne0; rw [degreeOf_eq_sup]; apply Nat.eq_zero_of_le_zero; refine Finset.sup_le fun d hd ↦ ?_
                    by_contra hpos
                    have hd1 : d q₁ = 1 := by have hle := (monomial_le_degreeOf q₁ hd).trans (hG₂MA q₁); omega
                    have hc0 := congrArg (fun R : MvPolynomial (Fin 4) K ↦ R.coeff (d - Finsupp.single q₁ (1 : ℕ))) h0
                    rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero] at hc0
                    have hdecomp : d - Finsupp.single q₁ (1 : ℕ) + Finsupp.single q₁ 1 = d := by
                      ext j; by_cases hj : j = q₁
                      · subst hj; simp [hd1]
                      · simp [hj]
                    rw [hdecomp] at hc0
                    have hm0 : (d - Finsupp.single q₁ (1 : ℕ)) q₁ = 0 := by simp [hd1]
                    rw [hm0] at hc0; simp at hc0; exact mem_support_iff.mp hd hc0
                  have h0 : pderiv q₁ G = 0 := pderiv_eq_zero_of_deg0_ex hGq₁
                  rw [hGeq, Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X] at h0
                  simp only [Pi.single_eq_of_ne (Ne.symm hq12), mul_zero, zero_add, smul_eq_mul, add_zero] at h0
                  exact mul_ne_zero hpd_ne hlin2_ne (by simpa [mul_comm] using h0)
                have hex_ab : ∃ a b : Fin 4, a < b ∧ a ≠ q₁ ∧ a ≠ q₂ ∧ b ≠ q₁ ∧ b ≠ q₂ := by
                  clear * - hq12; revert q₁ q₂ hq12; decide
                obtain ⟨a, b, hab', ha1, ha2, hb1, hb2⟩ := hex_ab
                obtain ⟨lam, hG₂_eq⟩ := mv_bivar_diag_vanish hG₂MA hq12 ha1.symm hb1.symm ha2.symm hb2.symm
                  (ne_of_lt hab') hG₂q₁ hG₂q₂ hG₂diag
                exact hno_pair_x a b hab' fun y hy ↦ by rw [hfeq, hGeq, hG₂_eq]; simp [hy]
          subst hq₁_eq
          have hno_G : ∀ a b : Fin 4, a < b → ¬ ∀ y : Fin 4 → K, y a = y b → eval y G = 0 := fun a b hab' hall ↦
            hno_pair_x a b hab' (fun y hy ↦ by rw [hfeq, map_mul, hall y hy, zero_mul])
          obtain ⟨⟨c, hc⟩, ⟨w, hw1, hw2⟩⟩ := wSliceK0_witness_K3 hq' hGq₁ hGMA hGdiag hlin_ne hfeq hno_G
          have hdiag0 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA Q x₀ x₁ x₂) 0 ≠ 0 := ⟨x 0, x 1, x 2, c, hc⟩
          exact fourFace_k0_false hQ hQL hdiag0 (hQact 0 hdiag0) (Or.inl ⟨x 0, x 1, x 2, w, hw1, hw2⟩)
      have hrev_rev : revPoly (revPoly P) = P := by
        unfold revPoly; rw [rename_rename]
        have hid : revVertex4 ∘ revVertex4 = id := funext revVertex4_revVertex4
        rw [hid, rename_id]; rfl
      fin_cases q
      · -- `q = 0` -> `revPoly` maps `0 ↦ 3`!
        refine hclose_K3 (allDegCandidate_revPoly h) (layerPoly_revPoly hL) ?_ ?_ 3 (Or.inr rfl) ?_ ?_
        · obtain ⟨x₀, x₁, x₂, hne⟩ := htopA_ne
          exact ⟨x₀, x₁, x₂, fun h0 ↦ hne (by rw [topA_revPoly_eq] at h0; exact MvPolynomial.rename_injective rev4 (fun u v h ↦ by have := congrArg rev4 h; simpa [rev4_rev4] using this) (by simpa using h0))⟩
        · intro m ⟨x₀, x₁, x₂, x₃, hc⟩
          rw [diagTaylor1Vec_topA_revPoly hMA] at hc
          simpa [rev4_rev4] using omegaZeroOnPin_univ_revPoly (hOm_active (rev4 m) ⟨x₀, x₁, x₂, x₃, hc⟩)
        · intro a b hab' hall; apply hno_pair (rev4 b) (rev4 a) (by clear * - hab'; revert a b hab'; decide)
          intro x₀ x₁ x₂ y hy
          have h1 := hall x₀ x₁ x₂ (y ∘ rev4) (by simp [hy.symm])
          rwa [eval_topA_revPoly, show (y ∘ rev4) ∘ rev4 = y by funext i; simp [rev4_rev4]] at h1
        · intro r hr hpart; apply hsep_q (rev4 r) (by clear * - hr; revert r hr; decide)
          simpa [hrev_rev, rev4_rev4, show rev4 3 = 0 by decide] using topAPartner_revPoly hpart
      · -- `q = 1` -> `revPoly` maps `1 ↦ 2`!
        refine hclose_K3 (allDegCandidate_revPoly h) (layerPoly_revPoly hL) ?_ ?_ 2 (Or.inl rfl) ?_ ?_
        · obtain ⟨x₀, x₁, x₂, hne⟩ := htopA_ne
          exact ⟨x₀, x₁, x₂, fun h0 ↦ hne (by rw [topA_revPoly_eq] at h0; exact MvPolynomial.rename_injective rev4 (fun u v h ↦ by have := congrArg rev4 h; simpa [rev4_rev4] using this) (by simpa using h0))⟩
        · intro m ⟨x₀, x₁, x₂, x₃, hc⟩
          rw [diagTaylor1Vec_topA_revPoly hMA] at hc
          simpa [rev4_rev4] using omegaZeroOnPin_univ_revPoly (hOm_active (rev4 m) ⟨x₀, x₁, x₂, x₃, hc⟩)
        · intro a b hab' hall; apply hno_pair (rev4 b) (rev4 a) (by clear * - hab'; revert a b hab'; decide)
          intro x₀ x₁ x₂ y hy
          have h1 := hall x₀ x₁ x₂ (y ∘ rev4) (by simp [hy.symm])
          rwa [eval_topA_revPoly, show (y ∘ rev4) ∘ rev4 = y by funext i; simp [rev4_rev4]] at h1
        · intro r hr hpart; apply hsep_q (rev4 r) (by clear * - hr; revert r hr; decide)
          simpa [hrev_rev, rev4_rev4, show rev4 2 = 1 by decide] using topAPartner_revPoly hpart
      · exact hclose_K3 h hL htopA_ne hOm_active 2 (Or.inl rfl) hno_pair hsep_q
      · exact hclose_K3 h hL htopA_ne hOm_active 3 (Or.inr rfl) hno_pair hsep_q

/-! ### Section 6: Unconditional Exclusion of Strata 1, 2, 5a, 5b -/

/-- Helper: if `topA P x₀ x₁ x₂ ≠ 0` and `layerPoly P = 0`, then some partial derivative `pderiv m (topA P x₀ x₁ x₂) ≠ 0`! -/
private lemma exists_pderiv_topA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0) :
    ∃ m : Fin 4, ∃ x₀ x₁ x₂ : K, pderiv m (topA P x₀ x₁ x₂) ≠ 0 := by
  obtain ⟨x₀, x₁, x₂, hne⟩ := htopA_ne
  by_contra hall; push Not at hall
  apply hne; apply mv_eq_zero_of_eval_eq_zero; intro y
  have hupd (m : Fin 4) (u : Fin 4 → K) : eval (Function.update u m 0) (topA P x₀ x₁ x₂) = eval u (topA P x₀ x₁ x₂) := by
    have e1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ m) u 0
    have e2 := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA x₀ x₁ x₂ m) u (u m)
    rw [Function.update_eq_self] at e2; simp only [hall m x₀ x₁ x₂, map_zero, mul_zero] at e1 e2; rw [e1, ← e2]
  have hz : Function.update (Function.update (Function.update (Function.update y 0 0) 1 0) 2 0) 3 0 = fun _ ↦ 0 := by
    funext m; fin_cases m <;> simp
  rw [← hupd 0 y, ← hupd 1 _, ← hupd 2 _, ← hupd 3 _, hz]
  exact eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂ 0

/-- **Stratum 1 (`(2,2)`-prop) Exclusion:** `topB ∥ topA` identically with `topA ≢ 0` -> `False`! -/
theorem not_stratum1_of_allDegCandidate [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0)
    (hprop : ∀ (x₀ x₁ x₂ : K) (y w : Fin 4 → K),
      eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
        eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂)) : False := by
  have hOm_all (m : Fin 4) : OmegaZeroOnPin P Finset.univ m := by
    rw [omegaZeroOnPin_univ_iff_topOmega h.multiAffine]
    intro x₀ x₁ x₂ y
    simp only [map_sub, map_mul]
    have hA1 := eval_update_of_degreeOf_le_one (isMultiAffine_topA h.multiAffine x₀ x₁ x₂ m) y 1
    have hA0 := eval_update_of_degreeOf_le_one (isMultiAffine_topA h.multiAffine x₀ x₁ x₂ m) y 0
    have hB1 := eval_update_of_degreeOf_le_one (isMultiAffine_topB h.multiAffine x₀ x₁ x₂ m) y 1
    have hB0 := eval_update_of_degreeOf_le_one (isMultiAffine_topB h.multiAffine x₀ x₁ x₂ m) y 0
    have h1 := hprop x₀ x₁ x₂ (Function.update y m 1) y
    have h0 := hprop x₀ x₁ x₂ (Function.update y m 0) y
    linear_combination -eval y (topB P x₀ x₁ x₂) * (hA1 - hA0) + eval y (topA P x₀ x₁ x₂) * (hB1 - hB0) - h1 + h0
  obtain ⟨m, hm⟩ := exists_pderiv_topA_ne_zero h.multiAffine hL htopA_ne
  exact not_omegaZeroOnPin_active_of_topA_ne h hL htopA_ne ⟨m, hm, hOm_all m⟩ (fun k _ ↦ hOm_all k)

/-- **Stratum 5a (`(·,∞)`) Exclusion:** `topB ≡ 0 ∧ topA ≢ 0` -> `False`! -/
theorem not_stratum5a_of_allDegCandidate [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (hB0 : ∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0)
    (htopA_ne : ∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0) : False :=
  not_stratum1_of_allDegCandidate h hL htopA_ne (fun x₀ x₁ x₂ y w ↦ by simp [hB0 x₀ x₁ x₂])

/-- **Stratum 5b (`(∞,·)`) Exclusion:** `topA ≡ 0 ∧ topB ≢ 0` (`invertPoly`-dual of Stratum 5a) -> `False`! -/
theorem not_stratum5b_of_allDegCandidate [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (hA0 : ∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0)
    (hAi_ne : ∃ x₀ x₁ x₂ : K, topA (invertPoly P) x₀ x₁ x₂ ≠ 0) : False := by
  have hQ : AllDegCandidate (invertPoly P) := allDegCandidate_invertPoly h
  have hQL : layerPoly (invertPoly P) = 0 := by
    have hprod_ne : (∏ i : Fin 5, (X i : MvPolynomial (Fin 5) K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun x hx ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hx
    have hxn : ∀ i : Fin 5, x i ≠ 0 := fun i ↦ by simpa using hx i (Finset.mem_univ i)
    rw [eval_layerPoly_invertPoly h.multiAffine x hxn, hL, map_zero, mul_zero]
  have hBi0 : ∀ x₀ x₁ x₂ : K, topB (invertPoly P) x₀ x₁ x₂ = 0 :=
    (topB_invertPoly_eq_zero_iff h.multiAffine).mpr hA0
  exact not_stratum5a_of_allDegCandidate hQ hQL hBi0 hAi_ne

/-- **Stratum 2 (`(1,1)`-prop) Exclusion:** `diagTaylor1Vec(topA) ≢ 0` with all `2 × 2` minors zero -> `False`! -/
theorem not_stratum2_of_allDegCandidate [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hL : layerPoly P = 0)
    (hA1 : ∃ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0)
    (hprop1_all : ∀ (x₀ x₁ x₂ x₃ : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₁ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₂ =
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₂ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₁) : False := by
  have hMA := h.multiAffine
  -- Show `hOm_active`: every slot `m` with `diagTaylor1Vec(topA) m ≢ 0` satisfies `OmegaZeroOnPin P Finset.univ m`!
  have hOm_active : ∀ m : Fin 4, (∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0) →
      OmegaZeroOnPin P Finset.univ m := by
    intro m ⟨a₀, a₁, a₂, a₃, hma⟩
    by_contra hnotOm
    rw [omegaZeroOnPin_univ_iff_topOmega hMA] at hnotOm
    push Not at hnotOm
    obtain ⟨b₀, b₁, b₂, yb, hyb⟩ := hnotOm
    -- Build 3 nonzero polynomials in `Fin 13` (`(x₀, x₁, x₂, x₃, x₄, y : Fin 4, y' : Fin 4)`):
    -- 1. `D1 := diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m`
    -- 2. `Om1 := topOmega P x₀ x₁ x₂ y m`
    -- 3. `Om2 := topOmega P x₁ x₂ x₄ y' m`
    let sub13_A : Vertex 4 → MvPolynomial (Fin 13) K := fun v ↦
      if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
      else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0
    let sub13_1 : Vertex 4 → MvPolynomial (Fin 13) K := fun v ↦
      if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
      else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X ⟨5 + (lagW3Idx v).1, by omega⟩ else 0
    let sub13_2 : Vertex 4 → MvPolynomial (Fin 13) K := fun v ↦
      if Cube.weight v = 0 then X 1 else if Cube.weight v = 1 then X 2
      else if Cube.weight v = 2 then X 4 else if Cube.weight v = 3 then X ⟨9 + (lagW3Idx v).1, by omega⟩ else 0
    let P_D1 : MvPolynomial (Fin 13) K := aeval sub13_A (pderiv (lagW3 m) (pderiv top4V P))
    let P_Om1 : MvPolynomial (Fin 13) K := aeval sub13_1 (solveWronskian P (lagW3 m))
    let P_Om2 : MvPolynomial (Fin 13) K := aeval sub13_2 (solveWronskian P (lagW3 m))
    have hD1_ev (u : Fin 13 → K) : eval u P_D1 = diagTaylor1Vec (u 3) (topA P (u 0) (u 1) (u 2)) m := by
      dsimp only [P_D1]; rw [eval_aeval_eq]; unfold diagTaylor1Vec
      rw [eval_pderiv_topA_ex hMA]; congr 2; funext v; unfold sub13_A topProfile; split_ifs <;> simp
    have hOm1_ev (u : Fin 13 → K) : eval u P_Om1 =
        eval (fun k : Fin 4 ↦ u ⟨5 + k.1, by omega⟩)
          (topB P (u 0) (u 1) (u 2) * pderiv m (topA P (u 0) (u 1) (u 2)) -
           pderiv m (topB P (u 0) (u 1) (u 2)) * topA P (u 0) (u 1) (u 2)) := by
      dsimp only [P_Om1]; rw [eval_aeval_eq, ← eval_solveWronskian_topProfile hMA _ _ _ _ 0]; congr 2
      funext v; unfold sub13_1 topProfile; split_ifs <;> simp
    have hOm2_ev (u : Fin 13 → K) : eval u P_Om2 =
        eval (fun k : Fin 4 ↦ u ⟨9 + k.1, by omega⟩)
          (topB P (u 1) (u 2) (u 4) * pderiv m (topA P (u 1) (u 2) (u 4)) -
           pderiv m (topB P (u 1) (u 2) (u 4)) * topA P (u 1) (u 2) (u 4)) := by
      dsimp only [P_Om2]; rw [eval_aeval_eq, ← eval_solveWronskian_topProfile hMA _ _ _ _ 0]; congr 2
      funext v; unfold sub13_2 topProfile; split_ifs <;> simp
    have hD1_ne : P_D1 ≠ 0 := fun h0 ↦ hma (by
      let u : Fin 13 → K := fun i ↦ if i.1 = 0 then a₀ else if i.1 = 1 then a₁ else if i.1 = 2 then a₂ else a₃
      have := congrArg (eval u) h0; rw [map_zero, hD1_ev] at this; exact this)
    have hOm1_ne : P_Om1 ≠ 0 := fun h0 ↦ hyb (by
      let u : Fin 13 → K := fun i ↦
        if i.1 = 0 then b₀ else if i.1 = 1 then b₁ else if i.1 = 2 then b₂
        else if h5 : 5 ≤ i.1 ∧ i.1 < 9 then yb ⟨i.1 - 5, by omega⟩ else 0
      have := congrArg (eval u) h0; rw [map_zero, hOm1_ev] at this
      convert this using 1; congr 2; funext k; simp [u, show 5 + k.1 ≠ 1 by omega,
        show 5 + k.1 ≠ 2 by omega, show 5 ≤ 5 + k.1 ∧ 5 + k.1 < 9 by omega])
    have hOm2_ne : P_Om2 ≠ 0 := fun h0 ↦ hyb (by
      let u : Fin 13 → K := fun i ↦
        if i.1 = 1 then b₀ else if i.1 = 2 then b₁ else if i.1 = 4 then b₂
        else if h9 : 9 ≤ i.1 then yb ⟨i.1 - 9, by omega⟩ else 0
      have := congrArg (eval u) h0; rw [map_zero, hOm2_ev] at this
      convert this using 1; congr 2; funext k; simp [u, show 9 + k.1 ≠ 1 by omega, show 9 + k.1 ≠ 2 by omega,
        show 9 + k.1 ≠ 4 by omega, show 9 ≤ 9 + k.1 by omega])
    obtain ⟨u, hu⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hD1_ne hOm1_ne) hOm2_ne)
    rw [map_mul, map_mul, hD1_ev, hOm1_ev, hOm2_ev] at hu
    have huD1 := left_ne_zero_of_mul (left_ne_zero_of_mul hu)
    have huOm1 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
    have huOm2 := right_ne_zero_of_mul hu
    have hkill_prop (c₀ c₁ c₂ : K) (y : Fin 4 → K)
        (hpr : ∀ v w : Fin 4 → K, eval v (topB P c₀ c₁ c₂) * eval w (topA P c₀ c₁ c₂) =
          eval w (topB P c₀ c₁ c₂) * eval v (topA P c₀ c₁ c₂)) :
        eval y (topB P c₀ c₁ c₂ * pderiv m (topA P c₀ c₁ c₂) -
          pderiv m (topB P c₀ c₁ c₂) * topA P c₀ c₁ c₂) = 0 := by
      simp only [map_sub, map_mul]
      have hA1' := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA c₀ c₁ c₂ m) y 1
      have hA0' := eval_update_of_degreeOf_le_one (isMultiAffine_topA hMA c₀ c₁ c₂ m) y 0
      have hB1' := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA c₀ c₁ c₂ m) y 1
      have hB0' := eval_update_of_degreeOf_le_one (isMultiAffine_topB hMA c₀ c₁ c₂ m) y 0
      have h1 := hpr (Function.update y m 1) y
      have h0 := hpr (Function.update y m 0) y
      linear_combination -eval y (topB P c₀ c₁ c₂) * (hA1' - hA0') + eval y (topA P c₀ c₁ c₂) * (hB1' - hB0') - h1 + h0
    rcases stratum2_pointwise_reduction h hL hprop1_all ⟨u 3, m, huD1⟩ with hC1 | hC2 | hC3 | hC4
    · exact huOm1 (hkill_prop (u 0) (u 1) (u 2) _ hC1)
    · exact huOm2 (hkill_prop (u 1) (u 2) (u 4) _ (hC2 (u 4)))
    · obtain ⟨i₀, i₁, hlt, hvan⟩ := hC3
      obtain ⟨GA, hGA0, hGA1, _, hFA⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topA hMA (u 0) (u 1) (u 2))
        (ne_of_lt hlt) (fun y hy ↦ (hvan y hy).1)
      obtain ⟨GB, hGB0, hGB1, _, hFB⟩ := eq_sub_mul_of_vanish_eq (isMultiAffine_topB hMA (u 0) (u 1) (u 2))
        (ne_of_lt hlt) (fun y hy ↦ (hvan y hy).2)
      by_cases hm0 : m = i₀
      · subst hm0; apply huOm1
        have hpA : pderiv m (topA P (u 0) (u 1) (u 2)) = GA := by
          rw [hFA, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hGA0, smul_zero, zero_add]; simp [pderiv_X, (ne_of_lt hlt).symm]
        have hpB : pderiv m (topB P (u 0) (u 1) (u 2)) = GB := by
          rw [hFB, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hGB0, smul_zero, zero_add]; simp [pderiv_X, (ne_of_lt hlt).symm]
        rw [hpA, hpB, hFA, hFB]; simp only [map_sub, map_mul]; ring
      · by_cases hm1 : m = i₁
        · subst hm1; apply huOm1
          have hpA : pderiv m (topA P (u 0) (u 1) (u 2)) = -GA := by
            rw [hFA, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hGA1, smul_zero, zero_add]; simp [pderiv_X, ne_of_lt hlt]
          have hpB : pderiv m (topB P (u 0) (u 1) (u 2)) = -GB := by
            rw [hFB, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hGB1, smul_zero, zero_add]; simp [pderiv_X, ne_of_lt hlt]
          rw [hpA, hpB, hFA, hFB]; simp only [map_sub, map_mul, map_neg]; ring
        · apply huD1; unfold diagTaylor1Vec; rw [hFA, Derivation.leibniz, map_sub, pderiv_X, pderiv_X]
          simp [Ne.symm hm0, Ne.symm hm1, smul_eq_mul]
    · obtain ⟨q, G, α, β, γ, δ, hGq, _, hGdiag, _, hFA, hFB⟩ := hC4
      by_cases hmq : m = q
      · subst hmq; apply huD1; unfold diagTaylor1Vec
        rw [hFA, Derivation.leibniz, pderiv_eq_zero_of_deg0_ex hGq, smul_zero, add_zero, map_add, pderiv_C, pderiv_C_mul', pderiv_X]
        simp [smul_eq_mul, hGdiag (u 3)]
      · apply huOm1
        have hpA : pderiv m (topA P (u 0) (u 1) (u 2)) = pderiv m G * (C α + C β * X q) := by
          rw [hFA, Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X]; simp [Ne.symm hmq, smul_eq_mul, mul_comm]
        have hpB : pderiv m (topB P (u 0) (u 1) (u 2)) = pderiv m G * (C γ + C δ * X q) := by
          rw [hFB, Derivation.leibniz, map_add, pderiv_C, pderiv_C_mul', pderiv_X]; simp [Ne.symm hmq, smul_eq_mul, mul_comm]
        rw [hpA, hpB, hFA, hFB]; simp only [map_sub, map_mul]; ring
  obtain ⟨x₀, x₁, x₂, x₃, m₀, hm₀⟩ := hA1
  have htopA_ne : ∃ a₀ a₁ a₂ : K, topA P a₀ a₁ a₂ ≠ 0 :=
    ⟨x₀, x₁, x₂, fun h0 ↦ hm₀ (by unfold diagTaylor1Vec; rw [h0, map_zero, map_zero])⟩
  have hpd_ne : ∃ a₀ a₁ a₂ : K, pderiv m₀ (topA P a₀ a₁ a₂) ≠ 0 :=
    ⟨x₀, x₁, x₂, fun h0 ↦ hm₀ (by unfold diagTaylor1Vec; rw [h0, map_zero])⟩
  exact not_omegaZeroOnPin_active_of_topA_ne h hL htopA_ne ⟨m₀, hpd_ne, hOm_active m₀ ⟨x₀, x₁, x₂, x₃, hm₀⟩⟩ hOm_active

end ExactTopPropExclude

end IntegrableSystems.BHCC.GlobalO1LevelProp
