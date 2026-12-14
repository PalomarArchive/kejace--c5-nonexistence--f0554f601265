module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepRank2AllDeg

/-!
# All-Order Power-Series Divisibility & Universal `HasLeftKernelK` (`OneStepAllOrderDivAllDeg.lean`)

This module proves the **all-degree (`d ≤ 16`) universal rank-deficiency theorem** for the
unified 1-step shifted-product branch (`allDegAlpha P ≠ 0 ∧ allDegDisc P = 0 ∧ clearedA1 P = 0 ∧
clearedB1 P = 0`, covering both **World I** and **World II-B / S2**):

1. **General Formal-Curve Cross Identity (`allDeg_oneStep_general_series_cross_eq`):**
   For ANY multiaffine `Consistent5 (polyFn P)` of arbitrary degree `d ≤ 16` over `[Infinite K]`,
   at every `x : Fin 4 → K` with `A(x) ≠ 0` and EVERY formal perturbation curve
   `u : Cube.InitialVertex 4 → PowerSeries K` with `∀ M, coeff 0 (u M) = 0`, the upper-face power
   series satisfy `genUpBSer i c * genUpASer l = genUpBSer l c * genUpASer i` in `PowerSeries K`.

2. **All-Order Recursive Right-Inverse Lift (`exists_series_lift_of_not_hasLeftKernelK`):**
   Whenever `¬ HasLeftKernelK g i`, the `15 × 26` linear map `uCoeffK g i` admits a right inverse,
   lifting ANY prescribed 15-tuple `W : Vertex 4 → PowerSeries K` (with `coeff 0 ∘ W = 0`,
   `W top4V = 0`) and ANY first-order solution `u₁` to an exact formal curve `u` with
   `genUpSer P x u i 0 v - PowerSeries.C (oneStepProfY P x 0 v) = W v` for all `v ≠ top4V`.

3. **Universal Rank-≥ 2 Kernel Theorem (`hasLeftKernelK_of_allDeg_rank2`):**
   For EVERY `AllDegCandidate P` (`d ≤ 16`) with `allDegDisc P = 0 ∧ clearedA1 P = 0 ∧ clearedB1 P = 0`,
   at EVERY `x : Fin 4 → K` with `α(midTriple x) ≠ 0`, `A(x) ≠ 0`, and `rank(LFormK g h1) ≥ 2`:
   **`∀ i : Fin 5, HasLeftKernelK g i`** holds unconditionally!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. Polynomial & Power-Series Truncation Helpers + General Cross Identity -/

section GeneralSeriesCross

variable {K : Type*} [Field K]

private theorem weight_insertNth_false_od (j : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth j false v : Vertex 5) = weight v := by
  revert j v; decide

private theorem weight_insertNth_true_od (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by
  revert i v; decide

private theorem weight_insertNth_true_top4V_od (i : Fin 5) :
    weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
  revert i; decide

private theorem coePS_sum_od {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) :
    ((∑ i ∈ s, f i : Polynomial K) : PowerSeries K) = ∑ i ∈ s, (f i : PowerSeries K) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

private theorem coePS_prod_od {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) :
    ((∏ i ∈ s, f i : Polynomial K) : PowerSeries K) = ∏ i ∈ s, (f i : PowerSeries K) :=
  map_prod Polynomial.coeToPowerSeries.ringHom f s

private theorem pderiv_degreeOf_le_od {σ : Type*} [DecidableEq σ] (v w : σ) (P : MvPolynomial σ K) :
    (pderiv v P).degreeOf w ≤ P.degreeOf w := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hpm : m + Finsupp.single v 1 ∈ P.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
  have hle := monomial_le_degreeOf w hpm
  have hmw : m w ≤ (m + Finsupp.single v 1 : σ →₀ ℕ) w := by
    rw [Finsupp.add_apply]; omega
  exact hmw.trans hle

private def killVar (v₀ : Vertex 4) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  eval₂ C (update X v₀ 0) P

private theorem degreeOf_killVar_self (v₀ : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    (killVar v₀ P).degreeOf v₀ = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  unfold killVar
  rw [P.as_sum, eval₂_sum, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  by_contra hpos
  have hm_ne := mem_support_iff.mp hm
  rw [coeff_sum] at hm_ne
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_ne
  rw [eval₂_monomial] at hs
  by_cases hst : s v₀ = 0
  · have hprod_eq : (s.prod fun v e ↦ (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ 0 v) ^ e) =
        monomial s 1 := by
      rw [Finsupp.prod, monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvt : v ≠ v₀ := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hv hst
      rw [update_of_ne hvt]
    rw [hprod_eq, C_mul_monomial, mul_one, coeff_monomial] at hs
    split_ifs at hs with hsm
    · subst hsm; omega
    · exact hs rfl
  · have hmem : v₀ ∈ s.support := Finsupp.mem_support_iff.mpr hst
    have hprod0 : (s.prod fun v e ↦ (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ 0 v) ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hmem (by rw [update_self, zero_pow hst])
    rw [hprod0, mul_zero, AddMonoidAlgebra.coeff_zero] at hs
    exact hs rfl

private theorem degreeOf_killVar_le (v₀ w : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    (killVar v₀ P).degreeOf w ≤ P.degreeOf w := by
  classical
  unfold killVar
  conv_lhs => rw [P.as_sum, eval₂_sum]
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hm_ne := mem_support_iff.mp hm
  rw [coeff_sum] at hm_ne
  obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_ne
  rw [eval₂_monomial] at hcs
  by_cases hst : s v₀ = 0
  · have hprod_eq : (s.prod fun v e ↦ (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ 0 v) ^ e) =
        monomial s 1 := by
      rw [Finsupp.prod, monomial_eq, map_one, one_mul, Finsupp.prod]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvt : v ≠ v₀ := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hv hst
      rw [update_of_ne hvt]
    rw [hprod_eq, C_mul_monomial, mul_one, coeff_monomial] at hcs
    split_ifs at hcs with hsm
    · rw [← hsm]; exact monomial_le_degreeOf w hs
    · exact absurd rfl hcs
  · have hmem : v₀ ∈ s.support := Finsupp.mem_support_iff.mpr hst
    have hprod0 : (s.prod fun v e ↦ (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ 0 v) ^ e) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hmem (by rw [update_self, zero_pow hst])
    rw [hprod0, mul_zero, AddMonoidAlgebra.coeff_zero] at hcs
    exact absurd rfl hcs

private theorem degreeOf_pderiv_self_eq_zero {v₀ : Vertex 4} {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) : (pderiv v₀ P).degreeOf v₀ = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hpm := left_ne_zero_of_mul hne
  have hmle := (monomial_le_degreeOf v₀ (mem_support_iff.mpr hpm)).trans (hMA v₀)
  simp at hmle; omega

private theorem eq_killVar_add_X_mul_pderiv [Infinite K] {v₀ : Vertex 4}
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    P = killVar v₀ P + X v₀ * pderiv v₀ P := by
  refine MvPolynomial.funext fun f ↦ ?_
  rw [map_add, map_mul, eval_X]
  have hkill : MvPolynomial.eval f (killVar v₀ P) = MvPolynomial.eval (update f v₀ 0) P := by
    unfold killVar
    rw [eval_eval₂]
    have h1 : (MvPolynomial.eval f).comp C = RingHom.id K := by ext a; simp
    have h2 : (fun v ↦ MvPolynomial.eval f (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) v₀ 0 v)) =
        update f v₀ 0 := by
      funext v; by_cases hv : v = v₀ <;> simp [hv]
    rw [h1, h2]; rfl
  rw [hkill]
  have hlin := eval_update_of_degreeOf_le_one (hMA v₀) f (f v₀)
  rw [update_eq_self] at hlin
  linear_combination hlin

private theorem eval₂_eq_of_degreeOf_zero {R : Type*} [CommSemiring R] (φ : K →+* R) {v₀ : Vertex 4}
    {Q : MvPolynomial (Vertex 4) K} (h0 : Q.degreeOf v₀ = 0)
    {f₁ f₂ : Vertex 4 → R} (hfg : ∀ v : Vertex 4, v ≠ v₀ → f₁ v = f₂ v) :
    eval₂ φ f₁ Q = eval₂ φ f₂ Q := by
  classical
  rw [Q.as_sum, eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]; congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hvt : v ≠ v₀ := by
    intro h
    have hne := Finsupp.mem_support_iff.mp hv
    rw [h] at hne
    have hle := (monomial_le_degreeOf v₀ hs).trans_eq h0
    omega
  rw [hfg v hvt]

private theorem eval₂_PS_eq_of_degreeOf_zero {v₀ : Vertex 4}
    {Q : MvPolynomial (Vertex 4) K} (h0 : Q.degreeOf v₀ = 0)
    {f₁ f₂ : Vertex 4 → PowerSeries K} (hfg : ∀ v : Vertex 4, v ≠ v₀ → f₁ v = f₂ v) :
    eval₂ PowerSeries.C f₁ Q = eval₂ PowerSeries.C f₂ Q := by
  classical
  rw [Q.as_sum, eval₂_sum, eval₂_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval₂_monomial, eval₂_monomial]; congr 1
  rw [Finsupp.prod, Finsupp.prod]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hvt : v ≠ v₀ := by
    intro h
    have hne := Finsupp.mem_support_iff.mp hv
    rw [h] at hne
    have hle := (monomial_le_degreeOf v₀ hs).trans_eq h0
    omega
  rw [hfg v hvt]

private theorem pderiv_comm_od {σ : Type*} [DecidableEq σ] (u v : σ) (Q : MvPolynomial σ K) :
    pderiv u (pderiv v Q) = pderiv v (pderiv u Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w ih =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, ih, Pi.single_apply]
    split_ifs <;> simp_all <;> ring

private theorem coeff_zero_eval₂_PS_od {σ : Type*} (Q : MvPolynomial σ K) (f : σ → PowerSeries K) :
    PowerSeries.coeff 0 (eval₂ PowerSeries.C f Q) = MvPolynomial.eval (fun v ↦ PowerSeries.coeff 0 (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [eval₂_mul, eval₂_X, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hp]
    simp

private theorem coeff_le_mul_of_coeff_le {N : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries K}
    (hf : ∀ k ≤ N, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂)
    (hg : ∀ k ≤ N, PowerSeries.coeff k g₁ = PowerSeries.coeff k g₂) :
    ∀ k ≤ N, PowerSeries.coeff k (f₁ * g₁) = PowerSeries.coeff k (f₂ * g₂) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hab
  rw [hf ab.1 (by omega), hg ab.2 (by omega)]

private theorem coeff_le_eval₂_of_coeff_le {σ : Type*} {N : ℕ} (Q : MvPolynomial σ K)
    {f₁ f₂ : σ → PowerSeries K}
    (hf : ∀ v k, k ≤ N → PowerSeries.coeff k (f₁ v) = PowerSeries.coeff k (f₂ v)) :
    ∀ k ≤ N, PowerSeries.coeff k (eval₂ PowerSeries.C f₁ Q) =
      PowerSeries.coeff k (eval₂ PowerSeries.C f₂ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => intro k _; simp
  | add p q hp hq =>
    intro k hk; simp only [eval₂_add, map_add, hp k hk, hq k hk]
  | mul_X p v hp =>
    intro k hk
    rw [eval₂_mul, eval₂_X, eval₂_mul, eval₂_X]
    exact coeff_le_mul_of_coeff_le (fun j hj ↦ hp j (hj.trans hk)) (fun j hj ↦ hf v j (hj.trans hk)) k le_rfl

private theorem coeff_le_inv_of_coeff_le {N : ℕ} {f₁ f₂ : PowerSeries K}
    (hf0 : PowerSeries.coeff 0 f₁ ≠ 0)
    (hf : ∀ k ≤ N, PowerSeries.coeff k f₁ = PowerSeries.coeff k f₂) :
    ∀ k ≤ N, PowerSeries.coeff k f₁⁻¹ = PowerSeries.coeff k f₂⁻¹ := by
  have hf0' : PowerSeries.coeff 0 f₂ ≠ 0 := by rwa [← hf 0 (Nat.zero_le N)]
  have h1 : f₁ * f₁⁻¹ = 1 := PowerSeries.mul_inv_cancel f₁ (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0)
  have h2 : f₂ * f₂⁻¹ = 1 := PowerSeries.mul_inv_cancel f₂ (by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0')
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hmul : PowerSeries.coeff k (f₁ * f₁⁻¹) = PowerSeries.coeff k (f₂ * f₂⁻¹) := by
      rw [h1, h2]
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hmul
    have hsplit (f g : PowerSeries K) :
        (∑ ab ∈ Finset.antidiagonal k, PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g) =
          PowerSeries.coeff 0 f * PowerSeries.coeff k g +
          ∑ ab ∈ (Finset.antidiagonal k).erase (0, k), PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g := by
      have hmem : (0, k) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (zero_add k)
      rw [← Finset.add_sum_erase _ _ hmem]
    rw [hsplit f₁ f₁⁻¹, hsplit f₂ f₂⁻¹] at hmul
    have hrest : (∑ ab ∈ (Finset.antidiagonal k).erase (0, k),
          PowerSeries.coeff ab.1 f₁ * PowerSeries.coeff ab.2 f₁⁻¹) =
        ∑ ab ∈ (Finset.antidiagonal k).erase (0, k),
          PowerSeries.coeff ab.1 f₂ * PowerSeries.coeff ab.2 f₂⁻¹ := by
      refine Finset.sum_congr rfl fun ab hab ↦ ?_
      have hne : ab ≠ (0, k) := Finset.ne_of_mem_erase hab
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hab)
      have hab2 : ab.2 < k := by
        by_contra hge
        have h2eq : ab.2 = k := by omega
        have h1eq : ab.1 = 0 := by omega
        exact hne (Prod.ext h1eq h2eq)
      rw [hf ab.1 (by omega), ih ab.2 hab2 (by omega)]
    rw [hrest, ← hf 0 (Nat.zero_le N)] at hmul
    have hfac : PowerSeries.coeff 0 f₁ * (PowerSeries.coeff k f₁⁻¹ - PowerSeries.coeff k f₂⁻¹) = 0 := by
      linear_combination hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hf0)

private def clearedEvalPoly_od (Q : MvPolynomial (Vertex 4) K) (N D : Vertex 4 → Polynomial K) :
    Polynomial K :=
  ∑ s ∈ Q.support, Polynomial.C (Q.coeff s) *
    ∏ v : Vertex 4, if s v = 1 then N v else D v

private theorem eval_clearedEvalPoly_od {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (N D : Vertex 4 → Polynomial K) (t : K) (hD : ∀ v : Vertex 4, (D v).eval t ≠ 0) :
    (clearedEvalPoly_od Q N D).eval t =
      (∏ v : Vertex 4, (D v).eval t) * MvPolynomial.eval (fun v ↦ (N v).eval t / (D v).eval t) Q := by
  classical
  unfold clearedEvalPoly_od
  rw [Polynomial.eval_finsetSum]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, eval_monomial]
  have hterm : (∏ v : Vertex 4, (if s v = 1 then N v else D v).eval t) =
      (∏ v : Vertex 4, (D v).eval t) * (s.prod fun v e ↦ ((N v).eval t / (D v).eval t) ^ e) := by
    rw [Finsupp.prod]
    have hprod_all : (∏ v ∈ s.support, ((N v).eval t / (D v).eval t) ^ s v) =
        ∏ v : Vertex 4, ((N v).eval t / (D v).eval t) ^ s v := by
      refine Finset.prod_subset (Finset.subset_univ s.support) fun v _ hvn ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hvn, pow_zero]
    rw [hprod_all, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hle : s v ≤ 1 := (monomial_le_degreeOf v hs).trans (hMA v)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [h0]
    · simp only [h1, ite_true, pow_one]; field_simp [hD v]
  rw [hterm]; ring

private theorem coe_clearedEvalPoly_od_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (N D : Vertex 4 → Polynomial K) (invD : Vertex 4 → PowerSeries K)
    (hinv : ∀ v : Vertex 4, (D v : PowerSeries K) * invD v = 1) :
    (clearedEvalPoly_od Q N D : PowerSeries K) =
      (∏ v : Vertex 4, (D v : PowerSeries K)) *
        eval₂ PowerSeries.C (fun v ↦ (N v : PowerSeries K) * invD v) Q := by
  classical
  unfold clearedEvalPoly_od
  rw [coePS_sum_od]
  conv_rhs => rw [Q.as_sum, eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Polynomial.coe_mul, Polynomial.coe_C, coePS_prod_od, eval₂_monomial]
  have hterm : (∏ v : Vertex 4, ((if s v = 1 then N v else D v : Polynomial K) : PowerSeries K)) =
      (∏ v : Vertex 4, (D v : PowerSeries K)) *
        (s.prod fun v e ↦ ((N v : PowerSeries K) * invD v) ^ e) := by
    rw [Finsupp.prod]
    have hprod_all : (∏ v ∈ s.support, ((N v : PowerSeries K) * invD v) ^ s v) =
        ∏ v : Vertex 4, ((N v : PowerSeries K) * invD v) ^ s v := by
      refine Finset.prod_subset (Finset.subset_univ s.support) fun v _ hvn ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hvn, pow_zero]
    rw [hprod_all, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hle : s v ≤ 1 := (monomial_le_degreeOf v hs).trans (hMA v)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [h0]
    · simp only [h1, ite_true, pow_one]
      calc (N v : PowerSeries K) = (N v : PowerSeries K) * ((D v : PowerSeries K) * invD v) := by
            rw [hinv v, mul_one]
        _ = (D v : PowerSeries K) * ((N v : PowerSeries K) * invD v) := by ring
  rw [hterm]; ring

private theorem lower4_oneStepBg5_od (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (j : Fin 5) :
    lower4 (oneStepBg5 P x) j = update (splitProfX P x) top4V 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw4 : weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
      rw [weight_insertNth_false_od]; decide
    simp [lower4, ext0, hw4]
  · rw [update_of_ne hv]
    have hlt : weight v < 4 := Cube.CountingCompletion.weight_lt_of_ne_top v hv
    have hw : weight (Fin.insertNth j false v : Vertex 5) = weight v := weight_insertNth_false_od j v
    have hlt5 : weight (Fin.insertNth j false v : Vertex 5) < 4 := by omega
    simp only [lower4, ext0, hlt5, ↓reduceDIte, oneStepBg5, splitProfX_eq_weightFin5]
    congr 1; exact Fin.ext hw

private theorem eval_lowerA4_oneStepBg5_od {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (j : Fin 5) :
    MvPolynomial.eval (oneStepBg5 P x) (lowerA4 (polyFn P) j) = MvPolynomial.eval x (allDegA P) := by
  rw [eval_lowerA4 (multiAffine4_polyFn hMA), lower4_oneStepBg5_od]
  have hs : slope4 (polyFn P) (update (splitProfX P x) top4V 0) =
      MvPolynomial.eval (splitProfX P x) (pderiv top4V P) := by
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX P x) 1
    have h3 : update (update (splitProfX P x) top4V 0) top4V 1 = update (splitProfX P x) top4V 1 := by simp
    have h4 : update (update (splitProfX P x) top4V 0) top4V 0 = update (splitProfX P x) top4V 0 := by simp
    unfold slope4 polyFn; rw [h3, h4]; linear_combination h1
  rw [hs, eval_pderiv_top4V_splitProfX hMA]

private theorem eval_lowerB4_oneStepBg5_od {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (j : Fin 5) :
    MvPolynomial.eval (oneStepBg5 P x) (lowerB4 (polyFn P) j) =
      -(x4Val P x * MvPolynomial.eval x (allDegA P)) := by
  rw [eval_lowerB4 (multiAffine4_polyFn hMA), lower4_oneStepBg5_od]
  change MvPolynomial.eval (update (splitProfX P x) top4V 0) P = _
  have htop : splitProfX P x top4V = x4Val P x := by
    rw [congrFun (splitProfX_eq_weightFin5 P x) top4V, weightFin5_top4V]; rfl
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (splitProfX P x) (x4Val P x)
  have hself : update (splitProfX P x) top4V (x4Val P x) = splitProfX P x := by
    rw [← htop, update_eq_self]
  rw [hself, eval_splitProfX_eq_zero hMA hΔ hα, eval_pderiv_top4V_splitProfX hMA] at h1
  linear_combination -h1

/-- General formal-curve lower-face power-series solve `z_j(ε) = -B_j(bg5 + u) / A_j(bg5 + u)`. -/
def genLowerZ (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (j : Fin 5) : PowerSeries K :=
  -(eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M) (lowerB4 (polyFn P) j)) *
    (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M) (lowerA4 (polyFn P) j))⁻¹

/-- General formal-curve upper-face power-series assignment on `Vertex 4` with top value `c : K`. -/
def genUpSer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (i : Fin 5) (c : K) (v : Vertex 4) : PowerSeries K :=
  if h : weight (Fin.insertNth i true v : Vertex 5) < 4 then
    PowerSeries.C (oneStepBg5 P x ⟨Fin.insertNth i true v, h⟩) + u ⟨Fin.insertNth i true v, h⟩
  else if weight (Fin.insertNth i true v : Vertex 5) = 4 then
    genLowerZ P x u (missCoord (Fin.insertNth i true v))
  else PowerSeries.C c

/-- General formal-curve upper-face `P`-evaluation power series. -/
def genUpBSer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (i : Fin 5) (c : K) : PowerSeries K :=
  eval₂ PowerSeries.C (genUpSer P x u i c) P

/-- General formal-curve upper-face `(pderiv top4V P)`-evaluation power series. -/
def genUpASer (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (u : Cube.InitialVertex 4 → PowerSeries K) (i : Fin 5) : PowerSeries K :=
  eval₂ PowerSeries.C (genUpSer P x u i 0) (pderiv top4V P)

theorem coeff_zero_genLowerZ {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (j : Fin 5) :
    PowerSeries.coeff 0 (genLowerZ P x u j) = x4Val P x := by
  unfold genLowerZ
  set fA := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M) (lowerA4 (polyFn P) j)
  set fB := eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M) (lowerB4 (polyFn P) j)
  have hf0 : (fun M ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 P x M) + u M)) = oneStepBg5 P x := by
    funext M; rw [map_add, PowerSeries.coeff_zero_C, hu0 M, add_zero]
  have hcA : PowerSeries.coeff 0 fA = MvPolynomial.eval x (allDegA P) := by
    rw [coeff_zero_eval₂_PS_od, hf0, eval_lowerA4_oneStepBg5_od hMA]
  have hcB : PowerSeries.coeff 0 fB = -(x4Val P x * MvPolynomial.eval x (allDegA P)) := by
    rw [coeff_zero_eval₂_PS_od, hf0, eval_lowerB4_oneStepBg5_od hMA hΔ hα]
  have hmul : fA * fA⁻¹ = 1 := PowerSeries.mul_inv_cancel fA
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hcA]; exact hA)
  have hinv0 : PowerSeries.coeff 0 fA⁻¹ = (MvPolynomial.eval x (allDegA P))⁻¹ := by
    have h0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff, hcA] at h0
    field_simp [hA]; linear_combination h0
  have hc_mul : PowerSeries.coeff 0 (-fB * fA⁻¹) = -(PowerSeries.coeff 0 fB) * PowerSeries.coeff 0 fA⁻¹ := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_neg, ← PowerSeries.coeff_zero_eq_constantCoeff]
  rw [hc_mul, hcB, hinv0]
  field_simp [hA]

theorem coeff_zero_genUpSer {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (i : Fin 5) (c : K) (v : Vertex 4) :
    PowerSeries.coeff 0 (genUpSer P x u i c v) = oneStepProfY P x c v := by
  unfold genUpSer
  split_ifs with h1 h2
  · rw [map_add, PowerSeries.coeff_zero_C, hu0, add_zero]
    simp only [oneStepBg5, oneStepProfY]
    have hw : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := weight_insertNth_true_od i v
    have hv3 : weight v ≤ 2 := by omega
    have hlt : weight v < 5 := by omega
    have hwf : weightFin5 v = ⟨weight v, hlt⟩ := rfl
    rw [hwf]
    generalize hkv : weight v = k at hv3 hlt hw
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [hw]
  · rw [coeff_zero_genLowerZ hMA hΔ hα hA hu0]
    have hw : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := weight_insertNth_true_od i v
    have hwf : weightFin5 v = 3 := Fin.ext (by show weight v = 3; omega)
    simp [oneStepProfY, hwf]
  · rw [PowerSeries.coeff_zero_C]
    have hw : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := weight_insertNth_true_od i v
    have hle := Cube.CountingCompletion.weight_le v
    have hwf : weightFin5 v = 4 := Fin.ext (by show weight v = 4; omega)
    simp [oneStepProfY, hwf]

private theorem eval_aeval_poly_od {σ : Type*} (cur : σ → Polynomial K) (F : MvPolynomial σ K) (t : K) :
    (aeval cur F).eval t = MvPolynomial.eval (fun v ↦ (cur v).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

private theorem coe_aeval_poly_od {σ : Type*} (cur : σ → Polynomial K) (F : MvPolynomial σ K) :
    ((aeval cur F : Polynomial K) : PowerSeries K) =
      eval₂ PowerSeries.C (fun v ↦ (cur v : PowerSeries K)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.coe_add, eval₂_add, hp, hq]
  | mul_X p v hp => rw [map_mul, Polynomial.coe_mul, eval₂_mul, aeval_X, eval₂_X, hp]

/-- General polynomial-curve cross identity (`cur : InitialVertex 4 → Polynomial K` with `cur M (0) = bg5 M`). -/
private theorem allDeg_oneStep_polyCurve_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    {x : Fin 4 → K} (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (p : Cube.InitialVertex 4 → Polynomial K) (hp0 : ∀ M, (p M).eval 0 = 0)
    (i l : Fin 5) (c : K) :
    genUpBSer P x (fun M ↦ (p M : PowerSeries K)) i c *
      genUpASer P x (fun M ↦ (p M : PowerSeries K)) l =
    genUpBSer P x (fun M ↦ (p M : PowerSeries K)) l c *
      genUpASer P x (fun M ↦ (p M : PowerSeries K)) i := by
  classical
  let u : Cube.InitialVertex 4 → PowerSeries K := fun M ↦ (p M : PowerSeries K)
  let cur : Cube.InitialVertex 4 → Polynomial K := fun M ↦ Polynomial.C (oneStepBg5 P x M) + p M
  have hcur_ps (M : Cube.InitialVertex 4) :
      (cur M : PowerSeries K) = PowerSeries.C (oneStepBg5 P x M) + u M := by
    simp [cur, u, Polynomial.coe_add, Polynomial.coe_C]
  have hcur0 (M : Cube.InitialVertex 4) : (cur M).eval 0 = oneStepBg5 P x M := by
    simp [cur, hp0 M]
  -- Reduce arbitrary `c` to `c = 0` via multiaffineness in `top4V`:
  suffices h0 : genUpBSer P x u i 0 * genUpASer P x u l =
      genUpBSer P x u l 0 * genUpASer P x u i by
    have hshift (j : Fin 5) :
        genUpBSer P x u j c = genUpBSer P x u j 0 + PowerSeries.C c * genUpASer P x u j := by
      unfold genUpBSer genUpASer
      have hdecomp : P = killVar top4V P + X top4V * pderiv top4V P := eq_killVar_add_X_mul_pderiv hMA
      have hagree (v : Vertex 4) (hvt : v ≠ top4V) :
          genUpSer P x u j c v = genUpSer P x u j 0 v := by
        unfold genUpSer
        have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hvt
        have hw := weight_insertNth_true_od j v
        have hcases : weight (Fin.insertNth j true v : Vertex 5) < 4 ∨
            weight (Fin.insertNth j true v : Vertex 5) = 4 := by omega
        rcases hcases with h1 | h2
        · simp [h1]
        · simp [h2]
      have hkill_eq := eval₂_eq_of_degreeOf_zero PowerSeries.C (degreeOf_killVar_self top4V P) hagree
      have hpd_eq := eval₂_eq_of_degreeOf_zero PowerSeries.C (degreeOf_pderiv_self_eq_zero hMA) hagree
      have htop_c : genUpSer P x u j c top4V = PowerSeries.C c := by
        unfold genUpSer; simp [weight_insertNth_true_top4V_od]
      have htop_0 : genUpSer P x u j 0 top4V = 0 := by
        unfold genUpSer; simp [weight_insertNth_true_top4V_od]
      have hevP (f : Vertex 4 → PowerSeries K) :
          eval₂ PowerSeries.C f P = eval₂ PowerSeries.C f (killVar top4V P) +
            f top4V * eval₂ PowerSeries.C f (pderiv top4V P) := by
        rw [← eval₂_X PowerSeries.C f top4V, ← eval₂_mul, ← eval₂_add, ← hdecomp]
      rw [hevP (genUpSer P x u j c), hevP (genUpSer P x u j 0),
        hkill_eq, hpd_eq, htop_c, htop_0, zero_mul, add_zero]
    rw [hshift i, hshift l]
    linear_combination h0
  let N (j : Fin 5) (v : Vertex 4) : Polynomial K := aeval cur (upperN4 (polyFn P) 0 j v)
  let D (j : Fin 5) (v : Vertex 4) : Polynomial K := aeval cur (upperD4 (polyFn P) 1 j v)
  let invD (j : Fin 5) (v : Vertex 4) : PowerSeries K :=
    if weight (Fin.insertNth j true v : Vertex 5) < 4 then 1
    else if weight (Fin.insertNth j true v : Vertex 5) = 4 then
      ((aeval cur (lowerA4 (polyFn P) (missCoord (Fin.insertNth j true v))) : Polynomial K) : PowerSeries K)⁻¹
    else 1
  have hlowA_inv (r : Fin 5) :
      ((aeval cur (lowerA4 (polyFn P) r) : Polynomial K) : PowerSeries K) *
      ((aeval cur (lowerA4 (polyFn P) r) : Polynomial K) : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, eval_aeval_poly_od]
      have h0' : (fun M ↦ (cur M).eval 0) = oneStepBg5 P x := funext hcur0
      rw [h0', eval_lowerA4_oneStepBg5_od hMA]; exact hA)
  have hD_inv (j : Fin 5) (v : Vertex 4) : (D j v : PowerSeries K) * invD j v = 1 := by
    dsimp only [D, invD, upperD4]
    split_ifs
    · simp
    · exact hlowA_inv _
    · simp
  have hN_inv_eq (j : Fin 5) (v : Vertex 4) :
      (N j v : PowerSeries K) * invD j v = genUpSer P x u j 0 v := by
    dsimp only [N, invD, upperN4, genUpSer, genLowerZ]
    split_ifs with h1 h2
    · simp [hcur_ps]
    · simp only [map_neg, Polynomial.coe_neg, coe_aeval_poly_od, hcur_ps]
    · simp
  have hQMA : MultiAffine4 (polyFn P) := multiAffine4_polyFn hMA
  have hPD_MA : IsMultiAffine (pderiv top4V P) := fun v ↦ (pderiv_degreeOf_le_od top4V v P).trans (hMA v)
  have hmatch (j : Fin 5) :
      aeval cur (upperB4 (polyFn P) j) = clearedEvalPoly_od P (N j) (D j) ∧
      aeval cur (upperA4 (polyFn P) j) = clearedEvalPoly_od (pderiv top4V P) (N j) (D j) := by
    let pProd : Polynomial K := ∏ r : Fin 5, aeval cur (lowerA4 (polyFn P) r)
    have hpProd_ne : pProd ≠ 0 := by
      intro h0'
      have hev := congrArg (Polynomial.eval 0) h0'
      rw [Polynomial.eval_zero, Polynomial.eval_prod] at hev
      have hterm : ∀ r : Fin 5, (aeval cur (lowerA4 (polyFn P) r)).eval 0 = MvPolynomial.eval x (allDegA P) := by
        intro r; rw [eval_aeval_poly_od]
        have h0'' : (fun M ↦ (cur M).eval 0) = oneStepBg5 P x := funext hcur0
        rw [h0'', eval_lowerA4_oneStepBg5_od hMA]
      simp_rw [hterm] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ hA) hev
    have hpoly_eq : ∀ q₁ q₂ : Polynomial K,
        (∀ t : K, pProd.eval t ≠ 0 → q₁.eval t = q₂.eval t) → q₁ = q₂ := by
      intro q₁ q₂ hagree
      apply sub_eq_zero.mp
      by_contra hne
      have hsub : Set.univ \ (pProd.roots.toFinset : Set K) ⊆ ((q₁ - q₂).roots.toFinset : Set K) := by
        rintro t ⟨_, htp⟩
        have hpt : pProd.eval t ≠ 0 := fun h0' ↦
          htp (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpProd_ne).mpr h0')))
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
          (by simp [hagree t hpt])))
      have hinf : (Set.univ \ (pProd.roots.toFinset : Set K)).Infinite :=
        Set.Infinite.sdiff Set.infinite_univ (Finset.finite_toSet _)
      exact hinf ((Finset.finite_toSet _).subset hsub)
    have hD_eval (t : K) (ht : pProd.eval t ≠ 0) :
        (∀ r : Fin 5, slope4 (polyFn P) (lower4 (fun M ↦ (cur M).eval t) r) ≠ 0) ∧
        (∀ v : Vertex 4, (D j v).eval t ≠ 0) ∧
        (∏ v : Vertex 4, (D j v).eval t) = upperScale4 (polyFn P) (fun M ↦ (cur M).eval t) j ∧
        (fun v : Vertex 4 ↦ (N j v).eval t / (D j v).eval t) =
          upper4 (polyFn P) (fun M ↦ (cur M).eval t) j := by
      rw [Polynomial.eval_prod] at ht
      have hlow_ne : ∀ r : Fin 5, MvPolynomial.eval (fun M ↦ (cur M).eval t) (lowerA4 (polyFn P) r) ≠ 0 := by
        intro r
        have := (Finset.prod_ne_zero_iff.mp ht) r (Finset.mem_univ r)
        rwa [eval_aeval_poly_od] at this
      have hlow : ∀ r : Fin 5, slope4 (polyFn P) (lower4 (fun M ↦ (cur M).eval t) r) ≠ 0 := fun r ↦ by
        rw [← eval_lowerA4 hQMA]; exact hlow_ne r
      have hDv : ∀ v : Vertex 4, (D j v).eval t ≠ 0 := by
        intro v; dsimp only [D]; rw [eval_aeval_poly_od]; unfold upperD4
        split_ifs
        · simp
        · exact hlow_ne _
        · simp
      refine ⟨hlow, hDv, ?_, ?_⟩
      · unfold upperScale4
        refine Finset.prod_congr rfl fun v _ ↦ by dsimp only [D]; rw [eval_aeval_poly_od]
      · funext v
        dsimp only [N, D]; rw [eval_aeval_poly_od, eval_aeval_poly_od]
        unfold upperN4 upperD4 upper4
        split_ifs with h1 h2
        · simp [ext1, h1]
        · simp only [map_neg, eval_lowerB4 hQMA, eval_lowerA4 hQMA]
          rw [ext1, dite_eq_right h1, ite_eq_left h2]
          simp [lowerVal4, solve4, lower4_update_top]
        · simp [ext1, h1, h2]
    refine ⟨hpoly_eq _ _ fun t ht ↦ ?_, hpoly_eq _ _ fun t ht ↦ ?_⟩
    · obtain ⟨hlow, hDv, hscale, hup⟩ := hD_eval t ht
      rw [eval_aeval_poly_od, eval_upperB4 hQMA _ hlow, eval_clearedEvalPoly_od hMA (N j) (D j) t hDv, hscale, hup]
      rfl
    · obtain ⟨hlow, hDv, hscale, hup⟩ := hD_eval t ht
      rw [eval_aeval_poly_od, eval_upperA4 hQMA _ hlow, eval_clearedEvalPoly_od hPD_MA (N j) (D j) t hDv, hscale, hup]
      congr 1
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (upper4 (polyFn P) (fun M ↦ (cur M).eval t) j) 1
      change MvPolynomial.eval (update _ top4V 1) P - MvPolynomial.eval (update _ top4V 0) P =
        MvPolynomial.eval _ (pderiv top4V P)
      linear_combination h1
  have hcross0 : aeval cur (crossPoly4 (polyFn P) i l) = 0 := by
    rw [crossPoly4_eq_zero_of_consistent5 hQMA hc i l, map_zero]
  simp only [crossPoly4, map_sub, map_mul, (hmatch i).1, (hmatch i).2, (hmatch l).1, (hmatch l).2] at hcross0
  have hps0 : ((clearedEvalPoly_od P (N i) (D i) * clearedEvalPoly_od (pderiv top4V P) (N l) (D l) -
      clearedEvalPoly_od P (N l) (D l) * clearedEvalPoly_od (pderiv top4V P) (N i) (D i) : Polynomial K) : PowerSeries K) = 0 := by
    rw [hcross0]; simp
  rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
    coe_clearedEvalPoly_od_eq hMA (N i) (D i) (invD i) (hD_inv i),
    coe_clearedEvalPoly_od_eq hPD_MA (N l) (D l) (invD l) (hD_inv l),
    coe_clearedEvalPoly_od_eq hMA (N l) (D l) (invD l) (hD_inv l),
    coe_clearedEvalPoly_od_eq hPD_MA (N i) (D i) (invD i) (hD_inv i)] at hps0
  simp_rw [hN_inv_eq] at hps0
  set SDi : PowerSeries K := ∏ v : Vertex 4, (D i v : PowerSeries K)
  set SDl : PowerSeries K := ∏ v : Vertex 4, (D l v : PowerSeries K)
  have hSDi_inv : SDi * (∏ v : Vertex 4, invD i v) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun v _ ↦ hD_inv i v
  have hSDl_inv : SDl * (∏ v : Vertex 4, invD l v) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun v _ ↦ hD_inv l v
  have hfac : (SDi * SDl) * (genUpBSer P x u i 0 * genUpASer P x u l -
      genUpBSer P x u l 0 * genUpASer P x u i) = 0 := by
    unfold genUpBSer genUpASer
    linear_combination hps0
  have hres : genUpBSer P x u i 0 * genUpASer P x u l -
      genUpBSer P x u l 0 * genUpASer P x u i = 0 := by
    calc _ = ((SDi * ∏ v, invD i v) * (SDl * ∏ v, invD l v)) * _ := by rw [hSDi_inv, hSDl_inv, one_mul, one_mul]
      _ = ((∏ v, invD i v) * (∏ v, invD l v)) *
            ((SDi * SDl) * (genUpBSer P x u i 0 * genUpASer P x u l -
              genUpBSer P x u l 0 * genUpASer P x u i)) := by ring
      _ = 0 := by rw [hfac, mul_zero]
  exact sub_eq_zero.mp hres

private theorem coeff_le_genUpSer_of_coeff_le {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x : Fin 4 → K} (hA : MvPolynomial.eval x (allDegA P) ≠ 0) {N : ℕ}
    {u₁ u₂ : Cube.InitialVertex 4 → PowerSeries K}
    (hu0 : ∀ M, PowerSeries.coeff 0 (u₁ M) = 0)
    (hu : ∀ M k, k ≤ N → PowerSeries.coeff k (u₁ M) = PowerSeries.coeff k (u₂ M))
    (i : Fin 5) (c : K) (v : Vertex 4) :
    ∀ k ≤ N, PowerSeries.coeff k (genUpSer P x u₁ i c v) =
      PowerSeries.coeff k (genUpSer P x u₂ i c v) := by
  intro k hk
  unfold genUpSer
  split_ifs with h1 h2
  · simp [hu _ k hk]
  · unfold genLowerZ
    have hbg (M : Cube.InitialVertex 4) (j : ℕ) (hj : j ≤ N) :
        PowerSeries.coeff j (PowerSeries.C (oneStepBg5 P x M) + u₁ M) =
          PowerSeries.coeff j (PowerSeries.C (oneStepBg5 P x M) + u₂ M) := by
      simp [hu M j hj]
    have hA0 : PowerSeries.coeff 0
        (eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u₁ M)
          (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v)))) ≠ 0 := by
      rw [coeff_zero_eval₂_PS_od]
      have hf0 : (fun M ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepBg5 P x M) + u₁ M)) = oneStepBg5 P x := by
        funext M; rw [map_add, PowerSeries.coeff_zero_C, hu0 M, add_zero]
      rw [hf0, eval_lowerA4_oneStepBg5_od hMA]; exact hA
    refine coeff_le_mul_of_coeff_le
      (fun j hj ↦ by
        rw [map_neg, map_neg]
        exact congrArg (- ·) (coeff_le_eval₂_of_coeff_le _ hbg j (hj.trans hk)))
      (fun j hj ↦ coeff_le_inv_of_coeff_le hA0 (coeff_le_eval₂_of_coeff_le _ hbg) j (hj.trans hk))
      k le_rfl
  · rfl

/-- **All-Order General Formal-Curve Cross Identity (ALL degrees `d ≤ 16`):**
for ANY formal perturbation curve `u : InitialVertex 4 → PowerSeries K` with `∀ M, coeff 0 (u M) = 0`,
`genUpBSer P x u i c * genUpASer P x u l = genUpBSer P x u l c * genUpASer P x u i`! -/
theorem allDeg_oneStep_general_series_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    {x : Fin 4 → K} (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (u : Cube.InitialVertex 4 → PowerSeries K) (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (i l : Fin 5) (c : K) :
    genUpBSer P x u i c * genUpASer P x u l =
      genUpBSer P x u l c * genUpASer P x u i := by
  ext N
  let p : Cube.InitialVertex 4 → Polynomial K := fun M ↦
    ∑ k ∈ Finset.range (N + 1), Polynomial.C (PowerSeries.coeff k (u M)) * Polynomial.X ^ k
  have hp0 (M : Cube.InitialVertex 4) : (p M).eval 0 = 0 := by
    dsimp only [p]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    cases k with
    | zero => simp [hu0 M]
    | succ k' => simp [zero_pow (Nat.succ_ne_zero k')]
  have hpu (M : Cube.InitialVertex 4) (k : ℕ) (hk : k ≤ N) :
      PowerSeries.coeff k (u M) = PowerSeries.coeff k (p M : PowerSeries K) := by
    rw [Polynomial.coeff_coe]
    dsimp only [p]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (Ne.symm hjk), mul_zero]
    · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'
  have hB (j : Fin 5) (k : ℕ) (hk : k ≤ N) :
      PowerSeries.coeff k (genUpBSer P x u j c) =
        PowerSeries.coeff k (genUpBSer P x (fun M ↦ (p M : PowerSeries K)) j c) :=
    coeff_le_eval₂_of_coeff_le P
      (fun v r hr ↦ coeff_le_genUpSer_of_coeff_le hMA hA hu0 hpu j c v r hr) k hk
  have hA' (j : Fin 5) (k : ℕ) (hk : k ≤ N) :
      PowerSeries.coeff k (genUpASer P x u j) =
        PowerSeries.coeff k (genUpASer P x (fun M ↦ (p M : PowerSeries K)) j) :=
    coeff_le_eval₂_of_coeff_le (pderiv top4V P)
      (fun v r hr ↦ coeff_le_genUpSer_of_coeff_le hMA hA hu0 hpu j 0 v r hr) k hk
  rw [coeff_le_mul_of_coeff_le (hB i) (hA' l) N le_rfl,
      coeff_le_mul_of_coeff_le (hB l) (hA' i) N le_rfl,
      allDeg_oneStep_polyCurve_cross_eq hMA hc hA p hp0 i l c]

end GeneralSeriesCross

/-! ## 2. Order-`n` Perturbation Linearity & All-Order Recursive Right-Inverse Lift -/

section AllOrderLift

variable {K : Type*} [Field K]

/-- Order-`n` linearity of `eval₂ PowerSeries.C` under a degree-`n` perturbation (`n ≥ 1`). -/
private theorem coeff_n_eval₂_PS_add_Xn {σ : Type*} [Fintype σ] [DecidableEq σ]
    (Q : MvPolynomial σ K) {n : ℕ} (hn : 1 ≤ n)
    {f f' : σ → PowerSeries K} (δ : σ → K)
    (hlt : ∀ M k, k < n → PowerSeries.coeff k (f' M) = PowerSeries.coeff k (f M))
    (heq : ∀ M, PowerSeries.coeff n (f' M) = PowerSeries.coeff n (f M) + δ M) :
    PowerSeries.coeff n (eval₂ PowerSeries.C f' Q) =
      PowerSeries.coeff n (eval₂ PowerSeries.C f Q) +
        ∑ M : σ, MvPolynomial.eval (fun N ↦ PowerSeries.coeff 0 (f N)) (pderiv M Q) * δ M := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have h0 : PowerSeries.coeff n (PowerSeries.C a) = 0 := by
      rw [PowerSeries.coeff_C]; simp [show n ≠ 0 by omega]
    simp [h0]
  | add p q hp hq =>
    simp only [eval₂_add, map_add, hp, hq, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p w hp =>
    rw [eval₂_mul, eval₂_X, eval₂_mul, eval₂_X]
    have hmul_sub :
        PowerSeries.coeff n (eval₂ PowerSeries.C f' p * f' w) -
        PowerSeries.coeff n (eval₂ PowerSeries.C f p * f w) =
        PowerSeries.coeff 0 (eval₂ PowerSeries.C f p) * δ w +
        (PowerSeries.coeff n (eval₂ PowerSeries.C f' p) - PowerSeries.coeff n (eval₂ PowerSeries.C f p)) *
          PowerSeries.coeff 0 (f w) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
      have hne0n : (0, n) ≠ (n, 0) := fun h ↦ by
        have := congrArg Prod.fst h; omega
      have hmem0 : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
      have hmemn : (n, 0) ∈ (Finset.antidiagonal n).erase (0, n) :=
        Finset.mem_erase.mpr ⟨hne0n.symm, Finset.mem_antidiagonal.mpr (add_zero n)⟩
      rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmemn]
      have hrest : ∑ ab ∈ ((Finset.antidiagonal n).erase (0, n)).erase (n, 0),
          (PowerSeries.coeff ab.1 (eval₂ PowerSeries.C f' p) * PowerSeries.coeff ab.2 (f' w) -
           PowerSeries.coeff ab.1 (eval₂ PowerSeries.C f p) * PowerSeries.coeff ab.2 (f w)) = 0 := by
        refine Finset.sum_eq_zero fun ab hab ↦ ?_
        have hnen := Finset.ne_of_mem_erase hab
        have hmem1 := Finset.mem_of_mem_erase hab
        have hne0 := Finset.ne_of_mem_erase hmem1
        have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hmem1)
        have hlt1 : ab.1 < n := by
          by_contra hge
          have h1 : ab.1 = n := by omega
          have h2 : ab.2 = 0 := by omega
          exact hnen (Prod.ext h1 h2)
        have hlt2 : ab.2 < n := by
          by_contra hge
          have h2 : ab.2 = n := by omega
          have h1 : ab.1 = 0 := by omega
          exact hne0 (Prod.ext h1 h2)
        have hp_eq := coeff_le_eval₂_of_coeff_le p
          (fun v j hj ↦ hlt v j (by omega)) ab.1 le_rfl
        rw [hp_eq, hlt w ab.2 hlt2, sub_self]
      rw [hrest, add_zero]
      have hp0_eq : PowerSeries.coeff 0 (eval₂ PowerSeries.C f' p) =
          PowerSeries.coeff 0 (eval₂ PowerSeries.C f p) :=
        coeff_le_eval₂_of_coeff_le p (fun v j hj ↦ hlt v j (by omega)) 0 le_rfl
      rw [hp0_eq, heq w, hlt w 0 (by omega)]; ring
    have hleib : (∑ M : σ, MvPolynomial.eval (fun N ↦ PowerSeries.coeff 0 (f N)) (pderiv M (p * X w)) * δ M) =
        MvPolynomial.eval (fun N ↦ PowerSeries.coeff 0 (f N)) p * δ w +
        PowerSeries.coeff 0 (f w) *
          (∑ M : σ, MvPolynomial.eval (fun N ↦ PowerSeries.coeff 0 (f N)) (pderiv M p) * δ M) := by
      have hterm (M : σ) :
          MvPolynomial.eval (fun N ↦ PowerSeries.coeff 0 (f N)) (pderiv M (p * X w)) * δ M =
          (if w = M then MvPolynomial.eval (fun N ↦ PowerSeries.coeff 0 (f N)) p * δ w else 0) +
          PowerSeries.coeff 0 (f w) *
            (MvPolynomial.eval (fun N ↦ PowerSeries.coeff 0 (f N)) (pderiv M p) * δ M) := by
        simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, eval_X]
        by_cases hMw : w = M
        · subst hMw; simp; ring
        · simp [hMw]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single w]
      · simp
      · intro M _ hMw; simp [Ne.symm hMw]
      · intro hw; exact absurd (Finset.mem_univ w) hw
    rw [hleib, ← coeff_zero_eval₂_PS_od]
    linear_combination hmul_sub + PowerSeries.coeff 0 (f w) * hp

/-- First-order linearity of `genLowerZ` directly matched to `ZFormK g j` via `coeff_one_oneStepLowerZ`! -/
private theorem coeff_n_genLowerZ_add_Xn [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n)
    {u u' : Cube.InitialVertex 4 → PowerSeries K} (δ : Cube.InitialVertex 4 → K)
    (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (hlt : ∀ M k, k < n → PowerSeries.coeff k (u' M) = PowerSeries.coeff k (u M))
    (heq : ∀ M, PowerSeries.coeff n (u' M) = PowerSeries.coeff n (u M) + δ M)
    (j : Fin 5) :
    let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
    PowerSeries.coeff n (genLowerZ P x u' j) =
      PowerSeries.coeff n (genLowerZ P x u j) + MvPolynomial.eval δ (ZFormK g j) := by
  intro g
  set f : Cube.InitialVertex 4 → PowerSeries K := fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u M
  set f' : Cube.InitialVertex 4 → PowerSeries K := fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u' M
  have hf0 : (fun M ↦ PowerSeries.coeff 0 (f M)) = oneStepBg5 P x := by
    funext M; rw [show f M = PowerSeries.C (oneStepBg5 P x M) + u M from rfl,
      map_add, PowerSeries.coeff_zero_C, hu0 M, add_zero]
  have hu'0 (M : Cube.InitialVertex 4) : PowerSeries.coeff 0 (u' M) = 0 := by
    rw [hlt M 0 (by omega), hu0 M]
  have hflt (M : Cube.InitialVertex 4) (k : ℕ) (hk : k < n) :
      PowerSeries.coeff k (f' M) = PowerSeries.coeff k (f M) := by
    simp [f, f', hlt M k hk]
  have hfeq (M : Cube.InitialVertex 4) :
      PowerSeries.coeff n (f' M) = PowerSeries.coeff n (f M) + δ M := by
    simp [f, f', heq M]; ring
  set sA := eval₂ PowerSeries.C f (lowerA4 (polyFn P) j)
  set sA' := eval₂ PowerSeries.C f' (lowerA4 (polyFn P) j)
  set sB := eval₂ PowerSeries.C f (lowerB4 (polyFn P) j)
  set sB' := eval₂ PowerSeries.C f' (lowerB4 (polyFn P) j)
  set sZ := genLowerZ P x u j
  set sZ' := genLowerZ P x u' j
  have hsA0 : PowerSeries.coeff 0 sA = MvPolynomial.eval x (allDegA P) := by
    rw [coeff_zero_eval₂_PS_od, hf0, eval_lowerA4_oneStepBg5_od hMA]
  have hsA'0 : PowerSeries.coeff 0 sA' = MvPolynomial.eval x (allDegA P) := by
    rw [coeff_zero_eval₂_PS_od]
    have h0' : (fun M ↦ PowerSeries.coeff 0 (f' M)) = oneStepBg5 P x := by
      funext M; rw [show f' M = PowerSeries.C (oneStepBg5 P x M) + u' M from rfl,
        map_add, PowerSeries.coeff_zero_C, hu'0 M, add_zero]
    rw [h0', eval_lowerA4_oneStepBg5_od hMA]
  have hsZ0 : PowerSeries.coeff 0 sZ = x4Val P x := coeff_zero_genLowerZ hMA hΔ hα hA hu0 j
  have hsZ'0 : PowerSeries.coeff 0 sZ' = x4Val P x := coeff_zero_genLowerZ hMA hΔ hα hA hu'0 j
  have hAZ : sA * sZ + sB = 0 := by
    have hinv : sA * sA⁻¹ = 1 := PowerSeries.mul_inv_cancel sA
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hsA0]; exact hA)
    calc sA * sZ + sB = -(sB * (sA * sA⁻¹)) + sB := by dsimp only [sZ, genLowerZ, sA, sB, f]; ring
      _ = 0 := by rw [hinv, mul_one]; ring
  have hAZ' : sA' * sZ' + sB' = 0 := by
    have hinv : sA' * sA'⁻¹ = 1 := PowerSeries.mul_inv_cancel sA'
      (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hsA'0]; exact hA)
    calc sA' * sZ' + sB' = -(sB' * (sA' * sA'⁻¹)) + sB' := by dsimp only [sZ', genLowerZ, sA', sB', f']; ring
      _ = 0 := by rw [hinv, mul_one]; ring
  have hsub0 : PowerSeries.coeff n (sA' * sZ' - sA * sZ) + (PowerSeries.coeff n sB' - PowerSeries.coeff n sB) = 0 := by
    have h1 := congrArg (PowerSeries.coeff n) hAZ'
    have h2 := congrArg (PowerSeries.coeff n) hAZ
    simp only [map_add, map_zero, map_sub] at h1 h2 ⊢
    linear_combination h1 - h2
  -- Expand `coeff n (sA' * sZ' - sA * sZ)`: all intermediate terms `0 < k < n` cancel!
  have hmul_sub :
      PowerSeries.coeff n (sA' * sZ' - sA * sZ) =
        PowerSeries.coeff 0 sA * (PowerSeries.coeff n sZ' - PowerSeries.coeff n sZ) +
        (PowerSeries.coeff n sA' - PowerSeries.coeff n sA) * PowerSeries.coeff 0 sZ := by
    rw [map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
    have hne0n : (0, n) ≠ (n, 0) := fun h ↦ by have := congrArg Prod.fst h; omega
    have hmem0 : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
    have hmemn : (n, 0) ∈ (Finset.antidiagonal n).erase (0, n) :=
      Finset.mem_erase.mpr ⟨hne0n.symm, Finset.mem_antidiagonal.mpr (add_zero n)⟩
    rw [← Finset.add_sum_erase _ _ hmem0, ← Finset.add_sum_erase _ _ hmemn]
    have hrest : ∑ ab ∈ ((Finset.antidiagonal n).erase (0, n)).erase (n, 0),
        (PowerSeries.coeff ab.1 sA' * PowerSeries.coeff ab.2 sZ' -
         PowerSeries.coeff ab.1 sA * PowerSeries.coeff ab.2 sZ) = 0 := by
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      have hnen := Finset.ne_of_mem_erase hab
      have hmem1 := Finset.mem_of_mem_erase hab
      have hne0 := Finset.ne_of_mem_erase hmem1
      have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hmem1)
      have hlt1 : ab.1 < n := by
        by_contra hge; exact hnen (Prod.ext (by omega) (by omega))
      have hlt2 : ab.2 < n := by
        by_contra hge; exact hne0 (Prod.ext (by omega) (by omega))
      have hA_eq : PowerSeries.coeff ab.1 sA' = PowerSeries.coeff ab.1 sA :=
        coeff_le_eval₂_of_coeff_le _ (fun M r hr ↦ hflt M r (by omega)) ab.1 le_rfl
      have hZ_eq : PowerSeries.coeff ab.2 sZ' = PowerSeries.coeff ab.2 sZ := by
        unfold sZ' sZ genLowerZ
        refine coeff_le_mul_of_coeff_le
          (fun r hr ↦ by
            rw [map_neg, map_neg]
            exact congrArg (- ·) (coeff_le_eval₂_of_coeff_le _ (fun M t ht ↦ hflt M t (by omega)) r hr))
          (fun r hr ↦ coeff_le_inv_of_coeff_le (by rw [hsA'0]; exact hA)
            (coeff_le_eval₂_of_coeff_le _ (fun M t ht ↦ hflt M t (by omega))) r hr)
          ab.2 le_rfl
      rw [hA_eq, hZ_eq, sub_self]
    rw [hrest, add_zero, hsA'0, hsA0, hsZ'0, hsZ0]; ring
  -- Evaluate `coeff n sA' - coeff n sA` and `coeff n sB' - coeff n sB` using `coeff_n_eval₂_PS_add_Xn`:
  have hdA := coeff_n_eval₂_PS_add_Xn (lowerA4 (polyFn P) j) hn δ hflt hfeq
  have hdB := coeff_n_eval₂_PS_add_Xn (lowerB4 (polyFn P) j) hn δ hflt hfeq
  -- Identify the linear form via `n = 1`, `u = 0`, `u' = δ * X` (`oneStepLowerZ` = `genLowerZ`)!
  have hlin_id :
      (∑ M : Cube.InitialVertex 4, MvPolynomial.eval (oneStepBg5 P x) (pderiv M (lowerA4 (polyFn P) j)) * δ M) * x4Val P x +
      (∑ M : Cube.InitialVertex 4, MvPolynomial.eval (oneStepBg5 P x) (pderiv M (lowerB4 (polyFn P) j)) * δ M) =
      -(MvPolynomial.eval x (allDegA P) * MvPolynomial.eval δ (ZFormK g j)) := by
    let u0 : Cube.InitialVertex 4 → PowerSeries K := fun _ ↦ 0
    let u1 : Cube.InitialVertex 4 → PowerSeries K := fun M ↦ PowerSeries.C (δ M) * PowerSeries.X
    let f0 : Cube.InitialVertex 4 → PowerSeries K := fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u0 M
    let f1 : Cube.InitialVertex 4 → PowerSeries K := fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u1 M
    have hf0_eq : (fun M ↦ PowerSeries.coeff 0 (f0 M)) = oneStepBg5 P x := by funext M; simp [f0, u0]
    have hf0_lt (M : Cube.InitialVertex 4) (k : ℕ) (hk : k < 1) :
        PowerSeries.coeff k (f1 M) = PowerSeries.coeff k (f0 M) := by
      have hk0 : k = 0 := by omega
      subst hk0; simp [f0, f1, u0, u1]
    have hf0_1 (M : Cube.InitialVertex 4) :
        PowerSeries.coeff 1 (f1 M) = PowerSeries.coeff 1 (f0 M) + δ M := by
      simp [f0, f1, u0, u1]
    have hA1 := coeff_n_eval₂_PS_add_Xn (lowerA4 (polyFn P) j) le_rfl δ hf0_lt hf0_1
    have hB1 := coeff_n_eval₂_PS_add_Xn (lowerB4 (polyFn P) j) le_rfl δ hf0_lt hf0_1
    rw [hf0_eq] at hA1 hB1
    -- `f0` is constant, so `coeff 1 (eval₂ C f0 Q) = 0`!
    have hconst (Q : MvPolynomial (Cube.InitialVertex 4) K) :
        PowerSeries.coeff 1 (eval₂ PowerSeries.C f0 Q) = 0 := by
      have heq0 : eval₂ PowerSeries.C f0 Q = PowerSeries.C (MvPolynomial.eval (oneStepBg5 P x) Q) := by
        have hf0' : f0 = fun M ↦ PowerSeries.C (oneStepBg5 P x M) := by funext M; simp [f0, u0]
        rw [hf0']
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p M hp => simp [hp]
      rw [heq0, PowerSeries.coeff_C]; simp
    rw [hconst, zero_add] at hA1 hB1
    -- Match `eval₂ C f1` with `aeval (oneStepCur P x δ)`!
    have hmatch1 (Q : MvPolynomial (Cube.InitialVertex 4) K) :
        eval₂ PowerSeries.C f1 Q = ((aeval (oneStepCur P x δ) Q : Polynomial K) : PowerSeries K) := by
      rw [coe_aeval_poly_od]
      congr 1; funext M; simp [f1, u1, oneStepCur, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C]
    have hZ_eq : genLowerZ P x u1 j = oneStepLowerZ P x δ j := by
      unfold genLowerZ oneStepLowerZ
      rw [show (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + u1 M) = f1 from rfl, hmatch1, hmatch1]
    set A1 := eval₂ PowerSeries.C f1 (lowerA4 (polyFn P) j)
    set B1 := eval₂ PowerSeries.C f1 (lowerB4 (polyFn P) j)
    set Z1 := oneStepLowerZ P x δ j
    have hA1_0 : PowerSeries.coeff 0 A1 = MvPolynomial.eval x (allDegA P) := by
      rw [coeff_zero_eval₂_PS_od]
      have : (fun M ↦ PowerSeries.coeff 0 (f1 M)) = oneStepBg5 P x := by
        funext M; simp [f1, u1]
      rw [this, eval_lowerA4_oneStepBg5_od hMA]
    have hZ1_0 : PowerSeries.coeff 0 Z1 = x4Val P x := by
      rw [← hZ_eq]; exact coeff_zero_genLowerZ hMA hΔ hα hA (fun M ↦ by simp [u1]) j
    have hZ1_1 : PowerSeries.coeff 1 Z1 = MvPolynomial.eval δ (ZFormK g j) :=
      coeff_one_oneStepLowerZ hMA hΔ hα hA δ j
    have hAZ1 : A1 * Z1 + B1 = 0 := by
      have hinv : A1 * A1⁻¹ = 1 := PowerSeries.mul_inv_cancel A1
        (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, hA1_0]; exact hA)
      calc A1 * Z1 + B1 = -(B1 * (A1 * A1⁻¹)) + B1 := by
            rw [← hZ_eq]; dsimp only [genLowerZ, A1, B1, f1]; ring
        _ = 0 := by rw [hinv, mul_one]; ring
    have hc1 := congrArg (PowerSeries.coeff 1) hAZ1
    rw [map_add, map_zero, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ] at hc1
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Nat.zero_add, hA1_0, hZ1_0, hZ1_1] at hc1
    have hA1' : PowerSeries.coeff 1 A1 =
        ∑ M : Cube.InitialVertex 4, MvPolynomial.eval (oneStepBg5 P x) (pderiv M (lowerA4 (polyFn P) j)) * δ M := hA1
    have hB1' : PowerSeries.coeff 1 B1 =
        ∑ M : Cube.InitialVertex 4, MvPolynomial.eval (oneStepBg5 P x) (pderiv M (lowerB4 (polyFn P) j)) * δ M := hB1
    linear_combination hc1 - hA1' * x4Val P x - hB1'
  rw [hmul_sub, hsA0, hsZ0] at hsub0
  rw [hf0] at hdA hdB
  have hfac : MvPolynomial.eval x (allDegA P) *
      (PowerSeries.coeff n sZ' - PowerSeries.coeff n sZ - MvPolynomial.eval δ (ZFormK g j)) = 0 := by
    have hdA' : PowerSeries.coeff n sA' - PowerSeries.coeff n sA =
        ∑ M : Cube.InitialVertex 4, MvPolynomial.eval (oneStepBg5 P x) (pderiv M (lowerA4 (polyFn P) j)) * δ M := by
      linear_combination hdA
    have hdB' : PowerSeries.coeff n sB' - PowerSeries.coeff n sB =
        ∑ M : Cube.InitialVertex 4, MvPolynomial.eval (oneStepBg5 P x) (pderiv M (lowerB4 (polyFn P) j)) * δ M := by
      linear_combination hdB
    linear_combination hsub0 - hdA' * x4Val P x - hdB' - hlin_id
  have h0' := (mul_eq_zero.mp hfac).resolve_left hA
  linear_combination h0'

private theorem weight_insertNth_false_lt4_od (j : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    weight (Fin.insertNth j false v : Vertex 5) < 4 := by
  have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
  have hw := weight_insertNth_false_od j v
  omega

private theorem removeNth_ne_top4V_od (M : Cube.InitialVertex 4) (j : Fin 5) (hMj : M.val j = false) :
    (Fin.removeNth j M.val : Vertex 4) ≠ top4V := by
  intro ht
  have hw : weight (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = weight (Fin.removeNth j M.val) := by
    revert j M; decide
  rw [← hMj, Fin.insertNth_self_removeNth, ht] at hw
  have h4 : weight (top4V : Vertex 4) = 4 := by decide
  have hlt := M.prop
  omega

private theorem eval_UFormK_eq_sum_uCoeffK (g : Vertex 4 → K) (i : Fin 5)
    (v : {v : Vertex 4 // v ≠ top4V}) (δ : Cube.InitialVertex 4 → K) :
    MvPolynomial.eval δ (UFormK g i v.val) =
      ∑ M : Cube.InitialVertex 4, uCoeffK g i v M * δ M := by
  classical
  unfold UFormK uCoeffK
  by_cases hw : weight (Fin.insertNth i true v.val : Vertex 5) < 4
  · rw [dite_eq_left hw, eval_X]
    simp only [dite_eq_left hw]
    rw [Finset.sum_eq_single ⟨Fin.insertNth i true v.val, hw⟩]
    · simp
    · intro M _ hM; simp [hM]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hw4 : weight (Fin.insertNth i true v.val : Vertex 5) = 4 := by
      have hlt' := Cube.CountingCompletion.weight_lt_of_ne_top v.val v.prop
      have hw' := weight_insertNth_true_od i v.val
      omega
    rw [dite_eq_right hw, ite_eq_left hw4]
    simp only [dite_eq_right hw]
    rw [eval_ZFormK, ← Finset.sum_neg_distrib]
    set j := missCoord (Fin.insertNth i true v.val)
    have hrhs : (∑ M : Cube.InitialVertex 4,
        (if M.val j = false then -g (Fin.removeNth j M.val) else 0) * δ M) =
        ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ M.val j = false),
          -(g (Fin.removeNth j M.val) * δ M) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      split_ifs <;> ring
    rw [hrhs]
    have hlhs : (∑ w : Vertex 4, -(if hw' : w ≠ top4V then
        g w * δ ⟨Fin.insertNth j false w, weight_insertNth_false_lt4_od j hw'⟩ else 0)) =
        ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ w ≠ top4V),
          if hw' : w ≠ top4V then -(g w * δ ⟨Fin.insertNth j false w, weight_insertNth_false_lt4_od j hw'⟩) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> simp
    change (∑ w : Vertex 4, -(if hw' : w ≠ top4V then
        g w * δ ⟨Fin.insertNth j false w, weight_insertNth_false_lt4_od j hw'⟩ else 0)) = _
    rw [hlhs]
    refine Finset.sum_bij
      (fun w hw' ↦ ⟨Fin.insertNth j false w, weight_insertNth_false_lt4_od j (Finset.mem_filter.mp hw').2⟩)
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun w₁ _ w₂ _ heq ↦ by
        have h' := congrArg (Fin.removeNth j) (congrArg Subtype.val heq)
        simpa using h')
      (fun M hM ↦ by
        have hMj := (Finset.mem_filter.mp hM).2
        refine ⟨Fin.removeNth j M.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, removeNth_ne_top4V_od M j hMj⟩,
          Subtype.ext ?_⟩
        show (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val
        rw [← hMj, Fin.insertNth_self_removeNth])
      (fun w hw' ↦ by
        have hwt := (Finset.mem_filter.mp hw').2
        simp [hwt])

/-- Order-`n` linearity of `genUpSer` matched directly to `uCoeffK g i` (`n ≥ 1`). -/
private theorem coeff_n_genUpSer_add_Xn [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {n : ℕ} (hn : 1 ≤ n)
    {u u' : Cube.InitialVertex 4 → PowerSeries K} (δ : Cube.InitialVertex 4 → K)
    (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (hlt : ∀ M k, k < n → PowerSeries.coeff k (u' M) = PowerSeries.coeff k (u M))
    (heq : ∀ M, PowerSeries.coeff n (u' M) = PowerSeries.coeff n (u M) + δ M)
    (i : Fin 5) (v : {v : Vertex 4 // v ≠ top4V}) :
    let g : Vertex 4 → K := fun w ↦ MvPolynomial.eval (splitProfX P x) (pderiv w P) / MvPolynomial.eval x (allDegA P)
    PowerSeries.coeff n (genUpSer P x u' i 0 v.val) =
      PowerSeries.coeff n (genUpSer P x u i 0 v.val) +
        ∑ M : Cube.InitialVertex 4, uCoeffK g i v M * δ M := by
  intro g
  rw [← eval_UFormK_eq_sum_uCoeffK g i v δ]
  unfold genUpSer UFormK
  by_cases hw : weight (Fin.insertNth i true v.val : Vertex 5) < 4
  · rw [dite_eq_left hw, dite_eq_left hw, dite_eq_left hw, eval_X]
    simp only [map_add, PowerSeries.coeff_C, show n ≠ 0 by omega, ite_false, zero_add, heq]
  · have hw4 : weight (Fin.insertNth i true v.val : Vertex 5) = 4 := by
      have hlt' := Cube.CountingCompletion.weight_lt_of_ne_top v.val v.prop
      have hw' := weight_insertNth_true_od i v.val
      omega
    rw [dite_eq_right hw, dite_eq_right hw, dite_eq_right hw,
      ite_eq_left hw4, ite_eq_left hw4, ite_eq_left hw4]
    exact coeff_n_genLowerZ_add_Xn hMA hΔ hα hA hn δ hu0 hlt heq _

/-- Recursive prefix builder for `exists_series_lift_of_not_hasLeftKernelK`. -/
private def uPrefBuild (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (i : Fin 5)
    (W : Vertex 4 → PowerSeries K) (u₁ : Cube.InitialVertex 4 → K)
    (R : ({v : Vertex 4 // v ≠ top4V} → K) → (Cube.InitialVertex 4 → K)) :
    ℕ → (Cube.InitialVertex 4 → PowerSeries K)
  | 0 => fun _ ↦ 0
  | 1 => fun M ↦ PowerSeries.C (u₁ M) * PowerSeries.X
  | m + 2 =>
    let cur := uPrefBuild P x i W u₁ R (m + 1)
    let err : {v : Vertex 4 // v ≠ top4V} → K := fun v ↦
      PowerSeries.coeff (m + 2) (W v.val) - PowerSeries.coeff (m + 2) (genUpSer P x cur i 0 v.val)
    fun M ↦ cur M + PowerSeries.C (R err M) * PowerSeries.X ^ (m + 2)

/-- **All-Order Recursive Right-Inverse Lift Theorem:**
whenever `¬ HasLeftKernelK g i`, ANY prescribed 15-tuple of power series `W : Vertex 4 → PowerSeries K`
(with `coeff 0 ∘ W = 0` and `W top4V = 0`) and ANY first-order solution `u₁` satisfying
`M_i(u₁) = coeff 1 ∘ W` lift to an EXACT formal curve `u : InitialVertex 4 → PowerSeries K`
with `coeff 0 ∘ u = 0`, `coeff 1 ∘ u = u₁`, and
`genUpSer P x u i c v = PowerSeries.C (oneStepProfY P x c v) + W v` for ALL `v : Vertex 4`! -/
theorem exists_series_lift_of_not_hasLeftKernelK [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {i : Fin 5}
    (hno : ¬ HasLeftKernelK
      (fun w ↦ MvPolynomial.eval (splitProfX P x) (pderiv w P) / MvPolynomial.eval x (allDegA P)) i)
    (W : Vertex 4 → PowerSeries K) (hW0 : ∀ v, PowerSeries.coeff 0 (W v) = 0) (hWtop : W top4V = 0)
    (u₁ : Cube.InitialVertex 4 → K)
    (hu₁ : ∀ v : {v : Vertex 4 // v ≠ top4V},
      ∑ M : Cube.InitialVertex 4,
        uCoeffK (fun w ↦ MvPolynomial.eval (splitProfX P x) (pderiv w P) / MvPolynomial.eval x (allDegA P)) i v M *
          u₁ M = PowerSeries.coeff 1 (W v.val)) :
    ∃ u : Cube.InitialVertex 4 → PowerSeries K,
      (∀ M, PowerSeries.coeff 0 (u M) = 0) ∧
      (∀ M, PowerSeries.coeff 1 (u M) = u₁ M) ∧
      (∀ (c : K) (v : Vertex 4), genUpSer P x u i c v = PowerSeries.C (oneStepProfY P x c v) + W v) := by
  classical
  let g : Vertex 4 → K := fun w ↦ MvPolynomial.eval (splitProfX P x) (pderiv w P) / MvPolynomial.eval x (allDegA P)
  have hri := exists_rightInv_of_not_hasLeftKernelK hno
  choose yInv hyInv using hri
  let R (err : {v : Vertex 4 // v ≠ top4V} → K) (M : Cube.InitialVertex 4) : K :=
    ∑ w : {v : Vertex 4 // v ≠ top4V}, err w * yInv w M
  have hR_inv (err : {v : Vertex 4 // v ≠ top4V} → K) (v : {v : Vertex 4 // v ≠ top4V}) :
      ∑ M : Cube.InitialVertex 4, uCoeffK g i v M * R err M = err v := by
    dsimp only [R]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single v]
    · have hsum : (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * (err v * yInv v M)) =
          err v * (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * yInv v M) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun M _ ↦ by ring
      rw [hsum, hyInv v v, ite_eq_left rfl, mul_one]
    · intro w _ hwv
      have hsum : (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * (err w * yInv w M)) =
          err w * (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * yInv w M) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun M _ ↦ by ring
      rw [hsum, hyInv w v, ite_eq_right (Ne.symm hwv), mul_zero]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  let uPref := uPrefBuild P x i W u₁ R
  have huPref_zero (n : ℕ) (M : Cube.InitialVertex 4) : PowerSeries.coeff 0 (uPref n M) = 0 := by
    induction n with
    | zero => simp [uPref, uPrefBuild]
    | succ m ih =>
      cases m with
      | zero => simp [uPref, uPrefBuild]
      | succ k =>
        dsimp only [uPref, uPrefBuild]
        rw [map_add, ih, zero_add, PowerSeries.coeff_C_mul_X_pow]
        simp
  have huPref_step_lt (n : ℕ) (hn : 1 ≤ n) (M : Cube.InitialVertex 4) (j : ℕ) (hj : j ≤ n) :
      PowerSeries.coeff j (uPref (n + 1) M) = PowerSeries.coeff j (uPref n M) := by
    cases n with
    | zero => omega
    | succ m =>
      dsimp only [uPref, uPrefBuild]
      rw [map_add, PowerSeries.coeff_C_mul_X_pow, ite_eq_right (by omega), add_zero]
  have huPref_mono (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (M : Cube.InitialVertex 4) (j : ℕ) (hj : j ≤ n) :
      PowerSeries.coeff j (uPref m M) = PowerSeries.coeff j (uPref n M) := by
    induction hnm with
    | refl => rfl
    | @step k hnk ih =>
      rw [huPref_step_lt k (Nat.le_trans hn hnk) M j (hj.trans hnk), ih]
  have huPref_1 (M : Cube.InitialVertex 4) : PowerSeries.coeff 1 (uPref 1 M) = u₁ M := by
    simp [uPref, uPrefBuild]
  have huPref_match (n : ℕ) (hn : 1 ≤ n) :
      ∀ (v : {v : Vertex 4 // v ≠ top4V}) (k : ℕ), k ≤ n →
        PowerSeries.coeff k (genUpSer P x (uPref n) i 0 v.val) =
          PowerSeries.coeff k (PowerSeries.C (oneStepProfY P x 0 v.val) + W v.val) := by
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        intro v k hk
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · rw [coeff_zero_genUpSer hMA hΔ hα hA (huPref_zero 1) i 0 v.val,
            map_add, PowerSeries.coeff_zero_C, hW0 v.val, add_zero]
        · have h1 := coeff_n_genUpSer_add_Xn hMA hΔ hα hA le_rfl u₁
            (u := fun _ ↦ 0) (u' := uPref 1) (fun _ ↦ by simp)
            (fun M j hj ↦ by
              have hj0 : j = 0 := by omega
              subst hj0; rw [huPref_zero 1 M, map_zero])
            (fun M ↦ by simp [uPref, uPrefBuild]) i v
          have hconst0 : PowerSeries.coeff 1 (genUpSer P x (fun _ ↦ 0) i 0 v.val) = 0 := by
            have h0eq : genUpSer P x (fun _ ↦ 0) i 0 v.val = PowerSeries.C (oneStepProfY P x 0 v.val) := by
              unfold genUpSer
              split_ifs with h1' h2'
              · simp only [add_zero]
                congr 1
                have := coeff_zero_genUpSer hMA hΔ hα hA (u := fun _ ↦ 0) (fun _ ↦ rfl) i 0 v.val
                unfold genUpSer at this
                simp only [h1', ↓reduceDIte, add_zero, PowerSeries.coeff_zero_C] at this
                exact this
              · unfold genLowerZ
                have hce (Q : MvPolynomial (Cube.InitialVertex 4) K) :
                    eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + (0 : PowerSeries K)) Q =
                      PowerSeries.C (MvPolynomial.eval (oneStepBg5 P x) Q) := by
                  simp only [add_zero]
                  induction Q using MvPolynomial.induction_on with
                  | C a => simp
                  | add p q hp hq => simp [hp, hq]
                  | mul_X p M hp => simp [hp]
                rw [hce, hce, eval_lowerA4_oneStepBg5_od hMA, eval_lowerB4_oneStepBg5_od hMA hΔ hα]
                have hinvC : (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹ =
                    PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ := by
                  have hmul : PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ *
                      PowerSeries.C (MvPolynomial.eval x (allDegA P)) = 1 := by
                    rw [← map_mul, inv_mul_cancel₀ hA, map_one]
                  have hmul' : PowerSeries.C (MvPolynomial.eval x (allDegA P)) *
                      (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹ = 1 :=
                    PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.constantCoeff_C]; exact hA)
                  calc (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹
                      = 1 * (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹ := (one_mul _).symm
                    _ = (PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ *
                          PowerSeries.C (MvPolynomial.eval x (allDegA P))) *
                          (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹ := by rw [hmul]
                    _ = PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ *
                          (PowerSeries.C (MvPolynomial.eval x (allDegA P)) *
                            (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹) := by ring
                    _ = PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ := by rw [hmul', mul_one]
                rw [hinvC, ← map_neg, ← map_mul]
                congr 1
                have hw := weight_insertNth_true_od i v.val
                have hwf : weightFin5 v.val = 3 := Fin.ext (by show weight v.val = 3; omega)
                simp only [oneStepProfY, hwf, Matrix.cons_val]
                field_simp [hA]
              · have hw := weight_insertNth_true_od i v.val
                have hle := Cube.CountingCompletion.weight_le v.val
                have hv4 : weight v.val = 4 := by omega
                exact absurd ((Cube.CountingCompletion.weight_eq_dimension v.val).mp hv4) v.prop
            rw [h0eq, PowerSeries.coeff_C]; simp
          rw [h1, hconst0, zero_add, hu₁ v, map_add, PowerSeries.coeff_C]; simp
      | succ r =>
        intro v k hk
        by_cases hle : k ≤ r + 1
        · rw [coeff_le_genUpSer_of_coeff_le hMA hA (huPref_zero (r + 2))
            (fun M j hj ↦ huPref_step_lt (r + 1) (by omega) M j hj) i 0 v.val k hle]
          exact ih (by omega) v k hle
        · have hkeq : k = r + 2 := by omega
          subst hkeq
          let err : {w : Vertex 4 // w ≠ top4V} → K := fun w ↦
            PowerSeries.coeff (r + 2) (W w.val) - PowerSeries.coeff (r + 2) (genUpSer P x (uPref (r + 1)) i 0 w.val)
          have hstep := coeff_n_genUpSer_add_Xn hMA hΔ hα hA (n := r + 2) (by omega) (R err)
            (u := uPref (r + 1)) (u' := uPref (r + 2)) (huPref_zero (r + 1))
            (fun M j hj ↦ huPref_step_lt (r + 1) (by omega) M j (by omega))
            (fun M ↦ by
              dsimp only [uPref, uPrefBuild]
              rw [map_add, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]) i v
          rw [hstep, hR_inv err v, map_add, PowerSeries.coeff_C, ite_eq_right (by omega), zero_add]
          dsimp only [err]; ring
  let u : Cube.InitialVertex 4 → PowerSeries K := fun M ↦
    PowerSeries.mk fun k ↦ PowerSeries.coeff k (uPref (k + 1) M)
  have hu0 (M : Cube.InitialVertex 4) : PowerSeries.coeff 0 (u M) = 0 := by
    simp [u, huPref_zero 1 M]
  have hu1 (M : Cube.InitialVertex 4) : PowerSeries.coeff 1 (u M) = u₁ M := by
    simp only [u, PowerSeries.coeff_mk]
    rw [huPref_step_lt 1 le_rfl M 1 le_rfl, huPref_1 M]
  refine ⟨u, hu0, hu1, fun c v ↦ ?_⟩
  by_cases hvt : v = top4V
  · subst hvt
    unfold genUpSer
    simp only [weight_insertNth_true_top4V_od, show ¬ (5 : ℕ) < 4 by omega, dite_false,
      show (5 : ℕ) ≠ 4 by omega, ite_false, hWtop, add_zero, oneStepProfY, weightFin5_top4V]
    rfl
  · have hup_c : genUpSer P x u i c v = genUpSer P x u i 0 v := by
      unfold genUpSer
      have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hvt
      have hw := weight_insertNth_true_od i v
      have hcases : weight (Fin.insertNth i true v : Vertex 5) < 4 ∨
          weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
      rcases hcases with h1 | h2
      · simp [h1]
      · simp [h2]
    have hprof_c : oneStepProfY P x c v = oneStepProfY P x 0 v := by
      have h1' := congrFun (oneStepProfY_update_top P x c 0) v
      rw [update_of_ne hvt] at h1'; exact h1'
    rw [hup_c, hprof_c]
    ext k
    have hagree (M : Cube.InitialVertex 4) (j : ℕ) (hj : j ≤ k) :
        PowerSeries.coeff j (u M) = PowerSeries.coeff j (uPref (k + 1) M) := by
      simp only [u, PowerSeries.coeff_mk]
      exact (huPref_mono (j + 1) (k + 1) (by omega) (by omega) M j (by omega)).symm
    rw [coeff_le_genUpSer_of_coeff_le hMA hA hu0 hagree i 0 v k le_rfl]
    exact huPref_match (k + 1) (by omega) ⟨v, hvt⟩ k (by omega)

end AllOrderLift

/-! ## 3. Universal All-Degree Rank-≥ 2 Kernel Theorem (`∀ i : Fin 5, HasLeftKernelK g i`) -/

section UniversalRank2Kernel

variable {K : Type*} [Field K]

private def shiftAlgHom (y : Vertex 4 → K) : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
  aeval (fun v ↦ X v + C (y v))

private theorem shiftAlgHom_C (y : Vertex 4 → K) (a : K) : shiftAlgHom y (C a) = C a := by
  rw [shiftAlgHom, aeval_C]; rfl

private theorem shiftAlgHom_X (y : Vertex 4 → K) (v : Vertex 4) :
    shiftAlgHom y (X v) = X v + C (y v) := by
  rw [shiftAlgHom, aeval_X]

private theorem shiftAlgHom_comp_neg (y : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
    shiftAlgHom (-y) (shiftAlgHom y P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [shiftAlgHom_C, shiftAlgHom_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, hp, shiftAlgHom_X, map_add, shiftAlgHom_X, shiftAlgHom_C]
    simp

private theorem eval_shiftAlgHom (y f : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
    MvPolynomial.eval f (shiftAlgHom y P) = MvPolynomial.eval (fun v ↦ f v + y v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [shiftAlgHom_C]; simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp, eval_X, shiftAlgHom_X, map_add, eval_X, eval_C]

private theorem eval₂_PS_shiftAlgHom (y : Vertex 4 → K) (W : Vertex 4 → PowerSeries K)
    (P : MvPolynomial (Vertex 4) K) :
    eval₂ PowerSeries.C W (shiftAlgHom y P) =
      eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (y v) + W v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [shiftAlgHom_C]; simp
  | add p q hp hq => rw [map_add, eval₂_add, eval₂_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, eval₂_mul, eval₂_mul, hp, eval₂_X, shiftAlgHom_X, eval₂_add, eval₂_X, eval₂_C, add_comm]

private theorem pderiv_shiftAlgHom (y : Vertex 4 → K) (v : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    pderiv v (shiftAlgHom y P) = shiftAlgHom y (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [shiftAlgHom_C, pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p w hp =>
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, map_add]
    simp only [smul_eq_mul, map_mul, hp, shiftAlgHom_X]
    have hpd1 : pderiv v (X w + C (y w)) = if v = w then 1 else 0 := by
      rw [map_add, pderiv_X, pderiv_C, add_zero]
      by_cases h : v = w
      · subst h; simp
      · simp [h]
    have hpd2 : shiftAlgHom y (pderiv v (X w)) = if v = w then 1 else 0 := by
      rw [pderiv_X]
      by_cases h : v = w
      · subst h; simp
      · simp [h]
    rw [hpd1, hpd2]

private theorem isMultiAffine_shiftAlgHom (y : Vertex 4 → K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) : IsMultiAffine (shiftAlgHom y P) := by
  classical
  intro v
  unfold shiftAlgHom
  rw [P.as_sum, map_sum, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hm_ne := mem_support_iff.mp hm
  rw [coeff_sum] at hm_ne
  obtain ⟨s, hs, hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_ne
  have hle : m v ≤ (aeval (fun w ↦ X w + C (y w)) (monomial s (P.coeff s))).degreeOf v :=
    monomial_le_degreeOf v (mem_support_iff.mpr hcs)
  have hmon : (aeval (fun w ↦ X w + C (y w)) (monomial s (P.coeff s))).degreeOf v ≤ s v := by
    rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
    simp_rw [map_pow, aeval_X]
    calc (algebraMap K (MvPolynomial (Vertex 4) K) (P.coeff s) *
            ∏ w ∈ s.support, (X w + C (y w)) ^ s w).degreeOf v
        ≤ (C (P.coeff s)).degreeOf v + (∏ w ∈ s.support, (X w + C (y w)) ^ s w).degreeOf v :=
          degreeOf_mul_le v _ _
      _ = (∏ w ∈ s.support, (X w + C (y w)) ^ s w).degreeOf v := by simp
      _ ≤ ∑ w ∈ s.support, ((X w + C (y w) : MvPolynomial (Vertex 4) K) ^ s w).degreeOf v :=
          degreeOf_prod_le v s.support _
      _ ≤ ∑ w ∈ s.support, s w * (if w = v then 1 else 0) := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          refine (degreeOf_pow_le v _ (s w)).trans ?_
          have hlin : (X w + C (y w) : MvPolynomial (Vertex 4) K).degreeOf v ≤ if w = v then 1 else 0 := by
            refine (degreeOf_add_le v _ _).trans (max_le ?_ (by simp))
            by_cases hwv : w = v
            · subst hwv; simp
            · simp only [hwv, ite_false]; exact le_of_eq (degreeOf_X_of_ne (Ne.symm hwv))
          exact Nat.mul_le_mul_left (s w) hlin
      _ ≤ s v := by
          by_cases hv : v ∈ s.support
          · rw [Finset.sum_eq_single v]
            · simp
            · intro w _ hwv; simp [hwv]
            · intro h; exact absurd hv h
          · have : (∑ w ∈ s.support, s w * (if w = v then 1 else 0)) = 0 := by
              refine Finset.sum_eq_zero fun w hw ↦ ?_
              have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
              simp [hwv]
            rw [this]; exact Nat.zero_le _
  exact hle.trans (hmon.trans ((monomial_le_degreeOf v hs).trans (hMA v)))

private theorem irreducible_shiftAlgHom (y : Vertex 4 → K) {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) : Irreducible (shiftAlgHom y P) := by
  let e : MvPolynomial (Vertex 4) K ≃+* MvPolynomial (Vertex 4) K :=
    { toFun := shiftAlgHom y
      invFun := shiftAlgHom (-y)
      left_inv := shiftAlgHom_comp_neg y
      right_inv := fun Q ↦ by simpa using shiftAlgHom_comp_neg (-y) Q
      map_mul' := map_mul _
      map_add' := map_add _ }
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mpr hIrr

private theorem fullSupport_shiftAlgHom [Infinite K] (y : Vertex 4 → K)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hFull : FullSupport P) :
    FullSupport (shiftAlgHom y P) := by
  classical
  intro v
  rw [mem_vars_iff_degreeOf_ne_zero]
  intro hdeg0
  have hp0 : pderiv v (shiftAlgHom y P) = 0 := by
    ext m
    rw [coeff_pderiv]
    have hm0 : (shiftAlgHom y P).coeff (m + Finsupp.single v 1) = 0 := by
      by_contra hne
      have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans_eq hdeg0
      simp at hle
    simp [hm0]
  rw [pderiv_shiftAlgHom] at hp0
  have hpP0 : pderiv v P = 0 := by
    have h := congrArg (shiftAlgHom (-y)) hp0
    rwa [shiftAlgHom_comp_neg, map_zero] at h
  have hPeq := eq_killVar_add_X_mul_pderiv (v₀ := v) hMA
  rw [hpP0, mul_zero, add_zero] at hPeq
  have hdegP : P.degreeOf v = 0 := by rw [hPeq]; exact degreeOf_killVar_self v P
  exact mem_vars_iff_degreeOf_ne_zero.mp (hFull v) hdegP

private theorem eval_eq_zero_of_eval₂_linear_PS {R : MvPolynomial (Vertex 4) K} {w : Vertex 4 → K}
    (h0 : eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (w v) * PowerSeries.X) R = 0) :
    MvPolynomial.eval w R = 0 := by
  let p : Polynomial K := aeval (fun v ↦ Polynomial.C (w v) * Polynomial.X) R
  have hp_ps : (p : PowerSeries K) = 0 := by
    rw [coe_aeval_poly_od]
    convert h0 using 2
    funext v; simp [Polynomial.coe_mul, Polynomial.coe_C]
  have hp0 : p = 0 := by
    ext n
    have hn := congrArg (PowerSeries.coeff n) hp_ps
    simpa [Polynomial.coeff_coe] using hn
  have hev := congrArg (Polynomial.eval 1) hp0
  rw [eval_aeval_poly_od, Polynomial.eval_zero] at hev
  simpa using hev

private def WLin (w : Vertex 4 → K) : Vertex 4 → PowerSeries K :=
  fun v ↦ PowerSeries.C (w v) * PowerSeries.X

private def WCurve (A₀ A₁ : MvPolynomial (Vertex 4) K) (v₀ : Vertex 4) (w : Vertex 4 → K) :
    Vertex 4 → PowerSeries K :=
  update (WLin w) v₀ (-(eval₂ PowerSeries.C (WLin w) A₀) * (eval₂ PowerSeries.C (WLin w) A₁)⁻¹)

private theorem WCurve_apply_of_ne (A₀ A₁ : MvPolynomial (Vertex 4) K) {v₀ v : Vertex 4}
    (hv : v ≠ v₀) (w : Vertex 4 → K) : WCurve A₀ A₁ v₀ w v = WLin w v := by
  unfold WCurve; exact update_of_ne hv _ _

private theorem WCurve_apply_self (A₀ A₁ : MvPolynomial (Vertex 4) K) (v₀ : Vertex 4)
    (w : Vertex 4 → K) :
    WCurve A₀ A₁ v₀ w v₀ = -(eval₂ PowerSeries.C (WLin w) A₀) * (eval₂ PowerSeries.C (WLin w) A₁)⁻¹ := by
  unfold WCurve; exact update_self v₀ _ _

private theorem eval₂_WLin_A1_mul_inv {A₁ : MvPolynomial (Vertex 4) K}
    (hA₁_0 : MvPolynomial.eval 0 A₁ ≠ 0) (w : Vertex 4 → K) :
    eval₂ PowerSeries.C (WLin w) A₁ * (eval₂ PowerSeries.C (WLin w) A₁)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_eval₂_PS_od]
    have h0' : (fun v ↦ PowerSeries.coeff 0 (WLin w v)) = 0 := by funext v; simp [WLin]
    rw [h0']; exact hA₁_0)

private theorem coeff_zero_WCurve {A₀ A₁ : MvPolynomial (Vertex 4) K} (v₀ : Vertex 4)
    (hA₀_0 : MvPolynomial.eval 0 A₀ = 0) (w : Vertex 4 → K) (v : Vertex 4) :
    PowerSeries.coeff 0 (WCurve A₀ A₁ v₀ w v) = 0 := by
  by_cases hv : v = v₀
  · rw [hv, WCurve_apply_self]
    have h0' : (fun u ↦ PowerSeries.coeff 0 (WLin w u)) = 0 := by funext u; simp [WLin]
    have hA0_c : PowerSeries.coeff 0 (eval₂ PowerSeries.C (WLin w) A₀) = 0 := by
      rw [coeff_zero_eval₂_PS_od, h0', hA₀_0]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_neg,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hA0_c, neg_zero, zero_mul]
  · rw [WCurve_apply_of_ne A₀ A₁ hv]; simp [WLin]

private theorem WCurve_top (A₀ A₁ : MvPolynomial (Vertex 4) K) {v₀ : Vertex 4}
    (hv₀_top : v₀ ≠ top4V) {w : Vertex 4 → K} (hwtop : w top4V = 0) :
    WCurve A₀ A₁ v₀ w top4V = 0 := by
  rw [WCurve_apply_of_ne A₀ A₁ hv₀_top.symm]; simp [WLin, hwtop]

private theorem eval₂_WCurve_A_Q {A_Q A₀ A₁ : MvPolynomial (Vertex 4) K} {v₀ : Vertex 4}
    (hA_Q_decomp : A_Q = A₀ + X v₀ * A₁)
    (hA0_degV0 : A₀.degreeOf v₀ = 0) (hA1_degV0 : A₁.degreeOf v₀ = 0)
    (hA₁_0 : MvPolynomial.eval 0 A₁ ≠ 0) (w : Vertex 4 → K) :
    eval₂ PowerSeries.C (WCurve A₀ A₁ v₀ w) A_Q = 0 := by
  rw [hA_Q_decomp, eval₂_add, eval₂_mul, eval₂_X]
  have h0eq : eval₂ PowerSeries.C (WCurve A₀ A₁ v₀ w) A₀ = eval₂ PowerSeries.C (WLin w) A₀ :=
    eval₂_PS_eq_of_degreeOf_zero hA0_degV0 (fun v hv ↦ WCurve_apply_of_ne A₀ A₁ hv w)
  have h1eq : eval₂ PowerSeries.C (WCurve A₀ A₁ v₀ w) A₁ = eval₂ PowerSeries.C (WLin w) A₁ :=
    eval₂_PS_eq_of_degreeOf_zero hA1_degV0 (fun v hv ↦ WCurve_apply_of_ne A₀ A₁ hv w)
  rw [h0eq, h1eq, WCurve_apply_self]
  set a0 : PowerSeries K := eval₂ PowerSeries.C (WLin w) A₀
  set a1 : PowerSeries K := eval₂ PowerSeries.C (WLin w) A₁
  have hu : a1 * a1⁻¹ = 1 := eval₂_WLin_A1_mul_inv hA₁_0 w
  calc a0 + -a0 * a1⁻¹ * a1 = a0 - a0 * (a1 * a1⁻¹) := by ring
    _ = 0 := by rw [hu, mul_one, sub_self]

private theorem coeff_one_WCurve_v0 {A_Q A₀ A₁ : MvPolynomial (Vertex 4) K} {v₀ : Vertex 4}
    {h1 : Vertex 4 → K}
    (hv₀_top : v₀ ≠ top4V) (hv₀_ne : h1 v₀ ≠ 0)
    (hA_Q_decomp : A_Q = A₀ + X v₀ * A₁)
    (hA0_degV0 : A₀.degreeOf v₀ = 0) (hA1_degV0 : A₁.degreeOf v₀ = 0)
    (hA₀_0 : MvPolynomial.eval 0 A₀ = 0) (hA₁_0 : MvPolynomial.eval 0 A₁ = h1 v₀)
    (hA_Q_pderiv0 : ∀ v : Vertex 4, MvPolynomial.eval 0 (pderiv v A_Q) = h1 v)
    {w : Vertex 4 → K} (hwtop : w top4V = 0) :
    PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v₀) =
      -(∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀, h1 v * w v) / h1 v₀ := by
  have hc1 := congrArg (PowerSeries.coeff 1)
    (eval₂_WCurve_A_Q hA_Q_decomp hA0_degV0 hA1_degV0 (hA₁_0 ▸ hv₀_ne) w)
  rw [map_zero] at hc1
  have hstep := coeff_n_eval₂_PS_add_Xn A_Q le_rfl (f := fun _ ↦ 0) (f' := WCurve A₀ A₁ v₀ w)
    (fun v ↦ PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v))
    (fun v k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; simp [coeff_zero_WCurve v₀ hA₀_0 w v])
    (fun v ↦ by simp)
  have hconst0 : PowerSeries.coeff 1 (eval₂ PowerSeries.C (fun _ : Vertex 4 ↦ (0 : PowerSeries K)) A_Q) = 0 := by
    have hce : ∀ R : MvPolynomial (Vertex 4) K,
        eval₂ PowerSeries.C (fun _ : Vertex 4 ↦ (0 : PowerSeries K)) R =
          PowerSeries.C (MvPolynomial.eval 0 R) := fun R ↦ by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p v hp => simp [hp]
    rw [hce A_Q, PowerSeries.coeff_C]; simp
  rw [hconst0, zero_add] at hstep
  have h0f : (fun v : Vertex 4 ↦ PowerSeries.coeff 0 (0 : PowerSeries K)) = 0 := rfl
  rw [h0f] at hstep
  have hsum0 : ∑ v : Vertex 4, h1 v * PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v) = 0 := by
    have hconv : (∑ v : Vertex 4, h1 v * PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v)) =
        ∑ v : Vertex 4, MvPolynomial.eval 0 (pderiv v A_Q) * PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hA_Q_pderiv0 v]
    rw [hconv, ← hstep, hc1]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hv₀_top, Finset.mem_univ v₀⟩)] at hsum0
  rw [WCurve_top A₀ A₁ hv₀_top hwtop, map_zero, mul_zero, zero_add] at hsum0
  have hrest : (∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀,
        h1 v * PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v)) =
      ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀, h1 v * w v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvv0 : v ≠ v₀ := Finset.ne_of_mem_erase hv
    rw [WCurve_apply_of_ne A₀ A₁ hvv0]; simp [WLin]
  rw [hrest] at hsum0
  field_simp [hv₀_ne]; linear_combination hsum0

private theorem coeff_one_genUpASer_eq_LFormK [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {u : Cube.InitialVertex 4 → PowerSeries K} {u₁ : Cube.InitialVertex 4 → K}
    (hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0)
    (hu1 : ∀ M, PowerSeries.coeff 1 (u M) = u₁ M) (l : Fin 5) :
    PowerSeries.coeff 1 (genUpASer P x u l) =
      MvPolynomial.eval u₁ (LFormK
        (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
        (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) l) := by
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
  unfold genUpASer
  have hstep := coeff_n_eval₂_PS_add_Xn (pderiv top4V P) le_rfl
    (f := fun v ↦ PowerSeries.C (oneStepProfY P x 0 v))
    (f' := genUpSer P x u l 0)
    (fun v ↦ if hv : v = top4V then 0 else ∑ M : Cube.InitialVertex 4, uCoeffK g l ⟨v, hv⟩ M * u₁ M)
    (fun v k hk ↦ by
      have hk0 : k = 0 := by omega
      subst hk0; rw [coeff_zero_genUpSer hMA hΔ hα hA hu0 l 0 v, PowerSeries.coeff_zero_C])
    (fun v ↦ by
      by_cases hvt : v = top4V
      · subst hvt
        unfold genUpSer
        simp [weight_insertNth_true_top4V_od]
      · rw [dite_eq_right hvt, PowerSeries.coeff_C, ite_eq_right one_ne_zero, zero_add]
        have h1' := coeff_n_genUpSer_add_Xn hMA hΔ hα hA le_rfl u₁
          (u := fun _ ↦ 0) (u' := u) (fun _ ↦ by simp)
          (fun M k hk ↦ by
            have hk0 : k = 0 := by omega
            simp [hk0, hu0 M])
          (fun M ↦ by simp [hu1 M]) l ⟨v, hvt⟩
        have hconst : PowerSeries.coeff 1 (genUpSer P x (fun _ ↦ 0) l 0 v) = 0 := by
          have h0eq : genUpSer P x (fun _ ↦ 0) l 0 v = PowerSeries.C (oneStepProfY P x 0 v) := by
            unfold genUpSer
            split_ifs with h1'' h2''
            · simp only [add_zero]; congr 1
              have := coeff_zero_genUpSer hMA hΔ hα hA (u := fun _ ↦ 0) (fun _ ↦ rfl) l 0 v
              unfold genUpSer at this
              simp only [h1'', ↓reduceDIte, add_zero, PowerSeries.coeff_zero_C] at this
              exact this
            · unfold genLowerZ
              have hce (R : MvPolynomial (Cube.InitialVertex 4) K) :
                  eval₂ PowerSeries.C (fun M ↦ PowerSeries.C (oneStepBg5 P x M) + (0 : PowerSeries K)) R =
                    PowerSeries.C (MvPolynomial.eval (oneStepBg5 P x) R) := by
                simp only [add_zero]
                induction R using MvPolynomial.induction_on with
                | C a => simp
                | add p q hp hq => simp [hp, hq]
                | mul_X p M hp => simp [hp]
              rw [hce, hce, eval_lowerA4_oneStepBg5_od hMA, eval_lowerB4_oneStepBg5_od hMA hΔ hα]
              have hinvC : (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹ =
                  PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ := by
                have hmul : PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ *
                    PowerSeries.C (MvPolynomial.eval x (allDegA P)) = 1 := by
                  rw [← map_mul, inv_mul_cancel₀ hA, map_one]
                have hmul' : PowerSeries.C (MvPolynomial.eval x (allDegA P)) *
                    (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹ = 1 :=
                  PowerSeries.mul_inv_cancel _ (by rw [PowerSeries.constantCoeff_C]; exact hA)
                calc (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹
                    = 1 * (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹ := (one_mul _).symm
                  _ = (PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ *
                        PowerSeries.C (MvPolynomial.eval x (allDegA P))) *
                        (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹ := by rw [hmul]
                  _ = PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ *
                        (PowerSeries.C (MvPolynomial.eval x (allDegA P)) *
                          (PowerSeries.C (MvPolynomial.eval x (allDegA P)))⁻¹) := by ring
                  _ = PowerSeries.C (MvPolynomial.eval x (allDegA P))⁻¹ := by rw [hmul', mul_one]
              rw [hinvC, ← map_neg, ← map_mul]; congr 1
              have hw := weight_insertNth_true_od l v
              have hwf : weightFin5 v = 3 := Fin.ext (by show weight v = 3; omega)
              simp only [oneStepProfY, hwf, Matrix.cons_val]
              field_simp [hA]
            · have hw := weight_insertNth_true_od l v
              have hle := Cube.CountingCompletion.weight_le v
              exact absurd ((Cube.CountingCompletion.weight_eq_dimension v).mp (by omega)) hvt
          rw [h0eq, PowerSeries.coeff_C]; simp
        dsimp only at h1'
        rwa [hconst, zero_add] at h1')
  have hconstA : PowerSeries.coeff 1
      (eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (oneStepProfY P x 0 v)) (pderiv top4V P)) = 0 := by
    have hce (R : MvPolynomial (Vertex 4) K) :
        eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (oneStepProfY P x 0 v)) R =
          PowerSeries.C (MvPolynomial.eval (oneStepProfY P x 0) R) := by
      induction R using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p v hp => simp [hp]
    rw [hce, PowerSeries.coeff_C]; simp
  rw [hconstA, zero_add] at hstep
  have h0f : (fun v ↦ PowerSeries.coeff 0 (PowerSeries.C (oneStepProfY P x 0 v))) = oneStepProfY P x 0 := by
    funext v; simp
  rw [h0f] at hstep
  have hsum_eq : MvPolynomial.eval u₁ (LFormK g h1 l) =
      ∑ v : Vertex 4, h1 v * (if hv : v = top4V then 0 else ∑ M, uCoeffK g l ⟨v, hv⟩ M * u₁ M) := by
    rw [LFormK_eq_sum_UFormK, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
    simp only [↓reduceDIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
    rw [map_mul, eval_C, eval_UFormK_eq_sum_uCoeffK g l ⟨v, hvt⟩ u₁, dite_eq_right hvt]
  rw [hsum_eq]; exact hstep

private theorem eval_D_eq_zero_of_allDeg_lift [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    {c : K} {i l : Fin 5}
    (hno : ¬ HasLeftKernelK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)) i)
    {v₀ : Vertex 4} (hv₀_top : v₀ ≠ top4V)
    {Q A_Q B_Q A₀ A₁ B₀ B₁ : MvPolynomial (Vertex 4) K}
    (hQ_def : Q = shiftAlgHom (oneStepProfY P x (-c)) P)
    (hAQ_def : A_Q = pderiv top4V Q)
    (hQ_decomp : Q = B_Q + X top4V * A_Q)
    (hA_Q_decomp : A_Q = A₀ + X v₀ * A₁) (hB_Q_decomp : B_Q = B₀ + X v₀ * B₁)
    (hA0_degV0 : A₀.degreeOf v₀ = 0) (hA1_degV0 : A₁.degreeOf v₀ = 0)
    (hB0_degV0 : B₀.degreeOf v₀ = 0) (hB1_degV0 : B₁.degreeOf v₀ = 0)
    (hA₀_0 : MvPolynomial.eval 0 A₀ = 0) (hA₁_0 : MvPolynomial.eval 0 A₁ ≠ 0)
    {w : Vertex 4 → K} (hwtop : w top4V = 0)
    {u₁ : Cube.InitialVertex 4 → K}
    (hu₁ : ∀ v : {v : Vertex 4 // v ≠ top4V},
      ∑ M : Cube.InitialVertex 4,
        uCoeffK (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)) i v M * u₁ M =
          PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v.val))
    (hl_ne : MvPolynomial.eval u₁ (LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) l) ≠ 0) :
    MvPolynomial.eval w (B₀ * A₁ - B₁ * A₀) = 0 := by
  let y : Vertex 4 → K := oneStepProfY P x (-c)
  obtain ⟨u, hu0, hu1, hup⟩ := exists_series_lift_of_not_hasLeftKernelK h.multiAffine hΔ hα hA hno
    (WCurve A₀ A₁ v₀ w) (coeff_zero_WCurve v₀ hA₀_0 w) (WCurve_top A₀ A₁ hv₀_top hwtop) u₁ hu₁
  have hcr := allDeg_oneStep_general_series_cross_eq h.multiAffine h.consistent hA u hu0 i l (-c)
  have hAi0 : genUpASer P x u i = 0 := by
    unfold genUpASer
    have hagree (v : Vertex 4) (hvt : v ≠ top4V) :
        genUpSer P x u i 0 v = PowerSeries.C (y v) + WCurve A₀ A₁ v₀ w v := by
      rw [hup 0 v]
      have h1' := congrFun (oneStepProfY_update_top P x (-c) 0) v
      rw [update_of_ne hvt] at h1'; dsimp only [y]; rw [h1']
    rw [eval₂_PS_eq_of_degreeOf_zero (degreeOf_pderiv_self_eq_zero h.multiAffine) hagree,
      ← eval₂_PS_shiftAlgHom y (WCurve A₀ A₁ v₀ w) (pderiv top4V P), ← pderiv_shiftAlgHom y top4V P,
      ← hQ_def, ← hAQ_def]
    exact eval₂_WCurve_A_Q hA_Q_decomp hA0_degV0 hA1_degV0 hA₁_0 w
  have hAl_ne : genUpASer P x u l ≠ 0 := by
    intro h0'
    apply hl_ne
    have hc1 := congrArg (PowerSeries.coeff 1) h0'
    rw [map_zero, coeff_one_genUpASer_eq_LFormK h.multiAffine hΔ hα hA hu0 hu1 l] at hc1
    exact hc1
  rw [hAi0, mul_zero] at hcr
  have hBi0 : genUpBSer P x u i (-c) = 0 := (mul_eq_zero.mp hcr).resolve_right hAl_ne
  have hBQ0 : eval₂ PowerSeries.C (WCurve A₀ A₁ v₀ w) B_Q = 0 := by
    have hup_c : genUpSer P x u i (-c) = fun v ↦ PowerSeries.C (y v) + WCurve A₀ A₁ v₀ w v := funext (hup (-c))
    unfold genUpBSer at hBi0
    rw [hup_c, ← eval₂_PS_shiftAlgHom y (WCurve A₀ A₁ v₀ w) P, ← hQ_def] at hBi0
    rw [hQ_decomp, eval₂_add, eval₂_mul, eval₂_X, WCurve_top A₀ A₁ hv₀_top hwtop, zero_mul, add_zero] at hBi0
    exact hBi0
  have hDW'0 : eval₂ PowerSeries.C (WLin w) (B₀ * A₁ - B₁ * A₀) = 0 := by
    have h0eq : eval₂ PowerSeries.C (WCurve A₀ A₁ v₀ w) B₀ = eval₂ PowerSeries.C (WLin w) B₀ :=
      eval₂_PS_eq_of_degreeOf_zero hB0_degV0 (fun v hv ↦ WCurve_apply_of_ne A₀ A₁ hv w)
    have h1eq : eval₂ PowerSeries.C (WCurve A₀ A₁ v₀ w) B₁ = eval₂ PowerSeries.C (WLin w) B₁ :=
      eval₂_PS_eq_of_degreeOf_zero hB1_degV0 (fun v hv ↦ WCurve_apply_of_ne A₀ A₁ hv w)
    rw [hB_Q_decomp, eval₂_add, eval₂_mul, eval₂_X, h0eq, h1eq, WCurve_apply_self] at hBQ0
    have hmul := congrArg (· * eval₂ PowerSeries.C (WLin w) A₁) hBQ0
    rw [zero_mul] at hmul
    rw [eval₂_sub, eval₂_mul, eval₂_mul]
    set a0 : PowerSeries K := eval₂ PowerSeries.C (WLin w) A₀
    set a1 : PowerSeries K := eval₂ PowerSeries.C (WLin w) A₁
    set b0 : PowerSeries K := eval₂ PowerSeries.C (WLin w) B₀
    set b1 : PowerSeries K := eval₂ PowerSeries.C (WLin w) B₁
    have hu : a1 * a1⁻¹ = 1 := eval₂_WLin_A1_mul_inv hA₁_0 w
    calc b0 * a1 - b1 * a0
        = b0 * a1 - b1 * a0 * (a1 * a1⁻¹) := by rw [hu, mul_one]
      _ = (b0 + -a0 * a1⁻¹ * b1) * a1 := by ring
      _ = 0 := hmul
  exact eval_eq_zero_of_eval₂_linear_PS hDW'0

private theorem D_eq_zero_of_allDeg_lift [Infinite K]
    {g h1 : Vertex 4 → K} {i l : Fin 5}
    (hno : ¬ HasLeftKernelK g i)
    (hl_indep : ∀ t : K, LFormK g h1 l ≠ C t * LFormK g h1 i)
    {v₀ : Vertex 4} (hv₀_top : v₀ ≠ top4V) (hv₀_ne : h1 v₀ ≠ 0)
    {A₀ A₁ D : MvPolynomial (Vertex 4) K}
    (hD_degTop : D.degreeOf top4V = 0) (hD_degV0 : D.degreeOf v₀ = 0)
    (hW1_eq : ∀ (w : Vertex 4 → K), w top4V = 0 →
      PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v₀) =
        -(∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀, h1 v * w v) / h1 v₀)
    (hD_vanish : ∀ (w : Vertex 4 → K), w top4V = 0 →
      ∀ (u₁ : Cube.InitialVertex 4 → K),
        (∀ v : {v : Vertex 4 // v ≠ top4V},
          ∑ M : Cube.InitialVertex 4, uCoeffK g i v M * u₁ M = PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v.val)) →
        MvPolynomial.eval u₁ (LFormK g h1 l) ≠ 0 → MvPolynomial.eval w D = 0) :
    D = 0 := by
  classical
  have hri := exists_rightInv_of_not_hasLeftKernelK hno
  choose yInv hyInv using hri
  let R (vec : {v : Vertex 4 // v ≠ top4V} → K) (M : Cube.InitialVertex 4) : K :=
    ∑ v : {v : Vertex 4 // v ≠ top4V}, vec v * yInv v M
  have hR_inv (vec : {v : Vertex 4 // v ≠ top4V} → K) (v : {v : Vertex 4 // v ≠ top4V}) :
      ∑ M : Cube.InitialVertex 4, uCoeffK g i v M * R vec M = vec v := by
    dsimp only [R]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_eq_single v]
    · have hsum : (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * (vec v * yInv v M)) =
          vec v * (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * yInv v M) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun M _ ↦ by ring
      rw [hsum, hyInv v v, ite_eq_left rfl, mul_one]
    · intro u _ huv
      have hsum : (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * (vec u * yInv u M)) =
          vec u * (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * yInv u M) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun M _ ↦ by ring
      rw [hsum, hyInv u v, ite_eq_right (Ne.symm huv), mul_zero]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  by_cases hker : ∃ u_ker : Cube.InitialVertex 4 → K,
      (∀ v : {v : Vertex 4 // v ≠ top4V}, ∑ M, uCoeffK g i v M * u_ker M = 0) ∧
      MvPolynomial.eval u_ker (LFormK g h1 l) ≠ 0
  · obtain ⟨u_ker, huk_0, huk_ne⟩ := hker
    refine MvPolynomial.funext fun w_any ↦ ?_
    let w : Vertex 4 → K := update (update w_any top4V 0) v₀ 0
    have hDw_eq : MvPolynomial.eval w_any D = MvPolynomial.eval w D := by
      have h1' := eval₂_eq_of_degreeOf_zero (RingHom.id K) hD_degTop
        (f₁ := w_any) (f₂ := update w_any top4V 0) (fun v hv ↦ by simp [update_of_ne hv])
      have h2' := eval₂_eq_of_degreeOf_zero (RingHom.id K) hD_degV0
        (f₁ := update w_any top4V 0) (f₂ := w) (fun v hv ↦ by simp [w, update_of_ne hv])
      exact h1'.trans h2'
    rw [hDw_eq, map_zero]
    have hwtop : w top4V = 0 := by simp [w, update_of_ne hv₀_top.symm]
    let u1_base := R (fun v ↦ PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v.val))
    by_cases hbase : MvPolynomial.eval u1_base (LFormK g h1 l) ≠ 0
    · exact hD_vanish w hwtop u1_base (hR_inv _) hbase
    · push Not at hbase
      let u1_shift : Cube.InitialVertex 4 → K := fun M ↦ u1_base M + u_ker M
      have hshift_inv (v : {v : Vertex 4 // v ≠ top4V}) :
          ∑ M, uCoeffK g i v M * u1_shift M = PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v.val) := by
        dsimp only [u1_shift]
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hR_inv _ v, huk_0 v, add_zero]
      have hshift_ne : MvPolynomial.eval u1_shift (LFormK g h1 l) ≠ 0 := by
        obtain ⟨cL, hcL⟩ := LFormK_isLinear g h1 l
        have hadd : MvPolynomial.eval u1_shift (LFormK g h1 l) =
            MvPolynomial.eval u1_base (LFormK g h1 l) + MvPolynomial.eval u_ker (LFormK g h1 l) := by
          rw [hcL, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun M _ ↦ by simp [u1_shift]; ring
        rw [hadd, hbase, zero_add]; exact huk_ne
      exact hD_vanish w hwtop u1_shift hshift_inv hshift_ne
  · push Not at hker
    let φ : {v : Vertex 4 // v ≠ top4V} → K := fun v ↦ MvPolynomial.eval (yInv v) (LFormK g h1 l)
    have hLl_eq : LFormK g h1 l =
        ∑ v : {v : Vertex 4 // v ≠ top4V}, C (φ v) * UFormK g i v.val := by
      refine MvPolynomial.funext fun u ↦ ?_
      let vec : {v : Vertex 4 // v ≠ top4V} → K := fun v ↦ ∑ M, uCoeffK g i v M * u M
      let u_ker : Cube.InitialVertex 4 → K := fun M ↦ u M - R vec M
      have huk0 : ∀ v : {v : Vertex 4 // v ≠ top4V}, ∑ M, uCoeffK g i v M * u_ker M = 0 := by
        intro v; dsimp only [u_ker]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hR_inv vec v]; simp [vec]
      have hker0 := hker u_ker huk0
      obtain ⟨cL, hcL⟩ := LFormK_isLinear g h1 l
      have hev_sub : MvPolynomial.eval u_ker (LFormK g h1 l) =
          MvPolynomial.eval u (LFormK g h1 l) - MvPolynomial.eval (R vec) (LFormK g h1 l) := by
        rw [hcL, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun M _ ↦ by simp [u_ker]; ring
      have hev_u : MvPolynomial.eval u (LFormK g h1 l) = MvPolynomial.eval (R vec) (LFormK g h1 l) :=
        sub_eq_zero.mp (hev_sub.symm.trans hker0)
      rw [hev_u, map_sum]
      have hlinR : MvPolynomial.eval (R vec) (LFormK g h1 l) =
          ∑ v : {v : Vertex 4 // v ≠ top4V}, vec v * φ v := by
        rw [hcL, map_sum]
        dsimp only [φ, R]
        simp_rw [map_mul, eval_C, eval_X, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hcL, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ ↦ by simp; ring
      rw [hlinR]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [map_mul, eval_C, eval_UFormK_eq_sum_uCoeffK g i v u]; dsimp only [vec]; ring
    let t₀ : K := φ ⟨v₀, hv₀_top⟩ / h1 v₀
    let Λ : MvPolynomial (Vertex 4) K :=
      ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀,
        C (if hv : v = top4V then 0 else φ ⟨v, hv⟩ - t₀ * h1 v) * X v
    have hΛ_ne : Λ ≠ 0 := by
      intro hΛ0
      apply hl_indep t₀
      rw [hLl_eq, LFormK_eq_sum_UFormK, Finset.mul_sum]
      refine Eq.trans (Finset.sum_bij (fun (v : {v : Vertex 4 // v ≠ top4V}) _ ↦ v.val)
        (fun v _ ↦ Finset.mem_erase.mpr ⟨v.prop, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ⟨⟨v, Finset.ne_of_mem_erase hv⟩, Finset.mem_univ _, rfl⟩)
        (fun v _ ↦ ?_)) rfl
      rw [← mul_assoc, ← map_mul]
      congr 1; congr 1
      by_cases hvv0 : v.val = v₀
      · have hv_eq : v = ⟨v₀, hv₀_top⟩ := Subtype.ext hvv0
        rw [hv_eq]; dsimp only [t₀]; field_simp [hv₀_ne]
      · have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single v.val 1)) hΛ0
        rw [AddMonoidAlgebra.coeff_zero, coeff_sum, Finset.sum_eq_single v.val] at hc
        · simp only [dite_eq_right v.prop, coeff_C_mul, coeff_X, ite_true, mul_one] at hc
          exact sub_eq_zero.mp hc
        · intro u _ huv
          rw [coeff_C_mul, coeff_X]
          have hne : Finsupp.single u (1 : ℕ) ≠ Finsupp.single v.val 1 := fun he ↦ by
            have h1' := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m v.val) he
            rw [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same] at h1'
            exact zero_ne_one h1'
          simp [hne]
        · intro hmem
          exact absurd (Finset.mem_erase.mpr ⟨hvv0, Finset.mem_erase.mpr ⟨v.prop, Finset.mem_univ _⟩⟩) hmem
    have hΛD_zero : Λ * D = 0 := by
      refine MvPolynomial.funext fun w_any ↦ ?_
      let w : Vertex 4 → K := update (update w_any top4V 0) v₀ 0
      have hwtop : w top4V = 0 := by simp [w, update_of_ne hv₀_top.symm]
      have hΛ_eq : MvPolynomial.eval w_any Λ = MvPolynomial.eval w Λ := by
        dsimp only [Λ]; rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvv0 : v ≠ v₀ := Finset.ne_of_mem_erase hv
        have hvtop : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
        simp [w, update_of_ne hvv0, update_of_ne hvtop]
      have hDw_eq : MvPolynomial.eval w_any D = MvPolynomial.eval w D := by
        have h1' := eval₂_eq_of_degreeOf_zero (RingHom.id K) hD_degTop
          (f₁ := w_any) (f₂ := update w_any top4V 0) (fun v hv ↦ by simp [update_of_ne hv])
        have h2' := eval₂_eq_of_degreeOf_zero (RingHom.id K) hD_degV0
          (f₁ := update w_any top4V 0) (f₂ := w) (fun v hv ↦ by simp [w, update_of_ne hv])
        exact h1'.trans h2'
      rw [map_mul, map_zero, hΛ_eq, hDw_eq]
      by_cases hΛw : MvPolynomial.eval w Λ = 0
      · rw [hΛw, zero_mul]
      · let u1 := R (fun v ↦ PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v.val))
        have hLl_u1 : MvPolynomial.eval u1 (LFormK g h1 l) = MvPolynomial.eval w Λ := by
          rw [hLl_eq, map_sum]
          have hterm (v : {v : Vertex 4 // v ≠ top4V}) :
              MvPolynomial.eval u1 (C (φ v) * UFormK g i v.val) =
                φ v * PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v.val) := by
            rw [map_mul, eval_C, eval_UFormK_eq_sum_uCoeffK g i v u1, hR_inv _ v]
          simp_rw [hterm]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨v₀, hv₀_top⟩)]
          rw [hW1_eq w hwtop]
          have hbi : (∑ v ∈ Finset.univ.erase (⟨v₀, hv₀_top⟩ : {v : Vertex 4 // v ≠ top4V}),
                φ v * PowerSeries.coeff 1 (WCurve A₀ A₁ v₀ w v.val)) =
              ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀,
                (if hv : v = top4V then 0 else φ ⟨v, hv⟩) * w v := by
            refine Finset.sum_bij (fun (v : {v : Vertex 4 // v ≠ top4V}) _ ↦ v.val)
              (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hv (Subtype.ext h),
                Finset.mem_erase.mpr ⟨v.prop, Finset.mem_univ _⟩⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun v hv ↦ ⟨⟨v, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)⟩,
                Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hv (congrArg Subtype.val h),
                  Finset.mem_univ _⟩, rfl⟩)
              (fun v hv ↦ ?_)
            have hvv0 : v.val ≠ v₀ := fun h ↦ Finset.ne_of_mem_erase hv (Subtype.ext h)
            rw [dite_eq_right v.prop, WCurve_apply_of_ne A₀ A₁ hvv0]
            simp [WLin]
          rw [hbi]
          dsimp only [Λ]; rw [map_sum]
          have hfac : φ ⟨v₀, hv₀_top⟩ * (-(∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀,
                h1 v * w v) / h1 v₀) =
              ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀,
                -(t₀ * h1 v * w v) := by
            rw [Finset.sum_neg_distrib]
            have : (∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀, t₀ * h1 v * w v) =
                t₀ * ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase v₀, h1 v * w v := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
            rw [this]; dsimp only [t₀]; field_simp [hv₀_ne]
          rw [hfac, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hvtop : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
          simp only [map_mul, eval_C, eval_X, dite_eq_right hvtop]; ring
        have hDw0 := hD_vanish w hwtop u1 (hR_inv _) (by rw [hLl_u1]; exact hΛw)
        rw [hDw0, mul_zero]
    exact (mul_eq_zero.mp hΛD_zero).resolve_left hΛ_ne

/-- **All-Degree Full-Singular Rank-Deficiency Theorem (`d ≤ 16`):**
for EVERY `AllDegCandidate P` (`d ≤ 16`) over `[Infinite K]` with `allDegDisc P = 0`,
`clearedA1 P = 0`, `clearedB1 P = 0`, at EVERY `x : Fin 4 → K` with `α(midTriple x) ≠ 0`,
`A(x) ≠ 0`, `rank(LFormK g h1) ≥ 2`, and a full singular point `y := oneStepProfY P x (-c)`
(`∀ v, eval y (pderiv v P) = 0`):
**`∀ i : Fin 5, HasLeftKernelK g i`** holds unconditionally! -/
theorem hasLeftKernelK_of_allDeg_rank2_fullSingular [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hrank2 : ¬ ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
        (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀)
    {c : K} (hsing : ∀ v : Vertex 4, MvPolynomial.eval (oneStepProfY P x (-c)) (pderiv v P) = 0) :
    ∀ i : Fin 5, HasLeftKernelK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)) i := by
  classical
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
  let y : Vertex 4 → K := oneStepProfY P x (-c)
  intro i
  by_contra hno
  have hex_l : ∃ l : Fin 5, ∀ t : K, LFormK g h1 l ≠ C t * LFormK g h1 i := by
    by_contra hall; push Not at hall
    choose s hs using hall
    exact hrank2 ⟨LFormK g h1 i, s, hs⟩
  obtain ⟨l, hl_indep⟩ := hex_l
  have hex_v0 : ∃ v₀ : Vertex 4, v₀ ≠ top4V ∧ h1 v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hrank2
    refine ⟨0, fun _ ↦ 0, fun j ↦ ?_⟩
    rw [LFormK_eq_sum_UFormK, mul_zero]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    change C (h1 v) * UFormK g j v = 0
    rw [hall v (Finset.ne_of_mem_erase hv), map_zero, zero_mul]
  obtain ⟨v₀, hv₀_top, hv₀_ne⟩ := hex_v0
  obtain ⟨Q, hQ_def⟩ : ∃ Q : MvPolynomial (Vertex 4) K, Q = shiftAlgHom y P := ⟨_, rfl⟩
  have hQ_MA : IsMultiAffine Q := hQ_def ▸ isMultiAffine_shiftAlgHom y h.multiAffine
  have hQ_Irr : Irreducible Q := hQ_def ▸ irreducible_shiftAlgHom y h.irreducible
  have hQ_Full : FullSupport Q := hQ_def ▸ fullSupport_shiftAlgHom y h.multiAffine h.fullSupport
  obtain ⟨A_Q, hAQ_def⟩ : ∃ A_Q : MvPolynomial (Vertex 4) K, A_Q = pderiv top4V Q := ⟨_, rfl⟩
  obtain ⟨B_Q, hBQ_def⟩ : ∃ B_Q : MvPolynomial (Vertex 4) K, B_Q = killVar top4V Q := ⟨_, rfl⟩
  have hQ_decomp : Q = B_Q + X top4V * A_Q := by rw [hAQ_def, hBQ_def]; exact eq_killVar_add_X_mul_pderiv hQ_MA
  have hA_Q_MA : IsMultiAffine A_Q := fun v ↦ by rw [hAQ_def]; exact (pderiv_degreeOf_le_od top4V v Q).trans (hQ_MA v)
  have hB_Q_MA : IsMultiAffine B_Q := fun v ↦ by rw [hBQ_def]; exact (degreeOf_killVar_le top4V v Q).trans (hQ_MA v)
  have hA_Q_degTop : A_Q.degreeOf top4V = 0 := by rw [hAQ_def]; exact degreeOf_pderiv_self_eq_zero hQ_MA
  have hB_Q_degTop : B_Q.degreeOf top4V = 0 := by rw [hBQ_def]; exact degreeOf_killVar_self top4V Q
  obtain ⟨A₀, hA0_def⟩ : ∃ A₀ : MvPolynomial (Vertex 4) K, A₀ = killVar v₀ A_Q := ⟨_, rfl⟩
  obtain ⟨A₁, hA1_def⟩ : ∃ A₁ : MvPolynomial (Vertex 4) K, A₁ = pderiv v₀ A_Q := ⟨_, rfl⟩
  obtain ⟨B₀, hB0_def⟩ : ∃ B₀ : MvPolynomial (Vertex 4) K, B₀ = killVar v₀ B_Q := ⟨_, rfl⟩
  obtain ⟨B₁, hB1_def⟩ : ∃ B₁ : MvPolynomial (Vertex 4) K, B₁ = pderiv v₀ B_Q := ⟨_, rfl⟩
  have hA_Q_decomp : A_Q = A₀ + X v₀ * A₁ := by rw [hA0_def, hA1_def]; exact eq_killVar_add_X_mul_pderiv hA_Q_MA
  have hB_Q_decomp : B_Q = B₀ + X v₀ * B₁ := by rw [hB0_def, hB1_def]; exact eq_killVar_add_X_mul_pderiv hB_Q_MA
  have hA0_degV0 : A₀.degreeOf v₀ = 0 := by rw [hA0_def]; exact degreeOf_killVar_self v₀ A_Q
  have hA1_degV0 : A₁.degreeOf v₀ = 0 := by rw [hA1_def]; exact degreeOf_pderiv_self_eq_zero hA_Q_MA
  have hB0_degV0 : B₀.degreeOf v₀ = 0 := by rw [hB0_def]; exact degreeOf_killVar_self v₀ B_Q
  have hB1_degV0 : B₁.degreeOf v₀ = 0 := by rw [hB1_def]; exact degreeOf_pderiv_self_eq_zero hB_Q_MA
  have hA_Q_0 : MvPolynomial.eval 0 A_Q = 0 := by
    rw [hAQ_def, hQ_def, pderiv_shiftAlgHom, eval_shiftAlgHom]
    have h0y : (fun v ↦ (0 : Vertex 4 → K) v + y v) = y := by funext v; simp
    rw [h0y]; exact hsing top4V
  have hA_Q_pderiv0 (v : Vertex 4) : MvPolynomial.eval 0 (pderiv v A_Q) = h1 v := by
    rw [hAQ_def, hQ_def, pderiv_shiftAlgHom, pderiv_shiftAlgHom, eval_shiftAlgHom]
    have h0y : (fun w ↦ (0 : Vertex 4 → K) w + y w) = y := by funext w; simp
    rw [h0y]
    have hdeg0 : (pderiv v (pderiv top4V P)).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_od v top4V (pderiv top4V P)).trans_eq
        (degreeOf_pderiv_self_eq_zero h.multiAffine))
    have hagree (w : Vertex 4) (hwt : w ≠ top4V) : y w = oneStepProfY P x 0 w := by
      have h1' := congrFun (oneStepProfY_update_top P x (-c) 0) w
      rw [update_of_ne hwt] at h1'; exact h1'
    exact eval₂_eq_of_degreeOf_zero (RingHom.id K) hdeg0 hagree
  have hA₁_0 : MvPolynomial.eval 0 A₁ = h1 v₀ := by rw [hA1_def]; exact hA_Q_pderiv0 v₀
  have hA₀_0 : MvPolynomial.eval 0 A₀ = 0 := by
    have h := congrArg (MvPolynomial.eval 0) hA_Q_decomp
    rw [hA_Q_0, map_add, map_mul, eval_X, Pi.zero_apply, zero_mul, add_zero] at h
    exact h.symm
  have hD_degTop : (B₀ * A₁ - B₁ * A₀).degreeOf top4V = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le top4V _ _).trans (by
        rw [hB0_def, hA1_def,
            Nat.eq_zero_of_le_zero ((degreeOf_killVar_le v₀ top4V B_Q).trans_eq hB_Q_degTop),
            Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_od v₀ top4V A_Q).trans_eq hA_Q_degTop)])
    · exact (degreeOf_mul_le top4V _ _).trans (by
        rw [hB1_def, hA0_def,
            Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_od v₀ top4V B_Q).trans_eq hB_Q_degTop),
            Nat.eq_zero_of_le_zero ((degreeOf_killVar_le v₀ top4V A_Q).trans_eq hA_Q_degTop)])
  have hD_degV0 : (B₀ * A₁ - B₁ * A₀).degreeOf v₀ = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sub_le v₀ _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le v₀ _ _).trans (by rw [hB0_degV0, hA1_degV0])
    · exact (degreeOf_mul_le v₀ _ _).trans (by rw [hB1_degV0, hA0_degV0])
  have hD_zero : B₀ * A₁ - B₁ * A₀ = 0 :=
    D_eq_zero_of_allDeg_lift hno hl_indep hv₀_top hv₀_ne hD_degTop hD_degV0
      (fun w hwtop ↦ coeff_one_WCurve_v0 hv₀_top hv₀_ne hA_Q_decomp hA0_degV0 hA1_degV0
        hA₀_0 hA₁_0 hA_Q_pderiv0 hwtop)
      (fun w hwtop u₁ hu₁ hl_ne ↦ eval_D_eq_zero_of_allDeg_lift h hΔ hα hA hno hv₀_top
        hQ_def hAQ_def hQ_decomp hA_Q_decomp hB_Q_decomp hA0_degV0 hA1_degV0 hB0_degV0 hB1_degV0
        hA₀_0 (hA₁_0 ▸ hv₀_ne) hwtop hu₁ hl_ne)
  have hQ_pderiv_v0 : pderiv v₀ Q = B₁ + X top4V * A₁ := by
    rw [hQ_decomp, map_add, Derivation.leibniz, pderiv_X,
      Pi.single_eq_of_ne hv₀_top.symm, smul_eq_mul, smul_zero, add_zero, hB1_def, hA1_def]
  have hQ_mul : Q * A₁ = A_Q * pderiv v₀ Q := by
    have hD0 : B₀ * A₁ = B₁ * A₀ := sub_eq_zero.mp hD_zero
    rw [hQ_pderiv_v0, hQ_decomp, hB_Q_decomp, hA_Q_decomp]
    linear_combination hD0
  have hdvd : Q ∣ A_Q * pderiv v₀ Q := ⟨A₁, hQ_mul.symm⟩
  rcases hQ_Irr.prime.dvd_or_dvd hdvd with ⟨R, hR⟩ | ⟨R, hR⟩
  · have hA_Q_ne : A_Q ≠ 0 := by
      intro h0
      have := hA_Q_pderiv0 v₀
      rw [h0, map_zero, map_zero] at this
      exact hv₀_ne this.symm
    have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hA_Q_ne)
    have hdeg := hA_Q_degTop
    rw [hR, degreeOf_mul_eq hQ_Irr.ne_zero hR_ne] at hdeg
    exact mem_vars_iff_degreeOf_ne_zero.mp (hQ_Full top4V) (Nat.eq_zero_of_add_eq_zero_right hdeg)
  · have hpv_ne : pderiv v₀ Q ≠ 0 := by
      intro h0
      have hA1_0' : A₁ = 0 := by
        rw [hA1_def, hAQ_def]
        have hcomm : pderiv v₀ (pderiv top4V Q) = pderiv top4V (pderiv v₀ Q) := pderiv_comm_od v₀ top4V Q
        rw [hcomm, h0, map_zero]
      rw [hA1_0', map_zero] at hA₁_0
      exact hv₀_ne hA₁_0.symm
    have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hpv_ne)
    have hdeg : (pderiv v₀ Q).degreeOf v₀ = 0 := degreeOf_pderiv_self_eq_zero hQ_MA
    rw [hR, degreeOf_mul_eq hQ_Irr.ne_zero hR_ne] at hdeg
    exact mem_vars_iff_degreeOf_ne_zero.mp (hQ_Full v₀) (Nat.eq_zero_of_add_eq_zero_right hdeg)

/-- **Universal All-Degree Rank-≥ 2 Kernel Theorem (`d ≤ 16`, World I & Subcase S2):**
for EVERY `AllDegCandidate P` (`d ≤ 16`) over `[Infinite K]` with `allDegDisc P = 0`,
`clearedA1 P = 0`, `clearedB1 P = 0`, at EVERY `x : Fin 4 → K` with `α(midTriple x) ≠ 0`,
`A(x) ≠ 0`, and `rank(LFormK g h1) ≥ 2`:
**`∀ i : Fin 5, HasLeftKernelK g i`** holds UNCONDITIONALLY (with ZERO `W₂ ≠ 0` hypothesis)! -/
theorem hasLeftKernelK_of_allDeg_rank2 [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hrank2 : ¬ ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
        (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀) :
    ∀ i : Fin 5, HasLeftKernelK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)) i := by
  classical
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  rcases allDeg_oneStep_rank_dichotomy h.multiAffine h.consistent hΔ hA1 hB1 hα hA with ⟨c, hL0, _⟩ | ⟨hrk1, _⟩
  · by_cases hsing : ∀ v : Vertex 4, v ≠ top4V → MvPolynomial.eval (oneStepProfY P x (-c)) (pderiv v P) = 0
    · -- Full singular point: invoke `hasLeftKernelK_of_allDeg_rank2_fullSingular`!
      have hAx1 : MvPolynomial.eval (shift4Val P x) (allDegA P) = 0 := by
        have h0' := congrArg (MvPolynomial.eval x) hA1
        rw [eval_clearedA1 P x hα, map_zero] at h0'
        exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ hα)
      have hall : ∀ v : Vertex 4, MvPolynomial.eval (oneStepProfY P x (-c)) (pderiv v P) = 0 := by
        intro v
        by_cases hv : v = top4V
        · subst hv; rw [eval_pderiv_top4V_oneStepProfY h.multiAffine, hAx1]
        · exact hsing v hv
      exact hasLeftKernelK_of_allDeg_rank2_fullSingular h hΔ hα hA hrank2 hall
    · -- Nonzero partial at `Y_{-c}` gives a direct left-kernel vector of `UFormK g i` for EVERY `i : Fin 5`!
      push Not at hsing
      obtain ⟨v₀, hv₀_top, hv₀_ne⟩ := hsing
      intro i
      by_contra hno
      obtain ⟨yInv, hyInv⟩ := exists_rightInv_of_not_hasLeftKernelK hno ⟨v₀, hv₀_top⟩
      have hev := congrArg (MvPolynomial.eval yInv) (hL0 i)
      rw [map_zero, LFormK_eq_sum_UFormK, map_sum] at hev
      have hsum : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            MvPolynomial.eval yInv (C (MvPolynomial.eval (oneStepProfY P x (-c)) (pderiv v P)) * UFormK g i v)) =
          MvPolynomial.eval (oneStepProfY P x (-c)) (pderiv v₀ P) := by
        rw [Finset.sum_eq_single v₀]
        · rw [map_mul, eval_C, eval_UFormK_eq_sum_uCoeffK g i ⟨v₀, hv₀_top⟩ yInv,
            hyInv ⟨v₀, hv₀_top⟩, ite_eq_left rfl, mul_one]
        · intro v hv hvv0
          have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
          rw [map_mul, eval_C, eval_UFormK_eq_sum_uCoeffK g i ⟨v, hvt⟩ yInv,
            hyInv ⟨v, hvt⟩, ite_eq_right (fun h ↦ hvv0 (congrArg Subtype.val h)), mul_zero]
        · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hv₀_top, Finset.mem_univ v₀⟩) hm
      rw [hsum] at hev
      exact hv₀_ne hev
  · exact absurd hrk1 hrank2

end UniversalRank2Kernel

end IntegrableSystems.BHCC.GlobalO1Branch2
