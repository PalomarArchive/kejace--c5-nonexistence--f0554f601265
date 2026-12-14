module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorW1

/-!
# Order-by-order tools for Theorem 3 of the S2T dossier (lane S2U)

This module proves no exclusion and discharges no open hypothesis. It contains the polynomial
algebra used for the induction of Theorem 3 of `docs/conjectures/o1-s2-top-s2t.md`.

* `eval_shiftPolyBT`, `pderiv_shiftPolyBT`, `shiftPolyBT_update_sub`: the shift `F(P + X)` and its
  derivatives; for `F` of degree at most one in `X_v`, moving the base point by `e_v` adds
  `∂_v F(P + X)`.
* `homogPartBT_support_tangent`: if `F` (of degree at most one in `X_v`) has no homogeneous part of
  degree below `k` at `P` and at `P + e_v`, then no monomial of the degree-`k` part at `P` contains
  `X_v` (characteristic zero). This is the invariance of the lowest part under tangent directions
  of the locus on which `F` vanishes to order `k`.
* `eval_update_of_support`: a polynomial none of whose monomials contains `X_v` does not depend on
  the value at `v`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function
open IntegrableSystems.BHCC.GlobalO1Branch2

variable {K : Type*} [Field K] {σ : Type*} [DecidableEq σ]

theorem eval_shiftPolyBT (P w : σ → K) (F : MvPolynomial σ K) :
    eval w (shiftPolyBT P F) = eval (fun v ↦ w v + P v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, map_add]
  | mul_X p u ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

theorem pderiv_shiftPolyBT (P : σ → K) (F : MvPolynomial σ K) (v : σ) :
    pderiv v (shiftPolyBT P F) = shiftPolyBT P (pderiv v F) := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, map_add, eval₂_add]
  | mul_X p u ih =>
    rw [eval₂_mul, eval₂_X, Derivation.leibniz, Derivation.leibniz, ih, map_add, pderiv_X,
      pderiv_C, add_zero]
    by_cases h : u = v
    · subst h; simp [smul_eq_mul, eval₂_add, eval₂_mul]
    · simp [Pi.single_apply, Ne.symm h, smul_eq_mul, eval₂_add, eval₂_mul]

/-- Moving the base point by `e_v` adds the shifted derivative (degree at most one in `X_v`). -/
theorem shiftPolyBT_update_sub [Infinite K] {F : MvPolynomial σ K} {v : σ} (hF : F.degreeOf v ≤ 1)
    (P : σ → K) :
    shiftPolyBT (update P v (P v + 1)) F - shiftPolyBT P F = shiftPolyBT P (pderiv v F) := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_sub, eval_shiftPolyBT, eval_shiftPolyBT, eval_shiftPolyBT]
  set g : σ → K := fun u ↦ w u + P u with hg
  have e1 : (fun u ↦ w u + update P v (P v + 1) u) = update g v (g v + 1) := by
    funext u
    by_cases hu : u = v
    · subst hu; simp [hg]; ring
    · simp [hg, hu]
  have h1 := eval_update_of_degreeOf_le_one hF g (g v + 1)
  have h0 := eval_update_of_degreeOf_le_one hF g (g v)
  rw [update_eq_self] at h0
  rw [e1, h1]
  linear_combination -h0

theorem homogPartBT_sub (d : ℕ) (A B : MvPolynomial σ K) :
    homogPartBT d (A - B) = homogPartBT d A - homogPartBT d B := by
  ext m
  rw [coeff_sub, coeff_homogPartBT, coeff_homogPartBT, coeff_homogPartBT, coeff_sub]
  split_ifs <;> simp

private theorem sum_add_single_or (μ : σ →₀ ℕ) (v : σ) :
    (μ + Finsupp.single v 1).sum (fun _ e ↦ e) = μ.sum (fun _ e ↦ e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]

/-- **Tangent invariance of the lowest part.** Let `F` have degree at most one in `X_v`, and let
`F` have no homogeneous part of degree below `k` at `P` and at `P + e_v`. Then no monomial of the
degree-`k` part of `F` at `P` contains `X_v`. -/
theorem homogPartBT_support_tangent [CharZero K] [Infinite K] {F : MvPolynomial σ K} {v : σ}
    (hF : F.degreeOf v ≤ 1) (P : σ → K) (k : ℕ)
    (h0 : ∀ m < k, homogPartBT m (shiftPolyBT P F) = 0)
    (h1 : ∀ m < k, homogPartBT m (shiftPolyBT (update P v (P v + 1)) F) = 0) :
    ∀ μ ∈ (homogPartBT k (shiftPolyBT P F)).support, μ v = 0 := by
  classical
  intro μ hμ
  by_contra hμv
  have hc : (homogPartBT k (shiftPolyBT P F)).coeff μ ≠ 0 := mem_support_iff.mp hμ
  rw [coeff_homogPartBT] at hc
  have hdeg : μ.sum (fun _ e ↦ e) = k := by
    by_contra hne; exact hc (if_neg hne)
  rw [if_pos hdeg] at hc
  set μ' : σ →₀ ℕ := μ - Finsupp.single v 1 with hμ'
  have hle : Finsupp.single v 1 ≤ μ := by
    rw [Finsupp.single_le_iff]; omega
  have hμeq : μ' + Finsupp.single v 1 = μ := tsub_add_cancel_of_le hle
  have hdeg' : μ'.sum (fun _ e ↦ e) + 1 = k := by rw [← sum_add_single_or, hμeq, hdeg]
  -- the coefficient of `μ'` in `∂_v (F(P + X))` vanishes
  have hD : (pderiv v (shiftPolyBT P F)).coeff μ' = 0 := by
    rw [pderiv_shiftPolyBT, ← shiftPolyBT_update_sub hF]
    have hh : homogPartBT (μ'.sum (fun _ e ↦ e))
        (shiftPolyBT (update P v (P v + 1)) F - shiftPolyBT P F) = 0 := by
      rw [homogPartBT_sub, h1 _ (by omega), h0 _ (by omega), sub_zero]
    have := congrArg (fun p ↦ p.coeff μ') hh
    simp only [coeff_homogPartBT, if_pos rfl, MvPolynomial.coeff_zero] at this
    exact this
  rw [coeff_pderiv, hμeq] at hD
  have hne : ((μ' v : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (μ' v)
  exact hc ((mul_eq_zero.mp hD).resolve_right (by simpa using hne))

/-- A polynomial none of whose monomials contains `X_v` does not depend on the value at `v`. -/
theorem eval_update_of_support (H : MvPolynomial σ K) (v : σ)
    (h : ∀ μ ∈ H.support, μ v = 0) (w : σ → K) (a : K) :
    eval (update w v a) H = eval w H := by
  classical
  rw [eval_eq, eval_eq]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hiv : i ≠ v := by
    rintro rfl
    exact (Finsupp.mem_support_iff.mp hi) (h μ hμ)
  rw [update_of_ne hiv]

/-- The restriction of a polynomial to a line, as a univariate polynomial. -/
theorem exists_linePoly_or (F : MvPolynomial σ K) (a b : σ → K) :
    ∃ q : Polynomial K, ∀ s : K, q.eval s = eval (fun i ↦ a i + s * b i) F := by
  refine ⟨aeval (fun i ↦ Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) F, fun s ↦ ?_⟩
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i ih =>
    simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, eval_X, ih]

/-- The constant term of a homogeneous part of positive degree is zero. -/
theorem eval_zero_homogPartBT {k : ℕ} (hk : 1 ≤ k) (F : MvPolynomial σ K) :
    eval (0 : σ → K) (homogPartBT k F) = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
    coeff_homogPartBT, if_neg]
  simp only [Finsupp.sum_zero_index]
  omega

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
