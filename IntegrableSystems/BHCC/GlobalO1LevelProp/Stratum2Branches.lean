module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import IntegrableSystems.BHCC.GlobalO1LevelProp.Stratum2Reduce

/-!
# Stratum 2 (`(1, 1)`-Proportional) Branch 1 & Branch 2b Complete Reduction (`d ≤ 16`)

This module completes the polynomial-curve and Taylor classification of Stratum 2 (`(1, 1)`-prop):

1. **Polynomial Taylor-2 & Taylor-3 Expansions** along `γ_e(ε) = x₃ + u_e ε + w_e ε² (+ v_e ε³)`,
   reducing `crossPoly4_w3_curve_limit` to pure `Edge5` linear algebra.
2. **Exact `M_5 : K^{10} → K⁵` Classification** (`(M_5 w)_j = ∑_m a_m w(edge5Of j m)`):
   - Full rank 5 via 7 explicit `5 × 5` Cramer minors whenever `a` (`∑ a_m = 0, a ≠ 0`) is not
     one of the four rank-4 cases (`(0,1)`, `(1,2)`, `(2,3)`, alternating `(1,-1,1,-1)`).
   - Face-surjectivity via explicit `4 × 4` / `3 × 3` Cramer minors.
   - Explicit rank-4 solvers for `(0,1)`, `(1,2)`, `(2,3)`, and alternating `(1,-1,1,-1)`.
3. **Two-Zero-Slot Proportionality `(0, 1)` and `(3, 4)`** (complementing `(0, 4)`, `(0, 3)`, `(1, 4)`
   from `Stratum2Reduce`).
4. **Branch 1 (`L_A ∤ Q_B`)**: unconditionally forces `topB Q x₁ x₂ x₃ ∥ topA Q x₁ x₂ x₃`
   (hence `topB P x₁' x₂' x₃' ∥ topA P x₁' x₂' x₃'`) across ALL cases of `a`.
5. **Branch 2 Classification & Branch 2b (`|supp| = 2, β_A ≠ 0`)**:
   - `|supp(L_A)| = 4` + `L_A ∣ Q_H` ⇒ `Q_H = 0`;
   - `|supp(L_A)| = 3` + `L_A ∣ Q_H` ⇒ `F_B ∥ F_A` or Branch 2c `F_A = G(a+b X_q), F_B = G(c+d X_q)`;
   - `|supp(L_A)| = 2` + `L_A ∣ Q_H` ⇒ `F_B ∥ F_A` or Branch 2a `F_A = (X_{i₀}-X_{i₁}) G_A, F_B = (X_{i₀}-X_{i₁}) G_B`
     or Branch 2b (`β_A ≠ 0`), which is closed unconditionally via the `r = 3` cubic curve!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## Section 1: Polynomial Taylor-2 & Taylor-3 Expansions -/

section TaylorExpand

variable {K : Type*} [Field K]

/-- Divide `p : Polynomial K` by `X ^ r` when all coefficients below degree `r` vanish. -/
theorem exists_X_pow_mul_of_coeff_lt {p : Polynomial K} {r : ℕ}
    (hlt : ∀ k < r, p.coeff k = 0) :
    ∃ q : Polynomial K, q.eval 0 = p.coeff r ∧ ∀ ε : K, p.eval ε = ε ^ r * q.eval ε := by
  let q : Polynomial K := ∑ k ∈ Finset.range (p.natDegree + 1 - r), Polynomial.C (p.coeff (k + r)) * Polynomial.X ^ k
  refine ⟨q, ?_, ?_⟩
  · simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    by_cases hr : r ≤ p.natDegree
    · have h0 : 0 ∈ Finset.range (p.natDegree + 1 - r) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [zero_pow hk]
      · intro h; exact absurd h0 h
    · have hrc : p.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hrc]; simp [show p.natDegree + 1 - r = 0 by omega]
  · intro ε
    rw [Polynomial.eval_eq_sum_range]
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Finset.mul_sum]
    by_cases hr : r ≤ p.natDegree
    · have hsplit : p.natDegree + 1 = r + (p.natDegree + 1 - r) := by omega
      conv_lhs => rw [hsplit]
      rw [Finset.sum_range_add]
      have hlow : ∑ x ∈ Finset.range r, p.coeff x * ε ^ x = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hlt k (Finset.mem_range.mp hk), zero_mul]
      rw [hlow, zero_add]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm r k, pow_add]; ring
    · have h0 : ∑ x ∈ Finset.range (p.natDegree + 1), p.coeff x * ε ^ x = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by rw [hlt k (by have := Finset.mem_range.mp hk; omega), zero_mul]
      rw [h0, show p.natDegree + 1 - r = 0 by omega]; simp

/-- Shifted polynomial `F_sh(y) = F(y + x₃)` on `Fin 4`. -/
noncomputable def diagShift4 (x₃ : K) (F : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  aeval (fun m : Fin 4 ↦ X m + C x₃) F

theorem eval_diagShift4 (x₃ : K) (F : MvPolynomial (Fin 4) K) (u : Fin 4 → K) :
    eval u (diagShift4 x₃ F) = eval (fun m ↦ u m + x₃) F := by
  rw [diagShift4, eval_aeval_eq]
  congr 2; funext m; simp

theorem isMultiAffine_diagShift4 {F : MvPolynomial (Fin 4) K} (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (x₃ : K) (m : Fin 4) : (diagShift4 x₃ F).degreeOf m ≤ 1 := by
  rw [diagShift4, eq_sum_sqExp4_of_multiaffine hMA, map_sum]
  refine (degreeOf_sum_le m _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  rw [map_prod]; simp only [aeval_X]
  have hprod : (∏ i ∈ S, (X i + C x₃ : MvPolynomial (Fin 4) K)).degreeOf m ≤
      ∑ i ∈ S, (X i + C x₃ : MvPolynomial (Fin 4) K).degreeOf m := degreeOf_prod_le m S _
  refine hprod.trans ?_
  calc ∑ i ∈ S, (X i + C x₃ : MvPolynomial (Fin 4) K).degreeOf m
      ≤ ∑ i ∈ S, (if i = m then 1 else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (degreeOf_add_le m (X i) (C x₃)).trans ?_
        rw [degreeOf_C, Nat.max_zero, degreeOf_X]
        by_cases h : i = m
        · subst h; simp
        · simp [h, Ne.symm h]
    _ ≤ 1 := by
        by_cases hm : m ∈ S
        · simp [Finset.sum_ite_eq', hm]
        · simp [Finset.sum_ite_eq', hm]

theorem coeff_diagShift4_empty (x₃ : K) (F : MvPolynomial (Fin 4) K) :
    (diagShift4 x₃ F).coeff (sqExp4 ∅) = eval (fun _ ↦ x₃) F := by
  have hsq0 : sqExp4 (∅ : Finset (Fin 4)) = 0 := by
    ext m; simp [sqExp4]
  have h0 : eval (0 : Fin 4 → K) (diagShift4 x₃ F) = (diagShift4 x₃ F).coeff (sqExp4 ∅) := by
    rw [hsq0, eval_zero, constantCoeff_eq]
  rw [← h0, eval_diagShift4]; congr 2; funext m; simp

theorem coeff_diagShift4_singleton {F : MvPolynomial (Fin 4) K} (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (x₃ : K) (m : Fin 4) :
    (diagShift4 x₃ F).coeff (sqExp4 {m}) = diagTaylor1Vec x₃ F m := by
  have hsh := isMultiAffine_diagShift4 hMA x₃
  let e_m : Fin 4 → K := Pi.single m 1
  have h0 := eval_diagShift4 x₃ F (fun _ ↦ 0)
  have h1 := eval_diagShift4 x₃ F e_m
  have hsub : eval e_m (diagShift4 x₃ F) - eval (fun _ ↦ 0) (diagShift4 x₃ F) =
      (diagShift4 x₃ F).coeff (sqExp4 {m}) := by
    conv_lhs => rw [eq_sum_sqExp4_of_multiaffine hsh]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ({m} : Finset (Fin 4))]
    · simp only [map_mul, eval_C, eval_X, Finset.prod_singleton, e_m, Pi.single_eq_same]; ring
    · intro S _ hSne
      simp only [map_mul, eval_C, map_prod, eval_X]
      by_cases hS0 : S = ∅
      · subst hS0; simp
      · have hprod0 : (∏ i ∈ S, (0 : K)) = 0 := by
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
          exact Finset.prod_eq_zero hi rfl
        have hprod1 : (∏ i ∈ S, e_m i) = 0 := by
          have hex : ∃ i ∈ S, i ≠ m := by
            by_contra hall; push Not at hall
            apply hSne; ext i; constructor
            · intro hi; exact Finset.mem_singleton.mpr (hall i hi)
            · intro hi
              obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
              have hj' := hall j hj; subst hj'
              rwa [Finset.mem_singleton.mp hi]
          obtain ⟨i, hiS, him⟩ := hex
          exact Finset.prod_eq_zero hiS (by simp [e_m, him])
        rw [hprod0, hprod1]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hsub, h0, h1]
  have hu := eval_update_of_degreeOf_le_one (hMA m) (fun _ ↦ x₃) (1 + x₃)
  have hf1 : Function.update (fun _ : Fin 4 ↦ x₃) m (1 + x₃) = fun i ↦ e_m i + x₃ := by
    funext i; by_cases h : i = m
    · subst h; simp [e_m]
    · simp [e_m, h]
  have hu0 := eval_update_of_degreeOf_le_one (hMA m) (fun _ ↦ x₃) x₃
  rw [Function.update_eq_self] at hu0
  rw [hf1] at hu
  have hzero : (fun _ : Fin 4 ↦ (0 : K) + x₃) = fun _ ↦ x₃ := funext fun _ ↦ zero_add x₃
  rw [hzero, diagTaylor1Vec]
  linear_combination hu - hu0

private lemma pderiv_comm_4 (i j : Fin 4) (F : MvPolynomial (Fin 4) K) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  by_cases hij : i = j
  · subst hij; rfl
  · ext d; simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    rw [add_right_comm]; ring

private lemma degreeOf_pderiv_le_4 (i j : Fin 4) (F : MvPolynomial (Fin 4) K) :
    (pderiv i F).degreeOf j ≤ F.degreeOf j := by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
  have hmF : d + Finsupp.single i 1 ∈ F.support := by
    rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
  have hle := monomial_le_degreeOf j hmF
  have hadd : d j ≤ (d + Finsupp.single i 1 : Fin 4 →₀ ℕ) j := by
    rw [Finsupp.add_apply]; exact Nat.le_add_right _ _
  exact hadd.trans hle

private lemma eval_update_of_degreeOf_zero_4 {G : MvPolynomial (Fin 4) K} {m : Fin 4}
    (h0 : G.degreeOf m = 0) (v : Fin 4 → K) (a : K) :
    eval (Function.update v m a) G = eval v G := by
  have hp0 : pderiv m G = 0 := pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; omega)
  have u1 := eval_update_of_degreeOf_le_one (h0.le.trans (Nat.zero_le 1)) v a
  have u2 := eval_update_of_degreeOf_le_one (h0.le.trans (Nat.zero_le 1)) v (v m)
  rw [Function.update_eq_self] at u2
  rw [hp0, map_zero, mul_zero, zero_add] at u1 u2
  rw [u1, ← u2]

theorem coeff_diagShift4_pair {F : MvPolynomial (Fin 4) K} (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (x₃ : K) {p q : Fin 4} (hpq : p ≠ q) :
    (diagShift4 x₃ F).coeff (sqExp4 {p, q}) = eval (fun _ ↦ x₃) (pderiv p (pderiv q F)) := by
  have hsh := isMultiAffine_diagShift4 hMA x₃
  let e_pq : Fin 4 → K := fun i ↦ if i = p ∨ i = q then 1 else 0
  let e_p : Fin 4 → K := Pi.single p 1
  let e_q : Fin 4 → K := Pi.single q 1
  let e_0 : Fin 4 → K := fun _ ↦ 0
  have hdiff : eval e_pq (diagShift4 x₃ F) - eval e_p (diagShift4 x₃ F) -
      eval e_q (diagShift4 x₃ F) + eval e_0 (diagShift4 x₃ F) =
      (diagShift4 x₃ F).coeff (sqExp4 {p, q}) := by
    conv_lhs => rw [eq_sum_sqExp4_of_multiaffine hsh]
    rw [map_sum, map_sum, map_sum, map_sum]
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single ({p, q} : Finset (Fin 4))]
    · simp only [map_mul, eval_C, eval_X, Finset.prod_pair hpq]
      simp [e_pq, e_p, e_q, e_0, hpq, hpq.symm]
    · intro S _ hSne
      simp only [map_mul, eval_C, map_prod, eval_X]
      by_cases hsub : S ⊆ {p, q}
      · have hcases : S = ∅ ∨ S = {p} ∨ S = {q} := by
          by_cases hp : p ∈ S <;> by_cases hq : q ∈ S
          · exfalso; apply hSne; ext i; exact ⟨fun hi ↦ hsub hi, fun hi ↦ by
              rcases Finset.mem_insert.mp hi with rfl | hqi
              · exact hp
              · rw [Finset.mem_singleton.mp hqi]; exact hq⟩
          · right; left; ext i; constructor
            · intro hi; rcases Finset.mem_insert.mp (hsub hi) with rfl | hqi
              · exact Finset.mem_singleton_self _
              · exact absurd (Finset.mem_singleton.mp hqi ▸ hi) hq
            · intro hi; rwa [Finset.mem_singleton.mp hi]
          · right; right; ext i; constructor
            · intro hi; rcases Finset.mem_insert.mp (hsub hi) with rfl | hqi
              · exact absurd hi hp
              · exact hqi
            · intro hi; rwa [Finset.mem_singleton.mp hi]
          · left; ext i; constructor
            · intro hi; rcases Finset.mem_insert.mp (hsub hi) with rfl | hqi
              · exact absurd hi hp
              · exact absurd (Finset.mem_singleton.mp hqi ▸ hi) hq
            · intro hi; exact absurd hi (Finset.notMem_empty _)
        rcases hcases with rfl | rfl | rfl
        · simp
        · simp [e_pq, e_p, e_q, e_0, hpq]
        · simp [e_pq, e_p, e_q, e_0, hpq.symm]
      · obtain ⟨i, hiS, hin⟩ := Finset.not_subset.mp hsub
        have hip : i ≠ p := fun h ↦ hin (by rw [h]; simp)
        have hiq : i ≠ q := fun h ↦ hin (by rw [h]; simp)
        have h1 : (∏ j ∈ S, e_pq j) = 0 := Finset.prod_eq_zero hiS (by simp [e_pq, hip, hiq])
        have h2 : (∏ j ∈ S, e_p j) = 0 := Finset.prod_eq_zero hiS (by simp [e_p, Pi.single_eq_of_ne hip])
        have h3 : (∏ j ∈ S, e_q j) = 0 := Finset.prod_eq_zero hiS (by simp [e_q, Pi.single_eq_of_ne hiq])
        have h4 : (∏ j ∈ S, e_0 j) = 0 := Finset.prod_eq_zero hiS rfl
        rw [h1, h2, h3, h4]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hdiff, eval_diagShift4, eval_diagShift4, eval_diagShift4, eval_diagShift4]
  have hdeg_p0 : (pderiv p F).degreeOf p = 0 := by
    rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
    have hmF : d + Finsupp.single p 1 ∈ F.support := by
      rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
    have hle := (monomial_le_degreeOf p hmF).trans (hMA p); simp at hle; omega
  have hstep (v : Fin 4 → K) :
      eval (Function.update v p (1 + x₃)) F - eval (Function.update v p x₃) F =
        eval (Function.update v p 0) (pderiv p F) := by
    have h1 := eval_update_of_degreeOf_le_one (hMA p) v (1 + x₃)
    have h0 := eval_update_of_degreeOf_le_one (hMA p) v x₃
    rw [h1, h0, eval_update_of_degreeOf_zero_4 hdeg_p0]; ring
  have hA : eval (fun m ↦ e_pq m + x₃) F - eval (fun m ↦ e_q m + x₃) F =
      eval (Function.update (fun m ↦ e_q m + x₃) p 0) (pderiv p F) := by
    have h1 : (fun m ↦ e_pq m + x₃) = Function.update (fun m ↦ e_q m + x₃) p (1 + x₃) := by
      funext m; by_cases hmp : m = p
      · subst hmp; simp [e_pq, e_q]
      · by_cases hmq : m = q
        · subst hmq; simp [e_pq, e_q, hmp]
        · simp [e_pq, e_q, hmp, hmq, Pi.single_apply]
    have h2 : (fun m ↦ e_q m + x₃) = Function.update (fun m ↦ e_q m + x₃) p x₃ := by
      funext m; by_cases hmp : m = p
      · subst hmp; simp [e_q, hpq, Pi.single_apply]
      · simp [hmp]
    conv_lhs => rw [h1]; arg 2; rw [h2]
    exact hstep (fun m ↦ e_q m + x₃)
  have hB : eval (fun m ↦ e_p m + x₃) F - eval (fun m ↦ e_0 m + x₃) F =
      eval (Function.update (fun _ ↦ x₃) p 0) (pderiv p F) := by
    have h1 : (fun m ↦ e_p m + x₃) = Function.update (fun _ ↦ x₃) p (1 + x₃) := by
      funext m; by_cases hmp : m = p
      · subst hmp; simp [e_p]
      · simp [e_p, hmp]
    have h2 : (fun m ↦ e_0 m + x₃) = Function.update (fun _ ↦ x₃) p x₃ := by
      funext m; by_cases hmp : m = p <;> simp [e_0, hmp]
    conv_lhs => rw [h1]; arg 2; rw [h2]
    exact hstep (fun _ ↦ x₃)
  have hMA_p : (pderiv p F).degreeOf q ≤ 1 := (degreeOf_pderiv_le_4 p q F).trans (hMA q)
  have hC : eval (Function.update (fun m ↦ e_q m + x₃) p 0) (pderiv p F) -
      eval (Function.update (fun _ ↦ x₃) p 0) (pderiv p F) =
      eval (Function.update (fun _ ↦ x₃) p 0) (pderiv q (pderiv p F)) := by
    let base := Function.update (fun _ : Fin 4 ↦ x₃) p 0
    have h1 : Function.update (fun m ↦ e_q m + x₃) p 0 = Function.update base q (1 + x₃) := by
      funext m; by_cases hmp : m = p
      · subst hmp; simp [base, hpq]
      · by_cases hmq : m = q
        · subst hmq; simp [base, e_q, hmp]
        · simp [base, e_q, hmp, hmq, Pi.single_apply]
    have h2 : base = Function.update base q x₃ := by
      funext m; by_cases hmq : m = q
      · subst hmq; simp [base, hpq.symm]
      · simp [hmq]
    change eval (Function.update (fun m ↦ e_q m + x₃) p 0) (pderiv p F) - eval base (pderiv p F) = _
    rw [h1]; conv_lhs => arg 2; rw [h2]
    have u1 := eval_update_of_degreeOf_le_one hMA_p base (1 + x₃)
    have u0 := eval_update_of_degreeOf_le_one hMA_p base x₃
    rw [u1, u0]; ring
  have hdeg_p0 : (pderiv p F).degreeOf p = 0 := by
    rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
    have hmF : d + Finsupp.single p 1 ∈ F.support := by
      rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
    have hle := (monomial_le_degreeOf p hmF).trans (hMA p); simp at hle; omega
  have hind_p : (pderiv q (pderiv p F)).degreeOf p = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_4 q p (pderiv p F)).trans (by omega))
  rw [eval_update_of_degreeOf_zero_4 hind_p, pderiv_comm_4] at hC
  linear_combination hA - hB + hC

/-- Linear Taylor form `L_F(u) = ∑ m, diagTaylor1Vec x₃ F m * u m`. -/
noncomputable def linForm4 (x₃ : K) (F : MvPolynomial (Fin 4) K) (u : Fin 4 → K) : K :=
  ∑ m : Fin 4, diagTaylor1Vec x₃ F m * u m

/-- Quadratic Taylor form `Q_F(u) = ∑_{p < q} (∂_p ∂_q F)(x₃) * u p * u q`. -/
noncomputable def quadForm4 (x₃ : K) (F : MvPolynomial (Fin 4) K) (u : Fin 4 → K) : K :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2),
    (diagShift4 x₃ F).coeff (sqExp4 S) * ∏ m ∈ S, u m

private lemma eval_aeval_poly {σ : Type*} (q : σ → Polynomial K) (F : MvPolynomial σ K) (ε : K) :
    (aeval q F).eval ε = eval (fun m ↦ (q m).eval ε) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add f g hf hg => simp [hf, hg]
  | mul_X f m hf => simp [hf]

/-- Exact quadratic-curve Taylor expansion of a multiaffine diagonal-vanishing polynomial `F`:
along `γ_m(ε) = x₃ + u_m ε + w_m ε²`, `F(γ(ε))` has `coeff 0 = 0`, `coeff 1 = L_F(u)`,
`coeff 2 = L_F(w) + Q_F(u)`! -/
theorem poly_taylor2_expansion {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0)
    (x₃ : K) (u w : Fin 4 → K) :
    let p : Polynomial K := aeval (fun m : Fin 4 ↦ Polynomial.C (u m) * Polynomial.X + Polynomial.C (w m) * Polynomial.X ^ 2) (diagShift4 x₃ F)
    (∀ ε : K, eval (fun m ↦ x₃ + u m * ε + w m * ε ^ 2) F = p.eval ε) ∧
    p.coeff 0 = 0 ∧
    p.coeff 1 = linForm4 x₃ F u ∧
    p.coeff 2 = linForm4 x₃ F w + quadForm4 x₃ F u := by
  dsimp only
  let qm : Fin 4 → Polynomial K := fun m ↦ Polynomial.C (u m) * Polynomial.X + Polynomial.C (w m) * Polynomial.X ^ 2
  have hsh := isMultiAffine_diagShift4 hMA x₃
  have hsum : aeval qm (diagShift4 x₃ F) =
      ∑ S : Finset (Fin 4), Polynomial.C ((diagShift4 x₃ F).coeff (sqExp4 S)) * ∏ m ∈ S, qm m := by
    conv_lhs => rw [eq_sum_sqExp4_of_multiaffine hsh]
    rw [map_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, aeval_C, Polynomial.algebraMap_eq, map_prod]; simp only [aeval_X]
  have hqm_coeff (m : Fin 4) : (qm m).coeff 0 = 0 ∧ (qm m).coeff 1 = u m ∧ (qm m).coeff 2 = w m := by
    refine ⟨by simp [qm], by simp [qm], by simp [qm]⟩
  have hprod_coeff_lt (S : Finset (Fin 4)) (k : ℕ) (hk : k < S.card) :
      (∏ m ∈ S, qm m).coeff k = 0 := by
    have hdvd : Polynomial.X ^ S.card ∣ ∏ m ∈ S, qm m := by
      have : Polynomial.X ^ S.card = ∏ _m ∈ S, (Polynomial.X : Polynomial K) := by simp
      rw [this]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun m _ ↦ by
        refine ⟨Polynomial.C (u m) + Polynomial.C (w m) * Polynomial.X, ?_⟩
        dsimp only [qm]; ring
    obtain ⟨g, hg⟩ := hdvd
    rw [hg, Polynomial.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
  have hcard1_eq : Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 1) = {{0}, {1}, {2}, {3}} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ε
    rw [eval_aeval_poly, eval_diagShift4]; congr 2; funext m; simp; ring
  · rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [Polynomial.coeff_C_mul]
    by_cases hS : S = ∅
    · subst hS; rw [coeff_diagShift4_empty, hdiag x₃, zero_mul]
    · rw [hprod_coeff_lt S 0 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)), mul_zero]
  · rw [hsum, Polynomial.finsetSum_coeff, linForm4]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 4) ↦ S.card = 1)]
    have hrest : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ ¬ S.card = 1),
        (Polynomial.C ((diagShift4 x₃ F).coeff (sqExp4 S)) * ∏ m ∈ S, qm m).coeff 1 = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Polynomial.coeff_C_mul]
      have hne1 : S.card ≠ 1 := (Finset.mem_filter.mp hS).2
      by_cases h0 : S.card = 0
      · rw [Finset.card_eq_zero.mp h0, coeff_diagShift4_empty, hdiag x₃, zero_mul]
      · rw [hprod_coeff_lt S 1 (by omega), mul_zero]
    rw [hrest, add_zero, hcard1_eq]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.sum_univ_four, Polynomial.coeff_C_mul, Finset.prod_singleton,
      (hqm_coeff _).2.1, coeff_diagShift4_singleton hMA x₃, show ({0} : Finset (Fin 4)) ≠ {1} by decide,
      show ({0} : Finset (Fin 4)) ≠ {2} by decide, show ({0} : Finset (Fin 4)) ≠ {3} by decide,
      show ({1} : Finset (Fin 4)) ≠ {2} by decide, show ({1} : Finset (Fin 4)) ≠ {3} by decide,
      show ({2} : Finset (Fin 4)) ≠ {3} by decide, or_self, not_false_eq_true]
    ring
  · rw [hsum, Polynomial.finsetSum_coeff, linForm4, quadForm4]
    have hsplit : ∀ f : Finset (Fin 4) → K,
        ∑ S : Finset (Fin 4), f S =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 1), f S +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2), f S +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card ≠ 1 ∧ S.card ≠ 2), f S := fun f ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 4) ↦ S.card = 1)]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun S : Finset (Fin 4) ↦ ¬ S.card = 1))
        (fun S : Finset (Fin 4) ↦ S.card = 2)]
      simp only [Finset.filter_filter]
      have h1 : Finset.univ.filter (fun S : Finset (Fin 4) ↦ ¬ S.card = 1 ∧ S.card = 2) =
          Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2) := by ext S; simp; omega
      rw [h1, add_assoc]
    rw [hsplit]
    have hrest : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card ≠ 1 ∧ S.card ≠ 2),
        (Polynomial.C ((diagShift4 x₃ F).coeff (sqExp4 S)) * ∏ m ∈ S, qm m).coeff 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Polynomial.coeff_C_mul]
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hS).2
      by_cases h0 : S.card = 0
      · rw [Finset.card_eq_zero.mp h0, coeff_diagShift4_empty, hdiag x₃, zero_mul]
      · rw [hprod_coeff_lt S 2 (by omega), mul_zero]
    rw [hrest, add_zero]; congr 1
    · rw [hcard1_eq]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.sum_univ_four, Polynomial.coeff_C_mul, Finset.prod_singleton,
        (hqm_coeff _).2.2, coeff_diagShift4_singleton hMA x₃, show ({0} : Finset (Fin 4)) ≠ {1} by decide,
        show ({0} : Finset (Fin 4)) ≠ {2} by decide, show ({0} : Finset (Fin 4)) ≠ {3} by decide,
        show ({1} : Finset (Fin 4)) ≠ {2} by decide, show ({1} : Finset (Fin 4)) ≠ {3} by decide,
        show ({2} : Finset (Fin 4)) ≠ {3} by decide, or_self, not_false_eq_true]
      ring
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Polynomial.coeff_C_mul]; congr 1
      obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2
      rw [Finset.prod_pair hpq, Finset.prod_pair hpq]
      have hmul : qm p * qm q =
          Polynomial.C (u p * u q) * Polynomial.X ^ 2 +
          Polynomial.C (u p * w q + w p * u q) * Polynomial.X ^ 3 +
          Polynomial.C (w p * w q) * Polynomial.X ^ 4 := by
        dsimp only [qm]; simp only [map_mul, map_add]; ring
      rw [hmul, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
      simp

/-- Exact cubic-curve Taylor expansion along `γ_m(ε) = x₃ + u_m ε + w_m ε² + v_m ε³`!
Exports `coeff 0, 1, 2` AND `coeff 3` as `linForm4 x₃ F v + rem3(u, w)` where `rem3` does NOT depend on `v`! -/
theorem poly_taylor3_expansion {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0)
    (x₃ : K) (u w v : Fin 4 → K) :
    let qm : Fin 4 → Polynomial K := fun m ↦
      Polynomial.C (u m) * Polynomial.X + Polynomial.C (w m) * Polynomial.X ^ 2 + Polynomial.C (v m) * Polynomial.X ^ 3
    let p : Polynomial K := aeval qm (diagShift4 x₃ F)
    (∀ ε : K, eval (fun m ↦ x₃ + u m * ε + w m * ε ^ 2 + v m * ε ^ 3) F = p.eval ε) ∧
    p.coeff 0 = 0 ∧
    p.coeff 1 = linForm4 x₃ F u ∧
    p.coeff 2 = linForm4 x₃ F w + quadForm4 x₃ F u ∧
    p.coeff 3 = linForm4 x₃ F v +
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2),
        (diagShift4 x₃ F).coeff (sqExp4 S) *
          (∑ p ∈ S, u p * ∏ q ∈ S.erase p, w q)) +
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3),
        (diagShift4 x₃ F).coeff (sqExp4 S) * ∏ m ∈ S, u m) := by
  dsimp only
  let qm : Fin 4 → Polynomial K := fun m ↦
    Polynomial.C (u m) * Polynomial.X + Polynomial.C (w m) * Polynomial.X ^ 2 + Polynomial.C (v m) * Polynomial.X ^ 3
  have hsh := isMultiAffine_diagShift4 hMA x₃
  have hsum : aeval qm (diagShift4 x₃ F) =
      ∑ S : Finset (Fin 4), Polynomial.C ((diagShift4 x₃ F).coeff (sqExp4 S)) * ∏ m ∈ S, qm m := by
    conv_lhs => rw [eq_sum_sqExp4_of_multiaffine hsh]
    rw [map_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, aeval_C, Polynomial.algebraMap_eq, map_prod]; simp only [aeval_X]
  have hqm_coeff (m : Fin 4) : (qm m).coeff 0 = 0 ∧ (qm m).coeff 1 = u m ∧
      (qm m).coeff 2 = w m ∧ (qm m).coeff 3 = v m := by
    refine ⟨by simp [qm], by simp [qm], by simp [qm], by simp [qm]⟩
  have hprod_coeff_lt (S : Finset (Fin 4)) (k : ℕ) (hk : k < S.card) :
      (∏ m ∈ S, qm m).coeff k = 0 := by
    have hdvd : Polynomial.X ^ S.card ∣ ∏ m ∈ S, qm m := by
      have : Polynomial.X ^ S.card = ∏ _m ∈ S, (Polynomial.X : Polynomial K) := by simp
      rw [this]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun m _ ↦ by
        refine ⟨Polynomial.C (u m) + Polynomial.C (w m) * Polynomial.X + Polynomial.C (v m) * Polynomial.X ^ 2, ?_⟩
        dsimp only [qm]; ring
    obtain ⟨g, hg⟩ := hdvd
    rw [hg, Polynomial.coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))
  have hpair_c2 {a b : Fin 4} : (qm a * qm b).coeff 2 = u a * u b := by
    have hmul : qm a * qm b =
        Polynomial.C (u a * u b) * Polynomial.X ^ 2 +
        Polynomial.C (u a * w b + w a * u b) * Polynomial.X ^ 3 +
        Polynomial.C (u a * v b + w a * w b + v a * u b) * Polynomial.X ^ 4 +
        Polynomial.C (w a * v b + v a * w b) * Polynomial.X ^ 5 +
        Polynomial.C (v a * v b) * Polynomial.X ^ 6 := by
      dsimp only [qm]; simp only [map_mul, map_add]; ring
    rw [hmul]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]; norm_num
  have hpair_c3 {a b : Fin 4} : (qm a * qm b).coeff 3 = u a * w b + u b * w a := by
    have hmul : qm a * qm b =
        Polynomial.C (u a * u b) * Polynomial.X ^ 2 +
        Polynomial.C (u a * w b + u b * w a) * Polynomial.X ^ 3 +
        Polynomial.C (u a * v b + w a * w b + v a * u b) * Polynomial.X ^ 4 +
        Polynomial.C (w a * v b + v a * w b) * Polynomial.X ^ 5 +
        Polynomial.C (v a * v b) * Polynomial.X ^ 6 := by
      dsimp only [qm]; simp only [map_mul, map_add]; ring
    rw [hmul]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow]; norm_num
  have htriple_c3 (S : Finset (Fin 4)) (hS3 : S.card = 3) :
      (∏ m ∈ S, qm m).coeff 3 = ∏ m ∈ S, u m := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS3
    have hprod : ∏ m ∈ ({a, b, c} : Finset (Fin 4)), qm m = qm a * qm b * qm c := by
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, mul_assoc]
    have hprod_u : ∏ m ∈ ({a, b, c} : Finset (Fin 4)), u m = u a * u b * u c := by
      rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, mul_assoc]
    rw [hprod, hprod_u]
    have hq (m : Fin 4) : qm m = Polynomial.X * (Polynomial.C (u m) + Polynomial.X * (Polynomial.C (w m) + Polynomial.C (v m) * Polynomial.X)) := by
      dsimp only [qm]; ring
    rw [hq a, hq b, hq c]
    have hfac : Polynomial.X * (Polynomial.C (u a) + Polynomial.X * (Polynomial.C (w a) + Polynomial.C (v a) * Polynomial.X)) *
        (Polynomial.X * (Polynomial.C (u b) + Polynomial.X * (Polynomial.C (w b) + Polynomial.C (v b) * Polynomial.X))) *
        (Polynomial.X * (Polynomial.C (u c) + Polynomial.X * (Polynomial.C (w c) + Polynomial.C (v c) * Polynomial.X))) =
        Polynomial.X ^ 3 * ((Polynomial.C (u a) + Polynomial.X * (Polynomial.C (w a) + Polynomial.C (v a) * Polynomial.X)) *
          (Polynomial.C (u b) + Polynomial.X * (Polynomial.C (w b) + Polynomial.C (v b) * Polynomial.X)) *
          (Polynomial.C (u c) + Polynomial.X * (Polynomial.C (w c) + Polynomial.C (v c) * Polynomial.X))) := by ring
    rw [hfac, Polynomial.coeff_X_pow_mul, Polynomial.coeff_zero_eq_eval_zero]
    simp
  have hcard1_eq : Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 1) = {{0}, {1}, {2}, {3}} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ε
    rw [eval_aeval_poly, eval_diagShift4]; congr 2; funext m; simp; ring
  · rw [hsum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [Polynomial.coeff_C_mul]
    by_cases hS : S = ∅
    · subst hS; rw [coeff_diagShift4_empty, hdiag x₃, zero_mul]
    · rw [hprod_coeff_lt S 0 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)), mul_zero]
  · rw [hsum, Polynomial.finsetSum_coeff, linForm4]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 4) ↦ S.card = 1)]
    have hrest : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ ¬ S.card = 1),
        (Polynomial.C ((diagShift4 x₃ F).coeff (sqExp4 S)) * ∏ m ∈ S, qm m).coeff 1 = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Polynomial.coeff_C_mul]
      have hne1 : S.card ≠ 1 := (Finset.mem_filter.mp hS).2
      by_cases h0 : S.card = 0
      · rw [Finset.card_eq_zero.mp h0, coeff_diagShift4_empty, hdiag x₃, zero_mul]
      · rw [hprod_coeff_lt S 1 (by omega), mul_zero]
    rw [hrest, add_zero, hcard1_eq]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      Fin.sum_univ_four, Polynomial.coeff_C_mul, Finset.prod_singleton,
      (hqm_coeff _).2.1, coeff_diagShift4_singleton hMA x₃, show ({0} : Finset (Fin 4)) ≠ {1} by decide,
      show ({0} : Finset (Fin 4)) ≠ {2} by decide, show ({0} : Finset (Fin 4)) ≠ {3} by decide,
      show ({1} : Finset (Fin 4)) ≠ {2} by decide, show ({1} : Finset (Fin 4)) ≠ {3} by decide,
      show ({2} : Finset (Fin 4)) ≠ {3} by decide, or_self, not_false_eq_true]
    ring
  · rw [hsum, Polynomial.finsetSum_coeff, linForm4, quadForm4]
    have hsplit : ∀ f : Finset (Fin 4) → K,
        ∑ S : Finset (Fin 4), f S =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 1), f S +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2), f S +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card ≠ 1 ∧ S.card ≠ 2), f S := fun f ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 4) ↦ S.card = 1)]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun S : Finset (Fin 4) ↦ ¬ S.card = 1))
        (fun S : Finset (Fin 4) ↦ S.card = 2)]
      simp only [Finset.filter_filter]
      have h1 : Finset.univ.filter (fun S : Finset (Fin 4) ↦ ¬ S.card = 1 ∧ S.card = 2) =
          Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2) := by ext S; simp; omega
      rw [h1, add_assoc]
    rw [hsplit]
    have hrest : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card ≠ 1 ∧ S.card ≠ 2),
        (Polynomial.C ((diagShift4 x₃ F).coeff (sqExp4 S)) * ∏ m ∈ S, qm m).coeff 2 = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Polynomial.coeff_C_mul]
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hS).2
      by_cases h0 : S.card = 0
      · rw [Finset.card_eq_zero.mp h0, coeff_diagShift4_empty, hdiag x₃, zero_mul]
      · rw [hprod_coeff_lt S 2 (by omega), mul_zero]
    rw [hrest, add_zero]; congr 1
    · rw [hcard1_eq]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.sum_univ_four, Polynomial.coeff_C_mul, Finset.prod_singleton,
        (hqm_coeff _).2.2.1, coeff_diagShift4_singleton hMA x₃, show ({0} : Finset (Fin 4)) ≠ {1} by decide,
        show ({0} : Finset (Fin 4)) ≠ {2} by decide, show ({0} : Finset (Fin 4)) ≠ {3} by decide,
        show ({1} : Finset (Fin 4)) ≠ {2} by decide, show ({1} : Finset (Fin 4)) ≠ {3} by decide,
        show ({2} : Finset (Fin 4)) ≠ {3} by decide, or_self, not_false_eq_true]
      ring
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Polynomial.coeff_C_mul]; congr 1
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2
      rw [Finset.prod_pair hab, Finset.prod_pair hab, hpair_c2]
  · rw [hsum, Polynomial.finsetSum_coeff, linForm4]
    have hsplit : ∀ f : Finset (Fin 4) → K,
        ∑ S : Finset (Fin 4), f S =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 1), f S +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2), f S +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3), f S +
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 0 ∨ S.card = 4), f S := fun f ↦ by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin 4) ↦ S.card = 1)]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun S : Finset (Fin 4) ↦ ¬ S.card = 1))
        (fun S : Finset (Fin 4) ↦ S.card = 2)]
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ.filter (fun S : Finset (Fin 4) ↦ ¬ S.card = 1)).filter
        (fun S : Finset (Fin 4) ↦ ¬ S.card = 2)) (fun S : Finset (Fin 4) ↦ S.card = 3)]
      simp only [Finset.filter_filter]
      have h1 : Finset.univ.filter (fun S : Finset (Fin 4) ↦ ¬ S.card = 1 ∧ S.card = 2) =
          Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2) := by ext S; simp; omega
      have h2 : Finset.univ.filter (fun S : Finset (Fin 4) ↦ (¬ S.card = 1 ∧ ¬ S.card = 2) ∧ S.card = 3) =
          Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 3) := by ext S; simp; omega
      have h3 : Finset.univ.filter (fun S : Finset (Fin 4) ↦ (¬ S.card = 1 ∧ ¬ S.card = 2) ∧ ¬ S.card = 3) =
          Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 0 ∨ S.card = 4) := by
        ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hle : S.card ≤ 4 := (Finset.card_le_univ S).trans (by simp)
        omega
      rw [h1, h2, h3]; ring
    rw [hsplit]
    have hrest : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 0 ∨ S.card = 4),
        (Polynomial.C ((diagShift4 x₃ F).coeff (sqExp4 S)) * ∏ m ∈ S, qm m).coeff 3 = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [Polynomial.coeff_C_mul]
      rcases (Finset.mem_filter.mp hS).2 with h0 | h4
      · rw [Finset.card_eq_zero.mp h0, coeff_diagShift4_empty, hdiag x₃, zero_mul]
      · rw [hprod_coeff_lt S 3 (by omega), mul_zero]
    rw [hrest, add_zero]
    congr 1; congr 1
    · rw [hcard1_eq]
      simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
        Fin.sum_univ_four, Polynomial.coeff_C_mul, Finset.prod_singleton,
        (hqm_coeff _).2.2.2, coeff_diagShift4_singleton hMA x₃, show ({0} : Finset (Fin 4)) ≠ {1} by decide,
        show ({0} : Finset (Fin 4)) ≠ {2} by decide, show ({0} : Finset (Fin 4)) ≠ {3} by decide,
        show ({1} : Finset (Fin 4)) ≠ {2} by decide, show ({1} : Finset (Fin 4)) ≠ {3} by decide,
        show ({2} : Finset (Fin 4)) ≠ {3} by decide, or_self, not_false_eq_true]
      ring
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Polynomial.coeff_C_mul]; congr 1
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hS).2
      rw [Finset.prod_pair hab, hpair_c3, Finset.sum_pair hab]
      have hea : ({a, b} : Finset (Fin 4)).erase a = {b} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hxa, h⟩ ↦ h.resolve_left hxa, fun hxb ↦ ⟨hxb ▸ hab.symm, Or.inr hxb⟩⟩
      have heb : ({a, b} : Finset (Fin 4)).erase b = {a} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hxb, h⟩ ↦ h.resolve_right hxb, fun hxa ↦ ⟨hxa ▸ hab, Or.inl hxa⟩⟩
      rw [hea, heb, Finset.prod_singleton, Finset.prod_singleton]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [Polynomial.coeff_C_mul, htriple_c3 S (Finset.mem_filter.mp hS).2]

/-- For any multiaffine diagonal-vanishing `F`, `∑ m, diagTaylor1Vec t F m = 0`. -/
theorem sum_diagTaylor1Vec_eq_zero [Infinite K] {F : MvPolynomial (Fin 4) K}
    (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0) (t : K) :
    ∑ m : Fin 4, diagTaylor1Vec t F m = 0 := by
  have hpoly : diagPoly4 F = 0 := by
    apply Polynomial.funext; intro s; rw [eval_diagPoly4, hdiag s, Polynomial.eval_zero]
  have hd := congrArg (fun p : Polynomial K ↦ p.derivative.eval t) hpoly
  rw [derivative_diagPoly4, Polynomial.derivative_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum] at hd
  simpa only [eval_diagPoly4, diagTaylor1Vec] using hd

private lemma finset_card2_fin4 :
    Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2) =
      {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by decide

/-- Explicit 6-pair expansion of `quadForm4 x₃ F u`. -/
theorem quadForm4_eq_six_pairs {F : MvPolynomial (Fin 4) K} (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (x₃ : K) (u : Fin 4 → K) :
    quadForm4 x₃ F u =
      eval (fun _ ↦ x₃) (pderiv 0 (pderiv 1 F)) * (u 0 * u 1) +
      eval (fun _ ↦ x₃) (pderiv 0 (pderiv 2 F)) * (u 0 * u 2) +
      eval (fun _ ↦ x₃) (pderiv 0 (pderiv 3 F)) * (u 0 * u 3) +
      eval (fun _ ↦ x₃) (pderiv 1 (pderiv 2 F)) * (u 1 * u 2) +
      eval (fun _ ↦ x₃) (pderiv 1 (pderiv 3 F)) * (u 1 * u 3) +
      eval (fun _ ↦ x₃) (pderiv 2 (pderiv 3 F)) * (u 2 * u 3) := by
  rw [quadForm4, finset_card2_fin4]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    show ({0, 1} : Finset (Fin 4)) ≠ {0, 2} by decide, show ({0, 1} : Finset (Fin 4)) ≠ {0, 3} by decide,
    show ({0, 1} : Finset (Fin 4)) ≠ {1, 2} by decide, show ({0, 1} : Finset (Fin 4)) ≠ {1, 3} by decide,
    show ({0, 1} : Finset (Fin 4)) ≠ {2, 3} by decide, show ({0, 2} : Finset (Fin 4)) ≠ {0, 3} by decide,
    show ({0, 2} : Finset (Fin 4)) ≠ {1, 2} by decide, show ({0, 2} : Finset (Fin 4)) ≠ {1, 3} by decide,
    show ({0, 2} : Finset (Fin 4)) ≠ {2, 3} by decide, show ({0, 3} : Finset (Fin 4)) ≠ {1, 2} by decide,
    show ({0, 3} : Finset (Fin 4)) ≠ {1, 3} by decide, show ({0, 3} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({1, 2} : Finset (Fin 4)) ≠ {1, 3} by decide, show ({1, 2} : Finset (Fin 4)) ≠ {2, 3} by decide,
    show ({1, 3} : Finset (Fin 4)) ≠ {2, 3} by decide, or_self, not_false_eq_true]
  rw [coeff_diagShift4_pair hMA x₃ (show (0 : Fin 4) ≠ 1 by decide),
      coeff_diagShift4_pair hMA x₃ (show (0 : Fin 4) ≠ 2 by decide),
      coeff_diagShift4_pair hMA x₃ (show (0 : Fin 4) ≠ 3 by decide),
      coeff_diagShift4_pair hMA x₃ (show (1 : Fin 4) ≠ 2 by decide),
      coeff_diagShift4_pair hMA x₃ (show (1 : Fin 4) ≠ 3 by decide),
      coeff_diagShift4_pair hMA x₃ (show (2 : Fin 4) ≠ 3 by decide),
      Finset.prod_pair (show (0 : Fin 4) ≠ 1 by decide),
      Finset.prod_pair (show (0 : Fin 4) ≠ 2 by decide),
      Finset.prod_pair (show (0 : Fin 4) ≠ 3 by decide),
      Finset.prod_pair (show (1 : Fin 4) ≠ 2 by decide),
      Finset.prod_pair (show (1 : Fin 4) ≠ 3 by decide),
      Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide)]
  ring

/-- Exact shift formula for `quadForm4`: `Q_F(u + c) = Q_F(u) + c * ∑ p, (diagPoly4 (pderiv p F))'.eval x₃ * u p`
for every multiaffine diagonal-vanishing `F` over a characteristic-zero field! -/
theorem quadForm4_add_const_eq [CharZero K] {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0)
    (x₃ : K) (u : Fin 4 → K) (c : K) :
    quadForm4 x₃ F (fun m ↦ u m + c) =
      quadForm4 x₃ F u + c * ∑ p : Fin 4, (diagPoly4 (pderiv p F)).derivative.eval x₃ * u p := by
  have hsum0 : ∑ p : Fin 4, (diagPoly4 (pderiv p F)).derivative.eval x₃ = 0 := by
    have hp0 : ∑ p : Fin 4, diagPoly4 (pderiv p F) = 0 := by
      apply Polynomial.funext; intro t
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero]
      simpa only [eval_diagPoly4, diagTaylor1Vec] using sum_diagTaylor1Vec_eq_zero hdiag t
    have hd := congrArg (fun p : Polynomial K ↦ p.derivative.eval x₃) hp0
    rw [map_sum, Polynomial.derivative_zero, Polynomial.eval_zero, Polynomial.eval_finsetSum] at hd
    exact hd
  have hd0 := eval_derivative_diagTaylor1 hMA 0 x₃
  have hd1 := eval_derivative_diagTaylor1 hMA 1 x₃
  have hd2 := eval_derivative_diagTaylor1 hMA 2 x₃
  have hd3 := eval_derivative_diagTaylor1 hMA 3 x₃
  have he0 : (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have he3 : (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  rw [he0] at hd0; rw [he1] at hd1; rw [he2] at hd2; rw [he3] at hd3
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
    or_self, not_false_eq_true] at hd0 hd1 hd2 hd3
  rw [pderiv_comm_4 1 0, pderiv_comm_4 2 0, pderiv_comm_4 3 0] at hd0
  rw [pderiv_comm_4 2 1, pderiv_comm_4 3 1] at hd1
  rw [pderiv_comm_4 3 2] at hd2
  rw [Fin.sum_univ_four] at hsum0 ⊢
  rw [hd0, hd1, hd2, hd3] at hsum0 ⊢
  rw [quadForm4_eq_six_pairs hMA, quadForm4_eq_six_pairs hMA]
  have htwo : (2 : K) * (eval (fun _ ↦ x₃) (pderiv 0 (pderiv 1 F)) + eval (fun _ ↦ x₃) (pderiv 0 (pderiv 2 F)) +
      eval (fun _ ↦ x₃) (pderiv 0 (pderiv 3 F)) + eval (fun _ ↦ x₃) (pderiv 1 (pderiv 2 F)) +
      eval (fun _ ↦ x₃) (pderiv 1 (pderiv 3 F)) + eval (fun _ ↦ x₃) (pderiv 2 (pderiv 3 F))) = 0 := by
    linear_combination hsum0
  have h0sum := (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  linear_combination c ^ 2 * h0sum

/-- On `ker(L_A)` under Stratum-2 `(1,1)`-proportionality (`d1_A(t) ∥ d1_B(t)` and `d1_B(x₃) = 0`),
`quadForm4 x₃ F_B` IS translation invariant (`Q_B(u + c) = Q_B(u)`)! -/
theorem quadForm4_add_const_on_ker [CharZero K] {F_A F_B : MvPolynomial (Fin 4) K}
    (hMA_B : ∀ m : Fin 4, F_B.degreeOf m ≤ 1) (hdiagB : ∀ t : K, eval (fun _ ↦ t) F_B = 0)
    (x₃ : K) (hAne : ∃ m₀ : Fin 4, diagTaylor1Vec x₃ F_A m₀ ≠ 0)
    (hB0 : ∀ m : Fin 4, diagTaylor1Vec x₃ F_B m = 0)
    (hprop1 : ∀ (t : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec t F_A m₁ * diagTaylor1Vec t F_B m₂ =
      diagTaylor1Vec t F_A m₂ * diagTaylor1Vec t F_B m₁)
    {u : Fin 4 → K} (hu : linForm4 x₃ F_A u = 0) (c : K) :
    quadForm4 x₃ F_B (fun m ↦ u m + c) = quadForm4 x₃ F_B u := by
  rw [quadForm4_add_const_eq hMA_B hdiagB x₃ u c]
  obtain ⟨m₀, hm₀⟩ := hAne
  have hder (p : Fin 4) :
      diagTaylor1Vec x₃ F_A m₀ * (diagPoly4 (pderiv p F_B)).derivative.eval x₃ =
      diagTaylor1Vec x₃ F_A p * (diagPoly4 (pderiv m₀ F_B)).derivative.eval x₃ := by
    have hpeq : diagPoly4 (pderiv m₀ F_A) * diagPoly4 (pderiv p F_B) =
        diagPoly4 (pderiv p F_A) * diagPoly4 (pderiv m₀ F_B) := by
      apply Polynomial.funext; intro t
      simp only [Polynomial.eval_mul, eval_diagPoly4]
      exact hprop1 t m₀ p
    have hd := congrArg (fun g : Polynomial K ↦ g.derivative.eval x₃) hpeq
    have hBp : eval (fun _ ↦ x₃) (pderiv p F_B) = 0 := hB0 p
    have hBm : eval (fun _ ↦ x₃) (pderiv m₀ F_B) = 0 := hB0 m₀
    simp only [Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, eval_diagPoly4,
      hBp, hBm, mul_zero, zero_add] at hd
    exact hd
  have hsum : ∑ p : Fin 4, (diagPoly4 (pderiv p F_B)).derivative.eval x₃ * u p = 0 := by
    have hmul : diagTaylor1Vec x₃ F_A m₀ *
        (∑ p : Fin 4, (diagPoly4 (pderiv p F_B)).derivative.eval x₃ * u p) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ p : Fin 4, diagTaylor1Vec x₃ F_A m₀ * ((diagPoly4 (pderiv p F_B)).derivative.eval x₃ * u p)
          = ∑ p : Fin 4, (diagPoly4 (pderiv m₀ F_B)).derivative.eval x₃ * (diagTaylor1Vec x₃ F_A p * u p) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            linear_combination u p * hder p
        _ = (diagPoly4 (pderiv m₀ F_B)).derivative.eval x₃ * linForm4 x₃ F_A u := by
            rw [← Finset.mul_sum, linForm4]
        _ = 0 := by rw [hu, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left hm₀
  rw [hsum, mul_zero, add_zero]

end TaylorExpand

/-! ## Section 2: `Edge5` Linear Algebra (`M_5` Cramer Solvers) -/

section M5LinearAlgebra

variable {K : Type*} [Field K]

/-- Canonical `Fin 10 ≃ Edge5` enumeration matching `(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)`. -/
def edgeOfFin10 : Fin 10 → Edge5
  | 0 => ⟨(0, 1), by decide⟩
  | 1 => ⟨(0, 2), by decide⟩
  | 2 => ⟨(0, 3), by decide⟩
  | 3 => ⟨(0, 4), by decide⟩
  | 4 => ⟨(1, 2), by decide⟩
  | 5 => ⟨(1, 3), by decide⟩
  | 6 => ⟨(1, 4), by decide⟩
  | 7 => ⟨(2, 3), by decide⟩
  | 8 => ⟨(2, 4), by decide⟩
  | 9 => ⟨(3, 4), by decide⟩

def fin10OfEdge (e : Edge5) : Fin 10 :=
  match e.1 with
  | (0, 1) => 0 | (0, 2) => 1 | (0, 3) => 2 | (0, 4) => 3
  | (1, 2) => 4 | (1, 3) => 5 | (1, 4) => 6
  | (2, 3) => 7 | (2, 4) => 8 | (3, 4) => 9
  | _ => 0

theorem edgeOfFin10_fin10OfEdge (e : Edge5) : edgeOfFin10 (fin10OfEdge e) = e := by
  rcases e with ⟨⟨a, b⟩, h⟩; revert a b h; decide

theorem fin10OfEdge_edgeOfFin10 (k : Fin 10) : fin10OfEdge (edgeOfFin10 k) = k := by
  revert k; decide

/-- The `5 × 10` matrix `M_5(a)` sending `w : Fin 10 → K` to `j ↦ ∑ m, a m * w (edge5Of j m)`. -/
def m5Mat (a : Fin 4 → K) : Matrix (Fin 5) (Fin 10) K :=
  Matrix.of fun j k ↦ ∑ m : Fin 4, if fin10OfEdge (edge5Of j m) = k then a m else 0

/-- Linear map `m5Lin a w j = ∑ m, a m * w (edge5Of j m)`. -/
def m5Lin (a : Fin 4 → K) (w : Edge5 → K) (j : Fin 5) : K :=
  ∑ m : Fin 4, a m * w (edge5Of j m)

theorem m5Mat_mulVec (a : Fin 4 → K) (x : Fin 10 → K) (j : Fin 5) :
    (m5Mat a *ᵥ x) j = m5Lin a (fun e ↦ x (fin10OfEdge e)) j := by
  simp only [Matrix.mulVec, dotProduct, m5Mat, Matrix.of_apply, m5Lin, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single (fin10OfEdge (edge5Of j m))]
  · simp
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Universal Cramer solver: any `m × n` matrix with a nonsingular `m × m` column submatrix
is surjective onto `Fin m → K`! -/
theorem exists_mulVec_of_submatrix_det_ne_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) K)
    (cols : Fin m → Fin n) (hinj : Function.Injective cols)
    (hdet : (M.submatrix id cols).det ≠ 0) (b : Fin m → K) :
    ∃ x : Fin n → K, M *ᵥ x = b := by
  have _ := hinj
  classical
  let A : Matrix (Fin m) (Fin m) K := M.submatrix id cols
  let y : Fin m → K := A.det⁻¹ • A.cramer b
  let x : Fin n → K := fun k ↦ ∑ r : Fin m, if cols r = k then y r else 0
  refine ⟨x, ?_⟩
  have hAy : A *ᵥ y = b := by
    dsimp only [y]
    rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  funext i
  have hrow : (M *ᵥ x) i = (A *ᵥ y) i := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, id_eq, x, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_eq_single (cols r)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrow, hAy]

/-- Explicit `5 × 5` determinant evaluation helper for `m5Mat a`. -/
private lemma det5_m5Mat (a : Fin 4 → K) (c0 c1 c2 c3 c4 : Fin 10) :
    ((m5Mat a).submatrix id ![c0, c1, c2, c3, c4]).det =
      let M := (m5Mat a).submatrix id ![c0, c1, c2, c3, c4]
      ∑ i : Fin 5, (-1 : K) ^ (i : ℕ) * M 0 i * (M.submatrix Fin.succ i.succAbove).det := by
  exact Matrix.det_succ_row_zero _

/-- Helper: compute `4 × 4` determinant by expanding all 4 rows cleanly. -/
private lemma det4_expand (A : Matrix (Fin 4) (Fin 4) K) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
               A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
               A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs0 : (0 : Fin 4).succ = 1 := rfl
  have hs1 : (1 : Fin 4).succ = 2 := rfl
  have hs2 : (2 : Fin 4).succ = 3 := rfl
  have ha0 : ∀ k : Fin 3, (0 : Fin 4).succAbove k = ![1, 2, 3] k := by decide
  have ha1 : ∀ k : Fin 3, (1 : Fin 4).succAbove k = ![0, 2, 3] k := by decide
  have ha2 : ∀ k : Fin 3, (2 : Fin 4).succAbove k = ![0, 1, 3] k := by decide
  have ha3 : ∀ k : Fin 3, (3 : Fin 4).succAbove k = ![0, 1, 2] k := by decide
  simp only [ha0, ha1, ha2, ha3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num; ring

private lemma det5_expand (A : Matrix (Fin 5) (Fin 5) K) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (0 : Fin 5).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 5).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 5).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 5).succAbove).det +
      A 0 4 * (A.submatrix Fin.succ (4 : Fin 5).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  norm_num; ring

/-- Predicate for the 4 rank-4 degenerate cases of `a : Fin 4 → K` (`∑ a_m = 0`). -/
def IsRank4Vec (a : Fin 4 → K) : Prop :=
  (a 2 = 0 ∧ a 3 = 0) ∨
  (a 0 = 0 ∧ a 3 = 0) ∨
  (a 0 = 0 ∧ a 1 = 0) ∨
  (a 0 + a 1 = 0 ∧ a 1 + a 2 = 0 ∧ a 2 + a 3 = 0)

/-- **Full-Rank Surjectivity of `m5Lin`**: for ANY `a ≠ 0` with `∑ m, a m = 0` outside the
4 rank-4 cases (`(0,1)`, `(1,2)`, `(2,3)`, alternating `(1,-1,1,-1)`), `m5Lin a` is SURJECTIVE onto `Fin 5 → K`! -/
theorem m5Lin_surjective_of_not_rank4 {a : Fin 4 → K}
    (hsum : a 0 + a 1 + a 2 + a 3 = 0) (hne : ∃ m : Fin 4, a m ≠ 0)
    (hnot4 : ¬ IsRank4Vec a) :
    ∀ s : Fin 5 → K, ∃ w : Edge5 → K, m5Lin a w = s := by
  have _ := hne
  have hsol (cols : Fin 5 → Fin 10) (hinj : Function.Injective cols)
      (hdet : ((m5Mat a).submatrix id cols).det ≠ 0) (s : Fin 5 → K) :
      ∃ w : Edge5 → K, m5Lin a w = s := by
    obtain ⟨x, hx⟩ := exists_mulVec_of_submatrix_det_ne_zero (m5Mat a) cols hinj hdet s
    refine ⟨fun e ↦ x (fin10OfEdge e), funext fun j ↦ ?_⟩
    rw [← m5Mat_mulVec, hx]
  have h3 : a 3 = -(a 0 + a 1 + a 2) := by linear_combination hsum
  -- Compute the 7 covering `5 × 5` determinants!
  have hd1 : ((m5Mat a).submatrix id ![0, 1, 2, 3, 4]).det = -(a 0) ^ 3 * a 1 * (a 0 + a 1) := by
    rw [det5_expand]; simp only [det4_expand, Matrix.submatrix_apply, id_eq, m5Mat, Matrix.of_apply,
      Fin.sum_univ_four]; simp [edge5Of, fin10OfEdge, h3]; ring
  have hd2 : ((m5Mat a).submatrix id ![0, 1, 2, 3, 5]).det = -(a 0) ^ 3 * a 2 * (a 0 + a 1) := by
    rw [det5_expand]; simp only [det4_expand, Matrix.submatrix_apply, id_eq, m5Mat, Matrix.of_apply,
      Fin.sum_univ_four]; simp [edge5Of, fin10OfEdge, h3]; ring
  have hd3 : ((m5Mat a).submatrix id ![0, 1, 2, 3, 6]).det = -(a 0) ^ 3 * a 3 * (a 0 + a 1) := by
    rw [det5_expand]; simp only [det4_expand, Matrix.submatrix_apply, id_eq, m5Mat, Matrix.of_apply,
      Fin.sum_univ_four]; simp [edge5Of, fin10OfEdge, h3]; ring
  have hd4 : ((m5Mat a).submatrix id ![0, 1, 2, 3, 7]).det = -(a 0) ^ 3 * a 2 * (a 1 + a 2) := by
    rw [det5_expand]; simp only [det4_expand, Matrix.submatrix_apply, id_eq, m5Mat, Matrix.of_apply,
      Fin.sum_univ_four]; simp [edge5Of, fin10OfEdge, h3]; ring
  have hd5 : ((m5Mat a).submatrix id ![0, 1, 2, 3, 8]).det = -(a 0) ^ 3 * a 3 * (a 1 + a 2) := by
    rw [det5_expand]; simp only [det4_expand, Matrix.submatrix_apply, id_eq, m5Mat, Matrix.of_apply,
      Fin.sum_univ_four]; simp [edge5Of, fin10OfEdge, h3]; ring
  have hd6 : ((m5Mat a).submatrix id ![1, 4, 5, 6, 7]).det = (a 1) ^ 3 * a 2 * (a 1 + a 2) := by
    rw [det5_expand]; simp only [det4_expand, Matrix.submatrix_apply, id_eq, m5Mat, Matrix.of_apply,
      Fin.sum_univ_four]; simp [edge5Of, fin10OfEdge, h3]; ring
  have hd7 : ((m5Mat a).submatrix id ![1, 4, 6, 8, 9]).det = (a 1) ^ 2 * (a 1 + a 2) * (a 3) ^ 2 := by
    rw [det5_expand]; simp only [det4_expand, Matrix.submatrix_apply, id_eq, m5Mat, Matrix.of_apply,
      Fin.sum_univ_four]; simp [edge5Of, fin10OfEdge, h3]; ring
  by_cases ha0 : a 0 ≠ 0
  · by_cases h01 : a 0 + a 1 ≠ 0
    · by_cases ha1 : a 1 ≠ 0
      · exact hsol ![0, 1, 2, 3, 4] (by intro x y h; revert x y h; decide) (by rw [hd1]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ha0)) ha1) h01)
      · by_cases ha2 : a 2 ≠ 0
        · exact hsol ![0, 1, 2, 3, 5] (by intro x y h; revert x y h; decide) (by rw [hd2]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ha0)) ha2) h01)
        · push Not at ha1 ha2
          have ha3 : a 3 ≠ 0 := fun h ↦ ha0 (by linear_combination hsum - ha1 - ha2 - h)
          exact hsol ![0, 1, 2, 3, 6] (by intro x y h; revert x y h; decide) (by rw [hd3]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ha0)) ha3) h01)
    · push Not at h01
      by_cases h12 : a 1 + a 2 ≠ 0
      · by_cases ha2 : a 2 ≠ 0
        · exact hsol ![0, 1, 2, 3, 7] (by intro x y h; revert x y h; decide) (by rw [hd4]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 ha0)) ha2) h12)
        · push Not at ha2
          have ha3 : a 3 = 0 := by linear_combination hsum - h01 - ha2
          exact absurd (Or.inl ⟨ha2, ha3⟩) hnot4
      · push Not at h12
        have h23 : a 2 + a 3 = 0 := by linear_combination hsum - h01
        exact absurd (Or.inr (Or.inr (Or.inr ⟨h01, h12, h23⟩))) hnot4
  · push Not at ha0
    by_cases ha1 : a 1 = 0
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨ha0, ha1⟩))) hnot4
    · by_cases ha3 : a 3 = 0
      · exact absurd (Or.inr (Or.inl ⟨ha0, ha3⟩)) hnot4
      · have h12 : a 1 + a 2 ≠ 0 := fun h ↦ ha3 (by linear_combination hsum - ha0 - h)
        by_cases ha2 : a 2 ≠ 0
        · exact hsol ![1, 4, 5, 6, 7] (by intro x y h; revert x y h; decide) (by rw [hd6]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ha1) ha2) h12)
        · exact hsol ![1, 4, 6, 8, 9] (by intro x y h; revert x y h; decide) (by rw [hd7]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha1) h12) (pow_ne_zero 2 ha3))

/-- Explicit rank-4 solver for `(0, 1)` (`a 2 = 0, a 3 = 0, a 0 ≠ 0, a 1 = -a 0`):
solvable whenever `s 0 - s 1 + s 2 = 0`! -/
theorem m5Lin_solve_adj01 {a : Fin 4 → K} (h0 : a 0 ≠ 0) (h1 : a 1 = -a 0)
    (h2 : a 2 = 0) (h3 : a 3 = 0) {s : Fin 5 → K} (hrel : s 0 - s 1 + s 2 = 0) :
    ∃ w : Edge5 → K, m5Lin a w = s := by
  let x : Fin 10 → K := ![0, -s 0 / a 0, s 3 / a 0, s 4 / a 0, -s 1 / a 0, 0, 0, 0, 0, 0]
  refine ⟨fun e ↦ x (fin10OfEdge e), funext fun j ↦ ?_⟩
  fin_cases j <;>
    simp [m5Lin, Fin.sum_univ_four, edge5Of, fin10OfEdge, x, h1, h2, h3] <;>
    field_simp [h0] ; first | (ring; done) | linear_combination -hrel

/-- Explicit rank-4 solver for `(1, 2)` (`a 0 = 0, a 3 = 0, a 1 ≠ 0, a 2 = -a 1`):
solvable whenever `s 1 - s 2 + s 3 = 0`! -/
theorem m5Lin_solve_adj12 {a : Fin 4 → K} (h0 : a 0 = 0) (h1 : a 1 ≠ 0)
    (h2 : a 2 = -a 1) (h3 : a 3 = 0) {s : Fin 5 → K} (hrel : s 1 - s 2 + s 3 = 0) :
    ∃ w : Edge5 → K, m5Lin a w = s := by
  let x : Fin 10 → K := ![0, s 0 / a 1, 0, 0, 0, -s 1 / a 1, s 4 / a 1, -s 2 / a 1, 0, 0]
  refine ⟨fun e ↦ x (fin10OfEdge e), funext fun j ↦ ?_⟩
  fin_cases j <;>
    simp [m5Lin, Fin.sum_univ_four, edge5Of, fin10OfEdge, x, h0, h2, h3] <;>
    field_simp [h1] ; first | (ring; done) | linear_combination -hrel

/-- Explicit rank-4 solver for `(2, 3)` (`a 0 = 0, a 1 = 0, a 2 ≠ 0, a 3 = -a 2`):
solvable whenever `s 2 - s 3 + s 4 = 0`! -/
theorem m5Lin_solve_adj23 {a : Fin 4 → K} (h0 : a 0 = 0) (h1 : a 1 = 0)
    (h2 : a 2 ≠ 0) (h3 : a 3 = -a 2) {s : Fin 5 → K} (hrel : s 2 - s 3 + s 4 = 0) :
    ∃ w : Edge5 → K, m5Lin a w = s := by
  let x : Fin 10 → K := ![0, 0, s 0 / a 2, 0, 0, s 1 / a 2, 0, 0, -s 2 / a 2, -s 3 / a 2]
  refine ⟨fun e ↦ x (fin10OfEdge e), funext fun j ↦ ?_⟩
  fin_cases j <;>
    simp [m5Lin, Fin.sum_univ_four, edge5Of, fin10OfEdge, x, h0, h1, h3] <;>
    field_simp [h2] ; first | (ring; done) | linear_combination -hrel

/-- Explicit rank-4 solver for alternating `(1, -1, 1, -1)` (`a 0 ≠ 0, a 1 = -a 0, a 2 = a 0, a 3 = -a 0`):
solvable whenever `s 0 - s 1 + s 2 - s 3 + s 4 = 0`! -/
theorem m5Lin_solve_alt {a : Fin 4 → K} (h0 : a 0 ≠ 0) (h1 : a 1 = -a 0)
    (h2 : a 2 = a 0) (h3 : a 3 = -a 0) {s : Fin 5 → K} (hrel : s 0 - s 1 + s 2 - s 3 + s 4 = 0) :
    ∃ w : Edge5 → K, m5Lin a w = s := by
  let x : Fin 10 → K := ![s 1 / a 0, s 2 / a 0, s 3 / a 0, s 4 / a 0, 0, 0, 0, 0, 0, 0]
  refine ⟨fun e ↦ x (fin10OfEdge e), funext fun j ↦ ?_⟩
  fin_cases j <;>
    simp [m5Lin, Fin.sum_univ_four, edge5Of, fin10OfEdge, x, h1, h2, h3] <;>
    field_simp [h0] ; first | (ring; done) | linear_combination -hrel

end M5LinearAlgebra

/-! ## Section 3: Two-Zero-Slot Proportionality `(0, 1)` & `(3, 4)` -/

section TwoZeroSlot01

variable {K : Type*} [Field K]

/-- **Bulletproof Two-Zero-Slot Proportionality (`j₀ = 0` & `j₀' = 1`)**:
For ANY two multiaffine diagonal-vanishing `A, B : MvPolynomial (Fin 4) K`, if the cross-equation
holds on BOTH `{z 0 = 0}` and `{z 1 = 0}`, then `B ∥ A` unconditionally! -/
theorem proportional_of_two_zero_slot_01 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) A = 0) (hdiagB : ∀ t : K, eval (fun _ ↦ t) B = 0)
    (hc0 : ∀ z : Fin 5 → K, z 0 = 0 → (∀ j ≠ 0, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((0 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((0 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A)
    (hc1 : ∀ z : Fin 5 → K, z 1 = 0 → (∀ j ≠ 1, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((1 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((1 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  by_cases h0 : (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y A ≠ 0) ∨ (∃ y : Fin 4 → K, y 0 = 0 ∧ eval y B ≠ 0)
  · exact proportional_of_zero_slot0 hc0 h0
  · push Not at h0
    obtain ⟨hA0, hB0⟩ := h0
    by_cases h1 : (∃ y : Fin 4 → K, y 1 = 0 ∧ eval y A ≠ 0) ∨ (∃ y : Fin 4 → K, y 1 = 0 ∧ eval y B ≠ 0)
    · -- Factor out `X 0`: `A = X 0 * A'`, `B = X 0 * B'` (`A', B' : MvPolynomial (Fin 3) K`)!
      have hfac (F : MvPolynomial (Fin 4) K) (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
          (hF0 : ∀ y : Fin 4 → K, y 0 = 0 → eval y F = 0) :
          F = X 0 * pderiv 0 F ∧ (pderiv 0 F).degreeOf 0 = 0 := by
        have hdeg0 : (pderiv (0 : Fin 4) F).degreeOf 0 = 0 := by
          rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
          have hmF : d + Finsupp.single 0 1 ∈ F.support := by
            rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
          have hle := (monomial_le_degreeOf 0 hmF).trans (hMA 0); simp at hle; omega
        refine ⟨?_, hdeg0⟩
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun y _ ↦ ?_)
        have hu := eval_update_of_degreeOf_le_one (hMA 0) y (y 0)
        rw [Function.update_eq_self, hF0 (Function.update y 0 0) (Function.update_self 0 0 y),
          add_zero] at hu
        simp only [map_sub, map_mul, eval_X]; linear_combination hu
      obtain ⟨hA_fac, hA'_deg0⟩ := hfac A hMA_A hA0
      obtain ⟨hB_fac, hB'_deg0⟩ := hfac B hMA_B hB0
      let A' : MvPolynomial (Fin 3) K := aeval (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (pderiv 0 A)
      let B' : MvPolynomial (Fin 3) K := aeval (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (pderiv 0 B)
      have hA'_eval (y : Fin 4 → K) : eval y A = y 0 * eval ![y 1, y 2, y 3] A' := by
        rw [hA_fac, map_mul, eval_X]; congr 1
        rw [show A' = aeval (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (pderiv 0 A) from rfl,
          eval_aeval_eq]
        have hu := eval_update_of_degreeOf_le_one (hA'_deg0.le.trans (Nat.zero_le 1)) y (y 0)
        have hpd0 : pderiv (0 : Fin 4) (pderiv 0 A) = 0 :=
          pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; push Not; exact hA'_deg0)
        rw [Function.update_eq_self, hpd0, map_zero, mul_zero, zero_add] at hu
        rw [hu]; congr 2; funext m; fin_cases m <;> simp
      have hB'_eval (y : Fin 4 → K) : eval y B = y 0 * eval ![y 1, y 2, y 3] B' := by
        rw [hB_fac, map_mul, eval_X]; congr 1
        rw [show B' = aeval (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (pderiv 0 B) from rfl,
          eval_aeval_eq]
        have hu := eval_update_of_degreeOf_le_one (hB'_deg0.le.trans (Nat.zero_le 1)) y (y 0)
        have hpd0 : pderiv (0 : Fin 4) (pderiv 0 B) = 0 :=
          pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; push Not; exact hB'_deg0)
        rw [Function.update_eq_self, hpd0, map_zero, mul_zero, zero_add] at hu
        rw [hu]; congr 2; funext m; fin_cases m <;> simp
      -- From `hc1` at `z = ![1, 0, a, b, c]` on faces `i = 2, 3, 4`, cancel `1 * 1`:
      have hstep1 (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
          (eval ![0, b, c] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![0, b, c] A') ∧
          (eval ![0, a, c] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![0, a, c] A') ∧
          (eval ![0, a, b] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![0, a, b] A') := by
        let z : Fin 5 → K := ![1, 0, a, b, c]
        have hz1 : z 1 = 0 := rfl
        have hznz : ∀ j ≠ 1, z j ≠ 0 := fun j hj ↦ by
          fin_cases j
          · exact one_ne_zero
          · exact absurd rfl hj
          · exact ha
          · exact hb
          · exact hc
        have h2' := hc1 z hz1 hznz 2
        have h3' := hc1 z hz1 hznz 3
        have h4' := hc1 z hz1 hznz 4
        simp only [hA'_eval, hB'_eval] at h2' h3' h4'
        refine ⟨by simpa [z] using h2', by simpa [z] using h3', by simpa [z] using h4'⟩
      -- Lift the 3 identities to all `(a, b, c) ∈ K³`:
      have hl123 (a b c : K) :
          (eval ![0, b, c] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![0, b, c] A') ∧
          (eval ![0, a, c] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![0, a, c] A') ∧
          (eval ![0, a, b] B' * eval ![a, b, c] A' = eval ![a, b, c] B' * eval ![0, a, b] A') := by
        have hl (s : Fin 3 → MvPolynomial (Fin 3) K)
            (hs : ∀ a b c : K, a ≠ 0 → b ≠ 0 → c ≠ 0 →
              eval ![a, b, c] (aeval s B' * A' - B' * aeval s A') = 0) :
            eval ![a, b, c] (aeval s B' * A' - B' * aeval s A') = 0 := by
          have h0 : aeval s B' * A' - B' * aeval s A' = 0 := by
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (g := ∏ m : Fin 3, X m) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ X_ne_zero m) fun w hw ↦ ?_
            simp only [map_prod, eval_X, Finset.prod_ne_zero_iff] at hw
            have hw_eq : ![w 0, w 1, w 2] = w := by funext m; fin_cases m <;> rfl
            rw [← hw_eq]
            exact hs (w 0) (w 1) (w 2) (hw 0 (Finset.mem_univ _)) (hw 1 (Finset.mem_univ _))
              (hw 2 (Finset.mem_univ _))
          rw [h0, map_zero]
        refine ⟨sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, sub_eq_zero.mp ?_⟩
        · have h := hl ![0, X 1, X 2] fun x y z hx hy hz ↦ by
            simp only [map_sub, map_mul, eval_aeval_eq]
            have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![x, y, z] (![0, X 1, X 2] m)) Q =
                eval ![0, y, z] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
            rw [hq B', hq A']; exact sub_eq_zero.mpr (hstep1 x y z hx hy hz).1
          simp only [map_sub, map_mul, eval_aeval_eq] at h
          have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![a, b, c] (![0, X 1, X 2] m)) Q =
              eval ![0, b, c] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
          rwa [hq B', hq A'] at h
        · have h := hl ![0, X 0, X 2] fun x y z hx hy hz ↦ by
            simp only [map_sub, map_mul, eval_aeval_eq]
            have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![x, y, z] (![0, X 0, X 2] m)) Q =
                eval ![0, x, z] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
            rw [hq B', hq A']; exact sub_eq_zero.mpr (hstep1 x y z hx hy hz).2.1
          simp only [map_sub, map_mul, eval_aeval_eq] at h
          have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![a, b, c] (![0, X 0, X 2] m)) Q =
              eval ![0, a, c] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
          rwa [hq B', hq A'] at h
        · have h := hl ![0, X 0, X 1] fun x y z hx hy hz ↦ by
            simp only [map_sub, map_mul, eval_aeval_eq]
            have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![x, y, z] (![0, X 0, X 1] m)) Q =
                eval ![0, x, y] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
            rw [hq B', hq A']; exact sub_eq_zero.mpr (hstep1 x y z hx hy hz).2.2
          simp only [map_sub, map_mul, eval_aeval_eq] at h
          have hq : ∀ Q : MvPolynomial (Fin 3) K, eval (fun m ↦ eval ![a, b, c] (![0, X 0, X 1] m)) Q =
              eval ![0, a, b] Q := fun Q ↦ by congr 2; funext m; fin_cases m <;> simp
          rwa [hq B', hq A'] at h
      -- 3-variable zero-slot proportionality on `A', B'`!
      have hprop3_main (A1 B1 : MvPolynomial (Fin 3) K)
          (h123 : ∀ a b c : K,
            (eval ![0, b, c] B1 * eval ![a, b, c] A1 = eval ![a, b, c] B1 * eval ![0, b, c] A1) ∧
            (eval ![0, a, c] B1 * eval ![a, b, c] A1 = eval ![a, b, c] B1 * eval ![0, a, c] A1) ∧
            (eval ![0, a, b] B1 * eval ![a, b, c] A1 = eval ![a, b, c] B1 * eval ![0, a, b] A1))
          (hA1_0 : ∃ b₀ c₀ : K, eval ![0, b₀, c₀] A1 ≠ 0) :
          ∀ u v : Fin 3 → K, eval u B1 * eval v A1 = eval v B1 * eval u A1 := by
        obtain ⟨b₀, c₀, hne0⟩ := hA1_0
        have hA1_ne : A1 ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
        let A0 : MvPolynomial (Fin 2) K := aeval ![0, X 0, X 1] A1
        let B0 : MvPolynomial (Fin 2) K := aeval ![0, X 0, X 1] B1
        have hA0_ev (x y : K) : eval ![x, y] A0 = eval ![0, x, y] A1 := by
          rw [show A0 = aeval ![0, X 0, X 1] A1 from rfl, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
        have hB0_ev (x y : K) : eval ![x, y] B0 = eval ![0, x, y] B1 := by
          rw [show B0 = aeval ![0, X 0, X 1] B1 from rfl, eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp
        have hA0_ne : A0 ≠ 0 := fun h0 ↦ by
          have hev := congrArg (eval ![b₀, c₀]) h0; rw [map_zero, hA0_ev] at hev; exact hne0 hev
        -- Eliminate `A1, B1` between `.1` and `.2.1` (and `.2.1` and `.2.2`):
        have hc_x (a b c : K) : eval ![b, c] B0 * eval ![a, c] A0 = eval ![a, c] B0 * eval ![b, c] A0 := by
          let D : MvPolynomial (Fin 3) K :=
            rename ![1, 2] B0 * rename ![0, 2] A0 - rename ![0, 2] B0 * rename ![1, 2] A0
          have hD0 : D = 0 := by
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA1_ne fun w hw ↦ ?_
            have e1 := (h123 (w 0) (w 1) (w 2)).1
            have e2 := (h123 (w 0) (w 1) (w 2)).2.1
            have hw_eq : ![w 0, w 1, w 2] = w := by funext m; fin_cases m <;> rfl
            rw [hw_eq] at e1 e2
            have hprod : eval w A1 * (eval ![0, w 1, w 2] B1 * eval ![0, w 0, w 2] A1 -
                eval ![0, w 0, w 2] B1 * eval ![0, w 1, w 2] A1) = 0 := by
              linear_combination eval ![0, w 0, w 2] A1 * e1 - eval ![0, w 1, w 2] A1 * e2
            have hres := (mul_eq_zero.mp hprod).resolve_left hw
            simp only [D, map_sub, map_mul, eval_rename]
            have hf1 : (w ∘ (![1, 2] : Fin 2 → Fin 3)) = ![w 1, w 2] := by funext m; fin_cases m <;> rfl
            have hf2 : (w ∘ (![0, 2] : Fin 2 → Fin 3)) = ![w 0, w 2] := by funext m; fin_cases m <;> rfl
            rw [hf1, hf2, hA0_ev, hA0_ev, hB0_ev, hB0_ev]; exact hres
          have hev := congrArg (eval ![a, b, c]) hD0
          simp only [D, map_sub, map_mul, eval_rename, map_zero] at hev
          have hf1 : ((![a, b, c] : Fin 3 → K) ∘ ![1, 2]) = ![b, c] := by funext m; fin_cases m <;> rfl
          have hf2 : ((![a, b, c] : Fin 3 → K) ∘ ![0, 2]) = ![a, c] := by funext m; fin_cases m <;> rfl
          rw [hf1, hf2] at hev; exact sub_eq_zero.mp hev
        have hc_y (a b c : K) : eval ![a, c] B0 * eval ![a, b] A0 = eval ![a, b] B0 * eval ![a, c] A0 := by
          let D : MvPolynomial (Fin 3) K :=
            rename ![0, 2] B0 * rename ![0, 1] A0 - rename ![0, 1] B0 * rename ![0, 2] A0
          have hD0 : D = 0 := by
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hA1_ne fun w hw ↦ ?_
            have e2 := (h123 (w 0) (w 1) (w 2)).2.1
            have e3 := (h123 (w 0) (w 1) (w 2)).2.2
            have hw_eq : ![w 0, w 1, w 2] = w := by funext m; fin_cases m <;> rfl
            rw [hw_eq] at e2 e3
            have hprod : eval w A1 * (eval ![0, w 0, w 2] B1 * eval ![0, w 0, w 1] A1 -
                eval ![0, w 0, w 1] B1 * eval ![0, w 0, w 2] A1) = 0 := by
              linear_combination eval ![0, w 0, w 1] A1 * e2 - eval ![0, w 0, w 2] A1 * e3
            have hres := (mul_eq_zero.mp hprod).resolve_left hw
            simp only [D, map_sub, map_mul, eval_rename]
            have hf1 : (w ∘ (![0, 2] : Fin 2 → Fin 3)) = ![w 0, w 2] := by funext m; fin_cases m <;> rfl
            have hf2 : (w ∘ (![0, 1] : Fin 2 → Fin 3)) = ![w 0, w 1] := by funext m; fin_cases m <;> rfl
            rw [hf1, hf2, hA0_ev, hA0_ev, hB0_ev, hB0_ev]; exact hres
          have hev := congrArg (eval ![a, b, c]) hD0
          simp only [D, map_sub, map_mul, eval_rename, map_zero] at hev
          have hf1 : ((![a, b, c] : Fin 3 → K) ∘ ![0, 2]) = ![a, c] := by funext m; fin_cases m <;> rfl
          have hf2 : ((![a, b, c] : Fin 3 → K) ∘ ![0, 1]) = ![a, b] := by funext m; fin_cases m <;> rfl
          rw [hf1, hf2] at hev; exact sub_eq_zero.mp hev
        -- Chain `hc_x` and `hc_y` to get `B0 = C c * A0`:
        let c : K := eval ![b₀, c₀] B0 / eval ![b₀, c₀] A0
        have hA0_bc : eval ![b₀, c₀] A0 ≠ 0 := by rw [hA0_ev]; exact hne0
        have hB0_fix (y : K) : eval ![b₀, y] B0 = c * eval ![b₀, y] A0 := by
          have h := hc_y b₀ c₀ y; dsimp only [c]; field_simp [hA0_bc]; linear_combination h
        have hB0_eq : B0 - C c * A0 = 0 := by
          have hguard : (aeval ![C b₀, X 1] A0 : MvPolynomial (Fin 2) K) ≠ 0 := by
            intro h0; have hev := congrArg (eval ![0, c₀]) h0
            simp only [map_zero, eval_aeval_eq] at hev
            have hq : eval (fun m ↦ eval ![0, c₀] (![C b₀, X 1] m)) A0 = eval ![b₀, c₀] A0 := by
              congr 2; funext m; fin_cases m <;> simp
            rw [hq] at hev; exact hA0_bc hev
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hguard fun w hw ↦ ?_
          have hwA : eval ![b₀, w 1] A0 ≠ 0 := by
            rw [eval_aeval_eq] at hw
            have hf : (fun m ↦ eval w (![C b₀, X 1] m)) = ![b₀, w 1] := by funext m; fin_cases m <;> simp
            rwa [hf] at hw
          have h := hc_x b₀ (w 0) (w 1)
          rw [hB0_fix (w 1)] at h
          have hprod : eval ![b₀, w 1] A0 * (eval ![w 0, w 1] B0 - c * eval ![w 0, w 1] A0) = 0 := by
            linear_combination h
          have hres := (mul_eq_zero.mp hprod).resolve_left hwA
          have hw_eq : ![w 0, w 1] = w := by funext m; fin_cases m <;> rfl
          rw [hw_eq] at hres; simpa only [map_sub, map_mul, eval_C] using hres
        have hB0_c : B0 = C c * A0 := sub_eq_zero.mp hB0_eq
        have hB1_eq : B1 - C c * A1 = 0 := by
          have hren_ne : rename (![1, 2] : Fin 2 → Fin 3) A0 ≠ 0 := fun h0 ↦
            hA0_ne (MvPolynomial.rename_injective (![1, 2] : Fin 2 → Fin 3)
              (by intro x y h; revert x y h; decide) (by simpa using h0))
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hren_ne fun w hw ↦ ?_
          have hwA : eval ![0, w 1, w 2] A1 ≠ 0 := by
            rw [eval_rename] at hw
            have hf : (w ∘ (![1, 2] : Fin 2 → Fin 3)) = ![w 1, w 2] := by funext m; fin_cases m <;> rfl
            rw [hf, hA0_ev] at hw; exact hw
          have h := (h123 (w 0) (w 1) (w 2)).1
          have hBw : eval ![0, w 1, w 2] B1 = c * eval ![0, w 1, w 2] A1 := by
            rw [← hB0_ev, ← hA0_ev, hB0_c, map_mul, eval_C]
          rw [hBw] at h
          have hprod : eval ![0, w 1, w 2] A1 * (eval ![w 0, w 1, w 2] B1 - c * eval ![w 0, w 1, w 2] A1) = 0 := by
            linear_combination -h
          have hres := (mul_eq_zero.mp hprod).resolve_left hwA
          have hw_eq : ![w 0, w 1, w 2] = w := by funext m; fin_cases m <;> rfl
          rw [hw_eq] at hres; simpa only [map_sub, map_mul, eval_C] using hres
        have hB1_c : B1 = C c * A1 := sub_eq_zero.mp hB1_eq
        intro u v; rw [hB1_c]; simp only [map_mul, eval_C]; ring
      have hprop3 : ∀ u v : Fin 3 → K, eval u B' * eval v A' = eval v B' * eval u A' := by
        rcases h1 with ⟨y, hy1, hyA⟩ | ⟨y, hy1, hyB⟩
        · refine hprop3_main A' B' hl123 ⟨y 2, y 3, fun h0 ↦ hyA ?_⟩
          rw [hA'_eval y, hy1, h0, mul_zero]
        · intro u v
          have h := hprop3_main B' A' (fun a b c ↦
            ⟨by linear_combination -(hl123 a b c).1, by linear_combination -(hl123 a b c).2.1,
             by linear_combination -(hl123 a b c).2.2⟩) ⟨y 2, y 3, fun h0 ↦ hyB ?_⟩ u v
          · linear_combination -h
          · rw [hB'_eval y, hy1, h0, mul_zero]
      intro y w
      rw [hA'_eval y, hA'_eval w, hB'_eval y, hB'_eval w]
      have h := hprop3 ![y 1, y 2, y 3] ![w 1, w 2, w 3]
      linear_combination y 0 * w 0 * h
    · push Not at h1
      exact proportional_of_two_coord_vanish hMA_A hMA_B hdiagA hdiagB (by decide)
        hA0 hB0 h1.1 h1.2

private theorem succAbove_rev_fin5' (i : Fin 5) (m : Fin 4) :
    (i.rev.succAbove m).rev = i.succAbove m.rev := by
  revert i m; decide

/-- **Bulletproof Two-Zero-Slot Proportionality (`j₀ = 3` & `j₀' = 4`)** (`Fin.rev` mirror of `01`). -/
theorem proportional_of_two_zero_slot_34 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m : Fin 4, A.degreeOf m ≤ 1) (hMA_B : ∀ m : Fin 4, B.degreeOf m ≤ 1)
    (hdiagA : ∀ t : K, eval (fun _ ↦ t) A = 0) (hdiagB : ∀ t : K, eval (fun _ ↦ t) B = 0)
    (hc3 : ∀ z : Fin 5 → K, z 3 = 0 → (∀ j ≠ 3, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((3 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((3 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A)
    (hc4 : ∀ z : Fin 5 → K, z 4 = 0 → (∀ j ≠ 4, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z ((4 : Fin 5).succAbove m)) A =
        eval (fun m ↦ z ((4 : Fin 5).succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  let Ar := rename Fin.rev A
  let Br := rename Fin.rev B
  have hMA_rev (F : MvPolynomial (Fin 4) K) (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (m : Fin 4) :
      (rename Fin.rev F).degreeOf m ≤ 1 := by
    rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
    have hcoeff : (rename Fin.rev F).coeff d ≠ 0 := mem_support_iff.mp hd
    have hpre : F.coeff (Finsupp.mapDomain Fin.rev d) ≠ 0 := by
      rw [← coeff_rename_mapDomain Fin.rev Fin.rev_injective]
      rwa [← Finsupp.mapDomain_comp, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev,
        Finsupp.mapDomain_id]
    have hle := (monomial_le_degreeOf m.rev (mem_support_iff.mpr hpre)).trans (hMA m.rev)
    have hma : Finsupp.mapDomain Fin.rev d m.rev = d m := by
      have h1 := Finsupp.mapDomain_apply_of_injective Fin.rev_injective d m
      simpa using h1
    omega
  have hdiag_rev (F : MvPolynomial (Fin 4) K) (hd : ∀ t : K, eval (fun _ ↦ t) F = 0) (t : K) :
      eval (fun _ ↦ t) (rename Fin.rev F) = 0 := by rw [eval_rename]; exact hd t
  have hrev (j0 : Fin 5)
      (hc : ∀ z : Fin 5 → K, z j0 = 0 → (∀ j ≠ j0, z j ≠ 0) →
        ∀ i : Fin 5,
          eval (fun m ↦ z (i.succAbove m)) B * eval (fun m ↦ z (j0.succAbove m)) A =
          eval (fun m ↦ z (j0.succAbove m)) B * eval (fun m ↦ z (i.succAbove m)) A) :
      ∀ z : Fin 5 → K, z j0.rev = 0 → (∀ j ≠ j0.rev, z j ≠ 0) →
        ∀ i : Fin 5,
          eval (fun m ↦ z (i.succAbove m)) Br * eval (fun m ↦ z (j0.rev.succAbove m)) Ar =
          eval (fun m ↦ z (j0.rev.succAbove m)) Br * eval (fun m ↦ z (i.succAbove m)) Ar := by
    intro z hzr hznz i
    let zr : Fin 5 → K := fun j ↦ z j.rev
    have h := hc zr hzr (fun j hj ↦ hznz j.rev (fun heq ↦ hj (by
      have := congrArg Fin.rev heq; simpa using this))) i.rev
    simp only [Ar, Br, eval_rename]
    have h1 : ∀ f : Fin 5, ((fun m ↦ z (f.succAbove m)) ∘ Fin.rev) = (fun m ↦ zr (f.rev.succAbove m)) :=
      fun f ↦ funext fun m ↦ by dsimp only [Function.comp, zr]; rw [succAbove_rev_fin5']
    rw [h1 i, h1 j0.rev, Fin.rev_rev]; exact h
  have hprop := proportional_of_two_zero_slot_01 (hMA_rev A hMA_A) (hMA_rev B hMA_B)
    (hdiag_rev A hdiagA) (hdiag_rev B hdiagB) (hrev 4 hc4) (hrev 3 hc3)
  have hrr : Fin.rev ∘ Fin.rev = (id : Fin 4 → Fin 4) := funext Fin.rev_rev
  intro y w
  have h := hprop (y ∘ Fin.rev) (w ∘ Fin.rev)
  simpa [Ar, Br, eval_rename, Function.comp_assoc, hrr] using h

end TwoZeroSlot01

end IntegrableSystems.BHCC.GlobalO1LevelProp

