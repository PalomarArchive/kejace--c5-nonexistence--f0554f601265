/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegCascade
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The regularity cascade: invariant multiaffine forms (`World2S2ZSing03RegAlpha`)

Algebra for Theorem M of `docs/conjectures/o1-sing03-close.md`, section 14.3: a homogeneous
multiaffine polynomial that is invariant under a subspace `N` of translations, where the quotient
by `N` has a frame of two or three coordinate directions and enough further coordinate directions in
general position, has degree at most one (characteristic zero).

* `dirDeriv_eq_zero`: translation invariance along the line of `e` gives `∑ e_r ∂_r P = 0`.
* `pderiv_eq_frame2`, `pderiv_eq_frame3`: every `∂_r P` in terms of the frame derivatives.
* `eq_zero_of_frame2`, `eq_zero_of_frame3`: the form is zero if its degree is at least two.
* `prime_linForm`: a nonzero linear form is prime; `linForm_dvd_iff_vanish`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]

/-! ### Linear forms -/

theorem linForm_isHomogeneous (u : σ → K) : (linForm u).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun c _ ↦ by
    have h := (isHomogeneous_C σ (u c)).mul (isHomogeneous_X K c)
    rwa [zero_add] at h

theorem linForm_ne_zero [DecidableEq σ] {u : σ → K} {k₀ : σ} (hk : u k₀ ≠ 0) : linForm u ≠ 0 := by
  intro h0
  have h := congrArg (eval (Pi.single k₀ (1 : K))) h0
  rw [eval_linForm, map_zero] at h
  simp [Pi.single_apply] at h
  exact hk h

theorem linForm_not_isUnit (u : σ → K) : ¬ IsUnit (linForm u) := by
  intro hu
  obtain ⟨W, hW⟩ := hu.exists_right_inv
  have hev := congrArg (eval (0 : σ → K)) hW
  rw [map_mul, eval_zero_linForm, zero_mul, map_one] at hev
  exact zero_ne_one hev

section Infinite

variable [Infinite K] [DecidableEq σ]

theorem shift_linForm (u e : σ → K) :
    shift e (linForm u) = linForm u + C (∑ v, u v * e v) :=
  MvPolynomial.funext fun w ↦ by
    rw [eval_shift, map_add, eval_C, eval_linForm, eval_linForm]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The substitution that projects onto the hyperplane `lam = 0` along the direction `k₀`. -/
def hypSub (lam : σ → K) (k₀ : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun v ↦ if v = k₀ then X k₀ - C (lam k₀)⁻¹ * linForm lam else X v)

omit [Infinite K] in
theorem eval_hypSub (lam : σ → K) (k₀ : σ) (w : σ → K) (P : MvPolynomial σ K) :
    eval w (hypSub lam k₀ P) =
      eval (fun v ↦ w v - if v = k₀ then (lam k₀)⁻¹ * ∑ c, lam c * w c else 0) P := by
  rw [hypSub, eval_aeval_rc]
  have h : (fun v ↦ eval w (if v = k₀ then X k₀ - C (lam k₀)⁻¹ * linForm lam else X v)) =
      fun v ↦ w v - if v = k₀ then (lam k₀)⁻¹ * ∑ c, lam c * w c else 0 := by
    funext v
    split_ifs with hv
    · subst hv; simp [eval_linForm]
    · simp
  rw [h]

omit [Infinite K] in
theorem hyp_point {lam : σ → K} {k₀ : σ} (hk : lam k₀ ≠ 0) (w : σ → K) :
    ∑ v, lam v * (w v - if v = k₀ then (lam k₀)⁻¹ * ∑ c, lam c * w c else 0) = 0 := by
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul, sub_self]

omit [Infinite K] in
theorem hyp_point_self {lam : σ → K} {k₀ : σ} {e : σ → K} (he : ∑ c, lam c * e c = 0) :
    (fun v ↦ e v - if v = k₀ then (lam k₀)⁻¹ * ∑ c, lam c * e c else 0) = e := by
  funext v
  rw [he, mul_zero, ite_self, sub_zero]

theorem linForm_dvd_iff_vanish {lam : σ → K} {k₀ : σ} (hk : lam k₀ ≠ 0) {P : MvPolynomial σ K} :
    linForm lam ∣ P ↔ ∀ e : σ → K, ∑ v, lam v * e v = 0 → eval e P = 0 := by
  refine ⟨?_, linForm_dvd_of_vanish hk⟩
  rintro ⟨q, rfl⟩ e he
  rw [map_mul, eval_linForm, he, zero_mul]

theorem linForm_dvd_iff_hypSub {lam : σ → K} {k₀ : σ} (hk : lam k₀ ≠ 0) {P : MvPolynomial σ K} :
    linForm lam ∣ P ↔ hypSub lam k₀ P = 0 := by
  rw [linForm_dvd_iff_vanish hk]
  constructor
  · intro h
    refine MvPolynomial.funext fun w ↦ ?_
    rw [eval_hypSub, map_zero]
    exact h _ (hyp_point hk w)
  · intro h e he
    have h1 := congrArg (eval e) h
    rwa [eval_hypSub, hyp_point_self he, map_zero] at h1

/-- A linear form with a nonzero coefficient is prime. -/
theorem prime_linForm {lam : σ → K} {k₀ : σ} (hk : lam k₀ ≠ 0) : Prime (linForm lam) := by
  refine ⟨linForm_ne_zero hk, linForm_not_isUnit lam, fun a b hab ↦ ?_⟩
  rw [linForm_dvd_iff_hypSub hk, map_mul] at hab
  rcases mul_eq_zero.mp hab with h | h
  · exact Or.inl ((linForm_dvd_iff_hypSub hk).mpr h)
  · exact Or.inr ((linForm_dvd_iff_hypSub hk).mpr h)

/-- A covector that vanishes on the hyperplane of `h` is a multiple of `h`. -/
theorem eq_smul_of_vanish {h u : σ → K} {k₀ : σ} (hk : h k₀ ≠ 0)
    (hv : ∀ e : σ → K, ∑ v, h v * e v = 0 → ∑ v, u v * e v = 0) : u = (u k₀ / h k₀) • h := by
  funext r
  have h1 := hv _ (hyp_point hk (Pi.single r (1 : K)))
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Pi.single_apply, mul_one] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  linear_combination h1

end Infinite

/-! ### Degrees -/

theorem degreeOf_le_of_dvd_rc {p q : MvPolynomial σ K} (h : p ∣ q) (hq : q ≠ 0) (v : σ) :
    p.degreeOf v ≤ q.degreeOf v := by
  obtain ⟨c, rfl⟩ := h
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

theorem degreeOf_homogeneousComponent_le (n : ℕ) (P : MvPolynomial σ K) (v : σ) :
    (homogeneousComponent n P).degreeOf v ≤ P.degreeOf v := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_mono fun s hs ↦ ?_
  rw [mem_support_iff, coeff_homogeneousComponent] at hs
  rw [mem_support_iff]
  intro h0
  apply hs
  split_ifs
  · exact h0
  · rfl

theorem eq_C_of_isHomogeneous_zero {P : MvPolynomial σ K} (h : P.IsHomogeneous 0) :
    ∃ α : K, P = C α :=
  ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h.totalDegree_le)⟩

theorem mul_dvd_mul_of_isHomogeneous_zero {G H' L' : MvPolynomial σ K} (hL' : L' ≠ 0)
    (h : L'.IsHomogeneous 0) : G * L' ∣ G * H' := by
  obtain ⟨α, hLC⟩ := eq_C_of_isHomogeneous_zero h
  have hα : α ≠ 0 := fun h0 ↦ hL' (by rw [hLC, h0, map_zero])
  have h1 : L' * C α⁻¹ = 1 := by rw [hLC, ← map_mul, mul_inv_cancel₀ hα, map_one]
  exact ⟨C α⁻¹ * H', by linear_combination (-(G * H')) * h1⟩

/-! ### Derivatives -/

theorem pderiv_comm_rc (i j : σ) (P : MvPolynomial σ K) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  by_cases hij : i = j
  · subst hij; rfl
  · ext m
    simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply, if_neg hij,
      if_neg (Ne.symm hij), add_zero, add_right_comm m (Finsupp.single i 1) (Finsupp.single j 1)]
    ring

theorem pderiv_pderiv_self_eq_zero {P : MvPolynomial σ K} {r : σ} (h : P.degreeOf r ≤ 1) :
    pderiv r (pderiv r P) = 0 := by
  classical
  ext m
  rw [coeff_pderiv, coeff_pderiv]
  have h0 : P.coeff (m + Finsupp.single r 1 + Finsupp.single r 1) = 0 := by
    by_contra hne
    have h1 := monomial_le_degreeOf r (mem_support_iff.mpr hne)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at h1
    omega
  rw [h0, zero_mul, zero_mul]
  simp

theorem eval_aeval_poly (g : σ → Polynomial K) (t : K) (P : MvPolynomial σ K) :
    Polynomial.eval t (aeval g P) = eval (fun r ↦ Polynomial.eval t (g r)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, Polynomial.eval_mul, ih]

/-- The chain rule for a polynomial along a polynomial path. -/
theorem derivative_aeval_poly (g : σ → Polynomial K) (P : MvPolynomial σ K) :
    Polynomial.derivative (aeval g P) =
      ∑ r, aeval g (pderiv r P) * Polynomial.derivative (g r) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i ih =>
    have hterm (r : σ) : aeval g (pderiv r (p * X i)) * Polynomial.derivative (g r) =
        aeval g (pderiv r p) * Polynomial.derivative (g r) * g i +
          if r = i then aeval g p * Polynomial.derivative (g i) else 0 := by
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X, Pi.single_apply]
      by_cases hr : i = r
      · subst hr
        simp
        ring
      · rw [if_neg hr, if_neg (Ne.symm hr), map_zero, mul_zero, add_zero, add_zero]
        ring
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), ← Finset.sum_mul, map_mul, aeval_X, Polynomial.derivative_mul,
      ih]

/-- **Invariance along a line gives a vanishing directional derivative.** -/
theorem dirDeriv_eq_zero [Infinite K] {P : MvPolynomial σ K} {e : σ → K}
    (h : ∀ t : K, shift (t • e) P = P) : ∑ r, C (e r) * pderiv r P = 0 := by
  refine MvPolynomial.funext fun w ↦ ?_
  let g : σ → Polynomial K := fun r ↦ Polynomial.C (w r) + Polynomial.X * Polynomial.C (e r)
  have hev (t : K) (P' : MvPolynomial σ K) :
      Polynomial.eval t (aeval g P') = eval (w + t • e) P' := by
    rw [eval_aeval_poly]
    have hg : (fun r ↦ Polynomial.eval t (g r)) = w + t • e := by
      funext r
      simp [g]
      exact mul_comm _ _
    rw [hg]
  have hq : aeval g P = Polynomial.C (eval w P) := Polynomial.funext fun t ↦ by
    rw [hev, ← eval_shift, h t, Polynomial.eval_C]
  have hd := congrArg Polynomial.derivative hq
  rw [derivative_aeval_poly, Polynomial.derivative_C] at hd
  have h0 := congrArg (Polynomial.eval 0) hd
  have hg' (r : σ) : Polynomial.eval 0 (Polynomial.derivative (g r)) = e r := by
    simp [g]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, hev, zero_smul, add_zero,
    Polynomial.eval_zero, hg'] at h0
  simp only [map_sum, map_mul, eval_C, map_zero]
  rw [← h0]
  exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

theorem sum_C_single_mul [DecidableEq σ] (f : σ → MvPolynomial σ K) (r : σ) :
    ∑ v, C ((Pi.single r (1 : K) : σ → K) v) * f v = f r := by
  simp [Pi.single_apply]

theorem sum_mul_single [DecidableEq σ] (f : σ → K) (r : σ) :
    ∑ v, f v * (Pi.single r (1 : K) : σ → K) v = f r := by
  simp [Pi.single_apply]

/-- **Euler end.** A homogeneous polynomial of degree at least two with vanishing second
derivatives is zero (characteristic zero). -/
theorem eq_zero_of_hess [CharZero K] {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d)
    (hd : 2 ≤ d) (h : ∀ r s, pderiv r (pderiv s P) = 0) : P = 0 := by
  classical
  have hE := hP.sum_X_mul_pderiv
  have hcast (n : ℕ) (hn : n ≠ 0) (Q : MvPolynomial σ K) (hQ : n • Q = 0) : Q = 0 := by
    rw [nsmul_eq_mul, ← map_natCast (C : K →+* MvPolynomial σ K)] at hQ
    rcases mul_eq_zero.mp hQ with h1 | h1
    · exact absurd (C_eq_zero.mp h1) (Nat.cast_ne_zero.mpr hn)
    · exact h1
  have hs (s : σ) : pderiv s P = 0 := by
    have h1 := congrArg (pderiv s) hE
    rw [map_sum, map_nsmul] at h1
    have h2 : ∑ r, pderiv s (X r * pderiv r P) = pderiv s P := by
      have h3 (r : σ) : pderiv s (X r * pderiv r P) = if r = s then pderiv s P else 0 := by
        rw [pderiv_mul, pderiv_X, h s r, mul_zero, add_zero, Pi.single_apply]
        by_cases hr : r = s
        · subst hr; simp
        · rw [if_neg hr, if_neg hr, zero_mul]
      rw [Finset.sum_congr rfl fun r _ ↦ h3 r, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rw [h2] at h1
    refine hcast (d - 1) (by omega) _ ?_
    have h4 : d • pderiv s P = (d - 1) • pderiv s P + pderiv s P := by
      rw [← succ_nsmul, Nat.sub_add_cancel (by omega)]
    rw [h4] at h1
    linear_combination -h1
  refine hcast d (by omega) _ ?_
  rw [← hE]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [hs r, mul_zero]

/-! ### Frames -/

section Frame2

variable [Infinite K] [DecidableEq σ] {P : MvPolynomial σ K} {E1 E2 : σ → K} {b1 b2 : σ}

/-- Every partial derivative of an invariant polynomial in terms of two frame derivatives. -/
theorem pderiv_eq_frame2 (h11 : E1 b1 = 1) (h12 : E1 b2 = 0) (h21 : E2 b1 = 0) (h22 : E2 b2 = 1)
    (hinv : ∀ e : σ → K, ∑ v, E1 v * e v = 0 → ∑ v, E2 v * e v = 0 → shift e P = P) (r : σ) :
    pderiv r P = C (E1 r) * pderiv b1 P + C (E2 r) * pderiv b2 P := by
  have he (E : σ → K) (c1 c2 : K) (hc1 : E b1 = c1) (hc2 : E b2 = c2) (t : K) :
      ∑ v, E v * (t • (Pi.single r (1 : K) - E1 r • Pi.single b1 (1 : K) -
        E2 r • Pi.single b2 (1 : K)) : σ → K) v = t * (E r - E1 r * c1 - E2 r * c2) := by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ v, E v * (t * (Pi.single r (1 : K) : σ → K) v) = t * E r := by
      rw [← sum_mul_single E r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have e2 : ∑ v, E v * (t * (E1 r * (Pi.single b1 (1 : K) : σ → K) v)) = t * (E1 r * c1) := by
      rw [← hc1, ← sum_mul_single E b1, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have e3 : ∑ v, E v * (t * (E2 r * (Pi.single b2 (1 : K) : σ → K) v)) = t * (E2 r * c2) := by
      rw [← hc2, ← sum_mul_single E b2, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [e1, e2, e3]
  have h0 := dirDeriv_eq_zero (P := P)
    (e := Pi.single r (1 : K) - E1 r • Pi.single b1 (1 : K) - E2 r • Pi.single b2 (1 : K))
    fun t ↦ hinv _ (by rw [he E1 1 0 h11 h12 t]; ring) (by rw [he E2 0 1 h21 h22 t]; ring)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_C_single_mul] at h0
  linear_combination h0

/-- **A frame of two directions.** An invariant multiaffine form of degree at least two is zero if
some coordinate direction `r` has both frame coordinates nonzero. -/
theorem eq_zero_of_frame2 [CharZero K] {d : ℕ} (hP : P.IsHomogeneous d) (hd : 2 ≤ d)
    (hMA : ∀ r, P.degreeOf r ≤ 1)
    (h11 : E1 b1 = 1) (h12 : E1 b2 = 0) (h21 : E2 b1 = 0) (h22 : E2 b2 = 1)
    (hinv : ∀ e : σ → K, ∑ v, E1 v * e v = 0 → ∑ v, E2 v * e v = 0 → shift e P = P)
    (r₀ : σ) (hr₀ : E1 r₀ * E2 r₀ ≠ 0) : P = 0 := by
  have hred := pderiv_eq_frame2 h11 h12 h21 h22 hinv
  have h1 : pderiv b1 (pderiv b1 P) = 0 := pderiv_pderiv_self_eq_zero (hMA b1)
  have h2 : pderiv b2 (pderiv b2 P) = 0 := pderiv_pderiv_self_eq_zero (hMA b2)
  have hc : pderiv b2 (pderiv b1 P) = pderiv b1 (pderiv b2 P) := pderiv_comm_rc _ _ _
  -- every second derivative in terms of the mixed frame derivative
  have hess (r s : σ) : pderiv r (pderiv s P) =
      C (E1 r * E2 s + E2 r * E1 s) * pderiv b1 (pderiv b2 P) := by
    have ha : pderiv r (pderiv b1 P) = C (E2 r) * pderiv b1 (pderiv b2 P) := by
      rw [pderiv_comm_rc, hred r, map_add, pderiv_C_mul, pderiv_C_mul, h1, mul_zero, zero_add]
    have hb : pderiv r (pderiv b2 P) = C (E1 r) * pderiv b1 (pderiv b2 P) := by
      rw [pderiv_comm_rc, hred r, map_add, pderiv_C_mul, pderiv_C_mul, h2, mul_zero, add_zero,
        hc]
    rw [hred s, map_add, pderiv_C_mul, pderiv_C_mul, ha, hb]
    simp only [map_add, map_mul]
    ring
  have hm : pderiv b1 (pderiv b2 P) = 0 := by
    have h3 := hess r₀ r₀
    rw [pderiv_pderiv_self_eq_zero (hMA r₀)] at h3
    rcases mul_eq_zero.mp h3.symm with h4 | h4
    · exfalso
      have h5 := C_eq_zero.mp h4
      have h6 : (2 : K) * (E1 r₀ * E2 r₀) = 0 := by linear_combination h5
      exact (mul_ne_zero two_ne_zero hr₀) h6
    · exact h4
  exact eq_zero_of_hess hP hd fun r s ↦ by rw [hess, hm, mul_zero]

end Frame2

section Frame3

variable [Infinite K] [DecidableEq σ] {P : MvPolynomial σ K} {E1 E2 E3 : σ → K} {b1 b2 b3 : σ}

/-- Every partial derivative of an invariant polynomial in terms of three frame derivatives. -/
theorem pderiv_eq_frame3 (h11 : E1 b1 = 1) (h12 : E1 b2 = 0) (h13 : E1 b3 = 0)
    (h21 : E2 b1 = 0) (h22 : E2 b2 = 1) (h23 : E2 b3 = 0)
    (h31 : E3 b1 = 0) (h32 : E3 b2 = 0) (h33 : E3 b3 = 1)
    (hinv : ∀ e : σ → K, ∑ v, E1 v * e v = 0 → ∑ v, E2 v * e v = 0 → ∑ v, E3 v * e v = 0 →
      shift e P = P) (r : σ) :
    pderiv r P = C (E1 r) * pderiv b1 P + C (E2 r) * pderiv b2 P + C (E3 r) * pderiv b3 P := by
  have he (E : σ → K) (c1 c2 c3 : K) (hc1 : E b1 = c1) (hc2 : E b2 = c2) (hc3 : E b3 = c3)
      (t : K) :
      ∑ v, E v * (t • (Pi.single r (1 : K) - E1 r • Pi.single b1 (1 : K) -
        E2 r • Pi.single b2 (1 : K) - E3 r • Pi.single b3 (1 : K)) : σ → K) v =
          t * (E r - E1 r * c1 - E2 r * c2 - E3 r * c3) := by
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    have e1 : ∑ v, E v * (t * (Pi.single r (1 : K) : σ → K) v) = t * E r := by
      rw [← sum_mul_single E r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have e2 : ∑ v, E v * (t * (E1 r * (Pi.single b1 (1 : K) : σ → K) v)) = t * (E1 r * c1) := by
      rw [← hc1, ← sum_mul_single E b1, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have e3 : ∑ v, E v * (t * (E2 r * (Pi.single b2 (1 : K) : σ → K) v)) = t * (E2 r * c2) := by
      rw [← hc2, ← sum_mul_single E b2, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    have e4 : ∑ v, E v * (t * (E3 r * (Pi.single b3 (1 : K) : σ → K) v)) = t * (E3 r * c3) := by
      rw [← hc3, ← sum_mul_single E b3, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rw [e1, e2, e3, e4]
  have h0 := dirDeriv_eq_zero (P := P)
    (e := Pi.single r (1 : K) - E1 r • Pi.single b1 (1 : K) - E2 r • Pi.single b2 (1 : K) -
      E3 r • Pi.single b3 (1 : K))
    fun t ↦ hinv _ (by rw [he E1 1 0 0 h11 h12 h13 t]; ring)
      (by rw [he E2 0 1 0 h21 h22 h23 t]; ring) (by rw [he E3 0 0 1 h31 h32 h33 t]; ring)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_C_single_mul] at h0
  linear_combination h0

/-- **A frame of three directions.** An invariant multiaffine form of degree at least two is zero if
three coordinate directions `r12`, `r13`, `r23` see the three mixed frame derivatives. -/
theorem eq_zero_of_frame3 [CharZero K] {d : ℕ} (hP : P.IsHomogeneous d) (hd : 2 ≤ d)
    (hMA : ∀ r, P.degreeOf r ≤ 1)
    (h11 : E1 b1 = 1) (h12 : E1 b2 = 0) (h13 : E1 b3 = 0)
    (h21 : E2 b1 = 0) (h22 : E2 b2 = 1) (h23 : E2 b3 = 0)
    (h31 : E3 b1 = 0) (h32 : E3 b2 = 0) (h33 : E3 b3 = 1)
    (hinv : ∀ e : σ → K, ∑ v, E1 v * e v = 0 → ∑ v, E2 v * e v = 0 → ∑ v, E3 v * e v = 0 →
      shift e P = P)
    (r12 r13 r23 : σ) (hr12 : E1 r12 * E2 r12 ≠ 0) (hr12' : E3 r12 = 0)
    (hr13 : E1 r13 * E3 r13 ≠ 0) (hr13' : E2 r13 = 0) (hr23 : E2 r23 * E3 r23 ≠ 0) : P = 0 := by
  have hred := pderiv_eq_frame3 h11 h12 h13 h21 h22 h23 h31 h32 h33 hinv
  have h1 : pderiv b1 (pderiv b1 P) = 0 := pderiv_pderiv_self_eq_zero (hMA b1)
  have h2 : pderiv b2 (pderiv b2 P) = 0 := pderiv_pderiv_self_eq_zero (hMA b2)
  have h3 : pderiv b3 (pderiv b3 P) = 0 := pderiv_pderiv_self_eq_zero (hMA b3)
  have hc21 : pderiv b2 (pderiv b1 P) = pderiv b1 (pderiv b2 P) := pderiv_comm_rc _ _ _
  have hc31 : pderiv b3 (pderiv b1 P) = pderiv b1 (pderiv b3 P) := pderiv_comm_rc _ _ _
  have hc32 : pderiv b3 (pderiv b2 P) = pderiv b2 (pderiv b3 P) := pderiv_comm_rc _ _ _
  have hess (r s : σ) : pderiv r (pderiv s P) =
      C (E1 r * E2 s + E2 r * E1 s) * pderiv b1 (pderiv b2 P) +
      C (E1 r * E3 s + E3 r * E1 s) * pderiv b1 (pderiv b3 P) +
      C (E2 r * E3 s + E3 r * E2 s) * pderiv b2 (pderiv b3 P) := by
    have ha : pderiv r (pderiv b1 P) =
        C (E2 r) * pderiv b1 (pderiv b2 P) + C (E3 r) * pderiv b1 (pderiv b3 P) := by
      rw [pderiv_comm_rc, hred r, map_add, map_add, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul,
        h1, mul_zero, zero_add]
    have hb : pderiv r (pderiv b2 P) =
        C (E1 r) * pderiv b1 (pderiv b2 P) + C (E3 r) * pderiv b2 (pderiv b3 P) := by
      rw [pderiv_comm_rc, hred r, map_add, map_add, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul,
        h2, mul_zero, add_zero, hc21]
    have hcc : pderiv r (pderiv b3 P) =
        C (E1 r) * pderiv b1 (pderiv b3 P) + C (E2 r) * pderiv b2 (pderiv b3 P) := by
      rw [pderiv_comm_rc, hred r, map_add, map_add, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul,
        h3, mul_zero, add_zero, hc31, hc32]
    rw [hred s, map_add, map_add, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, ha, hb, hcc]
    simp only [map_add, map_mul]
    ring
  have hdiag (r : σ) : C (2 * (E1 r * E2 r)) * pderiv b1 (pderiv b2 P) +
      C (2 * (E1 r * E3 r)) * pderiv b1 (pderiv b3 P) +
      C (2 * (E2 r * E3 r)) * pderiv b2 (pderiv b3 P) = 0 := by
    have h4 := hess r r
    rw [pderiv_pderiv_self_eq_zero (hMA r)] at h4
    rw [h4]
    simp only [map_add, map_mul]
    ring_nf
    simp only [map_ofNat]
    ring
  have hkill {c : K} (hc : c ≠ 0) {R : MvPolynomial σ K} (h : C (2 * c) * R = 0) : R = 0 :=
    (mul_eq_zero.mp h).resolve_left fun h5 ↦ mul_ne_zero two_ne_zero hc (C_eq_zero.mp h5)
  have hm12 : pderiv b1 (pderiv b2 P) = 0 := by
    have h4 := hdiag r12
    simp only [hr12', mul_zero, map_zero, zero_mul, add_zero] at h4
    exact hkill hr12 h4
  have hm13 : pderiv b1 (pderiv b3 P) = 0 := by
    have h4 := hdiag r13
    simp only [hr13', mul_zero, zero_mul, map_zero, zero_add, add_zero] at h4
    exact hkill hr13 h4
  have hm23 : pderiv b2 (pderiv b3 P) = 0 := by
    have h4 := hdiag r23
    rw [hm12, hm13, mul_zero, mul_zero, zero_add, zero_add] at h4
    exact hkill hr23 h4
  exact eq_zero_of_hess hP hd fun r s ↦ by
    rw [hess, hm12, hm13, hm23, mul_zero, mul_zero, mul_zero, add_zero, add_zero]

end Frame3

end IntegrableSystems.BHCC.RegCascade
