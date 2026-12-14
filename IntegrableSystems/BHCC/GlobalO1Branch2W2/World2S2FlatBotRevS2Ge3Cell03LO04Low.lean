/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04Defs

/-!
# Theorem LO-04 for the DPV cell `{0,3}`, `a = 0`: semi-invariants of degree one and two

Infrastructure for `…Cell03LO04Main`.

* `lin h` and `quad c` are the explicit linear and square-free quadratic forms with coefficient
  tables `h` and `c` (only the entries `c i j` with `i < j` are used).
* `eq_lin_of_isHomogeneous` and `eq_quad_of_isHomogeneous`: every homogeneous form of degree one,
  resp. every multiaffine homogeneous form of degree two, is of this shape (Euler's identity).
* The semi-invariance `P(M u) = κ P(u)` of `lin h` (resp. `quad c`) is a linear system for the
  coefficients; `lin_core` and `quad_core` solve it (the elimination was found with
  `scripts/cas/o1-cell03-lo04-lean/low/`).
* Conclusions: a nonzero semi-invariant of degree one has character `κ = 1`, `κ² = -ρ` or
  `κ⁷ = ρ³`, and for `κ = 1` it is a multiple of `lam1 ρ`; a nonzero multiaffine semi-invariant of
  degree two has `κ⁷ = ρ⁶`; in both degrees two semi-invariants with the same character are
  proportional.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04

open MvPolynomial

variable {K : Type*} [Field K]

theorem cancel_left_of_ne {g x : K} (hg : g ≠ 0) (h : g * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left hg

/-! ## The substitution `M` -/

theorem aeval_mInvSub_mSub {ρ : K} (hρ : ρ ≠ 0) (P : MvPolynomial (Fin 10) K) :
    aeval (mInvSub ρ) (aeval (mSub ρ) P) = P := by
  rw [comp_aeval_apply]
  have hC : C ρ * C ρ⁻¹ = (1 : MvPolynomial (Fin 10) K) := by
    rw [← C_mul, mul_inv_cancel₀ hρ, C_1]
  have : (fun i ↦ aeval (mInvSub ρ) (mSub ρ i)) = X := by
    funext i
    fin_cases i <;> simp [mSub, mInvSub] <;>
      first
      | linear_combination -(X 9 - X 3) * hC
      | linear_combination -(X 8 - X 4) * hC
      | linear_combination -(X 7 - X 5) * hC
      | linear_combination -(X 7 - X 6 + C ρ * (X 9 - X 3)) * hC
  rw [this, aeval_X_left_apply]

theorem aeval_mSub_injective {ρ : K} (hρ : ρ ≠ 0) :
    Function.Injective (aeval (R := K) (mSub ρ)) := by
  intro P Q h
  rw [← aeval_mInvSub_mSub hρ P, ← aeval_mInvSub_mSub hρ Q, h]


/-! ## Explicit forms -/

/-- The linear form with coefficient table `h`. -/
def lin (h : Fin 10 → K) : MvPolynomial (Fin 10) K :=
    C (h 0) * X 0 +
    C (h 1) * X 1 +
    C (h 2) * X 2 +
    C (h 3) * X 3 +
    C (h 4) * X 4 +
    C (h 5) * X 5 +
    C (h 6) * X 6 +
    C (h 7) * X 7 +
    C (h 8) * X 8 +
    C (h 9) * X 9

/-- The square-free quadratic form with coefficients `c i j`, `i < j`. -/
def quad (c : Fin 10 → Fin 10 → K) : MvPolynomial (Fin 10) K :=
    C (c 0 1) * X 0 * X 1 + C (c 0 2) * X 0 * X 2 + C (c 0 3) * X 0 * X 3 +
    C (c 0 4) * X 0 * X 4 + C (c 0 5) * X 0 * X 5 + C (c 0 6) * X 0 * X 6 +
    C (c 0 7) * X 0 * X 7 + C (c 0 8) * X 0 * X 8 + C (c 0 9) * X 0 * X 9 +
    C (c 1 2) * X 1 * X 2 + C (c 1 3) * X 1 * X 3 + C (c 1 4) * X 1 * X 4 +
    C (c 1 5) * X 1 * X 5 + C (c 1 6) * X 1 * X 6 + C (c 1 7) * X 1 * X 7 +
    C (c 1 8) * X 1 * X 8 + C (c 1 9) * X 1 * X 9 + C (c 2 3) * X 2 * X 3 +
    C (c 2 4) * X 2 * X 4 + C (c 2 5) * X 2 * X 5 + C (c 2 6) * X 2 * X 6 +
    C (c 2 7) * X 2 * X 7 + C (c 2 8) * X 2 * X 8 + C (c 2 9) * X 2 * X 9 +
    C (c 3 4) * X 3 * X 4 + C (c 3 5) * X 3 * X 5 + C (c 3 6) * X 3 * X 6 +
    C (c 3 7) * X 3 * X 7 + C (c 3 8) * X 3 * X 8 + C (c 3 9) * X 3 * X 9 +
    C (c 4 5) * X 4 * X 5 + C (c 4 6) * X 4 * X 6 + C (c 4 7) * X 4 * X 7 +
    C (c 4 8) * X 4 * X 8 + C (c 4 9) * X 4 * X 9 + C (c 5 6) * X 5 * X 6 +
    C (c 5 7) * X 5 * X 7 + C (c 5 8) * X 5 * X 8 + C (c 5 9) * X 5 * X 9 +
    C (c 6 7) * X 6 * X 7 + C (c 6 8) * X 6 * X 8 + C (c 6 9) * X 6 * X 9 +
    C (c 7 8) * X 7 * X 8 + C (c 7 9) * X 7 * X 9 + C (c 8 9) * X 8 * X 9

theorem lin_sub_smul (h h' : Fin 10 → K) (t : K) :
    lin (fun i ↦ h' i - t * h i) = lin h' - C t * lin h := by
  simp only [lin, map_sub, map_mul]; ring

theorem quad_sub_smul (c c' : Fin 10 → Fin 10 → K) (t : K) :
    quad (fun i j ↦ c' i j - t * c i j) = quad c' - C t * quad c := by
  simp only [quad, map_sub, map_mul]; ring

theorem quad_smul (c : Fin 10 → Fin 10 → K) (t : K) :
    quad (fun i j ↦ t * c i j) = C t * quad c := by
  simp only [quad, map_mul]; ring

theorem semiInv_sub_smul {ρ κ : K} {P Q : MvPolynomial (Fin 10) K} (hP : SemiInv ρ κ P)
    (hQ : SemiInv ρ κ Q) (t : K) : SemiInv ρ κ (Q - C t * P) := by
  unfold SemiInv at *
  rw [map_sub, map_mul, aeval_C, algebraMap_eq, hP, hQ]; ring

/-- The semi-invariance of `lin h`, evaluated at a point `x`. -/
def LinHx (ρ κ : K) (h : Fin 10 → K) : Prop :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : K,
    h 0 * x2 + h 1 * x4 + h 2 * x5 + h 3 * (x8 - ρ * x0) + h 4 * (x7 - ρ * x1) + h 5 * (x6 - ρ * x3) + h 6 * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) + h 7 * x6 + h 8 * x7 + h 9 * x8 =
      κ * (h 0 * x0 + h 1 * x1 + h 2 * x2 + h 3 * x3 + h 4 * x4 + h 5 * x5 + h 6 * x6 + h 7 * x7 + h 8 * x8 + h 9 * x9)

/-- The semi-invariance of `quad c`, evaluated at a point `x`. -/
def QuadHx (ρ κ : K) (c : Fin 10 → Fin 10 → K) : Prop :=
  ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : K,
      c 0 1 * x2 * x4 + c 0 2 * x2 * x5 + c 0 3 * x2 * (x8 - ρ * x0) +
      c 0 4 * x2 * (x7 - ρ * x1) + c 0 5 * x2 * (x6 - ρ * x3) + c 0 6 * x2 * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) +
      c 0 7 * x2 * x6 + c 0 8 * x2 * x7 + c 0 9 * x2 * x8 +
      c 1 2 * x4 * x5 + c 1 3 * x4 * (x8 - ρ * x0) + c 1 4 * x4 * (x7 - ρ * x1) +
      c 1 5 * x4 * (x6 - ρ * x3) + c 1 6 * x4 * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) + c 1 7 * x4 * x6 +
      c 1 8 * x4 * x7 + c 1 9 * x4 * x8 + c 2 3 * x5 * (x8 - ρ * x0) +
      c 2 4 * x5 * (x7 - ρ * x1) + c 2 5 * x5 * (x6 - ρ * x3) + c 2 6 * x5 * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) +
      c 2 7 * x5 * x6 + c 2 8 * x5 * x7 + c 2 9 * x5 * x8 +
      c 3 4 * (x8 - ρ * x0) * (x7 - ρ * x1) + c 3 5 * (x8 - ρ * x0) * (x6 - ρ * x3) + c 3 6 * (x8 - ρ * x0) * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) +
      c 3 7 * (x8 - ρ * x0) * x6 + c 3 8 * (x8 - ρ * x0) * x7 + c 3 9 * (x8 - ρ * x0) * x8 +
      c 4 5 * (x7 - ρ * x1) * (x6 - ρ * x3) + c 4 6 * (x7 - ρ * x1) * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) + c 4 7 * (x7 - ρ * x1) * x6 +
      c 4 8 * (x7 - ρ * x1) * x7 + c 4 9 * (x7 - ρ * x1) * x8 + c 5 6 * (x6 - ρ * x3) * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) +
      c 5 7 * (x6 - ρ * x3) * x6 + c 5 8 * (x6 - ρ * x3) * x7 + c 5 9 * (x6 - ρ * x3) * x8 +
      c 6 7 * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) * x6 + c 6 8 * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) * x7 + c 6 9 * (x6 - ρ * x3 + ρ * x9 - ρ ^ 2 * x0) * x8 +
      c 7 8 * x6 * x7 + c 7 9 * x6 * x8 + c 8 9 * x7 * x8 =
      κ * (c 0 1 * x0 * x1 + c 0 2 * x0 * x2 + c 0 3 * x0 * x3 +
      c 0 4 * x0 * x4 + c 0 5 * x0 * x5 + c 0 6 * x0 * x6 +
      c 0 7 * x0 * x7 + c 0 8 * x0 * x8 + c 0 9 * x0 * x9 +
      c 1 2 * x1 * x2 + c 1 3 * x1 * x3 + c 1 4 * x1 * x4 +
      c 1 5 * x1 * x5 + c 1 6 * x1 * x6 + c 1 7 * x1 * x7 +
      c 1 8 * x1 * x8 + c 1 9 * x1 * x9 + c 2 3 * x2 * x3 +
      c 2 4 * x2 * x4 + c 2 5 * x2 * x5 + c 2 6 * x2 * x6 +
      c 2 7 * x2 * x7 + c 2 8 * x2 * x8 + c 2 9 * x2 * x9 +
      c 3 4 * x3 * x4 + c 3 5 * x3 * x5 + c 3 6 * x3 * x6 +
      c 3 7 * x3 * x7 + c 3 8 * x3 * x8 + c 3 9 * x3 * x9 +
      c 4 5 * x4 * x5 + c 4 6 * x4 * x6 + c 4 7 * x4 * x7 +
      c 4 8 * x4 * x8 + c 4 9 * x4 * x9 + c 5 6 * x5 * x6 +
      c 5 7 * x5 * x7 + c 5 8 * x5 * x8 + c 5 9 * x5 * x9 +
      c 6 7 * x6 * x7 + c 6 8 * x6 * x8 + c 6 9 * x6 * x9 +
      c 7 8 * x7 * x8 + c 7 9 * x7 * x9 + c 8 9 * x8 * x9)

theorem lin_scalar {ρ κ : K} {h : Fin 10 → K} (H : SemiInv ρ κ (lin h)) : LinHx ρ κ h := by
  unfold LinHx
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have H' := congrArg (eval ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) H
  simp only [lin, map_add, map_mul, map_sub, aeval_C, aeval_X, algebraMap_eq, eval_C, eval_X, mSub,
    Matrix.cons_val] at H'
  linear_combination H'

theorem quad_scalar {ρ κ : K} {c : Fin 10 → Fin 10 → K} (H : SemiInv ρ κ (quad c)) :
    QuadHx ρ κ c := by
  unfold QuadHx
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9
  have H' := congrArg (eval ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9]) H
  simp only [quad, map_add, map_mul, map_sub, aeval_C, aeval_X, algebraMap_eq, eval_C, eval_X, mSub,
    Matrix.cons_val] at H'
  linear_combination H'

/-! ## Normal forms of homogeneous forms of degree `0`, `1`, `2` -/

theorem eq_C_of_isHomogeneous_zero {P : MvPolynomial (Fin 10) K} (hP : P.IsHomogeneous 0) :
    P = C (P.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP.totalDegree_le)

theorem eq_lin_of_isHomogeneous {P : MvPolynomial (Fin 10) K} (hP : P.IsHomogeneous 1) :
    P = lin (fun i ↦ (pderiv i P).coeff 0) := by
  have e := hP.sum_X_mul_pderiv
  rw [one_smul] at e
  have hd : ∀ i, pderiv i P = C ((pderiv i P).coeff 0) := fun i ↦
    eq_C_of_isHomogeneous_zero (hP.pderiv (i := i))
  calc P = ∑ i, X i * pderiv i P := e.symm
    _ = ∑ i, X i * C ((pderiv i P).coeff 0) :=
        Finset.sum_congr rfl (fun i _ ↦ congrArg (X i * ·) (hd i))
    _ = _ := by simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.succ_zero_eq_one, Fin.reduceSucc, lin]; ring

theorem pderiv_pderiv_self_eq_zero {P : MvPolynomial (Fin 10) K} (i : Fin 10)
    (hP : P.degreeOf i ≤ 1) : pderiv i (pderiv i P) = 0 := by
  ext m
  rw [coeff_pderiv, coeff_pderiv]
  have : P.coeff (m + Finsupp.single i 1 + Finsupp.single i 1) = 0 := by
    by_contra hne
    have := monomial_le_degreeOf i (mem_support_iff.mpr hne)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  rw [this]; simp

theorem eq_quad_of_isHomogeneous [CharZero K] {P : MvPolynomial (Fin 10) K}
    (hP : P.IsHomogeneous 2) (hMA : IsMA P) : ∃ c, P = quad c := by
  set d : Fin 10 → Fin 10 → K := fun i j ↦ (pderiv j (pderiv i P)).coeff 0 with hd_def
  have hi : ∀ i, pderiv i P = lin (d i) := fun i ↦ eq_lin_of_isHomogeneous (hP.pderiv (i := i))
  have hdd : ∀ i, d i i = 0 := fun i ↦ by
    simp [hd_def, pderiv_pderiv_self_eq_zero i (hMA i)]
  clear_value d
  have e := hP.sum_X_mul_pderiv
  have h2 : C 2 * P = quad (fun i j ↦ d i j + d j i) := by
    have h2' : (2 : ℕ) • P = C 2 * P := by
      rw [two_nsmul, show (C 2 : MvPolynomial (Fin 10) K) = 1 + 1 by rw [← C_1, ← C_add]; norm_num]
      ring
    rw [← h2', ← e, Finset.sum_congr rfl (fun i _ ↦ congrArg (X i * ·) (hi i))]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.succ_zero_eq_one, Fin.reduceSucc, lin, quad, hdd, map_add,
      map_zero]
    ring
  refine ⟨fun i j ↦ 2⁻¹ * (d i j + d j i), ?_⟩
  rw [quad_smul, ← h2, ← mul_assoc, ← C_mul, inv_mul_cancel₀ two_ne_zero, C_1, one_mul]

/-! ## Homogeneity and characters -/

theorem isHomogeneous_mSub (ρ : K) (i : Fin 10) : (mSub ρ i).IsHomogeneous 1 := by
  fin_cases i <;> simp only [mSub] <;>
    apply_rules [IsHomogeneous.sub, IsHomogeneous.add, isHomogeneous_X, isHomogeneous_C_mul_X]

theorem isHomogeneous_aeval_mSub (ρ : K) {P : MvPolynomial (Fin 10) K} {n : ℕ}
    (hP : P.IsHomogeneous n) : (aeval (mSub ρ) P).IsHomogeneous n := by
  simpa using hP.aeval (mSub ρ) (isHomogeneous_mSub ρ)

theorem semiInv_char_ne_zero {ρ κ : K} (hρ : ρ ≠ 0) {P : MvPolynomial (Fin 10) K} (hP : P ≠ 0)
    (h : SemiInv ρ κ P) : κ ≠ 0 := by
  rintro rfl
  apply hP
  apply aeval_mSub_injective hρ
  rw [h]; simp

theorem semiInv_deg0 {ρ κ : K} {P : MvPolynomial (Fin 10) K} (hP0 : P.IsHomogeneous 0)
    (hP : P ≠ 0) (h : SemiInv ρ κ P) : κ = 1 := by
  have e := eq_C_of_isHomogeneous_zero hP0
  have ha : P.coeff 0 ≠ 0 := fun h0 ↦ hP (by rw [e, h0, C_0])
  unfold SemiInv at h
  rw [e, aeval_C, algebraMap_eq, ← C_mul, C_inj] at h
  exact mul_right_cancel₀ ha (by rw [one_mul]; exact h.symm)


/-! ## Degree one -/

section DegreeOne

variable {ρ κ : K} {h : Fin 10 → K}

theorem lin_eqs (hx : LinHx ρ κ h) :
    -(h 0)*κ - (h 3)*ρ - (h 6)*ρ^2 = 0 ∧
    -(h 1)*κ - (h 4)*ρ = 0 ∧
    (h 0) - (h 2)*κ = 0 ∧
    -(h 3)*κ - (h 5)*ρ - (h 6)*ρ = 0 ∧
    (h 1) - (h 4)*κ = 0 ∧
    (h 2) - (h 5)*κ = 0 ∧
    (h 5) - (h 6)*κ + (h 6) + (h 7) = 0 ∧
    (h 4) - (h 7)*κ + (h 8) = 0 ∧
    (h 3) - (h 8)*κ + (h 9) = 0 ∧
    (h 6)*ρ - (h 9)*κ = 0 :=
  ⟨by linear_combination hx 1 0 0 0 0 0 0 0 0 0,
    by linear_combination hx 0 1 0 0 0 0 0 0 0 0,
    by linear_combination hx 0 0 1 0 0 0 0 0 0 0,
    by linear_combination hx 0 0 0 1 0 0 0 0 0 0,
    by linear_combination hx 0 0 0 0 1 0 0 0 0 0,
    by linear_combination hx 0 0 0 0 0 1 0 0 0 0,
    by linear_combination hx 0 0 0 0 0 0 1 0 0 0,
    by linear_combination hx 0 0 0 0 0 0 0 1 0 0,
    by linear_combination hx 0 0 0 0 0 0 0 0 1 0,
    by linear_combination hx 0 0 0 0 0 0 0 0 0 1⟩

theorem lin_a (hx : LinHx ρ κ h) :
    (κ ^ 2 + ρ) * h 4 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := lin_eqs hx
  linear_combination -e1 - κ * e4

theorem lin_b1 (hx : LinHx ρ κ h) :
    (ρ ^ 2 - κ ^ 4) * h 5 - ρ ^ 2 * (κ - 1) * h 6 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := lin_eqs hx
  linear_combination κ * e0 + κ ^ 2 * e2 - ρ * e3 + κ ^ 3 * e5

theorem lin_b2 (hx : LinHx ρ κ h) :
    (κ ^ 3 - ρ) * h 5 - κ ^ 3 * (κ - 1) * h 6 + κ ^ 2 * h 4 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := lin_eqs hx
  linear_combination e3 + κ ^ 3 * e6 + κ ^ 2 * e7 + κ * e8 + e9

/-- A degree-one solution with `h 4 = h 6 = 0` vanishes. -/
theorem lin_zero (hκ : κ ≠ 0) (h6 : ρ ^ 6 ≠ 1) (hx : LinHx ρ κ h)
    (z4 : h 4 = 0) (z6 : h 6 = 0) : lin h = 0 := by
  have b1 := lin_b1 hx
  have b2 := lin_b2 hx
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := lin_eqs hx
  have z5 : h 5 = 0 := by
    by_contra hne
    have c1 : ρ ^ 2 - κ ^ 4 = 0 := by
      have : (ρ ^ 2 - κ ^ 4) * h 5 = 0 := by linear_combination b1 + ρ ^ 2 * (κ - 1) * z6
      exact (mul_eq_zero.mp this).resolve_right hne
    have c2 : κ ^ 3 - ρ = 0 := by
      have : (κ ^ 3 - ρ) * h 5 = 0 := by
        linear_combination b2 + κ ^ 3 * (κ - 1) * z6 - κ ^ 2 * z4
      exact (mul_eq_zero.mp this).resolve_right hne
    have hk2 : κ ^ 2 - 1 = 0 := by
      have : κ ^ 4 * (κ ^ 2 - 1) = 0 := by linear_combination c1 + (κ ^ 3 + ρ) * c2
      exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 4 hκ)
    apply h6
    linear_combination (-(ρ ^ 5 + ρ ^ 4 * κ ^ 3 + ρ ^ 3 * κ ^ 6 + ρ ^ 2 * κ ^ 9 + ρ * κ ^ 12 + κ ^ 15)) * c2
      + (κ ^ 16 + κ ^ 14 + κ ^ 12 + κ ^ 10 + κ ^ 8 + κ ^ 6 + κ ^ 4 + κ ^ 2 + 1) * hk2
  have z1 : h 1 = 0 := by linear_combination e4 + κ * z4
  have z2 : h 2 = 0 := by linear_combination e5 + κ * z5
  have z0 : h 0 = 0 := by linear_combination e2 + κ * z2
  have z3 : h 3 = 0 := by
    have : κ * h 3 = 0 := by linear_combination -e3 - ρ * z5 - ρ * z6
    exact (mul_eq_zero.mp this).resolve_left hκ
  have z7 : h 7 = 0 := by linear_combination e6 - z5 + (κ - 1) * z6
  have z8 : h 8 = 0 := by linear_combination e7 - z4 + κ * z7
  have z9 : h 9 = 0 := by
    have : κ * h 9 = 0 := by linear_combination -e9 + ρ * z6
    exact (mul_eq_zero.mp this).resolve_left hκ
  simp only [lin, z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, map_zero, zero_mul, add_zero]

/-- For `κ² = -ρ` the coefficient `h 6` vanishes. -/
theorem lin_d (hρ : ρ ≠ 0) (h6 : ρ ^ 6 ≠ 1) (hx : LinHx ρ κ h) (hkr : κ ^ 2 + ρ = 0) :
    h 6 = 0 := by
  have b1 := lin_b1 hx
  have : (ρ ^ 2 * (κ - 1)) * h 6 = 0 := by linear_combination -b1 - (κ ^ 2 - ρ) * h 5 * hkr
  rcases mul_eq_zero.mp this with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) hρ
    · exfalso; apply h6
      have hk : κ = 1 := by linear_combination h1
      have hr : ρ = -1 := by subst hk; linear_combination hkr
      rw [hr]; norm_num
  · exact h0

/-- A degree-one semi-invariant: the character is `1`, a square root of `-ρ`, or a seventh root of
`ρ³`. -/
theorem lin_char (hκ : κ ≠ 0) (h6 : ρ ^ 6 ≠ 1) (hx : LinHx ρ κ h)
    (hne : lin h ≠ 0) : κ = 1 ∨ κ ^ 2 = -ρ ∨ κ ^ 7 = ρ ^ 3 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  have z4 : h 4 = 0 := by
    refine (mul_eq_zero.mp (lin_a hx)).resolve_left ?_
    intro h0; apply n2; linear_combination h0
  have b1 := lin_b1 hx
  have b2 := lin_b2 hx
  have hdet : (κ - 1) * (ρ ^ 3 - κ ^ 7) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr n1) (fun h0 ↦ n3 (by linear_combination -h0))
  have z5 : h 5 = 0 := by
    have : (κ - 1) * (ρ ^ 3 - κ ^ 7) * h 5 = 0 := by
      linear_combination (κ ^ 3 * (κ - 1)) * b1 - (ρ ^ 2 * (κ - 1)) * b2
        + ρ ^ 2 * (κ - 1) * κ ^ 2 * z4
    exact (mul_eq_zero.mp this).resolve_left hdet
  have z6 : h 6 = 0 := by
    have : (κ - 1) * (ρ ^ 3 - κ ^ 7) * h 6 = 0 := by
      linear_combination (κ ^ 3 - ρ) * b1 - (ρ ^ 2 - κ ^ 4) * b2 + (ρ ^ 2 - κ ^ 4) * κ ^ 2 * z4
    exact (mul_eq_zero.mp this).resolve_left hdet
  exact hne (lin_zero hκ h6 hx z4 z6)

/-- For `κ = 1` a degree-one solution is a multiple of `lam1 ρ`. -/
theorem lin_one (h6 : ρ ^ 6 ≠ 1) (hx : LinHx ρ κ h) (hκ1 : κ = 1) :
    lin h = C (h 6) * lam1 ρ := by
  subst hκ1
  have b1 := lin_b1 hx
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := lin_eqs hx
  have hr1 : ρ + 1 ≠ 0 := fun h0 ↦ h6 (by rw [show ρ = -1 by linear_combination h0]; norm_num)
  have hr2 : ρ ^ 2 - 1 ≠ 0 := fun h0 ↦ h6 (by linear_combination (ρ ^ 4 + ρ ^ 2 + 1) * h0)
  have z4 : h 4 = 0 := by
    have : (ρ + 1) * h 4 = 0 := by linear_combination -e1 - e4
    exact (mul_eq_zero.mp this).resolve_left hr1
  have z5 : h 5 = 0 := by
    have : (ρ ^ 2 - 1) * h 5 = 0 := by linear_combination b1
    exact (mul_eq_zero.mp this).resolve_left hr2
  have z1 : h 1 = 0 := by linear_combination e4 + z4
  have z2 : h 2 = 0 := by linear_combination e5 + z5
  have z0 : h 0 = 0 := by linear_combination e2 + z2
  have z3 : h 3 = -ρ * h 6 := by linear_combination -e3 - ρ * z5
  have z7 : h 7 = 0 := by linear_combination e6 - z5
  have z8 : h 8 = 0 := by linear_combination e7 - z4 + z7
  have z9 : h 9 = ρ * h 6 := by linear_combination -e9
  simp only [lin, lam1, z0, z1, z2, z3, z4, z5, z7, z8, z9, map_zero, zero_mul, add_zero, map_mul,
    map_neg]
  ring

end DegreeOne


/-! ## Degree two -/

section DegreeTwo

variable {ρ κ : K} {c : Fin 10 → Fin 10 → K}

/-! The fifty coefficient equations of `quad c (M u) = κ quad c (u)`, in five groups. -/

theorem quad_eqs0 (hx : QuadHx ρ κ c) :
    (c 3 6)*ρ^3 = 0 ∧
    -(c 0 1)*κ + (c 3 4)*ρ^2 + (c 4 6)*ρ^3 = 0 ∧
    -(c 0 2)*κ - (c 0 3)*ρ - (c 0 6)*ρ^2 = 0 ∧
    -(c 0 3)*κ + (c 3 5)*ρ^2 + (c 3 6)*ρ^2 + (c 5 6)*ρ^3 = 0 ∧
    -(c 0 4)*κ - (c 1 3)*ρ - (c 1 6)*ρ^2 = 0 ∧
    -(c 0 5)*κ - (c 2 3)*ρ - (c 2 6)*ρ^2 = 0 ∧
    -(c 0 6)*κ - (c 3 5)*ρ - (c 3 6)*ρ - (c 3 7)*ρ - (c 5 6)*ρ^2 - (c 6 7)*ρ^2 = 0 ∧
    -(c 0 7)*κ - (c 3 4)*ρ - (c 3 8)*ρ - (c 4 6)*ρ^2 - (c 6 8)*ρ^2 = 0 ∧
    -(c 0 8)*κ - (c 3 6)*ρ^2 - (c 3 9)*ρ - (c 6 9)*ρ^2 = 0 ∧
    -(c 0 9)*κ - (c 3 6)*ρ^2 = 0 := by
  unfold QuadHx at hx
  exact ⟨by linear_combination hx 1 0 0 0 0 0 0 0 0 0,
    by linear_combination hx 1 1 0 0 0 0 0 0 0 0 - hx 1 0 0 0 0 0 0 0 0 0 - hx 0 1 0 0 0 0 0 0 0 0,
    by linear_combination hx 1 0 1 0 0 0 0 0 0 0 - hx 1 0 0 0 0 0 0 0 0 0 - hx 0 0 1 0 0 0 0 0 0 0,
    by linear_combination hx 1 0 0 1 0 0 0 0 0 0 - hx 1 0 0 0 0 0 0 0 0 0 - hx 0 0 0 1 0 0 0 0 0 0,
    by linear_combination hx 1 0 0 0 1 0 0 0 0 0 - hx 1 0 0 0 0 0 0 0 0 0 - hx 0 0 0 0 1 0 0 0 0 0,
    by linear_combination hx 1 0 0 0 0 1 0 0 0 0 - hx 1 0 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 1 0 0 0 0,
    by linear_combination hx 1 0 0 0 0 0 1 0 0 0 - hx 1 0 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 1 0 0 0,
    by linear_combination hx 1 0 0 0 0 0 0 1 0 0 - hx 1 0 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 1 0 0,
    by linear_combination hx 1 0 0 0 0 0 0 0 1 0 - hx 1 0 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 1 0,
    by linear_combination hx 1 0 0 0 0 0 0 0 0 1 - hx 1 0 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 0 1⟩

theorem quad_eqs1 (hx : QuadHx ρ κ c) :
    -(c 0 4)*ρ - (c 1 2)*κ = 0 ∧
    -(c 1 3)*κ + (c 4 5)*ρ^2 + (c 4 6)*ρ^2 = 0 ∧
    -(c 1 4)*κ - (c 1 4)*ρ = 0 ∧
    -(c 1 5)*κ - (c 2 4)*ρ = 0 ∧
    -(c 1 6)*κ - (c 4 5)*ρ - (c 4 6)*ρ - (c 4 7)*ρ = 0 ∧
    -(c 1 7)*κ - (c 4 8)*ρ = 0 ∧
    -(c 1 8)*κ - (c 3 4)*ρ - (c 4 9)*ρ = 0 ∧
    -(c 1 9)*κ - (c 4 6)*ρ^2 = 0 ∧
    -(c 0 5)*ρ - (c 0 6)*ρ - (c 2 3)*κ = 0 ∧
    (c 0 1) - (c 2 4)*κ = 0 := by
  unfold QuadHx at hx
  exact ⟨by linear_combination hx 0 1 1 0 0 0 0 0 0 0 - hx 0 1 0 0 0 0 0 0 0 0 - hx 0 0 1 0 0 0 0 0 0 0,
    by linear_combination hx 0 1 0 1 0 0 0 0 0 0 - hx 0 1 0 0 0 0 0 0 0 0 - hx 0 0 0 1 0 0 0 0 0 0,
    by linear_combination hx 0 1 0 0 1 0 0 0 0 0 - hx 0 1 0 0 0 0 0 0 0 0 - hx 0 0 0 0 1 0 0 0 0 0,
    by linear_combination hx 0 1 0 0 0 1 0 0 0 0 - hx 0 1 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 1 0 0 0 0,
    by linear_combination hx 0 1 0 0 0 0 1 0 0 0 - hx 0 1 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 1 0 0 0,
    by linear_combination hx 0 1 0 0 0 0 0 1 0 0 - hx 0 1 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 1 0 0,
    by linear_combination hx 0 1 0 0 0 0 0 0 1 0 - hx 0 1 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 1 0,
    by linear_combination hx 0 1 0 0 0 0 0 0 0 1 - hx 0 1 0 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 0 1,
    by linear_combination hx 0 0 1 1 0 0 0 0 0 0 - hx 0 0 1 0 0 0 0 0 0 0 - hx 0 0 0 1 0 0 0 0 0 0,
    by linear_combination hx 0 0 1 0 1 0 0 0 0 0 - hx 0 0 1 0 0 0 0 0 0 0 - hx 0 0 0 0 1 0 0 0 0 0⟩

theorem quad_eqs2 (hx : QuadHx ρ κ c) :
    (c 0 2) - (c 2 5)*κ = 0 ∧
    (c 0 5) + (c 0 6) + (c 0 7) - (c 2 6)*κ = 0 ∧
    (c 0 4) + (c 0 8) - (c 2 7)*κ = 0 ∧
    (c 0 3) + (c 0 9) - (c 2 8)*κ = 0 ∧
    (c 0 6)*ρ - (c 2 9)*κ = 0 ∧
    (c 5 6)*ρ^2 = 0 ∧
    -(c 1 5)*ρ - (c 1 6)*ρ - (c 3 4)*κ = 0 ∧
    -(c 2 5)*ρ - (c 2 6)*ρ - (c 3 5)*κ = 0 ∧
    -(c 3 6)*κ - 2*(c 5 6)*ρ - (c 5 7)*ρ - (c 6 7)*ρ = 0 ∧
    -(c 3 7)*κ - (c 4 5)*ρ - (c 4 6)*ρ - (c 5 8)*ρ - (c 6 8)*ρ = 0 := by
  unfold QuadHx at hx
  exact ⟨by linear_combination hx 0 0 1 0 0 1 0 0 0 0 - hx 0 0 1 0 0 0 0 0 0 0 - hx 0 0 0 0 0 1 0 0 0 0,
    by linear_combination hx 0 0 1 0 0 0 1 0 0 0 - hx 0 0 1 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 1 0 0 0,
    by linear_combination hx 0 0 1 0 0 0 0 1 0 0 - hx 0 0 1 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 1 0 0,
    by linear_combination hx 0 0 1 0 0 0 0 0 1 0 - hx 0 0 1 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 1 0,
    by linear_combination hx 0 0 1 0 0 0 0 0 0 1 - hx 0 0 1 0 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 0 1,
    by linear_combination hx 0 0 0 1 0 0 0 0 0 0,
    by linear_combination hx 0 0 0 1 1 0 0 0 0 0 - hx 0 0 0 1 0 0 0 0 0 0 - hx 0 0 0 0 1 0 0 0 0 0,
    by linear_combination hx 0 0 0 1 0 1 0 0 0 0 - hx 0 0 0 1 0 0 0 0 0 0 - hx 0 0 0 0 0 1 0 0 0 0,
    by linear_combination hx 0 0 0 1 0 0 1 0 0 0 - hx 0 0 0 1 0 0 0 0 0 0 - hx 0 0 0 0 0 0 1 0 0 0,
    by linear_combination hx 0 0 0 1 0 0 0 1 0 0 - hx 0 0 0 1 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 1 0 0⟩

theorem quad_eqs3 (hx : QuadHx ρ κ c) :
    -(c 3 5)*ρ - (c 3 6)*ρ - (c 3 8)*κ - (c 5 9)*ρ - (c 6 9)*ρ = 0 ∧
    -(c 3 9)*κ - (c 5 6)*ρ^2 = 0 ∧
    (c 1 2) - (c 4 5)*κ = 0 ∧
    (c 1 5) + (c 1 6) + (c 1 7) - (c 4 6)*κ = 0 ∧
    (c 1 4) + (c 1 8) - (c 4 7)*κ = 0 ∧
    (c 1 3) + (c 1 9) - (c 4 8)*κ = 0 ∧
    (c 1 6)*ρ - (c 4 9)*κ = 0 ∧
    (c 2 5) + (c 2 6) + (c 2 7) - (c 5 6)*κ = 0 ∧
    (c 2 4) + (c 2 8) - (c 5 7)*κ = 0 ∧
    (c 2 3) + (c 2 9) - (c 5 8)*κ = 0 := by
  unfold QuadHx at hx
  exact ⟨by linear_combination hx 0 0 0 1 0 0 0 0 1 0 - hx 0 0 0 1 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 1 0,
    by linear_combination hx 0 0 0 1 0 0 0 0 0 1 - hx 0 0 0 1 0 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 0 1,
    by linear_combination hx 0 0 0 0 1 1 0 0 0 0 - hx 0 0 0 0 1 0 0 0 0 0 - hx 0 0 0 0 0 1 0 0 0 0,
    by linear_combination hx 0 0 0 0 1 0 1 0 0 0 - hx 0 0 0 0 1 0 0 0 0 0 - hx 0 0 0 0 0 0 1 0 0 0,
    by linear_combination hx 0 0 0 0 1 0 0 1 0 0 - hx 0 0 0 0 1 0 0 0 0 0 - hx 0 0 0 0 0 0 0 1 0 0,
    by linear_combination hx 0 0 0 0 1 0 0 0 1 0 - hx 0 0 0 0 1 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 1 0,
    by linear_combination hx 0 0 0 0 1 0 0 0 0 1 - hx 0 0 0 0 1 0 0 0 0 0 - hx 0 0 0 0 0 0 0 0 0 1,
    by linear_combination hx 0 0 0 0 0 1 1 0 0 0 - hx 0 0 0 0 0 1 0 0 0 0 - hx 0 0 0 0 0 0 1 0 0 0,
    by linear_combination hx 0 0 0 0 0 1 0 1 0 0 - hx 0 0 0 0 0 1 0 0 0 0 - hx 0 0 0 0 0 0 0 1 0 0,
    by linear_combination hx 0 0 0 0 0 1 0 0 1 0 - hx 0 0 0 0 0 1 0 0 0 0 - hx 0 0 0 0 0 0 0 0 1 0⟩

theorem quad_eqs4 (hx : QuadHx ρ κ c) :
    (c 2 6)*ρ - (c 5 9)*κ = 0 ∧
    (c 5 6) + (c 5 7) + (c 6 7) = 0 ∧
    (c 4 5) + (c 4 6) + (c 4 7) + (c 5 8) - (c 6 7)*κ + (c 6 8) + (c 7 8) = 0 ∧
    (c 3 5) + (c 3 6) + (c 3 7) + (c 5 9) - (c 6 8)*κ + (c 6 9) + (c 7 9) = 0 ∧
    (c 5 6)*ρ + (c 6 7)*ρ - (c 6 9)*κ = 0 ∧
    (c 4 8) = 0 ∧
    (c 3 4) + (c 3 8) + (c 4 9) - (c 7 8)*κ + (c 8 9) = 0 ∧
    (c 4 6)*ρ + (c 6 8)*ρ - (c 7 9)*κ = 0 ∧
    (c 3 9) = 0 ∧
    (c 3 6)*ρ + (c 6 9)*ρ - (c 8 9)*κ = 0 := by
  unfold QuadHx at hx
  exact ⟨by linear_combination hx 0 0 0 0 0 1 0 0 0 1 - hx 0 0 0 0 0 1 0 0 0 0 - hx 0 0 0 0 0 0 0 0 0 1,
    by linear_combination hx 0 0 0 0 0 0 1 0 0 0,
    by linear_combination hx 0 0 0 0 0 0 1 1 0 0 - hx 0 0 0 0 0 0 1 0 0 0 - hx 0 0 0 0 0 0 0 1 0 0,
    by linear_combination hx 0 0 0 0 0 0 1 0 1 0 - hx 0 0 0 0 0 0 1 0 0 0 - hx 0 0 0 0 0 0 0 0 1 0,
    by linear_combination hx 0 0 0 0 0 0 1 0 0 1 - hx 0 0 0 0 0 0 1 0 0 0 - hx 0 0 0 0 0 0 0 0 0 1,
    by linear_combination hx 0 0 0 0 0 0 0 1 0 0,
    by linear_combination hx 0 0 0 0 0 0 0 1 1 0 - hx 0 0 0 0 0 0 0 1 0 0 - hx 0 0 0 0 0 0 0 0 1 0,
    by linear_combination hx 0 0 0 0 0 0 0 1 0 1 - hx 0 0 0 0 0 0 0 1 0 0 - hx 0 0 0 0 0 0 0 0 0 1,
    by linear_combination hx 0 0 0 0 0 0 0 0 1 0,
    by linear_combination hx 0 0 0 0 0 0 0 0 1 1 - hx 0 0 0 0 0 0 0 0 1 0 - hx 0 0 0 0 0 0 0 0 0 1⟩

/-- The seed `c 6 7` of the reduced system satisfies `(κ⁷ - ρ⁶) c 6 7 = 0`. -/
theorem quad_seed (hκ : κ ≠ 0)
    (R01 : -(c 6 7)*κ^11*ρ^3 + (c 6 7)*κ^9*ρ^6 - (c 6 7)*κ^8*ρ^6 + 2*(c 6 7)*κ^7*ρ^7 - (c 6 7)*κ^6*ρ^7 + (c 6 7)*κ^4*ρ^9 - (c 6 7)*ρ^13 - (c 7 8)*κ^15 - (c 7 8)*κ^13*ρ + (c 7 8)*κ^11*ρ^4 + (c 7 8)*κ^9*ρ^5 + (c 7 9)*κ^11*ρ^4 - (c 7 9)*κ^7*ρ^6 = 0)
    (R14 : -(c 6 7)*κ^8 - (c 6 7)*κ^7*ρ + (c 6 7)*κ*ρ^6 + (c 6 7)*ρ^7 = 0)
    (R46 : (c 6 7)*κ^13*ρ^2 + (c 6 7)*κ^11*ρ^3 - (c 6 7)*κ^9*ρ^6 + (c 6 7)*κ^8*ρ^6 - 2*(c 6 7)*κ^7*ρ^7 - (c 6 7)*κ^6*ρ^8 + (c 6 7)*κ^6*ρ^7 - (c 6 7)*κ^4*ρ^9 + (c 6 7)*ρ^13 + (c 7 8)*κ^15 + (c 7 8)*κ^13*ρ - (c 7 8)*κ^11*ρ^4 - (c 7 8)*κ^9*ρ^5 - (c 7 9)*κ^11*ρ^4 + (c 7 9)*κ^7*ρ^6 = 0) :
    (κ ^ 7 - ρ ^ 6) * c 6 7 = 0 := by
  have H : κ ^ 8 * ((κ ^ 7 - ρ ^ 6) * c 6 7) = 0 := by
    linear_combination (1) * R01 + (-κ^7 + κ^6*ρ) * R14 + (1) * R46
  exact cancel_left_of_ne (pow_ne_zero 8 hκ) H

/-- With `c 6 7 = 0`, the reduced system forces `c 7 8 = c 7 9 = 0`. -/
theorem quad_free (hρ : ρ ≠ 0) (hκ : κ ≠ 0) (hr6 : ρ ^ 6 ≠ 1) (hr5 : ρ ^ 5 ≠ -1)
    (R23' : (c 7 8)*κ^10 - (c 7 8)*κ^9*ρ^2 + (c 7 8)*κ^9*ρ - (c 7 8)*κ^7*ρ^3 + (c 7 9)*κ^10 - (c 7 9)*κ^8*ρ^2 = 0)
    (R26' : -(c 7 8)*κ^16 + (c 7 8)*κ^15*ρ^2 - (c 7 8)*κ^14*ρ^2 + (c 7 8)*κ^13*ρ^4 + (c 7 8)*κ^13*ρ^2 - (c 7 8)*κ^9*ρ^6 + (c 7 9)*κ^12*ρ^4 - (c 7 9)*κ^11*ρ^5 - (c 7 9)*κ^9*ρ^6 + (c 7 9)*κ^7*ρ^7 = 0)
    (R37' : (c 7 8)*κ^9 - (c 7 8)*κ^2*ρ^6 = 0)
    (R46' : (c 7 8)*κ^15 + (c 7 8)*κ^13*ρ - (c 7 8)*κ^11*ρ^4 - (c 7 8)*κ^9*ρ^5 - (c 7 9)*κ^11*ρ^4 + (c 7 9)*κ^7*ρ^6 = 0) :
    c 7 8 = 0 ∧ c 7 9 = 0 := by
  have hD1 : ρ ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr hr6
  have hD2 : ρ ^ 4 - ρ ^ 3 + ρ ^ 2 - ρ + 1 ≠ 0 := fun h0 ↦ hr5 (by linear_combination (ρ + 1) * h0)
  have hD : (ρ ^ 6 - 1) * (ρ ^ 4 - ρ ^ 3 + ρ ^ 2 - ρ + 1) * ρ ^ 10 * κ ^ 10 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD1 hD2) (pow_ne_zero _ hρ)) (pow_ne_zero _ hκ)
  exact ⟨cancel_left_of_ne hD (by linear_combination (-κ^8*ρ^12 + κ^8*ρ^8 + κ^8*ρ^6 - κ^7*ρ^12 - κ^7*ρ^11 - κ^7*ρ^10 - κ^7*ρ^9 - κ^7*ρ^7 + κ^6*ρ^14 + κ^6*ρ^13 + κ^6*ρ^12 - κ^6*ρ^8 - κ^6*ρ^7 - κ^6*ρ^6 + κ^5*ρ^14 + 2*κ^5*ρ^13 + 3*κ^5*ρ^12 + 2*κ^5*ρ^11 + 2*κ^5*ρ^10 + κ^5*ρ^9 - κ^5*ρ^6 - κ^4*ρ^15 - κ^4*ρ^13 - 3*κ^4*ρ^12 + 2*κ^4*ρ^11 + κ^4*ρ^10 + 3*κ^4*ρ^9 + 6*κ^4*ρ^8 + 3*κ^4*ρ^7 + 5*κ^4*ρ^6 - κ^3*ρ^16 - κ^3*ρ^14 + κ^3*ρ^13 + κ^3*ρ^11 + κ^3*ρ^10 + κ^3*ρ^9 + κ^3*ρ^8 - κ^2*ρ^16 - 2*κ^2*ρ^15 - 3*κ^2*ρ^14 - κ^2*ρ^13 - 2*κ^2*ρ^12 + κ^2*ρ^9 + κ^2*ρ^8 + κ*ρ^17 + κ*ρ^15 + 2*κ*ρ^14 - 2*κ*ρ^13 - 3*κ*ρ^12 - 3*κ*ρ^11 - 7*κ*ρ^10 - 3*κ*ρ^9 - 5*κ*ρ^8 + ρ^16 + ρ^14 - ρ^10) * R23' + (-κ^4*ρ^10 - κ^4*ρ^8 + κ^4*ρ^6 + 2*κ^4*ρ^4 + κ^4*ρ^2 - κ^3*ρ^10 - 2*κ^3*ρ^9 - 3*κ^3*ρ^8 - 2*κ^3*ρ^7 - κ^3*ρ^6 - κ^3*ρ^5 + κ^3*ρ^4 + κ^3*ρ^2 + κ^2*ρ^12 + κ^2*ρ^11 + 2*κ^2*ρ^10 + κ^2*ρ^9 + 3*κ^2*ρ^8 - 2*κ^2*ρ^7 - 3*κ^2*ρ^6 - 3*κ^2*ρ^5 - 7*κ^2*ρ^4 - 3*κ^2*ρ^3 - 5*κ^2*ρ^2 + κ*ρ^12 + κ*ρ^11 + 4*κ*ρ^10 + κ*ρ^9 + 3*κ*ρ^8 - κ*ρ^4 - ρ^13 - 2*ρ^11 - 2*ρ^10 + ρ^9 + 2*ρ^8 + 2*ρ^7 + 6*ρ^6 + 3*ρ^5 + 5*ρ^4) * R26' + (κ^13*ρ^8 - κ^13*ρ^4 - κ^13*ρ^2 + κ^12*ρ^8 + κ^12*ρ^7 + κ^12*ρ^6 + κ^12*ρ^5 + κ^12*ρ^3 - 2*κ^11*ρ^10 - κ^11*ρ^8 + κ^11*ρ^6 - κ^11*ρ^5 + 2*κ^11*ρ^4 + κ^11*ρ^2 + κ^10*ρ^12 - κ^10*ρ^11 - κ^10*ρ^10 - 3*κ^10*ρ^9 - 4*κ^10*ρ^8 - κ^10*ρ^7 - 3*κ^10*ρ^6 + κ^10*ρ^3 + κ^10*ρ^2 + κ^9*ρ^12 + 2*κ^9*ρ^11 + κ^9*ρ^10 + 3*κ^9*ρ^8 - 2*κ^9*ρ^7 - 3*κ^9*ρ^6 - 3*κ^9*ρ^5 - 7*κ^9*ρ^4 - 2*κ^9*ρ^3 - 5*κ^9*ρ^2 - κ^8*ρ^14 + κ^8*ρ^13 - 2*κ^8*ρ^10 + 3*κ^8*ρ^9 + 2*κ^8*ρ^8 - 2*κ^8*ρ^7 + 4*κ^8*ρ^6 - 5*κ^8*ρ^5 + 2*κ^8*ρ^4 - 5*κ^8*ρ^3 + κ^7*ρ^13 + κ^7*ρ^12 + 4*κ^7*ρ^11 + 3*κ^7*ρ^9 - 2*κ^7*ρ^5 - κ^6*ρ^14 - κ^6*ρ^12 - 2*κ^6*ρ^11 + 2*κ^6*ρ^10 + 3*κ^6*ρ^9 + 3*κ^6*ρ^8 + 7*κ^6*ρ^7 + 3*κ^6*ρ^6 + 5*κ^6*ρ^5 - κ^5*ρ^13 - κ^5*ρ^11 + κ^5*ρ^7) * R37' + (-κ^7*ρ^8 + κ^7*ρ^4 + κ^7*ρ^2 - κ^6*ρ^8 - κ^6*ρ^7 - κ^6*ρ^6 - κ^6*ρ^5 - κ^6*ρ^3 + κ^5*ρ^10 + κ^5*ρ^9 - κ^5*ρ^3 + κ^4*ρ^11 + κ^4*ρ^10 + 2*κ^4*ρ^9 + κ^4*ρ^8 + κ^4*ρ^6 - κ^4*ρ^5 + κ^4*ρ^4 - κ^4*ρ^3 + 2*κ^3*ρ^10 + 3*κ^3*ρ^9 + 2*κ^3*ρ^8 + κ^3*ρ^7 + κ^3*ρ^6 + κ^3*ρ^4 - κ^3*ρ^3 - κ^2*ρ^13 - κ^2*ρ^12 - 3*κ^2*ρ^11 - κ^2*ρ^10 - 4*κ^2*ρ^9 + κ^2*ρ^8 + 2*κ^2*ρ^7 + 2*κ^2*ρ^6 + 7*κ^2*ρ^5 + 3*κ^2*ρ^4 + 5*κ^2*ρ^3 - κ*ρ^13 - 4*κ*ρ^11 - 3*κ*ρ^9 - κ*ρ^6 + κ*ρ^5 + ρ^14 + 2*ρ^12 + 2*ρ^11 - ρ^10 - 2*ρ^9 - 2*ρ^8 - 6*ρ^7 - 3*ρ^6 - 5*ρ^5) * R46'),
    cancel_left_of_ne hD (by linear_combination (κ^8*ρ^12 - κ^8*ρ^8 + κ^8*ρ^7 - κ^8*ρ^6 + κ^8*ρ^5 - κ^7*ρ^14 + κ^7*ρ^13 + κ^7*ρ^11 - κ^6*ρ^14 - κ^6*ρ^12 + κ^6*ρ^11 + κ^6*ρ^8 + κ^6*ρ^6 - κ^6*ρ^5 - κ^5*ρ^14 - 2*κ^5*ρ^13 - 2*κ^5*ρ^12 - κ^5*ρ^11 - κ^5*ρ^10 - κ^5*ρ^5 + κ^4*ρ^15 - κ^4*ρ^14 + 3*κ^4*ρ^12 - 2*κ^4*ρ^11 - 3*κ^4*ρ^9 - 4*κ^4*ρ^8 + 2*κ^4*ρ^7 - 4*κ^4*ρ^6 + 5*κ^4*ρ^5 + κ^3*ρ^16 - κ^3*ρ^12 + κ^3*ρ^11 - 2*κ^3*ρ^10 + κ^3*ρ^9 - κ^3*ρ^8 + κ^3*ρ^7 - κ^2*ρ^18 + κ^2*ρ^17 - κ^2*ρ^16 + 3*κ^2*ρ^15 + κ^2*ρ^13 - κ^2*ρ^11 - κ^2*ρ^9 + κ^2*ρ^7 - κ*ρ^17 + κ*ρ^15 - 4*κ*ρ^14 + 3*κ*ρ^13 + 3*κ*ρ^11 + 4*κ*ρ^10 - 3*κ*ρ^9 + 4*κ*ρ^8 - 5*κ*ρ^7 - ρ^14 + ρ^13 + ρ^11) * R23' + (κ^4*ρ^10 + κ^4*ρ^8 - κ^4*ρ^6 + κ^4*ρ^5 - 2*κ^4*ρ^4 + 2*κ^4*ρ^3 - κ^4*ρ^2 + κ^4*ρ - κ^3*ρ^12 + κ^3*ρ^11 - κ^3*ρ^10 + 3*κ^3*ρ^9 + κ^3*ρ^8 + κ^3*ρ^7 - κ^3*ρ^5 + κ^3*ρ - κ^2*ρ^12 - κ^2*ρ^11 - 2*κ^2*ρ^10 + κ^2*ρ^9 - 4*κ^2*ρ^8 + 2*κ^2*ρ^7 + κ^2*ρ^6 + κ^2*ρ^5 + 5*κ^2*ρ^4 - 4*κ^2*ρ^3 + 4*κ^2*ρ^2 - 5*κ^2*ρ - 2*κ*ρ^11 - 2*κ*ρ^10 - κ*ρ^9 - κ*ρ^8 + κ*ρ^7 - κ*ρ^3 + ρ^13 + 3*ρ^10 - 2*ρ^9 - 2*ρ^7 - 4*ρ^6 + 2*ρ^5 - 4*ρ^4 + 5*ρ^3) * R26' + (-κ^13*ρ^8 + κ^13*ρ^4 - κ^13*ρ^3 + κ^13*ρ^2 - κ^13*ρ + κ^12*ρ^10 - κ^12*ρ^9 - κ^12*ρ^7 + 2*κ^11*ρ^10 - κ^11*ρ^9 + κ^11*ρ^8 - κ^11*ρ^7 - κ^11*ρ^6 + 2*κ^11*ρ^5 - 3*κ^11*ρ^4 + 2*κ^11*ρ^3 - 2*κ^11*ρ^2 + κ^11*ρ - 2*κ^10*ρ^12 + 3*κ^10*ρ^11 - κ^10*ρ^10 + 4*κ^10*ρ^9 + 2*κ^10*ρ^8 - κ^10*ρ^7 + 4*κ^10*ρ^6 - 4*κ^10*ρ^5 + 3*κ^10*ρ^4 - 2*κ^10*ρ^3 + κ^10*ρ^2 + κ^10*ρ + κ^9*ρ^14 - 2*κ^9*ρ^13 + 2*κ^9*ρ^12 - 4*κ^9*ρ^11 + 2*κ^9*ρ^10 + κ^9*ρ^9 - 4*κ^9*ρ^8 + 4*κ^9*ρ^7 - κ^9*ρ^6 + 4*κ^9*ρ^5 + 4*κ^9*ρ^4 - 4*κ^9*ρ^3 + 5*κ^9*ρ^2 - 5*κ^9*ρ - κ^8*ρ^12 - κ^8*ρ^11 + 5*κ^8*ρ^10 - 5*κ^8*ρ^9 - 3*κ^8*ρ^6 + 9*κ^8*ρ^5 - 8*κ^8*ρ^4 + 9*κ^8*ρ^3 - 5*κ^8*ρ^2 + κ^7*ρ^15 - κ^7*ρ^14 + κ^7*ρ^13 - 3*κ^7*ρ^12 - 2*κ^7*ρ^9 + 2*κ^7*ρ^8 - κ^7*ρ^7 + 2*κ^7*ρ^6 - κ^7*ρ^4 + κ^6*ρ^14 - κ^6*ρ^12 + 4*κ^6*ρ^11 - 3*κ^6*ρ^10 - 3*κ^6*ρ^8 - 4*κ^6*ρ^7 + 3*κ^6*ρ^6 - 4*κ^6*ρ^5 + 5*κ^6*ρ^4 + κ^5*ρ^11 - κ^5*ρ^10 - κ^5*ρ^8) * R37' + (κ^7*ρ^8 - κ^7*ρ^4 + κ^7*ρ^3 - κ^7*ρ^2 + κ^7*ρ - κ^6*ρ^10 + κ^6*ρ^9 + κ^6*ρ^7 - κ^5*ρ^10 + κ^5*ρ^7 + κ^5*ρ^3 - κ^4*ρ^11 - 2*κ^4*ρ^10 - κ^4*ρ^9 - κ^4*ρ^8 + κ^4*ρ^7 - 2*κ^4*ρ^6 + κ^4*ρ^5 - 2*κ^4*ρ^4 + κ^4*ρ^3 - κ^4*ρ^2 + κ^3*ρ^13 - κ^3*ρ^12 + κ^3*ρ^11 - 4*κ^3*ρ^10 - κ^3*ρ^9 - 2*κ^3*ρ^8 - κ^3*ρ^5 - κ^3*ρ^4 - κ^3*ρ^2 + κ^2*ρ^13 + κ^2*ρ^12 + 3*κ^2*ρ^11 - 2*κ^2*ρ^10 + 5*κ^2*ρ^9 - 2*κ^2*ρ^8 - κ^2*ρ^6 - 6*κ^2*ρ^5 + 4*κ^2*ρ^4 - 4*κ^2*ρ^3 + 5*κ^2*ρ^2 + 2*κ*ρ^12 + 2*κ*ρ^11 + 2*κ*ρ^9 - κ*ρ^8 + κ*ρ^7 + κ*ρ^4 - ρ^14 - 3*ρ^11 + 2*ρ^10 + 2*ρ^8 + 4*ρ^7 - 2*ρ^6 + 4*ρ^5 - 5*ρ^4) * R46')⟩

set_option maxHeartbeats 800000 in
/-- The degree-two system, solved: the seed `c 6 7` satisfies `(κ⁷ - ρ⁶) c 6 7 = 0`, and a solution
with `c 6 7 = 0` vanishes. -/
theorem quad_core [CharZero K] (hρ : ρ ≠ 0) (hκ : κ ≠ 0) (hr6 : ρ ^ 6 ≠ 1) (hr5 : ρ ^ 5 ≠ -1)
    (hx : QuadHx ρ κ c) :
    (κ ^ 7 - ρ ^ 6) * c 6 7 = 0 ∧ (c 6 7 = 0 → quad c = 0) := by
  obtain ⟨e00, e01, e02, e03, e04, e05, e06, e07, e08, e09⟩ := quad_eqs0 hx
  obtain ⟨e12, e13, e14, e15, e16, e17, e18, e19, e23, e24⟩ := quad_eqs1 hx
  obtain ⟨e25, e26, e27, e28, e29, e33, e34, e35, e36, e37⟩ := quad_eqs2 hx
  obtain ⟨e38, e39, e45, e46, e47, e48, e49, e56, e57, e58⟩ := quad_eqs3 hx
  obtain ⟨e59, e66, e67, e68, e69, e77, e78, e79, e88, e89⟩ := quad_eqs4 hx
  have s36 : c 3 6 = 0 := by
    have H : (ρ^3) * (c 3 6) = 0 := by
      linear_combination (1) * e00
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ] : (ρ^3 : K) ≠ 0) H)
  have s56 : c 5 6 = 0 := by
    have H : (ρ^2) * (c 5 6) = 0 := by
      linear_combination (1) * e33
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ] : (ρ^2 : K) ≠ 0) H)
  have s48 : c 4 8 = 0 := by
    linear_combination (1) * e77
  have s39 : c 3 9 = 0 := by
    linear_combination (1) * e88
  have s09 : -1 * c 0 9 = 0 := by
    have H : (κ) * (-1 * c 0 9) = 0 := by
      linear_combination (1) * e09 + (ρ^2) * s36
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hκ] : (κ : K) ≠ 0) H)
  have s17 : -1 * c 1 7 = 0 := by
    have H : (κ) * (-1 * c 1 7) = 0 := by
      linear_combination (1) * e17 + (ρ) * s48
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hκ] : (κ : K) ≠ 0) H)
  have s57 : c 5 7 = -(c 6 7) := by
    linear_combination (1) * e66 + (-1) * s56
  have s69 : -κ * c 6 9 = -(c 6 7)*ρ := by
    linear_combination (1) * e69 + (-ρ) * s56
  have s08 : κ^2 * c 0 8 = -(c 6 7)*ρ^3 := by
    linear_combination (-κ) * e08 + (-κ*ρ^2) * s36 + (-κ*ρ) * s39 + (ρ^2) * s69
  have s89 : κ^2 * c 8 9 = (c 6 7)*ρ^2 := by
    linear_combination (-κ) * e89 + (κ*ρ) * s36 + (-ρ) * s69
  have s13 : c 1 3 = -(c 1 9) := by
    linear_combination (1) * e48 + (κ) * s48
  have s01 : c 0 1 = (c 2 4)*κ := by
    linear_combination (1) * e24
  have s02 : c 0 2 = (c 2 5)*κ := by
    linear_combination (1) * e25
  have s12 : c 1 2 = (c 4 5)*κ := by
    linear_combination (1) * e45
  have s03 : -1 * c 0 3 = -(c 2 8)*κ := by
    linear_combination (-1) * e28 + (-1) * s09
  have s06 : ρ * c 0 6 = (c 2 9)*κ := by
    linear_combination (1) * e29
  have s16 : ρ * c 1 6 = (c 4 9)*κ := by
    linear_combination (1) * e49
  have s26 : ρ * c 2 6 = (c 5 9)*κ := by
    linear_combination (1) * e59
  have s15 : -κ * c 1 5 = (c 2 4)*ρ := by
    linear_combination (1) * e15
  have s04 : -ρ * c 0 4 = (c 4 5)*κ^2 := by
    linear_combination (1) * e12 + (κ) * s12
  have s19 : -κ * c 1 9 = (c 4 6)*ρ^2 := by
    linear_combination (1) * e19
  have s45 : -1 * c 4 5 = 0 := by
    have H : (κ*ρ^2) * (-1 * c 4 5) = 0 := by
      linear_combination (-κ) * e13 + (-κ^2) * s13 + (-κ) * s19
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ, hκ] : (κ*ρ^2 : K) ≠ 0) H)
  have s27 : -κ^3 * c 2 7 = (c 6 7)*ρ^3 := by
    have H : (ρ) * (-κ^3 * c 2 7 - ((c 6 7)*ρ^3)) = 0 := by
      linear_combination (κ^2*ρ) * e27 + (-ρ) * s08 + (κ^2) * s04 + (-κ^4) * s45
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ] : (ρ : K) ≠ 0) H)
  have s24 : c 2 4 = -(c 2 8) - (c 6 7)*κ := by
    linear_combination (1) * e57 + (κ) * s57
  have s28 : κ^2 * c 2 8 = (c 3 5)*ρ^2 := by
    linear_combination (-1) * e03 + (ρ^2) * s36 + (ρ^3) * s56 + (κ) * s03
  have s46 : ρ^2 * c 4 6 = -(c 4 9)*κ^2 := by
    have H : (ρ^3) * (ρ^2 * c 4 6 - (-(c 4 9)*κ^2)) = 0 := by
      linear_combination (-κ*ρ^2) * e04 + (-κ*ρ^3) * s13 + (-κ*ρ^3) * s16 + (κ^2*ρ) * s04 + (-ρ^3) * s19 + (-κ^4*ρ) * s45
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ] : (ρ^3 : K) ≠ 0) H)
  have s47 : c 4 7 = 0 := by
    have H : (ρ^4) * (c 4 7) = 0 := by
      linear_combination (-ρ^3) * e16 + (-κ*ρ^2) * s16 + (ρ^4) * s45 + (-ρ^2) * s46
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ] : (ρ^4 : K) ≠ 0) H)
  have s14 : c 1 4 = -(c 1 8) := by
    linear_combination (1) * e47 + (κ) * s47
  have s25 : -κ^3*ρ * c 2 5 = (c 5 9)*κ^4 - (c 6 7)*ρ^4 := by
    linear_combination (-κ^3*ρ) * e56 + (-κ^4*ρ) * s56 + (κ^3) * s26 + (-ρ) * s27
  have s35 : κ^4 * c 3 5 = -(c 6 7)*ρ^4 := by
    have H : (ρ^2) * (κ^4 * c 3 5 - (-(c 6 7)*ρ^4)) = 0 := by
      linear_combination (-κ^3*ρ^2) * e35 + (-κ^3*ρ^2) * s26 + (ρ^2) * s25
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ] : (ρ^2 : K) ≠ 0) H)
  have s34 : κ^8 * c 3 4 = -(c 4 9)*κ^8 - (c 6 7)*κ^7*ρ^2 + (c 6 7)*ρ^8 := by
    have H : (ρ) * (κ^8 * c 3 4 - (-(c 4 9)*κ^8 - (c 6 7)*κ^7*ρ^2 + (c 6 7)*ρ^8)) = 0 := by
      linear_combination (-κ^7*ρ) * e34 + (-κ^7*ρ) * s16 + (κ^6*ρ^2) * s15 + (κ^6*ρ^3) * s24 + (-κ^4*ρ^3) * s28 + (-ρ^5) * s35
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ] : (ρ : K) ≠ 0) H)
  have s18 : -κ^9 * c 1 8 = -(c 6 7)*κ^7*ρ^3 + (c 6 7)*ρ^9 := by
    linear_combination (κ^8) * e18 + (ρ) * s34
  have s38 : κ^5 * c 3 8 = -(c 5 9)*κ^4*ρ - (c 6 7)*κ^3*ρ^2 + (c 6 7)*ρ^5 := by
    have H : (κ) * (κ^5 * c 3 8 - (-(c 5 9)*κ^4*ρ - (c 6 7)*κ^3*ρ^2 + (c 6 7)*ρ^5)) = 0 := by
      linear_combination (-κ^5) * e38 + (-κ^5*ρ) * s36 + (κ^4*ρ) * s69 + (-κ*ρ) * s35
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hκ] : (κ : K) ≠ 0) H)
  have s29 : -κ^6*ρ^2 * c 2 9 = -(c 5 9)*κ^8 + (c 6 7)*κ^4*ρ^4 - (c 6 7)*ρ^8 := by
    have H : (κ^4*ρ) * (-κ^6*ρ^2 * c 2 9 - (-(c 5 9)*κ^8 + (c 6 7)*κ^4*ρ^4 - (c 6 7)*ρ^8)) = 0 := by
      linear_combination (κ^9*ρ^2) * e02 + (κ^10*ρ^2) * s02 + (-κ^9*ρ^3) * s03 + (κ^9*ρ^3) * s06 + (κ^8*ρ^3) * s28 + (-κ^8*ρ) * s25 + (κ^4*ρ^5) * s35
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ, hκ] : (κ^4*ρ : K) ≠ 0) H)
  have s37 : ρ^4 * c 3 7 = -(c 5 9)*κ^4 - (c 6 7)*ρ^5 + (c 6 7)*ρ^4 := by
    have H : (κ^10) * (ρ^4 * c 3 7 - (-(c 5 9)*κ^4 - (c 6 7)*ρ^5 + (c 6 7)*ρ^4)) = 0 := by
      linear_combination (-κ^10*ρ^3) * e06 + (-κ^10*ρ^4) * s36 + (-κ^10*ρ^5) * s56 + (-κ^11*ρ^2) * s06 + (-κ^6*ρ^4) * s35 + (κ^6) * s29
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hκ] : (κ^10 : K) ≠ 0) H)
  have s59 : -κ^7*ρ * c 5 9 = (c 6 7)*κ^7*ρ^2 - (c 6 7)*κ^3*ρ^5 - (c 6 7)*ρ^8 + (c 7 8)*κ^9 := by
    have H : (κ^7) * (-κ^7*ρ * c 5 9 - ((c 6 7)*κ^7*ρ^2 - (c 6 7)*κ^3*ρ^5 - (c 6 7)*ρ^8 + (c 7 8)*κ^9)) = 0 := by
      linear_combination (κ^15) * e78 + (-κ^13) * s89 + (-κ^7) * s34 + (-κ^10) * s38
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hκ] : (κ^7 : K) ≠ 0) H)
  have s49 : -κ^2 * c 4 9 = -(c 6 8)*ρ^2 + (c 7 9)*κ*ρ := by
    have H : (ρ) * (-κ^2 * c 4 9 - (-(c 6 8)*ρ^2 + (c 7 9)*κ*ρ)) = 0 := by
      linear_combination (ρ^2) * e79 + (-ρ) * s46
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ] : (ρ : K) ≠ 0) H)
  have s58 : ρ * c 5 8 = (c 6 7)*κ*ρ - (c 7 8)*ρ - (c 7 9)*κ := by
    have H : (κ^2*ρ) * (ρ * c 5 8 - ((c 6 7)*κ*ρ - (c 7 8)*ρ - (c 7 9)*κ)) = 0 := by
      linear_combination (κ^2*ρ^2) * e67 + (κ^2*ρ^2) * s45 + (-κ^2) * s46 + (-κ^2*ρ^2) * s47 + (-κ^2) * s49
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ, hκ] : (κ^2*ρ : K) ≠ 0) H)
  have s05 : κ^7 * c 0 5 = -(c 2 3)*κ^6*ρ + (c 6 7)*κ^7*ρ^2 - (c 6 7)*κ^3*ρ^5 - (c 6 7)*ρ^8 + (c 7 8)*κ^9 := by
    have H : (κ*ρ^2) * (κ^7 * c 0 5 - (-(c 2 3)*κ^6*ρ + (c 6 7)*κ^7*ρ^2 - (c 6 7)*κ^3*ρ^5 - (c 6 7)*ρ^8 + (c 7 8)*κ^9)) = 0 := by
      linear_combination (-κ^7*ρ^2) * e05 + (-κ^7*ρ^3) * s26 + (κ*ρ^2) * s59
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ, hκ] : (κ*ρ^2 : K) ≠ 0) H)
  have s23 : κ^6*ρ^3 * c 2 3 = (c 6 7)*κ^8*ρ^3 + (c 6 7)*κ^8*ρ^2 - (c 6 7)*κ*ρ^8 - (c 6 7)*ρ^9 + (c 7 8)*κ^10 - (c 7 8)*κ^7*ρ^3 - (c 7 9)*κ^8*ρ^2 := by
    have H : (κ^7*ρ) * (κ^6*ρ^3 * c 2 3 - ((c 6 7)*κ^8*ρ^3 + (c 6 7)*κ^8*ρ^2 - (c 6 7)*κ*ρ^8 - (c 6 7)*ρ^9 + (c 7 8)*κ^10 - (c 7 8)*κ^7*ρ^3 - (c 7 9)*κ^8*ρ^2)) = 0 := by
      linear_combination (κ^13*ρ^4) * e58 + (κ^7*ρ^2) * s29 + (κ^8*ρ) * s59 + (κ^14*ρ^3) * s58
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ, hκ] : (κ^7*ρ : K) ≠ 0) H)
  have s68 : -κ^8*ρ^5 * c 6 8 = -(c 6 7)*κ^11*ρ^2 + 2*(c 6 7)*κ^7*ρ^6 - (c 6 7)*κ^6*ρ^6 + (c 6 7)*κ^4*ρ^8 - (c 6 7)*ρ^12 - (c 7 8)*κ^13 + (c 7 8)*κ^9*ρ^4 - (c 7 9)*κ^7*ρ^5 := by
    have H : (κ^5) * (-κ^8*ρ^5 * c 6 8 - (-(c 6 7)*κ^11*ρ^2 + 2*(c 6 7)*κ^7*ρ^6 - (c 6 7)*κ^6*ρ^6 + (c 6 7)*κ^4*ρ^8 - (c 6 7)*ρ^12 - (c 7 8)*κ^13 + (c 7 8)*κ^9*ρ^4 - (c 7 9)*κ^7*ρ^5)) = 0 := by
      linear_combination (κ^12*ρ^5) * e68 + (-κ^12*ρ^5) * s36 + (κ^11*ρ^5) * s69 + (-κ^8*ρ^5) * s35 + (-κ^12*ρ) * s37 + (-κ^9 + κ^5*ρ^4) * s59
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hκ] : (κ^5 : K) ≠ 0) H)
  have s07 : κ^11*ρ^2 * c 0 7 = (c 6 7)*κ^11*ρ^2 + (c 6 7)*κ^8*ρ^5 - 2*(c 6 7)*κ^7*ρ^6 + (c 6 7)*κ^6*ρ^6 - (c 6 7)*κ^4*ρ^8 + (c 6 7)*ρ^12 + (c 7 8)*κ^13 - (c 7 8)*κ^11*ρ^3 - (c 7 8)*κ^9*ρ^4 - (c 7 9)*κ^11*ρ^3 - (c 7 9)*κ^9*ρ^4 + (c 7 9)*κ^7*ρ^5 := by
    have H : (κ^20*ρ^6) * (κ^11*ρ^2 * c 0 7 - ((c 6 7)*κ^11*ρ^2 + (c 6 7)*κ^8*ρ^5 - 2*(c 6 7)*κ^7*ρ^6 + (c 6 7)*κ^6*ρ^6 - (c 6 7)*κ^4*ρ^8 + (c 6 7)*ρ^12 + (c 7 8)*κ^13 - (c 7 8)*κ^11*ρ^3 - (c 7 8)*κ^9*ρ^4 - (c 7 9)*κ^11*ρ^3 - (c 7 9)*κ^9*ρ^4 + (c 7 9)*κ^7*ρ^5)) = 0 := by
      linear_combination (-κ^30*ρ^8) * e07 + (-κ^30*ρ^8) * s46 + (-κ^22*ρ^9) * s34 + (-κ^25*ρ^9) * s38 + (-κ^22*ρ^9) * s59 + (-κ^30*ρ^8 - κ^28*ρ^9) * s49 + (-κ^20*ρ^6) * s68
    exact sub_eq_zero.mp (by simpa using cancel_left_of_ne (by simp [hρ, hκ] : (κ^20*ρ^6 : K) ≠ 0) H)
  have R01 : -(c 6 7)*κ^11*ρ^3 + (c 6 7)*κ^9*ρ^6 - (c 6 7)*κ^8*ρ^6 + 2*(c 6 7)*κ^7*ρ^7 - (c 6 7)*κ^6*ρ^7 + (c 6 7)*κ^4*ρ^9 - (c 6 7)*ρ^13 - (c 7 8)*κ^15 - (c 7 8)*κ^13*ρ + (c 7 8)*κ^11*ρ^4 + (c 7 8)*κ^9*ρ^5 + (c 7 9)*κ^11*ρ^4 - (c 7 9)*κ^7*ρ^6 = 0 := by
    have H : (κ^14*ρ^5) * (-(c 6 7)*κ^11*ρ^3 + (c 6 7)*κ^9*ρ^6 - (c 6 7)*κ^8*ρ^6 + 2*(c 6 7)*κ^7*ρ^7 - (c 6 7)*κ^6*ρ^7 + (c 6 7)*κ^4*ρ^9 - (c 6 7)*ρ^13 - (c 7 8)*κ^15 - (c 7 8)*κ^13*ρ + (c 7 8)*κ^11*ρ^4 + (c 7 8)*κ^9*ρ^5 + (c 7 9)*κ^11*ρ^4 - (c 7 9)*κ^7*ρ^6) = 0 := by
      linear_combination (κ^24*ρ^7) * e01 + (κ^25*ρ^7) * s01 + (κ^26*ρ^7) * s24 + (-κ^24*ρ^7) * s28 + (-κ^24*ρ^8) * s46 + (-κ^20*ρ^9) * s35 + (-κ^16*ρ^9) * s34 + (-κ^24*ρ^8 - κ^22*ρ^9) * s49 + (-κ^16*ρ^5 - κ^14*ρ^6) * s68
    exact cancel_left_of_ne (by simp [hρ, hκ] : (κ^14*ρ^5 : K) ≠ 0) H
  have R14 : -(c 6 7)*κ^8 - (c 6 7)*κ^7*ρ + (c 6 7)*κ*ρ^6 + (c 6 7)*ρ^7 = 0 := by
    have H : (ρ^3) * (-(c 6 7)*κ^8 - (c 6 7)*κ^7*ρ + (c 6 7)*κ*ρ^6 + (c 6 7)*ρ^7) = 0 := by
      linear_combination (-κ^9) * e14 + (-κ^10 - κ^9*ρ) * s14 + (-κ - ρ) * s18
    exact cancel_left_of_ne (by simp [hρ] : (ρ^3 : K) ≠ 0) H
  have R23 : -(c 6 7)*κ^10*ρ + (c 6 7)*κ^8*ρ^3 + (c 6 7)*κ^8*ρ^2 - (c 6 7)*κ^7*ρ^4 + (c 6 7)*κ^3*ρ^7 - (c 6 7)*κ*ρ^8 + (c 6 7)*ρ^10 - (c 6 7)*ρ^9 + (c 7 8)*κ^10 - (c 7 8)*κ^9*ρ^2 + (c 7 8)*κ^9*ρ - (c 7 8)*κ^7*ρ^3 + (c 7 9)*κ^10 - (c 7 9)*κ^8*ρ^2 = 0 := by
    have H : (κ^19*ρ^6) * (-(c 6 7)*κ^10*ρ + (c 6 7)*κ^8*ρ^3 + (c 6 7)*κ^8*ρ^2 - (c 6 7)*κ^7*ρ^4 + (c 6 7)*κ^3*ρ^7 - (c 6 7)*κ*ρ^8 + (c 6 7)*ρ^10 - (c 6 7)*ρ^9 + (c 7 8)*κ^10 - (c 7 8)*κ^9*ρ^2 + (c 7 8)*κ^9*ρ - (c 7 8)*κ^7*ρ^3 + (c 7 9)*κ^10 - (c 7 9)*κ^8*ρ^2) = 0 := by
      linear_combination (κ^26*ρ^7) * e23 + (κ^26*ρ^7) * s06 + (-κ^21*ρ^5) * s29 + (-κ^22*ρ^4) * s59 + (κ^19*ρ^8) * s05 + (κ^21*ρ^4 - κ^19*ρ^6) * s23
    exact cancel_left_of_ne (by simp [hρ, hκ] : (κ^19*ρ^6 : K) ≠ 0) H
  have R26 : -(c 6 7)*κ^14*ρ^2 + (c 6 7)*κ^13*ρ^4 - (c 6 7)*κ^12*ρ^5 - (c 6 7)*κ^12*ρ^4 + (c 6 7)*κ^11*ρ^6 + (c 6 7)*κ^11*ρ^4 - (c 6 7)*κ^9*ρ^7 + (c 6 7)*κ^8*ρ^7 - (c 6 7)*κ^7*ρ^9 - (c 6 7)*κ^7*ρ^8 - (c 6 7)*κ^6*ρ^10 + (c 6 7)*κ^6*ρ^9 + (c 6 7)*κ^6*ρ^8 + (c 6 7)*κ^5*ρ^10 - (c 6 7)*κ^4*ρ^12 + (c 6 7)*κ^4*ρ^11 - (c 6 7)*κ^4*ρ^10 + (c 6 7)*ρ^14 - (c 7 8)*κ^16 + (c 7 8)*κ^15*ρ^2 - (c 7 8)*κ^14*ρ^2 + (c 7 8)*κ^13*ρ^4 + (c 7 8)*κ^13*ρ^2 - (c 7 8)*κ^9*ρ^6 + (c 7 9)*κ^12*ρ^4 - (c 7 9)*κ^11*ρ^5 - (c 7 9)*κ^9*ρ^6 + (c 7 9)*κ^7*ρ^7 = 0 := by
    have H : (κ^26*ρ^6) * (-(c 6 7)*κ^14*ρ^2 + (c 6 7)*κ^13*ρ^4 - (c 6 7)*κ^12*ρ^5 - (c 6 7)*κ^12*ρ^4 + (c 6 7)*κ^11*ρ^6 + (c 6 7)*κ^11*ρ^4 - (c 6 7)*κ^9*ρ^7 + (c 6 7)*κ^8*ρ^7 - (c 6 7)*κ^7*ρ^9 - (c 6 7)*κ^7*ρ^8 - (c 6 7)*κ^6*ρ^10 + (c 6 7)*κ^6*ρ^9 + (c 6 7)*κ^6*ρ^8 + (c 6 7)*κ^5*ρ^10 - (c 6 7)*κ^4*ρ^12 + (c 6 7)*κ^4*ρ^11 - (c 6 7)*κ^4*ρ^10 + (c 6 7)*ρ^14 - (c 7 8)*κ^16 + (c 7 8)*κ^15*ρ^2 - (c 7 8)*κ^14*ρ^2 + (c 7 8)*κ^13*ρ^4 + (c 7 8)*κ^13*ρ^2 - (c 7 8)*κ^9*ρ^6 + (c 7 9)*κ^12*ρ^4 - (c 7 9)*κ^11*ρ^5 - (c 7 9)*κ^9*ρ^6 + (c 7 9)*κ^7*ρ^7) = 0 := by
      linear_combination (κ^37*ρ^10) * e26 + (-κ^37*ρ^9) * s06 + (κ^38*ρ^9) * s26 + (κ^32*ρ^7) * s29 + (κ^33*ρ^6 - κ^32*ρ^8) * s59 + (-κ^30*ρ^10) * s05 + (κ^30*ρ^8) * s23 + (-κ^26*ρ^8) * s07
    exact cancel_left_of_ne (by simp [hρ, hκ] : (κ^26*ρ^6 : K) ≠ 0) H
  have R37 : (c 6 7)*κ^7*ρ^2 - (c 6 7)*ρ^8 + (c 7 8)*κ^9 - (c 7 8)*κ^2*ρ^6 = 0 := by
    have H : (κ^7*ρ^3) * ((c 6 7)*κ^7*ρ^2 - (c 6 7)*ρ^8 + (c 7 8)*κ^9 - (c 7 8)*κ^2*ρ^6) = 0 := by
      linear_combination (-κ^9*ρ^8) * e37 + (κ^9*ρ^9) * s45 + (-κ^9*ρ^7) * s46 + (-κ^10*ρ^4) * s37 + (-κ^7*ρ^3) * s59 + (-κ^9*ρ^7) * s49 + (-κ^9*ρ^8) * s58
    exact cancel_left_of_ne (by simp [hρ, hκ] : (κ^7*ρ^3 : K) ≠ 0) H
  have R46 : (c 6 7)*κ^13*ρ^2 + (c 6 7)*κ^11*ρ^3 - (c 6 7)*κ^9*ρ^6 + (c 6 7)*κ^8*ρ^6 - 2*(c 6 7)*κ^7*ρ^7 - (c 6 7)*κ^6*ρ^8 + (c 6 7)*κ^6*ρ^7 - (c 6 7)*κ^4*ρ^9 + (c 6 7)*ρ^13 + (c 7 8)*κ^15 + (c 7 8)*κ^13*ρ - (c 7 8)*κ^11*ρ^4 - (c 7 8)*κ^9*ρ^5 - (c 7 9)*κ^11*ρ^4 + (c 7 9)*κ^7*ρ^6 = 0 := by
    have H : (κ^8*ρ^3) * ((c 6 7)*κ^13*ρ^2 + (c 6 7)*κ^11*ρ^3 - (c 6 7)*κ^9*ρ^6 + (c 6 7)*κ^8*ρ^6 - 2*(c 6 7)*κ^7*ρ^7 - (c 6 7)*κ^6*ρ^8 + (c 6 7)*κ^6*ρ^7 - (c 6 7)*κ^4*ρ^9 + (c 6 7)*ρ^13 + (c 7 8)*κ^15 + (c 7 8)*κ^13*ρ - (c 7 8)*κ^11*ρ^4 - (c 7 8)*κ^9*ρ^5 - (c 7 9)*κ^11*ρ^4 + (c 7 9)*κ^7*ρ^6) = 0 := by
      linear_combination (κ^17*ρ^8) * e46 + (κ^17*ρ^8) * s17 + (-κ^17*ρ^7) * s16 + (κ^16*ρ^8) * s15 + (κ^16*ρ^9) * s24 + (-κ^14*ρ^9) * s28 + (κ^18*ρ^6) * s46 + (-κ^10*ρ^11) * s35 + (κ^18*ρ^6 + κ^16*ρ^7) * s49 + (κ^10*ρ^3 + κ^8*ρ^4) * s68
    exact cancel_left_of_ne (by simp [hρ, hκ] : (κ^8*ρ^3 : K) ≠ 0) H
  refine ⟨quad_seed hκ R01 R14 R46, fun z67 ↦ ?_⟩
  have R23' : (c 7 8)*κ^10 - (c 7 8)*κ^9*ρ^2 + (c 7 8)*κ^9*ρ - (c 7 8)*κ^7*ρ^3 + (c 7 9)*κ^10 - (c 7 9)*κ^8*ρ^2 = 0 := by linear_combination R23 - (-κ^10*ρ + κ^8*ρ^3 + κ^8*ρ^2 - κ^7*ρ^4 + κ^3*ρ^7 - κ*ρ^8 + ρ^10 - ρ^9) * z67
  have R26' : -(c 7 8)*κ^16 + (c 7 8)*κ^15*ρ^2 - (c 7 8)*κ^14*ρ^2 + (c 7 8)*κ^13*ρ^4 + (c 7 8)*κ^13*ρ^2 - (c 7 8)*κ^9*ρ^6 + (c 7 9)*κ^12*ρ^4 - (c 7 9)*κ^11*ρ^5 - (c 7 9)*κ^9*ρ^6 + (c 7 9)*κ^7*ρ^7 = 0 := by linear_combination R26 - (-κ^14*ρ^2 + κ^13*ρ^4 - κ^12*ρ^5 - κ^12*ρ^4 + κ^11*ρ^6 + κ^11*ρ^4 - κ^9*ρ^7 + κ^8*ρ^7 - κ^7*ρ^9 - κ^7*ρ^8 - κ^6*ρ^10 + κ^6*ρ^9 + κ^6*ρ^8 + κ^5*ρ^10 - κ^4*ρ^12 + κ^4*ρ^11 - κ^4*ρ^10 + ρ^14) * z67
  have R37' : (c 7 8)*κ^9 - (c 7 8)*κ^2*ρ^6 = 0 := by linear_combination R37 - (κ^7*ρ^2 - ρ^8) * z67
  have R46' : (c 7 8)*κ^15 + (c 7 8)*κ^13*ρ - (c 7 8)*κ^11*ρ^4 - (c 7 8)*κ^9*ρ^5 - (c 7 9)*κ^11*ρ^4 + (c 7 9)*κ^7*ρ^6 = 0 := by linear_combination R46 - (κ^13*ρ^2 + κ^11*ρ^3 - κ^9*ρ^6 + κ^8*ρ^6 - 2*κ^7*ρ^7 - κ^6*ρ^8 + κ^6*ρ^7 - κ^4*ρ^9 + ρ^13) * z67
  obtain ⟨z78, z79⟩ := quad_free hρ hκ hr6 hr5 R23' R26' R37' R46'
  have z07 : c 0 7 = 0 :=
    cancel_left_of_ne (g := κ^11*ρ^2) (by simp [hρ, hκ] : (κ^11*ρ^2 : K) ≠ 0) (by linear_combination s07 + (κ^11*ρ^2 + κ^8*ρ^5 - 2*κ^7*ρ^6 + κ^6*ρ^6 - κ^4*ρ^8 + ρ^12) * z67 + (κ^13 - κ^11*ρ^3 - κ^9*ρ^4) * z78 + (-κ^11*ρ^3 - κ^9*ρ^4 + κ^7*ρ^5) * z79)
  have z68 : c 6 8 = 0 :=
    cancel_left_of_ne (g := -κ^8*ρ^5) (by simp [hρ, hκ] : (-κ^8*ρ^5 : K) ≠ 0) (by linear_combination s68 + (-κ^11*ρ^2 + 2*κ^7*ρ^6 - κ^6*ρ^6 + κ^4*ρ^8 - ρ^12) * z67 + (-κ^13 + κ^9*ρ^4) * z78 + (-κ^7*ρ^5) * z79)
  have z23 : c 2 3 = 0 :=
    cancel_left_of_ne (g := κ^6*ρ^3) (by simp [hρ, hκ] : (κ^6*ρ^3 : K) ≠ 0) (by linear_combination s23 + (κ^8*ρ^3 + κ^8*ρ^2 - κ*ρ^8 - ρ^9) * z67 + (κ^10 - κ^7*ρ^3) * z78 + (-κ^8*ρ^2) * z79)
  have z05 : c 0 5 = 0 :=
    cancel_left_of_ne (g := κ^7) (by simp [hκ] : (κ^7 : K) ≠ 0) (by linear_combination s05 + (-κ^6*ρ) * z23 + (κ^7*ρ^2 - κ^3*ρ^5 - ρ^8) * z67 + (κ^9) * z78)
  have z58 : c 5 8 = 0 :=
    cancel_left_of_ne (g := ρ) (by simp [hρ] : (ρ : K) ≠ 0) (by linear_combination s58 + (κ*ρ) * z67 + (-ρ) * z78 + (-κ) * z79)
  have z49 : c 4 9 = 0 :=
    cancel_left_of_ne (g := -κ^2) (by simp [hκ] : (-κ^2 : K) ≠ 0) (by linear_combination s49 + (-ρ^2) * z68 + (κ*ρ) * z79)
  have z59 : c 5 9 = 0 :=
    cancel_left_of_ne (g := -κ^7*ρ) (by simp [hρ, hκ] : (-κ^7*ρ : K) ≠ 0) (by linear_combination s59 + (κ^7*ρ^2 - κ^3*ρ^5 - ρ^8) * z67 + (κ^9) * z78)
  have z37 : c 3 7 = 0 :=
    cancel_left_of_ne (g := ρ^4) (by simp [hρ] : (ρ^4 : K) ≠ 0) (by linear_combination s37 + (-κ^4) * z59 + (-ρ^5 + ρ^4) * z67)
  have z29 : c 2 9 = 0 :=
    cancel_left_of_ne (g := -κ^6*ρ^2) (by simp [hρ, hκ] : (-κ^6*ρ^2 : K) ≠ 0) (by linear_combination s29 + (-κ^8) * z59 + (κ^4*ρ^4 - ρ^8) * z67)
  have z38 : c 3 8 = 0 :=
    cancel_left_of_ne (g := κ^5) (by simp [hκ] : (κ^5 : K) ≠ 0) (by linear_combination s38 + (-κ^4*ρ) * z59 + (-κ^3*ρ^2 + ρ^5) * z67)
  have z18 : c 1 8 = 0 :=
    cancel_left_of_ne (g := -κ^9) (by simp [hκ] : (-κ^9 : K) ≠ 0) (by linear_combination s18 + (-κ^7*ρ^3 + ρ^9) * z67)
  have z34 : c 3 4 = 0 :=
    cancel_left_of_ne (g := κ^8) (by simp [hκ] : (κ^8 : K) ≠ 0) (by linear_combination s34 + (-κ^8) * z49 + (-κ^7*ρ^2 + ρ^8) * z67)
  have z35 : c 3 5 = 0 :=
    cancel_left_of_ne (g := κ^4) (by simp [hκ] : (κ^4 : K) ≠ 0) (by linear_combination s35 + (-ρ^4) * z67)
  have z25 : c 2 5 = 0 :=
    cancel_left_of_ne (g := -κ^3*ρ) (by simp [hρ, hκ] : (-κ^3*ρ : K) ≠ 0) (by linear_combination s25 + (κ^4) * z59 + (-ρ^4) * z67)
  have z14 : c 1 4 = 0 := by linear_combination s14 + (-1) * z18
  have z47 : c 4 7 = 0 := by linear_combination s47
  have z46 : c 4 6 = 0 :=
    cancel_left_of_ne (g := ρ^2) (by simp [hρ] : (ρ^2 : K) ≠ 0) (by linear_combination s46 + (-κ^2) * z49)
  have z28 : c 2 8 = 0 :=
    cancel_left_of_ne (g := κ^2) (by simp [hκ] : (κ^2 : K) ≠ 0) (by linear_combination s28 + (ρ^2) * z35)
  have z24 : c 2 4 = 0 := by linear_combination s24 + (-1) * z28 + (-κ) * z67
  have z27 : c 2 7 = 0 :=
    cancel_left_of_ne (g := -κ^3) (by simp [hκ] : (-κ^3 : K) ≠ 0) (by linear_combination s27 + (ρ^3) * z67)
  have z45 : c 4 5 = 0 :=
    cancel_left_of_ne (g := -1) (by simp [] : (-1 : K) ≠ 0) (by linear_combination s45)
  have z19 : c 1 9 = 0 :=
    cancel_left_of_ne (g := -κ) (by simp [hκ] : (-κ : K) ≠ 0) (by linear_combination s19 + (ρ^2) * z46)
  have z04 : c 0 4 = 0 :=
    cancel_left_of_ne (g := -ρ) (by simp [hρ] : (-ρ : K) ≠ 0) (by linear_combination s04 + (κ^2) * z45)
  have z15 : c 1 5 = 0 :=
    cancel_left_of_ne (g := -κ) (by simp [hκ] : (-κ : K) ≠ 0) (by linear_combination s15 + (ρ) * z24)
  have z26 : c 2 6 = 0 :=
    cancel_left_of_ne (g := ρ) (by simp [hρ] : (ρ : K) ≠ 0) (by linear_combination s26 + (κ) * z59)
  have z16 : c 1 6 = 0 :=
    cancel_left_of_ne (g := ρ) (by simp [hρ] : (ρ : K) ≠ 0) (by linear_combination s16 + (κ) * z49)
  have z06 : c 0 6 = 0 :=
    cancel_left_of_ne (g := ρ) (by simp [hρ] : (ρ : K) ≠ 0) (by linear_combination s06 + (κ) * z29)
  have z03 : c 0 3 = 0 :=
    cancel_left_of_ne (g := -1) (by simp [] : (-1 : K) ≠ 0) (by linear_combination s03 + (-κ) * z28)
  have z12 : c 1 2 = 0 := by linear_combination s12 + (κ) * z45
  have z02 : c 0 2 = 0 := by linear_combination s02 + (κ) * z25
  have z01 : c 0 1 = 0 := by linear_combination s01 + (κ) * z24
  have z13 : c 1 3 = 0 := by linear_combination s13 + (-1) * z19
  have z89 : c 8 9 = 0 :=
    cancel_left_of_ne (g := κ^2) (by simp [hκ] : (κ^2 : K) ≠ 0) (by linear_combination s89 + (ρ^2) * z67)
  have z08 : c 0 8 = 0 :=
    cancel_left_of_ne (g := κ^2) (by simp [hκ] : (κ^2 : K) ≠ 0) (by linear_combination s08 + (-ρ^3) * z67)
  have z69 : c 6 9 = 0 :=
    cancel_left_of_ne (g := -κ) (by simp [hκ] : (-κ : K) ≠ 0) (by linear_combination s69 + (-ρ) * z67)
  have z57 : c 5 7 = 0 := by linear_combination s57 + (-1) * z67
  have z17 : c 1 7 = 0 :=
    cancel_left_of_ne (g := -1) (by simp [] : (-1 : K) ≠ 0) (by linear_combination s17)
  have z09 : c 0 9 = 0 :=
    cancel_left_of_ne (g := -1) (by simp [] : (-1 : K) ≠ 0) (by linear_combination s09)
  have z39 : c 3 9 = 0 := by linear_combination s39
  have z48 : c 4 8 = 0 := by linear_combination s48
  have z56 : c 5 6 = 0 := by linear_combination s56
  have z36 : c 3 6 = 0 := by linear_combination s36
  simp only [quad, z01, z02, z03, z04, z05, z06, z07, z08, z09, z12, z13, z14, z15, z16, z17, z18, z19, z23, z24, z25, z26, z27, z28, z29, z34, z35, z36, z37, z38, z39, z45, z46, z47, z48, z49, z56, z57, z58, z59, z67, z68, z69, z78, z79, z89, map_zero, zero_mul, add_zero]

end DegreeTwo

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04
