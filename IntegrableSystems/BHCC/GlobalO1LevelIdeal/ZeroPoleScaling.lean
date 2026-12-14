module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.ZeroPoleComplete

/-!
# Zero-Regime Leading-Order 4-Variable Killers & `paFace` Scaling Parametrizations

This module provides the pure-algebraic (zero-matrix) machinery used by `ZeroPoleKillers.lean`
to unconditionally exclude Strata `(1, 2)` and `(2, 1)` across all degrees `d ≤ 16`:

1. **Section 1 (`GenericEvalHelpers`)**: polynomial non-vanishing on Zariski-open sets and
   cofinite univariate vanishing helpers over `[Infinite K]`.
2. **Section 2 (`FourVarKillers`)**: pure 4-variable polynomial cross-equation killers for
   degrees `d = 1`, `d = 2`, and `d = 3`, covering:
   - The **two-zero family** (subsuming both Case R5 `omit = 0` and the alternating vector
     `a = (t, -t, t, -t)` simultaneously!),
   - **Case R5 `omit = 4`** (`r = ![r₀, r₁, r₂, r₃, 0]`),
   - **Case R4** (`a` supported on `{0,1}`, `{1,2}`, or `{2,3}` via the 3-limit miracle plus
     a single `(y₃, y₄)` finite difference).
3. **Section 3 (`PaScalingParam`)**: unified linear parametrizations of the vanishing subspace
   of `paFace a` (splitting ALL 11 nonzero zero-sum support patterns of `a` into just two
   4-line pivot formulas `omit = 0` / `omit = 4`, the alternating vector, and the 3 rank-4
   pair subspaces `01, 12, 23`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

section GenericEvalHelpers

variable {K : Type*} [Field K]

/-- Over an infinite field, any nonzero multivariate polynomial has a non-vanishing evaluation. -/
theorem exists_eval_ne_zero [Infinite K] {σ : Type*} {f : MvPolynomial σ K} (hf : f ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval x f ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (MvPolynomial.funext fun x ↦ by simpa using h x)

/-- If a univariate polynomial over an infinite field vanishes outside a finite set, it is zero. -/
theorem poly_eq_zero_of_cofinite [Infinite K] {p : Polynomial K} (S : Finset K)
    (h : ∀ t : K, t ∉ S → p.eval t = 0) : p = 0 := by
  classical
  by_contra hne
  have hinf : ((Set.univ : Set K) \ (S : Set K)).Infinite :=
    Set.infinite_univ.sdiff S.finite_toSet
  have hsub : (Set.univ : Set K) \ (S : Set K) ⊆ (p.roots.toFinset : Set K) := fun t ht ↦ by
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact h t ht.2
  exact hinf ((p.roots.toFinset.finite_toSet).subset hsub)

/-- If a univariate polynomial over an infinite field vanishes on a cofinite set, its value at `0` is `0`. -/
theorem poly_eval_zero_of_cofinite [Infinite K] {p : Polynomial K} (S : Finset K)
    (h : ∀ t : K, t ∉ S → p.eval t = 0) : p.eval 0 = 0 := by
  rw [poly_eq_zero_of_cofinite S h, Polynomial.eval_zero]

/-- Two nonzero polynomials in `MvPolynomial σ K` have a common non-vanishing point. -/
theorem exists_eval_ne_zero_and [Infinite K] {σ : Type*} {f g : MvPolynomial σ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval x f ≠ 0 ∧ MvPolynomial.eval x g ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_eval_ne_zero (mul_ne_zero hf hg)
  rw [map_mul] at hx
  exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

/-- A finite list of nonzero polynomials in `MvPolynomial σ K` has a common non-vanishing point. -/
theorem exists_eval_forall_ne_zero [Infinite K] {σ ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ K) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ x : σ → K, ∀ i ∈ s, MvPolynomial.eval x (f i) ≠ 0 := by
  have hprod : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  obtain ⟨x, hx⟩ := exists_eval_ne_zero hprod
  rw [map_prod] at hx
  exact ⟨x, Finset.prod_ne_zero_iff.mp hx⟩

end GenericEvalHelpers

section FourVarKillers

variable {K : Type*} [Field K]

/-- Explicit evaluation of `qbPoly4 p₁ p₂` on `y : Fin 4 → K`. -/
def b2Eval (p₁ p₂ : K) (y : Fin 4 → K) : K :=
  p₁ * (y 0 - y 1) * (y 2 - y 3) + p₂ * (y 0 - y 2) * (y 1 - y 3)

/-- Degree-1 homogeneous multiaffine form in 4 variables. -/
def q1Eval (c : Fin 4 → K) (y : Fin 4 → K) : K :=
  c 0 * y 0 + c 1 * y 1 + c 2 * y 2 + c 3 * y 3

/-- Degree-2 homogeneous multiaffine form in 4 variables, indexed by the 6 pairs. -/
def q2Eval (c01 c02 c03 c12 c13 c23 : K) (y : Fin 4 → K) : K :=
  c01 * y 0 * y 1 + c02 * y 0 * y 2 + c03 * y 0 * y 3 +
  c12 * y 1 * y 2 + c13 * y 1 * y 3 + c23 * y 2 * y 3

/-- Degree-3 homogeneous multiaffine form in 4 variables, indexed by the 4 triples
`t0 = {0,1,2}`, `t1 = {0,1,3}`, `t2 = {0,2,3}`, `t3 = {1,2,3}`. -/
def q3Eval (t0 t1 t2 t3 : K) (y : Fin 4 → K) : K :=
  t0 * y 0 * y 1 * y 2 + t1 * y 0 * y 1 * y 3 +
  t2 * y 0 * y 2 * y 3 + t3 * y 1 * y 2 * y 3

theorem b2Eval_eq_q2Eval (p₁ p₂ : K) (y : Fin 4 → K) :
    b2Eval p₁ p₂ y = q2Eval p₂ p₁ (-(p₁ + p₂)) (-(p₁ + p₂)) p₁ p₂ y := by
  unfold b2Eval q2Eval; ring

theorem b2Eval_eq_eval_qbPoly4 (p₁ p₂ : K) (y : Fin 4 → K) :
    b2Eval p₁ p₂ y = MvPolynomial.eval y (qbPoly4 p₁ p₂) := by
  rw [eval_qbPoly4]; rfl

theorem b2Eval_smul (p₁ p₂ s : K) (y : Fin 4 → K) :
    b2Eval p₁ p₂ (fun m ↦ s * y m) = s ^ 2 * b2Eval p₁ p₂ y := by
  unfold b2Eval; ring

theorem q1Eval_smul (c : Fin 4 → K) (s : K) (y : Fin 4 → K) :
    q1Eval c (fun m ↦ s * y m) = s * q1Eval c y := by
  unfold q1Eval; ring

theorem q2Eval_smul (c01 c02 c03 c12 c13 c23 s : K) (y : Fin 4 → K) :
    q2Eval c01 c02 c03 c12 c13 c23 (fun m ↦ s * y m) =
      s ^ 2 * q2Eval c01 c02 c03 c12 c13 c23 y := by
  unfold q2Eval; ring

theorem q3Eval_smul (t0 t1 t2 t3 s : K) (y : Fin 4 → K) :
    q3Eval t0 t1 t2 t3 (fun m ↦ s * y m) = s ^ 3 * q3Eval t0 t1 t2 t3 y := by
  unfold q3Eval; ring

/-- Concrete `fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43` reductions on `Fin 5` (avoids unfolding `fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43` to `ite`). -/
@[simp] theorem fin5_sa_00 : (0 : Fin 5).succAbove 0 = 1 := rfl
@[simp] theorem fin5_sa_01 : (0 : Fin 5).succAbove 1 = 2 := rfl
@[simp] theorem fin5_sa_02 : (0 : Fin 5).succAbove 2 = 3 := rfl
@[simp] theorem fin5_sa_03 : (0 : Fin 5).succAbove 3 = 4 := rfl
@[simp] theorem fin5_sa_10 : (1 : Fin 5).succAbove 0 = 0 := rfl
@[simp] theorem fin5_sa_11 : (1 : Fin 5).succAbove 1 = 2 := rfl
@[simp] theorem fin5_sa_12 : (1 : Fin 5).succAbove 2 = 3 := rfl
@[simp] theorem fin5_sa_13 : (1 : Fin 5).succAbove 3 = 4 := rfl
@[simp] theorem fin5_sa_20 : (2 : Fin 5).succAbove 0 = 0 := rfl
@[simp] theorem fin5_sa_21 : (2 : Fin 5).succAbove 1 = 1 := rfl
@[simp] theorem fin5_sa_22 : (2 : Fin 5).succAbove 2 = 3 := rfl
@[simp] theorem fin5_sa_23 : (2 : Fin 5).succAbove 3 = 4 := rfl
@[simp] theorem fin5_sa_30 : (3 : Fin 5).succAbove 0 = 0 := rfl
@[simp] theorem fin5_sa_31 : (3 : Fin 5).succAbove 1 = 1 := rfl
@[simp] theorem fin5_sa_32 : (3 : Fin 5).succAbove 2 = 2 := rfl
@[simp] theorem fin5_sa_33 : (3 : Fin 5).succAbove 3 = 4 := rfl
@[simp] theorem fin5_sa_40 : (4 : Fin 5).succAbove 0 = 0 := rfl
@[simp] theorem fin5_sa_41 : (4 : Fin 5).succAbove 1 = 1 := rfl
@[simp] theorem fin5_sa_42 : (4 : Fin 5).succAbove 2 = 2 := rfl
@[simp] theorem fin5_sa_43 : (4 : Fin 5).succAbove 3 = 3 := rfl

/-- The cross-equation on two faces `(k₁, k₂)` of a 5-vector `r : Fin 5 → K`. -/
def cross4 (Q B : (Fin 4 → K) → K) (r : Fin 5 → K) (k₁ k₂ : Fin 5) : Prop :=
  Q (fun m ↦ r (k₁.succAbove m)) * B (fun m ↦ r (k₂.succAbove m)) =
  Q (fun m ↦ r (k₂.succAbove m)) * B (fun m ↦ r (k₁.succAbove m))

/-- Convenience predicate: `cross4 Q B` holds on ALL four two-zero families
`![0, r₁, r₂, r₃, 0]`, `![0, r₁, r₂, 0, r₄]`, `![0, r₁, 0, r₃, r₄]`, `![0, 0, r₂, r₃, r₄]`. -/
def CrossTwoZero (Q B : (Fin 4 → K) → K) : Prop :=
  (∀ x y z : K, ∀ k₁ k₂ : Fin 5, cross4 Q B ![0, x, y, z, 0] k₁ k₂) ∧
  (∀ x y z : K, ∀ k₁ k₂ : Fin 5, cross4 Q B ![0, x, y, 0, z] k₁ k₂) ∧
  (∀ x y z : K, ∀ k₁ k₂ : Fin 5, cross4 Q B ![0, x, 0, y, z] k₁ k₂) ∧
  (∀ x y z : K, ∀ k₁ k₂ : Fin 5, cross4 Q B ![0, 0, x, y, z] k₁ k₂)

/-- `omit = 0` (`![0, r₁, r₂, r₃, r₄]`) immediately implies `CrossTwoZero`. -/
theorem crossTwoZero_of_omit0 {Q B : (Fin 4 → K) → K}
    (h : ∀ r₁ r₂ r₃ r₄ : K, ∀ k₁ k₂ : Fin 5, cross4 Q B ![0, r₁, r₂, r₃, r₄] k₁ k₂) :
    CrossTwoZero Q B :=
  ⟨fun x y z ↦ h x y z 0, fun x y z ↦ h x y 0 z,
   fun x y z ↦ h x 0 y z, fun x y z ↦ h 0 x y z⟩

/-- **Degree-1 Killer on `CrossTwoZero`** (covers BOTH Case R5 `omit = 0` AND alternating `a`!). -/
theorem kill_deg1_twoZero [CharZero K] {p₁ p₂ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) {c : Fin 4 → K}
    (h : CrossTwoZero (q1Eval c) (b2Eval p₁ p₂)) :
    ∀ m : Fin 4, c m = 0 := by
  obtain ⟨h4, h3, h2, h1⟩ := h
  have e_c1_p2 := h4 1 1 0 0 1
  have e_c2_p2 := h4 0 1 1 2 4
  have e_c3_p2 := h1 0 1 1 0 3
  have e_c1_p1 := h4 1 0 1 0 3
  have e_c2_p1 := h4 1 0 1 0 1
  have e_c3_p1 := h3 1 0 1 1 2
  have e_sum1 := h4 1 1 0 0 4
  have e_sum2 := h4 1 0 1 0 4
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q1Eval, b2Eval] at e_c1_p2 e_c2_p2 e_c3_p2 e_c1_p1 e_c2_p1 e_c3_p1 e_sum1 e_sum2
  have hc01 : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
    by_cases hp2 : p₂ = 0
    · have hp1 : p₁ ≠ 0 := hp.resolve_right (not_not.mpr hp2)
      subst hp2
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination -e_c1_p1 : c 1 * p₁ = 0)).resolve_right hp1
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination -e_c2_p1 : c 2 * p₁ = 0)).resolve_right hp1
      have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination e_c3_p1 : c 3 * p₁ = 0)).resolve_right hp1
      simp only [hc1, hc2, hc3] at e_sum2
      have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination e_sum2 : c 0 * p₁ = 0)).resolve_right hp1
      exact ⟨hc0, hc1, hc2, hc3⟩
    · have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination -e_c1_p2 : c 1 * p₂ = 0)).resolve_right hp2
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination e_c2_p2 : c 2 * p₂ = 0)).resolve_right hp2
      have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination -e_c3_p2 : c 3 * p₂ = 0)).resolve_right hp2
      simp only [hc1, hc2, hc3] at e_sum1 e_sum2
      have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination -e_sum1 - e_sum2 : c 0 * p₂ = 0)).resolve_right hp2
      exact ⟨hc0, hc1, hc2, hc3⟩
  intro m
  fin_cases m
  · exact hc01.1
  · exact hc01.2.1
  · exact hc01.2.2.1
  · exact hc01.2.2.2

/-- **Degree-1 Killer for Case R5 `omit = 4`** (`![r₀, r₁, r₂, r₃, 0]`). -/
theorem kill_deg1_omit4 [CharZero K] {p₁ p₂ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) {c : Fin 4 → K}
    (h : ∀ r₀ r₁ r₂ r₃ : K, ∀ k₁ k₂ : Fin 5, cross4 (q1Eval c) (b2Eval p₁ p₂) ![r₀, r₁, r₂, r₃, 0] k₁ k₂) :
    ∀ m : Fin 4, c m = 0 := by
  have e_c0_p2 := h 1 1 0 0 0 2
  have e_c1_p2 := h 1 0 1 0 0 1
  have e_c2_p2 := h 0 0 1 1 2 4
  have e_c0_p1 := h 1 0 1 0 2 3
  have e_c1_p1 := h 1 0 1 0 0 3
  have e_c2_p1 := h 1 0 0 1 0 1
  have e_sum1 := h 0 0 1 1 4 0
  have e_sum2 := h 0 1 0 1 4 0
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q1Eval, b2Eval] at e_c0_p2 e_c1_p2 e_c2_p2 e_c0_p1 e_c1_p1 e_c2_p1 e_sum1 e_sum2
  have hall : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
    by_cases hp2 : p₂ = 0
    · have hp1 : p₁ ≠ 0 := hp.resolve_right (not_not.mpr hp2)
      subst hp2
      have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination e_c0_p1 : c 0 * p₁ = 0)).resolve_right hp1
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination e_c1_p1 : c 1 * p₁ = 0)).resolve_right hp1
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination e_c2_p1 : c 2 * p₁ = 0)).resolve_right hp1
      simp only [hc0, hc1, hc2] at e_sum2
      have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination e_sum2 : c 3 * p₁ = 0)).resolve_right hp1
      exact ⟨hc0, hc1, hc2, hc3⟩
    · have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination e_c0_p2 : c 0 * p₂ = 0)).resolve_right hp2
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination e_c1_p2 : c 1 * p₂ = 0)).resolve_right hp2
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination e_c2_p2 : c 2 * p₂ = 0)).resolve_right hp2
      simp only [hc0, hc1, hc2] at e_sum1 e_sum2
      have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination -e_sum1 - e_sum2 : c 3 * p₂ = 0)).resolve_right hp2
      exact ⟨hc0, hc1, hc2, hc3⟩
  intro m
  fin_cases m
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2

/-- **Degree-2 Killer on `CrossTwoZero`**: forces `q2Eval` to be a scalar multiple of `b2Eval`! -/
theorem kill_deg2_twoZero [CharZero K] {p₁ p₂ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0)
    {c01 c02 c03 c12 c13 c23 : K}
    (h : CrossTwoZero (q2Eval c01 c02 c03 c12 c13 c23) (b2Eval p₁ p₂)) :
    ∃ lam : K,
      c01 = lam * p₂ ∧ c02 = lam * p₁ ∧ c03 = lam * -(p₁ + p₂) ∧
      c12 = lam * -(p₁ + p₂) ∧ c13 = lam * p₁ ∧ c23 = lam * p₂ := by
  obtain ⟨h4, h3, h2, _⟩ := h
  have f4_04_110 := h4 1 1 0 0 4
  have f4_04_101 := h4 1 0 1 0 4
  have f4_04_011 := h4 0 1 1 0 4
  have f3_03_101 := h3 1 0 1 0 3
  have f3_03_011 := h3 0 1 1 0 3
  have f2_02_110 := h2 1 1 0 0 2
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval] at f4_04_110 f4_04_101 f4_04_011 f3_03_101 f3_03_011 f2_02_110
  by_cases hp2 : p₂ = 0
  · have hp1 : p₁ ≠ 0 := hp.resolve_right (not_not.mpr hp2)
    subst hp2
    have h13 : c13 = c02 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -f4_04_101 : (c13 - c02) * p₁ = 0)).resolve_right hp1)
    have h03 : c03 = -c02 := by
      have h' : (c03 + c13) * p₁ = 0 := by linear_combination f3_03_101
      have h'' := (mul_eq_zero.mp h').resolve_right hp1
      linear_combination h'' - h13
    have h12 : c12 = -c02 := by
      have h' : (c12 + c02) * p₁ = 0 := by linear_combination -f2_02_110
      have h'' := (mul_eq_zero.mp h').resolve_right hp1
      linear_combination h''
    refine ⟨c02 / p₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (mul_eq_zero.mp (by linear_combination -f4_04_110 : c01 * p₁ = 0)).resolve_right hp1
    · field_simp [hp1]
    · field_simp [hp1]; linear_combination h03 * p₁
    · field_simp [hp1]; linear_combination h12 * p₁
    · field_simp [hp1]; linear_combination h13
    · simpa using (mul_eq_zero.mp (by linear_combination -f3_03_011 : c23 * p₁ = 0)).resolve_right hp1
  · refine ⟨c23 / p₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hsum : p₁ + p₂ = 0
      · have hp1 : p₁ = -p₂ := eq_neg_of_add_eq_zero_left hsum
        have hc12 : c12 = 0 := (mul_eq_zero.mp (by linear_combination f4_04_011 - c23 * hsum : c12 * p₂ = 0)).resolve_right hp2
        have hc03 : c03 = 0 := (mul_eq_zero.mp (by linear_combination -f3_03_101 + c03 * hsum + c13 * hsum : c03 * p₂ = 0)).resolve_right hp2
        have hc13 : c13 = -c23 := by
          have h' : (c13 + c23) * p₂ = 0 := by linear_combination f3_03_011 + c23 * hsum
          have h'' := (mul_eq_zero.mp h').resolve_right hp2
          linear_combination h''
        have f3_03_211 := h3 2 1 1 0 3
        simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval] at f3_03_211
        simp only [hp1, hc12, hc03, hc13] at f3_03_211
        have h01 : (c01 - c23) * p₂ = 0 := by linear_combination f3_03_211 / 2
        have heq : c01 = c23 := sub_eq_zero.mp ((mul_eq_zero.mp h01).resolve_right hp2)
        field_simp [hp2]; exact heq
      · have h' : (c01 - c23) * (p₁ + p₂) = 0 := by linear_combination -f4_04_110 - f4_04_011
        have heq : c01 = c23 := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hsum)
        field_simp [hp2]; exact heq
    · by_cases hp1 : p₁ = 0
      · subst hp1
        have hc02 : c02 = 0 := (mul_eq_zero.mp (by linear_combination -f2_02_110 : c02 * p₂ = 0)).resolve_right hp2
        simp [hc02]
      · have hc02_eq : c02 = c13 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination f4_04_101 : (c02 - c13) * p₁ = 0)).resolve_right hp1)
        field_simp [hp2]; linear_combination hc02_eq * p₂ + f3_03_011
    · by_cases hp1 : p₁ = 0
      · subst hp1
        have hc13 : c13 = 0 := (mul_eq_zero.mp (by linear_combination f3_03_011 : c13 * p₂ = 0)).resolve_right hp2
        have hc02 : c02 = 0 := (mul_eq_zero.mp (by linear_combination -f2_02_110 : c02 * p₂ = 0)).resolve_right hp2
        have hc12 : c12 = -c23 := by
          have h' : (c12 + c23) * p₂ = 0 := by linear_combination f4_04_011
          linear_combination (mul_eq_zero.mp h').resolve_right hp2
        have f2_02_211 := h2 2 1 1 0 2
        simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval] at f2_02_211
        simp only [hc13, hc02, hc12] at f2_02_211
        have h' : (c03 + c23) * p₂ = 0 := by linear_combination f2_02_211 / 2
        have h'' := (mul_eq_zero.mp h').resolve_right hp2
        field_simp [hp2]; linear_combination h'' * p₂
      · have h' : (c03 * p₂ + c23 * (p₁ + p₂)) * p₁ = 0 := by
          linear_combination p₂ * f3_03_101 - (p₁ + p₂) * f3_03_011
        have h'' := (mul_eq_zero.mp h').resolve_right hp1
        field_simp [hp2]; linear_combination h''
    · field_simp [hp2]; linear_combination f4_04_011
    · field_simp [hp2]; linear_combination f3_03_011
    · field_simp [hp2]

/-- **Degree-2 Killer for Case R5 `omit = 4`** (`![r₀, r₁, r₂, r₃, 0]`). -/
theorem kill_deg2_omit4 [CharZero K] {p₁ p₂ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0)
    {c01 c02 c03 c12 c13 c23 : K}
    (h : ∀ r₀ r₁ r₂ r₃ : K, ∀ k₁ k₂ : Fin 5,
      cross4 (q2Eval c01 c02 c03 c12 c13 c23) (b2Eval p₁ p₂) ![r₀, r₁, r₂, r₃, 0] k₁ k₂) :
    ∃ lam : K,
      c01 = lam * p₂ ∧ c02 = lam * p₁ ∧ c03 = lam * -(p₁ + p₂) ∧
      c12 = lam * -(p₁ + p₂) ∧ c13 = lam * p₁ ∧ c23 = lam * p₂ := by
  have e_40_0110 := h 0 1 1 0 4 0
  have e_40_0101 := h 0 1 0 1 4 0
  have e_40_0011 := h 0 0 1 1 4 0
  have e_41_1010 := h 1 0 1 0 4 1
  have e_41_1001 := h 1 0 0 1 4 1
  have e_42_0101 := h 0 1 0 1 4 2
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval] at e_40_0110 e_40_0101 e_40_0011 e_41_1010 e_41_1001 e_42_0101
  by_cases hp2 : p₂ = 0
  · have hp1 : p₁ ≠ 0 := hp.resolve_right (not_not.mpr hp2)
    subst hp2
    have h13 : c13 = c02 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination e_40_0101 : (c13 - c02) * p₁ = 0)).resolve_right hp1)
    have h03 : c03 = -c02 := by
      have h' : (c03 + c02) * p₁ = 0 := by linear_combination e_41_1001
      linear_combination (mul_eq_zero.mp h').resolve_right hp1
    have h12 : c12 = -c02 := by
      have h' : (c12 + c13) * p₁ = 0 := by linear_combination -e_42_0101
      have h'' := (mul_eq_zero.mp h').resolve_right hp1
      linear_combination h'' - h13
    refine ⟨c02 / p₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (mul_eq_zero.mp (by linear_combination -e_41_1010 : c01 * p₁ = 0)).resolve_right hp1
    · field_simp [hp1]
    · field_simp [hp1]; linear_combination h03 * p₁
    · field_simp [hp1]; linear_combination h12 * p₁
    · field_simp [hp1]; linear_combination h13
    · simpa using (mul_eq_zero.mp (by linear_combination -e_40_0011 : c23 * p₁ = 0)).resolve_right hp1
  · refine ⟨c01 / p₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hp2]
    · field_simp [hp2]; linear_combination e_41_1010
    · by_cases hp1 : p₁ = 0
      · subst hp1
        have hc02 : c02 = 0 := (mul_eq_zero.mp (by linear_combination e_41_1010 : c02 * p₂ = 0)).resolve_right hp2
        have hc12 : c12 = -c01 := by
          have h' : (c12 + c01) * p₂ = 0 := by linear_combination e_40_0110
          linear_combination (mul_eq_zero.mp h').resolve_right hp2
        have hc13 : c13 = 0 := (mul_eq_zero.mp (by linear_combination -e_42_0101 : c13 * p₂ = 0)).resolve_right hp2
        have hc23 : c23 = c01 := by
          have h' : (c23 - c01) * p₂ = 0 := by linear_combination -e_40_0011 - e_40_0110
          exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hp2)
        have e_34 := h 1 1 0 1 3 4
        simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval] at e_34
        simp only [hc13] at e_34
        have h' : (c03 + c01) * p₂ = 0 := by linear_combination -e_34
        have h'' := (mul_eq_zero.mp h').resolve_right hp2
        field_simp [hp2]; linear_combination h'' * p₂
      · have h' : (c03 * p₂ + c01 * (p₁ + p₂)) * p₁ = 0 := by
          linear_combination p₂ * e_41_1001 - (p₁ + p₂) * e_41_1010
        have h'' := (mul_eq_zero.mp h').resolve_right hp1
        field_simp [hp2]; linear_combination h''
    · field_simp [hp2]; linear_combination e_40_0110
    · by_cases hp1 : p₁ = 0
      · subst hp1
        have hc13 : c13 = 0 := (mul_eq_zero.mp (by linear_combination -e_42_0101 : c13 * p₂ = 0)).resolve_right hp2
        simp [hc13]
      · have hc13 : c13 = c02 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination e_40_0101 : (c13 - c02) * p₁ = 0)).resolve_right hp1)
        field_simp [hp2]; linear_combination hc13 * p₂ + e_41_1010
    · by_cases hsum : p₁ + p₂ = 0
      · have hp1 : p₁ = -p₂ := eq_neg_of_add_eq_zero_left hsum
        have hp1ne : p₁ ≠ 0 := by rw [hp1]; exact neg_ne_zero.mpr hp2
        have hc12 : c12 = 0 := (mul_eq_zero.mp (by linear_combination e_40_0110 - c01 * hsum : c12 * p₂ = 0)).resolve_right hp2
        have hc02 : c02 = -c01 := by
          have h' : (c02 + c01) * p₂ = 0 := by linear_combination e_41_1010 + c01 * hsum
          linear_combination (mul_eq_zero.mp h').resolve_right hp2
        have hc13 : c13 = c02 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination e_40_0101 : (c13 - c02) * p₁ = 0)).resolve_right hp1ne)
        have hc03 : c03 = 0 := (mul_eq_zero.mp (by linear_combination e_41_1001 - c02 * hsum : c03 * p₁ = 0)).resolve_right hp1ne
        have e_40_0112 := h 0 1 1 2 4 0
        simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval] at e_40_0112
        simp only [hp1, hc12, hc13, hc02] at e_40_0112
        have h' : (c23 - c01) * p₂ = 0 := by linear_combination -e_40_0112 / 2
        have h'' := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hp2)
        field_simp [hp2]; exact h''
      · have h' : (c23 - c01) * (p₁ + p₂) = 0 := by linear_combination -e_40_0011 - e_40_0110
        have heq := sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hsum)
        field_simp [hp2]; exact heq

/-- **Degree-3 Killer on `CrossTwoZero`** (covers BOTH Case R5 `omit = 0` AND alternating `a`!). -/
theorem kill_deg3_twoZero [CharZero K] {p₁ p₂ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) {t0 t1 t2 t3 : K}
    (h : CrossTwoZero (q3Eval t0 t1 t2 t3) (b2Eval p₁ p₂)) :
    t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0 := by
  obtain ⟨h4, h3, h2, h1⟩ := h
  have e4_01 := h4 1 1 1 0 1 -- face0=(1,1,1,0)[t0], face1=(0,1,1,0)[0]
  have e4_02 := h4 1 1 1 0 2 -- face0=(1,1,1,0)[t0], face2=(0,1,1,0)[0]
  have e4_03 := h4 1 1 1 0 3 -- face0=(1,1,1,0)[t0], face3=(0,1,1,0)[0]
  have e4_04 := h4 1 1 1 0 4 -- face0=(1,1,1,0)[t0], face4=(0,1,1,1)[t3]
  have e4_14 := h4 1 1 1 1 4 -- face1=(0,1,1,0)[0], face4=(0,1,1,1)[t3]
  have e4_24 := h4 1 1 1 2 4 -- face2=(0,1,1,0)[0], face4=(0,1,1,1)[t3]
  have e3_01 := h3 1 1 1 0 1 -- face0=(1,1,0,1)[t1], face1=(0,1,0,1)[0]
  have e3_02 := h3 1 1 1 0 2 -- face0=(1,1,0,1)[t1], face2=(0,1,0,1)[0]
  have e3_04 := h3 1 1 1 0 4 -- face0=(1,1,0,1)[t1], face4=(0,1,1,0)[0]
  have e2_01 := h2 1 1 1 0 1 -- face0=(1,0,1,1)[t2], face1=(0,0,1,1)[0]
  have e2_03 := h2 1 1 1 0 3 -- face0=(1,0,1,1)[t2], face3=(0,1,0,1)[0]
  have e2_04 := h2 1 1 1 0 4 -- face0=(1,0,1,1)[t2], face4=(0,1,0,1)[0]
  have e1_02 := h1 1 1 1 0 2 -- face0=(0,1,1,1)[t3], face2=(0,0,1,1)[0]
  have e1_03 := h1 1 1 1 0 3 -- face0=(0,1,1,1)[t3], face3=(0,0,1,1)[0]
  have e1_04 := h1 1 1 1 0 4 -- face0=(0,1,1,1)[t3], face4=(0,0,1,1)[0]
  have e4_01_121 := h4 1 2 1 0 1
  have e3_01_121 := h3 1 2 1 0 1
  have e2_01_121 := h2 1 2 1 0 1
  have e1_02_121 := h1 1 2 1 0 2
  simp only [cross4, q3Eval, b2Eval, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e4_01 e4_02 e4_03 e4_04 e4_14 e4_24 e3_01 e3_02 e3_04 e2_01 e2_03 e2_04 e1_02 e1_03 e1_04 e4_01_121 e3_01_121 e2_01_121 e1_02_121
  -- Look at e4_01 (-(p1+p2)*t0 = 0), e3_01 (p1*t1 = 0), e2_01 (p2*t2 = 0), e1_02 (p2*t3 = 0)!
  -- And e4_01_121, e3_04, e2_03, e1_03 give the complementary factors!
  have ht0 : t0 = 0 := by
    by_cases hsum : p₁ + p₂ = 0
    · have hp1 : p₁ ≠ 0 := by
        rcases hp with h1 | h2
        · exact h1
        · intro h0; rw [h0, zero_add] at hsum; exact h2 hsum
      -- Use h4 1 1 1 0 2? No, face2=(0,1,1,0) also has -(p1+p2). Use h4 2 1 1 0 4?
      -- Wait: on h4 1 2 1, face1=(0,2,1,0) has b2 = -(p1+p2)*2. Use h3 or h4 with 2 on face2:
      -- Wait: face1 of ![0, x, y, z, 0] is (0, y, z, 0) -> b2 = -(p1+p2)*y*z.
      -- face4 of ![0, x, y, z, 0] is (0, x, y, z) -> b2 = -(p1+p2)*x*y + p1*x*z + p2*y*z!
      -- At (x,y,z) = (1,1,1): face4 b2 = -(p1+p2) + p1 + p2 = 0. At (1,1,2): b2 = -(p1+p2) + 2p1 + 2p2 = p1+p2 = 0!
      -- At (2,1,1): face4 b2 = -2(p1+p2) + 2p1 + p2 = -p2 = p1 ≠ 0! Wait: face4 also has t3!
      -- First kill t3, t2, t1 when p1+p2 = 0 (since p1 ≠ 0 AND p2 = -p1 ≠ 0!):
      have hp2 : p₂ ≠ 0 := by intro h0; rw [h0, add_zero] at hsum; exact hp1 hsum
      have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination e1_02 : t3 * p₂ = 0)).resolve_right hp2
      have e4_04_211 := h4 2 1 1 0 4
      simp only [cross4, q3Eval, b2Eval, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at e4_04_211
      rw [ht3] at e4_04_211
      have h' : t0 * p₁ = 0 := by linear_combination e4_04_211 / 2 + t0 * hsum
      exact (mul_eq_zero.mp h').resolve_right hp1
    · have h' : t0 * (p₁ + p₂) = 0 := by linear_combination -e4_01
      exact (mul_eq_zero.mp h').resolve_right hsum
  have ht1 : t1 = 0 := by
    by_cases hp1 : p₁ = 0
    · have hp2 : p₂ ≠ 0 := hp.resolve_left (not_not.mpr hp1)
      have h' : t1 * p₂ = 0 := by linear_combination -e3_04 - t1 * hp1
      exact (mul_eq_zero.mp h').resolve_right hp2
    · have h' : t1 * p₁ = 0 := by linear_combination e3_01
      exact (mul_eq_zero.mp h').resolve_right hp1
  have ht2 : t2 = 0 := by
    by_cases hp2 : p₂ = 0
    · have hp1 : p₁ ≠ 0 := hp.resolve_right (not_not.mpr hp2)
      have h' : t2 * p₁ = 0 := by linear_combination e2_03
      exact (mul_eq_zero.mp h').resolve_right hp1
    · have h' : t2 * p₂ = 0 := by linear_combination e2_01
      exact (mul_eq_zero.mp h').resolve_right hp2
  have ht3 : t3 = 0 := by
    by_cases hp2 : p₂ = 0
    · have hp1 : p₁ ≠ 0 := hp.resolve_right (not_not.mpr hp2)
      have e4_04_211 := h4 2 1 1 0 4
      simp only [cross4, q3Eval, b2Eval, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at e4_04_211
      rw [ht0, hp2] at e4_04_211
      -- Wait: on e4_04_211 with p2=0, face0=(2,1,1,0) has b2 = p1*(2-1)*(1-0) = p1!
      have h' : t3 * p₁ = 0 := by linear_combination -e4_04_211 / 2
      exact (mul_eq_zero.mp h').resolve_right hp1
    · have h' : t3 * p₂ = 0 := by linear_combination e1_02
      exact (mul_eq_zero.mp h').resolve_right hp2
  exact ⟨ht0, ht1, ht2, ht3⟩

/-- **Degree-3 Killer for Case R5 `omit = 4`** (`![r₀, r₁, r₂, r₃, 0]`). -/
theorem kill_deg3_omit4 [CharZero K] {p₁ p₂ : K} (hp : p₁ ≠ 0 ∨ p₂ ≠ 0) {t0 t1 t2 t3 : K}
    (h : ∀ r₀ r₁ r₂ r₃ : K, ∀ k₁ k₂ : Fin 5,
      cross4 (q3Eval t0 t1 t2 t3) (b2Eval p₁ p₂) ![r₀, r₁, r₂, r₃, 0] k₁ k₂) :
    t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0 := by
  have e40_1110 := h 1 1 1 0 4 0 -- face4=(1,1,1,0)[t0], face0=(1,1,0,0)[0, b2=p2]
  have e41_1110 := h 1 1 1 0 4 1 -- face4=(1,1,1,0)[t0], face1=(1,1,0,0)[0, b2=p2]
  have e42_1110 := h 1 1 1 0 4 2 -- face4=(1,1,1,0)[t0], face2=(1,1,0,0)[0, b2=p2]
  have e43_1110 := h 1 1 1 0 4 3 -- face4=(1,1,1,0)[t0], face3=(1,1,1,0)[t0]
  have e40_1101 := h 1 1 0 1 4 0 -- face4=(1,1,0,1)[t1], face0=(1,0,1,0)[0, b2=p1]
  have e41_1101 := h 1 1 0 1 4 1 -- face4=(1,1,0,1)[t1], face1=(1,0,1,0)[0, b2=p1]
  have e42_1101 := h 1 1 0 1 4 2 -- face4=(1,1,0,1)[t1], face2=(1,1,1,0)[t0]
  have e43_1101 := h 1 1 0 1 4 3 -- face4=(1,1,0,1)[t1], face3=(1,1,0,0)[0, b2=p2]
  have e40_1011 := h 1 0 1 1 4 0 -- face4=(1,0,1,1)[t2], face0=(0,1,1,0)[0, b2=-(p1+p2)]
  have e41_1011 := h 1 0 1 1 4 1 -- face4=(1,0,1,1)[t2], face1=(1,1,1,0)[t0]
  have e42_1011 := h 1 0 1 1 4 2 -- face4=(1,0,1,1)[t2], face2=(1,0,1,0)[0, b2=p1]
  have e43_1011 := h 1 0 1 1 4 3 -- face4=(1,0,1,1)[t2], face3=(1,0,1,0)[0, b2=p1]
  have e40_0111 := h 0 1 1 1 4 0 -- face4=(0,1,1,1)[t3], face0=(1,1,1,0)[t0]
  have e41_0111 := h 0 1 1 1 4 1 -- face4=(0,1,1,1)[t3], face1=(0,1,1,0)[0, b2=-(p1+p2)]
  have e42_0111 := h 0 1 1 1 4 2 -- face4=(0,1,1,1)[t3], face2=(0,1,1,0)[0, b2=-(p1+p2)]
  have e43_0111 := h 0 1 1 1 4 3 -- face4=(0,1,1,1)[t3], face3=(0,1,1,0)[0, b2=-(p1+p2)]
  simp only [cross4, q3Eval, b2Eval, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e40_1110 e40_1101 e43_1101 e40_1011 e42_1011 e41_0111
  have ht1 : t1 = 0 := by
    rcases hp with hp1 | hp2
    · exact (mul_eq_zero.mp (by linear_combination e40_1101 : t1 * p₁ = 0)).resolve_right hp1
    · exact (mul_eq_zero.mp (by linear_combination e43_1101 : t1 * p₂ = 0)).resolve_right hp2
  have ht2 : t2 = 0 := by
    by_cases hp1 : p₁ = 0
    · have hp2 : p₂ ≠ 0 := hp.resolve_left (not_not.mpr hp1)
      exact (mul_eq_zero.mp (by linear_combination -e40_1011 - t2 * hp1 : t2 * p₂ = 0)).resolve_right hp2
    · exact (mul_eq_zero.mp (by linear_combination e42_1011 : t2 * p₁ = 0)).resolve_right hp1
  have ht0 : t0 = 0 := by
    by_cases hp2 : p₂ = 0
    · have hp1 : p₁ ≠ 0 := hp.resolve_right (not_not.mpr hp2)
      -- Use e41_1011 with t2=0? No, face4=(1,0,1,1) has b2 = p1*(1-0)*(1-1)+p2*(1-1)*(0-1)=0!
      -- Use h 2 1 1 0 4 2? No, face2=(2,1,0,0) has b2=2*p2=0. Use h 1 2 1 1 4 2!
      have e42_1211 := h 1 2 1 1 4 2
      simp only [cross4, q3Eval, b2Eval, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at e42_1211
      -- Wait: when p2=0, face4=(1,2,1,1) has b2=0! Use h 1 1 2 1 4 1:
      -- face4=(1,1,2,1) -> b2=0! Use h 2 1 2 1 4 0:
      -- face4=(2,1,2,1): b2=p1*(2-1)*(2-1)=p1! face0=(1,2,1,0): b2=p1*(1-2)*(1-0)=-p1!
      have e40_2110 := h 2 1 1 0 4 0
      -- face0=(1,1,0,0) has b2=0 when p2=0. Use h 1 0 1 0? No, Q3 needs 3 nonzeros!
      -- Use h 2 1 1 1 4 0: face4=(2,1,1,1) -> b2=0! Use h 1 1 2 0 4 0: face0=(1,2,0,0) b2=0.
      -- Use h 1 1 0 1 4 2: face4=(1,1,0,1) b2=0, face2=(1,1,1,0) [t0], b2=0.
      -- Use h 2 1 0 1 4 2: face4=(2,1,0,1) [2t1=0], b2=p1*(2-1)*(0-1)=-p1! face2=(2,1,1,0) [2t0]!
      have e42_2101 := h 2 1 0 1 4 2
      simp only [cross4, q3Eval, b2Eval, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at e42_2101
      rw [ht1, hp2] at e42_2101
      have h' : t0 * p₁ = 0 := by linear_combination e42_2101 / 2
      exact (mul_eq_zero.mp h').resolve_right hp1
    · exact (mul_eq_zero.mp (by linear_combination e40_1110 : t0 * p₂ = 0)).resolve_right hp2
  have ht3 : t3 = 0 := by
    by_cases hsum : p₁ + p₂ = 0
    · have hp1 : p₁ ≠ 0 := by
        rcases hp with h1 | h2
        · exact h1
        · intro h0; rw [h0, zero_add] at hsum; exact h2 hsum
      have e40_0121 := h 0 1 2 1 4 0
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q3Eval, b2Eval] at e40_0121
      simp only [ht0] at e40_0121
      have h' : t3 * p₁ = 0 := by linear_combination -e40_0121 / 2
      exact (mul_eq_zero.mp h').resolve_right hp1
    · exact (mul_eq_zero.mp (by linear_combination -e41_0111 : t3 * (p₁ + p₂) = 0)).resolve_right hsum
  exact ⟨ht0, ht1, ht2, ht3⟩

/-- **Constant-weight Degree-3 Killer for Case R5 `omit = 0`** (`j ∈ {2, 3, 4}`, `cj ≠ 0`, `co` arbitrary!). -/
theorem kill_deg3_omit0_const {t0 t1 t2 t3 co cj : K} (hcj : cj ≠ 0)
    {j : Fin 5} (hj : j = 2 ∨ j = 3 ∨ j = 4)
    (h : ∀ r₁ r₂ r₃ r₄ : K,
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) ((0 : Fin 5).succAbove m)) * cj =
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, r₁, r₂, r₃, r₄] : Fin 5 → K) (j.succAbove m)) * co) :
    t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0 := by
  have h1 := h 1 1 1 0
  have h2 := h 1 1 0 1
  have h3 := h 1 0 1 1
  have h4 := h 0 1 1 1
  rcases hj with rfl | rfl | rfl <;>
  · simp only [q3Eval, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
    -- Note: on face j (j=2,3,4), the 0 in slot 0 kills t0, t1, t2 and ONLY leaves t3!
    -- Wait: for j=2: (0, r1, r3, r4) -> t3 * r1 * r3 * r4 (nonzero only on h3!)
    -- for j=3: (0, r1, r2, r4) -> t3 * r1 * r2 * r4 (nonzero only on h2!)
    -- for j=4: (0, r1, r2, r3) -> t3 * r1 * r2 * r3 (nonzero only on h1!)
    -- In ALL 3 cases, h4 kills t3 FIRST (`t3 * cj = 0`), then h1, h2, h3 kill t0, t1, t2!
    have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination h4 : t3 * cj = 0)).resolve_right hcj
    rw [ht3] at h1 h2 h3
    have ht0 : t0 = 0 := (mul_eq_zero.mp (by linear_combination h1 : t0 * cj = 0)).resolve_right hcj
    have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination h2 : t1 * cj = 0)).resolve_right hcj
    have ht2 : t2 = 0 := (mul_eq_zero.mp (by linear_combination h3 : t2 * cj = 0)).resolve_right hcj
    exact ⟨ht0, ht1, ht2, ht3⟩

/-- **Constant-weight Degree-3 Killer for Case R5 `omit = 4`** (`j ∈ {0, 1, 2}`, `cj ≠ 0`, `co` arbitrary!). -/
theorem kill_deg3_omit4_const {t0 t1 t2 t3 co cj : K} (hcj : cj ≠ 0)
    {j : Fin 5} (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (h : ∀ r₀ r₁ r₂ r₃ : K,
      q3Eval t0 t1 t2 t3 (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m)) * cj =
      q3Eval t0 t1 t2 t3 (fun m ↦ (![r₀, r₁, r₂, r₃, 0] : Fin 5 → K) (j.succAbove m)) * co) :
    t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0 := by
  have h1 := h 1 1 1 0
  have h2 := h 1 1 0 1
  have h3 := h 1 0 1 1
  have h4 := h 0 1 1 1
  rcases hj with rfl | rfl | rfl <;>
  · simp only [q3Eval, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3 h4
    -- On face j (j=0,1,2), the 0 in slot 3 kills t1, t2, t3 and ONLY leaves t0!
    -- So h1 kills t0 FIRST (`t0 * cj = 0`), then h2, h3, h4 kill t1, t2, t3!
    have ht0 : t0 = 0 := (mul_eq_zero.mp (by linear_combination h1 : t0 * cj = 0)).resolve_right hcj
    rw [ht0] at h2 h3 h4
    have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination h2 : t1 * cj = 0)).resolve_right hcj
    have ht2 : t2 = 0 := (mul_eq_zero.mp (by linear_combination h3 : t2 * cj = 0)).resolve_right hcj
    have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination h4 : t3 * cj = 0)).resolve_right hcj
    exact ⟨ht0, ht1, ht2, ht3⟩

/-- **Constant-weight Degree-3 Killer on `CrossTwoZero` for `(0, 4)`** (`c0 ≠ 0`, `c4 ≠ 0` — covers alternating `a`!). -/
theorem kill_deg3_twoZero_const {t0 t1 t2 t3 c0 c4 : K} (hc0 : c0 ≠ 0) (hc4 : c4 ≠ 0)
    (h1 : ∀ x y z : K,
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, x, y, z, 0] : Fin 5 → K) ((0 : Fin 5).succAbove m)) * c4 =
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, x, y, z, 0] : Fin 5 → K) ((4 : Fin 5).succAbove m)) * c0)
    (h2 : ∀ x y z : K,
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, x, y, 0, z] : Fin 5 → K) ((0 : Fin 5).succAbove m)) * c4 =
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, x, y, 0, z] : Fin 5 → K) ((4 : Fin 5).succAbove m)) * c0)
    (h3 : ∀ x y z : K,
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, x, 0, y, z] : Fin 5 → K) ((0 : Fin 5).succAbove m)) * c4 =
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, x, 0, y, z] : Fin 5 → K) ((4 : Fin 5).succAbove m)) * c0)
    (h4 : ∀ x y z : K,
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, 0, x, y, z] : Fin 5 → K) ((0 : Fin 5).succAbove m)) * c4 =
      q3Eval t0 t1 t2 t3 (fun m ↦ (![0, 0, x, y, z] : Fin 5 → K) ((4 : Fin 5).succAbove m)) * c0) :
    t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0 := by
  have _ := hc0
  have e1 := h1 1 1 1
  have e2 := h2 1 1 1
  have e3 := h3 1 1 1
  have e4 := h4 1 1 1
  simp only [q3Eval, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e1 e2 e3 e4
  have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination e2 : t1 * c4 = 0)).resolve_right hc4
  have ht2 : t2 = 0 := (mul_eq_zero.mp (by linear_combination e3 : t2 * c4 = 0)).resolve_right hc4
  have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination e4 : t3 * c4 = 0)).resolve_right hc4
  rw [ht3] at e1
  have ht0 : t0 = 0 := (mul_eq_zero.mp (by linear_combination e1 : t0 * c4 = 0)).resolve_right hc4
  exact ⟨ht0, ht1, ht2, ht3⟩

/-! ### Case R4 Killers (`01`, `12`, `23`) -/

/-- The 3 rank-4 vector builders:
- `cfg = 0` (`a = 01`): `![x₀, x₁, x₂, y₃, y₄]`
- `cfg = 1` (`a = 12`): `![y₃, x₀, x₁, x₂, y₄]`
- `cfg = 2` (`a = 23`): `![y₃, y₄, x₀, x₁, x₂]`. -/
def r4Vec (cfg : Fin 3) (x₀ x₁ x₂ y₃ y₄ : K) : Fin 5 → K :=
  match cfg with
  | ⟨0, _⟩ => ![x₀, x₁, x₂, y₃, y₄]
  | ⟨1, _⟩ => ![y₃, x₀, x₁, x₂, y₄]
  | ⟨2, _⟩ => ![y₃, y₄, x₀, x₁, x₂]

/-- **3-Limit Miracle Helper for Case R4**:
Given ANY homogeneous degree-`d` polynomial `Q` and `B = b2Eval p₁ p₂` (degree 2) satisfying
`cross4 Q B (r4Vec cfg (q₀/al) (q₁/be) (q₂/(be-al)) y₃ y₄) k₁ k₂` for all `al, be, y₃, y₄`
(`al ≠ 0, be ≠ 0, be ≠ al`), with `q₀, q₁, q₂ ≠ 0`, `cross4 Q B` holds at all three unit limits
`(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` for ALL `(y₃, y₄) ∈ K²`! -/
theorem r4_three_limits [Infinite K] (cfg : Fin 3) {q₀ q₁ q₂ : K}
    (hq0 : q₀ ≠ 0) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0)
    (Q B : (Fin 4 → K) → K) (d : ℕ)
    (hQ_poly : ∀ (f : Fin 4 → Polynomial K), ∃ P : Polynomial K,
      ∀ t : K, P.eval t = Q (fun m ↦ (f m).eval t))
    (hB_poly : ∀ (f : Fin 4 → Polynomial K), ∃ P : Polynomial K,
      ∀ t : K, P.eval t = B (fun m ↦ (f m).eval t))
    (hQ_hom : ∀ (s : K) (y : Fin 4 → K), Q (fun m ↦ s * y m) = s ^ d * Q y)
    (hB_hom : ∀ (s : K) (y : Fin 4 → K), B (fun m ↦ s * y m) = s ^ 2 * B y)
    (h : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al → ∀ k₁ k₂ : Fin 5,
      cross4 Q B (r4Vec cfg (q₀ / al) (q₁ / be) (q₂ / (be - al)) y₃ y₄) k₁ k₂) :
    (∀ z₃ z₄ : K, ∀ k₁ k₂ : Fin 5, cross4 Q B (r4Vec cfg 1 0 0 z₃ z₄) k₁ k₂) ∧
    (∀ z₃ z₄ : K, ∀ k₁ k₂ : Fin 5, cross4 Q B (r4Vec cfg 0 1 0 z₃ z₄) k₁ k₂) ∧
    (∀ z₃ z₄ : K, ∀ k₁ k₂ : Fin 5, cross4 Q B (r4Vec cfg 0 0 1 z₃ z₄) k₁ k₂) := by
  classical
  -- Helper: from a polynomial family `v : Fin 5 → Polynomial K` whose specialization away from `S`
  -- matches a scalar multiple `s(t) * r4Vec ...`, conclude `cross4 Q B (fun j ↦ (v j).eval 0) k₁ k₂`!
  have extract_limit : ∀ (v : Fin 5 → Polynomial K) (S : Finset K),
      (∀ t : K, t ∉ S → ∀ k₁ k₂ : Fin 5, cross4 Q B (fun j ↦ (v j).eval t) k₁ k₂) →
      ∀ k₁ k₂ : Fin 5, cross4 Q B (fun j ↦ (v j).eval 0) k₁ k₂ := by
    intro v S hv k₁ k₂
    obtain ⟨P1, hP1⟩ := hQ_poly (fun m ↦ v (k₁.succAbove m))
    obtain ⟨P2, hP2⟩ := hB_poly (fun m ↦ v (k₂.succAbove m))
    obtain ⟨P3, hP3⟩ := hQ_poly (fun m ↦ v (k₂.succAbove m))
    obtain ⟨P4, hP4⟩ := hB_poly (fun m ↦ v (k₁.succAbove m))
    have h0 := poly_eval_zero_of_cofinite (p := P1 * P2 - P3 * P4) S fun t ht ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, hP1, hP2, hP3, hP4]
      exact sub_eq_zero.mpr (hv t ht k₁ k₂)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, hP1, hP2, hP3, hP4] at h0
    exact sub_eq_zero.mp h0
  refine ⟨?_, ?_, ?_⟩
  · -- Limit 1: al = t, be = 1, y3 = z3 * q0 / t, y4 = z4 * q0 / t, multiply vector by t * (1 - t) / q0!
    intro z₃ z₄ k₁ k₂
    let p₀ : Polynomial K := Polynomial.C 1 - Polynomial.X
    let p₁ : Polynomial K := Polynomial.C (q₁ / q₀) * Polynomial.X * (Polynomial.C 1 - Polynomial.X)
    let p₂ : Polynomial K := Polynomial.C (q₂ / q₀) * Polynomial.X
    let p₃ : Polynomial K := Polynomial.C z₃ * (Polynomial.C 1 - Polynomial.X)
    let p₄ : Polynomial K := Polynomial.C z₄ * (Polynomial.C 1 - Polynomial.X)
    let v : Fin 5 → Polynomial K := r4Vec cfg p₀ p₁ p₂ p₃ p₄
    have hv0 : (fun j ↦ (v j).eval 0) = r4Vec cfg 1 0 0 z₃ z₄ := by
      funext j
      fin_cases cfg <;> fin_cases j <;> simp [v, r4Vec, p₀, p₁, p₂, p₃, p₄]
    rw [← hv0]
    refine extract_limit v {0, 1} (fun t ht k₁' k₂' ↦ ?_) k₁ k₂
    have ht0 : t ≠ 0 := fun h0 ↦ ht (by simp [h0])
    have ht1 : (1 : K) ≠ t := fun h1 ↦ ht (by simp [h1.symm])
    have hstep := h t 1 (z₃ * q₀ / t) (z₄ * q₀ / t) ht0 one_ne_zero ht1 k₁' k₂'
    have hscale : (fun j ↦ (v j).eval t) =
        fun j ↦ (t * (1 - t) / q₀) * r4Vec cfg (q₀ / t) (q₁ / 1) (q₂ / (1 - t)) (z₃ * q₀ / t) (z₄ * q₀ / t) j := by
      have h1mt : (1 : K) - t ≠ 0 := sub_ne_zero.mpr ht1
      funext j
      fin_cases cfg <;> fin_cases j <;>
        simp [v, r4Vec, p₀, p₁, p₂, p₃, p₄] <;> field_simp [hq0, ht0, h1mt]
    unfold cross4 at hstep ⊢
    rw [hscale]
    change Q (fun m ↦ (t * (1 - t) / q₀) * _) * B (fun m ↦ (t * (1 - t) / q₀) * _) =
           Q (fun m ↦ (t * (1 - t) / q₀) * _) * B (fun m ↦ (t * (1 - t) / q₀) * _)
    rw [hQ_hom, hB_hom, hQ_hom, hB_hom]
    linear_combination ((t * (1 - t) / q₀) ^ d * (t * (1 - t) / q₀) ^ 2) * hstep
  · -- Limit 2: al = 1, be = t, y3 = z3 * q1 / t, y4 = z4 * q1 / t, multiply vector by t * (t - 1) / q1!
    intro z₃ z₄ k₁ k₂
    let p₀ : Polynomial K := Polynomial.C (q₀ / q₁) * Polynomial.X * (Polynomial.X - Polynomial.C 1)
    let p₁ : Polynomial K := Polynomial.X - Polynomial.C 1
    let p₂ : Polynomial K := Polynomial.C (q₂ / q₁) * Polynomial.X
    let p₃ : Polynomial K := Polynomial.C z₃ * (Polynomial.X - Polynomial.C 1)
    let p₄ : Polynomial K := Polynomial.C z₄ * (Polynomial.X - Polynomial.C 1)
    let v : Fin 5 → Polynomial K := r4Vec cfg p₀ p₁ p₂ p₃ p₄
    have hv0 : (fun j ↦ (v j).eval 0) = fun j ↦ (-1 : K) * r4Vec cfg 0 1 0 z₃ z₄ j := by
      funext j
      fin_cases cfg <;> fin_cases j <;> simp [v, r4Vec, p₀, p₁, p₂, p₃, p₄]
    have hlim := extract_limit v {0, 1} (fun t ht k₁' k₂' ↦ ?_) k₁ k₂
    · rw [hv0] at hlim
      unfold cross4 at hlim ⊢
      change Q (fun m ↦ (-1 : K) * _) * B (fun m ↦ (-1 : K) * _) =
             Q (fun m ↦ (-1 : K) * _) * B (fun m ↦ (-1 : K) * _) at hlim
      rw [hQ_hom, hB_hom, hQ_hom, hB_hom] at hlim
      have hne : ((-1 : K) ^ d * (-1 : K) ^ 2) ≠ 0 := by simp
      have hmul : ((-1 : K) ^ d * (-1 : K) ^ 2) *
          (Q (fun m ↦ r4Vec cfg 0 1 0 z₃ z₄ (k₁.succAbove m)) * B (fun m ↦ r4Vec cfg 0 1 0 z₃ z₄ (k₂.succAbove m)) -
           Q (fun m ↦ r4Vec cfg 0 1 0 z₃ z₄ (k₂.succAbove m)) * B (fun m ↦ r4Vec cfg 0 1 0 z₃ z₄ (k₁.succAbove m))) = 0 := by
        linear_combination hlim
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hne)
    · have ht0 : t ≠ 0 := fun h0 ↦ ht (by simp [h0])
      have ht1 : t ≠ 1 := fun h1 ↦ ht (by simp [h1])
      have htm1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
      have hstep := h 1 t (z₃ * q₁ / t) (z₄ * q₁ / t) one_ne_zero ht0 ht1 k₁' k₂'
      have hscale : (fun j ↦ (v j).eval t) =
          fun j ↦ (t * (t - 1) / q₁) * r4Vec cfg (q₀ / 1) (q₁ / t) (q₂ / (t - 1)) (z₃ * q₁ / t) (z₄ * q₁ / t) j := by
        funext j
        fin_cases cfg <;> fin_cases j <;>
          simp [v, r4Vec, p₀, p₁, p₂, p₃, p₄] <;> field_simp [hq1, ht0, htm1]
      unfold cross4 at hstep ⊢
      rw [hscale]
      change Q (fun m ↦ (t * (t - 1) / q₁) * _) * B (fun m ↦ (t * (t - 1) / q₁) * _) =
             Q (fun m ↦ (t * (t - 1) / q₁) * _) * B (fun m ↦ (t * (t - 1) / q₁) * _)
      rw [hQ_hom, hB_hom, hQ_hom, hB_hom]
      linear_combination ((t * (t - 1) / q₁) ^ d * (t * (t - 1) / q₁) ^ 2) * hstep
  · -- Limit 3: al = 1, be = 1 + t, y3 = z3 * q2 / t, y4 = z4 * q2 / t, multiply vector by t * (1 + t) / q2!
    intro z₃ z₄ k₁ k₂
    let p₀ : Polynomial K := Polynomial.C (q₀ / q₂) * Polynomial.X * (Polynomial.C 1 + Polynomial.X)
    let p₁ : Polynomial K := Polynomial.C (q₁ / q₂) * Polynomial.X
    let p₂ : Polynomial K := Polynomial.C 1 + Polynomial.X
    let p₃ : Polynomial K := Polynomial.C z₃ * (Polynomial.C 1 + Polynomial.X)
    let p₄ : Polynomial K := Polynomial.C z₄ * (Polynomial.C 1 + Polynomial.X)
    let v : Fin 5 → Polynomial K := r4Vec cfg p₀ p₁ p₂ p₃ p₄
    have hv0 : (fun j ↦ (v j).eval 0) = r4Vec cfg 0 0 1 z₃ z₄ := by
      funext j
      fin_cases cfg <;> fin_cases j <;> simp [v, r4Vec, p₀, p₁, p₂, p₃, p₄]
    rw [← hv0]
    refine extract_limit v {0, -1} (fun t ht k₁' k₂' ↦ ?_) k₁ k₂
    have ht0 : t ≠ 0 := fun h0 ↦ ht (by simp [h0])
    have ht1 : 1 + t ≠ 0 := fun h1 ↦ ht (by simp [show t = -1 by linear_combination h1])
    have hne1 : 1 + t ≠ 1 := fun h1 ↦ ht0 (by linear_combination h1)
    have hstep := h 1 (1 + t) (z₃ * q₂ / t) (z₄ * q₂ / t) one_ne_zero ht1 hne1 k₁' k₂'
    have hscale : (fun j ↦ (v j).eval t) =
        fun j ↦ (t * (1 + t) / q₂) * r4Vec cfg (q₀ / 1) (q₁ / (1 + t)) (q₂ / ((1 + t) - 1)) (z₃ * q₂ / t) (z₄ * q₂ / t) j := by
      funext j
      fin_cases cfg <;> fin_cases j <;>
        simp [v, r4Vec, p₀, p₁, p₂, p₃, p₄] <;> field_simp [hq2, ht0, ht1]
    unfold cross4 at hstep ⊢
    rw [hscale]
    change Q (fun m ↦ (t * (1 + t) / q₂) * _) * B (fun m ↦ (t * (1 + t) / q₂) * _) =
           Q (fun m ↦ (t * (1 + t) / q₂) * _) * B (fun m ↦ (t * (1 + t) / q₂) * _)
    rw [hQ_hom, hB_hom, hQ_hom, hB_hom]
    linear_combination ((t * (1 + t) / q₂) ^ d * (t * (1 + t) / q₂) ^ 2) * hstep

-- Polynomial-in-t evaluation helpers for `b2Eval`, `q1Eval`, `q2Eval`, `q3Eval`:
theorem b2Eval_poly (p₁ p₂ : K) (f : Fin 4 → Polynomial K) :
    ∃ P : Polynomial K, ∀ t : K, P.eval t = b2Eval p₁ p₂ (fun m ↦ (f m).eval t) :=
  ⟨Polynomial.C p₁ * (f 0 - f 1) * (f 2 - f 3) + Polynomial.C p₂ * (f 0 - f 2) * (f 1 - f 3),
   fun t ↦ by simp [b2Eval]⟩

theorem q1Eval_poly (c : Fin 4 → K) (f : Fin 4 → Polynomial K) :
    ∃ P : Polynomial K, ∀ t : K, P.eval t = q1Eval c (fun m ↦ (f m).eval t) :=
  ⟨Polynomial.C (c 0) * f 0 + Polynomial.C (c 1) * f 1 +
   Polynomial.C (c 2) * f 2 + Polynomial.C (c 3) * f 3,
   fun t ↦ by simp [q1Eval]⟩

theorem q2Eval_poly (c01 c02 c03 c12 c13 c23 : K) (f : Fin 4 → Polynomial K) :
    ∃ P : Polynomial K, ∀ t : K, P.eval t = q2Eval c01 c02 c03 c12 c13 c23 (fun m ↦ (f m).eval t) :=
  ⟨Polynomial.C c01 * f 0 * f 1 + Polynomial.C c02 * f 0 * f 2 + Polynomial.C c03 * f 0 * f 3 +
   Polynomial.C c12 * f 1 * f 2 + Polynomial.C c13 * f 1 * f 3 + Polynomial.C c23 * f 2 * f 3,
   fun t ↦ by simp [q2Eval]⟩

theorem q3Eval_poly (t0 t1 t2 t3 : K) (f : Fin 4 → Polynomial K) :
    ∃ P : Polynomial K, ∀ t : K, P.eval t = q3Eval t0 t1 t2 t3 (fun m ↦ (f m).eval t) :=
  ⟨Polynomial.C t0 * f 0 * f 1 * f 2 + Polynomial.C t1 * f 0 * f 1 * f 3 +
   Polynomial.C t2 * f 0 * f 2 * f 3 + Polynomial.C t3 * f 1 * f 2 * f 3,
   fun t ↦ by simp [q3Eval]⟩

/-- The active condition on `(p₁, p₂)` for Case R4 `cfg`:
- `cfg = 0` (`01`) or `cfg = 2` (`23`): `p₂ ≠ 0`
- `cfg = 1` (`12`): `p₁ + p₂ ≠ 0`. -/
def R4Active (cfg : Fin 3) (p₁ p₂ : K) : Prop :=
  match cfg with
  | ⟨0, _⟩ => p₂ ≠ 0
  | ⟨1, _⟩ => p₁ + p₂ ≠ 0
  | ⟨2, _⟩ => p₂ ≠ 0

/-- **Degree-1 Killer for Case R4 (`01`, `12`, `23`)**: uses ONLY the 3 limits! -/
theorem kill_deg1_R4 [CharZero K] (cfg : Fin 3) {p₁ p₂ q₀ q₁ q₂ : K}
    (hp : R4Active cfg p₁ p₂) (hq0 : q₀ ≠ 0) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0)
    {c : Fin 4 → K}
    (h : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al → ∀ k₁ k₂ : Fin 5,
      cross4 (q1Eval c) (b2Eval p₁ p₂) (r4Vec cfg (q₀ / al) (q₁ / be) (q₂ / (be - al)) y₃ y₄) k₁ k₂) :
    ∀ m : Fin 4, c m = 0 := by
  obtain ⟨L1, L2, L3⟩ := r4_three_limits cfg hq0 hq1 hq2 (q1Eval c) (b2Eval p₁ p₂) 1
    (q1Eval_poly c) (b2Eval_poly p₁ p₂)
    (fun s y ↦ by rw [pow_one]; exact q1Eval_smul c s y) (b2Eval_smul p₁ p₂) h
  have hall : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 := by
    rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl
    · -- cfg = 0 (01): r4Vec 0 x0 x1 x2 y3 y4 = ![x0, x1, x2, y3, y4], p2 ≠ 0!
      change p₂ ≠ 0 at hp
      have e1 := L1 1 0 0 1 -- ![1,0,0,1,0]: face0=(0,0,1,0)[c2, 0], face1=(1,0,1,0)[c0+c2, p1]
      have e2 := L1 0 1 0 1 -- ![1,0,0,0,1]: face0=(0,0,0,1)[c3, 0], face1=(1,0,0,1)[c0+c3, -(p1+p2)]
      have e3 := L1 1 1 0 4 -- ![1,0,0,1,1]: face0=(0,0,1,1)[c2+c3, p2], face4=(1,0,0,1)[c0+c3, -(p1+p2)]
      have e4 := L1 1 1 1 4 -- ![1,0,0,1,1]: face1=(1,0,1,1), face4=(1,0,0,1)
      have e5 := L2 1 1 0 1 -- ![0,1,0,1,1]: face0=(1,0,1,1), face1=(0,0,1,1)[c2+c3, p2]
      have e6 := L2 1 1 1 4 -- ![0,1,0,1,1]: face1=(0,0,1,1)[c2+c3, p2], face4=(0,1,0,1)[c1+c3, p1]
      have e7 := L3 1 1 2 4 -- ![0,0,1,1,1]: face2=(0,0,1,1)[c2+c3, p2], face4=(0,0,1,1)[c2+c3, p2]
      have e8 := L1 1 1 0 3 -- ![1,0,0,1,1]: face0=(0,0,1,1)[c2+c3, p2], face3=(1,0,0,1)[c0+c3]
      have e9 := L1 1 1 0 2 -- ![1,0,0,1,1]: face0=(0,0,1,1)[c2+c3, p2], face2=(1,0,1,1)
      have e10 := L1 1 0 3 4 -- ![1,0,0,1,0]: face3=(1,0,0,0)[c0, 0], face4=(1,0,0,1)[c0+c3, -(p1+p2)]
      have e11 := L2 1 0 3 4 -- ![0,1,0,1,0]: face3=(0,1,0,0)[c1, 0], face4=(0,1,0,1)[c1+c3, p1]
      have e12 := L3 1 0 3 4 -- ![0,0,1,1,0]: face3=(0,0,1,0)[c2, 0], face4=(0,0,1,1)[c2+c3, p2]
      have e13 := L1 0 1 4 3 -- ![1,0,0,0,1]: face4=(1,0,0,0)[c0, 0], face3=(1,0,0,1)[c0+c3, -(p1+p2)]
      have e14 := L3 0 1 4 3 -- ![0,0,1,0,1]: face4=(0,0,1,0)[c2, 0], face3=(0,0,1,1)[c2+c3, p2]
      have e15 := L3 0 1 0 4 -- ![0,0,1,0,1]: face0=(0,1,0,1)[c1+c3, p1], face4=(0,0,1,0)[c2, 0]
      have e16 := L3 1 0 0 3 -- ![0,0,1,1,0]: face0=(0,1,1,0)[c1+c2, -(p1+p2)], face3=(0,0,1,0)[c2, 0]
      have e17 := L2 1 0 0 3 -- ![0,1,0,1,0]: face0=(1,0,1,0)[c0+c2, p1], face3=(0,1,0,0)[c1, 0]
      have e18 := L2 0 1 0 4 -- ![0,1,0,0,1]: face0=(1,0,0,1)[c0+c3, -(p1+p2)], face4=(0,1,0,0)[c1, 0]
      have e19 := L1 1 1 0 4 -- face0=(0,0,1,1), face4=(1,0,0,1)
      have e20 := L1 1 2 0 4
      have e21 := L2 1 2 1 4
      have e22 := L3 1 2 0 2
      simp only [cross4, q1Eval, b2Eval, r4Vec, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at e12 e14 e16 e17 e18 e3 e6 e20 e21 e22
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination e12 : c 2 * p₂ = 0)).resolve_right hp
      have hc3 : c 3 = 0 := by
        -- Use L3 1 2 2 4? No, use L3 1 1 0 2? Wait: L3 0 1 2 3:
        -- ![0,0,1,0,1]: face2=(0,0,0,1)[c3, 0], face3=(0,0,1,1)[c2+c3, p2]!
        have e23 := L3 0 1 2 3
        simp only [cross4, q1Eval, b2Eval, r4Vec, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val] at e23
        exact (mul_eq_zero.mp (by linear_combination e23 : c 3 * p₂ = 0)).resolve_right hp
      have hc0 : c 0 = 0 := by
        -- L1 1 1 3 0: ![1,0,0,1,1]: face3=(1,0,0,1)[c0+c3], face0=(0,0,1,1)[c2+c3, p2]!
        rw [hc2, hc3] at e3
        exact (mul_eq_zero.mp (by linear_combination -e3 : c 0 * p₂ = 0)).resolve_right hp
      have hc1 : c 1 = 0 := by
        -- L2 1 1 4 1: face4=(0,1,0,1)[c1+c3], face1=(0,0,1,1)[c2+c3, p2]!
        rw [hc2, hc3] at e6
        exact (mul_eq_zero.mp (by linear_combination -e6 : c 1 * p₂ = 0)).resolve_right hp
      exact ⟨hc0, hc1, hc2, hc3⟩
    · -- cfg = 1 (12): r4Vec 1 x0 x1 x2 y3 y4 = ![y3, x0, x1, x2, y4], p1 + p2 ≠ 0!
      change p₁ + p₂ ≠ 0 at hp
      -- On L1 1 1 = ![1,1,0,0,1]: face1=(1,0,0,1)[c0+c3, -(p1+p2)], face2=(1,1,0,1), face3=(1,1,0,1), face4=(1,1,0,0)
      -- On L2 1 1 = ![1,0,1,0,1]: face2=(1,0,0,1)[c0+c3, -(p1+p2)], face4=(1,0,1,0)[c0+c2, p1]
      -- Wait: ![1, 0, 1, 0, 0] -> face0=(0,1,0,0)[c1, 0], face4=(1,0,1,0)[c0+c2, p1]
      -- Better: look for -(p1+p2) (pairs {0,3} and {1,2})!
      -- On L1 0 1 = ![0,1,0,0,1]: face0=(1,0,0,1)[c0+c3, -(p1+p2)], face4=(0,1,0,0)[c1, 0]! -> c1*(p1+p2)=0!!
      -- On L2 1 0 = ![1,0,1,0,0]: face4=(1,0,1,0), face0=(0,1,0,0)! No, {1,2}:
      -- On L2 0 1 = ![0,0,1,0,1]: face1=(0,1,0,1), face4=(0,0,1,0)!
      -- On L1 1 0 = ![1,1,0,0,0]: face0=(1,0,0,0)[c0, 0], face1=(1,0,0,0)[c0, 0]!
      -- On L2 1 1 = ![1,0,1,0,1]: face2=(1,0,0,1)[c0+c3, -(p1+p2)], face0=(0,1,0,1)[c1+c3, p1], face4=(1,0,1,0)!
      -- On L1 1 1 = ![1,1,0,0,1]: face1=(1,0,0,1)[c0+c3, -(p1+p2)]!
      -- On L3 1 0 = ![1,0,0,1,0]: face0=(0,0,1,0)[c2, 0], face1=(1,0,1,0), face2=(1,0,1,0), face4=(1,0,0,1)[c0+c3, -(p1+p2)]! -> c2*(p1+p2)=0!!
      -- On L1 0 1 = ![0,1,0,0,1]: face1=(0,0,0,1)[c3, 0], face0=(1,0,0,1)[c0+c3, -(p1+p2)]! -> c3*(p1+p2)=0!!
      -- On L3 1 0 = ![1,0,0,1,0]: face3=(1,0,0,0)[c0, 0], face4=(1,0,0,1)[c0+c3, -(p1+p2)]! -> c0*(p1+p2)=0!!
      have e1 := L1 0 1 0 4 -- face0=(1,0,0,1)[-(p1+p2)], face4=(0,1,0,0)[c1, 0]
      have e2 := L1 0 1 0 1 -- face0=(1,0,0,1)[-(p1+p2)], face1=(0,0,0,1)[c3, 0]
      have e3 := L3 1 0 4 0 -- face4=(1,0,0,1)[-(p1+p2)], face0=(0,0,1,0)[c2, 0]
      have e4 := L3 1 0 4 3 -- face4=(1,0,0,1)[-(p1+p2)], face3=(1,0,0,0)[c0, 0]
      simp only [cross4, q1Eval, b2Eval, r4Vec, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at e1 e2 e3 e4
      have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination e4 : c 0 * (p₁ + p₂) = 0)).resolve_right hp
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination e1 : c 1 * (p₁ + p₂) = 0)).resolve_right hp
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination e3 : c 2 * (p₁ + p₂) = 0)).resolve_right hp
      have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination e2 : c 3 * (p₁ + p₂) = 0)).resolve_right hp
      exact ⟨hc0, hc1, hc2, hc3⟩
    · -- cfg = 2 (23): r4Vec 2 x0 x1 x2 y3 y4 = ![y3, y4, x0, x1, x2], p2 ≠ 0!
      change p₂ ≠ 0 at hp
      -- Mirror of cfg = 0! Look for {0,1} (b2 = p2):
      -- L1 1 0 = ![1,0,1,0,0], L1 0 1 = ![0,1,1,0,0]:
      -- On L1 0 1 = ![0,1,1,0,0]: face0=(1,1,0,0)[p2], face1=(0,1,0,0)[c1, 0], face2=(0,1,0,0)[c1, 0]!
      -- On L1 1 0 = ![1,0,1,0,0]: face1=(1,1,0,0)[p2], face0=(0,1,0,0)[c1, 0], face2=(1,0,0,0)[c0, 0]!
      -- On L2 1 1 = ![1,1,0,1,0]: face4=(1,1,0,1), face3=(1,1,0,0)[p2], face0=(1,0,1,0)
      -- On L3 1 1 = ![1,1,0,0,1]: face4=(1,1,0,0)[p2], face0=(1,0,0,1), face1=(1,0,0,1)
      have e1 := L1 1 0 1 2 -- face1=(1,1,0,0)[p2], face2=(1,0,0,0)[c0, 0]
      have e2 := L1 1 0 1 0 -- face1=(1,1,0,0)[p2], face0=(0,1,0,0)[c1, 0]
      have e3 := L2 1 1 3 0 -- ![1,1,0,1,0]: face3=(1,1,0,0)[p2], face0=(1,0,1,0)[c0+c2]
      have e4 := L3 1 1 4 0 -- ![1,1,0,0,1]: face4=(1,1,0,0)[p2], face0=(1,0,0,1)[c0+c3]
      simp only [cross4, q1Eval, b2Eval, r4Vec, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at e1 e2 e3 e4
      have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination -e1 : c 0 * p₂ = 0)).resolve_right hp
      have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination -e2 : c 1 * p₂ = 0)).resolve_right hp
      rw [hc0, hc1] at e3 e4
      have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination -e3 : c 2 * p₂ = 0)).resolve_right hp
      have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination -e4 : c 3 * p₂ = 0)).resolve_right hp
      exact ⟨hc0, hc1, hc2, hc3⟩
  intro m; fin_cases m
  · exact hall.1
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2

/-- **Degree-2 Killer for Case R4 (`01`, `12`, `23`)**: 3 limits kill 5/6 + single finite-diff kills the last 1! -/
theorem kill_deg2_R4 [CharZero K] (cfg : Fin 3) {p₁ p₂ q₀ q₁ q₂ : K}
    (hp : R4Active cfg p₁ p₂) (hq0 : q₀ ≠ 0) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0)
    {c01 c02 c03 c12 c13 c23 : K}
    (h : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al → ∀ k₁ k₂ : Fin 5,
      cross4 (q2Eval c01 c02 c03 c12 c13 c23) (b2Eval p₁ p₂)
        (r4Vec cfg (q₀ / al) (q₁ / be) (q₂ / (be - al)) y₃ y₄) k₁ k₂) :
    ∃ lam : K,
      c01 = lam * p₂ ∧ c02 = lam * p₁ ∧ c03 = lam * -(p₁ + p₂) ∧
      c12 = lam * -(p₁ + p₂) ∧ c13 = lam * p₁ ∧ c23 = lam * p₂ := by
  obtain ⟨L1, L2, L3⟩ := r4_three_limits cfg hq0 hq1 hq2
    (q2Eval c01 c02 c03 c12 c13 c23) (b2Eval p₁ p₂) 2
    (q2Eval_poly c01 c02 c03 c12 c13 c23) (b2Eval_poly p₁ p₂)
    (q2Eval_smul c01 c02 c03 c12 c13 c23) (b2Eval_smul p₁ p₂) h
  rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl
  · -- cfg = 0 (01): p₂ ≠ 0, lam = c23 / p₂!
    change p₂ ≠ 0 at hp
    have e1 := L1 1 0 1 4 -- ![1,0,0,1,0]: face1=(1,0,1,0)[c02 vs p1], face4=(1,0,0,1)[c03 vs -(p1+p2)]
    have e2 := L1 1 1 0 4 -- ![1,0,0,1,1]: face0=(0,0,1,1)[c23 vs p2], face4=(1,0,0,1)[c03 vs -(p1+p2)]
    have e3 := L1 1 0 3 1 -- face3=(1,0,0,0)[0] -> skip; use L1 1 1 0 1: face0=(0,0,1,1)[c23 vs p2], face1=(1,0,1,1)
    have e4 := L2 1 1 1 4 -- ![0,1,0,1,1]: face1=(0,0,1,1)[c23 vs p2], face4=(0,1,0,1)[c13 vs p1]
    have e5 := L3 1 0 0 4 -- ![0,0,1,1,0]: face0=(0,1,1,0)[c12 vs -(p1+p2)], face4=(0,0,1,1)[c23 vs p2]
    have e6 := L1 1 0 1 2 -- ![1,0,0,1,0]: face1=(1,0,1,0), face2=(1,0,1,0)
    -- Get c02 directly against c23: on L1 1 1, face0=(0,0,1,1)[c23 vs p2], face3=(1,0,0,1)[c03]!
    -- On L1 1 1, face1=(1,0,1,1)[c02+c03+c23, p1-(p1+p2)+p2 = 0!] Wait: use L1 1 2 0 1!
    have e7 := L1 1 2 0 1
    simp only [cross4, q2Eval, b2Eval, r4Vec, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at e2 e4 e5 e7
    have hc03 : c03 * p₂ = c23 * -(p₁ + p₂) := by linear_combination -e2
    have hc13 : c13 * p₂ = c23 * p₁ := by linear_combination -e4
    have hc12 : c12 * p₂ = c23 * -(p₁ + p₂) := by linear_combination e5
    -- From e7: (c23*2)*(p1 + 2*(-(p1+p2)) + 2*p2) = (c02 + 2*c03 + 2*c23)*(2*p2)
    have hc02 : c02 * p₂ = c23 * p₁ := by
      have h' : (c02 * p₂ - c23 * p₁) * 2 = 0 := by
        linear_combination -e7 - 4 * hc03
      have h2ne : (2 : K) ≠ 0 := two_ne_zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right h2ne)
    -- Now kill the last 1 variable `c01` via 4-point finite difference in (y₃, y₄) at (al, be) = (1, 2) on (0, 4)!
    have f11 := h 1 2 1 1 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f10 := h 1 2 1 0 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f01 := h 1 2 0 1 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f00 := h 1 2 0 0 one_ne_zero two_ne_zero (by norm_num) 0 4
    simp only [cross4, q2Eval, b2Eval, r4Vec, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at f11 f10 f01 f00
    -- Notice: after shifting c := c - (c23/p2)*B, ONLY c01 - c23 survives in the (y3*y4) coeff!
    let lam : K := c23 / p₂
    have h23' : c23 = lam * p₂ := by dsimp only [lam]; exact (div_mul_cancel₀ c23 hp).symm
    have h02' : c02 = lam * p₁ := by dsimp only [lam]; field_simp [hp]; linear_combination hc02
    have h03' : c03 = lam * -(p₁ + p₂) := by dsimp only [lam]; field_simp [hp]; linear_combination hc03
    have h12' : c12 = lam * -(p₁ + p₂) := by dsimp only [lam]; field_simp [hp]; linear_combination hc12
    have h13' : c13 = lam * p₁ := by dsimp only [lam]; field_simp [hp]; linear_combination hc13
    have h21 : (2 : K) - 1 = 1 := by norm_num
    simp only [h23', h02', h03', h12', h13', h21, div_one] at f11 f10 f01 f00
    have hfd : (lam * p₂ - c01) * (q₀ * (q₁ / 2) * p₂) = 0 := by
      linear_combination f11 - f10 - f01 + f00
    have hne : q₀ * (q₁ / 2) * p₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hp
    have h01' : c01 = lam * p₂ := (sub_eq_zero.mp ((mul_eq_zero.mp hfd).resolve_right hne)).symm
    exact ⟨lam, h01', h02', h03', h12', h13', h23'⟩
  · -- cfg = 1 (12): p₁ + p₂ ≠ 0, lam = c03 / -(p₁ + p₂)!
    change p₁ + p₂ ≠ 0 at hp
    have hnp : -(p₁ + p₂) ≠ 0 := neg_ne_zero.mpr hp
    have e01 := L1 1 1 0 4
    have e02 := L2 1 1 2 4
    have e13 := L2 1 1 2 0
    have e23 := L3 1 1 4 0
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval, r4Vec] at e01 e02 e13 e23
    let lam : K := c03 / -(p₁ + p₂)
    have h03' : c03 = lam * -(p₁ + p₂) := by dsimp only [lam]; exact (div_mul_cancel₀ c03 hnp).symm
    have h01' : c01 = lam * p₂ := by dsimp only [lam]; field_simp [hnp]; linear_combination e01
    have h02' : c02 = lam * p₁ := by dsimp only [lam]; field_simp [hnp]; linear_combination e02
    have h13' : c13 = lam * p₁ := by dsimp only [lam]; field_simp [hnp]; linear_combination e13
    have h23' : c23 = lam * p₂ := by dsimp only [lam]; field_simp [hnp]; linear_combination e23
    have f11 := h 1 2 1 1 one_ne_zero two_ne_zero (by norm_num) 1 4
    have f10 := h 1 2 1 0 one_ne_zero two_ne_zero (by norm_num) 1 4
    have f01 := h 1 2 0 1 one_ne_zero two_ne_zero (by norm_num) 1 4
    have f00 := h 1 2 0 0 one_ne_zero two_ne_zero (by norm_num) 1 4
    have h21 : (2 : K) - 1 = 1 := by norm_num
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval, r4Vec, h21] at f11 f10 f01 f00
    simp only [h03', h01', h02', h13', h23'] at f11 f10 f01 f00
    have hfd : (c12 - lam * -(p₁ + p₂)) * (q₀ * (q₁ / 2) * (p₁ + p₂)) = 0 := by
      linear_combination f11 - f10 - f01 + f00
    have hne : q₀ * (q₁ / 2) * (p₁ + p₂) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hp
    have h12' : c12 = lam * -(p₁ + p₂) := sub_eq_zero.mp ((mul_eq_zero.mp hfd).resolve_right hne)
    exact ⟨lam, h01', h02', h03', h12', h13', h23'⟩
  · -- cfg = 2 (23): p₂ ≠ 0, lam = c01 / p₂!
    change p₂ ≠ 0 at hp
    have e12 := L1 0 1 0 4
    have e02 := L2 1 1 3 0
    have e03 := L3 1 1 4 0
    have e13 := L3 2 1 4 3
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval, r4Vec] at e12 e02 e03 e13
    let lam : K := c01 / p₂
    have h01' : c01 = lam * p₂ := by dsimp only [lam]; exact (div_mul_cancel₀ c01 hp).symm
    have h12' : c12 = lam * -(p₁ + p₂) := by dsimp only [lam]; field_simp [hp]; linear_combination -e12
    have h02' : c02 = lam * p₁ := by dsimp only [lam]; field_simp [hp]; linear_combination -e02
    have h03' : c03 = lam * -(p₁ + p₂) := by dsimp only [lam]; field_simp [hp]; linear_combination -e03
    have h13' : c13 = lam * p₁ := by
      simp only [h01', h03'] at e13
      have h' : (c13 - lam * p₁) * p₂ = 0 := by linear_combination -e13 / 2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hp)
    have f11 := h 1 2 1 1 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f10 := h 1 2 1 0 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f01 := h 1 2 0 1 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f00 := h 1 2 0 0 one_ne_zero two_ne_zero (by norm_num) 0 4
    have h21 : (2 : K) - 1 = 1 := by norm_num
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, cross4, q2Eval, b2Eval, r4Vec, h21] at f11 f10 f01 f00
    simp only [h01', h02', h03', h12', h13'] at f11 f10 f01 f00
    have hfd : (c23 - lam * p₂) * ((q₁ / 2) * q₂ * p₂) = 0 := by
      linear_combination f11 - f10 - f01 + f00
    have hne : (q₁ / 2) * q₂ * p₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (div_ne_zero hq1 two_ne_zero) hq2) hp
    have h23' : c23 = lam * p₂ := sub_eq_zero.mp ((mul_eq_zero.mp hfd).resolve_right hne)
    exact ⟨lam, h01', h02', h03', h12', h13', h23'⟩

/-- **Degree-3 Killer for Case R4 (`01`, `12`, `23`)**: 3 limits kill 2/4 + 2 finite diffs kill the rest! -/
theorem kill_deg3_R4 [CharZero K] (cfg : Fin 3) {p₁ p₂ q₀ q₁ q₂ : K}
    (hp : R4Active cfg p₁ p₂) (hq0 : q₀ ≠ 0) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0)
    {t0 t1 t2 t3 : K}
    (h : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al → ∀ k₁ k₂ : Fin 5,
      cross4 (q3Eval t0 t1 t2 t3) (b2Eval p₁ p₂)
        (r4Vec cfg (q₀ / al) (q₁ / be) (q₂ / (be - al)) y₃ y₄) k₁ k₂) :
    t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0 := by
  obtain ⟨L1, L2, L3⟩ := r4_three_limits cfg hq0 hq1 hq2
    (q3Eval t0 t1 t2 t3) (b2Eval p₁ p₂) 3
    (q3Eval_poly t0 t1 t2 t3) (b2Eval_poly p₁ p₂)
    (q3Eval_smul t0 t1 t2 t3) (b2Eval_smul p₁ p₂) h
  rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl
  · -- cfg = 0 (01): p₂ ≠ 0
    change p₂ ≠ 0 at hp
    -- L1 1 1 = ![1,0,0,1,1]: face0=(0,0,1,1)[0, p2], face1=(1,0,1,1)[t2] -> t2 * p2 = 0!
    -- L2 1 1 = ![0,1,0,1,1]: face1=(0,0,1,1)[0, p2], face0=(1,0,1,1)[t2], face2=(0,1,1,1)[t3] -> t3 * p2 = 0!
    have e2 := L1 1 1 1 0
    have e3 := L2 1 1 2 1
    simp only [cross4, q3Eval, b2Eval, r4Vec, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at e2 e3
    have ht2 : t2 = 0 := (mul_eq_zero.mp (by linear_combination e2 : t2 * p₂ = 0)).resolve_right hp
    have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination e3 : t3 * p₂ = 0)).resolve_right hp
    -- Remaining: t0, t1. On (2, 4) at (al, be) = (1, 2):
    -- coeff of y3^2 * y4 is `-p2 * t1 * x0 * x1`, coeff of y3 * y4 is `-p2 * x0 * x1 * x2 * (t0 - t1)`!
    have f21 := h 1 2 2 1 one_ne_zero two_ne_zero (by norm_num) 2 4
    have f11 := h 1 2 1 1 one_ne_zero two_ne_zero (by norm_num) 2 4
    have f01 := h 1 2 0 1 one_ne_zero two_ne_zero (by norm_num) 2 4
    have f20 := h 1 2 2 0 one_ne_zero two_ne_zero (by norm_num) 2 4
    have f10 := h 1 2 1 0 one_ne_zero two_ne_zero (by norm_num) 2 4
    have f00 := h 1 2 0 0 one_ne_zero two_ne_zero (by norm_num) 2 4
    simp only [cross4, q3Eval, b2Eval, r4Vec, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at f21 f11 f01 f20 f10 f00
    rw [ht2, ht3] at f21 f11 f01 f20 f10 f00
    -- Second difference in y3 of first difference in y4 extracts `2 * [y3^2 * y4]`:
    have hd2 : t1 * (q₀ * (q₁ / 2) * p₂) = 0 := by
      have h' : (-2 : K) * (t1 * (q₀ * (q₁ / 2) * p₂)) = 0 := by
        linear_combination (f21 - 2 * f11 + f01) - (f20 - 2 * f10 + f00)
      exact (mul_eq_zero.mp h').resolve_left (by norm_num)
    have ht1 : t1 = 0 := (mul_eq_zero.mp hd2).resolve_right
      (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hp)
    rw [ht1] at f11 f10 f01 f00
    have hd1 : t0 * (q₀ * (q₁ / 2) * (q₂ / (2 - 1)) * p₂) = 0 := by
      linear_combination -(f11 - f10 - f01 + f00)
    have ht0 : t0 = 0 := (mul_eq_zero.mp hd1).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero))
        (div_ne_zero hq2 (by norm_num))) hp)
    exact ⟨ht0, ht1, ht2, ht3⟩
  · -- cfg = 1 (12): p₁ + p₂ ≠ 0
    change p₁ + p₂ ≠ 0 at hp
    -- L1 1 1 = ![1,1,0,0,1]: face1=(1,0,0,1)[0, -(p1+p2)], face2=(1,1,0,1)[t1] -> t1*(p1+p2)=0!
    -- L2 1 1 = ![1,0,1,0,1]: face2=(1,0,0,1)[0, -(p1+p2)], face1=(1,1,0,1)[t1], face3=(1,0,1,1)[t2] -> t2*(p1+p2)=0!
    have e1 := L1 1 1 2 1
    have e2 := L2 1 1 3 2
    simp only [cross4, q3Eval, b2Eval, r4Vec, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at e1 e2
    have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination -e1 : t1 * (p₁ + p₂) = 0)).resolve_right hp
    have ht2 : t2 = 0 := (mul_eq_zero.mp (by linear_combination -e2 : t2 * (p₁ + p₂) = 0)).resolve_right hp
    -- Remaining: t0, t3.
    -- On (1, 4): [y3^2 * y4] is `t0 * x0 * x1 * (p1 + p2)`!
    -- On (0, 3): [y3 * y4^2] is `-t3 * x1 * x2 * (p1 + p2)`!
    have f21 := h 1 2 2 1 one_ne_zero two_ne_zero (by norm_num) 1 4
    have f11 := h 1 2 1 1 one_ne_zero two_ne_zero (by norm_num) 1 4
    have f01 := h 1 2 0 1 one_ne_zero two_ne_zero (by norm_num) 1 4
    have f20 := h 1 2 2 0 one_ne_zero two_ne_zero (by norm_num) 1 4
    have f10 := h 1 2 1 0 one_ne_zero two_ne_zero (by norm_num) 1 4
    have f00 := h 1 2 0 0 one_ne_zero two_ne_zero (by norm_num) 1 4
    simp only [cross4, q3Eval, b2Eval, r4Vec, fin5_sa_10, fin5_sa_11, fin5_sa_12, fin5_sa_13, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at f21 f11 f01 f20 f10 f00
    rw [ht1, ht2] at f21 f11 f01 f20 f10 f00
    have hd0 : t0 * (q₀ * (q₁ / 2) * (p₁ + p₂)) = 0 := by
      have h' : (2 : K) * (t0 * (q₀ * (q₁ / 2) * (p₁ + p₂))) = 0 := by
        linear_combination (f21 - 2 * f11 + f01) - (f20 - 2 * f10 + f00)
      exact (mul_eq_zero.mp h').resolve_left two_ne_zero
    have ht0 : t0 = 0 := (mul_eq_zero.mp hd0).resolve_right
      (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hp)
    have g12 := h 1 2 1 2 one_ne_zero two_ne_zero (by norm_num) 0 3
    have g11 := h 1 2 1 1 one_ne_zero two_ne_zero (by norm_num) 0 3
    have g10 := h 1 2 1 0 one_ne_zero two_ne_zero (by norm_num) 0 3
    have g02 := h 1 2 0 2 one_ne_zero two_ne_zero (by norm_num) 0 3
    have g01 := h 1 2 0 1 one_ne_zero two_ne_zero (by norm_num) 0 3
    have g00 := h 1 2 0 0 one_ne_zero two_ne_zero (by norm_num) 0 3
    simp only [cross4, q3Eval, b2Eval, r4Vec, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at g12 g11 g10 g02 g01 g00
    rw [ht0, ht1, ht2] at g12 g11 g10 g02 g01 g00
    have hd3 : t3 * ((q₁ / 2) * (q₂ / (2 - 1)) * (p₁ + p₂)) = 0 := by
      have h' : (-2 : K) * (t3 * ((q₁ / 2) * (q₂ / (2 - 1)) * (p₁ + p₂))) = 0 := by
        linear_combination (g12 - 2 * g11 + g10) - (g02 - 2 * g01 + g00)
      exact (mul_eq_zero.mp h').resolve_left (by norm_num)
    have ht3 : t3 = 0 := (mul_eq_zero.mp hd3).resolve_right
      (mul_ne_zero (mul_ne_zero (div_ne_zero hq1 two_ne_zero) (div_ne_zero hq2 (by norm_num))) hp)
    exact ⟨ht0, ht1, ht2, ht3⟩
  · -- cfg = 2 (23): p₂ ≠ 0
    change p₂ ≠ 0 at hp
    -- L2 1 1 = ![1,1,0,1,0]: face3=(1,1,0,0)[0, p2], face2=(1,1,1,0)[t0] -> t0*p2=0!
    -- L3 1 1 = ![1,1,0,0,1]: face4=(1,1,0,0)[0, p2], face2=(1,1,0,1)[t1] -> t1*p2=0!
    have e0 := L2 1 1 2 3
    have e1 := L3 1 1 2 4
    simp only [cross4, q3Eval, b2Eval, r4Vec, fin5_sa_20, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_30, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at e0 e1
    have ht0 : t0 = 0 := (mul_eq_zero.mp (by linear_combination e0 : t0 * p₂ = 0)).resolve_right hp
    have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination e1 : t1 * p₂ = 0)).resolve_right hp
    -- Remaining: t2, t3. On (0, 4): [y3 * y4^2] is `p2 * t2 * x1 * x2`, then [y3 * y4] is `p2 * t3 * x0 * x1 * x2`!
    have f12 := h 1 2 1 2 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f11 := h 1 2 1 1 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f10 := h 1 2 1 0 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f02 := h 1 2 0 2 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f01 := h 1 2 0 1 one_ne_zero two_ne_zero (by norm_num) 0 4
    have f00 := h 1 2 0 0 one_ne_zero two_ne_zero (by norm_num) 0 4
    simp only [cross4, q3Eval, b2Eval, r4Vec, fin5_sa_00, fin5_sa_01, fin5_sa_02, fin5_sa_03, fin5_sa_40, fin5_sa_41, fin5_sa_42, fin5_sa_43, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at f12 f11 f10 f02 f01 f00
    rw [ht0, ht1] at f12 f11 f10 f02 f01 f00
    have hd2 : t2 * ((q₁ / 2) * (q₂ / (2 - 1)) * p₂) = 0 := by
      have h' : (2 : K) * (t2 * ((q₁ / 2) * (q₂ / (2 - 1)) * p₂)) = 0 := by
        linear_combination (f12 - 2 * f11 + f10) - (f02 - 2 * f01 + f00)
      exact (mul_eq_zero.mp h').resolve_left two_ne_zero
    have ht2 : t2 = 0 := (mul_eq_zero.mp hd2).resolve_right
      (mul_ne_zero (mul_ne_zero (div_ne_zero hq1 two_ne_zero) (div_ne_zero hq2 (by norm_num))) hp)
    rw [ht2] at f11 f10 f01 f00
    have hd3 : t3 * (q₀ * (q₁ / 2) * (q₂ / (2 - 1)) * p₂) = 0 := by
      linear_combination f11 - f10 - f01 + f00
    have ht3 : t3 = 0 := (mul_eq_zero.mp hd3).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero))
        (div_ne_zero hq2 (by norm_num))) hp)
    exact ⟨ht0, ht1, ht2, ht3⟩

/-- **Constant-weight Degree-3 Killer for Case R4 (`01`, `12`, `23`)**:
Uses ONLY `c k₁ ≠ 0` on the rank-6 face `k₁` (`0` for `01`, `2` for `12`, `4` for `23`) and
the full pairwise cross-equation `∀ k₁ k₂, Q3(face k₁) * c k₂ = Q3(face k₂) * c k₁`! -/
theorem kill_deg3_R4_const [CharZero K] (cfg : Fin 3) {q₀ q₁ q₂ : K} {c : Fin 5 → K}
    (hq0 : q₀ ≠ 0) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0)
    (hc1 : c (match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4) ≠ 0)
    {t0 t1 t2 t3 : K}
    (h : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al → ∀ k₁ k₂ : Fin 5,
      q3Eval t0 t1 t2 t3 (fun m ↦ r4Vec cfg (q₀ / al) (q₁ / be) (q₂ / (be - al)) y₃ y₄ (k₁.succAbove m)) * c k₂ =
      q3Eval t0 t1 t2 t3 (fun m ↦ r4Vec cfg (q₀ / al) (q₁ / be) (q₂ / (be - al)) y₃ y₄ (k₂.succAbove m)) * c k₁) :
    t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0 := by
  have h21 : (2 : K) - 1 = 1 := by norm_num
  have h31 : (3 : K) - 1 = 2 := by norm_num
  have h32 : (3 : K) - 2 = 1 := by norm_num
  rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl
  · -- cfg = 0 (01): c 0 ≠ 0
    change c 0 ≠ 0 at hc1
    have f : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al →
        q3Eval t0 t1 t2 t3 ![q₁ / be, q₂ / (be - al), y₃, y₄] * c 4 =
        q3Eval t0 t1 t2 t3 ![q₀ / al, q₁ / be, q₂ / (be - al), y₃] * c 0 := fun al be y₃ y₄ ha hb hab ↦ by
      simpa [r4Vec, q3Eval] using h al be y₃ y₄ ha hb hab 0 4
    by_cases hc2 : c 4 = 0
    · have g1 := f 1 2 0 0 one_ne_zero two_ne_zero (by norm_num)
      have g2 := f 1 2 1 0 one_ne_zero two_ne_zero (by norm_num)
      have g3 := f 1 3 1 0 one_ne_zero (by norm_num) (by norm_num)
      rw [hc2, mul_zero] at g1 g2 g3
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, q3Eval, h21, h31] at g1 g2 g3
      have ht0 : t0 = 0 := by
        have h' : t0 * (q₀ * (q₁ / 2) * q₂ * c 0) = 0 := by linear_combination -g1
        exact (mul_eq_zero.mp h').resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hq2) hc1)
      simp only [ht0] at g2 g3
      have e2 : t1 * q₀ * (q₁ / 2) + t2 * q₀ * q₂ + t3 * (q₁ / 2) * q₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination -g2 : (t1 * q₀ * (q₁ / 2) + t2 * q₀ * q₂ + t3 * (q₁ / 2) * q₂) * c 0 = 0)).resolve_right hc1
      have e3 : t1 * q₀ * (q₁ / 3) + t2 * q₀ * (q₂ / 2) + t3 * (q₁ / 3) * (q₂ / 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination -g3 : (t1 * q₀ * (q₁ / 3) + t2 * q₀ * (q₂ / 2) + t3 * (q₁ / 3) * (q₂ / 2)) * c 0 = 0)).resolve_right hc1
      have p1 := h 1 3 0 1 one_ne_zero (by norm_num) (by norm_num) 0 1
      have p2 := h 2 3 0 1 two_ne_zero (by norm_num) (by norm_num) 0 1
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, r4Vec, q3Eval, h31, h32] at p1 p2
      have ht1 : t1 = 0 := by
        have h' : t1 * (q₀ * q₂ * c 0) = 0 := by linear_combination -(4 * p1 - 2 * p2)
        exact (mul_eq_zero.mp h').resolve_right (mul_ne_zero (mul_ne_zero hq0 hq2) hc1)
      simp only [ht1] at e2 e3
      have ht2 : t2 = 0 := by
        have h' : t2 * (q₀ * q₂) = 0 := by linear_combination 6 * e3 - 2 * e2
        exact (mul_eq_zero.mp h').resolve_right (mul_ne_zero hq0 hq2)
      simp only [ht2] at e2
      have ht3 : t3 = 0 := by
        have h' : t3 * (q₁ * q₂) = 0 := by linear_combination 2 * e2
        exact (mul_eq_zero.mp h').resolve_right (mul_ne_zero hq1 hq2)
      exact ⟨ht0, ht1, ht2, ht3⟩
    · have f11 := f 1 2 1 1 one_ne_zero two_ne_zero (by norm_num)
      have f10 := f 1 2 1 0 one_ne_zero two_ne_zero (by norm_num)
      have f01 := f 1 2 0 1 one_ne_zero two_ne_zero (by norm_num)
      have f00 := f 1 2 0 0 one_ne_zero two_ne_zero (by norm_num)
      have g11 := f 1 3 1 1 one_ne_zero (by norm_num) (by norm_num)
      have g10 := f 1 3 1 0 one_ne_zero (by norm_num) (by norm_num)
      have g01 := f 1 3 0 1 one_ne_zero (by norm_num) (by norm_num)
      have g00 := f 1 3 0 0 one_ne_zero (by norm_num) (by norm_num)
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, q3Eval, h21, h31] at f11 f10 f01 f00 g11 g10 g01 g00
      have e1 : t2 * (q₁ / 2) + t3 * q₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination f11 - f10 - f01 + f00 : (t2 * (q₁ / 2) + t3 * q₂) * c 4 = 0)).resolve_right hc2
      have e2 : t2 * (q₁ / 3) + t3 * (q₂ / 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination g11 - g10 - g01 + g00 : (t2 * (q₁ / 3) + t3 * (q₂ / 2)) * c 4 = 0)).resolve_right hc2
      have ht2 : t2 = 0 := (mul_eq_zero.mp (by linear_combination -6 * e1 + 12 * e2 : t2 * q₁ = 0)).resolve_right hq1
      have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination 4 * e1 - 6 * e2 : t3 * q₂ = 0)).resolve_right hq2
      have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination f01 - f00 : t1 * ((q₁ / 2) * q₂ * c 4) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero (div_ne_zero hq1 two_ne_zero) hq2) hc2)
      have ht0 : t0 = 0 := (mul_eq_zero.mp (by linear_combination -f00 : t0 * (q₀ * (q₁ / 2) * q₂ * c 0) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hq2) hc1)
      exact ⟨ht0, ht1, ht2, ht3⟩
  · -- cfg = 1 (12): c 2 ≠ 0
    change c 2 ≠ 0 at hc1
    have f : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al →
        q3Eval t0 t1 t2 t3 ![y₃, q₀ / al, q₂ / (be - al), y₄] * c 4 =
        q3Eval t0 t1 t2 t3 ![y₃, q₀ / al, q₁ / be, q₂ / (be - al)] * c 2 := fun al be y₃ y₄ ha hb hab ↦ by
      simpa [r4Vec, q3Eval] using h al be y₃ y₄ ha hb hab 2 4
    by_cases hc2 : c 4 = 0
    · have g1 := f 1 2 0 0 one_ne_zero two_ne_zero (by norm_num)
      have g2 := f 1 2 1 0 one_ne_zero two_ne_zero (by norm_num)
      have g3 := f 1 3 1 0 one_ne_zero (by norm_num) (by norm_num)
      rw [hc2, mul_zero] at g1 g2 g3
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, q3Eval, h21, h31] at g1 g2 g3
      have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination -g1 : t3 * (q₀ * (q₁ / 2) * q₂ * c 2) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hq2) hc1)
      simp only [ht3] at g2 g3
      have e2 : t0 * q₀ * (q₁ / 2) + t1 * q₀ * q₂ + t2 * (q₁ / 2) * q₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination -g2 : (t0 * q₀ * (q₁ / 2) + t1 * q₀ * q₂ + t2 * (q₁ / 2) * q₂) * c 2 = 0)).resolve_right hc1
      have e3 : t0 * q₀ * (q₁ / 3) + t1 * q₀ * (q₂ / 2) + t2 * (q₁ / 3) * (q₂ / 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination -g3 : (t0 * q₀ * (q₁ / 3) + t1 * q₀ * (q₂ / 2) + t2 * (q₁ / 3) * (q₂ / 2)) * c 2 = 0)).resolve_right hc1
      have p1 := h 1 2 1 0 one_ne_zero two_ne_zero (by norm_num) 2 1
      have p2 := h 1 3 1 0 one_ne_zero (by norm_num) (by norm_num) 2 1
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, r4Vec, q3Eval, h21, h31] at p1 p2
      have ht0 : t0 = 0 := by
        have h' : t0 * (q₁ * q₂ * c 2) = 0 := by linear_combination 6 * (2 * p2 - p1)
        exact (mul_eq_zero.mp h').resolve_right (mul_ne_zero (mul_ne_zero hq1 hq2) hc1)
      simp only [ht0] at e2 e3
      have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination 6 * e3 - 2 * e2 : t1 * (q₀ * q₂) = 0)).resolve_right (mul_ne_zero hq0 hq2)
      simp only [ht1] at e2
      have ht2 : t2 = 0 := (mul_eq_zero.mp (by linear_combination 2 * e2 : t2 * (q₁ * q₂) = 0)).resolve_right (mul_ne_zero hq1 hq2)
      exact ⟨ht0, ht1, ht2, ht3⟩
    · have f11 := f 1 2 1 1 one_ne_zero two_ne_zero (by norm_num)
      have f10 := f 1 2 1 0 one_ne_zero two_ne_zero (by norm_num)
      have f01 := f 1 2 0 1 one_ne_zero two_ne_zero (by norm_num)
      have f00 := f 1 2 0 0 one_ne_zero two_ne_zero (by norm_num)
      have g11 := f 1 3 1 1 one_ne_zero (by norm_num) (by norm_num)
      have g10 := f 1 3 1 0 one_ne_zero (by norm_num) (by norm_num)
      have g01 := f 1 3 0 1 one_ne_zero (by norm_num) (by norm_num)
      have g00 := f 1 3 0 0 one_ne_zero (by norm_num) (by norm_num)
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, q3Eval, h21, h31] at f11 f10 f01 f00 g11 g10 g01 g00
      have e1 : t1 * q₀ + t2 * q₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination f11 - f10 - f01 + f00 : (t1 * q₀ + t2 * q₂) * c 4 = 0)).resolve_right hc2
      have e2 : t1 * q₀ + t2 * (q₂ / 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination g11 - g10 - g01 + g00 : (t1 * q₀ + t2 * (q₂ / 2)) * c 4 = 0)).resolve_right hc2
      have ht2 : t2 = 0 := (mul_eq_zero.mp (by linear_combination 2 * e1 - 2 * e2 : t2 * q₂ = 0)).resolve_right hq2
      have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination 2 * e2 - e1 : t1 * q₀ = 0)).resolve_right hq0
      simp only [ht1, ht2] at f01 f00 f10 g10
      have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination f01 - f00 : t3 * (q₀ * q₂ * c 4) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero hq0 hq2) hc2)
      simp only [ht3] at f10 g10
      have ht0 : t0 = 0 := (mul_eq_zero.mp (by linear_combination -6 * (2 * g10 - f10) : t0 * (q₀ * q₁ * c 2) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero hq0 hq1) hc1)
      exact ⟨ht0, ht1, ht2, ht3⟩
  · -- cfg = 2 (23): c 4 ≠ 0
    change c 4 ≠ 0 at hc1
    have f : ∀ al be y₃ y₄ : K, al ≠ 0 → be ≠ 0 → be ≠ al →
        q3Eval t0 t1 t2 t3 ![y₃, y₄, q₀ / al, q₁ / be] * c 0 =
        q3Eval t0 t1 t2 t3 ![y₄, q₀ / al, q₁ / be, q₂ / (be - al)] * c 4 := fun al be y₃ y₄ ha hb hab ↦ by
      simpa [r4Vec, q3Eval] using h al be y₃ y₄ ha hb hab 4 0
    by_cases hc2 : c 0 = 0
    · have g1 := f 1 2 0 0 one_ne_zero two_ne_zero (by norm_num)
      have g2 := f 1 2 0 1 one_ne_zero two_ne_zero (by norm_num)
      have g3 := f 1 3 0 1 one_ne_zero (by norm_num) (by norm_num)
      rw [hc2, mul_zero] at g1 g2 g3
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, q3Eval, h21, h31] at g1 g2 g3
      have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination -g1 : t3 * (q₀ * (q₁ / 2) * q₂ * c 4) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hq2) hc1)
      simp only [ht3] at g2 g3
      have e2 : t0 * q₀ * (q₁ / 2) + t1 * q₀ * q₂ + t2 * (q₁ / 2) * q₂ = 0 :=
        (mul_eq_zero.mp (by linear_combination -g2 : (t0 * q₀ * (q₁ / 2) + t1 * q₀ * q₂ + t2 * (q₁ / 2) * q₂) * c 4 = 0)).resolve_right hc1
      have e3 : t0 * q₀ * (q₁ / 3) + t1 * q₀ * (q₂ / 2) + t2 * (q₁ / 3) * (q₂ / 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination -g3 : (t0 * q₀ * (q₁ / 3) + t1 * q₀ * (q₂ / 2) + t2 * (q₁ / 3) * (q₂ / 2)) * c 4 = 0)).resolve_right hc1
      have p1 := h 1 2 1 0 one_ne_zero two_ne_zero (by norm_num) 4 3
      have p2 := h 2 3 1 0 two_ne_zero (by norm_num) (by norm_num) 4 3
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, r4Vec, q3Eval, h21, h32] at p1 p2
      have ht2 : t2 = 0 := by
        -- p1: t2 * q0 * (q1/2) * c 3 = t2 * q0 * q2 * c 4
        -- p2: t2 * (q0/2) * (q1/3) * c 3 = t2 * (q0/2) * q2 * c 4
        -- 3*p2 - p1: 0 = t2 * q0 * q2 * (3/2 - 1) * c 4 = (1/2) * t2 * q0 * q2 * c 4!
        have h' : t2 * (q₀ * q₂ * c 4) = 0 := by linear_combination -2 * (3 * p2 - p1)
        exact (mul_eq_zero.mp h').resolve_right (mul_ne_zero (mul_ne_zero hq0 hq2) hc1)
      simp only [ht2] at e2 e3
      have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination -2 * (3 * e3 - 2 * e2) : t1 * (q₀ * q₂) = 0)).resolve_right (mul_ne_zero hq0 hq2)
      simp only [ht1] at e2
      have ht0 : t0 = 0 := (mul_eq_zero.mp (by linear_combination 2 * e2 : t0 * (q₀ * q₁) = 0)).resolve_right (mul_ne_zero hq0 hq1)
      exact ⟨ht0, ht1, ht2, ht3⟩
    · have f11 := f 1 2 1 1 one_ne_zero two_ne_zero (by norm_num)
      have f10 := f 1 2 1 0 one_ne_zero two_ne_zero (by norm_num)
      have f01 := f 1 2 0 1 one_ne_zero two_ne_zero (by norm_num)
      have f00 := f 1 2 0 0 one_ne_zero two_ne_zero (by norm_num)
      have g11 := f 1 3 1 1 one_ne_zero (by norm_num) (by norm_num)
      have g10 := f 1 3 1 0 one_ne_zero (by norm_num) (by norm_num)
      have g01 := f 1 3 0 1 one_ne_zero (by norm_num) (by norm_num)
      have g00 := f 1 3 0 0 one_ne_zero (by norm_num) (by norm_num)
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, q3Eval, h21, h31] at f11 f10 f01 f00 g11 g10 g01 g00
      have e1 : t0 * q₀ + t1 * (q₁ / 2) = 0 :=
        (mul_eq_zero.mp (by linear_combination f11 - f10 - f01 + f00 : (t0 * q₀ + t1 * (q₁ / 2)) * c 0 = 0)).resolve_right hc2
      have e2 : t0 * q₀ + t1 * (q₁ / 3) = 0 :=
        (mul_eq_zero.mp (by linear_combination g11 - g10 - g01 + g00 : (t0 * q₀ + t1 * (q₁ / 3)) * c 0 = 0)).resolve_right hc2
      have ht1 : t1 = 0 := (mul_eq_zero.mp (by linear_combination 6 * e1 - 6 * e2 : t1 * q₁ = 0)).resolve_right hq1
      have ht0 : t0 = 0 := (mul_eq_zero.mp (by linear_combination 3 * e2 - 2 * e1 : t0 * q₀ = 0)).resolve_right hq0
      have ht2 : t2 = 0 := (mul_eq_zero.mp (by linear_combination f10 - f00 : t2 * (q₀ * (q₁ / 2) * c 0) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hc2)
      have ht3 : t3 = 0 := (mul_eq_zero.mp (by linear_combination -f00 : t3 * (q₀ * (q₁ / 2) * q₂ * c 4) = 0)).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hq1 two_ne_zero)) hq2) hc1)
      exact ⟨ht0, ht1, ht2, ht3⟩

end FourVarKillers

section PaScalingParam

variable {K : Type*} [Field K]

/-- Edge lookup helper by explicit ordered pair `i < j`. -/
def mkEdge5 (i j : Fin 5) (h : i < j) : Edge5 := ⟨(i, j), h⟩

/-- Linear map solving `paFace a j = w j` for `j ∈ {1, 2, 3, 4}` when `a 0 ≠ 0`,
parametrized by the 6 edges of `faceW2Edge 0` (`t : Fin 6 → K`, namely `u₁₂, u₁₃, u₁₄, u₂₃, u₂₄, u₃₄`)
and target values `w : Fin 4 → K` (`w 0 = pa(1), w 1 = pa(2), w 2 = pa(3), w 3 = pa(4)`). -/
noncomputable def paramOmit0 (a : Fin 4 → K) (t : Fin 6 → K) (w : Fin 4 → K) : Edge5 → K :=
  fun e ↦
    if e = mkEdge5 0 1 (by decide) then (w 0 - a 1 * t 0 - a 2 * t 1 - a 3 * t 2) / a 0
    else if e = mkEdge5 0 2 (by decide) then (w 1 - a 1 * t 0 - a 2 * t 3 - a 3 * t 4) / a 0
    else if e = mkEdge5 0 3 (by decide) then (w 2 - a 1 * t 1 - a 2 * t 3 - a 3 * t 5) / a 0
    else if e = mkEdge5 0 4 (by decide) then (w 3 - a 1 * t 2 - a 2 * t 4 - a 3 * t 5) / a 0
    else if e = mkEdge5 1 2 (by decide) then t 0
    else if e = mkEdge5 1 3 (by decide) then t 1
    else if e = mkEdge5 1 4 (by decide) then t 2
    else if e = mkEdge5 2 3 (by decide) then t 3
    else if e = mkEdge5 2 4 (by decide) then t 4
    else t 5

/-- Mirror linear map solving `paFace a j = w j` for `j ∈ {0, 1, 2, 3}` when `a 3 ≠ 0`,
parametrized by the 6 edges of `faceW2Edge 4` (`t : Fin 6 → K`, namely `u₀₁, u₀₂, u₀₃, u₁₂, u₁₃, u₂₃`)
and target values `w : Fin 4 → K` (`w 0 = pa(0), w 1 = pa(1), w 2 = pa(2), w 3 = pa(3)`). -/
noncomputable def paramOmit4 (a : Fin 4 → K) (t : Fin 6 → K) (w : Fin 4 → K) : Edge5 → K :=
  fun e ↦
    if e = mkEdge5 0 4 (by decide) then (w 0 - a 0 * t 0 - a 1 * t 1 - a 2 * t 2) / a 3
    else if e = mkEdge5 1 4 (by decide) then (w 1 - a 0 * t 0 - a 1 * t 3 - a 2 * t 4) / a 3
    else if e = mkEdge5 2 4 (by decide) then (w 2 - a 0 * t 1 - a 1 * t 3 - a 2 * t 5) / a 3
    else if e = mkEdge5 3 4 (by decide) then (w 3 - a 0 * t 2 - a 1 * t 4 - a 2 * t 5) / a 3
    else if e = mkEdge5 0 1 (by decide) then t 0
    else if e = mkEdge5 0 2 (by decide) then t 1
    else if e = mkEdge5 0 3 (by decide) then t 2
    else if e = mkEdge5 1 2 (by decide) then t 3
    else if e = mkEdge5 1 3 (by decide) then t 4
    else t 5

theorem paramOmit0_paFace {a : Fin 4 → K} (ha0 : a 0 ≠ 0) (t : Fin 6 → K) (w : Fin 4 → K)
    (i : Fin 4) :
    MvPolynomial.eval (paramOmit0 a t w) (paFace a ((0 : Fin 5).succAbove i)) = w i := by
  fin_cases i <;>
  · simp [paFace, Fin.sum_univ_four, edge5Of, paramOmit0, mkEdge5, fin5_sa_12, fin5_sa_13, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_41, fin5_sa_42, fin5_sa_43]
    field_simp [ha0]; ring

theorem paramOmit4_paFace {a : Fin 4 → K} (ha3 : a 3 ≠ 0) (t : Fin 6 → K) (w : Fin 4 → K)
    (i : Fin 4) :
    MvPolynomial.eval (paramOmit4 a t w) (paFace a ((4 : Fin 5).succAbove i)) = w i := by
  fin_cases i <;>
  · simp [paFace, Fin.sum_univ_four, edge5Of, paramOmit4, mkEdge5, fin5_sa_12, fin5_sa_13, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_41, fin5_sa_42, fin5_sa_43]
    field_simp [ha3]; ring

theorem paramOmit0_add (a : Fin 4 → K) (t : Fin 6 → K) (w : Fin 4 → K) (ε : K) (e : Edge5) :
    paramOmit0 a t (fun i ↦ ε * w i) e = paramOmit0 a t 0 e + ε * paramOmit0 a 0 w e := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [paramOmit0, mkEdge5] <;> ring

theorem paramOmit4_add (a : Fin 4 → K) (t : Fin 6 → K) (w : Fin 4 → K) (ε : K) (e : Edge5) :
    paramOmit4 a t (fun i ↦ ε * w i) e = paramOmit4 a t 0 e + ε * paramOmit4 a 0 w e := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [paramOmit4, mkEdge5] <;> ring

/-- Exact formula for `paFace a 0` under `paramOmit0 a t w` when `∑ a = 0`! -/
theorem paramOmit0_paFace_zero {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0) (ha0 : a 0 ≠ 0)
    (t : Fin 6 → K) (w : Fin 4 → K) :
    MvPolynomial.eval (paramOmit0 a t w) (paFace a 0) =
      (a 0 * w 0 + a 1 * w 1 + a 2 * w 2 + a 3 * w 3
       - a 1 * (a 0 + a 1) * t 0
       - a 2 * (a 0 + a 1) * t 1
       - a 3 * (a 0 + a 1) * t 2
       - a 2 * (a 1 + a 2) * t 3
       - a 3 * (a 1 + a 2) * t 4
       + a 3 * (a 0 + a 1) * t 5) / a 0 := by
  have hsum : a 0 + a 1 + a 2 + a 3 = 0 := by simpa [Fin.sum_univ_four] using ha_sum
  simp [paFace, Fin.sum_univ_four, edge5Of, paramOmit0, mkEdge5]
  field_simp [ha0]
  linear_combination -(t 5 * a 3) * hsum

/-- Exact formula for `paFace a 4` under `paramOmit4 a t w` when `a 0 = 0` and `∑ a = 0`! -/
theorem paramOmit4_paFace_four {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
    (ha0 : a 0 = 0) (ha3 : a 3 ≠ 0) (t : Fin 6 → K) (w : Fin 4 → K) :
    MvPolynomial.eval (paramOmit4 a t w) (paFace a 4) =
      (a 1 * w 1 + a 2 * w 2 + a 3 * w 3
       - a 1 * (a 1 + a 2) * t 3
       + a 1 * a 1 * t 4
       + a 1 * a 2 * t 5) / a 3 := by
  have hsum : a 1 + a 2 + a 3 = 0 := by
    have h := ha_sum; simp [Fin.sum_univ_four, ha0] at h; exact h
  simp [paFace, Fin.sum_univ_four, edge5Of, paramOmit4, mkEdge5, ha0]
  field_simp [ha3]
  linear_combination -(a 1 * t 4 + a 2 * t 5) * hsum

/-- Linear parametrization of `V₀` + perturbation for the 3 rank-4 pair cases:
- `cfg = 0` (`a = 01`: `a 0 ≠ 0, a 1 = -a 0, a 2 = 0, a 3 = 0`), free `t : Fin 6 → K` = `faceW2Edge 0`
  (`u₁₂, u₁₃, u₁₄, u₂₃, u₂₄, u₃₄`), targets `(al, be, ga, de)` give `pa = (al, be, be-al, ga, de)`.
- `cfg = 1` (`a = 12`: `a 0 = 0, a 1 ≠ 0, a 2 = -a 1, a 3 = 0`), free `t : Fin 6 → K` = `faceW2Edge 2`
  (`u₀₁, u₀₃, u₀₄, u₁₃, u₁₄, u₃₄`), targets `(al, be, ga, de)` give `pa = (ga, al, be, be-al, de)`.
- `cfg = 2` (`a = 23`: `a 0 = 0, a 1 = 0, a 2 ≠ 0, a 3 = -a 2`), free `t : Fin 6 → K` = `faceW2Edge 4`
  (`u₀₁, u₀₂, u₀₃, u₁₂, u₁₃, u₂₃`), targets `(al, be, ga, de)` give `pa = (ga, de, al, be, be-al)`. -/
noncomputable def paramR4 (cfg : Fin 3) (c : K) (t : Fin 6 → K) (al be ga de : K) : Edge5 → K :=
  match cfg with
  | ⟨0, _⟩ => fun e ↦
    -- t = (u12, u13, u14, u23, u24, u34) = faceW2Edge 0!
    -- pa(0) = c*(u01-u02) = al, pa(1) = c*(u01-u12) = be, pa(2) = c*(u02-u12) = be-al,
    -- pa(3) = c*(u03-u13) = ga, pa(4) = c*(u04-u14) = de!
    if e = mkEdge5 0 1 (by decide) then t 0 + be / c
    else if e = mkEdge5 0 2 (by decide) then t 0 + (be - al) / c
    else if e = mkEdge5 0 3 (by decide) then t 1 + ga / c
    else if e = mkEdge5 0 4 (by decide) then t 2 + de / c
    else if e = mkEdge5 1 2 (by decide) then t 0
    else if e = mkEdge5 1 3 (by decide) then t 1
    else if e = mkEdge5 1 4 (by decide) then t 2
    else if e = mkEdge5 2 3 (by decide) then t 3
    else if e = mkEdge5 2 4 (by decide) then t 4
    else t 5
  | ⟨1, _⟩ => fun e ↦
    -- t = (u01, u03, u04, u13, u14, u34) = faceW2Edge 2!
    -- pa(0) = c*(u02-u03) = ga, pa(1) = c*(u12-u13) = al, pa(2) = c*(u12-u23) = be,
    -- pa(3) = c*(u13-u23) = be-al, pa(4) = c*(u14-u24) = de!
    if e = mkEdge5 0 2 (by decide) then t 1 + ga / c
    else if e = mkEdge5 1 2 (by decide) then t 3 + al / c
    else if e = mkEdge5 2 3 (by decide) then t 3 + (al - be) / c
    else if e = mkEdge5 2 4 (by decide) then t 4 - de / c
    else if e = mkEdge5 0 1 (by decide) then t 0
    else if e = mkEdge5 0 3 (by decide) then t 1
    else if e = mkEdge5 0 4 (by decide) then t 2
    else if e = mkEdge5 1 3 (by decide) then t 3
    else if e = mkEdge5 1 4 (by decide) then t 4
    else t 5
  | ⟨2, _⟩ => fun e ↦
    -- t = (u01, u02, u03, u12, u13, u23) = faceW2Edge 4!
    -- pa(0) = c*(u03-u04) = ga, pa(1) = c*(u13-u14) = de, pa(2) = c*(u23-u24) = al,
    -- pa(3) = c*(u23-u34) = be, pa(4) = c*(u24-u34) = be-al!
    if e = mkEdge5 0 4 (by decide) then t 2 - ga / c
    else if e = mkEdge5 1 4 (by decide) then t 4 - de / c
    else if e = mkEdge5 2 4 (by decide) then t 5 - al / c
    else if e = mkEdge5 3 4 (by decide) then t 5 - be / c
    else if e = mkEdge5 0 1 (by decide) then t 0
    else if e = mkEdge5 0 2 (by decide) then t 1
    else if e = mkEdge5 0 3 (by decide) then t 2
    else if e = mkEdge5 1 2 (by decide) then t 3
    else if e = mkEdge5 1 3 (by decide) then t 4
    else t 5

theorem paramR4_paFace_0 {a : Fin 4 → K} (ha0 : a 0 ≠ 0) (ha1 : a 1 = -a 0)
    (ha2 : a 2 = 0) (ha3 : a 3 = 0) (t : Fin 6 → K) (al be ga de : K) (j : Fin 5) :
    MvPolynomial.eval (paramR4 0 (a 0) t al be ga de) (paFace a j) =
      r4Vec 0 al be (be - al) ga de j := by
  fin_cases j <;>
  · simp [paFace, Fin.sum_univ_four, edge5Of, paramR4, mkEdge5, fin5_sa_12, fin5_sa_13, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_41, fin5_sa_42, fin5_sa_43, r4Vec,
    ha1, ha2, ha3]
    field_simp [ha0]; ring

theorem paramR4_paFace_1 {a : Fin 4 → K} (ha0 : a 0 = 0) (ha1 : a 1 ≠ 0)
    (ha2 : a 2 = -a 1) (ha3 : a 3 = 0) (t : Fin 6 → K) (al be ga de : K) (j : Fin 5) :
    MvPolynomial.eval (paramR4 1 (a 1) t al be ga de) (paFace a j) =
      r4Vec 1 al be (be - al) ga de j := by
  fin_cases j <;>
  · simp [paFace, Fin.sum_univ_four, edge5Of, paramR4, mkEdge5, fin5_sa_12, fin5_sa_13, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_41, fin5_sa_42, fin5_sa_43, r4Vec,
    ha0, ha2, ha3]
    field_simp [ha1]; ring

theorem paramR4_paFace_2 {a : Fin 4 → K} (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (ha2 : a 2 ≠ 0) (ha3 : a 3 = -a 2) (t : Fin 6 → K) (al be ga de : K) (j : Fin 5) :
    MvPolynomial.eval (paramR4 2 (a 2) t al be ga de) (paFace a j) =
      r4Vec 2 al be (be - al) ga de j := by
  fin_cases j <;>
  · simp [paFace, Fin.sum_univ_four, edge5Of, paramR4, mkEdge5, fin5_sa_12, fin5_sa_13, fin5_sa_21, fin5_sa_22, fin5_sa_23, fin5_sa_31, fin5_sa_32, fin5_sa_33, fin5_sa_41, fin5_sa_42, fin5_sa_43, r4Vec,
    ha0, ha1, ha3]
    field_simp [ha2]; ring

theorem paramR4_add (cfg : Fin 3) (c : K) (t : Fin 6 → K) (al be ga de ε : K) (e : Edge5) :
    paramR4 cfg c t (ε * al) (ε * be) (ε * ga) (ε * de) e =
      paramR4 cfg c t 0 0 0 0 e + ε * paramR4 cfg c 0 al be ga de e := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  fin_cases cfg <;> fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [paramR4, mkEdge5] <;> ring

/-- **Exhaustive 4-Way Classification of All Zero-Sum Vectors `a ≠ 0`**:
Every nonzero zero-sum vector `a : Fin 4 → K` falls into one of:
1. `omit = 0` (`a 0 ≠ 0`, non-`01`, non-alternating): `paramOmit0 a t 0` has `paFace a 0 ≢ 0` as a polynomial in `t : Fin 6 → K`,
2. `alternating` (`a 0 ≠ 0 ∧ a 1 = -a 0 ∧ a 2 = a 0 ∧ a 3 = -a 0`): `paramOmit0 a t w` has `paFace a 0 = w 0 - w 1 + w 2 - w 3`,
3. `omit = 4` (`a 0 = 0 ∧ a 1 ≠ 0 ∧ a 3 ≠ 0`): `paramOmit4 a t 0` has `paFace a 4 ≢ 0` as a polynomial in `t : Fin 6 → K`,
4. `R4` (`01`, `12`, or `23`): `paramR4 cfg c t` hits `r4Vec cfg al be (be - al) ga de`! -/
theorem zeroSum_four_way_cases {a : Fin 4 → K} (ha_sum : ∑ m : Fin 4, a m = 0)
    (ha_ne : ∃ m : Fin 4, a m ≠ 0) :
    (a 0 ≠ 0 ∧ (a 2 ≠ 0 ∨ a 3 ≠ 0) ∧ ¬(a 0 + a 1 = 0 ∧ a 1 + a 2 = 0)) ∨
    (a 0 ≠ 0 ∧ a 1 = -a 0 ∧ a 2 = a 0 ∧ a 3 = -a 0) ∨
    (a 0 = 0 ∧ a 1 ≠ 0 ∧ a 3 ≠ 0) ∨
    (a 0 ≠ 0 ∧ a 1 = -a 0 ∧ a 2 = 0 ∧ a 3 = 0) ∨
    (a 0 = 0 ∧ a 1 ≠ 0 ∧ a 2 = -a 1 ∧ a 3 = 0) ∨
    (a 0 = 0 ∧ a 1 = 0 ∧ a 2 ≠ 0 ∧ a 3 = -a 2) := by
  have hsum : a 0 + a 1 + a 2 + a 3 = 0 := by simpa [Fin.sum_univ_four] using ha_sum
  by_cases h0 : a 0 = 0
  · by_cases h1 : a 1 = 0
    · by_cases h2 : a 2 = 0
      · exfalso
        have h3 : a 3 = 0 := by linear_combination hsum - h0 - h1 - h2
        obtain ⟨m, hm⟩ := ha_ne
        fin_cases m <;> exact hm (by assumption)
      · right; right; right; right; right
        exact ⟨h0, h1, h2, by linear_combination hsum - h0 - h1⟩
    · by_cases h3 : a 3 = 0
      · right; right; right; right; left
        exact ⟨h0, h1, by linear_combination hsum - h0 - h3, h3⟩
      · right; right; left
        exact ⟨h0, h1, h3⟩
  · by_cases h23 : a 2 = 0 ∧ a 3 = 0
    · right; right; right; left
      exact ⟨h0, by linear_combination hsum - h23.1 - h23.2, h23.1, h23.2⟩
    · have h23' : a 2 ≠ 0 ∨ a 3 ≠ 0 := by tauto
      by_cases halt : a 0 + a 1 = 0 ∧ a 1 + a 2 = 0
      · right; left
        refine ⟨h0, by linear_combination halt.1, by linear_combination halt.2 - halt.1,
          by linear_combination hsum - halt.2⟩
      · left
        exact ⟨h0, h23', halt⟩

/-- Lifting `paramOmit0 a · 0` to `MvPolynomial (Fin 6) K` for Zariski non-vanishing checks. -/
noncomputable def paramOmit0Poly (a : Fin 4 → K) : Edge5 → MvPolynomial (Fin 6) K :=
  fun e ↦
    if e = mkEdge5 0 1 (by decide) then C (a 0)⁻¹ * (-C (a 1) * X 0 - C (a 2) * X 1 - C (a 3) * X 2)
    else if e = mkEdge5 0 2 (by decide) then C (a 0)⁻¹ * (-C (a 1) * X 0 - C (a 2) * X 3 - C (a 3) * X 4)
    else if e = mkEdge5 0 3 (by decide) then C (a 0)⁻¹ * (-C (a 1) * X 1 - C (a 2) * X 3 - C (a 3) * X 5)
    else if e = mkEdge5 0 4 (by decide) then C (a 0)⁻¹ * (-C (a 1) * X 2 - C (a 2) * X 4 - C (a 3) * X 5)
    else if e = mkEdge5 1 2 (by decide) then X 0
    else if e = mkEdge5 1 3 (by decide) then X 1
    else if e = mkEdge5 1 4 (by decide) then X 2
    else if e = mkEdge5 2 3 (by decide) then X 3
    else if e = mkEdge5 2 4 (by decide) then X 4
    else X 5

/-- Lifting `paramOmit4 a · 0` to `MvPolynomial (Fin 6) K`. -/
noncomputable def paramOmit4Poly (a : Fin 4 → K) : Edge5 → MvPolynomial (Fin 6) K :=
  fun e ↦
    if e = mkEdge5 0 4 (by decide) then C (a 3)⁻¹ * (-C (a 0) * X 0 - C (a 1) * X 1 - C (a 2) * X 2)
    else if e = mkEdge5 1 4 (by decide) then C (a 3)⁻¹ * (-C (a 0) * X 0 - C (a 1) * X 3 - C (a 2) * X 4)
    else if e = mkEdge5 2 4 (by decide) then C (a 3)⁻¹ * (-C (a 0) * X 1 - C (a 1) * X 3 - C (a 2) * X 5)
    else if e = mkEdge5 3 4 (by decide) then C (a 3)⁻¹ * (-C (a 0) * X 2 - C (a 1) * X 4 - C (a 2) * X 5)
    else if e = mkEdge5 0 1 (by decide) then X 0
    else if e = mkEdge5 0 2 (by decide) then X 1
    else if e = mkEdge5 0 3 (by decide) then X 2
    else if e = mkEdge5 1 2 (by decide) then X 3
    else if e = mkEdge5 1 3 (by decide) then X 4
    else X 5

/-- Lifting `paramR4 cfg c · 0 0 0 0` to `MvPolynomial (Fin 6) K`. -/
noncomputable def paramR4Poly (cfg : Fin 3) : Edge5 → MvPolynomial (Fin 6) K :=
  match cfg with
  | ⟨0, _⟩ => fun e ↦
    if e = mkEdge5 0 1 (by decide) then X 0
    else if e = mkEdge5 0 2 (by decide) then X 0
    else if e = mkEdge5 0 3 (by decide) then X 1
    else if e = mkEdge5 0 4 (by decide) then X 2
    else if e = mkEdge5 1 2 (by decide) then X 0
    else if e = mkEdge5 1 3 (by decide) then X 1
    else if e = mkEdge5 1 4 (by decide) then X 2
    else if e = mkEdge5 2 3 (by decide) then X 3
    else if e = mkEdge5 2 4 (by decide) then X 4
    else X 5
  | ⟨1, _⟩ => fun e ↦
    if e = mkEdge5 0 2 (by decide) then X 1
    else if e = mkEdge5 1 2 (by decide) then X 3
    else if e = mkEdge5 2 3 (by decide) then X 3
    else if e = mkEdge5 2 4 (by decide) then X 4
    else if e = mkEdge5 0 1 (by decide) then X 0
    else if e = mkEdge5 0 3 (by decide) then X 1
    else if e = mkEdge5 0 4 (by decide) then X 2
    else if e = mkEdge5 1 3 (by decide) then X 3
    else if e = mkEdge5 1 4 (by decide) then X 4
    else X 5
  | ⟨2, _⟩ => fun e ↦
    if e = mkEdge5 0 4 (by decide) then X 2
    else if e = mkEdge5 1 4 (by decide) then X 4
    else if e = mkEdge5 2 4 (by decide) then X 5
    else if e = mkEdge5 3 4 (by decide) then X 5
    else if e = mkEdge5 0 1 (by decide) then X 0
    else if e = mkEdge5 0 2 (by decide) then X 1
    else if e = mkEdge5 0 3 (by decide) then X 2
    else if e = mkEdge5 1 2 (by decide) then X 3
    else if e = mkEdge5 1 3 (by decide) then X 4
    else X 5

theorem eval_aeval_paramOmit0Poly (a : Fin 4 → K) (t : Fin 6 → K) (F : MvPolynomial Edge5 K) :
    MvPolynomial.eval t (aeval (paramOmit0Poly a) F) = MvPolynomial.eval (paramOmit0 a t 0) F := by
  have heq : (fun v ↦ MvPolynomial.eval t (paramOmit0Poly a v)) = paramOmit0 a t 0 := by
    funext e
    rcases e with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [paramOmit0Poly, paramOmit0, mkEdge5] <;> ring
  rw [eval_aeval_eq, heq]

theorem eval_aeval_paramOmit4Poly (a : Fin 4 → K) (t : Fin 6 → K) (F : MvPolynomial Edge5 K) :
    MvPolynomial.eval t (aeval (paramOmit4Poly a) F) = MvPolynomial.eval (paramOmit4 a t 0) F := by
  have heq : (fun v ↦ MvPolynomial.eval t (paramOmit4Poly a v)) = paramOmit4 a t 0 := by
    funext e
    rcases e with ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [paramOmit4Poly, paramOmit4, mkEdge5] <;> ring
  rw [eval_aeval_eq, heq]

theorem eval_aeval_paramR4Poly (cfg : Fin 3) (c : K) (t : Fin 6 → K) (F : MvPolynomial Edge5 K) :
    MvPolynomial.eval t (aeval (paramR4Poly cfg) F) = MvPolynomial.eval (paramR4 cfg c t 0 0 0 0) F := by
  have heq : (fun v ↦ MvPolynomial.eval t (paramR4Poly cfg v)) = paramR4 cfg c t 0 0 0 0 := by
    funext e
    rcases e with ⟨⟨i, j⟩, hij⟩
    fin_cases cfg <;> fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [paramR4Poly, paramR4, mkEdge5]
  rw [eval_aeval_eq, heq]

/-- Under `paramOmit0`, `qbFace p₁ p₂ j` (`j ∈ {1,2,3,4}`) is NONZERO as a polynomial in `t : Fin 6 → K`
whenever `∀ q, IsActiveSlot a p₁ p₂ q`! -/
theorem aeval_paramOmit0Poly_qbFace_ne_zero [CharZero K] {a : Fin 4 → K}
    (ha_sum : ∑ m : Fin 4, a m = 0) (ha0 : a 0 ≠ 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    (i : Fin 4) :
    aeval (paramOmit0Poly a) (qbFace p₁ p₂ ((0 : Fin 5).succAbove i)) ≠ 0 := by
  -- Note: for `j = 0.succAbove i` (so `j ∈ {1,2,3,4}`), the 3 edges of `j` NOT incident to `0`
  -- are THREE DISTINCT FREE VARIABLES `t s₁, t s₂, t s₃` of `paramOmit0`, while edge `(0, j)`
  -- is `(-a₁*t s₁ - a₂*t s₂ - a₃*t s₃) / a₀`!
  -- Thus `aeval (paramOmit0Poly a) (qbFace p₁ p₂ j)` is simply `qbPoly4 p₁ p₂` evaluated at
  -- `((-a₁ y₁ - a₂ y₂ - a₃ y₃)/a₀, y₁, y₂, y₃)`!
  -- If it vanished identically in `(y₁, y₂, y₃)`, then `paPoly4 a` would divide `qbPoly4 p₁ p₂`,
  -- contradicting `IsActiveSlot a p₁ p₂ 0`!
  intro h0
  have hsum : a 0 + a 1 + a 2 + a 3 = 0 := by simpa [Fin.sum_univ_four] using ha_sum
  have hev : ∀ y₁ y₂ y₃ : K,
      b2Eval p₁ p₂ ![(-a 1 * y₁ - a 2 * y₂ - a 3 * y₃) / a 0, y₁, y₂, y₃] = 0 := by
    intro y₁ y₂ y₃
    -- Construct `t : Fin 6 → K` putting `(y₁, y₂, y₃)` on the 3 non-0 edges of face `j`!
    let t : Fin 6 → K := match i with
      | ⟨0, _⟩ => ![y₁, y₂, y₃, 0, 0, 0]
      | ⟨1, _⟩ => ![y₁, 0, 0, y₂, y₃, 0]
      | ⟨2, _⟩ => ![0, y₁, 0, y₂, 0, y₃]
      | ⟨3, _⟩ => ![0, 0, y₁, 0, y₂, y₃]
    have h1 := congrArg (MvPolynomial.eval t) h0
    rw [eval_aeval_paramOmit0Poly, map_zero] at h1
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    · simp [qbFace, b1Face, b2Face, edge5Of, paramOmit0, mkEdge5, t] at h1
      unfold b2Eval
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination h1
  have hzero_poly : C (a 0) * qbPoly4 p₁ p₂ - pderiv (0 : Fin 4) (qbPoly4 p₁ p₂) * paPoly4 a = 0 := by
    apply MvPolynomial.funext
    intro y
    simp only [map_sub, map_mul, eval_C, map_zero]
    rw [pderiv_qbPoly4_zero, eval_qbPoly4, eval_paPoly4]
    have h0y := hev (y 1) (y 2) (y 3)
    unfold b2Eval at h0y
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0y
    simp only [Fin.sum_univ_four, eval_add, eval_mul, eval_sub, eval_C, eval_X]
    have hmul := congrArg (fun z ↦ a 0 * z) h0y
    field_simp [ha0] at hmul
    linear_combination hmul
  have hact0 := hact 0
  unfold IsActiveSlot at hact0
  apply hact0
  rw [pderiv_paPoly4]
  have hsub : paPoly4 a * pderiv (0 : Fin 4) (qbPoly4 p₁ p₂) - qbPoly4 p₁ p₂ * C (a 0) =
      -(C (a 0) * qbPoly4 p₁ p₂ - pderiv (0 : Fin 4) (qbPoly4 p₁ p₂) * paPoly4 a) := by ring
  rw [hsub, hzero_poly, neg_zero]

/-- Mirror: under `paramOmit4`, `qbFace p₁ p₂ j` (`j ∈ {0,1,2,3}`) is NONZERO as a polynomial in `t : Fin 6 → K`
whenever `∀ q, IsActiveSlot a p₁ p₂ q`! -/
theorem aeval_paramOmit4Poly_qbFace_ne_zero [CharZero K] {a : Fin 4 → K}
    (ha3 : a 3 ≠ 0)
    {p₁ p₂ : K} (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q)
    (i : Fin 4) :
    aeval (paramOmit4Poly a) (qbFace p₁ p₂ ((4 : Fin 5).succAbove i)) ≠ 0 := by
  intro h0
  have hev : ∀ y₀ y₁ y₂ : K,
      b2Eval p₁ p₂ ![y₀, y₁, y₂, (-a 0 * y₀ - a 1 * y₁ - a 2 * y₂) / a 3] = 0 := by
    intro y₀ y₁ y₂
    let t : Fin 6 → K := match i with
      | ⟨0, _⟩ => ![y₀, y₁, y₂, 0, 0, 0]
      | ⟨1, _⟩ => ![y₀, 0, 0, y₁, y₂, 0]
      | ⟨2, _⟩ => ![0, y₀, 0, y₁, 0, y₂]
      | ⟨3, _⟩ => ![0, 0, y₀, 0, y₁, y₂]
    have h1 := congrArg (MvPolynomial.eval t) h0
    rw [eval_aeval_paramOmit4Poly, map_zero] at h1
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    · simp [qbFace, b1Face, b2Face, edge5Of, paramOmit4, mkEdge5, t] at h1
      unfold b2Eval
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination h1
  have hzero_poly : C (a 3) * qbPoly4 p₁ p₂ - pderiv (3 : Fin 4) (qbPoly4 p₁ p₂) * paPoly4 a = 0 := by
    apply MvPolynomial.funext
    intro y
    simp only [map_sub, map_mul, eval_C, map_zero]
    rw [pderiv_qbPoly4_three, eval_qbPoly4, eval_paPoly4]
    have h3y := hev (y 0) (y 1) (y 2)
    unfold b2Eval at h3y
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3y
    simp only [Fin.sum_univ_four, eval_mul, eval_sub, eval_neg, eval_C, eval_X]
    have hmul := congrArg (fun z ↦ a 3 * z) h3y
    field_simp [ha3] at hmul
    linear_combination hmul
  have hact3 := hact 3
  unfold IsActiveSlot at hact3
  apply hact3
  rw [pderiv_paPoly4]
  have hsub : paPoly4 a * pderiv (3 : Fin 4) (qbPoly4 p₁ p₂) - qbPoly4 p₁ p₂ * C (a 3) =
      -(C (a 3) * qbPoly4 p₁ p₂ - pderiv (3 : Fin 4) (qbPoly4 p₁ p₂) * paPoly4 a) := by ring
  rw [hsub, hzero_poly, neg_zero]

/-- Under `paramOmit0`, `paFace a 0` is NONZERO as a polynomial in `t : Fin 6 → K`
whenever `a 0 ≠ 0`, `a 2 ≠ 0 ∨ a 3 ≠ 0`, and `¬(a 0 + a 1 = 0 ∧ a 1 + a 2 = 0)`! -/
theorem aeval_paramOmit0Poly_paFace_zero_ne_zero {a : Fin 4 → K}
    (ha_sum : ∑ m : Fin 4, a m = 0) (ha0 : a 0 ≠ 0) (h23 : a 2 ≠ 0 ∨ a 3 ≠ 0)
    (hnalt : ¬(a 0 + a 1 = 0 ∧ a 1 + a 2 = 0)) :
    aeval (paramOmit0Poly a) (paFace a 0) ≠ 0 := by
  intro h0
  have hev (t : Fin 6 → K) : MvPolynomial.eval (paramOmit0 a t 0) (paFace a 0) = 0 := by
    have := congrArg (MvPolynomial.eval t) h0
    rwa [eval_aeval_paramOmit0Poly, map_zero] at this
  have h1 := hev ![0, 1, 0, 0, 0, 0]
  have h2 := hev ![0, 0, 1, 0, 0, 0]
  have h3 := hev ![0, 0, 0, 1, 0, 0]
  have h4 := hev ![0, 0, 0, 0, 1, 0]
  rw [paramOmit0_paFace_zero ha_sum ha0] at h1 h2 h3 h4
  simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, mul_one, add_zero, sub_zero, zero_sub] at h1 h2 h3 h4
  have e1 : a 2 * (a 0 + a 1) = 0 := by
    have := (div_eq_zero_iff.mp h1).resolve_right ha0; linear_combination -this
  have e2 : a 3 * (a 0 + a 1) = 0 := by
    have := (div_eq_zero_iff.mp h2).resolve_right ha0; linear_combination -this
  have e3 : a 2 * (a 1 + a 2) = 0 := by
    have := (div_eq_zero_iff.mp h3).resolve_right ha0; linear_combination -this
  have e4 : a 3 * (a 1 + a 2) = 0 := by
    have := (div_eq_zero_iff.mp h4).resolve_right ha0; linear_combination -this
  rcases h23 with ha2 | ha3
  · exact hnalt ⟨(mul_eq_zero.mp e1).resolve_left ha2, (mul_eq_zero.mp e3).resolve_left ha2⟩
  · exact hnalt ⟨(mul_eq_zero.mp e2).resolve_left ha3, (mul_eq_zero.mp e4).resolve_left ha3⟩

/-- Under `paramOmit4`, `paFace a 4` is NONZERO as a polynomial in `t : Fin 6 → K`
whenever `a 0 = 0`, `a 1 ≠ 0`, and `a 3 ≠ 0`! -/
theorem aeval_paramOmit4Poly_paFace_four_ne_zero {a : Fin 4 → K}
    (ha_sum : ∑ m : Fin 4, a m = 0) (ha0 : a 0 = 0) (ha1 : a 1 ≠ 0) (ha3 : a 3 ≠ 0) :
    aeval (paramOmit4Poly a) (paFace a 4) ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (![0, 0, 0, 0, 1, 0] : Fin 6 → K)) h0
  rw [eval_aeval_paramOmit4Poly, map_zero, paramOmit4_paFace_four ha_sum ha0 ha3] at hev
  simp only [Pi.zero_apply, Matrix.cons_val,
    mul_zero, mul_one, add_zero, zero_add, sub_zero] at hev
  have h1 := (div_eq_zero_iff.mp hev).resolve_right ha3
  exact ha1 (mul_self_eq_zero.mp h1)

/-- Under `paramR4Poly cfg`, ALL FIVE `qbFace p₁ p₂ j` are NONZERO whenever `R4Active cfg p₁ p₂`! -/
theorem aeval_paramR4Poly_qbFace_ne_zero (cfg : Fin 3) {p₁ p₂ : K}
    (hp : R4Active cfg p₁ p₂) (j : Fin 5) :
    aeval (paramR4Poly (K := K) cfg) (qbFace p₁ p₂ j) ≠ 0 := by
  intro h0
  have hev (t : Fin 6 → K) : MvPolynomial.eval (paramR4 cfg (1 : K) t 0 0 0 0) (qbFace p₁ p₂ j) = 0 := by
    have := congrArg (MvPolynomial.eval t) h0
    rwa [eval_aeval_paramR4Poly cfg (1 : K), map_zero] at this
  rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl
  · change p₂ ≠ 0 at hp
    fin_cases j
    · have h1 := hev ![1, 0, 0, 0, 0, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1
    · have h1 := hev ![1, 0, 0, 0, 0, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1
    · have h1 := hev ![1, 0, 0, 0, 0, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1
    · have h1 := hev ![0, 1, 0, 0, 0, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1
    · have h1 := hev ![0, 0, 1, 0, 0, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1
  · change p₁ + p₂ ≠ 0 at hp
    fin_cases j
    · have h1 := hev ![1, 0, 1, 0, 0, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp (by linear_combination -h1)
    · have h1 := hev ![1, 0, 0, 0, 1, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp (by linear_combination -h1)
    · have h1 := hev ![0, 1, 0, 0, 1, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp (by linear_combination -h1)
    · have h1 := hev ![0, 1, 0, 0, 0, 1]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp (by linear_combination -h1)
    · have h1 := hev ![0, 0, 1, 0, 0, 1]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp (by linear_combination -h1)
  · change p₂ ≠ 0 at hp
    fin_cases j
    · have h1 := hev ![0, 0, 1, 0, 0, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1
    · have h1 := hev ![0, 0, 0, 0, 1, 0]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1
    · have h1 := hev ![0, 0, 0, 0, 0, 1]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1
    · have h1 := hev ![0, 0, 0, 0, 0, 1]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1
    · have h1 := hev ![0, 0, 0, 0, 0, 1]; simp [qbFace, b1Face, b2Face, edge5Of, paramR4, mkEdge5] at h1; exact hp h1

/-- Active condition for `R4` follows directly from `∀ q, IsActiveSlot a p₁ p₂ q`! -/
theorem r4Active_of_all_active {a : Fin 4 → K} {p₁ p₂ : K}
    (hact : ∀ q : Fin 4, IsActiveSlot a p₁ p₂ q) :
    ((a 0 ≠ 0 ∧ a 1 = -a 0 ∧ a 2 = 0 ∧ a 3 = 0) → R4Active 0 p₁ p₂) ∧
    ((a 0 = 0 ∧ a 1 ≠ 0 ∧ a 2 = -a 1 ∧ a 3 = 0) → R4Active 1 p₁ p₂) ∧
    ((a 0 = 0 ∧ a 1 = 0 ∧ a 2 ≠ 0 ∧ a 3 = -a 2) → R4Active 2 p₁ p₂) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨ha0, ha1, ha2, ha3⟩ hp2
    apply hact 0
    rw [pderiv_paPoly4, pderiv_qbPoly4_zero, paPoly4, qbPoly4, b1Poly, b2Poly, Fin.sum_univ_four,
      ha1, ha2, ha3, hp2]
    simp only [map_neg, map_zero, zero_mul, add_zero]
    ring
  · rintro ⟨ha0, ha1, ha2, ha3⟩ hsum
    have hp2 : p₂ = -p₁ := eq_neg_of_add_eq_zero_right hsum
    apply hact 1
    rw [pderiv_paPoly4, pderiv_qbPoly4_one, paPoly4, qbPoly4, b1Poly, b2Poly, Fin.sum_univ_four,
      ha0, ha2, ha3, hp2]
    simp only [map_neg, map_zero, zero_mul, add_zero]
    ring
  · rintro ⟨ha0, ha1, ha2, ha3⟩ hp2
    apply hact 2
    rw [pderiv_paPoly4, pderiv_qbPoly4_two, paPoly4, qbPoly4, b1Poly, b2Poly, Fin.sum_univ_four,
      ha0, ha1, ha3, hp2]
    simp only [map_neg, map_zero, zero_mul, add_zero]
    ring

/-- Under `paramOmit0Poly a`, `faceW2Edge 0 s` maps identically to `X s` (`s : Fin 6`). -/
theorem paramOmit0_faceW2Edge_zero (a : Fin 4 → K) (t : Fin 6 → K) (w : Fin 4 → K) (s : Fin 6) :
    paramOmit0 a t w (faceW2Edge 0 s) = t s := by
  fin_cases s <;> rfl

/-- Under `paramOmit4Poly a`, `faceW2Edge 4 s` maps identically to `X s` (`s : Fin 6`). -/
theorem paramOmit4_faceW2Edge_four (a : Fin 4 → K) (t : Fin 6 → K) (w : Fin 4 → K) (s : Fin 6) :
    paramOmit4 a t w (faceW2Edge 4 s) = t s := by
  fin_cases s <;> rfl

/-- Under `paramR4 0`, `faceW2Edge 0 s` maps identically to `t s`. -/
theorem paramR4_0_faceW2Edge_zero (c : K) (t : Fin 6 → K) (al be ga de : K) (s : Fin 6) :
    paramR4 0 c t al be ga de (faceW2Edge 0 s) = t s := by
  fin_cases s <;> rfl

/-- Under `paramR4 1`, `faceW2Edge 2 s` maps identically to `t s`. -/
theorem paramR4_1_faceW2Edge_two (c : K) (t : Fin 6 → K) (al be ga de : K) (s : Fin 6) :
    paramR4 1 c t al be ga de (faceW2Edge 2 s) = t s := by
  fin_cases s <;> rfl

/-- Under `paramR4 2`, `faceW2Edge 4 s` maps identically to `t s`. -/
theorem paramR4_2_faceW2Edge_four (c : K) (t : Fin 6 → K) (al be ga de : K) (s : Fin 6) :
    paramR4 2 c t al be ga de (faceW2Edge 4 s) = t s := by
  fin_cases s <;> rfl

/-- Any nonzero weight-2 linear form is nonzero on `face 0` under `paramOmit0Poly a`! -/
theorem aeval_paramOmit0Poly_w2Linear_zero_ne_zero (a : Fin 4 → K)
    {c : Fin 6 → K} (hc : ∃ s : Fin 6, c s ≠ 0) :
    aeval (paramOmit0Poly a) (∑ s : Fin 6, C (c s) * X (faceW2Edge 0 s)) ≠ 0 := by
  obtain ⟨s₀, hs₀⟩ := hc
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun s : Fin 6 ↦ if s = s₀ then (1 : K) else 0)) h0
  rw [eval_aeval_paramOmit0Poly, map_zero, map_sum] at hev
  simp only [map_mul, eval_C, eval_X, paramOmit0_faceW2Edge_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
  exact hs₀ hev

/-- Concrete lookup lemmas for `faceW2Edge k s` (`k ∈ {1, 2, 3, 4}`, `s : Fin 6`),
avoiding unfolding `edge5OfW3` inside `simp`. -/
@[simp] theorem faceW2Edge_1_0 : faceW2Edge 1 0 = mkEdge5 0 2 (by decide) := rfl
@[simp] theorem faceW2Edge_1_1 : faceW2Edge 1 1 = mkEdge5 0 3 (by decide) := rfl
@[simp] theorem faceW2Edge_1_2 : faceW2Edge 1 2 = mkEdge5 0 4 (by decide) := rfl
@[simp] theorem faceW2Edge_1_3 : faceW2Edge 1 3 = mkEdge5 2 3 (by decide) := rfl
@[simp] theorem faceW2Edge_1_4 : faceW2Edge 1 4 = mkEdge5 2 4 (by decide) := rfl
@[simp] theorem faceW2Edge_1_5 : faceW2Edge 1 5 = mkEdge5 3 4 (by decide) := rfl
@[simp] theorem faceW2Edge_2_0 : faceW2Edge 2 0 = mkEdge5 0 1 (by decide) := rfl
@[simp] theorem faceW2Edge_2_1 : faceW2Edge 2 1 = mkEdge5 0 3 (by decide) := rfl
@[simp] theorem faceW2Edge_2_2 : faceW2Edge 2 2 = mkEdge5 0 4 (by decide) := rfl
@[simp] theorem faceW2Edge_2_3 : faceW2Edge 2 3 = mkEdge5 1 3 (by decide) := rfl
@[simp] theorem faceW2Edge_2_4 : faceW2Edge 2 4 = mkEdge5 1 4 (by decide) := rfl
@[simp] theorem faceW2Edge_2_5 : faceW2Edge 2 5 = mkEdge5 3 4 (by decide) := rfl
@[simp] theorem faceW2Edge_3_0 : faceW2Edge 3 0 = mkEdge5 0 1 (by decide) := rfl
@[simp] theorem faceW2Edge_3_1 : faceW2Edge 3 1 = mkEdge5 0 2 (by decide) := rfl
@[simp] theorem faceW2Edge_3_2 : faceW2Edge 3 2 = mkEdge5 0 4 (by decide) := rfl
@[simp] theorem faceW2Edge_3_3 : faceW2Edge 3 3 = mkEdge5 1 2 (by decide) := rfl
@[simp] theorem faceW2Edge_3_4 : faceW2Edge 3 4 = mkEdge5 1 4 (by decide) := rfl
@[simp] theorem faceW2Edge_3_5 : faceW2Edge 3 5 = mkEdge5 2 4 (by decide) := rfl
@[simp] theorem faceW2Edge_4_0 : faceW2Edge 4 0 = mkEdge5 0 1 (by decide) := rfl
@[simp] theorem faceW2Edge_4_1 : faceW2Edge 4 1 = mkEdge5 0 2 (by decide) := rfl
@[simp] theorem faceW2Edge_4_2 : faceW2Edge 4 2 = mkEdge5 0 3 (by decide) := rfl
@[simp] theorem faceW2Edge_4_3 : faceW2Edge 4 3 = mkEdge5 1 2 (by decide) := rfl
@[simp] theorem faceW2Edge_4_4 : faceW2Edge 4 4 = mkEdge5 1 3 (by decide) := rfl
@[simp] theorem faceW2Edge_4_5 : faceW2Edge 4 5 = mkEdge5 2 3 (by decide) := rfl

/-- Any nonzero weight-2 linear form is nonzero on `face 4` under `paramOmit0Poly a` when `a` is alternating! -/
theorem aeval_paramOmit0Poly_w2Linear_four_ne_zero_of_alt {a : Fin 4 → K}
    (ha0 : a 0 ≠ 0) (ha1 : a 1 = -a 0) (ha2 : a 2 = a 0) (ha3 : a 3 = -a 0)
    {c : Fin 6 → K} (hc : ∃ s : Fin 6, c s ≠ 0) :
    aeval (paramOmit0Poly a) (∑ s : Fin 6, C (c s) * X (faceW2Edge 4 s)) ≠ 0 := by
  intro h0
  have hev (t : Fin 6 → K) : ∑ s : Fin 6, c s * paramOmit0 a t 0 (faceW2Edge 4 s) = 0 := by
    have h := congrArg (MvPolynomial.eval t) h0
    rw [eval_aeval_paramOmit0Poly, map_zero, map_sum] at h
    simpa [map_mul, eval_C, eval_X] using h
  have e2 := hev ![0, 0, 1, 0, 0, 0]
  have e4 := hev ![0, 0, 0, 0, 1, 0]
  have e5 := hev ![0, 0, 0, 0, 0, 1]
  have e0 := hev ![1, 0, 0, 0, 0, 0]
  have e1 := hev ![0, 1, 0, 0, 0, 0]
  have e3 := hev ![0, 0, 0, 1, 0, 0]
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, Fin.sum_univ_six, paramOmit0, mkEdge5, ha1, ha2, ha3] at e0 e1 e2 e3 e4 e5
  field_simp [ha0] at e0 e1 e2 e3 e4 e5
  have hc0 : c 0 = 0 := e2
  have hc1 : c 1 = 0 := e4
  have hc2 : c 2 = 0 := e5
  simp only [hc0, hc1, hc2] at e0 e1 e3
  have hc3 : c 3 = 0 := by linear_combination e0
  have hc4 : c 4 = 0 := by linear_combination e1
  have hc5 : c 5 = 0 := by linear_combination e3
  obtain ⟨s, hs⟩ := hc
  fin_cases s <;> exact hs (by assumption)

/-- Any nonzero weight-2 linear form is nonzero on the rank-6 face of `paramR4Poly cfg`
(`face 0` for `cfg = 0`, `face 2` for `cfg = 1`, `face 4` for `cfg = 2`)! -/
theorem aeval_paramR4Poly_w2Linear_ne_zero (cfg : Fin 3)
    {c : Fin 6 → K} (hc : ∃ s : Fin 6, c s ≠ 0) :
    let k₁ : Fin 5 := match cfg with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4
    aeval (paramR4Poly (K := K) cfg) (∑ s : Fin 6, C (c s) * X (faceW2Edge k₁ s)) ≠ 0 := by
  dsimp only
  obtain ⟨s₀, hs₀⟩ := hc
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun s : Fin 6 ↦ if s = s₀ then (1 : K) else 0)) h0
  rw [eval_aeval_paramR4Poly cfg (1 : K), map_zero, map_sum] at hev
  rcases (by fin_cases cfg <;> simp : cfg = 0 ∨ cfg = 1 ∨ cfg = 2) with rfl | rfl | rfl <;>
  · simp only [map_mul, eval_C, eval_X, paramR4_0_faceW2Edge_zero, paramR4_1_faceW2Edge_two,
      paramR4_2_faceW2Edge_four, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    exact hs₀ hev

/-- Under `paramOmit0Poly a` (`a 0 ≠ 0`, `a 2 ≠ 0 ∨ a 3 ≠ 0`), if `c : Fin 6 → K` is nonzero,
then at least one of the 3 faces `j ∈ {2, 3, 4}` has `aeval (paramOmit0Poly a) (L_j) ≠ 0`! -/
theorem exists_w2Linear_ne_zero_paramOmit0 {a : Fin 4 → K} (ha0 : a 0 ≠ 0)
    (h23 : a 2 ≠ 0 ∨ a 3 ≠ 0) {c : Fin 6 → K} (hc : ∃ s : Fin 6, c s ≠ 0) :
    ∃ j : Fin 5, (j = 2 ∨ j = 3 ∨ j = 4) ∧
      aeval (paramOmit0Poly a) (∑ s : Fin 6, C (c s) * X (faceW2Edge j s)) ≠ 0 := by
  by_contra hall; push Not at hall
  have h2 := hall 2 (Or.inl rfl)
  have h3 := hall 3 (Or.inr (Or.inl rfl))
  have h4 := hall 4 (Or.inr (Or.inr rfl))
  have hev (j : Fin 5) (hj : aeval (paramOmit0Poly a) (∑ s : Fin 6, C (c s) * X (faceW2Edge j s)) = 0)
      (t : Fin 6 → K) :
      ∑ s : Fin 6, c s * paramOmit0 a t 0 (faceW2Edge j s) = 0 := by
    have h := congrArg (MvPolynomial.eval t) hj
    rw [eval_aeval_paramOmit0Poly, map_zero, map_sum] at h
    simpa [map_mul, eval_C, eval_X] using h
  have e3_1 := hev 3 h3 ![0, 1, 0, 0, 0, 0]
  have e4_2 := hev 4 h4 ![0, 0, 1, 0, 0, 0]
  have e2_3 := hev 2 h2 ![0, 0, 0, 1, 0, 0]
  have e4_4 := hev 4 h4 ![0, 0, 0, 0, 1, 0]
  have e2_4 := hev 2 h2 ![0, 0, 0, 0, 1, 0]
  have e3_5 := hev 3 h3 ![0, 0, 0, 0, 0, 1]
  have e4_0 := hev 4 h4 ![1, 0, 0, 0, 0, 0]
  have e4_1 := hev 4 h4 ![0, 1, 0, 0, 0, 0]
  have e4_3 := hev 4 h4 ![0, 0, 0, 1, 0, 0]
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, Fin.sum_univ_six, paramOmit0, mkEdge5] at e3_1 e4_2 e2_3 e4_4 e2_4 e3_5 e4_0 e4_1 e4_3
  field_simp [ha0] at e3_1 e4_2 e2_3 e4_4 e2_4 e3_5 e4_0 e4_1 e4_3
  have hc0 : c 0 = 0 := by
    rcases h23 with ha2 | ha3
    · exact (mul_eq_zero.mp (by linear_combination -e3_1 : c 0 * a 2 = 0)).resolve_right ha2
    · exact (mul_eq_zero.mp (by linear_combination -e4_2 : c 0 * a 3 = 0)).resolve_right ha3
  have hc1 : c 1 = 0 := by
    rcases h23 with ha2 | ha3
    · exact (mul_eq_zero.mp (by linear_combination -e2_3 : c 1 * a 2 = 0)).resolve_right ha2
    · exact (mul_eq_zero.mp (by linear_combination -e4_4 : c 1 * a 3 = 0)).resolve_right ha3
  have hc2 : c 2 = 0 := by
    rcases h23 with ha2 | ha3
    · exact (mul_eq_zero.mp (by linear_combination -e2_4 : c 2 * a 2 = 0)).resolve_right ha2
    · exact (mul_eq_zero.mp (by linear_combination -e3_5 : c 2 * a 3 = 0)).resolve_right ha3
  simp only [hc0, hc1, hc2] at e4_0 e4_1 e4_3
  have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination e4_0 : c 3 * a 0 = 0)).resolve_right ha0
  have hc4 : c 4 = 0 := (mul_eq_zero.mp (by linear_combination e4_1 : c 4 * a 0 = 0)).resolve_right ha0
  have hc5 : c 5 = 0 := (mul_eq_zero.mp (by linear_combination e4_3 : c 5 * a 0 = 0)).resolve_right ha0
  obtain ⟨s, hs⟩ := hc
  fin_cases s <;> exact hs (by assumption)

/-- Under `paramOmit4Poly a` (`a 0 = 0`, `a 1 ≠ 0`, `a 3 ≠ 0`), if `c : Fin 6 → K` is nonzero,
then at least one of the 3 faces `j ∈ {0, 1, 2}` has `aeval (paramOmit4Poly a) (L_j) ≠ 0`! -/
theorem exists_w2Linear_ne_zero_paramOmit4 {a : Fin 4 → K} (ha0 : a 0 = 0)
    (ha1 : a 1 ≠ 0) (ha3 : a 3 ≠ 0) {c : Fin 6 → K} (hc : ∃ s : Fin 6, c s ≠ 0) :
    ∃ j : Fin 5, (j = 0 ∨ j = 1 ∨ j = 2) ∧
      aeval (paramOmit4Poly a) (∑ s : Fin 6, C (c s) * X (faceW2Edge j s)) ≠ 0 := by
  by_contra hall; push Not at hall
  have h1 := hall 1 (Or.inr (Or.inl rfl))
  have h2 := hall 2 (Or.inr (Or.inr rfl))
  have hev (j : Fin 5) (hj : aeval (paramOmit4Poly a) (∑ s : Fin 6, C (c s) * X (faceW2Edge j s)) = 0)
      (t : Fin 6 → K) :
      ∑ s : Fin 6, c s * paramOmit4 a t 0 (faceW2Edge j s) = 0 := by
    have h := congrArg (MvPolynomial.eval t) hj
    rw [eval_aeval_paramOmit4Poly, map_zero, map_sum] at h
    simpa [map_mul, eval_C, eval_X] using h
  have e2_0 := hev 2 h2 ![1, 0, 0, 0, 0, 0]
  have e2_1 := hev 2 h2 ![0, 1, 0, 0, 0, 0]
  have e2_2 := hev 2 h2 ![0, 0, 1, 0, 0, 0]
  have e2_4 := hev 2 h2 ![0, 0, 0, 0, 1, 0]
  have e1_3 := hev 1 h1 ![0, 0, 0, 1, 0, 0]
  have e1_4 := hev 1 h1 ![0, 0, 0, 0, 1, 0]
  simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, -div_eq_zero_iff, Fin.sum_univ_six, paramOmit4, mkEdge5, ha0] at e2_0 e2_1 e2_2 e2_4 e1_3 e1_4
  field_simp [ha3] at e2_1 e2_2 e2_4 e1_3 e1_4
  have hc0 : c 0 = 0 := e2_0
  have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination -e2_1 : c 2 * a 1 = 0)).resolve_right ha1
  have hc4 : c 4 = 0 := (mul_eq_zero.mp (by linear_combination -e1_3 : c 4 * a 1 = 0)).resolve_right ha1
  have hc5 : c 5 = 0 := (mul_eq_zero.mp (by linear_combination -e1_4 : c 5 * a 1 = 0)).resolve_right ha1
  simp only [hc2, hc4, hc5] at e2_2 e2_4
  have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination e2_2 : c 1 * a 3 = 0)).resolve_right ha3
  have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination e2_4 : c 3 * a 3 = 0)).resolve_right ha3
  obtain ⟨s, hs⟩ := hc
  fin_cases s <;> exact hs (by assumption)

end PaScalingParam

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
