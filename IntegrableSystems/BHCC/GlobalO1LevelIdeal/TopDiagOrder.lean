module

public import IntegrableSystems.BHCC.GlobalO1.AllDegHomogLimit
public import IntegrableSystems.BHCC.Quadric.ZeroLayerBase

/-!
# All-degree weight-3 restriction & 4-variable multiaffine diagonal vanishing order (`r ≤ 2`)

This module establishes the foundational all-degree (`d ≤ 16`) algebraic infrastructure for
attacking Branch II Subcase II.1 (`layerPoly P = 0`, the 4D analogue of O2's `ConjS`):

1. **Universal 4-variable multiaffine diagonal vanishing order theorem (`r ≤ 2`)**:
   For ANY multiaffine `F ∈ MvPolynomial (Fin 4) K` over a characteristic-zero field `K`
   vanishing identically on the diagonal `y₀ = y₁ = y₂ = y₃`:
   - `diagTaylor1Vec_sum_eq_zero`: the first-order diagonal derivative vector
     `diagTaylor1Vec t F m = (∂_m F)(t, t, t, t)` satisfies `∑ m : Fin 4, diagTaylor1Vec t F m = 0`;
   - `eq_span_b1_b2_of_diagTaylor1_eq_zero`: if `∀ t m, diagTaylor1Vec t F m = 0`, then `F`
     lies in the **2-dimensional** space spanned by
     `b1Poly = (X 0 - X 1) * (X 2 - X 3)` and `b2Poly = (X 0 - X 2) * (X 1 - X 3)`,
     explicitly `F = C (F.coeff (sqExp4 {0, 2})) * b1Poly + C (F.coeff (sqExp4 {0, 1})) * b2Poly`!
   In particular, `F` is homogeneous quadratic and translation-invariant (`F(t + u) = F(u)`),
   so EVERY nonzero multiaffine polynomial in 4 variables vanishing on the diagonal has
   diagonal vanishing order `r ∈ {1, 2}` (NEVER `3` or `4`!).

2. **Weight-3 restriction `topA`, `topB` (and polynomial versions `topAPoly`, `topBPoly`)**:
   Restricting a multiaffine polynomial `P ∈ K[Vertex 4]` to the layer-collapsed profile
   `X_{0000} = x₀`, `X_{|v|=1} = x₁`, `X_{|v|=2} = x₂`, `X_{ν_m} = y_m`, `X_{1111} = z`
   yields `P(topProfile x₀ x₁ x₂ y z) = z * eval y (topA P x₀ x₁ x₂) + eval y (topB P x₀ x₁ x₂)`,
   where `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂` are multiaffine polynomials in `MvPolynomial (Fin 4) K`.
   When `layerPoly P = 0`, both vanish identically on the diagonal `y = (t, t, t, t)`.

3. **Symmetry & homogeneous-part propagation of `layerPoly P = 0`**:
   `layerPoly_homogSqPart_eq_zero`, `layerPoly_complementPoly_eq_zero`, and
   `layerPoly_invertPoly_eq_zero`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

section Helpers

/-- Composition of `MvPolynomial.eval` with `MvPolynomial.aeval`. -/
theorem eval_aeval_eq {K σ τ : Type*} [CommSemiring K]
    (y : τ → K) (f : σ → MvPolynomial τ K) (Q : MvPolynomial σ K) :
    eval y (aeval f Q) = eval (fun v ↦ eval y (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w ih => simp only [map_mul, aeval_X, eval_X, ih]

/-- `pderiv a Q` has degree in `b` at most `Q.degreeOf b`. -/
theorem degreeOf_pderiv_le' {K σ : Type*} [CommRing K] [DecidableEq σ]
    (a b : σ) (Q : MvPolynomial σ K) :
    (pderiv a Q).degreeOf b ≤ Q.degreeOf b := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single a 1 ∈ Q.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hle : m b ≤ (m + Finsupp.single a 1 : σ →₀ ℕ) b := by
    rw [Finsupp.add_apply]; omega
  exact hle.trans (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s b) hm')

/-- Expanding a sum over all 16 subsets of `Fin 4`. -/
private theorem sum_finset_fin4 {R : Type*} [AddCommMonoid R] (f : Finset (Fin 4) → R) :
    ∑ S : Finset (Fin 4), f S =
      f ∅ + f {0} + f {1} + f {2} + f {3} +
      f {0, 1} + f {0, 2} + f {0, 3} + f {1, 2} + f {1, 3} + f {2, 3} +
      f {1, 2, 3} + f {0, 2, 3} + f {0, 1, 3} + f {0, 1, 2} + f Finset.univ := by
  let L : List (Finset (Fin 4)) :=
    [∅, {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
     {1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2}, Finset.univ]
  have hnodup : L.Nodup := by decide
  have huniv : (Finset.univ : Finset (Finset (Fin 4))) = L.toFinset := by decide
  rw [huniv, List.sum_toFinset _ hnodup]
  simp [L, add_assoc]

end Helpers

section FourVarDiagOrder

variable {K : Type*} [Field K]

/-- Squarefree exponent vector on `Fin 4`. -/
noncomputable def sqExp4 (S : Finset (Fin 4)) : Fin 4 →₀ ℕ :=
  Finsupp.onFinset S (fun m ↦ if m ∈ S then 1 else 0) (fun _ h ↦ by
    split_ifs at h with hm
    · exact hm
    · exact absurd rfl h)

@[simp] theorem sqExp4_apply (S : Finset (Fin 4)) (m : Fin 4) :
    sqExp4 S m = if m ∈ S then 1 else 0 := rfl

/-- The two basis polynomials of translation-invariant multiaffine quadratics in 4 variables. -/
noncomputable def b1Poly : MvPolynomial (Fin 4) K := (X 0 - X 1) * (X 2 - X 3)

noncomputable def b2Poly : MvPolynomial (Fin 4) K := (X 0 - X 2) * (X 1 - X 3)

theorem eval_b1Poly (u : Fin 4 → K) :
    eval u (b1Poly : MvPolynomial (Fin 4) K) = (u 0 - u 1) * (u 2 - u 3) := by
  simp [b1Poly]

theorem eval_b2Poly (u : Fin 4 → K) :
    eval u (b2Poly : MvPolynomial (Fin 4) K) = (u 0 - u 2) * (u 1 - u 3) := by
  simp [b2Poly]

theorem eval_b1Poly_shift (t : K) (u : Fin 4 → K) :
    eval (fun m ↦ t + u m) (b1Poly : MvPolynomial (Fin 4) K) =
      eval u (b1Poly : MvPolynomial (Fin 4) K) := by
  simp only [eval_b1Poly]; ring

theorem eval_b2Poly_shift (t : K) (u : Fin 4 → K) :
    eval (fun m ↦ t + u m) (b2Poly : MvPolynomial (Fin 4) K) =
      eval u (b2Poly : MvPolynomial (Fin 4) K) := by
  simp only [eval_b2Poly]; ring

theorem eval_b1Poly_smul (s : K) (u : Fin 4 → K) :
    eval (fun m ↦ s * u m) (b1Poly : MvPolynomial (Fin 4) K) =
      s ^ 2 * eval u (b1Poly : MvPolynomial (Fin 4) K) := by
  simp only [eval_b1Poly]; ring

theorem eval_b2Poly_smul (s : K) (u : Fin 4 → K) :
    eval (fun m ↦ s * u m) (b2Poly : MvPolynomial (Fin 4) K) =
      s ^ 2 * eval u (b2Poly : MvPolynomial (Fin 4) K) := by
  simp only [eval_b2Poly]; ring

/-- Every multiaffine polynomial `F ∈ K[Fin 4]` is the sum of its 16 squarefree monomials. -/
theorem eq_sum_sqExp4_of_multiaffine {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) :
    F = ∑ S : Finset (Fin 4), C (F.coeff (sqExp4 S)) * ∏ m ∈ S, X m := by
  classical
  have hprod_eq (S : Finset (Fin 4)) :
      (C (F.coeff (sqExp4 S)) * ∏ m ∈ S, X m : MvPolynomial (Fin 4) K) =
        monomial (sqExp4 S) (F.coeff (sqExp4 S)) := by
    rw [monomial_eq]
    congr 1
    symm
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      simp [hm]
    · intro m _ hm
      simp [hm]
  simp_rw [hprod_eq]
  ext d
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hd : ∀ m : Fin 4, d m ≤ 1
  · let S₀ : Finset (Fin 4) := Finset.univ.filter fun m ↦ d m = 1
    have hsq : sqExp4 S₀ = d := by
      ext m
      simp only [sqExp4_apply, S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      have hle := hd m
      split_ifs with h1 <;> omega
    rw [Finset.sum_eq_single S₀]
    · simp [hsq]
    · intro S _ hne
      have hne' : sqExp4 S ≠ d := by
        intro heq
        apply hne
        ext m
        have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f m) (heq.trans hsq.symm)
        simp only [sqExp4_apply] at this
        by_cases h1 : m ∈ S <;> by_cases h2 : m ∈ S₀ <;> simp [h1, h2] at this ⊢
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ S₀) h
  · push Not at hd
    obtain ⟨m₀, hm₀⟩ := hd
    have hcoeff0 : F.coeff d = 0 := by
      by_contra hne
      have hle := (monomial_le_degreeOf m₀ (mem_support_iff.mpr hne)).trans (hMA m₀)
      omega
    rw [hcoeff0]
    symm
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hne : sqExp4 S ≠ d := by
      intro heq
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f m₀) heq
      simp only [sqExp4_apply] at this
      split_ifs at this <;> omega
    simp [hne]

/-- Explicit expansion of a multiaffine 4-variable polynomial into its 16 coefficients. -/
theorem eval_eq_sum_16 {F : MvPolynomial (Fin 4) K} (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (u : Fin 4 → K) :
    eval u F =
      F.coeff (sqExp4 ∅) +
      F.coeff (sqExp4 {0}) * u 0 + F.coeff (sqExp4 {1}) * u 1 +
      F.coeff (sqExp4 {2}) * u 2 + F.coeff (sqExp4 {3}) * u 3 +
      F.coeff (sqExp4 {0, 1}) * u 0 * u 1 + F.coeff (sqExp4 {0, 2}) * u 0 * u 2 +
      F.coeff (sqExp4 {0, 3}) * u 0 * u 3 + F.coeff (sqExp4 {1, 2}) * u 1 * u 2 +
      F.coeff (sqExp4 {1, 3}) * u 1 * u 3 + F.coeff (sqExp4 {2, 3}) * u 2 * u 3 +
      F.coeff (sqExp4 {1, 2, 3}) * u 1 * u 2 * u 3 +
      F.coeff (sqExp4 {0, 2, 3}) * u 0 * u 2 * u 3 +
      F.coeff (sqExp4 {0, 1, 3}) * u 0 * u 1 * u 3 +
      F.coeff (sqExp4 {0, 1, 2}) * u 0 * u 1 * u 2 +
      F.coeff (sqExp4 Finset.univ) * u 0 * u 1 * u 2 * u 3 := by
  classical
  conv_lhs => rw [eq_sum_sqExp4_of_multiaffine hMA]
  rw [map_sum, sum_finset_fin4]
  have h1 : ∀ a b : Fin 4, a ≠ b → ∏ m ∈ ({a, b} : Finset (Fin 4)), u m = u a * u b :=
    fun a b h ↦ Finset.prod_pair h
  have h2 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      ∏ m ∈ ({a, b, c} : Finset (Fin 4)), u m = u a * u b * u c := by
    intro a b c hab hac hbc
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc, mul_assoc]
  simp only [map_mul, eval_C, map_prod, eval_X, Finset.prod_empty, Finset.prod_singleton,
    Fin.prod_univ_four, mul_one]
  rw [h1 0 1 (by decide), h1 0 2 (by decide), h1 0 3 (by decide),
    h1 1 2 (by decide), h1 1 3 (by decide), h1 2 3 (by decide),
    h2 1 2 3 (by decide) (by decide) (by decide),
    h2 0 2 3 (by decide) (by decide) (by decide),
    h2 0 1 3 (by decide) (by decide) (by decide),
    h2 0 1 2 (by decide) (by decide) (by decide)]
  ring

/-- The 16 coefficients of a multiaffine `F ∈ K[Fin 4]` determine `F` via `eval_eq_sum_16`. -/
theorem eval_diag_poly_eq {F : MvPolynomial (Fin 4) K} (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (t : K) :
    eval (fun _ ↦ t) F =
      F.coeff (sqExp4 ∅) +
      (F.coeff (sqExp4 {0}) + F.coeff (sqExp4 {1}) + F.coeff (sqExp4 {2}) + F.coeff (sqExp4 {3})) * t +
      (F.coeff (sqExp4 {0, 1}) + F.coeff (sqExp4 {0, 2}) + F.coeff (sqExp4 {0, 3}) +
       F.coeff (sqExp4 {1, 2}) + F.coeff (sqExp4 {1, 3}) + F.coeff (sqExp4 {2, 3})) * t ^ 2 +
      (F.coeff (sqExp4 {1, 2, 3}) + F.coeff (sqExp4 {0, 2, 3}) +
       F.coeff (sqExp4 {0, 1, 3}) + F.coeff (sqExp4 {0, 1, 2})) * t ^ 3 +
      F.coeff (sqExp4 Finset.univ) * t ^ 4 := by
  rw [eval_eq_sum_16 hMA]
  ring

/-- First-order diagonal derivative vector `m ↦ (∂_m F)(t, t, t, t)`. -/
noncomputable def diagTaylor1Vec (t : K) (F : MvPolynomial (Fin 4) K) (m : Fin 4) : K :=
  eval (fun _ ↦ t) (pderiv m F)

/-- Exact finite-difference formula for `pderiv m` of a multiaffine polynomial. -/
theorem eval_pderiv_of_multiaffine {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (m : Fin 4) (u : Fin 4 → K) :
    eval u (pderiv m F) = eval (update u m 1) F - eval (update u m 0) F := by
  have h1 := eval_update_of_degreeOf_le_one (hMA m) u 1
  linear_combination -h1

theorem diagTaylor1Vec_formulas {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (t : K) :
    diagTaylor1Vec t F 0 =
      F.coeff (sqExp4 {0}) +
      (F.coeff (sqExp4 {0, 1}) + F.coeff (sqExp4 {0, 2}) + F.coeff (sqExp4 {0, 3})) * t +
      (F.coeff (sqExp4 {0, 2, 3}) + F.coeff (sqExp4 {0, 1, 3}) + F.coeff (sqExp4 {0, 1, 2})) * t ^ 2 +
      F.coeff (sqExp4 Finset.univ) * t ^ 3 ∧
    diagTaylor1Vec t F 1 =
      F.coeff (sqExp4 {1}) +
      (F.coeff (sqExp4 {0, 1}) + F.coeff (sqExp4 {1, 2}) + F.coeff (sqExp4 {1, 3})) * t +
      (F.coeff (sqExp4 {1, 2, 3}) + F.coeff (sqExp4 {0, 1, 3}) + F.coeff (sqExp4 {0, 1, 2})) * t ^ 2 +
      F.coeff (sqExp4 Finset.univ) * t ^ 3 ∧
    diagTaylor1Vec t F 2 =
      F.coeff (sqExp4 {2}) +
      (F.coeff (sqExp4 {0, 2}) + F.coeff (sqExp4 {1, 2}) + F.coeff (sqExp4 {2, 3})) * t +
      (F.coeff (sqExp4 {1, 2, 3}) + F.coeff (sqExp4 {0, 2, 3}) + F.coeff (sqExp4 {0, 1, 2})) * t ^ 2 +
      F.coeff (sqExp4 Finset.univ) * t ^ 3 ∧
    diagTaylor1Vec t F 3 =
      F.coeff (sqExp4 {3}) +
      (F.coeff (sqExp4 {0, 3}) + F.coeff (sqExp4 {1, 3}) + F.coeff (sqExp4 {2, 3})) * t +
      (F.coeff (sqExp4 {1, 2, 3}) + F.coeff (sqExp4 {0, 2, 3}) + F.coeff (sqExp4 {0, 1, 3})) * t ^ 2 +
      F.coeff (sqExp4 Finset.univ) * t ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · unfold diagTaylor1Vec
    rw [eval_pderiv_of_multiaffine hMA, eval_eq_sum_16 hMA, eval_eq_sum_16 hMA]
    simp only [update_self, update_of_ne (show (0 : Fin 4) ≠ 1 by decide),
      update_of_ne (show (0 : Fin 4) ≠ 2 by decide), update_of_ne (show (0 : Fin 4) ≠ 3 by decide),
      update_of_ne (show (1 : Fin 4) ≠ 0 by decide), update_of_ne (show (1 : Fin 4) ≠ 2 by decide),
      update_of_ne (show (1 : Fin 4) ≠ 3 by decide), update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
      update_of_ne (show (2 : Fin 4) ≠ 1 by decide), update_of_ne (show (2 : Fin 4) ≠ 3 by decide),
      update_of_ne (show (3 : Fin 4) ≠ 0 by decide), update_of_ne (show (3 : Fin 4) ≠ 1 by decide),
      update_of_ne (show (3 : Fin 4) ≠ 2 by decide)]
    ring

/-- A degree-≤4 univariate polynomial over a characteristic-zero field vanishing on `0, ±1, ±2`
has all five coefficients zero. -/
private theorem deg4_coeffs_zero_of_eval_zero [CharZero K] {c0 c1 c2 c3 c4 : K}
    (h : ∀ t : K, c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 ∧ c4 = 0 := by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1); have h2 := h 2; have hm2 := h (-2)
  have hc0 : c0 = 0 := by linear_combination h0
  have h24 : 2 * c2 + 2 * c4 = 0 := by linear_combination h1 + hm1 - 2 * hc0
  have h24' : 8 * c2 + 32 * c4 = 0 := by linear_combination h2 + hm2 - 2 * hc0
  have hc4 : c4 = 0 := by
    have h24c4 : (24 : K) * c4 = 0 := by linear_combination h24' - 4 * h24
    have h24ne : (24 : K) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h24c4).resolve_left h24ne
  have hc2 : c2 = 0 := by
    have h2c2 : (2 : K) * c2 = 0 := by linear_combination h24 - 2 * hc4
    have h2ne : (2 : K) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h2c2).resolve_left h2ne
  have h13 : 2 * c1 + 2 * c3 = 0 := by linear_combination h1 - hm1
  have h13' : 4 * c1 + 16 * c3 = 0 := by linear_combination h2 - hm2
  have hc3 : c3 = 0 := by
    have h12c3 : (12 : K) * c3 = 0 := by linear_combination h13' - 2 * h13
    have h12ne : (12 : K) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h12c3).resolve_left h12ne
  have hc1 : c1 = 0 := by
    have h2c1 : (2 : K) * c1 = 0 := by linear_combination h13 - 2 * hc3
    have h2ne : (2 : K) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h2c1).resolve_left h2ne
  exact ⟨hc0, hc1, hc2, hc3, hc4⟩

/-- Exact layer-sum vanishing for a multiaffine `F ∈ K[Fin 4]` vanishing on the diagonal. -/
theorem diag_layer_sums_eq_zero [CharZero K] {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0) :
    F.coeff (sqExp4 ∅) = 0 ∧
    F.coeff (sqExp4 {0}) + F.coeff (sqExp4 {1}) + F.coeff (sqExp4 {2}) + F.coeff (sqExp4 {3}) = 0 ∧
    F.coeff (sqExp4 {0, 1}) + F.coeff (sqExp4 {0, 2}) + F.coeff (sqExp4 {0, 3}) +
      F.coeff (sqExp4 {1, 2}) + F.coeff (sqExp4 {1, 3}) + F.coeff (sqExp4 {2, 3}) = 0 ∧
    F.coeff (sqExp4 {1, 2, 3}) + F.coeff (sqExp4 {0, 2, 3}) +
      F.coeff (sqExp4 {0, 1, 3}) + F.coeff (sqExp4 {0, 1, 2}) = 0 ∧
    F.coeff (sqExp4 Finset.univ) = 0 :=
  deg4_coeffs_zero_of_eval_zero fun t ↦ by rw [← eval_diag_poly_eq hMA t]; exact hdiag t

/-- For any multiaffine `F ∈ K[Fin 4]` vanishing on the diagonal, the first-order diagonal
derivative vector has zero sum: `∑ m : Fin 4, diagTaylor1Vec t F m = 0`. -/
theorem diagTaylor1Vec_sum_eq_zero [CharZero K] {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0) (t : K) :
    ∑ m : Fin 4, diagTaylor1Vec t F m = 0 := by
  obtain ⟨_, h1, h2, h3, h4⟩ := diag_layer_sums_eq_zero hMA hdiag
  obtain ⟨hf0, hf1, hf2, hf3⟩ := diagTaylor1Vec_formulas hMA t
  rw [Fin.sum_univ_four, hf0, hf1, hf2, hf3]
  linear_combination h1 + 2 * t * h2 + 3 * t ^ 2 * h3 + 4 * t ^ 3 * h4

/-- **Universal 4-variable multiaffine diagonal vanishing order theorem (`r ≤ 2`)**:
If a multiaffine polynomial `F ∈ K[Fin 4]` over a characteristic-zero field vanishes identically
on the diagonal AND has vanishing first-order diagonal derivatives `diagTaylor1Vec t F m = 0`
for all `t, m`, then `F` lies in the 2-dimensional space spanned by `b1Poly` and `b2Poly`! -/
theorem eq_span_b1_b2_of_diagTaylor1_eq_zero [CharZero K] {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0)
    (h1zero : ∀ (t : K) (m : Fin 4), diagTaylor1Vec t F m = 0) :
    F = C (F.coeff (sqExp4 {0, 2})) * b1Poly + C (F.coeff (sqExp4 {0, 1})) * b2Poly := by
  obtain ⟨h0, _, _, _, h4⟩ := diag_layer_sums_eq_zero hMA hdiag
  have hdeg3 (m : Fin 4) (c0 c1 c2 c3 : K)
      (heq : ∀ t : K, diagTaylor1Vec t F m = c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) :
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
    obtain ⟨hc0, hc1, hc2, hc3, _⟩ := deg4_coeffs_zero_of_eval_zero (c0 := c0) (c1 := c1)
      (c2 := c2) (c3 := c3) (c4 := 0) fun t ↦ by
      have := h1zero t m
      rw [heq t] at this
      linear_combination this
    exact ⟨hc0, hc1, hc2, hc3⟩
  obtain ⟨h0_1, h0_2, h0_3, _⟩ := hdeg3 0 _ _ _ _ fun t ↦ (diagTaylor1Vec_formulas hMA t).1
  obtain ⟨h1_1, h1_2, h1_3, _⟩ := hdeg3 1 _ _ _ _ fun t ↦ (diagTaylor1Vec_formulas hMA t).2.1
  obtain ⟨h2_1, h2_2, h2_3, _⟩ := hdeg3 2 _ _ _ _ fun t ↦ (diagTaylor1Vec_formulas hMA t).2.2.1
  obtain ⟨h3_1, h3_2, h3_3, _⟩ := hdeg3 3 _ _ _ _ fun t ↦ (diagTaylor1Vec_formulas hMA t).2.2.2
  have h3_ne : (3 : K) ≠ 0 := by norm_num
  have h2_ne : (2 : K) ≠ 0 := by norm_num
  have hsum3 : F.coeff (sqExp4 {1, 2, 3}) + F.coeff (sqExp4 {0, 2, 3}) +
      F.coeff (sqExp4 {0, 1, 3}) + F.coeff (sqExp4 {0, 1, 2}) = 0 := by
    have h3s : (3 : K) * (F.coeff (sqExp4 {1, 2, 3}) + F.coeff (sqExp4 {0, 2, 3}) +
        F.coeff (sqExp4 {0, 1, 3}) + F.coeff (sqExp4 {0, 1, 2})) = 0 := by
      linear_combination h0_3 + h1_3 + h2_3 + h3_3
    exact (mul_eq_zero.mp h3s).resolve_left h3_ne
  have hc123 : F.coeff (sqExp4 {1, 2, 3}) = 0 := by linear_combination hsum3 - h0_3
  have hc023 : F.coeff (sqExp4 {0, 2, 3}) = 0 := by linear_combination hsum3 - h1_3
  have hc013 : F.coeff (sqExp4 {0, 1, 3}) = 0 := by linear_combination hsum3 - h2_3
  have hc012 : F.coeff (sqExp4 {0, 1, 2}) = 0 := by linear_combination hsum3 - h3_3
  have hc23 : F.coeff (sqExp4 {2, 3}) = F.coeff (sqExp4 {0, 1}) := by
    have h2eq : (2 : K) * (F.coeff (sqExp4 {2, 3}) - F.coeff (sqExp4 {0, 1})) = 0 := by
      linear_combination h2_2 + h3_2 - h0_2 - h1_2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2_ne)
  have hc13 : F.coeff (sqExp4 {1, 3}) = F.coeff (sqExp4 {0, 2}) := by
    have h2eq : (2 : K) * (F.coeff (sqExp4 {1, 3}) - F.coeff (sqExp4 {0, 2})) = 0 := by
      linear_combination h1_2 + h3_2 - h0_2 - h2_2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2_ne)
  have hc03 : F.coeff (sqExp4 {0, 3}) = -F.coeff (sqExp4 {0, 1}) - F.coeff (sqExp4 {0, 2}) := by
    linear_combination h0_2
  have hc12 : F.coeff (sqExp4 {1, 2}) = -F.coeff (sqExp4 {0, 1}) - F.coeff (sqExp4 {0, 2}) := by
    linear_combination h1_2 - hc13
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun u _ ↦ ?_)
  rw [map_sub, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Poly, eval_b2Poly,
    eval_eq_sum_16 hMA u]
  rw [h0, h0_1, h1_1, h2_1, h3_1, hc23, hc13, hc03, hc12, hc123, hc023, hc013, hc012, h4]
  ring

/-- Polynomial expansion in `ε`: for any multiaffine `F ∈ K[Fin 4]` vanishing on the diagonal,
`F(t + ε u) = ε * ∑ m, diagTaylor1Vec t F m * u m + c2 * ε^2 + c3 * ε^3 + c4 * ε^4`. -/
theorem eval_diag_shift_order1 {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1)
    (hdiag : ∀ t : K, eval (fun _ ↦ t) F = 0) (t : K) (u : Fin 4 → K) :
    ∃ c2 c3 c4 : K, ∀ ε : K,
      eval (fun m ↦ t + ε * u m) F =
        ε * (∑ m : Fin 4, diagTaylor1Vec t F m * u m) + c2 * ε ^ 2 + c3 * ε ^ 3 + c4 * ε ^ 4 := by
  let c2 : K :=
    F.coeff (sqExp4 {0, 1}) * u 0 * u 1 + F.coeff (sqExp4 {0, 2}) * u 0 * u 2 +
    F.coeff (sqExp4 {0, 3}) * u 0 * u 3 + F.coeff (sqExp4 {1, 2}) * u 1 * u 2 +
    F.coeff (sqExp4 {1, 3}) * u 1 * u 3 + F.coeff (sqExp4 {2, 3}) * u 2 * u 3 +
    F.coeff (sqExp4 {1, 2, 3}) * t * (u 1 * u 2 + u 1 * u 3 + u 2 * u 3) +
    F.coeff (sqExp4 {0, 2, 3}) * t * (u 0 * u 2 + u 0 * u 3 + u 2 * u 3) +
    F.coeff (sqExp4 {0, 1, 3}) * t * (u 0 * u 1 + u 0 * u 3 + u 1 * u 3) +
    F.coeff (sqExp4 {0, 1, 2}) * t * (u 0 * u 1 + u 0 * u 2 + u 1 * u 2) +
    F.coeff (sqExp4 Finset.univ) * t ^ 2 *
      (u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3)
  let c3 : K :=
    F.coeff (sqExp4 {1, 2, 3}) * u 1 * u 2 * u 3 +
    F.coeff (sqExp4 {0, 2, 3}) * u 0 * u 2 * u 3 +
    F.coeff (sqExp4 {0, 1, 3}) * u 0 * u 1 * u 3 +
    F.coeff (sqExp4 {0, 1, 2}) * u 0 * u 1 * u 2 +
    F.coeff (sqExp4 Finset.univ) * t *
      (u 1 * u 2 * u 3 + u 0 * u 2 * u 3 + u 0 * u 1 * u 3 + u 0 * u 1 * u 2)
  let c4 : K := F.coeff (sqExp4 Finset.univ) * u 0 * u 1 * u 2 * u 3
  refine ⟨c2, c3, c4, fun ε ↦ ?_⟩
  have hd0 := hdiag t
  rw [eval_diag_poly_eq hMA t] at hd0
  obtain ⟨hf0, hf1, hf2, hf3⟩ := diagTaylor1Vec_formulas hMA t
  rw [eval_eq_sum_16 hMA, Fin.sum_univ_four, hf0, hf1, hf2, hf3]
  dsimp only [c2, c3, c4]
  linear_combination hd0

end FourVarDiagOrder

/-! ## Weight-3 restriction `topA`, `topB`, `topAPoly`, `topBPoly` -/

section Weight3Restriction

/-- Weight-3 lookup: for `v : Vertex 4` with `weight v = 3`, the unique `m : Fin 4` with `v = lagW3 m`. -/
def lagW3Idx (v : Vertex 4) : Fin 4 :=
  if v 0 = false then 0
  else if v 1 = false then 1
  else if v 2 = false then 2
  else 3

theorem lagW3_lagW3Idx {v : Vertex 4} (hv : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v hv; decide

theorem lagW3Idx_lagW3 (m : Fin 4) : lagW3Idx (lagW3 m) = m := by
  revert m; decide

/-- Layer-collapsed four-cube assignment with free weight-3 values `y : Fin 4 → K` and top `z : K`. -/
def topProfile {K : Type*} (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) (v : Vertex 4) : K :=
  if Cube.weight v = 0 then x₀
  else if Cube.weight v = 1 then x₁
  else if Cube.weight v = 2 then x₂
  else if Cube.weight v = 3 then y (lagW3Idx v)
  else z

theorem topProfile_top4V {K : Type*} (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) :
    topProfile x₀ x₁ x₂ y z top4V = z := by
  have hw : Cube.weight top4V = 4 := by decide
  simp [topProfile, hw]

theorem topProfile_update_top4V {K : Type*} (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z z' : K) :
    update (topProfile x₀ x₁ x₂ y z) top4V z' = topProfile x₀ x₁ x₂ y z' := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp [topProfile_top4V]
  · rw [update_of_ne hv]
    have hlt : Cube.weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
      omega
    unfold topProfile
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
    rcases hcases with h | h | h | h <;> simp [h]

theorem topProfile_diag {K : Type*} (x₀ x₁ x₂ x₃ x₄ : K) :
    topProfile x₀ x₁ x₂ (fun _ ↦ x₃) x₄ = fun v ↦ ![x₀, x₁, x₂, x₃, x₄] (weightFin5 v) := by
  funext v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h <;>
    simp [topProfile, weightFin5, h]

variable {K : Type*} [Field K]

/-- Substitution vector sending `Vertex 4` into `MvPolynomial (Fin 4) K` at fixed `(x₀, x₁, x₂, z)`. -/
noncomputable def topSubstVec (x₀ x₁ x₂ z : K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  if Cube.weight v = 0 then C x₀
  else if Cube.weight v = 1 then C x₁
  else if Cube.weight v = 2 then C x₂
  else if Cube.weight v = 3 then X (lagW3Idx v)
  else C z

/-- Top-derivative weight-3 restriction `A_top(x₀, x₁, x₂; y) ∈ K[Fin 4]`. -/
noncomputable def topA (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) : MvPolynomial (Fin 4) K :=
  aeval (topSubstVec x₀ x₁ x₂ 0) (pderiv top4V P)

/-- Top-free weight-3 restriction `B_top(x₀, x₁, x₂; y) ∈ K[Fin 4]`. -/
noncomputable def topB (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) : MvPolynomial (Fin 4) K :=
  aeval (topSubstVec x₀ x₁ x₂ 0) P

theorem eval_topSubstVec (x₀ x₁ x₂ z : K) (y : Fin 4 → K) (v : Vertex 4) :
    eval y (topSubstVec x₀ x₁ x₂ z v) = topProfile x₀ x₁ x₂ y z v := by
  unfold topSubstVec topProfile
  split_ifs <;> simp

theorem eval_topA (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval y (topA P x₀ x₁ x₂) = eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V P) := by
  unfold topA
  rw [eval_aeval_eq]
  congr 2; funext v; exact eval_topSubstVec x₀ x₁ x₂ 0 y v

theorem eval_topB (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval y (topB P x₀ x₁ x₂) = eval (topProfile x₀ x₁ x₂ y 0) P := by
  unfold topB
  rw [eval_aeval_eq]
  congr 2; funext v; exact eval_topSubstVec x₀ x₁ x₂ 0 y v

/-- Exact linear-in-`z` decomposition on `topProfile`. -/
theorem eval_topProfile_eq {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) :
    eval (topProfile x₀ x₁ x₂ y z) P =
      z * eval y (topA P x₀ x₁ x₂) + eval y (topB P x₀ x₁ x₂) := by
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (topProfile x₀ x₁ x₂ y 0) z
  rw [topProfile_update_top4V, topProfile_update_top4V] at h1
  rw [eval_topA, eval_topB]
  linear_combination h1

/-- `aeval (topSubstVec x₀ x₁ x₂ z) Q` is multiaffine in `Fin 4`. -/
theorem isMultiAffine_aeval_topSubstVec {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ z : K) (m : Fin 4) :
    (aeval (topSubstVec x₀ x₁ x₂ z) Q).degreeOf m ≤ 1 := by
  classical
  rw [eq_sum_sqExp_of_multiaffine hMA, map_sum]
  refine (degreeOf_sum_le m _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  rw [map_mul, aeval_C, algebraMap_eq, map_prod]
  simp only [aeval_X]
  refine (degreeOf_C_mul_le _ m _).trans ?_
  have hprod : ∀ T : Finset (Vertex 4),
      (∏ v ∈ T, topSubstVec x₀ x₁ x₂ z v).degreeOf m ≤ if lagW3 m ∈ T then 1 else 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha]
      refine (degreeOf_mul_le m _ _).trans ?_
      by_cases ham : a = lagW3 m
      · subst ham
        have hnot : lagW3 m ∉ T := ha
        have hw3 : Cube.weight (lagW3 m) = 3 := weight_lagW3 m
        have hts : topSubstVec x₀ x₁ x₂ z (lagW3 m) = X m := by
          simp [topSubstVec, hw3, lagW3Idx_lagW3]
        rw [hts, degreeOf_X]
        simp only [↓reduceIte, Finset.mem_insert_self] at ih ⊢
        simp only [hnot, ↓reduceIte] at ih
        omega
      · have hdeg0 : (topSubstVec x₀ x₁ x₂ z a).degreeOf m = 0 := by
          unfold topSubstVec
          split_ifs with h0 h1 h2 h3
          · exact degreeOf_C _ _
          · exact degreeOf_C _ _
          · exact degreeOf_C _ _
          · have hne : lagW3Idx a ≠ m := fun heq ↦ ham ((lagW3_lagW3Idx h3).symm.trans (congrArg lagW3 heq))
            exact degreeOf_X_of_ne hne
          · exact degreeOf_C _ _
        rw [hdeg0, zero_add]
        have hma : lagW3 m ≠ a := Ne.symm ham
        simp only [Finset.mem_insert, hma, false_or]
        exact ih
  refine (hprod S).trans ?_
  split_ifs <;> omega

theorem isMultiAffine_topA {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (m : Fin 4) : (topA P x₀ x₁ x₂).degreeOf m ≤ 1 := by
  refine isMultiAffine_aeval_topSubstVec (fun v ↦ ?_) x₀ x₁ x₂ 0 m
  exact (degreeOf_pderiv_le' top4V v P).trans (hMA v)

theorem isMultiAffine_topB {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (m : Fin 4) : (topB P x₀ x₁ x₂).degreeOf m ≤ 1 :=
  isMultiAffine_aeval_topSubstVec hMA x₀ x₁ x₂ 0 m

/-- If `layerPoly P = 0`, then BOTH `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂` vanish on the diagonal! -/
theorem eval_diag_topA_eq_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hL : layerPoly P = 0) (x₀ x₁ x₂ t : K) :
    eval (fun _ ↦ t) (topA P x₀ x₁ x₂) = 0 := by
  have h1 := eval_topProfile_eq hMA x₀ x₁ x₂ (fun _ ↦ t) 1
  have h0 := eval_topProfile_eq hMA x₀ x₁ x₂ (fun _ ↦ t) 0
  have hL1 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ t) 1) P = 0 := by
    rw [topProfile_diag, ← eval_layerPoly, hL, map_zero]
  have hL0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) P = 0 := by
    rw [topProfile_diag, ← eval_layerPoly, hL, map_zero]
  linear_combination hL1 - hL0 - h1 + h0

theorem eval_diag_topB_eq_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hL : layerPoly P = 0) (x₀ x₁ x₂ t : K) :
    eval (fun _ ↦ t) (topB P x₀ x₁ x₂) = 0 := by
  have h0 := eval_topProfile_eq hMA x₀ x₁ x₂ (fun _ ↦ t) 0
  have hL0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ t) 0) P = 0 := by
    rw [topProfile_diag, ← eval_layerPoly, hL, map_zero]
  linear_combination hL0 - h0

/-- Polynomial-in-`(x₀, x₁, x₂)` version of `topSubstVec` into `MvPolynomial (Fin 3 ⊕ Fin 4) K`. -/
noncomputable def topSubstPolyVec (v : Vertex 4) : MvPolynomial (Fin 3 ⊕ Fin 4) K :=
  if Cube.weight v = 0 then X (Sum.inl 0)
  else if Cube.weight v = 1 then X (Sum.inl 1)
  else if Cube.weight v = 2 then X (Sum.inl 2)
  else if Cube.weight v = 3 then X (Sum.inr (lagW3Idx v))
  else 0

/-- `topAPoly P ∈ K[x₀, x₁, x₂, y₀, y₁, y₂, y₃]`: polynomial family for `topA`. -/
noncomputable def topAPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3 ⊕ Fin 4) K :=
  aeval topSubstPolyVec (pderiv top4V P)

/-- `topBPoly P ∈ K[x₀, x₁, x₂, y₀, y₁, y₂, y₃]`: polynomial family for `topB`. -/
noncomputable def topBPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3 ⊕ Fin 4) K :=
  aeval topSubstPolyVec P

theorem eval_topAPoly (P : MvPolynomial (Vertex 4) K) (x : Fin 3 → K) (y : Fin 4 → K) :
    eval (Sum.elim x y) (topAPoly P) = eval y (topA P (x 0) (x 1) (x 2)) := by
  rw [eval_topA, topAPoly, eval_aeval_eq]
  congr 2; funext v; unfold topSubstPolyVec topProfile; split_ifs <;> simp

theorem eval_topBPoly (P : MvPolynomial (Vertex 4) K) (x : Fin 3 → K) (y : Fin 4 → K) :
    eval (Sum.elim x y) (topBPoly P) = eval y (topB P (x 0) (x 1) (x 2)) := by
  rw [eval_topB, topBPoly, eval_aeval_eq]
  congr 2; funext v; unfold topSubstPolyVec topProfile; split_ifs <;> simp

/-- `diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m` as a polynomial in `(x₀, x₁, x₂, x₃)`. -/
noncomputable def topADiagDerivPoly (P : MvPolynomial (Vertex 4) K) (m : Fin 4) :
    MvPolynomial (Fin 4) K :=
  aeval (fun i : Fin 3 ⊕ Fin 4 ↦ match i with | Sum.inl j => X j.castSucc | Sum.inr _ => X 3)
    (pderiv (Sum.inr m) (topAPoly P))

noncomputable def topBDiagDerivPoly (P : MvPolynomial (Vertex 4) K) (m : Fin 4) :
    MvPolynomial (Fin 4) K :=
  aeval (fun i : Fin 3 ⊕ Fin 4 ↦ match i with | Sum.inl j => X j.castSucc | Sum.inr _ => X 3)
    (pderiv (Sum.inr m) (topBPoly P))

private theorem pderiv_inr_comm (R : MvPolynomial (Fin 3 ⊕ Fin 4) K) (a : Fin 4) (x : Fin 3 → K) :
    aeval (Sum.elim (fun j : Fin 3 ↦ (C (x j) : MvPolynomial (Fin 4) K)) X) (pderiv (Sum.inr a) R) =
      pderiv a (aeval (Sum.elim (fun j : Fin 3 ↦ (C (x j) : MvPolynomial (Fin 4) K)) X) R) := by
  induction R using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, ih]
    cases w with
    | inl j => simp [pderiv_X]
    | inr k =>
      simp only [Sum.elim_inr, pderiv_X]
      by_cases hak : a = k
      · subst hak; simp
      · have hne : (Sum.inr k : Fin 3 ⊕ Fin 4) ≠ Sum.inr a := by simp [Ne.symm hak]
        simp [Pi.single_eq_of_ne (Ne.symm hak), Pi.single_eq_of_ne hne]

private theorem aeval_elim_topSubstPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 3 → K) :
    aeval (Sum.elim (fun j : Fin 3 ↦ (C (x j) : MvPolynomial (Fin 4) K)) X)
      (aeval (topSubstPolyVec (K := K)) Q) =
      aeval (topSubstVec (x 0) (x 1) (x 2) 0) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, ih]
    congr 1
    unfold topSubstPolyVec topSubstVec
    split_ifs <;> simp

private theorem eval_elim_eq (R : MvPolynomial (Fin 3 ⊕ Fin 4) K) (x : Fin 3 → K) (y : Fin 4 → K) :
    eval (Sum.elim x y) R =
      eval y (aeval (Sum.elim (fun j : Fin 3 ↦ (C (x j) : MvPolynomial (Fin 4) K)) X) R) := by
  rw [eval_aeval_eq]
  congr 2; funext u; cases u <;> simp

theorem eval_topADiagDerivPoly (P : MvPolynomial (Vertex 4) K) (m : Fin 4) (x : Fin 4 → K) :
    eval x (topADiagDerivPoly P m) = diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m := by
  unfold topADiagDerivPoly diagTaylor1Vec topA topAPoly
  rw [eval_aeval_eq]
  have hsub : (fun i : Fin 3 ⊕ Fin 4 ↦
      eval x (match i with | Sum.inl j => X j.castSucc | Sum.inr _ => X 3)) =
      Sum.elim ![x 0, x 1, x 2] (fun _ ↦ x 3) := by
    funext i; cases i with
    | inl j => fin_cases j <;> simp
    | inr k => simp
  rw [hsub, eval_elim_eq, pderiv_inr_comm, aeval_elim_topSubstPoly]
  rfl

theorem eval_topBDiagDerivPoly (P : MvPolynomial (Vertex 4) K) (m : Fin 4) (x : Fin 4 → K) :
    eval x (topBDiagDerivPoly P m) = diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2)) m := by
  unfold topBDiagDerivPoly diagTaylor1Vec topB topBPoly
  rw [eval_aeval_eq]
  have hsub : (fun i : Fin 3 ⊕ Fin 4 ↦
      eval x (match i with | Sum.inl j => X j.castSucc | Sum.inr _ => X 3)) =
      Sum.elim ![x 0, x 1, x 2] (fun _ ↦ x 3) := by
    funext i; cases i with
    | inl j => fin_cases j <;> simp
    | inr k => simp
  rw [hsub, eval_elim_eq, pderiv_inr_comm, aeval_elim_topSubstPoly]
  rfl

/-- The `{0, 2}` and `{0, 1}` quadratic coefficients of `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂`
as polynomials in `x : Fin 3 → K`. -/
noncomputable def topAB1CoeffPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  aeval (fun i : Fin 3 ⊕ Fin 4 ↦ match i with | Sum.inl j => X j | Sum.inr _ => 0)
    (pderiv (Sum.inr 0) (pderiv (Sum.inr 2) (topAPoly P)))

noncomputable def topAB2CoeffPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  aeval (fun i : Fin 3 ⊕ Fin 4 ↦ match i with | Sum.inl j => X j | Sum.inr _ => 0)
    (pderiv (Sum.inr 0) (pderiv (Sum.inr 1) (topAPoly P)))

noncomputable def topBB1CoeffPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  aeval (fun i : Fin 3 ⊕ Fin 4 ↦ match i with | Sum.inl j => X j | Sum.inr _ => 0)
    (pderiv (Sum.inr 0) (pderiv (Sum.inr 2) (topBPoly P)))

noncomputable def topBB2CoeffPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  aeval (fun i : Fin 3 ⊕ Fin 4 ↦ match i with | Sum.inl j => X j | Sum.inr _ => 0)
    (pderiv (Sum.inr 0) (pderiv (Sum.inr 1) (topBPoly P)))

private theorem eval_pderiv_0_2_zero {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) :
    eval 0 (pderiv (0 : Fin 4) (pderiv (2 : Fin 4) F)) = F.coeff (sqExp4 {0, 2}) := by
  have ha := eval_pderiv_of_multiaffine (fun m ↦ (degreeOf_pderiv_le' 2 m F).trans (hMA m)) 0 0
  have hb1 := eval_pderiv_of_multiaffine hMA 2 (update (0 : Fin 4 → K) 0 1)
  have hb0 := eval_pderiv_of_multiaffine hMA 2 (update (0 : Fin 4 → K) 0 0)
  have h1 : eval 0 (pderiv (0 : Fin 4) (pderiv (2 : Fin 4) F)) =
      eval ![1, 0, 1, 0] F - eval ![1, 0, 0, 0] F - eval ![0, 0, 1, 0] F + eval ![0, 0, 0, 0] F := by
    have hu1 : update (update (0 : Fin 4 → K) 0 1) 2 1 = ![1, 0, 1, 0] := by
      funext m; fin_cases m <;> rfl
    have hu2 : update (update (0 : Fin 4 → K) 0 1) 2 0 = ![1, 0, 0, 0] := by
      funext m; fin_cases m <;> rfl
    have hu3 : update (update (0 : Fin 4 → K) 0 0) 2 1 = ![0, 0, 1, 0] := by
      funext m; fin_cases m <;> rfl
    have hu4 : update (update (0 : Fin 4 → K) 0 0) 2 0 = ![0, 0, 0, 0] := by
      funext m; fin_cases m <;> rfl
    rw [hu1, hu2] at hb1; rw [hu3, hu4] at hb0
    linear_combination ha + hb1 - hb0
  rw [h1, eval_eq_sum_16 hMA, eval_eq_sum_16 hMA, eval_eq_sum_16 hMA, eval_eq_sum_16 hMA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem eval_pderiv_0_1_zero {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) :
    eval 0 (pderiv (0 : Fin 4) (pderiv (1 : Fin 4) F)) = F.coeff (sqExp4 {0, 1}) := by
  have ha := eval_pderiv_of_multiaffine (fun m ↦ (degreeOf_pderiv_le' 1 m F).trans (hMA m)) 0 0
  have hb1 := eval_pderiv_of_multiaffine hMA 1 (update (0 : Fin 4 → K) 0 1)
  have hb0 := eval_pderiv_of_multiaffine hMA 1 (update (0 : Fin 4 → K) 0 0)
  have h1 : eval 0 (pderiv (0 : Fin 4) (pderiv (1 : Fin 4) F)) =
      eval ![1, 1, 0, 0] F - eval ![1, 0, 0, 0] F - eval ![0, 1, 0, 0] F + eval ![0, 0, 0, 0] F := by
    have hu1 : update (update (0 : Fin 4 → K) 0 1) 1 1 = ![1, 1, 0, 0] := by
      funext m; fin_cases m <;> rfl
    have hu2 : update (update (0 : Fin 4 → K) 0 1) 1 0 = ![1, 0, 0, 0] := by
      funext m; fin_cases m <;> rfl
    have hu3 : update (update (0 : Fin 4 → K) 0 0) 1 1 = ![0, 1, 0, 0] := by
      funext m; fin_cases m <;> rfl
    have hu4 : update (update (0 : Fin 4 → K) 0 0) 1 0 = ![0, 0, 0, 0] := by
      funext m; fin_cases m <;> rfl
    rw [hu1, hu2] at hb1; rw [hu3, hu4] at hb0
    linear_combination ha + hb1 - hb0
  rw [h1, eval_eq_sum_16 hMA, eval_eq_sum_16 hMA, eval_eq_sum_16 hMA, eval_eq_sum_16 hMA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem eval_topAB1CoeffPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (x : Fin 3 → K) :
    eval x (topAB1CoeffPoly P) = (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}) := by
  unfold topAB1CoeffPoly topAPoly topA
  rw [eval_aeval_eq]
  have hsub : (fun i : Fin 3 ⊕ Fin 4 ↦ eval x (match i with | Sum.inl j => X j | Sum.inr _ => 0)) =
      Sum.elim x 0 := by funext i; cases i <;> simp
  rw [hsub, eval_elim_eq, pderiv_inr_comm, pderiv_inr_comm, aeval_elim_topSubstPoly]
  exact eval_pderiv_0_2_zero (isMultiAffine_topA hMA (x 0) (x 1) (x 2))

theorem eval_topAB2CoeffPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (x : Fin 3 → K) :
    eval x (topAB2CoeffPoly P) = (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1}) := by
  unfold topAB2CoeffPoly topAPoly topA
  rw [eval_aeval_eq]
  have hsub : (fun i : Fin 3 ⊕ Fin 4 ↦ eval x (match i with | Sum.inl j => X j | Sum.inr _ => 0)) =
      Sum.elim x 0 := by funext i; cases i <;> simp
  rw [hsub, eval_elim_eq, pderiv_inr_comm, pderiv_inr_comm, aeval_elim_topSubstPoly]
  exact eval_pderiv_0_1_zero (isMultiAffine_topA hMA (x 0) (x 1) (x 2))

theorem eval_topBB1CoeffPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (x : Fin 3 → K) :
    eval x (topBB1CoeffPoly P) = (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}) := by
  unfold topBB1CoeffPoly topBPoly topB
  rw [eval_aeval_eq]
  have hsub : (fun i : Fin 3 ⊕ Fin 4 ↦ eval x (match i with | Sum.inl j => X j | Sum.inr _ => 0)) =
      Sum.elim x 0 := by funext i; cases i <;> simp
  rw [hsub, eval_elim_eq, pderiv_inr_comm, pderiv_inr_comm, aeval_elim_topSubstPoly]
  exact eval_pderiv_0_2_zero (isMultiAffine_topB hMA (x 0) (x 1) (x 2))

theorem eval_topBB2CoeffPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (x : Fin 3 → K) :
    eval x (topBB2CoeffPoly P) = (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1}) := by
  unfold topBB2CoeffPoly topBPoly topB
  rw [eval_aeval_eq]
  have hsub : (fun i : Fin 3 ⊕ Fin 4 ↦ eval x (match i with | Sum.inl j => X j | Sum.inr _ => 0)) =
      Sum.elim x 0 := by funext i; cases i <;> simp
  rw [hsub, eval_elim_eq, pderiv_inr_comm, pderiv_inr_comm, aeval_elim_topSubstPoly]
  exact eval_pderiv_0_1_zero (isMultiAffine_topB hMA (x 0) (x 1) (x 2))

end Weight3Restriction

/-! ## Symmetry and homogeneous-part propagation of `layerPoly P = 0` -/

section LayerSymmetries

variable {K : Type*} [Field K]

/-- Every homogeneous component `homogSqPart k P` of a multiaffine polynomial `P` with
`layerPoly P = 0` also satisfies `layerPoly (homogSqPart k P) = 0`! -/
theorem layerPoly_homogSqPart_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0) (k : ℕ) :
    layerPoly (homogSqPart k P) = 0 := by
  classical
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 5) K)) one_ne_zero fun x _ ↦ ?_
  let q : Polynomial K := ∑ j ∈ Finset.range 17,
    Polynomial.C (eval x (layerPoly (homogSqPart j P))) * Polynomial.X ^ j
  have hq_eval (t : K) : q.eval t = 0 := by
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hsum : eval (fun v ↦ t * x (weightFin5 v)) P = 0 := by
      have hx : eval (fun i ↦ t * x i) (layerPoly P) = 0 := by rw [hL, map_zero]
      rwa [eval_layerPoly] at hx
    rw [← sum_homogSqPart_of_multiaffine hMA] at hsum
    have hcard : Fintype.card (Vertex 4) + 1 = 17 := by decide
    rw [hcard, map_sum] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_homogSqPart_smul, eval_layerPoly, mul_comm]
  have hq0 : q = 0 := by
    by_contra hne
    have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set K) ⊆ (q.roots.toFinset : Set K) := fun t _ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hq_eval t
    exact hinf ((q.roots.toFinset.finite_toSet).subset hsub)
  by_cases hk : k < 17
  · have hc := congrArg (fun p : Polynomial K ↦ p.coeff k) hq0
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hc
    rw [Finset.sum_eq_single k] at hc
    · simpa using hc
    · intro j _ hjk
      simp [Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
  · have hgt : P.totalDegree < k := lt_of_le_of_lt (totalDegree_le_sixteen_of_isMultiAffine hMA) (by omega)
    rw [homogSqPart_eq_zero_of_totalDegree_lt hgt]
    simp [layerPoly]

/-- Corner reversal `complementPoly P` preserves `layerPoly P = 0`. -/
theorem layerPoly_complementPoly_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hL : layerPoly P = 0) : layerPoly (complementPoly P) = 0 := by
  rw [layerPoly_complementPoly, hL, map_zero]

/-- Common inversion `invertPoly P` preserves `layerPoly P = 0` over any infinite field `K`. -/
theorem layerPoly_invertPoly_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0) :
    layerPoly (invertPoly P) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := ∏ i : Fin 5, (X i : MvPolynomial (Fin 5) K))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero i) fun x hx ↦ ?_
  rw [map_prod, Finset.prod_ne_zero_iff] at hx
  have hxne : ∀ i : Fin 5, x i ≠ 0 := fun i ↦ by simpa using hx i (Finset.mem_univ i)
  rw [eval_layerPoly, eval_invertPoly hMA _ (fun v ↦ hxne (weightFin5 v))]
  have hinv : eval (fun v ↦ (x (weightFin5 v))⁻¹) P = 0 := by
    have := congrArg (MvPolynomial.eval (fun i : Fin 5 ↦ (x i)⁻¹)) hL
    simpa [eval_layerPoly] using this
  rw [hinv, mul_zero]

end LayerSymmetries

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
