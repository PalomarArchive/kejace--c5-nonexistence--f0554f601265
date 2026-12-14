module

public import IntegrableSystems.Algebra.FormalCoefficientComparison
public import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The next polynomial jet is affine in its new input coefficients

Truncating below order N isolates the known forcing. The missing order-N
coefficient then enters through the actual background differential. This is the
finite-variable form needed by consistency jet computations, without factorials.
-/

@[expose] public section

namespace IntegrableSystems.PolynomialJetTower

open MvPolynomial

variable {K σ : Type*} [Field K]

/-- Retain precisely the coefficients of orders strictly below N. -/
noncomputable def jetPrefix (N : ℕ) (x : σ → PowerSeries K) : σ → PowerSeries K :=
  fun i ↦ (PowerSeries.trunc N (x i) : PowerSeries K)

/-- The retained input coefficients are unchanged. -/
theorem coeff_prefix (N k : ℕ) (x : σ → PowerSeries K) (i : σ) :
    PowerSeries.coeff k (jetPrefix N x i) =
      if k < N then PowerSeries.coeff k (x i) else 0 := by
  simp only [jetPrefix, Polynomial.coeff_coe, PowerSeries.coeff_trunc]

/-- Positive truncation retains the background. -/
theorem constant_prefix {N : ℕ} (hN : 0 < N) (x : σ → PowerSeries K) :
    PowerSeries.constantCoeff ∘ jetPrefix N x = PowerSeries.constantCoeff ∘ x := by
  funext i
  simpa only [Function.comp_apply, PowerSeries.coeff_zero_eq_constantCoeff,
    ite_eq_left hN] using coeff_prefix N 0 x i

variable [Fintype σ]

/-- Exact affine dependence of the order-N residual on the new input coefficients.
The first summand depends only on orders strictly below N. -/
theorem coeff_eval_eq_prefix_add (p : MvPolynomial σ K) (N : ℕ) (hN : 0 < N)
    (x : σ → PowerSeries K) :
    PowerSeries.coeff N (eval₂ PowerSeries.C x p) =
      PowerSeries.coeff N (eval₂ PowerSeries.C (jetPrefix N x) p) +
        ∑ i, eval (PowerSeries.constantCoeff ∘ x) (pderiv i p) *
          PowerSeries.coeff N (x i) := by
  have h := FormalCoefficientComparison.coeff_eval_sub_finite p N hN x (jetPrefix N x)
    (fun i k hk ↦ by rw [coeff_prefix, ite_eq_left hk])
  simp only [constant_prefix hN, coeff_prefix, lt_self_iff_false, ite_false, sub_zero] at h
  linear_combination h

/-- Polynomial evaluation preserves agreement through a fixed positive coefficient. -/
theorem coeff_eval_eq_of_coeff_eq (p : MvPolynomial σ K) (N : ℕ) (hN : 0 < N)
    (x y : σ → PowerSeries K)
    (h : ∀ i k, k ≤ N → PowerSeries.coeff k (x i) = PowerSeries.coeff k (y i)) :
    PowerSeries.coeff N (eval₂ PowerSeries.C x p) =
      PowerSeries.coeff N (eval₂ PowerSeries.C y p) := by
  have he := FormalCoefficientComparison.coeff_eval_sub_finite p N hN x y
    (fun i k hk ↦ h i k (Nat.le_of_lt hk))
  simpa only [h _ N le_rfl, sub_self, mul_zero, Finset.sum_const_zero,
    sub_eq_zero] using he

end IntegrableSystems.PolynomialJetTower
