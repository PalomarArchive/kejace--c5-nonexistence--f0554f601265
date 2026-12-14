module

public import IntegrableSystems.Simplex.TrackT.TangentCompletionJacobian
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Exact polynomial correction at every formal order

An order-`N` correction preserves every lower coefficient and changes coefficient `N`
by the actual Jacobian at the constant background, provided `N ≥ 1`. The proof uses
an exact first-order Taylor identity with a square-divisible remainder, over arbitrary
commutative rings. No factorial or characteristic hypothesis is needed.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.AllOrderPolynomialExpansion

open MvPolynomial

variable {K A : Type*} [CommRing K] [CommRing A] {n m : ℕ}

private def evalDifferential (φ : K →+* A) (x : Fin n → A)
    (p : MvPolynomial (Fin n) K) (w : Fin n → A) : A :=
  ∑ i, eval₂ φ x (pderiv i p) * w i

private theorem evalDifferential_add (φ : K →+* A) (x w : Fin n → A)
    (p q : MvPolynomial (Fin n) K) :
    evalDifferential φ x (p + q) w = evalDifferential φ x p w + evalDifferential φ x q w := by
  simp [evalDifferential, add_mul, Finset.sum_add_distrib]

private theorem evalDifferential_mul_X (φ : K →+* A) (x w : Fin n → A)
    (p : MvPolynomial (Fin n) K) (i : Fin n) :
    evalDifferential φ x (p * X i) w = evalDifferential φ x p w * x i + eval₂ φ x p * w i := by
  simp only [evalDifferential, pderiv_mul, eval₂_add, eval₂_mul, eval₂_X,
    add_mul, Finset.sum_add_distrib]
  simp [pderiv_X, Pi.single_apply, apply_ite, Finset.mul_sum, mul_comm, mul_left_comm]

/-- The exact first-order Taylor identity has a remainder divisible by the square of
the increment parameter, in any commutative target ring. -/
theorem exists_taylor_remainder (φ : K →+* A) (p : MvPolynomial (Fin n) K)
    (x w : Fin n → A) (t : A) :
    ∃ r : A, eval₂ φ (fun i ↦ x i + t * w i) p = eval₂ φ x p +
      t * (∑ i, eval₂ φ x (pderiv i p) * w i) + t ^ 2 * r := by
  change ∃ r : A, eval₂ φ (fun i ↦ x i + t * w i) p =
    eval₂ φ x p + t * evalDifferential φ x p w + t ^ 2 * r
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [evalDifferential]⟩
  | add p q hp hq =>
    obtain ⟨rp, hp⟩ := hp
    obtain ⟨rq, hq⟩ := hq
    refine ⟨rp + rq, ?_⟩
    rw [eval₂_add, hp, hq, eval₂_add, evalDifferential_add]
    ring
  | mul_X p i hp =>
    obtain ⟨r, hr⟩ := hp
    refine ⟨r * x i + evalDifferential φ x p w * w i + t * r * w i, ?_⟩
    rw [eval₂_mul, eval₂_X, hr, eval₂_mul, eval₂_X, evalDifferential_mul_X]
    ring

/-- Add a coefficient correction at exactly order `N` to each actual series coordinate. -/
def raiseOrder (N : ℕ) (x : Fin n → PowerSeries K) (w : Fin n → K) : Fin n → PowerSeries K :=
  fun i ↦ x i + PowerSeries.X ^ N * PowerSeries.C (w i)

/-- The correction changes only the specified input coefficient. -/
theorem coeff_raiseOrder (N k : ℕ) (x : Fin n → PowerSeries K) (w : Fin n → K) (i : Fin n) :
    PowerSeries.coeff k (raiseOrder N x w i) =
      PowerSeries.coeff k (x i) + if k = N then w i else 0 := by
  simp [raiseOrder, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow, ite_mul]

/-- Positive-order corrections retain the actual constant background. -/
theorem background_raiseOrder (N : ℕ) (hN : 0 < N)
    (x : Fin n → PowerSeries K) (w : Fin n → K) :
    PowerSeries.constantCoeff ∘ raiseOrder N x w = PowerSeries.constantCoeff ∘ x := by
  funext i
  simpa only [Function.comp_apply, PowerSeries.coeff_zero_eq_constantCoeff,
    ite_eq_right (Ne.symm (Nat.ne_of_gt hN)), add_zero] using coeff_raiseOrder N 0 x w i

private theorem constantCoeff_eval (p : MvPolynomial (Fin n) K) (x : Fin n → PowerSeries K) :
    PowerSeries.constantCoeff (eval₂ PowerSeries.C x p) =
      eval (PowerSeries.constantCoeff ∘ x) p := by
  rw [eval₂_comp_left, PowerSeries.constantCoeff_comp_C, eval₂_id]

/-- Every original face coefficient below the correction order is unchanged. -/
theorem coeff_eval_raiseOrder_below (p : MvPolynomial (Fin n) K) (N k : ℕ) (hk : k < N)
    (x : Fin n → PowerSeries K) (w : Fin n → K) :
    PowerSeries.coeff k (eval₂ PowerSeries.C (raiseOrder N x w) p) =
      PowerSeries.coeff k (eval₂ PowerSeries.C x p) := by
  obtain ⟨r, hr⟩ := exists_taylor_remainder PowerSeries.C p x (PowerSeries.C ∘ w) (PowerSeries.X ^ N)
  change eval₂ PowerSeries.C (raiseOrder N x w) p = _ at hr
  rw [hr, map_add, map_add, ← pow_mul]
  have h1 : ¬ N ≤ k := by omega
  have h2 : ¬ N * 2 ≤ k := by omega
  simp only [PowerSeries.coeff_X_pow_mul', ite_eq_right h1, ite_eq_right h2, add_zero]

/-- The order-`N` coefficient changes by the true background Jacobian applied to the
new coefficient, at every positive order and in every characteristic. -/
theorem coeff_eval_raiseOrder (p : MvPolynomial (Fin n) K) (N : ℕ) (hN : 0 < N)
    (x : Fin n → PowerSeries K) (w : Fin n → K) :
    PowerSeries.coeff N (eval₂ PowerSeries.C (raiseOrder N x w) p) =
      PowerSeries.coeff N (eval₂ PowerSeries.C x p) +
        ∑ i, eval (PowerSeries.constantCoeff ∘ x) (pderiv i p) * w i := by
  obtain ⟨r, hr⟩ := exists_taylor_remainder PowerSeries.C p x (PowerSeries.C ∘ w) (PowerSeries.X ^ N)
  change eval₂ PowerSeries.C (raiseOrder N x w) p = _ at hr
  rw [hr, map_add, map_add, ← pow_mul]
  have h2 : ¬ N * 2 ≤ N := by omega
  simp only [PowerSeries.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self,
    ite_eq_right h2, add_zero, PowerSeries.coeff_zero_eq_constantCoeff, map_sum, map_mul,
    constantCoeff_eval, Function.comp_apply, PowerSeries.constantCoeff_C]

/-- The actual original face equations vanish through the stated finite formal order. -/
def SolvesThrough (N : ℕ) (faces : Fin m → MvPolynomial (Fin n) K)
    (x : Fin n → PowerSeries K) : Prop :=
  ∀ j k, k ≤ N → PowerSeries.coeff k (eval₂ PowerSeries.C x (faces j)) = 0

/-- The known forcing at the next order is the actual coefficient of the original faces. -/
def orderSource (N : ℕ) (faces : Fin m → MvPolynomial (Fin n) K)
    (x : Fin n → PowerSeries K) : Fin m → K :=
  fun j ↦ PowerSeries.coeff N (eval₂ PowerSeries.C x (faces j))

/-- Exact all-order extension equations: all lower original equations are retained,
and the next equation is the actual coefficient plus its background differential. -/
theorem solvesThrough_raiseOrder_iff (N : ℕ) (hN : 0 < N)
    (faces : Fin m → MvPolynomial (Fin n) K) (x : Fin n → PowerSeries K)
    (w : Fin n → K) :
    SolvesThrough N faces (raiseOrder N x w) ↔
      SolvesThrough (N - 1) faces x ∧
        ∀ j, orderSource N faces x j +
          ∑ i, eval (PowerSeries.constantCoeff ∘ x) (pderiv i (faces j)) * w i = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun j ↦ ?_⟩
    · intro j k hk
      rw [← coeff_eval_raiseOrder_below (faces j) N k (by omega) x w]
      exact h j k (by omega)
    · exact (coeff_eval_raiseOrder (faces j) N hN x w).symm.trans (h j N le_rfl)
  · rintro ⟨hl, hn⟩ j k hk
    by_cases he : k = N
    · subst k
      exact (coeff_eval_raiseOrder (faces j) N hN x w).trans (hn j)
    · rw [coeff_eval_raiseOrder_below (faces j) N k (by omega) x w]
      exact hl j k (by omega)

end IntegrableSystems.Simplex.TrackT.AllOrderPolynomialExpansion
