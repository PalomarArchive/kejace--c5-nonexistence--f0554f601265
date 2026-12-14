module

public import IntegrableSystems.Simplex.TrackT.PolynomialDifferentialTetrahedron
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Group.Commute.Units

/-!
# Rational expressions with guards that retain every inverse

The numerator and denominator record a cleared fraction, while a separate guard records
all original inverse operations, including denominators removed by cancellation. Evaluation
uses the inverse of units in a commutative ring, so it applies to dual numbers without any
field structure on them.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.RationalExpression

open MvPolynomial

/-- Finite rational syntax with polynomial atoms. -/
inductive Expr (σ K : Type*) [CommRing K] where
  | poly : MvPolynomial σ K → Expr σ K
  | add : Expr σ K → Expr σ K → Expr σ K
  | mul : Expr σ K → Expr σ K → Expr σ K
  | inv : Expr σ K → Expr σ K

namespace Expr

variable {σ K A : Type*} [CommRing K] [CommRing A]

private theorem unit_mul (a b : A) : IsUnit (a * b) ↔ IsUnit a ∧ IsUnit b :=
  (Commute.all a b).isUnit_mul_iff

/-- Evaluation in a commutative ring uses the canonical inverse of units. -/
def eval (φ : K →+* A) (x : σ → A) : Expr σ K → A
  | .poly p => eval₂ φ x p
  | .add e f => eval φ x e + eval φ x f
  | .mul e f => eval φ x e * eval φ x f
  | .inv e => Ring.inverse (eval φ x e)

/-- Every inverse in the expression must be applied to a unit. -/
def Regular (φ : K →+* A) (x : σ → A) : Expr σ K → Prop
  | .poly _ => True
  | .add e f => Regular φ x e ∧ Regular φ x f
  | .mul e f => Regular φ x e ∧ Regular φ x f
  | .inv e => Regular φ x e ∧ IsUnit (eval φ x e)

mutual
  /-- Numerator obtained by formal fraction arithmetic. -/
  def num : Expr σ K → MvPolynomial σ K
    | .poly p => p
    | .add e f => num e * den f + num f * den e
    | .mul e f => num e * num f
    | .inv e => den e

  /-- Denominator obtained by formal fraction arithmetic. -/
  def den : Expr σ K → MvPolynomial σ K
    | .poly _ => 1
    | .add e f => den e * den f
    | .mul e f => den e * den f
    | .inv e => num e
end

/-- The guard retains all original inverse conditions, even after fraction cancellation. -/
def guard : Expr σ K → MvPolynomial σ K
  | .poly _ => 1
  | .add e f => guard e * guard f
  | .mul e f => guard e * guard f
  | .inv e => guard e * num e

/-- On the original expression domain, the cleared denominator is a unit and multiplication
by it gives the numerator. This certificate is valid in rings with zero divisors. -/
theorem fraction_spec (φ : K →+* A) (x : σ → A) (e : Expr σ K)
    (h : Regular φ x e) :
    IsUnit (eval₂ φ x (den e)) ∧ eval φ x e * eval₂ φ x (den e) = eval₂ φ x (num e) := by
  induction e with
  | poly p => simp [eval, den, num]
  | add e f ihe ihf =>
      obtain ⟨hde, he⟩ := ihe h.1
      obtain ⟨hdf, hf⟩ := ihf h.2
      refine ⟨by simpa [den] using hde.mul hdf, ?_⟩
      simp only [eval, den, num, eval₂_add, eval₂_mul]
      calc
        (eval φ x e + eval φ x f) * (eval₂ φ x (den e) * eval₂ φ x (den f)) =
            (eval φ x e * eval₂ φ x (den e)) * eval₂ φ x (den f) +
              (eval φ x f * eval₂ φ x (den f)) * eval₂ φ x (den e) := by ring
        _ = _ := by rw [he, hf]
  | mul e f ihe ihf =>
      obtain ⟨hde, he⟩ := ihe h.1
      obtain ⟨hdf, hf⟩ := ihf h.2
      refine ⟨by simpa [den] using hde.mul hdf, ?_⟩
      simp only [eval, den, num, eval₂_mul]
      calc
        eval φ x e * eval φ x f * (eval₂ φ x (den e) * eval₂ φ x (den f)) =
            (eval φ x e * eval₂ φ x (den e)) * (eval φ x f * eval₂ φ x (den f)) := by ring
        _ = _ := by rw [he, hf]
  | inv e ih =>
      obtain ⟨hd, he⟩ := ih h.1
      constructor
      · change IsUnit (eval₂ φ x (num e))
        rw [← he]
        exact h.2.mul hd
      · change Ring.inverse (eval φ x e) * eval₂ φ x (num e) = eval₂ φ x (den e)
        rw [← he, Ring.inverse_mul_cancel_left _ _ h.2]

/-- The separate guard exactly describes the original expression domain. -/
theorem regular_iff_guard_isUnit (φ : K →+* A) (x : σ → A) (e : Expr σ K) :
    Regular φ x e ↔ IsUnit (eval₂ φ x (guard e)) := by
  induction e with
  | poly p => simp [Regular, guard]
  | add e f ihe ihf => simp [Regular, guard, ihe, ihf]
  | mul e f ihe ihf => simp [Regular, guard, ihe, ihf]
  | inv e ih =>
      simp only [Regular, guard, eval₂_mul, unit_mul, ← ih]
      constructor
      · rintro ⟨hr, hu⟩
        refine ⟨hr, ?_⟩
        rw [← (fraction_spec φ x e hr).2]
        exact hu.mul (fraction_spec φ x e hr).1
      · rintro ⟨hr, hu⟩
        refine ⟨hr, ?_⟩
        rw [← (fraction_spec φ x e hr).2, unit_mul] at hu
        exact hu.1

/-- A double inverse may cancel in its fraction while its original guard remains. -/
theorem double_inverse_guard (p : MvPolynomial σ K) :
    num (.inv (.inv (.poly p))) = p ∧ den (.inv (.inv (.poly p))) = 1 ∧
      guard (.inv (.inv (.poly p))) = p := by
  simp [num, den, guard]

/-- The cross-multiplied polynomial for two formally cleared expressions. -/
def cross (e f : Expr σ K) : MvPolynomial σ K := num e * den f - num f * den e

/-- Equality of two regular evaluations is exactly their cleared cross identity, even in
a commutative ring with zero divisors. Only unit denominators are canceled. -/
theorem eval_eq_iff_cross_eq_zero (φ : K →+* A) (x : σ → A) (e f : Expr σ K)
    (he : Regular φ x e) (hf : Regular φ x f) :
    eval φ x e = eval φ x f ↔ eval₂ φ x (cross e f) = 0 := by
  obtain ⟨hde, hne⟩ := fraction_spec φ x e he
  obtain ⟨hdf, hnf⟩ := fraction_spec φ x f hf
  simp only [cross, eval₂_sub, eval₂_mul, ← hne, ← hnf]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply (hde.mul hdf).mul_right_cancel
    calc
      eval φ x e * (eval₂ φ x (den e) * eval₂ φ x (den f)) =
          eval φ x e * eval₂ φ x (den e) * eval₂ φ x (den f) := by ring
      _ = eval φ x f * eval₂ φ x (den f) * eval₂ φ x (den e) := sub_eq_zero.mp h
      _ = eval φ x f * (eval₂ φ x (den e) * eval₂ φ x (den f)) := by ring

end Expr

section InfiniteField

variable {σ K A : Type*} [Field K] [Infinite K] [CommRing A]

/-- A polynomial vanishing on a nonempty principal open set over an infinite field is zero.
The proof clears the guard and uses polynomial extensionality, without a topology. -/
theorem polynomial_eq_zero_of_principal_open (D p : MvPolynomial σ K) (hD : D ≠ 0)
    (hp : ∀ x : σ → K, MvPolynomial.eval x D ≠ 0 → MvPolynomial.eval x p = 0) : p = 0 := by
  have hDp : D * p = 0 := by
    apply MvPolynomial.funext
    intro x
    by_cases hd : MvPolynomial.eval x D = 0
    · simp [hd]
    · simp [hp x hd]
  exact (mul_eq_zero.mp hDp).resolve_left hD

/-- An equality of scalar rational expressions on a nonempty polynomial chart transports
to any commutative ring wherever the original expression denominators are units. The
cleared polynomial identity is proved here, not assumed. -/
theorem eval_eq_of_scalar_identity (D : MvPolynomial σ K) (hD : D ≠ 0)
    (e f : Expr σ K)
    (hreg : ∀ x : σ → K, MvPolynomial.eval x D ≠ 0 →
      Expr.Regular (RingHom.id K) x e ∧ Expr.Regular (RingHom.id K) x f)
    (heq : ∀ x : σ → K, MvPolynomial.eval x D ≠ 0 →
      Expr.eval (RingHom.id K) x e = Expr.eval (RingHom.id K) x f)
    (φ : K →+* A) (x : σ → A) (he : Expr.Regular φ x e) (hf : Expr.Regular φ x f) :
    Expr.eval φ x e = Expr.eval φ x f := by
  have hc : Expr.cross e f = 0 := by
    apply polynomial_eq_zero_of_principal_open D _ hD
    intro y hy
    exact (Expr.eval_eq_iff_cross_eq_zero (RingHom.id K) y e f
      (hreg y hy).1 (hreg y hy).2).mp (heq y hy)
  apply (Expr.eval_eq_iff_cross_eq_zero φ x e f he hf).mpr
  rw [hc, eval₂_zero]

end InfiniteField

end IntegrableSystems.Simplex.TrackT.RationalExpression
