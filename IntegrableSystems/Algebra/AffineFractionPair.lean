module

public import IntegrableSystems.Algebra.PolynomialFractionClearing

/-!
# Polynomial pairs for an affine rational corner

Clear polynomial evaluations on input pairs before dividing the numerator by
the solving pivot. The new pair denominator is a unit exactly when the
original pivot is a unit; input denominators are retained explicitly.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.PolynomialFractionClearing

open MvPolynomial

variable {I R B T : Type*} [Fintype I] [CommRing R] [CommRing B] [CommRing T]

/-- The polynomial pair representing a numerator divided by its original affine pivot. -/
def cornerPair (d n : MvPolynomial I R) (f : R →+* B) (num den : I → B) : B × B :=
  ((evaluatedPair n f num den).1 * (evaluatedPair d f num den).2,
    (evaluatedPair n f num den).2 * (evaluatedPair d f num den).1)

/-- On the input unit chart, the new pair denominator is a unit exactly when the pivot is. -/
theorem cornerPair_den_unit_iff (d n : MvPolynomial I R) (f : R →+* B) (g : B →+* T)
    (num den : I → B) (val : I → T) (h : ∀ i, IsUnit (g (den i)))
    (hv : ∀ i, g (num i) = g (den i) * val i) :
    IsUnit (g (cornerPair d n f num den).2) ↔ IsUnit (eval₂ (g.comp f) val d) := by
  have hn := evaluatedPair_spec n f g num den val h hv
  have hd := evaluatedPair_spec d f g num den val h hv
  simp only [cornerPair, map_mul, hd.2, IsUnit.mul_iff, hn.1, hd.1, true_and]

/-- Clearing the corner introduces no new equation on the original input unit chart. -/
theorem cornerPair_equation_iff (d n : MvPolynomial I R) (f : R →+* B) (g : B →+* T)
    (num den : I → B) (val : I → T) (h : ∀ i, IsUnit (g (den i)))
    (hv : ∀ i, g (num i) = g (den i) * val i) (z : T) :
    g (cornerPair d n f num den).1 = g (cornerPair d n f num den).2 * z ↔
      eval₂ (g.comp f) val d * z = eval₂ (g.comp f) val n := by
  have hn := evaluatedPair_spec n f g num den val h hv
  have hd := evaluatedPair_spec d f g num den val h hv
  have he :
      (g (cornerPair d n f num den).1 = g (cornerPair d n f num den).2 * z) ↔
        (g (evaluatedPair n f num den).2 * g (evaluatedPair d f num den).2) *
          eval₂ (g.comp f) val n =
        (g (evaluatedPair n f num den).2 * g (evaluatedPair d f num den).2) *
          (eval₂ (g.comp f) val d * z) := by
    simp only [cornerPair, map_mul, hn.2, hd.2, mul_assoc, mul_left_comm, mul_comm]
  rw [he]
  exact ⟨fun hz ↦ ((hn.1.mul hd.1).mul_left_cancel hz).symm,
    fun hz ↦ congrArg _ hz.symm⟩

end IntegrableSystems.PolynomialFractionClearing
