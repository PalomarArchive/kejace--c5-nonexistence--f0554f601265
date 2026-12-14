module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.DualNumber
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic

/-!
# First-order product identities (Track T5f/T5h)

Dual-number products separate a background identity from its linear first-order equation.
This gives the local flatness/cocycle criterion, including matrix-valued connections, without
assuming commutativity of the coefficient ring. Unit denominators are detected on the background.

This is an algebraic first-order theorem, not a claim that consistency over a field alone
passes to the dual numbers. The scalar equation `y² = 0` witnesses that such an implication
needs additional hypotheses. The potential and equivariance bridges remain separate.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.DualNumberConsistency

open TrivSqZeroExt

variable {A : Type*}

/-- The first jet with background `a` and variation `da`. -/
def jet (a da : A) : DualNumber A := (a, da)

/-- The exact first-order criterion for a square product relation, in a noncommutative semiring. -/
theorem product_eq_iff [Semiring A] (a da b db c dc d dd : A) :
    jet a da * jet b db = jet c dc * jet d dd ↔
      a * b = c * d ∧ a * db + da * b = c * dd + dc * d := by
  change (a * b, a * db + da * b) = (c * d, c * dd + dc * d) ↔ _
  exact Prod.ext_iff

/-- Flatness on any indexed collection of squares separates into background and cocycle equations. -/
theorem flat_squares_iff [Semiring A] {ι : Type*} (a da b db c dc d dd : ι → A) :
    (∀ s, jet (a s) (da s) * jet (b s) (db s) =
      jet (c s) (dc s) * jet (d s) (dd s)) ↔
      (∀ s, a s * b s = c s * d s) ∧
        (∀ s, a s * db s + da s * b s = c s * dd s + dc s * d s) := by
  simp only [product_eq_iff, forall_and]

/-- The unit condition for a rational first-order chart is exactly its background unit condition. -/
theorem jet_isUnit_iff [Ring A] (a da : A) : IsUnit (jet a da) ↔ IsUnit a :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst

/-- Every pure first-order variation has square zero. -/
theorem variation_square [Semiring A] (da : A) : jet 0 da * jet 0 da = 0 :=
  TrivSqZeroExt.inr_mul_inr A da da

/-- A field has a unique square-zero element. -/
theorem field_square_unique {K : Type*} [Field K] : ∃! x : K, x * x = 0 := by
  simp

/-- Unique scalar roots over a field do not suffice for uniqueness over its dual numbers. -/
theorem dual_square_not_unique [Semiring A] [Nontrivial A] :
    ¬ ∃! x : DualNumber A, x * x = 0 :=
  fun h ↦ zero_ne_one (congrArg TrivSqZeroExt.snd
    (h.unique (variation_square 0) (variation_square 1)))

/-- The coefficient of the first-order term in a four-factor product. -/
def variation4 [Semiring A] (a da b db c dc d dd : A) : A :=
  a * b * c * dd + (a * b * dc + (a * db + da * b) * c) * d

/-- A four-factor identity over dual numbers is equivalent to its background and linear equations. -/
theorem four_product_eq_iff [Semiring A]
    (a da b db c dc d dd u du v dv w dw r dr : A) :
    jet a da * jet b db * jet c dc * jet d dd =
      jet u du * jet v dv * jet w dw * jet r dr ↔
    a * b * c * d = u * v * w * r ∧
      variation4 a da b db c dc d dd = variation4 u du v dv w dw r dr :=
  Prod.ext_iff

/-- The first-order equation of a polynomial at a stated background. -/
noncomputable def LinearizedRelation {K : Type*} [CommRing K] {n : ℕ}
    (P : MvPolynomial (Fin n) K) (background variation : Fin n → K) : Prop :=
  ∑ i, MvPolynomial.eval background (MvPolynomial.pderiv i P) * variation i = 0

/-- T5h remaining potential-ladder obligation for an explicit finite system and initial-index set.
For a cube application the equations must be the embedded face polynomials, with the stated
background and all solving pivots checked separately. This definition asserts no implication
from field-level consistency and supplies no certificate of tangent completion. -/
def PotentialTangentCompletionObligation {K : Type*} [CommRing K] {n m : ℕ}
    (faces : Fin m → MvPolynomial (Fin n) K) (initial : Set (Fin n))
    (background : Fin n → K) : Prop :=
  ∀ prescribed : Fin n → K, ∃! variation : Fin n → K,
    (∀ i ∈ initial, variation i = prescribed i) ∧
      ∀ j, LinearizedRelation (faces j) background variation

end IntegrableSystems.Simplex.TrackT.DualNumberConsistency
