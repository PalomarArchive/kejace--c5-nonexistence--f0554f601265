/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapChart

/-!
# Rational inverse identities for the triangular N12 chart

All four pencils are coefficients of the actual `Q`. The first private coordinate is
solved before the other three. Every cancellation has an explicit nonzero denominator
or determinant hypothesis. These field identities do not assert component preservation.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2
variable {K : Type*} [Field K]

namespace N12Pencil

/-- Forward lower slope. -/
def slope (P : N12Pencil K) (u : K) : K := P.a * u + P.c

/-- The derivative numerator, independent of the private coordinate. -/
def disc (P : N12Pencil K) : K := P.b * P.c - P.a * P.d

/-- The lower-face rational solution. -/
def forward (P : N12Pencil K) (u : K) : K := -(P.b * u + P.d) / P.slope u

/-- Denominator of the genuine single-slot inverse. -/
def inverseDen (P : N12Pencil K) (z : K) : K := P.a * z + P.b

/-- The reverse private solution. -/
def inverse (P : N12Pencil K) (z : K) : K := -(P.c * z + P.d) / P.inverseDen z

/-- Forward denominator identity, including its sign convention. -/
theorem forward_den (P : N12Pencil K) (u : K) (hs : P.slope u ≠ 0) :
    P.inverseDen (P.forward u) * P.slope u = P.disc := by
  dsimp [inverseDen, forward, slope, disc] at *
  field_simp
  ring

/-- No inverse denominator disappears on the regular source chart. -/
theorem forward_den_ne_zero (P : N12Pencil K) (u : K)
    (hs : P.slope u ≠ 0) (hd : P.disc ≠ 0) : P.inverseDen (P.forward u) ≠ 0 := by
  intro hz
  have he := P.forward_den u hs
  rw [hz, zero_mul] at he
  exact hd he.symm

/-- Backward denominator identity. -/
theorem inverse_slope (P : N12Pencil K) (z : K) (hz : P.inverseDen z ≠ 0) :
    P.slope (P.inverse z) * P.inverseDen z = P.disc := by
  dsimp [inverseDen, inverse, slope, disc] at *
  field_simp
  ring

/-- Lower slopes remain nonzero after an inverse solve. -/
theorem inverse_slope_ne_zero (P : N12Pencil K) (z : K)
    (hz : P.inverseDen z ≠ 0) (hd : P.disc ≠ 0) : P.slope (P.inverse z) ≠ 0 := by
  intro hs
  have he := P.inverse_slope z hz
  rw [hs, zero_mul] at he
  exact hd he.symm

/-- Reverse after forward recovers the original private value. -/
theorem inverse_forward (P : N12Pencil K) (u : K)
    (hs : P.slope u ≠ 0) (hd : P.disc ≠ 0) : P.inverse (P.forward u) = u := by
  have hz := P.forward_den_ne_zero u hs hd
  have he : P.forward u * P.slope u = -(P.b * u + P.d) := div_mul_cancel₀ _ hs
  apply (div_eq_iff hz).mpr
  dsimp only [inverseDen, slope] at he ⊢
  linear_combination -he

/-- Forward after reverse recovers the prescribed lag. -/
theorem forward_inverse (P : N12Pencil K) (z : K)
    (hz : P.inverseDen z ≠ 0) (hd : P.disc ≠ 0) : P.forward (P.inverse z) = z := by
  have hs := P.inverse_slope_ne_zero z hz hd
  have he : P.inverse z * P.inverseDen z = -(P.c * z + P.d) := div_mul_cancel₀ _ hz
  apply (div_eq_iff hs).mpr
  dsimp only [inverseDen, slope] at he ⊢
  linear_combination -he

end N12Pencil

/-- The four forward lag values at fixed retained coordinates. -/
def n12Lag (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → K)
    (u : Fin 4 → K) : Fin 4 → K :=
  fun q ↦ (n12Pencil Q w (u 0) q).forward (u q)

/-- The first solve uses only retained data and the first lag. -/
def n12SolveFirst (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → K)
    (z : Fin 4 → K) : K := (n12Pencil Q w 0 0).inverse (z 0)

/-- Triangular reverse substitution: first `y2`, then the other three private values. -/
def n12Inverse (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → K)
    (z : Fin 4 → K) : Fin 4 → K :=
  fun q ↦ if q = 0 then n12SolveFirst Q w z
    else (n12Pencil Q w (n12SolveFirst Q w z) q).inverse (z q)

@[simp] theorem n12_inverse_zero (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → K) (z : Fin 4 → K) :
    n12Inverse Q w z 0 = n12SolveFirst Q w z := by simp [n12Inverse]

/-- The first pencil is independent of the first private value, so this formula is uniform. -/
theorem n12_inverse_apply (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → K) (z : Fin 4 → K) (q : Fin 4) :
    n12Inverse Q w z q =
      (n12Pencil Q w (n12SolveFirst Q w z) q).inverse (z q) := by
  by_cases hq : q = 0
  · subst q
    rfl
  · simp [n12Inverse, hq]

/-- Source regularity: all four lower slopes and private discriminants are nonzero. -/
def N12SourceRegular (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) : Prop :=
  ∀ q, (n12Pencil Q w (u 0) q).slope (u q) ≠ 0 ∧
    (n12Pencil Q w (u 0) q).disc ≠ 0

/-- Target regularity includes the successive inverse denominators and discriminants. -/
def N12TargetRegular (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → K) (z : Fin 4 → K) : Prop :=
  ∀ q, (n12Pencil Q w (n12SolveFirst Q w z) q).inverseDen (z q) ≠ 0 ∧
    (n12Pencil Q w (n12SolveFirst Q w z) q).disc ≠ 0

/-- The first private value is recovered before it is used in the other coefficient pencils. -/
theorem n12_solve_first_lag (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) (hu : N12SourceRegular Q w u) :
    n12SolveFirst Q w (n12Lag Q w u) = u 0 := by
  exact (n12Pencil Q w 0 0).inverse_forward (u 0) (hu 0).1 (hu 0).2

/-- The explicit triangular reverse substitution is a left inverse on the regular source. -/
theorem n12_inverse_lag (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) (hu : N12SourceRegular Q w u) :
    n12Inverse Q w (n12Lag Q w u) = u := by
  funext q
  rw [n12_inverse_apply, n12_solve_first_lag Q w u hu]
  exact (n12Pencil Q w (u 0) q).inverse_forward (u q) (hu q).1 (hu q).2

/-- Forward after the triangular reverse substitution recovers all four lags. -/
theorem n12_lag_inverse (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → K) (z : Fin 4 → K) (hz : N12TargetRegular Q w z) :
    n12Lag Q w (n12Inverse Q w z) = z := by
  funext q
  change (n12Pencil Q w (n12Inverse Q w z 0) q).forward (n12Inverse Q w z q) = z q
  rw [n12_inverse_zero, n12_inverse_apply]
  exact (n12Pencil Q w (n12SolveFirst Q w z) q).forward_inverse (z q) (hz q).1 (hz q).2

/-- Every regular source produces a regular inverse target. -/
theorem n12_target_regular_lag (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) (hu : N12SourceRegular Q w u) :
    N12TargetRegular Q w (n12Lag Q w u) := by
  intro q
  rw [n12_solve_first_lag Q w u hu]
  exact ⟨(n12Pencil Q w (u 0) q).forward_den_ne_zero (u q) (hu q).1 (hu q).2,
    (hu q).2⟩

/-- Every regular inverse target recovers regular lower slopes and discriminants. -/
theorem n12_source_regular_inverse (Q : MvPolynomial (Vertex 4) K)
    (w : (Fin 11 ⊕ Fin 11) → K) (z : Fin 4 → K) (hz : N12TargetRegular Q w z) :
    N12SourceRegular Q w (n12Inverse Q w z) := by
  intro q
  rw [n12_inverse_zero]
  constructor
  · rw [n12_inverse_apply]
    exact (n12Pencil Q w (n12SolveFirst Q w z) q).inverse_slope_ne_zero
      (z q) (hz q).1 (hz q).2
  · exact (hz q).2

/-- Equivalence of the regular private and lag coordinates for every retained tuple.
This asserts the explicit field-valued inverse identities, without a component claim. -/
def n12PrivateEquiv (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 11) → K) :
    {u : Fin 4 → K // N12SourceRegular Q w u} ≃
      {z : Fin 4 → K // N12TargetRegular Q w z} where
  toFun u := ⟨n12Lag Q w u.val, n12_target_regular_lag Q w u.val u.property⟩
  invFun z := ⟨n12Inverse Q w z.val, n12_source_regular_inverse Q w z.val z.property⟩
  left_inv u := Subtype.ext (n12_inverse_lag Q w u.val u.property)
  right_inv z := Subtype.ext (n12_lag_inverse Q w z.val z.property)

/-- The chart retains all 22 direct/fibre values while replacing the four private values. -/
def n12FieldChartEquiv (Q : MvPolynomial (Vertex 4) K) :
    (Σ w : (Fin 11 ⊕ Fin 11) → K, {u : Fin 4 → K // N12SourceRegular Q w u}) ≃
      (Σ w : (Fin 11 ⊕ Fin 11) → K, {z : Fin 4 → K // N12TargetRegular Q w z}) :=
  Equiv.sigmaCongrRight (n12PrivateEquiv Q)

variable [Infinite K]

/-- The forward map is the actual lower-face rational rule, with no surrogate coefficients. -/
theorem n12_lag_eq_lower {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) (q : Fin 4) :
    n12Lag Q w u q =
      -eval (n12Lower (n12Fill w u) (n12Companion q)) (killVarBT top4V Q) /
        eval (n12Lower (n12Fill w u) (n12Companion q)) (pderiv top4V Q) := by
  rw [n12_lower_constant hMA, n12_lower_slope hMA]
  rfl

/-- The source domain is exactly the nonvanishing locus of the actual four slopes
and private discriminants. The omitted face-one lower denominator may be inverted separately. -/
theorem n12_source_regular_iff {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 11) → K) (u : Fin 4 → K) :
    N12SourceRegular Q w u ↔ ∀ q,
      eval (n12Lower (n12Fill w u) (n12Companion q)) (pderiv top4V Q) ≠ 0 ∧
      eval (n12Lower (n12Fill w u) (n12Companion q))
        (UnitLinks.privateDisc Q (n12PrivateSlot q) top4V) ≠ 0 := by
  simp only [N12SourceRegular, n12_lower_slope hMA, n12_lower_discriminant hMA,
    N12Pencil.slope, N12Pencil.disc]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
