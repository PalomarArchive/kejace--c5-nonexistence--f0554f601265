/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapConstants

/-! # F3: algebraic closures of coordinate subfields commute with nonempty intersections -/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open scoped Differential

/-- Descent of a monic equation whose coefficients belong to a smaller field. -/
theorem isAlgebraic_of_minpoly_coeff_mem {K F E : Type*}
    [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]
    (H : IntermediateField K F) (x : E) (hx : IsIntegral F x)
    (hcoeff : ∀ n, (minpoly F x).coeff n ∈ H) : IsAlgebraic H x := by
  apply IsIntegral.isAlgebraic
  apply IsIntegral.of_aeval_monic_of_isIntegral_coeff
    ((minpoly.monic hx).map (algebraMap F E))
  · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap F E).injective]
    exact Nat.ne_of_gt (minpoly.natDegree_pos hx)
  · rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
    exact isIntegral_zero
  · intro n
    rw [Polynomial.coeff_map]
    change IsIntegral H (algebraMap H E (⟨(minpoly F x).coeff n, hcoeff n⟩ : H))
    exact isIntegral_algebraMap

section CoordinateIntersection
open MvPolynomial IntegrableSystems.BHCC.Quadric
variable {K σ : Type*} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]
variable {E : Type*} [Field E] [Algebra (RF (K := K) (σ := σ)) E]

/-- F3 in a finite extension of the ambient rational function field. The coordinate
sets may overlap arbitrarily. -/
theorem algebraic_coordinate_intersection_finite [FiniteDimensional (RF (K := K) (σ := σ)) E]
    {ι : Type*} (S : ι → Set σ) (x : E)
    (hx : ∀ i, IsAlgebraic (coordinateField (K := K) (S i)) x) :
    IsAlgebraic (coordinateField (K := K) (⋂ i, S i)) x := by
  have hxF : IsIntegral (RF (K := K) (σ := σ)) x := IsIntegral.of_finite _ x
  apply isAlgebraic_of_minpoly_coeff_mem _ x hxF
  intro n
  apply mem_coordinateField_of_fracDeriv_eq_zero
  intro v hv
  have hex : ∃ i, v ∉ S i := by simpa only [Set.mem_iInter, not_forall] using hv
  obtain ⟨i, hi⟩ := hex
  letI : Algebra ℤ (RF (K := K) (σ := σ)) := Ring.toIntAlgebra _
  letI : Differential (RF (K := K) (σ := σ)) :=
    ⟨(rationalDerivation (K := K) v).restrictScalars ℤ⟩
  letI : Differential E := Differential.differentialFiniteDimensional
    (RF (K := K) (σ := σ)) E
  letI : DifferentialAlgebra (RF (K := K) (σ := σ)) E :=
    Differential.differentialAlgebraFiniteDimensional
  let H := coordinateField (K := K) (S i)
  letI : Differential H := ⟨0⟩
  letI : DifferentialAlgebra H E := by
    constructor
    intro z
    change Differential.deriv (algebraMap (RF (K := K) (σ := σ)) E (z : RF)) =
      algebraMap H E 0
    rw [map_zero, DifferentialAlgebra.deriv_algebraMap]
    change algebraMap (RF (K := K) (σ := σ)) E (fracDeriv v z.val) = 0
    rw [fracDeriv_eq_zero_of_mem_coordinateField (S i) hi z.property, map_zero]
  have hdx : x′ = 0 := deriv_eq_zero_of_algebraic_constants (F := H) (fun _ ↦ rfl) (hx i)
  exact minpoly_coeff_deriv_eq_zero hxF hdx n

/-- **F3**, for arbitrary common extension fields. Algebraicity over each coordinate
field implies algebraicity over the field on the common independent variables.
No joint dominance of the separate coordinate projections is assumed. -/
theorem algebraic_coordinate_intersection {ι : Type*} [Nonempty ι]
    (S : ι → Set σ) (x : E)
    (hx : ∀ i, IsAlgebraic (coordinateField (K := K) (S i)) x) :
    IsAlgebraic (coordinateField (K := K) (⋂ i, S i)) x := by
  classical
  let i : ι := Classical.choice inferInstance
  have hxF : IsIntegral (RF (K := K) (σ := σ)) x :=
    ((hx i).tower_top (RF (K := K) (σ := σ))).isIntegral
  let T := IntermediateField.adjoin (RF (K := K) (σ := σ)) ({x} : Set E)
  let xT : T := ⟨x, IntermediateField.mem_adjoin_simple_self _ _⟩
  letI : FiniteDimensional (RF (K := K) (σ := σ)) T :=
    IntermediateField.adjoin.finiteDimensional hxF
  have hT : IsAlgebraic (coordinateField (K := K) (⋂ i, S i)) xT := by
    apply algebraic_coordinate_intersection_finite S xT
    intro j
    exact (isAlgebraic_algHom_iff
      (T.val.restrictScalars (coordinateField (K := K) (S j))) Subtype.val_injective).mp (hx j)
  exact (isAlgebraic_algHom_iff
    (T.val.restrictScalars (coordinateField (K := K) (⋂ i, S i))) Subtype.val_injective).mpr hT

/-- Relative algebraic-closure intersection, as an equivalence of element membership. -/
theorem algebraic_coordinate_intersection_iff {ι : Type*} [Nonempty ι]
    (S : ι → Set σ) (x : E) :
    IsAlgebraic (coordinateField (K := K) (⋂ i, S i)) x ↔
      ∀ i, IsAlgebraic (coordinateField (K := K) (S i)) x := by
  constructor
  · intro hx i
    have hle : coordinateField (K := K) (⋂ j, S j) ≤ coordinateField (K := K) (S i) := by
      rw [coordinateField_iInter]
      exact iInf_le _ i
    exact hx.ringHom_of_comp_eq (IntermediateField.inclusion hle).toRingHom
      (RingHom.id E) (IntermediateField.inclusion_injective hle) (by ext a; rfl)
  · exact algebraic_coordinate_intersection S x

end CoordinateIntersection
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap.algebraic_coordinate_intersection

#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap.algebraic_coordinate_intersection_iff
