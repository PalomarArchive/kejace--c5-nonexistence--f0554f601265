module

public import IntegrableSystems.BHCC.AdmissibleGeneric
public import IntegrableSystems.BHCC.FiniteCoefficients
public import IntegrableSystems.BHCC.Consistent5Cross

/-!
# Autonomous scalar BHCC in finite coefficient coordinates

An exact normal form for the original predicate. The general E1 clause is retained explicitly;
this file is not yet a complete finite field-language encoding or a decision procedure.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial FiniteCoefficients

variable {K : Type*} [Field K]

/-- Coordinatewise polynomial multiaffinity implies the functional interpolation identity
used by the existing five-cube consistency certificates. -/
theorem multiAffine4_polyFn {P : MvPolynomial (Vertex 4) K}
    (hma : ∀ v, P.degreeOf v ≤ 1) : MultiAffine4 (polyFn P) := by
  intro f v y
  change eval (Function.update f v y) P = eval (Function.update f v 0) P +
    y * (eval (Function.update f v 1) P - eval (Function.update f v 0) P)
  rw [eval_update_of_degreeOf_le_one (hma v) f y,
    eval_update_of_degreeOf_le_one (hma v) f 1]
  ring

/-- Canonical E3 written directly using derivative evaluations, with no admissibility witness
or proof argument. It retains exactly the original transported-domain linearization test. -/
def CanonicalE3 (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ γ b c₀ ℓ, ¬ LinearOn (polyFn P) γ b c₀ ℓ
    {f | LocalPoleFree γ b f ∧ ∀ v, eval (pull γ b f) (pderiv v P) ≠ 0}

/-- The direct derivative test equals E3-core for the canonical admissible data. -/
theorem canonicalE3_iff {P : MvPolynomial (Vertex 4) K} (hma : ∀ v, P.degreeOf v ≤ 1)
    (hall : ∀ v, v ∈ P.vars) :
    CanonicalE3 P ↔ E3Core (polyFn P) (admissibleData_of_multiaffine hma hall) := Iff.rfl

/-- A five-cube consistency test using only finitely indexed point coordinates and scalar
polynomial equalities. It allows any nonzero upper pivot, including singular upper branches. -/
def ConsistencyCoordinates (c : (Vertex 4 → Fin 2) → K) : Prop :=
  let Q := polyFn (ofCoefficients c)
  (∀ j : Fin 5, ∃ a : InitialData 4 K, eval a (lowerA4 Q j) ≠ 0) ∧
    ∃ k : Fin 5, (∃ a : InitialData 4 K, eval a (upperA4 Q k) ≠ 0) ∧
      ∀ (i : Fin 5) (a : InitialData 4 K), eval a (crossPoly4 Q i k) = 0

/-- The scalar-coordinate test is equivalent to original five-cube consistency. -/
theorem consistent5_iff_coordinates [Infinite K] (c : (Vertex 4 → Fin 2) → K) :
    Consistent5 (polyFn (ofCoefficients c)) ↔ ConsistencyCoordinates c := by
  have hz (P : MvPolynomial (InitialVertex 4) K) : (∀ a, eval a P = 0) ↔ P = 0 := by
    simpa only [not_exists, not_not] using not_congr (CubeType.exists_eval_ne_zero_iff (g := P))
  rw [consistent5_iff_lower_and_pivot (multiAffine4_polyFn (multiaffine_ofCoefficients c))]
  simp only [ConsistencyCoordinates, CubeType.exists_eval_ne_zero_iff, hz]

/-- The exact coefficient conditions, with the original E1-edge clause still explicit.
All other clauses use finite coefficient arrays and finitely indexed field points. -/
def CoefficientConditions (c : (Vertex 4 → Fin 2) → K) : Prop :=
  FullSupport c ∧
    (∀ A : Finset (Vertex 4), A.Nonempty → A ≠ Finset.univ → ¬ SplitRankOneFinite A c) ∧
    ConsistencyCoordinates c ∧ E1Edge (polyFn (ofCoefficients c)) ∧ CanonicalE3 (ofCoefficients c)

/-- The coefficient conditions are equivalent to the exact original predicate for the
represented polynomial. No condition, including E3, has been weakened or dropped. -/
theorem isBHCCPoly_ofCoefficients_iff [IsAlgClosed K] (c : (Vertex 4 → Fin 2) → K) :
    IsBHCCPoly (ofCoefficients c) ↔ CoefficientConditions c := by
  constructor
  · intro h
    have hall : ∀ v, v ∈ (ofCoefficients c).vars := by
      obtain ⟨_, A, _⟩ := h
      exact fun v ↦ mem_vars_of_uniquelySolvableAt (A.solvable v)
    have hs := (fullSupport_iff c).mpr hall
    obtain ⟨hi, hc, he, h3⟩ :=
      (isBHCCPoly_iff_canonical_of_multiaffine (multiaffine_ofCoefficients c) hall).mp h
    exact ⟨hs, (irreducible_ofCoefficients_iff hs).mp hi,
      (consistent5_iff_coordinates c).mp hc, he, h3⟩
  · rintro ⟨hs, hi, hc, he, h3⟩
    exact (isBHCCPoly_iff_canonical_of_multiaffine (multiaffine_ofCoefficients c)
      ((fullSupport_iff c).mp hs)).mpr ⟨(irreducible_ofCoefficients_iff hs).mpr hi,
        (consistent5_iff_coordinates c).mpr hc, he, h3⟩

/-- The autonomous scalar polynomial O1 existence question over algebraically closed
characteristic-zero fields is exactly an existence question in 65,536 coefficient coordinates.
The E1 clause still requires its separate finite-rank bridge. -/
theorem exists_isBHCCPoly_iff_coefficients [IsAlgClosed K] [CharZero K] :
    (∃ P : MvPolynomial (Vertex 4) K, IsBHCCPoly P) ↔
      ∃ c : (Vertex 4 → Fin 2) → K, CoefficientConditions c := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨fun a ↦ P.coeff (exponent a), (isBHCCPoly_ofCoefficients_iff _).mp ?_⟩
    rwa [ofCoefficients_coeff hP.multiaffine]
  · rintro ⟨c, hc⟩
    exact ⟨ofCoefficients c, (isBHCCPoly_ofCoefficients_iff c).mpr hc⟩

/-- Each quantified initial-data point in the consistency test has twenty-six coordinates. -/
theorem card_initialVertex4 : Fintype.card (InitialVertex 4) = 26 := by
  decide

end IntegrableSystems.BHCC
