module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairLowDegOpen
public import IntegrableSystems.BHCC.GlobalO1Branch1.PairMixedCorners
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.DiagCornerMain

/-!
# Branch I Master Theorem (`allDegDisc P ≠ 0`, `Branch1Main`)

Closes the **entire dominant Branch I (`allDegDisc P ≠ 0`)** of unrestricted O1 unconditionally
across ALL degrees `d ≤ 16`, over any algebraically closed field `K` of characteristic zero:

1. **Open Projective 3-Torus** `(Kˣ)³ \ {±1}³`:
   `PairLowDegOpen.not_projSegrePair_of_open_torus`
2. **All 7 Mixed Projective Sign Corners** `{±1}³ \ {(1, 1, 1)}`:
   `PairMixedCorners.not_projSegrePair_of_mixed_sign_corner`
3. **Unique Projective Diagonal Corner** `r = (1, 1, 1, 1)`:
   `GlobalO1DiagCorner.not_e1Edge_of_normalized_diagCorner_pair`

yielding the 100% unconditional Branch I exclusion theorem:
> `not_isBHCCPoly_of_allDegDisc_ne_zero`:
> Over any algebraically closed field `K` of characteristic zero, NO `IsBHCCPoly P`
> (of ANY degree `d ≤ 16`) satisfies `allDegDisc P ≠ 0`!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.QuadricCert

/-- Clean interface hypothesis for the unique projective diagonal corner `r = (1, 1, 1, 1)`. -/
def DiagCornerExclusionHyp (K : Type*) [Field K] [CharZero K] : Prop :=
  ∀ (d : ProjSegrePairData K), (∀ i : Fin 4, d.r i = 1) → False

/-- Unconditional discharge of `DiagCornerExclusionHyp K` via `GlobalO1DiagCorner`. -/
theorem diagCornerExclusionHyp_holds (K : Type*) [Field K] [CharZero K] :
    DiagCornerExclusionHyp K := by
  intro d hdiag
  have hseg1 : ∀ v : Vertex 4, segreGrad d.r (vtxBit v) = 1 := fun v ↦ by
    unfold segreGrad; refine Finset.prod_eq_one fun i _ ↦ ?_
    split_ifs
    · rfl
    · exact hdiag i
  have hLo1 : ∀ v, eval 0 (pderiv v d.Plo) = 1 := fun v ↦ (d.hLoGrad v).trans (hseg1 v)
  have hUp1 : ∀ v, eval 0 (pderiv v d.Pup) = 1 := fun v ↦ (d.hUpGrad v).trans (hseg1 v)
  exact GlobalO1DiagCorner.not_e1Edge_of_normalized_diagCorner_pair
    d.hLoMA d.hUpMA d.hLoIrr d.hLo0 d.hUp0 hLo1 hUp1 d.hComp d.hLoE1

/-- **All-Torus `ProjSegrePairData` Exclusion (modulo `DiagCornerExclusionHyp K`):** -/
theorem not_projSegrePair_of_diagCorner {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hDiag : DiagCornerExclusionHyp K) (d : ProjSegrePairData K) :
    False := by
  by_cases hsign : ∀ i : Fin 4, d.r i = 1 ∨ d.r i = -1
  · by_cases hdiag : ∀ i : Fin 4, d.r i = 1
    · exact hDiag d hdiag
    · exact not_projSegrePair_of_mixed_sign_corner d hsign hdiag
  · exact not_projSegrePair_of_open_torus d hsign

/-- **Unconditional All-Torus `ProjSegrePairData` Exclusion:** -/
theorem not_projSegrePair {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (d : ProjSegrePairData K) : False :=
  not_projSegrePair_of_diagCorner (diagCornerExclusionHyp_holds K) d

/-- **Branch I Master Theorem (modular form):** -/
theorem not_isBHCCPoly_of_allDegDisc_ne_zero_of_diagCorner
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hDiag : DiagCornerExclusionHyp K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hΔ : allDegDisc P ≠ 0) :
    False := by
  obtain ⟨d⟩ := exists_projSegrePairData_of_allDegDisc_ne_zero h hΔ
  exact not_projSegrePair_of_diagCorner hDiag d

/-- **UNCONDITIONAL Branch I Master Theorem (`allDegDisc P ≠ 0`, ALL degrees `d ≤ 16`):**
Over any algebraically closed field `K` of characteristic zero, NO `IsBHCCPoly P` of ANY
degree `d ≤ 16` satisfies `allDegDisc P ≠ 0`! -/
theorem not_isBHCCPoly_of_allDegDisc_ne_zero
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hΔ : allDegDisc P ≠ 0) :
    False :=
  not_isBHCCPoly_of_allDegDisc_ne_zero_of_diagCorner (diagCornerExclusionHyp_holds K) h hΔ

end IntegrableSystems.BHCC.GlobalO1Branch1
