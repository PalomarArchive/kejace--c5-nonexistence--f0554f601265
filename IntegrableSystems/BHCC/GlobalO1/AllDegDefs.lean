module

public import IntegrableSystems.BHCC.Quadric.QuadricDefs
public import IntegrableSystems.BHCC.Quadric.GenericFaceRegularity
public import IntegrableSystems.BHCC.E1ImpliesE3
public import IntegrableSystems.BHCC.AllMinusAllDeg.Defs

/-!
# All-degree global O1 definitions and basic symmetries

This module defines the arbitrary-degree (`totalDegree ≤ 16`) analogue of
`Quadric.QuadricCandidate` and packages the symmetry-free tools that hold without
any degree restriction:

* `AllDegCandidate P`: an irreducible, full-support, multiaffine polynomial `P` on the
  ordered four-cube satisfying original `Consistent5 (polyFn P)` (no total-degree bound).
* `allDegCandidate_of_isBHCCPoly`: every `IsBHCCPoly P` over an algebraically closed
  characteristic-zero field is an `AllDegCandidate P`.
* `allDegCandidate_C_mul`: nonzero scalar rescaling preserves `AllDegCandidate`.
* `allDegCandidate_complementPoly`: all-degree corner reversal (`REV`), wrapping
  `Quadric.consistent5_complementPoly` (which already holds in arbitrary degree).
* `RegConstRootExclusionHyp K`: clean interface representing the regular-constant-root
  exclusion programme (Tracks 3A + 3B: all 16 sign corners + open Segre torus + zero-gradient
  constant roots).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg

section AllDegDefs

variable {K : Type*} [Field K]

/-- An arbitrary-degree (`totalDegree ≤ 16`) candidate for the symmetry-free global O1
classification: irreducible, full-support, multiaffine, and original `Consistent5`. -/
structure AllDegCandidate (P : MvPolynomial (Vertex 4) K) : Prop where
  irreducible : Irreducible P
  fullSupport : FullSupport P
  multiAffine : IsMultiAffine P
  consistent : Consistent5 (polyFn P)

/-- Every `IsBHCCPoly P` over an algebraically closed characteristic-zero field satisfies
`AllDegCandidate P` together with `E1Edge (polyFn P)`. -/
theorem allDegCandidate_of_isBHCCPoly [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    AllDegCandidate P ∧ E1Edge (polyFn P) := by
  obtain ⟨hma, hall, hirr, hcons, he1⟩ := isBHCCPoly_iff_without_e3.mp h
  exact ⟨⟨hirr, hall, hma, hcons⟩, he1⟩

/-- Conversely, an `AllDegCandidate P` with `E1Edge (polyFn P)` is an `IsBHCCPoly P`. -/
theorem isBHCCPoly_of_allDegCandidate [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (hE : E1Edge (polyFn P)) :
    IsBHCCPoly P :=
  isBHCCPoly_iff_without_e3.mpr ⟨h.multiAffine, h.fullSupport, h.irreducible, h.consistent, hE⟩

/-- Nonzero scalar rescaling preserves `AllDegCandidate`. -/
theorem allDegCandidate_C_mul {P : MvPolynomial (Vertex 4) K} {s : K} (hs : s ≠ 0)
    (h : AllDegCandidate P) : AllDegCandidate (C s * P) where
  irreducible := by
    have hu : Associated (C s * P) P := by
      refine ⟨Units.map C.toMonoidHom (Units.mk0 s⁻¹ (inv_ne_zero hs)), ?_⟩
      show (C s * P) * C s⁻¹ = P
      rw [mul_comm (C s) P, mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, mul_one]
    exact hu.irreducible_iff.mpr h.irreducible
  fullSupport := fun v ↦ by
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hdeg : (C s * P).degreeOf v = P.degreeOf v := by
      have hne : C s ≠ (0 : MvPolynomial (Vertex 4) K) := by simp [hs]
      rw [degreeOf_mul_eq hne h.irreducible.ne_zero, degreeOf_C, zero_add]
    rw [hdeg]
    exact mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport v)
  multiAffine := isMultiAffine_C_mul s h.multiAffine
  consistent := consistent5_C_mul hs h.consistent

/-- All-degree corner reversal (`REV`): over any infinite field, `complementPoly P`
preserves `AllDegCandidate` with no total-degree restriction. -/
theorem allDegCandidate_complementPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : AllDegCandidate (complementPoly P) where
  irreducible := irreducible_complementPoly h.irreducible
  fullSupport := fullSupport_complementPoly h.fullSupport
  multiAffine := isMultiAffine_complementPoly h.multiAffine
  consistent := consistent5_complementPoly h.irreducible h.fullSupport h.multiAffine h.consistent

/-- Every multiaffine polynomial on `Vertex 4` has total degree at most `16`. -/
theorem totalDegree_le_sixteen_of_isMultiAffine {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) : P.totalDegree ≤ 16 := by
  classical
  rw [totalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  calc m.sum (fun _ e ↦ e)
      ≤ ∑ v : Vertex 4, m v := by
        rw [Finsupp.sum]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ ≤ ∑ _v : Vertex 4, 1 := Finset.sum_le_sum fun v _ ↦
        (monomial_le_degreeOf v hm).trans (hMA v)
    _ = 16 := by decide

/-- Interface representing the complete regular-constant-root O1 exclusion (Tracks 3A + 3B):
over an algebraically closed characteristic-zero field, no `IsBHCCPoly` polynomial admits
a regular constant root. -/
def RegConstRootExclusionHyp (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, IsBHCCPoly P → ¬ HasRegularConstantRoot P

/-- The constant-root-at-zero formulation of `RegConstRootExclusionHyp K`. -/
def ZeroRegConstRootExclusionHyp (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K,
    IsBHCCPoly P → eval 0 P = 0 → eval 0 (pderiv top4V P) ≠ 0 → False

end AllDegDefs

end IntegrableSystems.BHCC.GlobalO1
