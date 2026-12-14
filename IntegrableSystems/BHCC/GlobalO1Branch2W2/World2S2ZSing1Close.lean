/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1DomNEFinal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0Bridge
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0Local

/-!
# Unconditional Closure of `O1SingCell1`

Closes the `Sing1DomEmptyCore` and `Sing1DomEmptyW02` strata unconditionally via
`Sing1Dom0Local.dom0_local_dichotomy` and `Sing1Dom0Bridge.false_of_generic_local_dichotomy`,
and combines them with the existing unconditional `w01`, `cancel`, and `Dom ≠ ∅` eliminations
to prove `o1SingCell1_uncond : O1SingCell1 K`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC.GlobalO1

variable {K : Type*} [Field K]

/-- Closing the two remaining strata suffices to close `O1SingCell1`.
No extra assumption is needed for the other two strata. -/
theorem o1SingCell1_of_core_w02 [IsAlgClosed K] [CharZero K]
    (hCore : ∀ {Q : MvPolynomial (Vertex 4) K},
      SingData Q → Sing1DomEmptyCore Q → False)
    (hW02 : ∀ {Q : MvPolynomial (Vertex 4) K},
      SingData Q → Sing1DomEmptyW02 Q → False) : O1SingCell1 K := by
  intro Q h hSupp hcert
  rcases sing1_domEmpty_of_sing1 h hSupp hcert with hC | h2 | h1 | hX
  · exact hCore h hC
  · exact hW02 h h2
  · exact Sing1W01Cancel.false_of_sing1_w01 h h1
  · exact Sing1W01Cancel.false_of_sing1_cancel h hX

/-- Precise local obligation sufficient for the two remaining strata.
The principal open may depend on `Q` and on its stratum. -/
theorem o1SingCell1_of_dom0_local_dichotomy [IsAlgClosed K] [CharZero K]
    (hlocal : ∀ {Q : MvPolynomial (Vertex 4) K}, SingData Q →
      (Sing1DomEmptyCore Q ∨ Sing1DomEmptyW02 Q) →
      ∃ Ω : MvPolynomial (Fin 4) K, Ω ≠ 0 ∧
        ∀ x : Fin 4 → K, eval x Ω ≠ 0 → NondegOnW3 Q {1} x →
          Sing1Dom0Bridge.ProportionalAt Q x ∨ Sing1Dom0Bridge.LagHessZeroAt Q x) :
    O1SingCell1 K := by
  apply o1SingCell1_of_core_w02
  · intro Q h hS
    obtain ⟨Ω, hΩ, hpoint⟩ := hlocal h (Or.inl hS)
    exact Sing1Dom0Bridge.false_of_generic_local_dichotomy h hS.1 hΩ hpoint
  · intro Q h hS
    obtain ⟨Ω, hΩ, hpoint⟩ := hlocal h (Or.inr hS)
    exact Sing1Dom0Bridge.false_of_generic_local_dichotomy h hS.1 hΩ hpoint

/-- Unconditional elimination of the `Sing1DomEmptyCore` stratum of `O1SingCell1`. -/
theorem false_of_sing1_core [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hS : Sing1DomEmptyCore Q) : False := by
  obtain ⟨Ω, hΩ, hpoint⟩ := Sing1Dom0Local.dom0_local_dichotomy h (Or.inl hS)
  exact Sing1Dom0Bridge.false_of_generic_local_dichotomy h hS.1 hΩ hpoint

/-- Unconditional elimination of the `Sing1DomEmptyW02` stratum of `O1SingCell1`. -/
theorem false_of_sing1_w02 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hS : Sing1DomEmptyW02 Q) : False := by
  obtain ⟨Ω, hΩ, hpoint⟩ := Sing1Dom0Local.dom0_local_dichotomy h (Or.inr hS)
  exact Sing1Dom0Bridge.false_of_generic_local_dichotomy h hS.1 hΩ hpoint

/-- **Unconditional Closure of `O1SingCell1`:**
Every `Sing {1}` candidate over an algebraically closed field of characteristic zero is eliminated. -/
theorem o1SingCell1_uncond [IsAlgClosed K] [CharZero K] : O1SingCell1 K :=
  o1SingCell1_of_dom0_local_dichotomy (fun h hS ↦ Sing1Dom0Local.dom0_local_dichotomy h hS)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
