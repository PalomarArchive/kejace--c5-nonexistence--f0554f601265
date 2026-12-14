/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0UnivCert
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinks

/-!
# The four-source N12 closure consumer

This module wires the checked `{1,2,3,4}` certificate to Theorem R in both order cases.
Usability of those sources is explicit. Establishing it from LINK(12), the alternative
regular chart, and the other two helper links is not claimed here.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ
open MvPolynomial Matrix
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.RegCascade hiding act pull
open UnitLinks
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The N12 support is contradictory when its four sources are usable, with no
hypothesis about face zero and no assumption on the order of the centred pair. -/
theorem n12_false_of_usable {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (c g : K) (hc : c ≠ 0) (hg : g ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ n12Nu c g) i *ᵥ restrictV5 η)
    (huseA : ∀ n, centerA Q x ∈ idealOfVars (Fin 15) K ^ n →
      homogeneousComponent n (centerA Q x) ≠ 0 →
      ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 5)),
        RegCascade.pull (regM Q (baseInit x) i) (homogeneousComponent n (centerA Q x)) ≠ 0)
    (huseB : ∀ n, centerB Q x ∈ idealOfVars (Fin 15) K ^ n →
      homogeneousComponent n (centerB Q x) ≠ 0 →
      ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 5)),
        RegCascade.pull (regM Q (baseInit x) i) (homogeneousComponent n (centerB Q x)) ≠ 0) :
    False := by
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcross⟩ := sing_reg_setup h hα hA
  have hAN : centerA Q x ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hBN : centerB Q x ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨n, hAn, hLn, -⟩ := exists_order hAN
  obtain ⟨m, hBm, hLm, -⟩ := exists_order hBN
  rcases le_total n m with hnm | hmn
  · exact one_anchor_reg_false_of_order 1 {1, 2, 3, 4} (by simp) (n12Nu c g) n12Normal
      hG (n12_onto c g hc hg) (n12_dualSpan c g hc hg) _ hF0 hF1 hcop hA0 n hAn
      (Ideal.pow_le_pow_right hnm hBm) hLn (fun i _ j _ ↦ hcross i j) (huseA n hAn hLn)
  · exact one_anchor_reg_false_of_order 1 {1, 2, 3, 4} (by simp) (n12Nu c g) n12Normal
      hG (n12_onto c g hc hg) (n12_dualSpan c g hc hg) _ hF0 hF1 hcop.symm hB0 m hBm
      (Ideal.pow_le_pow_right hmn hAn) hLm (fun i _ j _ ↦ by
        linear_combination hcross j i) (huseB m hBm hLm)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ.n12_false_of_usable
