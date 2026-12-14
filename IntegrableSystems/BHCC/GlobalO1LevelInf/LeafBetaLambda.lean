module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaE1

/-!
# Stratum 5c with `y₀` alive on `S₁`: uppers `2, 3, 4` of `φ₁` are degenerate (O1 lane BETA)

In the placement `φ₁` (`a₂ = a₃ = a₄`, `a₂₃ = a₂₄ = a₃₄`) lowers `0, 1` lie on `S₁`. In Stratum 5c
with `y₀` alive on `S₁` the slots `y₁, y₂, y₃` are dead on `S₁`
(`stratum5c_y_dead_of_nvS1_zero`). The vertex `edgeY5 0 r` (`r = 2, 3, 4`) lies in lowers `0, r`
only, at a dead slot of lower `0` and at the slot `y₀` of lower `r` (alive on `H₂₃`). It is not in
upper `r`, and it moves upper `0` (whose profile is dense) through `Z_r`. So by the EDGE engine
`false_of_edge` the cleared pair of upper `r` vanishes identically on `φ₁`:

* `stratum5c_phi1_upper_degenerate`: for `r ∈ {2, 3, 4}`,
  `clearedCollapseUpper P phi1Collapse5 r (topASub P) = 0` and the same for `topBSub P`.

On `φ₁` the solves of lowers `0, 1` are equal (both are the solve on `S₁` at `(U, W, a₂₃₄)`), and
the profile of upper `r` is `u₂ = u₃`, `y₀ = y₁ = g(b, u₂, w₂₃)` with `g` the solve on `S₁`
(`docs/conjectures/o1-level-inf-beta.md`, §7). So this is the statement "`A = B = 0` on
`Λ = H₂₃ ∩ {y₀ = y₁ = g(b, u₂, w₂₃)}`" in cleared form.

`GapLeafBeta K` is not proved.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LeafBetaLambda

variable {K : Type*} [Field K]

theorem fin5_cases_of_two_le : ∀ r : Fin 5, 2 ≤ r.val → r = 2 ∨ r = 3 ∨ r = 4 := by decide

set_option maxHeartbeats 800000 in
/-- **Stratum 5c with `y₀` alive on `S₁`: uppers `2, 3, 4` of `φ₁` are degenerate.** -/
theorem stratum5c_phi1_upper_degenerate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) (r : Fin 5) (hr : 2 ≤ r.val) :
    clearedCollapseUpper P phi1Collapse5 r (topASub P) = 0 ∧
      clearedCollapseUpper P phi1Collapse5 r (topBSub P) = 0 := by
  classical
  by_contra hcon
  have hAB2 : clearedCollapseUpper P phi1Collapse5 r (topASub P) ≠ 0 ∨
      clearedCollapseUpper P phi1Collapse5 r (topBSub P) ≠ 0 := by
    by_contra h'
    push Not at h'
    exact hcon h'
  have hMA := h.multiAffine
  have hy0 := pairAlive_y0 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  obtain ⟨hy1, hy2, hy3⟩ := stratum5c_y_dead_of_nvS1_zero h h5c
    ((nvS1_iff_rename_s1Collapse4 P 0).mpr hy0S)
  rw [nvS1_iff_rename_s1Collapse4, not_not] at hy1 hy2 hy3
  have hA : ∀ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    intro m
    by_cases hm : m.val < 2
    · exact phi1_lowerA_ne_zero_S hMA hAS m hm
    · exact phi1_lowerA_ne_zero_P hMA hAP m (not_lt.mp hm)
  have hW0 : ∀ u : NonTop4, clearedUpperW P phi1Collapse5 0 u ≠ 0 := by
    intro u
    refine clearedUpperW_ne_zero_of_slots h phi1Collapse5 0 u ![1, 2, 3, 4] (by decide)
      (by decide) (by decide) ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide),
        edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] (by decide) (by decide) (by decide)
      ![w3Sub 0, w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (fun _ ↦ hA _) ?_
    intro j; fin_cases j
    · exact lower_rename_ne_zero_of_fac (phi1_lower_facS 1 (by decide))
        (collEmb_phi1S_injective 1 (by decide)) hy0S
    · exact phi1_lowerW_ne_zero_P 2 (by decide) _ hy0
    · exact phi1_lowerW_ne_zero_P 3 (by decide) _ hy0
    · exact phi1_lowerW_ne_zero_P 4 (by decide) _ hy0
  rcases fin5_cases_of_two_le r hr with rfl | rfl | rfl
  · refine false_of_edge h phi1Collapse5 (r₁ := 0) (r₂ := 2) (by decide) (by decide) ?_ hA
      (phi1_lowerW_ne_zero_P 2 (by decide) _ hy0) (hW0 _) hAB2
    intro a t
    exact lowerIndep_of_dead hMA phi1Collapse5 0 _ (phi1_lower_facS 0 (by decide)) (w3Sub 1)
      (by decide) (by decide) hy1 a t
  · refine false_of_edge h phi1Collapse5 (r₁ := 0) (r₂ := 3) (by decide) (by decide) ?_ hA
      (phi1_lowerW_ne_zero_P 3 (by decide) _ hy0) (hW0 _) hAB2
    intro a t
    exact lowerIndep_of_dead hMA phi1Collapse5 0 _ (phi1_lower_facS 0 (by decide)) (w3Sub 2)
      (by decide) (by decide) hy2 a t
  · refine false_of_edge h phi1Collapse5 (r₁ := 0) (r₂ := 4) (by decide) (by decide) ?_ hA
      (phi1_lowerW_ne_zero_P 4 (by decide) _ hy0) (hW0 _) hAB2
    intro a t
    exact lowerIndep_of_dead hMA phi1Collapse5 0 _ (phi1_lower_facS 0 (by decide)) (w3Sub 3)
      (by decide) (by decide) hy3 a t

end LeafBetaLambda

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
