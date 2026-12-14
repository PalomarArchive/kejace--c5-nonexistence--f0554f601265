/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12TreeB1p1n0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12TreeB1p1n127

/-!
# Sing cell `{1,2}`: the zero sets of the nonlinear factors of chart `B1p1`

Covers the two nonlinear nodes of `B1p1` (root `c3 * r0 = a3 * r2` via `B1p1n0`, and
`c3 = r2 = 0`, `a2 * a3 = g1 * g2 * r0 * r1` via `B1p1n127`).
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 1600000

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [CharZero K]

theorem s12_nl_B1p1_115 (a2 a3 g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) (hf0 : r0 ≠ 0) (hf1 : (a3 + (g1 * r0)) ≠ 0) (hf2 : a3 ≠ 0) (hf3 : (g1 + g2) ≠ 0) (hn : (((-1) * a2 * a3) + (g1 * g2 * r0 * r1)) = 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  obtain ⟨m, hm⟩ : ∃ m, r1 = a3 * m := ⟨r1 / a3, by field_simp⟩
  subst hm
  have ha2 : a2 = g1 * g2 * r0 * m := mul_left_cancel₀ hf2 (by linear_combination -hn)
  subst ha2
  exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1n127_1 a3 g1 g2 m r0 hz0 hz1 hf0 hf1 hf2 hf3)

theorem s12_nl_B1p1_999 (a2 a3 c3 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) (hf0 : r0 ≠ 0) (hf1 : (c3 + (g1 * r2) + (g2 * r2)) ≠ 0) (hf2 : c3 ≠ 0) (hf3 : r2 ≠ 0) (hn : ((c3 * r0) + ((-1) * a3 * r2)) = 0) :
    S12GoodP ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  obtain ⟨s, hs⟩ : ∃ s, r2 = r0 * s := ⟨r2 / r0, by field_simp⟩
  subst hs
  have hs0 : s ≠ 0 := right_ne_zero_of_mul hf3
  have hc3 : c3 = a3 * s := mul_left_cancel₀ hf0 (by linear_combination hn)
  subst hc3
  have ha3 : a3 ≠ 0 := left_ne_zero_of_mul hf2
  have h5 : (a3 + (g1 * r0) + (g2 * r0)) ≠ 0 := fun h0 ↦ hf1 (by linear_combination s * h0)
  exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1n0_0 a2 a3 g1 g2 r0 r1 s hz0 hz1 hf0 hs0 ha3 h5)


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
