/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p10
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p11
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p12
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p13
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p14
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p15
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p16
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p17
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p18
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p19
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p110
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p111
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p112
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p113
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p114
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p115
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p116
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p117
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p118
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p119
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CertB1p120
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12NLB1p1

/-!
# Sing cell `{1,2}`: the case tree of chart `B1p1`

`s12_node_B1p1_999` (the root): every point of the chart is in the leaves of `E12` or has a set of onto faces with
a kill (`S12GoodP`). 165 nodes: 123 certificates, 42 leaves in the exceptional sets.
The zero sets of the nonlinear factors of 2 nodes are the lemmas `s12_nl_B1p1_*`.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 1600000

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [CharZero K]

theorem s12_node_B1p1_0 (a3 g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (0) a3 (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_1 (g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (0) (0) (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_2 (g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) (0) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_3 (g1 g2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_4 (g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) (0) (0) g1 g2 := by
  by_cases hf0 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_2 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_3 g1 g2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_4_0 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_4_1 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_4_2 g1 g2 r1 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_4 g1 g2 r1 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_5 (g1 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) (0) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_6 (g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (0) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_1 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_4 g1 g2 r1 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_5 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (0) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_6_0 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_6_1 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_6_2 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_6_3 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_6 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_7 (g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_3 g1 g2 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_2 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_7_0 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_7_1 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_7_2 g1 g2 r1 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_7 g1 g2 r1 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_8 (a3 g1 g2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (0) a3 (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_9 (a3 g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) a3 (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_10 (a3 g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2 := by
  by_cases hf0 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_7 g1 g2 r1 hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_8 a3 g1 g2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_9 a3 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_10_0 a3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_10_1 a3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_10_2 a3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_10 a3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_11 (a3 g1 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) a3 (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_12 (g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_1 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_7 g1 g2 r1 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_5 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_12_0 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_12_1 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_12_2 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_12_3 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_12 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_13 (a3 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_0 a3 g1 g2 r2 hz0 hz1)
  by_cases hf1 : (a3 + (g1 * r1) + (g2 * r1)) = 0
  · have hs : (((-1) * g1 * r1) + ((-1) * g2 * r1)) = a3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_6 g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_10 a3 g1 g2 r1 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_11 a3 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_12 g1 g2 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_13_0 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_13_1 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_13_2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_13_3 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_13 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_14 (g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (0) (0) (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_15 (c3 g1 g2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 (0) (0) (0) (0) (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_16 (g1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_17 (g1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) (0) (0) (0) (0) (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_16 g1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) (0) (0) (0) (0) (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_17_0 g1 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_17_1 g1 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_17_2 g1 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_17_3 g1 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_17_4 g1 r2 hf0 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_17 g1 r2 hf0 hz0 hz1)⟩

theorem s12_node_B1p1_18 (g1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) (0) (0) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_19 (c3 g1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 (0) (0) (0) (0) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_20 (g1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (((1 / 2) * g1 * r2)) (((-1) * g1 * r2)) ((g1 * r2)) (((-1 / 2) * g1 * r2)) (0) (0) (0) (0) (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_16 g1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((1 / 2) * g1 * r2)) (((-1) * g1 * r2)) ((g1 * r2)) (((-1 / 2) * g1 * r2)) (0) (0) (0) (0) (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_20_0 g1 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_20_1 g1 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_20_2 g1 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_20_3 g1 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_20_4 g1 r2 hf0 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_20 g1 r2 hf0 hz0 hz1)⟩

theorem s12_node_B1p1_21 (c3 g1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (((-1) * c3)) (((-1) * g1 * r2)) ((g1 * r2)) c3 (0) (0) (0) (0) (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : (c3 + (g1 * r2)) = 0
  · have hs : ((-1) * g1 * r2) = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_17 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_18 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_19 c3 g1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : ((2 * c3) + (g1 * r2)) = 0
  · have hs : ((-1 / 2) * g1 * r2) = c3 := by linear_combination ((-1 / 2) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_20 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (((-1) * g1 * r2)) ((g1 * r2)) c3 (0) (0) (0) (0) (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_21_0 c3 g1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_21_1 c3 g1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_21_2 c3 g1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_21_3 c3 g1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_21_4 c3 g1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_21 c3 g1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_22 (g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) (0) (0) (0) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_3 g1 g2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) (0) (0) (0) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_22_0 g1 g2 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_22_1 g1 g2 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_22_2 g1 g2 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_22_3 g1 g2 r2 hf0 hz0 hz1
    · exact s12_onto_B1p1_22_4 g1 g2 r2 hf0 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_22 g1 g2 r2 hf0 hz0 hz1)⟩

theorem s12_node_B1p1_23 (c3 g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 (0) (0) (0) (0) (0) (0) g1 g2 := by
  by_cases hf0 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_1 g1 g2 r2 hz0 hz1)
  by_cases hf1 : (c3 + (g1 * r2) + (g2 * r2)) = 0
  · have hs : (((-1) * g1 * r2) + ((-1) * g2 * r2)) = c3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_14 g1 g2 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_15 c3 g1 g2 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_21 c3 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : (c3 + (g1 * r2)) = 0
  · have hs : ((-1) * g1 * r2) = c3 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_22 g1 g2 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 (0) (0) (0) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_23_0 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_23_1 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_23_2 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_23_3 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_23_4 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_23 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_24 (a3 g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (0) a3 (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_25 (a3 c3 g1 g2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 (0) (0) (0) a3 (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_26 (a3 c3 g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 (0) (0) (0) a3 (0) (0) g1 g2 := by
  by_cases hf0 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_23 c3 g1 g2 r2 hz0 hz1)
  by_cases hf1 : (c3 + (g1 * r2) + (g2 * r2)) = 0
  · have hs : (((-1) * g1 * r2) + ((-1) * g2 * r2)) = c3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_24 a3 g1 g2 r2 hz0 hz1)
  by_cases hf2 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_0 a3 g1 g2 r2 hz0 hz1)
  by_cases hf3 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_25 a3 c3 g1 g2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 (0) (0) (0) a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_26_0 a3 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_26_1 a3 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_26_2 a3 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_26_3 a3 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_26_4 a3 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_26 a3 c3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_27 (a3 c3 g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2 := by
  by_cases hf0 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_10 a3 g1 g2 r1 hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_25 a3 c3 g1 g2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_27_0 a3 c3 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_27_1 a3 c3 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_27_2 a3 c3 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_27_3 a3 c3 g1 g2 r1 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_27 a3 c3 g1 g2 r1 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_28 (c3 g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2 := by
  by_cases hf0 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_7 g1 g2 r1 hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_15 c3 g1 g2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_28_0 c3 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_28_1 c3 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_28_2 c3 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_28_3 c3 g1 g2 r1 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_28 c3 g1 g2 r1 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_29 (g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_14 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_7 g1 g2 r1 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_5 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_29_0 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_29_1 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_29_2 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_29_3 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_29 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_30 (c3 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_23 c3 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_28 c3 g1 g2 r1 hz0 hz1)
  by_cases hf2 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_12 g1 g2 r1 r2 hz0 hz1)
  by_cases hf3 : (c3 + (g1 * r2) + (g2 * r2)) = 0
  · have hs : (((-1) * g1 * r2) + ((-1) * g2 * r2)) = c3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_29 g1 g2 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_30_0 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_30_1 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_30_2 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_30_3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_30_4 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_30 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_31 (a3 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_10 a3 g1 g2 r1 hz0 hz1)
  by_cases hf1 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_29 g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_24 a3 g1 g2 r2 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_11 a3 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_31_0 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_31_1 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_31_2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_31_3 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_31 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_32 (a3 c3 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2 := by
  by_cases hf0 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_13 a3 g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_26 a3 c3 g1 g2 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_27 a3 c3 g1 g2 r1 hz0 hz1)
  by_cases hf3 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_30 c3 g1 g2 r1 r2 hz0 hz1)
  by_cases hf4 : (c3 + (g1 * r2) + (g2 * r2)) = 0
  · have hs : (((-1) * g1 * r2) + ((-1) * g2 * r2)) = c3 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_31 a3 g1 g2 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) (0) a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_32_0 a3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_32_1 a3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_32_4 a3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_32 a3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_33 (g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_22 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_7 g1 g2 r1 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r1)) ((g2 * r1)) (0) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_33_0 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_33_1 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_33_2 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_33_3 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_33_4 g1 g2 r1 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_33 g1 g2 r1 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_34 (a2 g1 g2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) a2 (0) (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_35 (g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r1)) (0) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_36 (g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_3 g1 g2 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_35 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_36_0 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_36_1 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_36_2 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_36_3 g1 g2 r1 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_36 g1 g2 r1 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_37 (a2 g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_7 g1 g2 r1 hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_34 a2 g1 g2 hz0 hz1)
  by_cases hf2 : (a2 + (g2 * r1)) = 0
  · have hs : ((-1) * g2 * r1) = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_36 g1 g2 r1 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_37_0 a2 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_37_1 a2 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_37_2 a2 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_37_3 a2 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_37 a2 g1 g2 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_38 (g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_22 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_36 g1 g2 r1 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_38_0 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_38_1 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_38_2 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_38_3 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_38_4 g1 g2 r1 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_38 g1 g2 r1 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_39 (a2 g1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) a2 (0) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_40 (a2 g1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) (0) (0) a2 (0) (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_17 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_39 a2 g1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) (0) (0) a2 (0) (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_40_0 a2 g1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_40_1 a2 g1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_40_2 a2 g1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_40_3 a2 g1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_40_4 a2 g1 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_40 a2 g1 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_41 (a2 g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) (0) (0) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_22 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_34 a2 g1 g2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_40 a2 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) (0) (0) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_41_0 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_41_1 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_41_2 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_41_3 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_41_4 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_41 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_42 (a2 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_33 g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_37 a2 g1 g2 r1 hz0 hz1)
  by_cases hf2 : (a2 + (g2 * r1)) = 0
  · have hs : ((-1) * g2 * r1) = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_38 g1 g2 r1 r2 hz0 hz1)
  by_cases hf3 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_41 a2 g1 g2 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_42_0 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_42_1 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_42_2 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_42_3 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_42_4 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_42 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_43 (a2 g1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) a2 (0) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_44 (a2 g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_34 a2 g1 g2 hz0 hz1)
  by_cases hf1 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_1 g1 g2 r2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_43 a2 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_44_1 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_44_2 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_44_4 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_44 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_45 (a2 g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (0) (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_39 a2 g1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : (((-1) * a2) + (g1 * r1)) = 0
  · have hs : (g1 * r1) = a2 := by linear_combination (1 : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_35 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_2 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (0) (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_45_0 a2 g1 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_45_1 a2 g1 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_45_2 a2 g1 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_45_3 a2 g1 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_45 a2 g1 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_46 (a2 g1 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (0) (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_45 a2 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_43 a2 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_5 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (0) (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_46_0 a2 g1 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_46_1 a2 g1 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_46_2 a2 g1 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_46_3 a2 g1 r1 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_46 a2 g1 r1 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_47 (a2 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_12 g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_44 a2 g1 g2 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_37 a2 g1 g2 r1 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_46 a2 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_47_0 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_47_1 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_47_2 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_47_3 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_47 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_48 (a2 c3 g1 g2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 (0) (0) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_34 a2 g1 g2 hz0 hz1)
  by_cases hf1 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_15 c3 g1 g2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 (0) (0) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_48_0 a2 c3 g1 g2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_48_1 a2 c3 g1 g2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_48_2 a2 c3 g1 g2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_48_3 a2 c3 g1 g2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_48_4 a2 c3 g1 g2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_48 a2 c3 g1 g2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_49 (a2 c3 g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_48 a2 c3 g1 g2 hz0 hz1)
  by_cases hf1 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_37 a2 g1 g2 r1 hz0 hz1)
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_28 c3 g1 g2 r1 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_49_0 a2 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_49_1 a2 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_49_2 a2 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_49_3 a2 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_49_4 a2 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_49 a2 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_50 (g1 : K) (hz0 : g1 ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (0) (0) (0) (0) g1 g1 := by
  refine Or.inl ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_51 (g1 r1 : K) (hz0 : g1 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g1 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 g1 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_50 g1 hz0)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g1 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 g1) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_51_0 g1 r1 hf0 hz0
    · exact s12_onto_B1p1_51_1 g1 r1 hf0 hz0
    · exact s12_onto_B1p1_51_2 g1 r1 hf0 hz0
    · exact s12_onto_B1p1_51_3 g1 r1 hf0 hz0
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_51 g1 r1 hf0 hz0)⟩

theorem s12_node_B1p1_52 (g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_3 g1 g2 hz0 hz1)
  by_cases hf1 : (g1 + ((-1) * g2)) = 0
  · have hs : g1 = g2 := by linear_combination (1 : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_51 g1 r1 hz0)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_52_0 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_52_1 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_52_2 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_52_3 g1 g2 r1 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_52 g1 g2 r1 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_53 (g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_16 g1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_53_0 g1 r1 hf0 hz0 hz1
    · exact s12_onto_B1p1_53_1 g1 r1 hf0 hz0 hz1
    · exact s12_onto_B1p1_53_2 g1 r1 hf0 hz0 hz1
    · exact s12_onto_B1p1_53_3 g1 r1 hf0 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_53 g1 r1 hf0 hz0 hz1)⟩

theorem s12_node_B1p1_54 (g1 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_53 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_18 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_54_0 g1 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_54_1 g1 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_54_2 g1 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_54_3 g1 r1 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_54 g1 r1 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_55 (g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_52 g1 g2 r1 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_54 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_14 g1 g2 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (((-1) * g1 * r1)) (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_55_0 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_55_1 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_55_2 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_55_3 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_55 g1 g2 r1 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_56 (a2 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_37 a2 g1 g2 r1 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_46 a2 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (a2 + (g1 * r1)) = 0
  · have hs : ((-1) * g1 * r1) = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_55 g1 g2 r1 r2 hz0 hz1)
  by_cases hf3 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_29 g1 g2 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_56_0 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_56_1 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_56_2 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_56_3 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_56 a2 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_57 (a2 c3 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_30 c3 g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : (c3 + (g1 * r2)) = 0
  · have hs : ((-1) * g1 * r2) = c3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_42 a2 g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_47 a2 g1 g2 r1 r2 hz0 hz1)
  by_cases hf3 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_49 a2 c3 g1 g2 r1 hz0 hz1)
  by_cases hf4 : (c3 + (g1 * r2) + (g2 * r2)) = 0
  · have hs : (((-1) * g1 * r2) + ((-1) * g2 * r2)) = c3 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_56 a2 g1 g2 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_57_0 a2 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_57_2 a2 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_57_3 a2 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_57_4 a2 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_57 a2 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_58 (a2 a3 g1 g2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) a2 a3 (0) (0) g1 g2 := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_59 (g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r1)) ((g1 * r1)) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_60 (g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (((-1) * g2 * r1)) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_3 g1 g2 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_59 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (((-1) * g2 * r1)) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_60_0 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_60_1 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_60_2 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_60_3 g1 g2 r1 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_60 g1 g2 r1 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_61 (g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) ((g1 * r1)) (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_62 (g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) (((-1) * g2 * r1)) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_3 g1 g2 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_61 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) (((-1) * g2 * r1)) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_62_0 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_62_1 g1 g2 r1 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_62_2 g1 g2 r1 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_62 g1 g2 r1 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_63 (a2 g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 ((g1 * r1)) (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_39 a2 g1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_61 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (((-1) * a2) + (g1 * r1)) = 0
  · have hs : (g1 * r1) = a2 := by linear_combination (1 : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_59 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 ((g1 * r1)) (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_63_0 a2 g1 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_63_1 a2 g1 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_63_2 a2 g1 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_63_3 a2 g1 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_63 a2 g1 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_64 (a2 g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 (((-1) * g2 * r1)) (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_34 a2 g1 g2 hz0 hz1)
  by_cases hf1 : (a2 + (g2 * r1)) = 0
  · have hs : ((-1) * g2 * r1) = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_60 g1 g2 r1 hz0 hz1)
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_62 g1 g2 r1 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_63 a2 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 (((-1) * g2 * r1)) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_64_0 a2 g1 g2 r1 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_64_1 a2 g1 g2 r1 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_64_2 a2 g1 g2 r1 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_64_3 a2 g1 g2 r1 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_64 a2 g1 g2 r1 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_65 (a2 a3 g1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) a2 a3 (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_66 (a3 g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r1)) a3 (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_67 (a2 a3 g1 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a3 (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_45 a2 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_65 a2 a3 g1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (((-1) * a3) + (g1 * r1)) = 0
  · have hs : (g1 * r1) = a3 := by linear_combination (1 : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_63 a2 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_9 a3 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : (((-1) * a2) + (g1 * r1)) = 0
  · have hs : (g1 * r1) = a2 := by linear_combination (1 : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_66 a3 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a3 (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_67_0 a2 a3 g1 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_67_1 a2 a3 g1 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_67_2 a2 a3 g1 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_67_3 a2 a3 g1 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_67 a2 a3 g1 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_68 (a2 a3 g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_10 a3 g1 g2 r1 hz0 hz1)
  by_cases hf1 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_37 a2 g1 g2 r1 hz0 hz1)
  by_cases hf2 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_58 a2 a3 g1 g2 hz0 hz1)
  by_cases hf3 : (a3 + (g2 * r1)) = 0
  · have hs : ((-1) * g2 * r1) = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_64 a2 g1 g2 r1 hz0 hz1)
  by_cases hf4 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_67 a2 a3 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_68_0 a2 a3 g1 g2 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_68_1 a2 a3 g1 g2 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_68_2 a2 a3 g1 g2 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_68_3 a2 a3 g1 g2 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_68 a2 a3 g1 g2 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_69 (a2 a3 c3 g1 g2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 (0) (0) a2 a3 (0) (0) g1 g2 := by
  by_cases hf0 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_48 a2 c3 g1 g2 hz0 hz1)
  by_cases hf1 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_58 a2 a3 g1 g2 hz0 hz1)
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_25 a3 c3 g1 g2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 (0) (0) a2 a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_69_0 a2 a3 c3 g1 g2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_69_1 a2 a3 c3 g1 g2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_69_2 a2 a3 c3 g1 g2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_69_3 a2 a3 c3 g1 g2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_69_4 a2 a3 c3 g1 g2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_69 a2 a3 c3 g1 g2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_70 (a2 a3 c3 g1 g2 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2 := by
  by_cases hf0 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_68 a2 a3 g1 g2 r1 hz0 hz1)
  by_cases hf1 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_27 a3 c3 g1 g2 r1 hz0 hz1)
  by_cases hf2 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_69 a2 a3 c3 g1 g2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_70_0 a2 a3 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_70_1 a2 a3 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_70_2 a2 a3 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_70_3 a2 a3 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_70_4 a2 a3 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_70 a2 a3 c3 g1 g2 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_71 (a2 g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) a2 (0) (0) (0) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_34 a2 g1 g2 hz0 hz1)
  by_cases hf1 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_14 g1 g2 r2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_43 a2 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) a2 (0) (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_71_0 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_71_1 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_71_2 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_71_3 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_71 a2 g1 g2 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_72 (a2 a3 g1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 (0) (0) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_73 (a2 a3 g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) a2 a3 (0) (0) g1 g2 := by
  by_cases hf0 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_71 a2 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_58 a2 a3 g1 g2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_72 a2 a3 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_24 a3 g1 g2 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) a2 a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_73_0 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_73_1 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_73_2 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_73_3 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_73 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_74 (a2 a3 g1 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a3 (0) (0) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_67 a2 a3 g1 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_46 a2 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_11 a3 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_72 a2 a3 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a3 (0) (0) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_74_0 a2 a3 g1 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_74_1 a2 a3 g1 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_74_2 a2 a3 g1 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_74_3 a2 a3 g1 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_74 a2 a3 g1 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_75 (a2 a3 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_73 a2 a3 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_68 a2 a3 g1 g2 r1 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_74 a2 a3 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_56 a2 g1 g2 r1 r2 hz0 hz1)
  by_cases hf4 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_31 a3 g1 g2 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_75_0 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_75_1 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_75_2 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_75_3 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_75 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_76 (a2 a3 g1 g2 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 (0) (0) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_0 a3 g1 g2 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_58 a2 a3 g1 g2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_72 a2 a3 g1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_44 a2 g1 g2 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_76_1 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_76_2 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_76_3 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_76_4 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_76 a2 a3 g1 g2 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_77 (a2 a3 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_13 a3 g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_68 a2 a3 g1 g2 r1 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_74 a2 a3 g1 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_47 a2 g1 g2 r1 r2 hz0 hz1)
  by_cases hf4 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_76 a2 a3 g1 g2 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_77_0 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_77_1 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_77_2 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_77_3 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_77_4 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_77 a2 a3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_78 (a2 a3 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2 := by
  by_cases hf0 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_42 a2 g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_68 a2 a3 g1 g2 r1 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * g2 * r2)) ((g2 * r2)) ((g1 * r2)) (((-1) * g1 * r2)) ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_78_0 a2 a3 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_78_1 a2 a3 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_78_2 a2 a3 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_78_3 a2 a3 g1 g2 r1 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_78_4 a2 a3 g1 g2 r1 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_78 a2 a3 g1 g2 r1 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_79 (a2 a3 c3 g1 g2 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_32 a3 c3 g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_57 a2 c3 g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_70 a2 a3 c3 g1 g2 r1 hz0 hz1)
  by_cases hf3 : (c3 + (g1 * r2) + (g2 * r2)) = 0
  · have hs : (((-1) * g1 * r2) + ((-1) * g2 * r2)) = c3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_75 a2 a3 g1 g2 r1 r2 hz0 hz1)
  by_cases hf4 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_77 a2 a3 g1 g2 r1 r2 hz0 hz1)
  by_cases hf5 : (c3 + (g1 * r2)) = 0
  · have hs : ((-1) * g1 * r2) = c3 := by linear_combination ((-1) : K) * hf5
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_78 a2 a3 g1 g2 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) a2 a3 (0) (0) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_79_0 a2 a3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_79_1 a2 a3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_79_3 a2 a3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_79_4 a2 a3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_79 a2 a3 c3 g1 g2 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1)⟩

theorem s12_node_B1p1_80 (g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (0) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_81 (g1 g2 r0 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (0) (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_80 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 g2 (0) (0) hz0 hz1)
  have ho : ∀ iF ∈ ({2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) (0) (0) (0) (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_81_2 g1 g2 r0 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_81_3 g1 g2 r0 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_81_4 g1 g2 r0 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_81 g1 g2 r0 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_82 (g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_83 (g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_81 g1 g2 r0 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_82 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 g2 r1 (0) hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_83_0 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_83_1 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_83_2 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_83_3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_83_4 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_83 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_84 (g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_85 (a2 g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) a2 (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 (((-1) * g1)) (0) (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_80 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (a2 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_84 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) (0) (0) a2 (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_85_1 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_85_2 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_85_3 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_85_4 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_85 a2 g1 r0 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_86 (a2 g1 g2 r0 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) a2 (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 g2 (0) (0) hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_85 a2 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_81 g1 g2 r0 hz0 hz1)
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) (0) (0) a2 (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_86_1 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_86_2 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_86_3 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_86_4 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_86 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_87 (g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_88 (g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (((-1) * g1 * r0)) ((g1 * r0)) (0) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_89 (a2 g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (((-1) * g1 * r0)) ((g1 * r0)) a2 (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : (a2 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_87 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 (((-1) * g1)) (0) (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_88 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) (((-1) * g1 * r0)) ((g1 * r0)) a2 (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_89_0 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_89_1 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_89_2 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_89_3 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_89_4 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_89 a2 g1 r0 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_90 (g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r1)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 ((g1 * r1)) (0) (0) g1 (((-1) * g1)) r1 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : (r0 + r1) = 0
  · have hs : ((-1) * r0) = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_87 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_80 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r1)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_90_1 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_90_2 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_90_3 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_90_4 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_90 g1 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_91 (g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_84 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : (r0 + r1) = 0
  · have hs : ((-1) * r0) = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_87 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 (((-1) * g1)) r1 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_91_0 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_91_1 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_91_2 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_91_3 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_91 g1 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_92 (a2 g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_85 a2 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_82 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 (((-1) * g1)) r1 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : (r0 + r1) = 0
  · have hs : ((-1) * r0) = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_89 a2 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : (((-1) * a2) + (g1 * r1)) = 0
  · have hs : (g1 * r1) = a2 := by linear_combination (1 : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_90 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf5 : (a2 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a2 := by linear_combination ((-1) : K) * hf5
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_91 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_92_0 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_92_1 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_92_2 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_92_3 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_92_4 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_92 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1)⟩

theorem s12_node_B1p1_93 (g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_81 g1 g2 r0 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_90 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (((-1) * g2 * r1)) (0) (0) g1 g2 r1 (0) hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_93_0 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_93_1 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_93_2 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_93_3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_93 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_94 (a2 g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_83 g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_86 a2 g1 g2 r0 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_92 a2 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : (a2 + (g2 * r1)) = 0
  · have hs : ((-1) * g2 * r1) = a2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_93 g1 g2 r0 r1 hz0 hz1)
  by_cases hf4 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 g2 r1 (0) hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 (((-1) * g1 * r0)) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_94_0 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_94_1 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_94_3 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_94_4 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_94 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_95 (g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (0) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_96 (g1 g2 r0 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (0) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 g2 (0) (0) hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_95 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) (0) (0) (0) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_96_2 g1 g2 r0 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_96_3 g1 g2 r0 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_96_4 g1 g2 r0 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_96 g1 g2 r0 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_97 (g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (((-1) * g1 * r0)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_98 (a2 g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) a2 (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_95 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 (((-1) * g1)) (0) (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (a2 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_97 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) (0) (0) a2 (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_98_1 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_98_2 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_98_3 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_98_4 a2 g1 r0 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_98 a2 g1 r0 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_99 (a2 g1 g2 r0 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_96 g1 g2 r0 hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 g2 (0) (0) hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_98 a2 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) (0) (0) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_99_1 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_99_2 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_99_3 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_99_4 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_99 a2 g1 g2 r0 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_100 (g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_101 (g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 ((((-1) * g1 * r1) + ((-1) * g2 * r1))) (0) (0) g1 g2 r1 (0) hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_96 g1 g2 r0 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_100 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_101_0 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_101_1 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_101_2 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_101_3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_101_4 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_101 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_102 (g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_103 (g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r1)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 ((g1 * r1)) (0) (0) g1 (((-1) * g1)) r1 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_95 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (r0 + r1) = 0
  · have hs : ((-1) * r0) = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_102 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r1)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_103_1 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_103_2 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_103_3 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_103_4 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_103 g1 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_104 (g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (((-1) * g2 * r1)) (0) (0) g1 g2 r1 (0) hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_103 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_96 g1 g2 r0 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r1)) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_104_0 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_104_1 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_104_2 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_104_4 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_104 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_105 (g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 g2 r1 (0) hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_96 g1 g2 r0 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_100 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) (0) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_105_0 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_105_1 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_105_2 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_105_3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_105_4 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_105 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_106 (g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_97 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : (r0 + r1) = 0
  · have hs : ((-1) * r0) = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_102 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 (((-1) * g1)) r1 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_106_0 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_106_1 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_106_2 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_106_3 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_106 g1 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_107 (a2 g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 (((-1) * g1)) r1 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_98 a2 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_100 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : (a2 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_106 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : (((-1) * a2) + (g1 * r1)) = 0
  · have hs : (g1 * r1) = a2 := by linear_combination (1 : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_103 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_107_0 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_107_1 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_107_2 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_107_3 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_107_4 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_107 a2 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_108 (a2 g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_99 a2 g1 g2 r0 hz0 hz1)
  by_cases hf1 : (a2 + (g1 * r1) + (g2 * r1)) = 0
  · have hs : (((-1) * g1 * r1) + ((-1) * g2 * r1)) = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_101 g1 g2 r0 r1 hz0 hz1)
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 g2 r1 (0) hz0 hz1)
  by_cases hf3 : (a2 + (g2 * r1)) = 0
  · have hs : ((-1) * g2 * r1) = a2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_104 g1 g2 r0 r1 hz0 hz1)
  by_cases hf4 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_105 g1 g2 r0 r1 hz0 hz1)
  by_cases hf5 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf5
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_107 a2 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_108_0 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_108_1 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_108_2 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_108_3 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_108 a2 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1)⟩

theorem s12_node_B1p1_109 (a3 g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_110 (a3 g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (0) (0) (((-1) * g1 * r0)) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_111 (a3 g1 r0 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_112 (g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) ((g1 * r1)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_97 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) ((g1 * r1)) (0) g1 (((-1) * g1)) r1 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (r0 + r1) = 0
  · have hs : ((-1) * r0) = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_87 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) ((g1 * r1)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_112_0 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_112_1 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_112_2 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_112_3 g1 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_112 g1 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_113 (a3 g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_106 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_110 a3 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (r0 + r1) = 0
  · have hs : ((-1) * r0) = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_111 a3 g1 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : (((-1) * a3) + (g1 * r1)) = 0
  · have hs : (g1 * r1) = a3 := by linear_combination (1 : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_112 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : (a3 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a3 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_91 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf5 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf5
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) a3 (0) g1 (((-1) * g1)) r1 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_113_0 a3 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_113_1 a3 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_113_2 a3 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_113_3 a3 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_113 a3 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1)⟩

theorem s12_node_B1p1_114 (a2 a3 g1 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_109 a3 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_107 a2 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a3 (0) g1 (((-1) * g1)) r1 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : (a3 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_92 a2 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : (a2 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a2 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_113 a3 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_114_1 a2 a3 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_114_2 a2 a3 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_114_4 a2 a3 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_114 a2 a3 g1 r0 r1 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_115 (a2 a3 g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a3 (0) g1 g2 r1 (0) hz0 hz1)
  by_cases hf1 : (a3 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_94 a2 g1 g2 r0 r1 hz0 hz1)
  by_cases hf2 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_108 a2 g1 g2 r0 r1 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_114 a2 a3 g1 r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hn0 : (((-1) * a2 * a3) + (g1 * g2 * r0 * r1)) = 0
  · exact s12_nl_B1p1_115 a2 a3 g1 g2 r0 r1 hz0 hz1 hf0 hf1 hf2 hf3 hn0
  have ho : ∀ iF ∈ ({2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (0) (0) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_115_2 a2 a3 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hn0 hz0 hz1
    · exact s12_onto_B1p1_115_3 a2 a3 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hn0 hz0 hz1
    · exact s12_onto_B1p1_115_4 a2 a3 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hn0 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_115 a2 a3 g1 g2 r0 r1 hf0 hf1 hf2 hf3 hn0 hz0 hz1)⟩

theorem s12_node_B1p1_116 (g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) (0) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_117 (a2 g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) a2 (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 (((-1) * g1)) (0) r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 (0) g1 (((-1) * g1)) r0 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_116 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) a2 (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_117_1 a2 g1 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_117_2 a2 g1 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_117_3 a2 g1 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_117_4 a2 g1 r0 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_117 a2 g1 r0 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_118 (g1 g2 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (0) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 (0) r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (0) (0) g1 g2 r0 (0) hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_116 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (0) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_118_1 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_118_2 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_118_3 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_118_4 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_118 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_119 (a2 g1 g2 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 (0) g1 g2 r0 (0) hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 (0) r2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_117 a2 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_118 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_119_0 a2 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_119_1 a2 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_119_2 a2 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_119_3 a2 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_119 a2 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_120 (g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_121 (g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_118 g1 g2 r0 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (0) (0) g1 g2 r0 r1 hz0 hz1)
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_120 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_121_0 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_121_1 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_121_2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_121_3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_121 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_122 (a2 g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 (0) g1 (((-1) * g1)) r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 (((-1) * g1)) r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_117 a2 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_120 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_122_0 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_122_1 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_122_2 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_122_3 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_122_4 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_122 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_123 (a2 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_119 a2 g1 g2 r0 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 (0) g1 g2 r0 r1 hz0 hz1)
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_121 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_122 a2 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_123_0 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_123_1 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_123_3 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_123_4 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_123 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_124 (a3 g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) (0) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_125 (a2 a3 g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a3 (0) g1 (((-1) * g1)) (0) r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 a3 g1 (((-1) * g1)) r0 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_117 a2 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_124 a3 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_125_1 a2 a3 g1 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_125_3 a2 a3 g1 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_125_4 a2 a3 g1 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_125 a2 a3 g1 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_126 (a3 g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (0) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  refine Or.inl ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inr ?_
  refine Or.inl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem s12_node_B1p1_127 (a2 a3 g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 a3 g1 (((-1) * g1)) r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_122 a2 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a3 (0) g1 (((-1) * g1)) r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_125 a2 a3 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_126 a3 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_127_0 a2 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_127_1 a2 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_127_3 a2 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_127_4 a2 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_127 a2 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_128 (g1 g2 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (0) ((((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 (0) r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (0) ((((-1) * g1 * r0) + ((-1) * g2 * r0))) g1 g2 r0 (0) hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_116 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (0) ((((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_128_1 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_128_2 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_128_3 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_128_4 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_128 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_129 (g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) ((((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (0) ((((-1) * g1 * r0) + ((-1) * g2 * r0))) g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_120 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_128 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) ((((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_129_0 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_129_1 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_129_2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_129_3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_129_4 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_129 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_130 (g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g1 * r1)) (0) g1 (((-1) * g1)) r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (((-1) * g1 * r1)) (0) (0) g1 (((-1) * g1)) r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_116 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_130_0 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_130_1 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_130_2 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_130_3 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_130_4 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_130 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_131 (g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (((-1) * g1 * r1)) ((((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g1 * r1)) ((((-1) * g1 * r0) + ((-1) * g2 * r0))) g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_130 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (((-1) * g1 * r1)) (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  by_cases hf3 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_128 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (((-1) * g1 * r1)) ((((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_131_0 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_131_1 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_131_2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_131_3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_131 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_132 (a2 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 ((((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_129 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 ((((-1) * g1 * r0) + ((-1) * g2 * r0))) g1 g2 r0 r1 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_122 a2 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : (a2 + (g1 * r1)) = 0
  · have hs : ((-1) * g1 * r1) = a2 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_131 g1 g2 r0 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 ((((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl
    · exact s12_onto_B1p1_132_0 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_132_1 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_132_4 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_132 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_133 (g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) r0 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 (((-1) * g1)) (0) r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_133_1 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_133_2 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_133_3 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_133_4 g1 r0 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_133 g1 r0 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_134 (g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) r0 (((-1) * r0)) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 (((-1) * g1)) (0) r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_134_0 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_134_1 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_134_2 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_134_3 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_134_4 g1 r0 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_134 g1 r0 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_135 (g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_133 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (r0 + r1) = 0
  · have hs : ((-1) * r0) = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_134 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 (((-1) * g1)) r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_135_0 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_135_1 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_135_2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_135_3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_135_4 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_135 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_136 (g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r0)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) r0 r0 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 (((-1) * g1)) (0) r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r0)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) (((-1) * g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_136_0 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_136_1 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_136_2 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_136_3 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_136_4 g1 r0 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_136 g1 r0 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_137 (g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (((-1) * g1 * r0)) ((g1 * r0)) ((g1 * r0)) ((g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 ((g1 * r0)) ((g1 * r0)) g1 (((-1) * g1)) r0 (((-1) * r0)) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 (((-1) * g1)) (0) r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (((-1) * g1 * r0)) ((g1 * r0)) ((g1 * r0)) ((g1 * r0)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_137_0 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_137_1 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_137_2 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_137_3 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_137_4 g1 r0 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_137 g1 r0 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_138 (g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_116 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g1 * r1)) (((-1) * g1 * r1)) g1 (((-1) * g1)) r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (r0 + ((-1) * r1)) = 0
  · have hs : r0 = r1 := by linear_combination (1 : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_136 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : (r0 + r1) = 0
  · have hs : ((-1) * r0) = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_137 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (((-1) * g1 * r1)) (((-1) * g1 * r1)) (0) g1 (((-1) * g1)) r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) (((-1) * g1 * r1)) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_138_0 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_138_1 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_138_2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_138_3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_138_4 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_138 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_139 (a2 g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) a2 a2 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 a2 g1 (((-1) * g1)) r0 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : (a2 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_133 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_116 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a2 (0) g1 (((-1) * g1)) (0) r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) a2 a2 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_139_1 a2 g1 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_139_2 a2 g1 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_139_3 a2 g1 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_139_4 a2 g1 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_139 a2 g1 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_140 (a2 g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a2 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 a2 g1 (((-1) * g1)) r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_120 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : (a2 + (g1 * r0)) = 0
  · have hs : ((-1) * g1 * r0) = a2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_135 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a2 (0) g1 (((-1) * g1)) r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : (a2 + (g1 * r1)) = 0
  · have hs : ((-1) * g1 * r1) = a2 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_138 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf5 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf5
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_139 a2 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) a2 a2 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_140_0 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_140_1 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_140_2 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_140_3 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_140 a2 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1)⟩

theorem s12_node_B1p1_141 (g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (((-1) * g1 * r1)) ((((-1) * g1 * r0) + ((-1) * g1 * r1) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_128 g1 g2 r0 r2 hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (((-1) * g1 * r1)) (((-1) * g1 * r1)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g1 * r1)) ((((-1) * g1 * r0) + ((-1) * g1 * r1) + ((-1) * g2 * r0))) g1 g2 r0 r1 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_138 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (((-1) * g1 * r1)) ((((-1) * g1 * r0) + ((-1) * g1 * r1) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_141_0 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_141_1 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_141_2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_141_4 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_141 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_142 (g1 g2 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (((g1 * r0) + (g2 * r0))) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 (0) r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((g1 * r0) + (g2 * r0))) (0) g1 g2 r0 (0) hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_116 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (((g1 * r0) + (g2 * r0))) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_142_0 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_142_1 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_142_2 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_142_3 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_142_4 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_142 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_143 (g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (((g1 * r0) + (g2 * r0))) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_142 g1 g2 r0 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((g1 * r0) + (g2 * r0))) (0) g1 g2 r0 r1 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_120 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (((g1 * r0) + (g2 * r0))) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_143_0 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_143_1 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_143_2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_143_3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_143_4 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_143 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_144 (a2 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 ((a2 + ((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_129 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a2 ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 ((a2 + ((-1) * g1 * r0) + ((-1) * g2 * r0))) g1 g2 r0 r1 hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_140 a2 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf4 : (a2 + (g1 * r1)) = 0
  · have hs : ((-1) * g1 * r1) = a2 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_141 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf5 : (((-1) * a2) + (g1 * r0) + (g2 * r0)) = 0
  · have hs : ((g1 * r0) + (g2 * r0)) = a2 := by linear_combination (1 : K) * hf5
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_143 g1 g2 r0 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 ((a2 + ((-1) * g1 * r0) + ((-1) * g2 * r0))) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_144_0 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_144_2 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_144_3 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_144_4 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_144 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1)⟩

theorem s12_node_B1p1_145 (a3 g1 g2 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) a3 ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 (0) r2 hz0 hz1)
  by_cases hf1 : (a3 + (g1 * r0) + (g2 * r0)) = 0
  · have hs : (((-1) * g1 * r0) + ((-1) * g2 * r0)) = a3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_128 g1 g2 r0 r2 hz0 hz1)
  by_cases hf2 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (0) a3 g1 g2 r0 (0) hz0 hz1)
  by_cases hf3 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_124 a3 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) (0) (0) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_145_1 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_145_2 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_145_3 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_145_4 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_145 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_146 (a3 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (0) a3 g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) a3 ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_126 a3 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_145 a3 g1 g2 r0 r2 hz0 hz1)
  by_cases hf4 : (a3 + (g1 * r0) + (g2 * r0)) = 0
  · have hs : (((-1) * g1 * r0) + ((-1) * g2 * r0)) = a3 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_129 g1 g2 r0 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_146_0 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_146_1 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_146_2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_146_3 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_146_4 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_146 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_147 (a2 a3 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_123 a2 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 a3 g1 g2 r0 r1 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_127 a2 a3 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a3 ((((-1) * g1 * r2) + ((-1) * g2 * r2))) g1 g2 r1 r2 hz0 hz1)
  by_cases hf4 : (a3 + (g1 * r0) + (g2 * r0)) = 0
  · have hs : (((-1) * g1 * r0) + ((-1) * g2 * r0)) = a3 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_132 a2 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf5 : (a3 + ((-1) * a2) + (g1 * r0) + (g2 * r0)) = 0
  · have hs : (a2 + ((-1) * g1 * r0) + ((-1) * g2 * r0)) = a3 := by linear_combination ((-1) : K) * hf5
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_144 a2 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf6 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf6
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_146 a3 g1 g2 r0 r1 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) ((g2 * r2)) ((g1 * r2)) ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_147_0 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hz0 hz1
    · exact s12_onto_B1p1_147_1 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hz0 hz1
    · exact s12_onto_B1p1_147_2 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hz0 hz1
    · exact s12_onto_B1p1_147_3 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hz0 hz1
    · exact s12_onto_B1p1_147_4 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_147 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hf6 hz0 hz1)⟩

theorem s12_node_B1p1_148 (g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) ((g1 * r0)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 ((g1 * r0)) (0) g1 (((-1) * g1)) r0 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 (((-1) * g1)) (0) r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) ((g1 * r0)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_148_1 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_148_2 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_148_3 g1 r0 r2 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_148_4 g1 r0 r2 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_148 g1 r0 r2 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_149 (g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r0)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 ((g1 * r0)) (0) g1 (((-1) * g1)) r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 (((-1) * g1)) r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_148 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r0)) (0) ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_149_0 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_149_1 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_149_2 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_149_3 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_149_4 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_149 g1 r0 r1 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_150 (g1 g2 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g2 * r0)) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g2 * r0)) (0) g1 g2 r0 (0) hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_148 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 g2 (0) r2 hz0 hz1)
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g2 * r0)) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_150_1 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_150_2 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_150_3 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_150_4 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_150 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_151 (g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g2 * r0)) (0) g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_149 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) (0) (0) g1 g2 r1 r2 hz0 hz1)
  by_cases hf3 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_150 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_151_0 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_151_1 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_151_2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_151_3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_151_4 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_151 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_152 (a2 g1 g2 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 g2 (0) r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 (0) g1 g2 r0 (0) hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_117 a2 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_152_1 a2 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_152_2 a2 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_152_3 a2 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_152_4 a2 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_152 a2 g1 g2 r0 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_153 (a2 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 (0) g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : (a2 + (g2 * r0)) = 0
  · have hs : ((-1) * g2 * r0) = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_151 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_122 a2 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 (0) (0) g1 g2 r1 r2 hz0 hz1)
  by_cases hf4 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_152 a2 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 (0) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_153_0 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_153_1 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_153_2 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_153_3 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
    · exact s12_onto_B1p1_153_4 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_153 a2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hz0 hz1)⟩

theorem s12_node_B1p1_154 (a3 g1 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) ((g1 * r0)) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_148 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 ((g1 * r0)) a3 g1 (((-1) * g1)) r0 (0) hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) a3 (0) g1 (((-1) * g1)) (0) r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) (0) (0) ((g1 * r0)) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_154_1 a3 g1 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_154_2 a3 g1 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_154_3 a3 g1 r0 r2 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_154_4 a3 g1 r0 r2 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_154 a3 g1 r0 r2 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_155 (a3 g1 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : ((-1) * g1) ≠ 0) :
    S12GoodP (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r0)) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1)) := by
  by_cases hf0 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_154 a3 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 ((g1 * r0)) a3 g1 (((-1) * g1)) r0 r1 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_149 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) a3 (0) g1 (((-1) * g1)) r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  have ho : ∀ iF ∈ ({0, 1, 2, 3} : Finset (Fin 5)), S03Onto (s12Nu (0) (((-1) * g1 * r2)) ((g1 * r2)) (0) ((g1 * r1)) (((-1) * g1 * r1)) ((g1 * r0)) a3 ((g1 * r0)) (((-1) * g1 * r0)) g1 (((-1) * g1))) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_155_0 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_155_1 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_155_2 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_155_3 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_155 a3 g1 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_156 (g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g2 * r0)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_149 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) (0) g1 g2 r1 r2 hz0 hz1)
  by_cases hf3 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_150 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_156_0 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_156_1 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_156_2 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_156_3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_156_4 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_156 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_157 (a3 g1 g2 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g2 * r0)) a3 g1 g2 r0 (0) hz0 hz1)
  by_cases hf1 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_154 a3 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) a3 (0) g1 g2 (0) r2 hz0 hz1)
  by_cases hf3 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_150 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_157_1 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_157_2 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_157_3 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_157_4 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_157 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_158 (a3 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) a3 (0) g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (((-1) * g2 * r0)) a3 g1 g2 r0 r1 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_155 a3 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : (a3 + (g1 * r1) + (g2 * r1)) = 0
  · have hs : (((-1) * g1 * r1) + ((-1) * g2 * r1)) = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_156 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf4 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_151 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf5 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf5
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_157 a3 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_158_0 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_158_1 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_158_2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_158_3 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_158_4 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_158 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1)⟩

theorem s12_node_B1p1_159 (a2 a3 g1 g2 r0 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 a3 g1 g2 r0 (0) hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a3 (0) g1 g2 (0) r2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_125 a2 a3 g1 r0 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_152 a2 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_159_1 a2 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_159_2 a2 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_159_3 a2 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
    · exact s12_onto_B1p1_159_4 a2 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_159 a2 a3 g1 g2 r0 r2 hf0 hf1 hf2 hf3 hz0 hz1)⟩

theorem s12_node_B1p1_160 (a2 a3 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 a3 g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a3 (0) g1 g2 r1 r2 hz0 hz1)
  by_cases hf2 : (g1 + g2) = 0
  · have hs : ((-1) * g1) = g2 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_127 a2 a3 g1 r0 r1 r2 hz0 (fun h0 ↦ hz0 (by linear_combination (-1 : K) * h0)))
  by_cases hf3 : a3 = 0
  · have hs : 0 = a3 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_153 a2 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf4 : (a2 + (g2 * r0)) = 0
  · have hs : ((-1) * g2 * r0) = a2 := by linear_combination ((-1) : K) * hf4
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_158 a3 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf5 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf5
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_159 a2 a3 g1 g2 r0 r2 hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_160_0 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_160_1 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_160_2 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_160_3 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
    · exact s12_onto_B1p1_160_4 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_160 a2 a3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hf4 hf5 hz0 hz1)⟩

theorem s12_node_B1p1_161 (a3 c3 g1 g2 r0 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 (0) (0) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (0) a3 g1 g2 r0 (0) hz0 hz1)
  by_cases hf1 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) a3 c3 g1 g2 (0) (0) hz0 hz1)
  have ho : ∀ iF ∈ ({1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 (0) (0) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_161_1 a3 c3 g1 g2 r0 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_161_2 a3 c3 g1 g2 r0 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_161_3 a3 c3 g1 g2 r0 hf0 hf1 hz0 hz1
    · exact s12_onto_B1p1_161_4 a3 c3 g1 g2 r0 hf0 hf1 hz0 hz1
  exact Or.inr ⟨_, singKill_of_supp ho (by decide) (by decide)
    (s12_cert_B1p1_161 a3 c3 g1 g2 r0 hf0 hf1 hz0 hz1)⟩

theorem s12_node_B1p1_162 (a3 c3 g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 (0) a3 g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : r1 = 0
  · have hs : 0 = r1 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_161 a3 c3 g1 g2 r0 hz0 hz1)
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 (0) a3 c3 g1 g2 r1 (0) hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_162_0 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_162_1 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_162_2 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_162_3 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_162_4 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_162 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_163 (a2 a3 c3 g1 g2 r0 r1 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_115 a2 a3 g1 g2 r0 r1 hz0 hz1)
  by_cases hf1 : a2 = 0
  · have hs : 0 = a2 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_162 a3 c3 g1 g2 r0 r1 hz0 hz1)
  by_cases hf2 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a3 c3 g1 g2 r1 (0) hz0 hz1)
  have ho : ∀ iF ∈ ({0, 1, 2, 3, 4} : Finset (Fin 5)), S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_163_0 a2 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_163_1 a2 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_163_2 a2 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_163_3 a2 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
    · exact s12_onto_B1p1_163_4 a2 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_163 a2 a3 c3 g1 g2 r0 r1 hf0 hf1 hf2 hz0 hz1)⟩

theorem s12_node_B1p1_999 (a2 a3 c3 g1 g2 r0 r1 r2 : K) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S12GoodP ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2 := by
  by_cases hf0 : r0 = 0
  · have hs : 0 = r0 := by linear_combination ((-1) : K) * hf0
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_79 a2 a3 c3 g1 g2 r1 r2 hz0 hz1)
  by_cases hf1 : (c3 + (g1 * r2) + (g2 * r2)) = 0
  · have hs : (((-1) * g1 * r2) + ((-1) * g2 * r2)) = c3 := by linear_combination ((-1) : K) * hf1
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_147 a2 a3 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf2 : c3 = 0
  · have hs : 0 = c3 := by linear_combination ((-1) : K) * hf2
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_160 a2 a3 g1 g2 r0 r1 r2 hz0 hz1)
  by_cases hf3 : r2 = 0
  · have hs : 0 = r2 := by linear_combination ((-1) : K) * hf3
    subst hs
    exact S12GoodP_congr (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (s12_node_B1p1_163 a2 a3 c3 g1 g2 r0 r1 hz0 hz1)
  by_cases hn0 : ((c3 * r0) + ((-1) * a3 * r2)) = 0
  · exact s12_nl_B1p1_999 a2 a3 c3 g1 g2 r0 r1 r2 hz0 hz1 hf0 hf1 hf2 hf3 hn0
  have ho : ∀ iF ∈ ({0, 1, 2, 4} : Finset (Fin 5)), S03Onto (s12Nu ((((-1) * c3) + ((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) c3 ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) iF := by
    intro iF hiF
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiF
    rcases hiF with rfl | rfl | rfl | rfl
    · exact s12_onto_B1p1_999_0 a2 a3 c3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hn0 hz0 hz1
    · exact s12_onto_B1p1_999_1 a2 a3 c3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hn0 hz0 hz1
    · exact s12_onto_B1p1_999_2 a2 a3 c3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hn0 hz0 hz1
    · exact s12_onto_B1p1_999_4 a2 a3 c3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hn0 hz0 hz1
  exact Or.inr ⟨_, singKill_of_noInv ho
    (s12_cert_B1p1_999 a2 a3 c3 g1 g2 r0 r1 r2 hf0 hf1 hf2 hf3 hn0 hz0 hz1)⟩


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
