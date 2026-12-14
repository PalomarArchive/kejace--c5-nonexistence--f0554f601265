module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart1_Init4_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (320, (1, 15, 15, 19)),
  (321, (0, 15, 17, 17)),
  (322, (2, 15, 19, 19)),
  (323, (0, 11, 23, 24)),
  (324, (2, 1, 5, 5)),
  (325, (3, 7, 9, 21)),
  (326, (2, 9, 18, 21)),
  (327, (1, 5, 23, 24)),
  (328, (3, 7, 10, 20)),
  (329, (2, 10, 18, 20)),
  (330, (0, 5, 24, 25)),
  (331, (3, 7, 11, 19)),
  (332, (2, 11, 18, 19)),
  (333, (1, 12, 18, 23)),
  (334, (0, 10, 20, 25)),
  (335, (1, 11, 19, 23))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart1_Init4_sub0 = true := by decide +kernel

def _p_Chart1_Init4_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (336, (1, 13, 17, 23)),
  (337, (0, 14, 16, 25)),
  (338, (2, 2, 8, 18)),
  (339, (2, 1, 4, 18)),
  (340, (3, 1, 7, 15)),
  (341, (3, 2, 7, 15)),
  (342, (3, 7, 8, 8)),
  (343, (1, 4, 8, 23)),
  (344, (1, 1, 2, 23)),
  (345, (3, 4, 7, 15)),
  (346, (0, 2, 2, 25)),
  (347, (0, 1, 4, 25)),
  (348, (0, 1, 8, 25)),
  (349, (1, 4, 15, 23)),
  (350, (2, 8, 15, 18)),
  (351, (0, 2, 15, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart1_Init4_sub1 = true := by decide +kernel

def _p_Chart1_Init4_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (352, (0, 1, 7, 7)),
  (353, (0, 1, 11, 11)),
  (354, (2, 4, 13, 13)),
  (355, (1, 2, 14, 14)),
  (356, (0, 2, 18, 18)),
  (357, (1, 2, 21, 21)),
  (358, (3, 8, 24, 24)),
  (359, (2, 8, 25, 25)),
  (360, (1, 3, 7, 7)),
  (361, (2, 9, 13, 13)),
  (362, (1, 5, 14, 14)),
  (363, (3, 9, 23, 23)),
  (364, (1, 5, 21, 21)),
  (365, (2, 9, 25, 25)),
  (366, (0, 6, 7, 7)),
  (367, (0, 6, 11, 11))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart1_Init4_sub2 = true := by decide +kernel

def _p_Chart1_Init4_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (368, (2, 10, 14, 14)),
  (369, (0, 6, 18, 18)),
  (370, (3, 10, 24, 24)),
  (371, (2, 6, 25, 25)),
  (372, (0, 7, 7, 10)),
  (373, (1, 7, 7, 13)),
  (374, (0, 7, 7, 13)),
  (375, (0, 7, 7, 16)),
  (376, (1, 7, 7, 18)),
  (377, (0, 7, 7, 20)),
  (378, (0, 7, 7, 24)),
  (379, (0, 9, 11, 11)),
  (380, (1, 10, 14, 14)),
  (381, (0, 9, 18, 18)),
  (382, (1, 12, 21, 21)),
  (383, (3, 19, 25, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart1_Init4_sub3 = true := by decide +kernel

def _p_Chart1_Init4_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (384, (0, 11, 11, 13)),
  (385, (0, 11, 11, 16)),
  (386, (2, 13, 13, 20)),
  (387, (0, 11, 11, 23)),
  (388, (1, 14, 14, 19)),
  (389, (2, 14, 14, 24)),
  (390, (1, 14, 14, 24)),
  (391, (0, 16, 18, 18)),
  (392, (1, 19, 21, 21)),
  (393, (2, 22, 25, 25)),
  (394, (0, 18, 18, 21)),
  (395, (0, 18, 18, 24)),
  (396, (1, 21, 21, 25)),
  (397, (2, 1, 3, 11)),
  (398, (1, 1, 16, 20)),
  (399, (2, 2, 3, 11))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart1_Init4_sub4 = true := by decide +kernel

def initChunk4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart1_Init4_sub0 ++ _p_Chart1_Init4_sub1 ++ _p_Chart1_Init4_sub2 ++ _p_Chart1_Init4_sub3 ++ _p_Chart1_Init4_sub4

theorem init4_ok : checkInitChunk bank initChunk4 = true := by
  unfold initChunk4 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
