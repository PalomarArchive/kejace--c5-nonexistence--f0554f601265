module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart0_Init4_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (320, (1, 3, 7, 7)),
  (321, (2, 9, 13, 13)),
  (322, (1, 5, 14, 14)),
  (323, (3, 9, 23, 23)),
  (324, (1, 5, 21, 21)),
  (325, (2, 9, 25, 25)),
  (326, (0, 6, 7, 7)),
  (327, (0, 6, 11, 11)),
  (328, (2, 10, 14, 14)),
  (329, (0, 6, 18, 18)),
  (330, (3, 10, 24, 24)),
  (331, (2, 6, 25, 25)),
  (332, (0, 7, 7, 10)),
  (333, (1, 7, 7, 13)),
  (334, (0, 7, 7, 13)),
  (335, (0, 7, 7, 16))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart0_Init4_sub0 = true := by decide +kernel

def _p_Chart0_Init4_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (336, (1, 7, 7, 18)),
  (337, (0, 7, 7, 20)),
  (338, (0, 7, 7, 24)),
  (339, (0, 9, 11, 11)),
  (340, (1, 10, 14, 14)),
  (341, (0, 9, 18, 18)),
  (342, (1, 12, 21, 21)),
  (343, (3, 19, 25, 25)),
  (344, (0, 11, 11, 13)),
  (345, (0, 11, 11, 16)),
  (346, (2, 13, 13, 20)),
  (347, (0, 11, 11, 23)),
  (348, (1, 14, 14, 19)),
  (349, (2, 14, 14, 24)),
  (350, (1, 14, 14, 24)),
  (351, (0, 16, 18, 18))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart0_Init4_sub1 = true := by decide +kernel

def _p_Chart0_Init4_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (352, (1, 19, 21, 21)),
  (353, (2, 22, 25, 25)),
  (354, (0, 18, 18, 21)),
  (355, (0, 18, 18, 24)),
  (356, (1, 21, 21, 25)),
  (357, (2, 1, 3, 11)),
  (358, (1, 1, 16, 20)),
  (359, (2, 2, 3, 11)),
  (360, (0, 4, 19, 20)),
  (361, (1, 8, 9, 11)),
  (362, (0, 8, 22, 23)),
  (363, (1, 15, 16, 20)),
  (364, (0, 15, 22, 23)),
  (365, (1, 1, 9, 11)),
  (366, (0, 4, 12, 13)),
  (367, (0, 8, 12, 14))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart0_Init4_sub2 = true := by decide +kernel

def _p_Chart0_Init4_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (368, (0, 15, 19, 20)),
  (369, (0, 2, 3, 25)),
  (370, (1, 2, 6, 23)),
  (371, (2, 8, 12, 18)),
  (372, (3, 7, 8, 22)),
  (373, (0, 1, 12, 19)),
  (374, (1, 2, 9, 16)),
  (375, (3, 3, 6, 15)),
  (376, (3, 3, 5, 15)),
  (377, (0, 1, 12, 22)),
  (378, (3, 5, 6, 15)),
  (379, (0, 1, 19, 22)),
  (380, (2, 8, 16, 17)),
  (381, (1, 3, 9, 16)),
  (382, (3, 3, 6, 16)),
  (383, (3, 5, 6, 16))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart0_Init4_sub3 = true := by decide +kernel

def _p_Chart0_Init4_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (384, (2, 9, 16, 17)),
  (385, (0, 5, 12, 19)),
  (386, (3, 3, 5, 17)),
  (387, (0, 6, 12, 22)),
  (388, (3, 5, 6, 17)),
  (389, (0, 5, 19, 22)),
  (390, (2, 10, 16, 17)),
  (391, (3, 3, 5, 12)),
  (392, (3, 3, 5, 21)),
  (393, (3, 3, 6, 13)),
  (394, (3, 5, 6, 18)),
  (395, (2, 11, 16, 17)),
  (396, (0, 10, 12, 22)),
  (397, (0, 9, 19, 22)),
  (398, (1, 9, 16, 24)),
  (399, (0, 12, 16, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart0_Init4_sub4 = true := by decide +kernel

def initChunk4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart0_Init4_sub0 ++ _p_Chart0_Init4_sub1 ++ _p_Chart0_Init4_sub2 ++ _p_Chart0_Init4_sub3 ++ _p_Chart0_Init4_sub4

theorem init4_ok : checkInitChunk bank initChunk4 = true := by
  unfold initChunk4 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
