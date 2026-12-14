module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart1_Init5_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (400, (0, 4, 19, 20)),
  (401, (1, 8, 9, 11)),
  (402, (0, 8, 22, 23)),
  (403, (1, 15, 16, 20)),
  (404, (0, 15, 22, 23)),
  (405, (1, 1, 9, 11)),
  (406, (0, 4, 12, 13)),
  (407, (0, 8, 12, 14)),
  (408, (0, 15, 19, 20)),
  (409, (0, 2, 3, 25)),
  (410, (1, 2, 6, 23)),
  (411, (2, 8, 12, 18)),
  (412, (3, 7, 8, 22)),
  (413, (0, 1, 12, 19)),
  (414, (1, 2, 9, 16)),
  (415, (3, 3, 6, 15))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart1_Init5_sub0 = true := by decide +kernel

def _p_Chart1_Init5_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (416, (3, 3, 5, 15)),
  (417, (0, 1, 12, 22)),
  (418, (3, 5, 6, 15)),
  (419, (0, 1, 19, 22)),
  (420, (2, 8, 16, 17)),
  (421, (1, 3, 9, 16)),
  (422, (3, 3, 6, 16)),
  (423, (3, 5, 6, 16)),
  (424, (2, 9, 16, 17)),
  (425, (0, 5, 12, 19)),
  (426, (3, 3, 5, 17)),
  (427, (0, 6, 12, 22)),
  (428, (3, 5, 6, 17)),
  (429, (0, 5, 19, 22)),
  (430, (2, 10, 16, 17)),
  (431, (3, 3, 5, 12))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart1_Init5_sub1 = true := by decide +kernel

def _p_Chart1_Init5_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (432, (3, 3, 5, 21)),
  (433, (3, 3, 6, 13)),
  (434, (3, 5, 6, 18)),
  (435, (2, 11, 16, 17)),
  (436, (0, 10, 12, 22)),
  (437, (0, 9, 19, 22)),
  (438, (1, 9, 16, 24)),
  (439, (0, 12, 16, 22)),
  (440, (0, 12, 19, 24)),
  (441, (0, 12, 20, 22)),
  (442, (0, 13, 19, 22)),
  (443, (0, 17, 19, 22)),
  (444, (2, 3, 4, 17)),
  (445, (2, 3, 4, 16)),
  (446, (1, 4, 9, 22)),
  (447, (1, 4, 16, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart1_Init5_sub2 = true := by decide +kernel

def _p_Chart1_Init5_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (448, (1, 3, 16, 22)),
  (449, (2, 3, 16, 21)),
  (450, (2, 3, 17, 23)),
  (451, (1, 9, 20, 22)),
  (452, (1, 11, 16, 22)),
  (453, (0, 1, 4, 19)),
  (454, (1, 1, 2, 16)),
  (455, (2, 1, 3, 4)),
  (456, (2, 2, 3, 8)),
  (457, (2, 1, 4, 16)),
  (458, (2, 2, 4, 17)),
  (459, (3, 1, 3, 15)),
  (460, (3, 2, 3, 15)),
  (461, (0, 1, 8, 22)),
  (462, (1, 4, 8, 9)),
  (463, (1, 4, 8, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart1_Init5_sub3 = true := by decide +kernel

def _p_Chart1_Init5_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (464, (3, 4, 5, 15)),
  (465, (0, 1, 15, 22)),
  (466, (1, 4, 15, 16)),
  (467, (1, 4, 15, 22)),
  (468, (2, 8, 15, 16)),
  (469, (2, 1, 3, 5)),
  (470, (2, 1, 3, 6)),
  (471, (1, 1, 3, 16)),
  (472, (3, 1, 3, 17)),
  (473, (2, 1, 3, 19)),
  (474, (2, 1, 3, 24)),
  (475, (2, 1, 9, 16)),
  (476, (1, 1, 12, 16)),
  (477, (2, 2, 3, 5)),
  (478, (2, 2, 9, 17)),
  (479, (3, 2, 3, 16))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart1_Init5_sub4 = true := by decide +kernel

def initChunk5 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart1_Init5_sub0 ++ _p_Chart1_Init5_sub1 ++ _p_Chart1_Init5_sub2 ++ _p_Chart1_Init5_sub3 ++ _p_Chart1_Init5_sub4

theorem init5_ok : checkInitChunk bank initChunk5 = true := by
  unfold initChunk5 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
