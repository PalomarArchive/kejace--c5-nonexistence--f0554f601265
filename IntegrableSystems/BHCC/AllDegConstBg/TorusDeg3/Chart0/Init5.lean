module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart0_Init5_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (400, (0, 12, 19, 24)),
  (401, (0, 12, 20, 22)),
  (402, (0, 13, 19, 22)),
  (403, (0, 17, 19, 22)),
  (404, (2, 3, 4, 17)),
  (405, (2, 3, 4, 16)),
  (406, (1, 4, 9, 22)),
  (407, (1, 4, 16, 22)),
  (408, (1, 3, 16, 22)),
  (409, (2, 3, 16, 21)),
  (410, (2, 3, 17, 23)),
  (411, (1, 9, 20, 22)),
  (412, (1, 11, 16, 22)),
  (413, (0, 1, 4, 19)),
  (414, (1, 1, 2, 16)),
  (415, (2, 1, 3, 4))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart0_Init5_sub0 = true := by decide +kernel

def _p_Chart0_Init5_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (416, (2, 2, 3, 8)),
  (417, (2, 1, 4, 16)),
  (418, (2, 2, 4, 17)),
  (419, (3, 1, 3, 15)),
  (420, (3, 2, 3, 15)),
  (421, (0, 1, 8, 22)),
  (422, (1, 4, 8, 9)),
  (423, (1, 4, 8, 22)),
  (424, (3, 4, 5, 15)),
  (425, (0, 1, 15, 22)),
  (426, (1, 4, 15, 16)),
  (427, (1, 4, 15, 22)),
  (428, (2, 8, 15, 16)),
  (429, (2, 1, 3, 5)),
  (430, (2, 1, 3, 6)),
  (431, (1, 1, 3, 16))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart0_Init5_sub1 = true := by decide +kernel

def _p_Chart0_Init5_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (432, (3, 1, 3, 17)),
  (433, (2, 1, 3, 19)),
  (434, (2, 1, 3, 24)),
  (435, (2, 1, 9, 16)),
  (436, (1, 1, 12, 16)),
  (437, (2, 2, 3, 5)),
  (438, (2, 2, 9, 17)),
  (439, (3, 2, 3, 16)),
  (440, (1, 5, 8, 22)),
  (441, (1, 5, 8, 9)),
  (442, (3, 4, 5, 16)),
  (443, (1, 1, 16, 19)),
  (444, (2, 1, 16, 22)),
  (445, (1, 1, 16, 24)),
  (446, (1, 5, 15, 22)),
  (447, (1, 5, 15, 16))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart0_Init5_sub2 = true := by decide +kernel

def _p_Chart0_Init5_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (448, (2, 5, 15, 16)),
  (449, (2, 2, 3, 10)),
  (450, (0, 4, 6, 19)),
  (451, (2, 2, 3, 19)),
  (452, (2, 2, 3, 23)),
  (453, (2, 2, 6, 17)),
  (454, (3, 4, 5, 17)),
  (455, (0, 4, 16, 19)),
  (456, (2, 2, 17, 22)),
  (457, (0, 4, 19, 23)),
  (458, (2, 6, 15, 16)),
  (459, (3, 4, 5, 18)),
  (460, (2, 7, 15, 16)),
  (461, (1, 8, 9, 12)),
  (462, (0, 8, 9, 22)),
  (463, (1, 8, 12, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart0_Init5_sub3 = true := by decide +kernel

def _p_Chart0_Init5_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (464, (0, 8, 17, 22)),
  (465, (1, 8, 17, 22)),
  (466, (0, 8, 20, 22)),
  (467, (0, 9, 15, 22)),
  (468, (1, 12, 15, 22)),
  (469, (1, 13, 15, 22)),
  (470, (1, 15, 16, 19)),
  (471, (0, 15, 16, 22)),
  (472, (1, 15, 19, 22)),
  (473, (0, 1, 4, 12)),
  (474, (1, 1, 2, 9)),
  (475, (3, 1, 5, 15)),
  (476, (3, 2, 6, 15)),
  (477, (0, 2, 8, 12)),
  (478, (3, 4, 6, 15)),
  (479, (0, 2, 15, 19))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart0_Init5_sub4 = true := by decide +kernel

def initChunk5 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart0_Init5_sub0 ++ _p_Chart0_Init5_sub1 ++ _p_Chart0_Init5_sub2 ++ _p_Chart0_Init5_sub3 ++ _p_Chart0_Init5_sub4

theorem init5_ok : checkInitChunk bank initChunk5 = true := by
  unfold initChunk5 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
