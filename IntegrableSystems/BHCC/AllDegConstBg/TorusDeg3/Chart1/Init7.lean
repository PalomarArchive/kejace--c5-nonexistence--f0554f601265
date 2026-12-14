module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart1_Init7_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (560, (1, 0, 2, 16)),
  (561, (1, 0, 4, 22)),
  (562, (2, 0, 3, 4)),
  (563, (2, 0, 3, 5)),
  (564, (2, 0, 3, 10)),
  (565, (3, 0, 3, 15)),
  (566, (1, 0, 5, 16)),
  (567, (3, 0, 3, 17)),
  (568, (0, 0, 5, 22)),
  (569, (2, 0, 8, 16)),
  (570, (2, 0, 5, 16)),
  (571, (0, 0, 9, 22)),
  (572, (1, 0, 12, 16)),
  (573, (1, 0, 12, 22)),
  (574, (1, 0, 16, 17)),
  (575, (0, 0, 16, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart1_Init7_sub0 = true := by decide +kernel

def _p_Chart1_Init7_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (576, (1, 0, 19, 22)),
  (577, (0, 0, 2, 12)),
  (578, (0, 0, 1, 19)),
  (579, (1, 0, 2, 9)),
  (580, (2, 0, 8, 17)),
  (581, (0, 0, 10, 12)),
  (582, (3, 0, 5, 8)),
  (583, (0, 0, 9, 19)),
  (584, (3, 0, 6, 8)),
  (585, (2, 0, 6, 17)),
  (586, (0, 3, 9, 10)),
  (587, (3, 7, 9, 10)),
  (588, (2, 5, 6, 18)),
  (589, (2, 5, 18, 19)),
  (590, (1, 5, 19, 23)),
  (591, (1, 10, 17, 23))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart1_Init7_sub1 = true := by decide +kernel

def _p_Chart1_Init7_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (592, (0, 10, 17, 25)),
  (593, (3, 7, 9, 12)),
  (594, (1, 5, 12, 23)),
  (595, (3, 7, 10, 12)),
  (596, (0, 6, 10, 25)),
  (597, (2, 6, 18, 19)),
  (598, (0, 6, 17, 25)),
  (599, (0, 1, 3, 12)),
  (600, (0, 2, 3, 19)),
  (601, (1, 4, 6, 9)),
  (602, (1, 2, 6, 16)),
  (603, (1, 2, 6, 22)),
  (604, (2, 3, 4, 12)),
  (605, (2, 8, 12, 16)),
  (606, (2, 8, 12, 17)),
  (607, (3, 5, 8, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart1_Init7_sub2 = true := by decide +kernel

def _p_Chart1_Init7_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (608, (3, 6, 15, 22)),
  (609, (0, 2, 3, 22)),
  (610, (3, 3, 15, 22)),
  (611, (0, 1, 8, 15)),
  (612, (1, 4, 8, 15)),
  (613, (2, 1, 2, 8)),
  (614, (3, 1, 2, 15)),
  (615, (1, 0, 1, 2)),
  (616, (1, 0, 1, 3)),
  (617, (2, 0, 1, 8)),
  (618, (2, 0, 1, 9)),
  (619, (0, 0, 1, 15)),
  (620, (3, 0, 1, 16)),
  (621, (1, 0, 4, 15)),
  (622, (2, 0, 4, 15)),
  (623, (0, 0, 15, 16))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart1_Init7_sub3 = true := by decide +kernel

def _p_Chart1_Init7_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (624, (1, 0, 15, 19)),
  (625, (2, 0, 15, 19)),
  (626, (0, 0, 4, 5)),
  (627, (1, 0, 4, 8)),
  (628, (2, 0, 2, 6)),
  (629, (3, 0, 2, 17)),
  (630, (0, 0, 8, 10)),
  (631, (1, 0, 8, 10)),
  (632, (3, 0, 4, 19)),
  (633, (2, 3, 5, 6)),
  (634, (1, 12, 19, 22)),
  (635, (1, 3, 16, 17)),
  (636, (2, 9, 16, 22)),
  (637, (0, 3, 5, 7)),
  (638, (2, 5, 12, 13)),
  (639, (0, 3, 16, 18))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart1_Init7_sub4 = true := by decide +kernel

def initChunk7 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart1_Init7_sub0 ++ _p_Chart1_Init7_sub1 ++ _p_Chart1_Init7_sub2 ++ _p_Chart1_Init7_sub3 ++ _p_Chart1_Init7_sub4

theorem init7_ok : checkInitChunk bank initChunk7 = true := by
  unfold initChunk7 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
