module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart0_Init7_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (560, (0, 1, 3, 12)),
  (561, (0, 2, 3, 19)),
  (562, (1, 4, 6, 9)),
  (563, (1, 2, 6, 16)),
  (564, (1, 2, 6, 22)),
  (565, (2, 3, 4, 12)),
  (566, (2, 8, 12, 16)),
  (567, (2, 8, 12, 17)),
  (568, (3, 5, 8, 22)),
  (569, (3, 6, 15, 22)),
  (570, (0, 2, 3, 22)),
  (571, (3, 3, 15, 22)),
  (572, (0, 1, 8, 15)),
  (573, (1, 4, 8, 15)),
  (574, (2, 1, 2, 8)),
  (575, (3, 1, 2, 15))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart0_Init7_sub0 = true := by decide +kernel

def _p_Chart0_Init7_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (576, (1, 0, 1, 2)),
  (577, (1, 0, 1, 3)),
  (578, (2, 0, 1, 8)),
  (579, (2, 0, 1, 9)),
  (580, (0, 0, 1, 15)),
  (581, (3, 0, 1, 16)),
  (582, (1, 0, 4, 15)),
  (583, (2, 0, 4, 15)),
  (584, (0, 0, 15, 16)),
  (585, (1, 0, 15, 19)),
  (586, (2, 0, 15, 19)),
  (587, (0, 0, 4, 5)),
  (588, (1, 0, 4, 8)),
  (589, (2, 0, 2, 6)),
  (590, (3, 0, 2, 17)),
  (591, (0, 0, 8, 10))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart0_Init7_sub1 = true := by decide +kernel

def _p_Chart0_Init7_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (592, (1, 0, 8, 10)),
  (593, (3, 0, 4, 19)),
  (594, (2, 3, 5, 6)),
  (595, (1, 12, 19, 22)),
  (596, (1, 3, 16, 17)),
  (597, (2, 9, 16, 22)),
  (598, (0, 3, 5, 7)),
  (599, (2, 5, 12, 13)),
  (600, (0, 3, 16, 18)),
  (601, (1, 6, 19, 21)),
  (602, (2, 12, 22, 25)),
  (603, (1, 6, 10, 14))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart0_Init7_sub2 = true := by decide +kernel

def initChunk7 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart0_Init7_sub0 ++ _p_Chart0_Init7_sub1 ++ _p_Chart0_Init7_sub2

theorem init7_ok : checkInitChunk bank initChunk7 = true := by
  unfold initChunk7 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
