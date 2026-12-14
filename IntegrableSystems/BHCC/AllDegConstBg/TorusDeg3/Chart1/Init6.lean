module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart1_Init6_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (480, (1, 5, 8, 22)),
  (481, (1, 5, 8, 9)),
  (482, (3, 4, 5, 16)),
  (483, (1, 1, 16, 19)),
  (484, (2, 1, 16, 22)),
  (485, (1, 1, 16, 24)),
  (486, (1, 5, 15, 22)),
  (487, (1, 5, 15, 16)),
  (488, (2, 5, 15, 16)),
  (489, (2, 2, 3, 10)),
  (490, (0, 4, 6, 19)),
  (491, (2, 2, 3, 19)),
  (492, (2, 2, 3, 23)),
  (493, (2, 2, 6, 17)),
  (494, (3, 4, 5, 17)),
  (495, (0, 4, 16, 19))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart1_Init6_sub0 = true := by decide +kernel

def _p_Chart1_Init6_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (496, (2, 2, 17, 22)),
  (497, (0, 4, 19, 23)),
  (498, (2, 6, 15, 16)),
  (499, (3, 4, 5, 18)),
  (500, (2, 7, 15, 16)),
  (501, (1, 8, 9, 12)),
  (502, (0, 8, 9, 22)),
  (503, (1, 8, 12, 22)),
  (504, (0, 8, 17, 22)),
  (505, (1, 8, 17, 22)),
  (506, (0, 8, 20, 22)),
  (507, (0, 9, 15, 22)),
  (508, (1, 12, 15, 22)),
  (509, (1, 13, 15, 22)),
  (510, (1, 15, 16, 19)),
  (511, (0, 15, 16, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart1_Init6_sub1 = true := by decide +kernel

def _p_Chart1_Init6_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (512, (1, 15, 19, 22)),
  (513, (0, 1, 4, 12)),
  (514, (1, 1, 2, 9)),
  (515, (3, 1, 5, 15)),
  (516, (3, 2, 6, 15)),
  (517, (0, 2, 8, 12)),
  (518, (3, 4, 6, 15)),
  (519, (0, 2, 15, 19)),
  (520, (2, 8, 15, 17)),
  (521, (1, 1, 9, 10)),
  (522, (1, 1, 9, 19)),
  (523, (3, 1, 5, 12)),
  (524, (1, 1, 9, 24)),
  (525, (3, 2, 6, 16)),
  (526, (3, 4, 6, 16)),
  (527, (2, 5, 15, 17))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart1_Init6_sub2 = true := by decide +kernel

def _p_Chart1_Init6_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (528, (0, 4, 10, 12)),
  (529, (3, 2, 6, 12)),
  (530, (0, 4, 12, 24)),
  (531, (0, 5, 8, 12)),
  (532, (3, 4, 6, 17)),
  (533, (0, 6, 15, 19)),
  (534, (2, 10, 15, 17)),
  (535, (3, 4, 6, 18)),
  (536, (2, 7, 15, 17)),
  (537, (0, 2, 7, 12)),
  (538, (0, 1, 11, 12)),
  (539, (2, 8, 13, 16)),
  (540, (1, 2, 9, 14)),
  (541, (2, 4, 14, 17)),
  (542, (3, 5, 8, 23)),
  (543, (3, 6, 15, 24))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart1_Init6_sub3 = true := by decide +kernel

def _p_Chart1_Init6_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (544, (3, 6, 15, 25)),
  (545, (0, 2, 18, 19)),
  (546, (1, 2, 16, 21)),
  (547, (0, 1, 7, 19)),
  (548, (3, 5, 8, 25)),
  (549, (0, 0, 0, 1)),
  (550, (1, 0, 0, 2)),
  (551, (2, 0, 0, 4)),
  (552, (3, 0, 0, 15)),
  (553, (0, 1, 8, 19)),
  (554, (0, 1, 12, 15)),
  (555, (1, 4, 8, 16)),
  (556, (1, 4, 9, 15)),
  (557, (3, 3, 4, 15)),
  (558, (0, 1, 4, 22)),
  (559, (0, 0, 1, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart1_Init6_sub4 = true := by decide +kernel

def initChunk6 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart1_Init6_sub0 ++ _p_Chart1_Init6_sub1 ++ _p_Chart1_Init6_sub2 ++ _p_Chart1_Init6_sub3 ++ _p_Chart1_Init6_sub4

theorem init6_ok : checkInitChunk bank initChunk6 = true := by
  unfold initChunk6 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
