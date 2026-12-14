module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart0_Init6_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (480, (2, 8, 15, 17)),
  (481, (1, 1, 9, 10)),
  (482, (1, 1, 9, 19)),
  (483, (3, 1, 5, 12)),
  (484, (1, 1, 9, 24)),
  (485, (3, 2, 6, 16)),
  (486, (3, 4, 6, 16)),
  (487, (2, 5, 15, 17)),
  (488, (0, 4, 10, 12)),
  (489, (3, 2, 6, 12)),
  (490, (0, 4, 12, 24)),
  (491, (0, 5, 8, 12)),
  (492, (3, 4, 6, 17)),
  (493, (0, 6, 15, 19)),
  (494, (2, 10, 15, 17)),
  (495, (3, 4, 6, 18))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart0_Init6_sub0 = true := by decide +kernel

def _p_Chart0_Init6_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (496, (2, 7, 15, 17)),
  (497, (0, 2, 7, 12)),
  (498, (0, 1, 11, 12)),
  (499, (2, 8, 13, 16)),
  (500, (1, 2, 9, 14)),
  (501, (2, 4, 14, 17)),
  (502, (3, 5, 8, 23)),
  (503, (3, 6, 15, 24)),
  (504, (3, 6, 15, 25)),
  (505, (0, 2, 18, 19)),
  (506, (1, 2, 16, 21)),
  (507, (0, 1, 7, 19)),
  (508, (3, 5, 8, 25)),
  (509, (0, 0, 0, 1)),
  (510, (1, 0, 0, 2)),
  (511, (2, 0, 0, 4))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart0_Init6_sub1 = true := by decide +kernel

def _p_Chart0_Init6_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (512, (3, 0, 0, 15)),
  (513, (0, 1, 8, 19)),
  (514, (0, 1, 12, 15)),
  (515, (1, 4, 8, 16)),
  (516, (1, 4, 9, 15)),
  (517, (3, 3, 4, 15)),
  (518, (0, 1, 4, 22)),
  (519, (0, 0, 1, 22)),
  (520, (1, 0, 2, 16)),
  (521, (1, 0, 4, 22)),
  (522, (2, 0, 3, 4)),
  (523, (2, 0, 3, 5)),
  (524, (2, 0, 3, 10)),
  (525, (3, 0, 3, 15)),
  (526, (1, 0, 5, 16)),
  (527, (3, 0, 3, 17))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart0_Init6_sub2 = true := by decide +kernel

def _p_Chart0_Init6_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (528, (0, 0, 5, 22)),
  (529, (2, 0, 8, 16)),
  (530, (2, 0, 5, 16)),
  (531, (0, 0, 9, 22)),
  (532, (1, 0, 12, 16)),
  (533, (1, 0, 12, 22)),
  (534, (1, 0, 16, 17)),
  (535, (0, 0, 16, 22)),
  (536, (1, 0, 19, 22)),
  (537, (0, 0, 2, 12)),
  (538, (0, 0, 1, 19)),
  (539, (1, 0, 2, 9)),
  (540, (2, 0, 8, 17)),
  (541, (0, 0, 10, 12)),
  (542, (3, 0, 5, 8)),
  (543, (0, 0, 9, 19))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart0_Init6_sub3 = true := by decide +kernel

def _p_Chart0_Init6_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (544, (3, 0, 6, 8)),
  (545, (2, 0, 6, 17)),
  (546, (3, 12, 19, 22)),
  (547, (3, 9, 16, 22)),
  (548, (3, 7, 9, 10)),
  (549, (2, 5, 6, 18)),
  (550, (2, 5, 18, 19)),
  (551, (1, 5, 19, 23)),
  (552, (1, 10, 17, 23)),
  (553, (0, 10, 17, 25)),
  (554, (3, 7, 9, 12)),
  (555, (1, 5, 12, 23)),
  (556, (3, 7, 10, 12)),
  (557, (0, 6, 10, 25)),
  (558, (2, 6, 18, 19)),
  (559, (0, 6, 17, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart0_Init6_sub4 = true := by decide +kernel

def initChunk6 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart0_Init6_sub0 ++ _p_Chart0_Init6_sub1 ++ _p_Chart0_Init6_sub2 ++ _p_Chart0_Init6_sub3 ++ _p_Chart0_Init6_sub4

theorem init6_ok : checkInitChunk bank initChunk6 = true := by
  unfold initChunk6 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
