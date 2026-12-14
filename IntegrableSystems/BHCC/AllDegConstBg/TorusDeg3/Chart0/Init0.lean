module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart0_Init0_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (0, (3, 7, 7, 8)),
  (1, (2, 8, 18, 18)),
  (2, (1, 4, 23, 23)),
  (3, (0, 1, 25, 25)),
  (4, (3, 7, 7, 16)),
  (5, (2, 9, 18, 18)),
  (6, (1, 3, 23, 23)),
  (7, (3, 7, 7, 17)),
  (8, (2, 10, 18, 18)),
  (9, (0, 6, 25, 25)),
  (10, (3, 7, 7, 18)),
  (11, (2, 7, 18, 18)),
  (12, (3, 7, 7, 12)),
  (13, (1, 10, 23, 23)),
  (14, (0, 10, 25, 25)),
  (15, (3, 7, 7, 13))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart0_Init0_sub0 = true := by decide +kernel

def _p_Chart0_Init0_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (16, (1, 11, 23, 23)),
  (17, (3, 7, 7, 21)),
  (18, (0, 14, 25, 25)),
  (19, (2, 18, 18, 19)),
  (20, (1, 17, 23, 23)),
  (21, (0, 16, 25, 25)),
  (22, (2, 18, 18, 23)),
  (23, (1, 20, 23, 23)),
  (24, (2, 18, 18, 24)),
  (25, (0, 20, 25, 25)),
  (26, (1, 23, 23, 25)),
  (27, (0, 24, 25, 25)),
  (28, (2, 7, 7, 7)),
  (29, (1, 13, 13, 13)),
  (30, (0, 13, 13, 13)),
  (31, (3, 21, 21, 21))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart0_Init0_sub1 = true := by decide +kernel

def _p_Chart0_Init0_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (32, (1, 18, 18, 18)),
  (33, (0, 21, 21, 21)),
  (34, (2, 24, 24, 24)),
  (35, (0, 23, 23, 23)),
  (36, (0, 14, 14, 25)),
  (37, (0, 24, 24, 25)),
  (38, (3, 11, 18, 18)),
  (39, (1, 11, 13, 13)),
  (40, (3, 14, 21, 21)),
  (41, (1, 24, 25, 25)),
  (42, (2, 3, 7, 7)),
  (43, (0, 12, 12, 13)),
  (44, (0, 22, 23, 23)),
  (45, (3, 3, 11, 18)),
  (46, (1, 22, 24, 25)),
  (47, (2, 3, 3, 4))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart0_Init0_sub2 = true := by decide +kernel

def _p_Chart0_Init0_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (48, (3, 3, 3, 15)),
  (49, (1, 4, 9, 9)),
  (50, (3, 5, 5, 15)),
  (51, (0, 1, 12, 12)),
  (52, (3, 6, 6, 15)),
  (53, (1, 4, 16, 16)),
  (54, (2, 8, 16, 16)),
  (55, (0, 1, 19, 19)),
  (56, (2, 4, 17, 17)),
  (57, (0, 2, 22, 22)),
  (58, (1, 2, 22, 22)),
  (59, (2, 3, 3, 5)),
  (60, (3, 3, 3, 16)),
  (61, (3, 5, 5, 16)),
  (62, (3, 6, 6, 16)),
  (63, (1, 3, 16, 16))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart0_Init0_sub3 = true := by decide +kernel

def _p_Chart0_Init0_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (64, (2, 9, 17, 17)),
  (65, (1, 3, 22, 22)),
  (66, (2, 3, 3, 6)),
  (67, (3, 3, 3, 17)),
  (68, (0, 5, 12, 12)),
  (69, (3, 6, 6, 17)),
  (70, (2, 6, 16, 16)),
  (71, (0, 5, 19, 19)),
  (72, (2, 6, 17, 17)),
  (73, (0, 5, 22, 22)),
  (74, (3, 6, 6, 18)),
  (75, (2, 3, 3, 22)),
  (76, (1, 9, 9, 10)),
  (77, (3, 5, 5, 12)),
  (78, (3, 6, 6, 19)),
  (79, (0, 9, 19, 19))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart0_Init0_sub4 = true := by decide +kernel

def initChunk0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart0_Init0_sub0 ++ _p_Chart0_Init0_sub1 ++ _p_Chart0_Init0_sub2 ++ _p_Chart0_Init0_sub3 ++ _p_Chart0_Init0_sub4

theorem init0_ok : checkInitChunk bank initChunk0 = true := by
  unfold initChunk0 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
