module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart1_Init0_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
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
private theorem sub0_ok : checkInitChunk bank _p_Chart1_Init0_sub0 = true := by decide +kernel

def _p_Chart1_Init0_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (16, (1, 11, 23, 23)),
  (17, (3, 7, 7, 21)),
  (18, (0, 14, 25, 25)),
  (19, (2, 18, 18, 19)),
  (20, (1, 17, 23, 23)),
  (21, (0, 16, 25, 25)),
  (22, (2, 18, 18, 23)),
  (23, (1, 20, 23, 23)),
  (24, (2, 18, 18, 24)),
  (25, (1, 23, 23, 25)),
  (26, (0, 24, 25, 25)),
  (27, (2, 7, 7, 7)),
  (28, (1, 13, 13, 13)),
  (29, (0, 13, 13, 13)),
  (30, (3, 21, 21, 21)),
  (31, (1, 18, 18, 18))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart1_Init0_sub1 = true := by decide +kernel

def _p_Chart1_Init0_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (32, (0, 21, 21, 21)),
  (33, (0, 23, 23, 23)),
  (34, (1, 20, 20, 23)),
  (35, (0, 21, 21, 25)),
  (36, (0, 24, 24, 25)),
  (37, (3, 13, 20, 20)),
  (38, (3, 14, 21, 21)),
  (39, (2, 20, 23, 23)),
  (40, (0, 20, 21, 21)),
  (41, (3, 5, 20, 20)),
  (42, (0, 12, 13, 13)),
  (43, (1, 16, 18, 18)),
  (44, (2, 17, 17, 24)),
  (45, (3, 5, 13, 13)),
  (46, (3, 5, 13, 20)),
  (47, (2, 16, 20, 23))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart1_Init0_sub2 = true := by decide +kernel

def _p_Chart1_Init0_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (48, (2, 3, 3, 4)),
  (49, (3, 3, 3, 15)),
  (50, (1, 4, 9, 9)),
  (51, (3, 5, 5, 15)),
  (52, (0, 1, 12, 12)),
  (53, (3, 6, 6, 15)),
  (54, (1, 4, 16, 16)),
  (55, (2, 8, 16, 16)),
  (56, (0, 1, 19, 19)),
  (57, (2, 4, 17, 17)),
  (58, (0, 2, 22, 22)),
  (59, (1, 2, 22, 22)),
  (60, (2, 3, 3, 5)),
  (61, (3, 3, 3, 16)),
  (62, (3, 5, 5, 16)),
  (63, (3, 6, 6, 16))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart1_Init0_sub3 = true := by decide +kernel

def _p_Chart1_Init0_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (64, (2, 9, 17, 17)),
  (65, (1, 3, 22, 22)),
  (66, (2, 3, 3, 6)),
  (67, (3, 3, 3, 17)),
  (68, (3, 6, 6, 17)),
  (69, (2, 7, 17, 17)),
  (70, (2, 3, 3, 22)),
  (71, (1, 9, 9, 10)),
  (72, (3, 5, 5, 12)),
  (73, (3, 6, 6, 19)),
  (74, (1, 12, 16, 16)),
  (75, (3, 6, 6, 20)),
  (76, (1, 9, 9, 17)),
  (77, (1, 11, 16, 16)),
  (78, (1, 9, 9, 25)),
  (79, (3, 5, 5, 21))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart1_Init0_sub4 = true := by decide +kernel

def initChunk0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart1_Init0_sub0 ++ _p_Chart1_Init0_sub1 ++ _p_Chart1_Init0_sub2 ++ _p_Chart1_Init0_sub3 ++ _p_Chart1_Init0_sub4

theorem init0_ok : checkInitChunk bank initChunk0 = true := by
  unfold initChunk0 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
