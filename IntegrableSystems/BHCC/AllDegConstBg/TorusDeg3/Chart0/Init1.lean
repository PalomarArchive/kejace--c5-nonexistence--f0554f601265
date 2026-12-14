module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart0_Init1_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (80, (3, 6, 6, 20)),
  (81, (0, 12, 12, 16)),
  (82, (0, 13, 22, 22)),
  (83, (1, 16, 16, 17)),
  (84, (2, 16, 16, 19)),
  (85, (2, 17, 17, 22)),
  (86, (0, 20, 22, 22)),
  (87, (2, 11, 18, 20)),
  (88, (2, 11, 18, 21)),
  (89, (1, 13, 23, 24)),
  (90, (1, 13, 24, 24)),
  (91, (0, 14, 20, 25)),
  (92, (0, 14, 23, 25)),
  (93, (1, 20, 23, 24)),
  (94, (2, 3, 4, 18)),
  (95, (3, 3, 7, 15))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart0_Init1_sub0 = true := by decide +kernel

def _p_Chart0_Init1_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (96, (1, 2, 9, 23)),
  (97, (3, 5, 7, 15)),
  (98, (0, 1, 12, 25)),
  (99, (3, 6, 7, 15)),
  (100, (1, 4, 16, 23)),
  (101, (2, 8, 16, 18)),
  (102, (0, 2, 19, 25)),
  (103, (2, 8, 17, 18)),
  (104, (0, 1, 22, 25)),
  (105, (1, 2, 22, 23)),
  (106, (2, 3, 9, 18)),
  (107, (2, 9, 9, 18)),
  (108, (3, 7, 9, 9)),
  (109, (3, 3, 7, 16)),
  (110, (1, 3, 9, 23)),
  (111, (3, 5, 7, 16))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart0_Init1_sub1 = true := by decide +kernel

def _p_Chart0_Init1_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (112, (3, 6, 7, 16)),
  (113, (1, 3, 16, 23)),
  (114, (2, 5, 17, 18)),
  (115, (1, 5, 22, 23)),
  (116, (2, 3, 10, 18)),
  (117, (2, 6, 6, 18)),
  (118, (3, 3, 7, 17)),
  (119, (0, 6, 12, 25)),
  (120, (3, 6, 7, 17)),
  (121, (2, 6, 16, 18)),
  (122, (0, 6, 19, 25)),
  (123, (0, 6, 22, 25)),
  (124, (3, 3, 7, 12)),
  (125, (3, 5, 7, 18)),
  (126, (3, 6, 7, 18)),
  (127, (2, 3, 18, 19))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart0_Init1_sub2 = true := by decide +kernel

def _p_Chart0_Init1_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (128, (1, 9, 12, 23)),
  (129, (1, 10, 10, 23)),
  (130, (3, 7, 12, 12)),
  (131, (3, 5, 7, 19)),
  (132, (3, 6, 7, 19)),
  (133, (1, 12, 16, 23)),
  (134, (0, 9, 19, 25)),
  (135, (3, 5, 7, 21)),
  (136, (1, 9, 17, 23)),
  (137, (0, 12, 16, 25)),
  (138, (0, 14, 22, 25)),
  (139, (1, 16, 17, 23)),
  (140, (2, 16, 18, 22)),
  (141, (0, 17, 17, 25)),
  (142, (0, 17, 19, 25)),
  (143, (2, 17, 18, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart0_Init1_sub3 = true := by decide +kernel

def _p_Chart0_Init1_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (144, (0, 16, 22, 25)),
  (145, (1, 19, 22, 23)),
  (146, (2, 17, 18, 23)),
  (147, (0, 13, 14, 22)),
  (148, (2, 16, 21, 24)),
  (149, (2, 7, 11, 16)),
  (150, (1, 11, 13, 22)),
  (151, (1, 8, 24, 25)),
  (152, (1, 11, 11, 20)),
  (153, (1, 5, 5, 5)),
  (154, (2, 9, 9, 9)),
  (155, (3, 9, 9, 9)),
  (156, (3, 10, 10, 10)),
  (157, (0, 17, 17, 17)),
  (158, (1, 17, 17, 17)),
  (159, (2, 6, 10, 17))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart0_Init1_sub4 = true := by decide +kernel

def initChunk1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart0_Init1_sub0 ++ _p_Chart0_Init1_sub1 ++ _p_Chart0_Init1_sub2 ++ _p_Chart0_Init1_sub3 ++ _p_Chart0_Init1_sub4

theorem init1_ok : checkInitChunk bank initChunk1 = true := by
  unfold initChunk1 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
