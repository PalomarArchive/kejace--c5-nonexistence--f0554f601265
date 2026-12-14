module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart1_Init1_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (80, (0, 12, 12, 16)),
  (81, (0, 13, 22, 22)),
  (82, (0, 12, 12, 24)),
  (83, (1, 16, 16, 17)),
  (84, (2, 16, 16, 19)),
  (85, (0, 17, 19, 19)),
  (86, (2, 17, 17, 22)),
  (87, (0, 19, 19, 24)),
  (88, (1, 10, 12, 23)),
  (89, (3, 7, 9, 16)),
  (90, (2, 11, 18, 20)),
  (91, (2, 11, 18, 21)),
  (92, (1, 13, 23, 24)),
  (93, (1, 13, 24, 24)),
  (94, (1, 20, 20, 24)),
  (95, (2, 18, 21, 23))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart1_Init1_sub0 = true := by decide +kernel

def _p_Chart1_Init1_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (96, (0, 20, 24, 25)),
  (97, (2, 3, 4, 18)),
  (98, (3, 3, 7, 15)),
  (99, (1, 2, 9, 23)),
  (100, (3, 5, 7, 15)),
  (101, (0, 1, 12, 25)),
  (102, (3, 6, 7, 15)),
  (103, (1, 4, 16, 23)),
  (104, (2, 8, 16, 18)),
  (105, (0, 2, 19, 25)),
  (106, (2, 8, 17, 18)),
  (107, (0, 1, 22, 25)),
  (108, (1, 2, 22, 23)),
  (109, (2, 3, 9, 18)),
  (110, (3, 3, 7, 16)),
  (111, (1, 3, 9, 23))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart1_Init1_sub1 = true := by decide +kernel

def _p_Chart1_Init1_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (112, (1, 5, 5, 23)),
  (113, (3, 5, 7, 16)),
  (114, (3, 6, 7, 16)),
  (115, (1, 3, 16, 23)),
  (116, (2, 9, 16, 18)),
  (117, (2, 5, 17, 18)),
  (118, (1, 5, 22, 23)),
  (119, (2, 3, 10, 18)),
  (120, (3, 3, 7, 17)),
  (121, (3, 6, 7, 17)),
  (122, (0, 6, 22, 25)),
  (123, (3, 3, 7, 12)),
  (124, (3, 5, 7, 18)),
  (125, (3, 6, 7, 18)),
  (126, (2, 3, 18, 19)),
  (127, (1, 9, 12, 23))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart1_Init1_sub2 = true := by decide +kernel

def _p_Chart1_Init1_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (128, (3, 7, 12, 12)),
  (129, (3, 5, 7, 19)),
  (130, (3, 6, 7, 19)),
  (131, (1, 12, 16, 23)),
  (132, (3, 5, 7, 21)),
  (133, (1, 9, 17, 23)),
  (134, (0, 12, 16, 25)),
  (135, (0, 12, 20, 25)),
  (136, (0, 14, 22, 25)),
  (137, (1, 16, 17, 23)),
  (138, (1, 19, 19, 23)),
  (139, (2, 16, 18, 22)),
  (140, (0, 17, 17, 25)),
  (141, (0, 17, 19, 25)),
  (142, (2, 17, 18, 22)),
  (143, (0, 16, 22, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart1_Init1_sub3 = true := by decide +kernel

def _p_Chart1_Init1_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (144, (1, 19, 22, 23)),
  (145, (2, 17, 18, 23)),
  (146, (3, 6, 13, 20)),
  (147, (1, 11, 13, 22)),
  (148, (3, 1, 13, 20)),
  (149, (1, 18, 20, 22)),
  (150, (1, 8, 11, 13)),
  (151, (0, 8, 23, 24)),
  (152, (1, 8, 24, 25)),
  (153, (1, 11, 11, 25)),
  (154, (3, 14, 20, 20)),
  (155, (3, 13, 13, 21)),
  (156, (3, 13, 21, 21)),
  (157, (3, 14, 14, 20)),
  (158, (0, 14, 14, 23)),
  (159, (0, 13, 13, 24))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart1_Init1_sub4 = true := by decide +kernel

def initChunk1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart1_Init1_sub0 ++ _p_Chart1_Init1_sub1 ++ _p_Chart1_Init1_sub2 ++ _p_Chart1_Init1_sub3 ++ _p_Chart1_Init1_sub4

theorem init1_ok : checkInitChunk bank initChunk1 = true := by
  unfold initChunk1 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
