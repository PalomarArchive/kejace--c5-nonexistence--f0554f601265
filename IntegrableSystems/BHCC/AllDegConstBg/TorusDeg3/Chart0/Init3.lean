module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart0_Init3_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (240, (2, 2, 21, 21)),
  (241, (0, 8, 13, 13)),
  (242, (3, 4, 14, 14)),
  (243, (0, 15, 24, 24)),
  (244, (1, 5, 5, 16)),
  (245, (3, 5, 16, 16)),
  (246, (3, 6, 17, 17)),
  (247, (1, 1, 1, 2)),
  (248, (2, 1, 1, 8)),
  (249, (2, 2, 2, 8)),
  (250, (3, 1, 1, 15)),
  (251, (3, 2, 2, 15)),
  (252, (0, 1, 15, 15)),
  (253, (2, 8, 15, 15)),
  (254, (1, 1, 1, 3)),
  (255, (2, 1, 1, 9))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart0_Init3_sub0 = true := by decide +kernel

def _p_Chart0_Init3_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (256, (3, 1, 1, 16)),
  (257, (3, 4, 4, 16)),
  (258, (2, 1, 1, 7)),
  (259, (2, 5, 15, 15)),
  (260, (3, 1, 1, 19)),
  (261, (1, 1, 1, 25)),
  (262, (2, 1, 1, 21)),
  (263, (3, 1, 1, 21)),
  (264, (2, 2, 2, 6)),
  (265, (3, 2, 17, 17)),
  (266, (0, 5, 15, 15)),
  (267, (2, 10, 15, 15)),
  (268, (3, 2, 2, 19)),
  (269, (0, 4, 4, 24)),
  (270, (2, 2, 2, 20)),
  (271, (3, 2, 2, 20))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart0_Init3_sub1 = true := by decide +kernel

def _p_Chart0_Init3_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (272, (2, 7, 15, 15)),
  (273, (0, 8, 8, 10)),
  (274, (1, 8, 8, 10)),
  (275, (0, 8, 8, 17)),
  (276, (0, 8, 8, 21)),
  (277, (1, 13, 15, 15)),
  (278, (0, 13, 15, 15)),
  (279, (0, 15, 15, 16)),
  (280, (2, 15, 15, 22)),
  (281, (0, 4, 6, 6)),
  (282, (3, 4, 12, 12)),
  (283, (2, 1, 5, 5)),
  (284, (1, 15, 17, 17)),
  (285, (3, 7, 9, 21)),
  (286, (2, 9, 18, 21)),
  (287, (1, 5, 23, 24))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart0_Init3_sub2 = true := by decide +kernel

def _p_Chart0_Init3_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (288, (3, 7, 10, 20)),
  (289, (2, 10, 18, 20)),
  (290, (0, 5, 24, 25)),
  (291, (3, 7, 11, 19)),
  (292, (2, 7, 18, 22)),
  (293, (2, 11, 18, 19)),
  (294, (1, 12, 18, 23)),
  (295, (0, 10, 20, 25)),
  (296, (1, 11, 19, 23)),
  (297, (0, 14, 16, 25)),
  (298, (2, 2, 8, 18)),
  (299, (2, 4, 4, 18)),
  (300, (2, 1, 4, 18)),
  (301, (3, 1, 7, 15)),
  (302, (3, 2, 7, 15)),
  (303, (3, 7, 8, 8))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart0_Init3_sub3 = true := by decide +kernel

def _p_Chart0_Init3_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (304, (1, 4, 8, 23)),
  (305, (1, 1, 2, 23)),
  (306, (3, 4, 7, 15)),
  (307, (0, 2, 2, 25)),
  (308, (0, 1, 4, 25)),
  (309, (0, 1, 8, 25)),
  (310, (1, 4, 15, 23)),
  (311, (2, 8, 15, 18)),
  (312, (0, 2, 15, 25)),
  (313, (0, 1, 7, 7)),
  (314, (0, 1, 11, 11)),
  (315, (2, 4, 13, 13)),
  (316, (1, 2, 14, 14)),
  (317, (0, 2, 18, 18)),
  (318, (3, 8, 24, 24)),
  (319, (2, 8, 25, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart0_Init3_sub4 = true := by decide +kernel

def initChunk3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart0_Init3_sub0 ++ _p_Chart0_Init3_sub1 ++ _p_Chart0_Init3_sub2 ++ _p_Chart0_Init3_sub3 ++ _p_Chart0_Init3_sub4

theorem init3_ok : checkInitChunk bank initChunk3 = true := by
  unfold initChunk3 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
