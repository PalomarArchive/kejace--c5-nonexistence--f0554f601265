module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart1_Init3_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (240, (3, 2, 7, 11)),
  (241, (3, 2, 7, 21)),
  (242, (0, 4, 21, 25)),
  (243, (0, 8, 10, 25)),
  (244, (1, 8, 12, 23)),
  (245, (1, 8, 11, 23)),
  (246, (0, 8, 14, 25)),
  (247, (0, 8, 24, 25)),
  (248, (1, 8, 23, 24)),
  (249, (1, 13, 13, 22)),
  (250, (3, 6, 13, 13)),
  (251, (1, 9, 24, 24)),
  (252, (3, 5, 14, 14)),
  (253, (3, 5, 21, 21)),
  (254, (0, 13, 13, 22)),
  (255, (0, 14, 14, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart1_Init3_sub0 = true := by decide +kernel

def _p_Chart1_Init3_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (256, (0, 12, 24, 24)),
  (257, (2, 17, 20, 20)),
  (258, (0, 19, 23, 23)),
  (259, (1, 5, 11, 11)),
  (260, (1, 3, 20, 20)),
  (261, (0, 10, 13, 13)),
  (262, (0, 9, 14, 14)),
  (263, (1, 11, 11, 12)),
  (264, (0, 10, 23, 23)),
  (265, (0, 9, 24, 24)),
  (266, (3, 12, 20, 20)),
  (267, (3, 13, 13, 19)),
  (268, (3, 14, 14, 19)),
  (269, (3, 12, 21, 21)),
  (270, (1, 11, 11, 22)),
  (271, (2, 20, 20, 22))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart1_Init3_sub1 = true := by decide +kernel

def _p_Chart1_Init3_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (272, (2, 1, 23, 23)),
  (273, (1, 8, 25, 25)),
  (274, (1, 1, 20, 20)),
  (275, (3, 2, 11, 11)),
  (276, (2, 2, 21, 21)),
  (277, (0, 8, 13, 13)),
  (278, (0, 8, 14, 14)),
  (279, (0, 8, 24, 24)),
  (280, (3, 4, 14, 14)),
  (281, (0, 15, 21, 21)),
  (282, (2, 15, 21, 21)),
  (283, (2, 3, 9, 9)),
  (284, (3, 5, 12, 12)),
  (285, (1, 1, 1, 2)),
  (286, (2, 1, 1, 8)),
  (287, (2, 2, 2, 8))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart1_Init3_sub2 = true := by decide +kernel

def _p_Chart1_Init3_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (288, (3, 1, 1, 15)),
  (289, (3, 2, 2, 15)),
  (290, (2, 8, 15, 15)),
  (291, (1, 1, 1, 3)),
  (292, (1, 1, 1, 10)),
  (293, (3, 1, 1, 16)),
  (294, (3, 4, 4, 16)),
  (295, (3, 1, 1, 19)),
  (296, (2, 1, 1, 20)),
  (297, (1, 1, 1, 25)),
  (298, (2, 1, 1, 21)),
  (299, (3, 1, 1, 21)),
  (300, (0, 4, 4, 6)),
  (301, (2, 2, 2, 6)),
  (302, (3, 2, 2, 17)),
  (303, (0, 5, 15, 15))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart1_Init3_sub3 = true := by decide +kernel

def _p_Chart1_Init3_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (304, (0, 4, 4, 24)),
  (305, (2, 2, 2, 20)),
  (306, (2, 7, 15, 15)),
  (307, (0, 8, 8, 10)),
  (308, (1, 8, 8, 10)),
  (309, (3, 4, 4, 19)),
  (310, (0, 8, 8, 14)),
  (311, (1, 8, 8, 13)),
  (312, (0, 8, 8, 17)),
  (313, (1, 8, 8, 17)),
  (314, (1, 12, 15, 15)),
  (315, (0, 8, 8, 21)),
  (316, (1, 8, 8, 18)),
  (317, (3, 4, 4, 21)),
  (318, (1, 13, 15, 15)),
  (319, (0, 13, 15, 15))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart1_Init3_sub4 = true := by decide +kernel

def initChunk3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart1_Init3_sub0 ++ _p_Chart1_Init3_sub1 ++ _p_Chart1_Init3_sub2 ++ _p_Chart1_Init3_sub3 ++ _p_Chart1_Init3_sub4

theorem init3_ok : checkInitChunk bank initChunk3 = true := by
  unfold initChunk3 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
