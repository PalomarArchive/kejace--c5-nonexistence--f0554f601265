module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart1_Init2_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (160, (0, 14, 23, 23)),
  (161, (0, 13, 24, 24)),
  (162, (2, 20, 20, 24)),
  (163, (0, 20, 24, 24)),
  (164, (1, 5, 5, 5)),
  (165, (1, 9, 10, 12)),
  (166, (1, 4, 7, 23)),
  (167, (0, 1, 7, 25)),
  (168, (2, 8, 13, 18)),
  (169, (0, 2, 11, 25)),
  (170, (2, 4, 14, 18)),
  (171, (1, 2, 14, 23)),
  (172, (3, 7, 15, 23)),
  (173, (3, 7, 8, 24)),
  (174, (3, 7, 8, 25)),
  (175, (0, 2, 18, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart1_Init2_sub0 = true := by decide +kernel

def _p_Chart1_Init2_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (176, (1, 2, 21, 23)),
  (177, (2, 4, 18, 25)),
  (178, (1, 3, 7, 23)),
  (179, (2, 9, 14, 18)),
  (180, (1, 5, 14, 23)),
  (181, (3, 7, 9, 23)),
  (182, (3, 7, 9, 24)),
  (183, (3, 7, 16, 25)),
  (184, (1, 3, 21, 23)),
  (185, (2, 5, 18, 25)),
  (186, (0, 5, 7, 25)),
  (187, (2, 10, 13, 18)),
  (188, (0, 6, 11, 25)),
  (189, (3, 7, 10, 23)),
  (190, (3, 7, 17, 24)),
  (191, (3, 7, 17, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart1_Init2_sub1 = true := by decide +kernel

def _p_Chart1_Init2_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (192, (0, 5, 18, 25)),
  (193, (2, 10, 18, 25)),
  (194, (1, 7, 12, 23)),
  (195, (0, 7, 9, 25)),
  (196, (0, 7, 14, 25)),
  (197, (1, 7, 17, 23)),
  (198, (0, 7, 16, 25)),
  (199, (0, 7, 20, 25)),
  (200, (0, 7, 23, 25)),
  (201, (3, 7, 12, 23)),
  (202, (3, 7, 19, 24)),
  (203, (3, 7, 19, 25)),
  (204, (0, 10, 18, 25)),
  (205, (1, 12, 21, 23)),
  (206, (0, 11, 13, 25)),
  (207, (3, 7, 13, 23))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart1_Init2_sub2 = true := by decide +kernel

def _p_Chart1_Init2_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (208, (3, 7, 20, 24)),
  (209, (3, 7, 20, 25)),
  (210, (2, 13, 18, 19)),
  (211, (0, 11, 16, 25)),
  (212, (0, 11, 20, 25)),
  (213, (0, 11, 23, 25)),
  (214, (2, 14, 18, 19)),
  (215, (1, 14, 19, 23)),
  (216, (2, 14, 18, 23)),
  (217, (0, 14, 18, 25)),
  (218, (2, 14, 18, 21)),
  (219, (1, 14, 23, 25)),
  (220, (0, 17, 18, 25)),
  (221, (1, 19, 21, 23)),
  (222, (2, 18, 19, 25)),
  (223, (2, 18, 21, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart1_Init2_sub3 = true := by decide +kernel

def _p_Chart1_Init2_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (224, (1, 21, 23, 24)),
  (225, (1, 3, 13, 23)),
  (226, (2, 10, 18, 21)),
  (227, (2, 10, 21, 21)),
  (228, (1, 10, 13, 23)),
  (229, (0, 10, 13, 25)),
  (230, (1, 10, 13, 13)),
  (231, (1, 12, 23, 24)),
  (232, (1, 12, 24, 24)),
  (233, (0, 16, 21, 25)),
  (234, (2, 1, 9, 18)),
  (235, (1, 1, 13, 23)),
  (236, (1, 1, 20, 23)),
  (237, (2, 1, 18, 20)),
  (238, (2, 2, 10, 18)),
  (239, (2, 2, 11, 18))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart1_Init2_sub4 = true := by decide +kernel

def initChunk2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart1_Init2_sub0 ++ _p_Chart1_Init2_sub1 ++ _p_Chart1_Init2_sub2 ++ _p_Chart1_Init2_sub3 ++ _p_Chart1_Init2_sub4

theorem init2_ok : checkInitChunk bank initChunk2 = true := by
  unfold initChunk2 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
