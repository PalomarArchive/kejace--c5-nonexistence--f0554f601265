module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart0_Init2_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (160, (1, 4, 7, 23)),
  (161, (0, 1, 7, 25)),
  (162, (2, 8, 13, 18)),
  (163, (0, 2, 11, 25)),
  (164, (2, 4, 14, 18)),
  (165, (1, 2, 14, 23)),
  (166, (3, 7, 15, 23)),
  (167, (3, 7, 8, 24)),
  (168, (3, 7, 8, 25)),
  (169, (0, 2, 18, 25)),
  (170, (1, 2, 21, 23)),
  (171, (2, 4, 18, 25)),
  (172, (1, 3, 7, 23)),
  (173, (2, 5, 13, 18)),
  (174, (2, 9, 14, 18)),
  (175, (1, 5, 14, 23))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart0_Init2_sub0 = true := by decide +kernel

def _p_Chart0_Init2_sub1 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (176, (3, 7, 9, 23)),
  (177, (3, 7, 9, 24)),
  (178, (3, 7, 16, 25)),
  (179, (1, 3, 21, 23)),
  (180, (2, 5, 18, 25)),
  (181, (0, 5, 7, 25)),
  (182, (2, 10, 13, 18)),
  (183, (0, 6, 11, 25)),
  (184, (2, 10, 14, 18)),
  (185, (3, 7, 10, 23)),
  (186, (3, 7, 17, 24)),
  (187, (3, 7, 17, 25)),
  (188, (0, 5, 18, 25)),
  (189, (2, 10, 18, 25)),
  (190, (1, 7, 12, 23)),
  (191, (0, 7, 9, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub1_ok : checkInitChunk bank _p_Chart0_Init2_sub1 = true := by decide +kernel

def _p_Chart0_Init2_sub2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (192, (1, 7, 17, 23)),
  (193, (0, 7, 16, 25)),
  (194, (3, 7, 12, 23)),
  (195, (3, 7, 19, 24)),
  (196, (3, 7, 19, 25)),
  (197, (0, 10, 18, 25)),
  (198, (1, 12, 21, 23)),
  (199, (0, 11, 13, 25)),
  (200, (3, 7, 13, 23)),
  (201, (3, 7, 20, 24)),
  (202, (3, 7, 20, 25)),
  (203, (2, 13, 18, 19)),
  (204, (0, 11, 16, 25)),
  (205, (2, 13, 18, 23)),
  (206, (0, 11, 20, 25)),
  (207, (0, 11, 23, 25))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub2_ok : checkInitChunk bank _p_Chart0_Init2_sub2 = true := by decide +kernel

def _p_Chart0_Init2_sub3 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (208, (2, 14, 18, 19)),
  (209, (1, 14, 19, 23)),
  (210, (2, 14, 18, 21)),
  (211, (1, 14, 23, 25)),
  (212, (0, 17, 18, 25)),
  (213, (2, 18, 19, 25)),
  (214, (2, 18, 21, 25)),
  (215, (3, 7, 9, 18)),
  (216, (1, 5, 11, 23)),
  (217, (0, 6, 20, 25)),
  (218, (2, 10, 18, 21)),
  (219, (2, 10, 21, 21)),
  (220, (0, 16, 21, 25)),
  (221, (1, 1, 20, 23)),
  (222, (2, 1, 18, 20)),
  (223, (3, 2, 7, 11))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub3_ok : checkInitChunk bank _p_Chart0_Init2_sub3 = true := by decide +kernel

def _p_Chart0_Init2_sub4 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (224, (3, 2, 7, 21)),
  (225, (0, 8, 10, 25)),
  (226, (1, 8, 12, 23)),
  (227, (0, 8, 14, 25)),
  (228, (1, 8, 23, 24)),
  (229, (3, 5, 14, 14)),
  (230, (1, 15, 17, 23)),
  (231, (0, 15, 20, 25)),
  (232, (0, 15, 24, 25)),
  (233, (1, 15, 23, 25)),
  (234, (0, 16, 24, 24)),
  (235, (2, 1, 7, 7)),
  (236, (1, 15, 25, 25)),
  (237, (3, 1, 11, 11)),
  (238, (2, 2, 11, 11)),
  (239, (3, 2, 11, 11))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub4_ok : checkInitChunk bank _p_Chart0_Init2_sub4 = true := by decide +kernel

def initChunk2 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart0_Init2_sub0 ++ _p_Chart0_Init2_sub1 ++ _p_Chart0_Init2_sub2 ++ _p_Chart0_Init2_sub3 ++ _p_Chart0_Init2_sub4

theorem init2_ok : checkInitChunk bank initChunk2 = true := by
  unfold initChunk2 checkInitChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
