module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

def _p_Chart1_Init8_sub0 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := [
  (640, (1, 6, 19, 21)),
  (641, (2, 12, 22, 25)),
  (642, (1, 6, 10, 14))
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem sub0_ok : checkInitChunk bank _p_Chart1_Init8_sub0 = true := by decide +kernel

def initChunk8 : List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26) := _p_Chart1_Init8_sub0

theorem init8_ok : checkInitChunk bank initChunk8 = true := sub0_ok

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
