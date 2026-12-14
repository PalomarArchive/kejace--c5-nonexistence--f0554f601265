module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Bank
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Defs

@[expose] public section

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1

open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open IntegrableSystems.BHCC.GlobalO1Branch1

theorem initCh0_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh0 = true := by decide +kernel
theorem initCh1_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh1 = true := by decide +kernel
theorem initCh2_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh2 = true := by decide +kernel
theorem initCh3_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh3 = true := by decide +kernel
theorem initCh4_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh4 = true := by decide +kernel
theorem initCh5_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh5 = true := by decide +kernel
theorem initCh6_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh6 = true := by decide +kernel
theorem initCh7_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh7 = true := by decide +kernel
theorem initCh8_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh8 = true := by decide +kernel
theorem initCh9_ok : checkInitScaledChunk bank chartGuards (d3PairInitRow chartRSub) initCh9 = true := by decide +kernel
theorem stepCh0_ok : checkStepChunk bank chartGuards stepCh0 = true := by decide +kernel
theorem stepCh1_ok : checkStepChunk bank chartGuards stepCh1 = true := by decide +kernel
theorem stepCh2_ok : checkStepChunk bank chartGuards stepCh2 = true := by decide +kernel
theorem stepCh3_ok : checkStepChunk bank chartGuards stepCh3 = true := by decide +kernel
theorem stepCh4_ok : checkStepChunk bank chartGuards stepCh4 = true := by decide +kernel
theorem stepCh5_ok : checkStepChunk bank chartGuards stepCh5 = true := by decide +kernel
theorem stepCh6_ok : checkStepChunk bank chartGuards stepCh6 = true := by decide +kernel
theorem stepCh7_ok : checkStepChunk bank chartGuards stepCh7 = true := by decide +kernel
theorem stepCh8_ok : checkStepChunk bank chartGuards stepCh8 = true := by decide +kernel
theorem stepCh9_ok : checkStepChunk bank chartGuards stepCh9 = true := by decide +kernel

end IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1
