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

def stepCh18c : List BankStep := (stepCh18.drop 200).take 100
def stepCh18d : List BankStep := stepCh18.drop 300
theorem stepCh18c_ok : checkStepChunk bank chartGuards stepCh18c = true := by decide +kernel
theorem stepCh18d_ok : checkStepChunk bank chartGuards stepCh18d = true := by decide +kernel
theorem stepCh19_ok : checkStepChunk bank chartGuards stepCh19 = true := by decide +kernel

end IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1
