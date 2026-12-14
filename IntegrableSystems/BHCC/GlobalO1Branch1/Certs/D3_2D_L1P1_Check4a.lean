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

def stepCh17a : List BankStep := stepCh17.take 100
def stepCh17b : List BankStep := (stepCh17.drop 100).take 100
theorem stepCh17a_ok : checkStepChunk bank chartGuards stepCh17a = true := by decide +kernel
theorem stepCh17b_ok : checkStepChunk bank chartGuards stepCh17b = true := by decide +kernel

end IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1
