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

def stepCh17c : List BankStep := (stepCh17.drop 200).take 100
def stepCh17d : List BankStep := stepCh17.drop 300
theorem stepCh17c_ok : checkStepChunk bank chartGuards stepCh17c = true := by decide +kernel
theorem stepCh17d_ok : checkStepChunk bank chartGuards stepCh17d = true := by decide +kernel

end IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1
