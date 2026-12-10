import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Bank
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1_Defs

set_option maxHeartbeats 16000000
set_option maxRecDepth 200000

namespace IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1

open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open IntegrableSystems.BHCC.GlobalO1Branch1

theorem stepCh14_ok : checkStepChunk bank chartGuards stepCh14 = true := by decide +kernel
theorem stepCh15_ok : checkStepChunk bank chartGuards stepCh15 = true := by decide +kernel
theorem stepCh16_ok : checkStepChunk bank chartGuards stepCh16 = true := by decide +kernel

end IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1
