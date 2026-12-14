module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Split
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3R1Uniform
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoDualDr

/-! The singular theorem on the complement discharges the entire double-pole branch. -/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2W2

theorem dpv_direct_of_sing {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (hs : HypWorldIIS2FifthSing K) : HypWorldIIS2DoublePoleVanish K :=
  fun Q hQ hα hΔ w wR a b c aR bR cR t tR v vR z zR ↦
    let h : DoublePoleVanishData Q :=
      ⟨hQ,hα,hΔ,w,wR,a,b,c,aR,bR,cR,t,tR,v,vR,z,zR⟩
    let hr := doublePoleVanishData_complementPoly h
    let hn := (exists_both_clearedGradX_lagW3_ne_zero_of_doublePoleVanish
      hQ hα hΔ t tR).1
    hs _ hr.hQ hr.hα hr.hΔ hr.hW0 hr.hW0R hr.hα1 hr.hA1 hr.hB1
      (layeredGradG_w2_zero_of_nonempty_W3 h hn)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
