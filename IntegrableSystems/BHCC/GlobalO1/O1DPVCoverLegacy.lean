module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2PartialW3Cover
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2S14Orb03

@[expose] public section
namespace IntegrableSystems.BHCC.GlobalO1
open MvPolynomial IntegrableSystems.Cube IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

/-- The DPV input `HypWorldIIS2DoublePoleVanishPartialW3 K` from its seven open `r ≥ 2` cells.
The cell `{0,2,3}` and the `a ≠ 0` part of `{0,3}` are discharged by committed theorems. -/
theorem hypWorldIIS2DoublePoleVanishPartialW3_of_cells {K : Type*} [Field K] [IsAlgClosed K]
    [CharZero K]
    (h03A0 : O1DPVCell03A0 K) (h123 : O1DPVCell123 K) (h02 : O1DPVCell02 K)
    (h12 : O1DPVCell12 K) (h01 : O1DPVCell01 K) (h0 : O1DPVCell0 K) (h1 : O1DPVCell1 K) :
    HypWorldIIS2DoublePoleVanishPartialW3 K :=
  hypWorldIIS2DoublePoleVanishPartialW3_of_ge2_orbits
    (fun _ h hT hr2 ↦ false_of_w3SuppEq_023_r_ge_2 h hT hr2)
    h123
    (fun Q h hT hr2 ↦ by
      by_cases ha : ∃ k₀ : Fin 6, clearedGradX (complementPoly Q) (w2V k₀) ≠ 0
      · exact false_of_w3SuppEq_03_a_ne_zero_r_ge_2 h hr2 ((hT 0).mpr (by decide))
          (by by_contra hne; exact absurd ((hT 1).mp hne) (by decide))
          (by by_contra hne; exact absurd ((hT 2).mp hne) (by decide))
          ((hT 3).mpr (by decide)) ha
      · push Not at ha
        exact h03A0 Q h hT hr2 ha)
    h02 h12 h01 h0 h1


end IntegrableSystems.BHCC.GlobalO1
