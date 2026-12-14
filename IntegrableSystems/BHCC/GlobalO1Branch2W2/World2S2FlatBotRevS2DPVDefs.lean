module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoBase

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (revDirPoly)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- Shorthand for the `AllDegCandidate` witness of `complementPoly Q` inside `DoublePoleVanishData Q`. -/
abbrev dpvCandR [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) :
    AllDegCandidate (complementPoly Q) :=
  (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
