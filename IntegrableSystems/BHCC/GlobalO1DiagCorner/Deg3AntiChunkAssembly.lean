module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine

/-- Assemble independently checked antisymmetric cubic certificate points. -/
theorem checkDeg3AntiChunk_cons (cols : List Nat) (tables : List TriTree)
    (pt : List Int × List (Nat × Nat × Nat)) (rest : List (List Int × List (Nat × Nat × Nat)))
    (hpt : checkDeg3AntiChunk cols tables [pt] = true)
    (hrest : checkDeg3AntiChunk cols tables rest = true) :
    checkDeg3AntiChunk cols tables (pt :: rest) = true := by
  unfold checkDeg3AntiChunk at *
  simpa only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] using And.intro hpt hrest

end IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
