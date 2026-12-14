module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg2Sym_Base
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg2Sym_C0
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg2Sym_C1

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg2Sym

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
open IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data

def allChunks : List (List (List Int × List (Nat × Nat × Nat))) := [chunk0, chunk1]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem cov_ok : checkPtChunkCoverage N allChunks = true := by decide +kernel

theorem allChunks_ok : ∀ ch ∈ allChunks, checkPlainMonomChunk N isAnti colMasks (buildTables bGroups) ch = true := by
  intro ch hch
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl
  · exact chunk0_ok
  · exact chunk1_ok

theorem colMasks_ok : colMasks = buildColMasks deg2SymMasks := by decide +kernel

end IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg2Sym
