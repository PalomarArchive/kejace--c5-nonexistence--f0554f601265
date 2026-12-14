module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE_Base
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE_C0
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE_C1
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE_C2
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE_C3
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE_C4
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE_C5
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE_C6
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE_C7

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
open IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data

def allChunks : List (List (List Int × List (Nat × Nat × Nat))) := [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem cov_ok : checkPtChunkCoverage N allChunks = true := by decide +kernel
theorem col1_ok : colMasks1 = buildColMasks deg4EvenMasks := by decide +kernel
theorem col2_ok : colMasks2 = buildColMasks (deg4EvenMasks.map revMask4Set) := by decide +kernel
theorem nf_ok : nonFixedMask = buildNonFixedMask deg4EvenMasks := by decide +kernel

theorem allChunks_ok : ∀ ch ∈ allChunks, checkRevMonomChunk N isAnti isOdd nonFixedMask colMasks1 colMasks2 (buildTables bGroups) ch = true := by
  intro ch hch
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk0_ok
  · exact chunk1_ok
  · exact chunk2_ok
  · exact chunk3_ok
  · exact chunk4_ok
  · exact chunk5_ok
  · exact chunk6_ok
  · exact chunk7_ok

end IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg4PE
