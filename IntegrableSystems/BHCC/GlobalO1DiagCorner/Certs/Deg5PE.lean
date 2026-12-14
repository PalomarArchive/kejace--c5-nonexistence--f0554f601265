module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE_Base
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE_D0
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE_D1
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE_D2
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE_D3
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE_P0
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE_P1
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE_P2
public import IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE_P3

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.GlobalO1DiagCorner.PairCertEngine
open IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.W10Data

def allDChunks : List (List (Nat × Nat × Nat)) := [dChunk0, dChunk1, dChunk2, dChunk3]
def allPChunks : List (List (List Int × List (Nat × Nat × Nat))) := [pChunk0, pChunk1, pChunk2, pChunk3]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem cov_ok : checkMixedChunkCoverage N allDChunks allPChunks = true := by decide +kernel
theorem col1_ok : colMasks1 = buildColMasks deg5SurvEvenMasks := by decide +kernel
theorem col2_ok : colMasks2 = buildColMasks (deg5SurvEvenMasks.map revMask4Set) := by decide +kernel
theorem nf_ok : nonFixedMask = buildNonFixedMask deg5SurvEvenMasks := by decide +kernel

theorem allDChunks_ok : ∀ ch ∈ allDChunks, checkDeltaChunk N isOdd (IdxTrie.build deg5SurvEvenMasks) (buildTables bGroups) ch = true := by
  intro ch hch
  simp only [allDChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl
  · exact dChunk0_ok
  · exact dChunk1_ok
  · exact dChunk2_ok
  · exact dChunk3_ok

theorem allPChunks_ok : ∀ ch ∈ allPChunks, checkRevMonomChunk N isAnti isOdd nonFixedMask colMasks1 colMasks2 (buildTables bGroups) ch = true := by
  intro ch hch
  simp only [allPChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl
  · exact pChunk0_ok
  · exact pChunk1_ok
  · exact pChunk2_ok
  · exact pChunk3_ok

end IntegrableSystems.BHCC.GlobalO1DiagCorner.Certs.Deg5PE
