module

public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP_Base
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP_C0
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP_C1
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP_C2
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP_C3
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP_C4
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP_C5
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP_C6
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP_C7

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllDegConstBg.PlusBlockVerify

def allChunks : List (List (List Int × List (Nat × Nat × Nat))) := [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem cov_ok : checkChunkCoverage N allChunks = true := rfl

theorem allChunks_ok : ∀ ch ∈ allChunks, checkPointChunkEven N0 negR negA pms flipMask (buildTables bGroups) ch = true := by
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

set_option maxRecDepth 20000 in
theorem block_injective {K : Type*} [Field K] [CharZero K]
    (c : Fin N → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      ∑ k : Fin N,
        (defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : K) * c k = 0) :
    ∀ k : Fin N, c k = 0 :=
  block_injective_even_of_chunks (by decide) (by decide) (by decide)
    pms_ok brows_ok cov_ok allChunks_ok c hc

end IntegrableSystems.BHCC.AllDegConstBg.Certs.D6_PP
