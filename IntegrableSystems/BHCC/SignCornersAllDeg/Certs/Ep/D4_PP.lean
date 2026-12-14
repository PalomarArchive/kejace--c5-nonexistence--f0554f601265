module

public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_PP_Base
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_PP_C0
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_PP_C1
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_PP_C2

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_PP

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.SignCornersAllDeg.BlockVerify

def allChunks : List (List (List Int × List (Nat × Nat × Nat))) := [chunk0, chunk1, chunk2]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem cov_ok : checkChunkCoverage4 N allChunks = true := rfl

theorem allChunks_ok : ∀ ch ∈ allChunks, checkPointChunkSign4WithF0 sMask N0 negR negA pms flipMask (buildTables bGroups) ch = true := by
  intro ch hch
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl
  · exact chunk0_ok
  · exact chunk1_ok
  · exact chunk2_ok

set_option maxRecDepth 20000 in
theorem block_injective {K : Type*} [Field K] [CharZero K]
    (c : Fin (N0 + 1) → K)
    (hc : ∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
      ∑ k : Fin (N0 + 1),
        (if k.val < N0 then
          (defectSignSymPairsZ sMask (signInt negR) (signInt negA) (basis.getD k.val []) pt m : K)
         else (defectSignF0Z sMask pt m : K)) * c k = 0) :
    ∀ k : Fin (N0 + 1), c k = 0 :=
  block_injective_sign4_withF0_of_chunks (by decide) (by decide) (by decide)
    pms_ok brows_ok cov_ok allChunks_ok c hc

end IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Ep.D4_PP
