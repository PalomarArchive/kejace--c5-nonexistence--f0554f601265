module

public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM_Base
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM_C0
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM_C1
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM_C2
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM_C3
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM_C4
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM_C5
public import IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM_C6

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.SignCornersAllDeg.BlockVerify

def allChunks : List (List (List Int × List (Nat × Nat × Nat))) := [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem cov_ok : checkChunkCoverage4 N allChunks = true := rfl

theorem allChunks_ok : ∀ ch ∈ allChunks, checkPointChunkSign2WithF0 sMask N0 negA pms flipMask (buildTables bGroups) ch = true := by
  intro ch hch
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact chunk0_ok
  · exact chunk1_ok
  · exact chunk2_ok
  · exact chunk3_ok
  · exact chunk4_ok
  · exact chunk5_ok
  · exact chunk6_ok

set_option maxRecDepth 20000 in
theorem block_injective {K : Type*} [Field K] [CharZero K]
    (c : Fin (N0 + 1) → K)
    (hc : ∀ (pt : List Int) (m : Nat), pt.length = 26 → m < 4 →
      ∑ k : Fin (N0 + 1),
        (if k.val < N0 then
          (defectSignAntiPairsZ sMask (signInt negA) (basis.getD k.val []) pt m : K)
         else (defectSignF0Z sMask pt m : K)) * c k = 0) :
    ∀ k : Fin (N0 + 1), c k = 0 :=
  block_injective_sign2_withF0_of_chunks (by decide) (by decide) (by decide)
    pms_ok brows_ok cov_ok allChunks_ok c hc

end IntegrableSystems.BHCC.SignCornersAllDeg.Certs.Bp.D4_AM
