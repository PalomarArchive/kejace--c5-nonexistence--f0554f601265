module

public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D3_PP_Base
public import IntegrableSystems.BHCC.AllDegConstBg.Certs.D3_PP_C0

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.Certs.D3_PP

open IntegrableSystems.BHCC.AllMinusAllDeg.ZMod3Engine
open IntegrableSystems.BHCC.AllMinusAllDeg.BlockVerify
open IntegrableSystems.BHCC.AllDegConstBg.PlusBlockVerify

def allChunks : List (List (List Int × List (Nat × Nat × Nat))) := [chunk0]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem cov_ok : checkChunkCoverage N allChunks = true := rfl

theorem allChunks_ok : ∀ ch ∈ allChunks, checkPointChunkEvenWithF0Deg3 N0 negR negA pms flipMask (buildTables bGroups) ch = true := by
  intro ch hch
  simp only [allChunks, List.mem_cons, List.not_mem_nil, or_false] at hch
  subst hch; exact chunk0_ok

set_option maxRecDepth 20000 in
theorem block_injective {K : Type*} [Field K] [CharZero K]
    (c : Fin (N0 + 1) → K)
    (hc : ∀ (pt : List Int) (faceIdx : Nat), pt.length = 26 → 1 ≤ faceIdx → faceIdx ≤ 4 →
      ∑ k : Fin (N0 + 1),
        (if k.val < N0 then
          (defectEvenSymPairsZ (signInt negR) (signInt negA) (basis.getD k.val []) pt faceIdx : K)
         else (defectEvenF0Deg3Z pt faceIdx : K)) * c k = 0) :
    ∀ k : Fin (N0 + 1), c k = 0 :=
  block_injective_even_withF0Deg3_of_chunks (by decide) (by decide) (by decide)
    pms_ok brows_ok cov_ok allChunks_ok c hc

end IntegrableSystems.BHCC.AllDegConstBg.Certs.D3_PP
