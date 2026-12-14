module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectCoordinates

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge

open Cube MvPolynomial LayeredDerivatives
open IntegrableSystems.BHCC.QuadricCert

variable {K : Type*} [Field K]

set_option maxHeartbeats 1200000 in
theorem rawFace_lower_castSucc {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (A B C D : Slice K) :
    rawFace r (sliceAssignment r k A B C D) k.castSucc false = sigma A + sigma B := by
  fin_cases k
  all_goals
    simp [rawFace, Fin.sum_univ_succ, sliceAssignment, doubleParts, sliceData,
      sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
      sigma, sum_slice_explicit]
  all_goals
    norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
      Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
      OppositeVertex4.vertex]
  all_goals field_simp [hr 0, hr 1, hr 2, hr 3]
  all_goals ring

end IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge
