module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectCoordinateTable

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge

open Cube MvPolynomial LayeredDerivatives
open IntegrableSystems.BHCC.QuadricCert

variable {K : Type*} [Field K]

def momentBalance (r : Fin 4 → K) (k : Fin 4) (A B C D : Slice K) (j : Fin 3) : K :=
  neighbor r k j * moment r k j A + momentP r k j * moment r k j B +
    momentQ r k j * moment r k j C + r k * moment r k j D

set_option maxHeartbeats 4000000 in
theorem rawFace_upper_moment {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) (A B C D : Slice K) (j : Fin 3) :
    rawFace r (sliceAssignment r k A B C D)
        (k.castSucc.succAbove (k.succAbove j)) true =
      (r (k.succAbove j) / neighbor r k j) * momentBalance r k A B C D j := by
  fin_cases k <;> fin_cases j
  all_goals simp only [rawFace, sliceAssignment, doubleParts_insertNth]
  all_goals
    simp [doublePartsTable, Fin.sum_univ_succ, sliceData,
      sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
      momentBalance, moment, sum_slice_explicit, neighbor, momentP, momentQ,
      momentWeight, sliceVertex, stepToward]
  all_goals
    norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
      Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
      OppositeVertex4.vertex]
  all_goals field_simp [hr 0, hr 1, hr 2, hr 3]
  all_goals ring

end IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge
