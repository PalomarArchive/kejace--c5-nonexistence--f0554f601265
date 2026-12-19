module

public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1DirectCoordinateTable

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge

open Cube MvPolynomial LayeredDerivatives
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus

variable {K : Type*} [Field K]

set_option maxHeartbeats 1200000 in
private theorem sliceAssignment_faces_k0 {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A B C D : Slice K} (hc : CompatibleSlices r 0 A B C D)
    (j : Fin 5) (b : Bool) : rawFace r (sliceAssignment r 0 A B C D) j b = 0 := by
  have hAB := hc.sumAB
  have hAC := hc.sumAC
  have hAD := hc.sumAD
  have hm0 := hc.moments 0
  have hm1 := hc.moments 1
  have hm2 := hc.moments 2
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  simp [doublePartsTable, Fin.sum_univ_succ, sliceData,
    sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
    sigma, moment, sum_slice_explicit, neighbor, momentP, momentQ,
    momentWeight, sliceVertex, stepToward] at hAB hAC hAD hm0 hm1 hm2
  norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
    Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
    OppositeVertex4.vertex, Fin.cons] at hAB hAC hAD hm0 hm1 hm2
  fin_cases j <;> cases b
  all_goals
    simp only [rawFace, sliceAssignment, doubleParts_insertNth]
    simp [doublePartsTable, Fin.sum_univ_succ, sliceData,
      sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
      sigma, moment, sum_slice_explicit, neighbor, momentP, momentQ,
      momentWeight, sliceVertex, stepToward]
    norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
      Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
      OppositeVertex4.vertex, Fin.cons]
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 0)) * hAC + (-(r 0)) * hAD
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAC
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 0)) * hAB + (-(r 0)) * hAD
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 0)/(r 1)) * hAB + hAC + (-(r 0)/(r 1)) * hAD + (-1/(r 1)) * hm0
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hm0
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 0)/(r 1)) * hAB + hAC + (-(r 0)/(r 1)) * hAD + (1/(r 2) - 1/(r 1)) * hm0 + (-1/(r 1)) * hm1
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 2)/(r 1)) * hm1
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 0)/(r 1)) * hAB + hAC + (-(r 0)/(r 1)) * hAD + (1/(r 2) - 1/(r 1)) * hm0 + ((r 2)/((r 1)*(r 3)) - 1/(r 1)) * hm1 + (-1/(r 1)) * hm2
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 3)/(r 1)) * hm2

set_option maxHeartbeats 1200000 in
private theorem sliceAssignment_faces_k1 {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A B C D : Slice K} (hc : CompatibleSlices r 1 A B C D)
    (j : Fin 5) (b : Bool) : rawFace r (sliceAssignment r 1 A B C D) j b = 0 := by
  have hAB := hc.sumAB
  have hAC := hc.sumAC
  have hAD := hc.sumAD
  have hm0 := hc.moments 0
  have hm1 := hc.moments 1
  have hm2 := hc.moments 2
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  simp [doublePartsTable, Fin.sum_univ_succ, sliceData,
    sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
    sigma, moment, sum_slice_explicit, neighbor, momentP, momentQ,
    momentWeight, sliceVertex, stepToward] at hAB hAC hAD hm0 hm1 hm2
  norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
    Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
    OppositeVertex4.vertex, Fin.cons] at hAB hAC hAD hm0 hm1 hm2
  fin_cases j <;> cases b
  all_goals
    simp only [rawFace, sliceAssignment, doubleParts_insertNth]
    simp [doublePartsTable, Fin.sum_univ_succ, sliceData,
      sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
      sigma, moment, sum_slice_explicit, neighbor, momentP, momentQ,
      momentWeight, sliceVertex, stepToward]
    norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
      Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
      OppositeVertex4.vertex, Fin.cons]
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB + ((r 1)/(r 0)) * hAC + (-(r 1)/(r 0)) * hAD + (-1/(r 0)) * hm0
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hm0
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 1)) * hAC + (-(r 1)) * hAD
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAC
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 1)) * hAB + (-(r 1)) * hAD
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 1)/(r 2)) * hAB + hAC + (-(r 1)/(r 2)) * hAD + (-1/(r 2)) * hm1
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hm1
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 1)/(r 2)) * hAB + hAC + (-(r 1)/(r 2)) * hAD + (1/(r 3) - 1/(r 2)) * hm1 + (-1/(r 2)) * hm2
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 3)/(r 2)) * hm2

set_option maxHeartbeats 1200000 in
private theorem sliceAssignment_faces_k2 {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A B C D : Slice K} (hc : CompatibleSlices r 2 A B C D)
    (j : Fin 5) (b : Bool) : rawFace r (sliceAssignment r 2 A B C D) j b = 0 := by
  have hAB := hc.sumAB
  have hAC := hc.sumAC
  have hAD := hc.sumAD
  have hm0 := hc.moments 0
  have hm1 := hc.moments 1
  have hm2 := hc.moments 2
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  simp [doublePartsTable, Fin.sum_univ_succ, sliceData,
    sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
    sigma, moment, sum_slice_explicit, neighbor, momentP, momentQ,
    momentWeight, sliceVertex, stepToward] at hAB hAC hAD hm0 hm1 hm2
  norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
    Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
    OppositeVertex4.vertex, Fin.cons] at hAB hAC hAD hm0 hm1 hm2
  fin_cases j <;> cases b
  all_goals
    simp only [rawFace, sliceAssignment, doubleParts_insertNth]
    simp [doublePartsTable, Fin.sum_univ_succ, sliceData,
      sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
      sigma, moment, sum_slice_explicit, neighbor, momentP, momentQ,
      momentWeight, sliceVertex, stepToward]
    norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
      Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
      OppositeVertex4.vertex, Fin.cons]
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB + ((r 2)/(r 1)) * hAC + (-(r 2)/(r 1)) * hAD + (-1/(r 1)) * hm0 + (-1/(r 1) + 1/(r 0)) * hm1
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 0)/(r 1)) * hm0
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB + ((r 2)/(r 1)) * hAC + (-(r 2)/(r 1)) * hAD + (-1/(r 1)) * hm1
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hm1
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 2)) * hAC + (-(r 2)) * hAD
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAC
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 2)) * hAB + (-(r 2)) * hAD
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 2)/(r 3)) * hAB + hAC + (-(r 2)/(r 3)) * hAD + (-1/(r 3)) * hm2
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hm2

set_option maxHeartbeats 1200000 in
private theorem sliceAssignment_faces_k3 {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    {A B C D : Slice K} (hc : CompatibleSlices r 3 A B C D)
    (j : Fin 5) (b : Bool) : rawFace r (sliceAssignment r 3 A B C D) j b = 0 := by
  have hAB := hc.sumAB
  have hAC := hc.sumAC
  have hAD := hc.sumAD
  have hm0 := hc.moments 0
  have hm1 := hc.moments 1
  have hm2 := hc.moments 2
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  simp [doublePartsTable, Fin.sum_univ_succ, sliceData,
    sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
    sigma, moment, sum_slice_explicit, neighbor, momentP, momentQ,
    momentWeight, sliceVertex, stepToward] at hAB hAC hAD hm0 hm1 hm2
  norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
    Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
    OppositeVertex4.vertex, Fin.cons] at hAB hAC hAD hm0 hm1 hm2
  fin_cases j <;> cases b
  all_goals
    simp only [rawFace, sliceAssignment, doubleParts_insertNth]
    simp [doublePartsTable, Fin.sum_univ_succ, sliceData,
      sliceWeight, segreGrad, vtx, OppositeVertex4.vertex, Fin.insertNth, Fin.succAbove,
      sigma, moment, sum_slice_explicit, neighbor, momentP, momentQ,
      momentWeight, sliceVertex, stepToward]
    norm_num [Fin.prod_univ_four, Fin.prod_univ_three, Fin.univ_succ,
      Finset.filter_insert, Finset.filter_singleton, Nat.testBit, Fin.succAboveCases,
      OppositeVertex4.vertex, Fin.cons]
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB + ((r 3)/(r 2)) * hAC + (-(r 3)/(r 2)) * hAD + (-1/(r 2)) * hm0 + (-1/(r 2) + (r 1)/((r 0)*(r 2))) * hm1 + (-1/(r 2) + 1/(r 1)) * hm2
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 0)/(r 2)) * hm0
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB + ((r 3)/(r 2)) * hAC + (-(r 3)/(r 2)) * hAD + (-1/(r 2)) * hm1 + (-1/(r 2) + 1/(r 1)) * hm2
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 1)/(r 2)) * hm1
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB + ((r 3)/(r 2)) * hAC + (-(r 3)/(r 2)) * hAD + (-1/(r 2)) * hm2
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hm2
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAB
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 3)) * hAC + (-(r 3)) * hAD
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      hAC
  · linear_combination (norm := (field_simp [hr0, hr1, hr2, hr3]; ring))
      ((r 3)) * hAB + (-(r 3)) * hAD

theorem sliceAssignment_all_faces {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (k : Fin 4) {A B C D : Slice K} (hc : CompatibleSlices r k A B C D)
    (j : Fin 5) (b : Bool) : rawFace r (sliceAssignment r k A B C D) j b = 0 := by
  fin_cases k
  · exact sliceAssignment_faces_k0 hr hc j b
  · exact sliceAssignment_faces_k1 hr hc j b
  · exact sliceAssignment_faces_k2 hr hc j b
  · exact sliceAssignment_faces_k3 hr hc j b

end IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge
