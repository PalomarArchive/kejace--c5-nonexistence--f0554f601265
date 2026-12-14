/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine

/-!
# R1: the fourteen-dimensional common-image closure certificate

Coordinates are the report's first fourteen subset coordinates; the omitted lag is `l0`.
The fourteen selected witnesses are exactly target zero's saved det-minus-one minor.
An explicit inverse certifies full closure, retaining every nonzero gradient scale P.
-/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

open Matrix IntegrableSystems.Cube
open IntegrableSystems.BHCC

variable {K : Type*} [Field K] [CharZero K]

/-- R1's normalized gradient with its nonzero scale retained. -/
def r1Grad (P : K) : Fin 15 → K :=
  ![0, 0, 0, 0, 0, P, -P, P, P, -P, P, 0, 0, 0, 0]

/-- Coordinates on the common image, omitting the lag `l0`. -/
def r1Rows : Fin 14 → Fin 15 :=
  ![0, 1, 2, 3, 4, 10, 9, 8, 7, 6, 5, 14, 13, 12]

/-- R1's five maps to the fourteen common-image coordinates. -/
def r1Mat (P : K) (i : Fin 5) : Matrix (Fin 14) (Fin 26) K :=
  (tauMat (fun _ ↦ r1Grad P) i).submatrix r1Rows id

private theorem r1_lowCol : ∀ i r, tauLowCol i r =
  (![![1, 6, 7, 8, 9, 21, 20, 19, 18, 17, 16], ![2, 6, 10, 11, 12, 24, 23, 22, 18, 17, 16], ![3, 7,
    10, 13, 14, 25, 23, 22, 20, 19, 16], ![4, 8, 11, 13, 15, 25, 24, 22, 21, 19, 17], ![5, 9, 12,
    14, 15, 25, 24, 23, 21, 20, 18]]) i r := by decide

private theorem r1_w3Col : ∀ i r, tauW3Col i r =
  (![![0, 2, 3, 4, 5, 15, 14, 13, 12, 11, 10, 25, 24, 23, 22], ![0, 1, 3, 4, 5, 15, 14, 13, 9, 8, 7,
    25, 21, 20, 19], ![0, 1, 2, 4, 5, 15, 12, 11, 9, 8, 6, 24, 21, 18, 17], ![0, 1, 2, 3, 5, 14, 12,
    10, 9, 7, 6, 23, 20, 18, 16], ![0, 1, 2, 3, 4, 13, 11, 10, 8, 7, 6, 22, 19, 17, 16]]) i r := by
    decide

private theorem r1Mat0_apply (P : K) (n : Fin 26 → K) :
    r1Mat P 0 *ᵥ n =
      ![n 1, n 6, n 7, n 8, n 9, n 16, n 17, n 18, n 19, n 20, n 21, P * n 6 + -P * n 7 + P * n 8 +
        P * n 10 + -P * n 11 + P * n 13, P * n 6 + -P * n 7 + P * n 9 + P * n 10 + -P * n 12 + P * n
        14, P * n 6 + -P * n 8 + P * n 9 + P * n 11 + -P * n 12 + P * n 15] := by
  funext r
  fin_cases r
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 0)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 1)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 2)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 3)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 4)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 10)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 9)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 8)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 7)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 6)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 0 n 5)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 0 n 3) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 0 n 2) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 0 n 1) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private def r1Lift0 (P : K) (y : Fin 14 → K) : Fin 26 → K :=
  ![0, y 0, 0, 0, 0, 0, y 1, y 2, y 3, y 4, -y 1 + y 2 + -y 4 + (y 12 / P), -y 1 + y 3 + -y 4 + (y
    13 / P), 0, -y 1 + (y 11 / P) + -(y 12 / P) + (y 13 / P), 0, 0, y 5, y 6, y 7, y 8, y 9, y 10,
    0, 0, 0, 0]

private theorem r1Lift0_image (P : K) (hP : P ≠ 0) (y : Fin 14 → K) :
    r1Mat P 0 *ᵥ r1Lift0 P y = y := by
  rw [r1Mat0_apply]
  funext r
  fin_cases r <;> simp [r1Lift0] <;> field_simp <;> ring

private theorem r1Mat1_apply (P : K) (n : Fin 26 → K) :
    r1Mat P 1 *ᵥ n =
      ![n 2, n 6, n 10, n 11, n 12, n 16, n 17, n 18, n 22, n 23, n 24, P * n 6 + -P * n 7 + P * n 8
        + P * n 10 + -P * n 11 + P * n 13, P * n 6 + -P * n 7 + P * n 9 + P * n 10 + -P * n 12 + P *
        n 14, P * n 6 + -P * n 8 + P * n 9 + P * n 11 + -P * n 12 + P * n 15] := by
  funext r
  fin_cases r
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 0)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 1)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 2)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 3)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 4)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 10)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 9)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 8)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 7)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 6)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 1 n 5)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 1 n 3) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 1 n 2) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 1 n 1) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private def r1Lift1 (P : K) (y : Fin 14 → K) : Fin 26 → K :=
  ![0, 0, y 0, 0, 0, 0, y 1, y 1 + y 2 + -y 4 + -(y 12 / P), y 1 + y 3 + -y 4 + -(y 13 / P), 0, y 2,
    y 3, y 4, -y 1 + (y 11 / P) + -(y 12 / P) + (y 13 / P), 0, 0, y 5, y 6, y 7, 0, 0, 0, y 8, y 9,
    y 10, 0]

private theorem r1Lift1_image (P : K) (hP : P ≠ 0) (y : Fin 14 → K) :
    r1Mat P 1 *ᵥ r1Lift1 P y = y := by
  rw [r1Mat1_apply]
  funext r
  fin_cases r <;> simp [r1Lift1] <;> field_simp <;> ring

private theorem r1Mat2_apply (P : K) (n : Fin 26 → K) :
    r1Mat P 2 *ᵥ n =
      ![n 3, n 7, n 10, n 13, n 14, n 16, n 19, n 20, n 22, n 23, n 25, P * n 6 + -P * n 7 + P * n 8
        + P * n 10 + -P * n 11 + P * n 13, P * n 6 + -P * n 7 + P * n 9 + P * n 10 + -P * n 12 + P *
        n 14, P * n 7 + -P * n 8 + P * n 9 + P * n 13 + -P * n 14 + P * n 15] := by
  funext r
  fin_cases r
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 0)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 1)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 2)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 3)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 4)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 10)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 9)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 8)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 7)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 6)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 2 n 5)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 2 n 3) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 2 n 2) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 2 n 1) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private def r1Lift2 (P : K) (y : Fin 14 → K) : Fin 26 → K :=
  ![0, 0, 0, y 0, 0, 0, y 1 + -y 2 + -y 4 + (y 12 / P), y 1, y 1 + y 3 + -y 4 + -(y 13 / P), 0, y 2,
    y 1 + (2) * y 3 + (-2) * y 4 + -(y 11 / P) + (y 12 / P) + -(y 13 / P), 0, y 3, y 4, 0, y 5, 0,
    0, y 6, y 7, 0, y 8, y 9, 0, y 10]

private theorem r1Lift2_image (P : K) (hP : P ≠ 0) (y : Fin 14 → K) :
    r1Mat P 2 *ᵥ r1Lift2 P y = y := by
  rw [r1Mat2_apply]
  funext r
  fin_cases r <;> simp [r1Lift2] <;> field_simp <;> ring

private theorem r1Mat3_apply (P : K) (n : Fin 26 → K) :
    r1Mat P 3 *ᵥ n =
      ![n 4, n 8, n 11, n 13, n 15, n 17, n 19, n 21, n 22, n 24, n 25, P * n 6 + -P * n 7 + P * n 8
        + P * n 10 + -P * n 11 + P * n 13, P * n 6 + -P * n 8 + P * n 9 + P * n 11 + -P * n 12 + P *
        n 15, P * n 7 + -P * n 8 + P * n 9 + P * n 13 + -P * n 14 + P * n 15] := by
  funext r
  fin_cases r
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 0)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 1)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 2)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 3)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 4)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 10)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 9)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 8)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 7)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 6)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 3 n 5)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 3 n 3) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 3 n 2) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 3 n 1) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private def r1Lift3 (P : K) (y : Fin 14 → K) : Fin 26 → K :=
  ![0, 0, 0, 0, y 0, 0, y 1 + -y 2 + -y 4 + (y 12 / P), y 1 + -y 3 + -y 4 + (y 13 / P), y 1, 0, -y 1
    + (2) * y 2 + (-2) * y 3 + (y 11 / P) + -(y 12 / P) + (y 13 / P), y 2, 0, y 3, 0, y 4, 0, y 5,
    0, y 6, 0, y 7, y 8, 0, y 9, y 10]

private theorem r1Lift3_image (P : K) (hP : P ≠ 0) (y : Fin 14 → K) :
    r1Mat P 3 *ᵥ r1Lift3 P y = y := by
  rw [r1Mat3_apply]
  funext r
  fin_cases r <;> simp [r1Lift3] <;> field_simp <;> ring

private theorem r1Mat4_apply (P : K) (n : Fin 26 → K) :
    r1Mat P 4 *ᵥ n =
      ![n 5, n 9, n 12, n 14, n 15, n 18, n 20, n 21, n 23, n 24, n 25, P * n 6 + -P * n 7 + P * n 9
        + P * n 10 + -P * n 12 + P * n 14, P * n 6 + -P * n 8 + P * n 9 + P * n 11 + -P * n 12 + P *
        n 15, P * n 7 + -P * n 8 + P * n 9 + P * n 13 + -P * n 14 + P * n 15] := by
  funext r
  fin_cases r
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 0)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 1)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 2)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 3)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 4)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 10)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 9)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 8)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 7)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 6)
  · simpa [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, r1Rows, r1_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) 4 n 5)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 4 n 3) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 4 n 2) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) 4 n 1) using 1 <;>
      simp [r1Mat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
        r1Rows, r1Grad, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private def r1Lift4 (P : K) (y : Fin 14 → K) : Fin 26 → K :=
  ![0, 0, 0, 0, 0, y 0, -y 1 + y 2 + -y 4 + (y 12 / P), -y 1 + y 3 + -y 4 + (y 13 / P), 0, y 1, -y 1
    + (y 11 / P) + -(y 12 / P) + (y 13 / P), 0, y 2, 0, y 3, y 4, 0, 0, y 5, 0, y 6, y 7, 0, y 8, y
    9, y 10]

private theorem r1Lift4_image (P : K) (hP : P ≠ 0) (y : Fin 14 → K) :
    r1Mat P 4 *ᵥ r1Lift4 P y = y := by
  rw [r1Mat4_apply]
  funext r
  fin_cases r <;> simp [r1Lift4] <;> field_simp <;> ring

private def r1Source : Fin 14 → Fin 5 :=
  ![1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4]

private def r1Input (k : Fin 14) : Fin 26 → K :=
  (![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0,
    0, 0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) k

private def r1Basis (P : K) (k : Fin 14) : Fin 14 → K :=
  (![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0,
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1 * P], ![0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1 * P], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0,
    0, 1, 0, 0, 0, 0, 0, 0], ![0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1 * P, 0], ![0, 0, 0, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1 * P, 0, 0]]) k

private theorem r1Input_kernel (P : K) (k : Fin 14) :
    r1Mat P (r1Source k) *ᵥ r1Input k = 0 := by
  funext r
  fin_cases k <;> fin_cases r <;>
    norm_num [r1Source, r1Input, r1Basis, r1Mat0_apply, r1Mat1_apply, r1Mat2_apply, r1Mat3_apply, r1Mat4_apply] <;> ring

private theorem r1Input_image (P : K) (k : Fin 14) :
    r1Mat P (0) *ᵥ r1Input k = r1Basis P k := by
  funext r
  fin_cases k <;> fin_cases r <;>
    norm_num [r1Source, r1Input, r1Basis, r1Mat0_apply, r1Mat1_apply, r1Mat2_apply, r1Mat3_apply, r1Mat4_apply] <;> ring

private def r1Weights (P : K) (y : Fin 14 → K) : Fin 14 → K :=
  ![y 0, y 1 + y 4 + -(y 11 / P), -y 1 + y 2 + -y 4 + (y 12 / P), y 1 + y 3 + -y 4 + (-2) * (y 11 /
    P) + (2) * (y 12 / P) + -(y 13 / P), y 8, y 9, y 10, -y 1 + (y 11 / P) + -(y 12 / P), -y 1 + (y
    11 / P) + -(y 12 / P) + (y 13 / P), y 6, y 7, (y 12 / P), y 5, (y 11 / P)]

private theorem r1Basis_decomposition (P : K) (hP : P ≠ 0) (y : Fin 14 → K) :
    ∑ k : Fin 14, r1Weights P y k • r1Basis P k = y := by
  funext r
  fin_cases r <;>
    simp [r1Weights, r1Basis, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- Every R1 face is onto the fourteen common-image coordinates. -/
theorem r1_onto (P : K) (hP : P ≠ 0) (i : Fin 5) :
    Function.Surjective (fun n ↦ r1Mat P i *ᵥ n) := by
  fin_cases i
  · exact fun y ↦ ⟨r1Lift0 P y, r1Lift0_image P hP y⟩
  · exact fun y ↦ ⟨r1Lift1 P y, r1Lift1_image P hP y⟩
  · exact fun y ↦ ⟨r1Lift2 P y, r1Lift2_image P hP y⟩
  · exact fun y ↦ ⟨r1Lift3 P y, r1Lift3_image P hP y⟩
  · exact fun y ↦ ⟨r1Lift4 P y, r1Lift4_image P hP y⟩

/-- The saved target-zero minor gives full closure in common-image coordinates. -/
theorem r1_full_closure (P : K) (hP : P ≠ 0) (T : Submodule K (Fin 14 → K))
    (hT : ∀ j : Fin 5, ∀ n : Fin 26 → K,
      r1Mat P j *ᵥ n ∈ T → r1Mat P 0 *ᵥ n ∈ T) (y : Fin 14 → K) : y ∈ T := by
  have hb (k : Fin 14) : r1Basis P k ∈ T := by
    have hm := hT (r1Source k) (r1Input k) (by rw [r1Input_kernel]; exact T.zero_mem)
    rwa [r1Input_image] at hm
  rw [← r1Basis_decomposition P hP y]
  exact T.sum_mem fun k _ ↦ T.smul_mem _ (hb k)

/-- The four lag rows and singleton rows have the advertised common annihilator. -/
theorem r1_annihilator (P : K) (i : Fin 5) (n : Fin 26 → K) :
    let y := tauMat (fun _ ↦ r1Grad P) i *ᵥ n
    P * (y 1 - y 2 + y 3 - y 4) + y 11 - y 12 + y 13 - y 14 = 0 := by
  dsimp only
  have hl1 : (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) 1 = n (tauLowCol i 1) := by
    simpa using (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) i n 1)
  have hl2 : (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) 2 = n (tauLowCol i 2) := by
    simpa using (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) i n 2)
  have hl3 : (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) 3 = n (tauLowCol i 3) := by
    simpa using (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) i n 3)
  have hl4 : (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) 4 = n (tauLowCol i 4) := by
    simpa using (tauMat_mulVec_lt11 (fun _ ↦ r1Grad P) i n 4)
  have hw0 : (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) 11 =
      ∑ t : Fin 15, r1Grad P t * n (tauW3Col (i.succAbove 0) t) := by
    simpa using (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) i n 0)
  have hw1 : (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) 12 =
      ∑ t : Fin 15, r1Grad P t * n (tauW3Col (i.succAbove 1) t) := by
    simpa using (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) i n 1)
  have hw2 : (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) 13 =
      ∑ t : Fin 15, r1Grad P t * n (tauW3Col (i.succAbove 2) t) := by
    simpa using (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) i n 2)
  have hw3 : (tauMat (fun _ ↦ r1Grad P) i *ᵥ n) 14 =
      ∑ t : Fin 15, r1Grad P t * n (tauW3Col (i.succAbove 3) t) := by
    simpa using (tauMat_mulVec_w3 (fun _ ↦ r1Grad P) i n 3)
  rw [hl1, hl2, hl3, hl4, hw0, hw1, hw2, hw3]
  fin_cases i <;>
    norm_num [r1Grad, r1_lowCol, r1_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

#print axioms r1_annihilator
#print axioms r1_onto
#print axioms r1_full_closure

/-- The common annihilator of the five R1 images, in `v4Low` order. -/
def r1H (P : K) : Fin 15 → K := ![0, P, -P, P, -P, 0, 0, 0, 0, 0, 0, 1, -1, 1, -1]

/-- The second annihilator of the eight collapse tangent images. -/
def r1D : Fin 15 → K := ![0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Collapse tangent coordinates: singleton and pair values away from d are common. -/
def r1CollapseRep (d : Fin 5) (col : Fin 26) : Fin 26 :=
  (![![0, 1, 2, 2, 2, 2, 6, 7, 8, 9, 10, 10, 10, 10, 10, 10, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25], ![0, 1, 2, 1, 1, 1, 6, 7, 7, 7, 10, 11, 12, 7, 7, 7, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25], ![0, 1, 1, 3, 1, 1, 6, 7, 6, 6, 10, 6, 6, 13, 14, 6, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25], ![0, 1, 1, 1, 4, 1, 6, 6, 8, 6, 6, 11, 6, 13, 6, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25], ![0, 1, 1, 1, 1, 5, 6, 6, 6, 9, 6, 6, 12, 6, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25]]) d col

private def r1CollapseFace : Fin 13 → Fin 5 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4]

private def r1CollapseTarget : Fin 13 → Fin 5 :=
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0]

private def r1CollapseInput (k : Fin 13) : Fin 26 → K :=
  (![![0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
    0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) k

private def r1CollapseBasis (P : K) (k : Fin 13) : Fin 15 → K :=
  (![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 * P, 1
    * P, 1 * P], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1 * P, -1 * P], ![0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, -1 * P, 0, 1 * P], ![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 2 * P, 1 * P, 1 * P, 1 * P],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1 * P, 1 * P, 1 * P, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    -1 * P, 0, 1 * P, 0]]) k

private theorem r1CollapseInput_fixed (k : Fin 13) :
    (fun col ↦ r1CollapseInput k (r1CollapseRep (r1CollapseFace k) col)) =
      (r1CollapseInput k : Fin 26 → K) := by
  funext col
  fin_cases k <;> fin_cases col <;>
    norm_num [r1CollapseInput, r1CollapseRep, r1CollapseFace]

private theorem r1Collapse_projected (P : K) (k : Fin 13) :
    r1Mat P (r1CollapseTarget k) *ᵥ r1CollapseInput k =
      fun q ↦ r1CollapseBasis P k (r1Rows q) := by
  funext q
  fin_cases k <;> fin_cases q <;>
    norm_num [r1CollapseTarget, r1CollapseInput, r1CollapseBasis, r1Rows,
      r1Mat0_apply, r1Mat1_apply, r1Mat2_apply, r1Mat3_apply, r1Mat4_apply] <;> ring

private theorem r1Collapse_image (P : K) (k : Fin 13) :
    tauMat (fun _ ↦ r1Grad P) (r1CollapseTarget k) *ᵥ r1CollapseInput k =
      r1CollapseBasis P k := by
  have hp (q : Fin 14) :
      (tauMat (fun _ ↦ r1Grad P) (r1CollapseTarget k) *ᵥ r1CollapseInput k) (r1Rows q) =
        r1CollapseBasis P k (r1Rows q) := congrFun (r1Collapse_projected P k) q
  have hn := r1_annihilator P (r1CollapseTarget k) (r1CollapseInput k)
  have hb : P * (r1CollapseBasis P k 1 - r1CollapseBasis P k 2 +
      r1CollapseBasis P k 3 - r1CollapseBasis P k 4) + r1CollapseBasis P k 11 -
      r1CollapseBasis P k 12 + r1CollapseBasis P k 13 - r1CollapseBasis P k 14 = 0 := by
    fin_cases k <;> norm_num [r1CollapseBasis] <;> ring
  funext r
  fin_cases r
  · simpa [r1Rows] using hp 0
  · simpa [r1Rows] using hp 1
  · simpa [r1Rows] using hp 2
  · simpa [r1Rows] using hp 3
  · simpa [r1Rows] using hp 4
  · simpa [r1Rows] using hp 10
  · simpa [r1Rows] using hp 9
  · simpa [r1Rows] using hp 8
  · simpa [r1Rows] using hp 7
  · simpa [r1Rows] using hp 6
  · simpa [r1Rows] using hp 5
  · have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    have h4 := hp 4
    have h12 := hp 13
    have h13 := hp 12
    have h14 := hp 11
    simp [r1Rows] at h1 h2 h3 h4 h12 h13 h14
    have he : (tauMat (fun _ ↦ r1Grad P) (r1CollapseTarget k) *ᵥ r1CollapseInput k)
        (11 : Fin 15) = r1CollapseBasis P k 11 := by
      linear_combination hn - hb - P * h1 + P * h2 - P * h3 + P * h4 + h12 - h13 + h14
    simpa using he
  · simpa [r1Rows] using hp 13
  · simpa [r1Rows] using hp 12
  · simpa [r1Rows] using hp 11

private def r1CollapseWeights (P : K) (j : Fin 15) : Fin 13 → K :=
  (![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 1], ![0, 0, 1, 1, 0, 0, 0,
    0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1/P, -1/P, 0, 0, 0, 0, 0, 0, 0, 0, -1/P], ![0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1/P], ![0, 0, -1/P, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1/P]]) j

/-- The rank-thirteen collapse certificate identifies the full two-dimensional annihilator. -/
theorem r1_collapse_annihilator (P : K) (hP : P ≠ 0) (U : Fin 15 → K)
    (hvan : ∀ d ∈ ({0, 4} : Finset (Fin 5)), ∀ i : Fin 5, i ≠ d → ∀ n : Fin 26 → K,
      ∑ r : Fin 15, U r *
        (tauMat (fun _ ↦ r1Grad P) i *ᵥ (fun col ↦ n (r1CollapseRep d col))) r = 0) :
    U = U 11 • r1H P + (U 2 + P * U 11) • r1D := by
  have hrel (k : Fin 13) : ∑ r : Fin 15, U r * r1CollapseBasis P k r = 0 := by
    have hd : r1CollapseFace k ∈ ({0, 4} : Finset (Fin 5)) := by fin_cases k <;> decide
    have hi : r1CollapseTarget k ≠ r1CollapseFace k := by fin_cases k <;> decide
    have he := hvan _ hd _ hi (r1CollapseInput k)
    rwa [r1CollapseInput_fixed, r1Collapse_image] at he
  funext j
  have he : U j - U 11 * r1H P j - (U 2 + P * U 11) * r1D j =
      ∑ k : Fin 13, r1CollapseWeights P j k *
        (∑ r : Fin 15, U r * r1CollapseBasis P k r) := by
    fin_cases j <;>
      simp [r1CollapseWeights, r1CollapseBasis, r1H, r1D, Fin.sum_univ_succ] <;>
      field_simp <;> ring
  simp only [hrel, mul_zero, Finset.sum_const_zero] at he
  change U j = U 11 * r1H P j + (U 2 + P * U 11) * r1D j
  linear_combination he

#print axioms r1_collapse_annihilator

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
