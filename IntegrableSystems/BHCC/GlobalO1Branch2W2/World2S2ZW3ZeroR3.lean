/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2TwoLagRegDefs
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertDispatch

/-!
# R3: onto faces and full one-step closure

The fifteen witnesses are the exact certificate in Astra's `closure_certificates.json`.
Their image determinant in the report's subset order is -4. An explicit inverse gives
full closure in the library's `v4Low` order. All identities are checked over an arbitrary
characteristic-zero field, with the nonzero gradient scale `P` retained.
-/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

open MvPolynomial Matrix IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K] [CharZero K]

/-- R3's gradient in the library's low-vertex order. -/
def r3Grad (P : K) : Fin 15 → K :=
  ![0, 0, 0, 0, 0, P, -P, -P, P, -P, P, 0, 0, 0, 0]

/-- R3 face matrices with the actual gradient scale. -/
def r3Mat (P : K) (i : Fin 5) := tauMat (fun _ ↦ r3Grad P) i

/-- The usable faces of R3. -/
def r3Faces : Finset (Fin 5) := {0, 1, 3, 4}

private theorem r3_lowCol : ∀ i r, tauLowCol i r =
  (![![1, 6, 7, 8, 9, 21, 20, 19, 18, 17, 16], ![2, 6, 10, 11, 12, 24, 23, 22, 18, 17, 16], ![3, 7,
    10, 13, 14, 25, 23, 22, 20, 19, 16], ![4, 8, 11, 13, 15, 25, 24, 22, 21, 19, 17], ![5, 9, 12,
    14, 15, 25, 24, 23, 21, 20, 18]]) i r := by decide

private theorem r3_w3Col : ∀ i r, tauW3Col i r =
  (![![0, 2, 3, 4, 5, 15, 14, 13, 12, 11, 10, 25, 24, 23, 22], ![0, 1, 3, 4, 5, 15, 14, 13, 9, 8, 7,
    25, 21, 20, 19], ![0, 1, 2, 4, 5, 15, 12, 11, 9, 8, 6, 24, 21, 18, 17], ![0, 1, 2, 3, 5, 14, 12,
    10, 9, 7, 6, 23, 20, 18, 16], ![0, 1, 2, 3, 4, 13, 11, 10, 8, 7, 6, 22, 19, 17, 16]]) i r := by
    decide

private theorem r3Mat0_apply (P : K) (n : Fin 26 → K) :
    r3Mat P 0 *ᵥ n =
      ![n 1, n 6, n 7, n 8, n 9, n 21, n 20, n 19, n 18, n 17, n 16, P * n 7 + -P * n 8 + P * n 9 +
        -P * n 13 + -P * n 14 + P * n 15, P * n 6 + -P * n 8 + P * n 9 + -P * n 11 + -P * n 12 + P *
        n 15, P * n 6 + -P * n 7 + P * n 9 + -P * n 10 + -P * n 12 + P * n 14, P * n 6 + -P * n 7 +
        P * n 8 + -P * n 10 + -P * n 11 + P * n 13] := by
  funext r
  fin_cases r
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 0)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 1)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 2)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 3)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 4)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 5)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 6)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 7)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 8)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 9)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 0 n 10)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 0 n 0) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 0 n 1) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 0 n 2) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 0 n 3) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring

private theorem r3Mat1_apply (P : K) (n : Fin 26 → K) :
    r3Mat P 1 *ᵥ n =
      ![n 2, n 6, n 10, n 11, n 12, n 24, n 23, n 22, n 18, n 17, n 16, P * n 10 + -P * n 11 + P * n
        12 + -P * n 13 + -P * n 14 + P * n 15, P * n 6 + -P * n 8 + P * n 9 + -P * n 11 + -P * n 12
        + P * n 15, P * n 6 + -P * n 7 + P * n 9 + -P * n 10 + -P * n 12 + P * n 14, P * n 6 + -P *
        n 7 + P * n 8 + -P * n 10 + -P * n 11 + P * n 13] := by
  funext r
  fin_cases r
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 0)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 1)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 2)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 3)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 4)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 5)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 6)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 7)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 8)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 9)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 1 n 10)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 1 n 0) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 1 n 1) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 1 n 2) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 1 n 3) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring

private theorem r3Mat3_apply (P : K) (n : Fin 26 → K) :
    r3Mat P 3 *ᵥ n =
      ![n 4, n 8, n 11, n 13, n 15, n 25, n 24, n 22, n 21, n 19, n 17, P * n 10 + -P * n 11 + P * n
        12 + -P * n 13 + -P * n 14 + P * n 15, P * n 7 + -P * n 8 + P * n 9 + -P * n 13 + -P * n 14
        + P * n 15, P * n 6 + -P * n 8 + P * n 9 + -P * n 11 + -P * n 12 + P * n 15, P * n 6 + -P *
        n 7 + P * n 8 + -P * n 10 + -P * n 11 + P * n 13] := by
  funext r
  fin_cases r
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 0)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 1)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 2)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 3)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 4)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 5)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 6)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 7)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 8)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 9)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 3 n 10)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 3 n 0) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 3 n 1) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 3 n 2) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 3 n 3) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring

private theorem r3Mat4_apply (P : K) (n : Fin 26 → K) :
    r3Mat P 4 *ᵥ n =
      ![n 5, n 9, n 12, n 14, n 15, n 25, n 24, n 23, n 21, n 20, n 18, P * n 10 + -P * n 11 + P * n
        12 + -P * n 13 + -P * n 14 + P * n 15, P * n 7 + -P * n 8 + P * n 9 + -P * n 13 + -P * n 14
        + P * n 15, P * n 6 + -P * n 8 + P * n 9 + -P * n 11 + -P * n 12 + P * n 15, P * n 6 + -P *
        n 7 + P * n 9 + -P * n 10 + -P * n 12 + P * n 14] := by
  funext r
  fin_cases r
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 0)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 1)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 2)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 3)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 4)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 5)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 6)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 7)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 8)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 9)
  · simpa [r3Mat, r3_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r3Grad P) 4 n 10)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 4 n 0) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 4 n 1) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 4 n 2) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r3Grad P) 4 n 3) using 1 <;>
      simp [r3Mat, r3Grad, r3_w3Col, Fin.sum_univ_succ, Fin.succAbove] <;> ring

/-- A right inverse for face 0. -/
def r3Lift0 (P : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, y 0, 0, 0, 0, 0, y 1, y 2, y 3, y 4, (1/2) * y 1 + (-1/2) * y 2 + (1/2) * y 3 + (1/2) * y 4 +
    (-1/2) * (y 11 / P) + (1/2) * (y 12 / P) + (-1/2) * (y 13 / P) + (-1/2) * (y 14 / P), (1/2) * y
    1 + (1/2) * y 2 + (-1/2) * y 3 + (1/2) * y 4 + (-1/2) * (y 11 / P) + (-1/2) * (y 12 / P) + (1/2)
    * (y 13 / P) + (-1/2) * (y 14 / P), (1/2) * y 1 + (-1/2) * y 2 + (-1/2) * y 3 + (1/2) * y 4 +
    (1/2) * (y 11 / P) + (-1/2) * (y 12 / P) + (-1/2) * (y 13 / P) + (1/2) * (y 14 / P), y 2 + -y 3
    + y 4 + -(y 11 / P), 0, 0, y 10, y 9, y 8, y 7, y 6, y 5, 0, 0, 0, 0]

theorem r3Lift0_image (P : K) (hP : P ≠ 0) (y : Fin 15 → K) :
    r3Mat P 0 *ᵥ r3Lift0 P y = y := by
  rw [r3Mat0_apply]
  funext r
  fin_cases r <;> simp [r3Lift0] <;> field_simp <;> ring

/-- A right inverse for face 1. -/
def r3Lift1 (P : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, 0, y 0, 0, 0, 0, y 1, (3/2) * y 1 + (-1/2) * y 2 + (-3/2) * y 3 + (-1/2) * y 4 + (-1/2) * (y
    11 / P) + (-1/2) * (y 12 / P) + (-1/2) * (y 13 / P) + (-1/2) * (y 14 / P), y 1 + -y 3 + -y 4 +
    -(y 12 / P), 0, y 2, y 3, y 4, (-1/2) * y 1 + (1/2) * y 2 + (1/2) * y 3 + (1/2) * y 4 + (-1/2) *
    (y 11 / P) + (1/2) * (y 12 / P) + (-1/2) * (y 13 / P) + (1/2) * (y 14 / P), (1/2) * y 1 + (1/2)
    * y 2 + (-3/2) * y 3 + (1/2) * y 4 + (-1/2) * (y 11 / P) + (-1/2) * (y 12 / P) + (1/2) * (y 13 /
    P) + (-1/2) * (y 14 / P), 0, y 10, y 9, y 8, 0, 0, 0, y 7, y 6, y 5, 0]

theorem r3Lift1_image (P : K) (hP : P ≠ 0) (y : Fin 15 → K) :
    r3Mat P 1 *ᵥ r3Lift1 P y = y := by
  rw [r3Mat1_apply]
  funext r
  fin_cases r <;> simp [r3Lift1] <;> field_simp <;> ring

/-- A right inverse for face 3. -/
def r3Lift3 (P : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, 0, 0, 0, y 0, 0, (1/2) * y 1 + (3/2) * y 2 + (1/2) * y 3 + (-3/2) * y 4 + (1/2) * (y 11 / P)
    + (1/2) * (y 12 / P) + (1/2) * (y 13 / P) + (1/2) * (y 14 / P), y 1 + y 3 + -y 4 + (y 12 / P), y
    1, 0, (1/2) * y 1 + (1/2) * y 2 + (1/2) * y 3 + (-1/2) * y 4 + (1/2) * (y 11 / P) + (-1/2) * (y
    12 / P) + (1/2) * (y 13 / P) + (-1/2) * (y 14 / P), y 2, (-1/2) * y 1 + (1/2) * y 2 + (1/2) * y
    3 + (-1/2) * y 4 + (1/2) * (y 11 / P) + (1/2) * (y 12 / P) + (-1/2) * (y 13 / P) + (1/2) * (y 14
    / P), y 3, 0, y 4, 0, y 10, 0, y 9, 0, y 8, y 7, 0, y 6, y 5]

theorem r3Lift3_image (P : K) (hP : P ≠ 0) (y : Fin 15 → K) :
    r3Mat P 3 *ᵥ r3Lift3 P y = y := by
  rw [r3Mat3_apply]
  funext r
  fin_cases r <;> simp [r3Lift3] <;> field_simp <;> ring

/-- A right inverse for face 4. -/
def r3Lift4 (P : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, 0, 0, 0, 0, y 0, -y 1 + y 2 + -y 4 + (y 13 / P), (-1/2) * y 1 + (1/2) * y 2 + (1/2) * y 3 +
    (-1/2) * y 4 + (-1/2) * (y 11 / P) + (1/2) * (y 12 / P) + (1/2) * (y 13 / P) + (-1/2) * (y 14 /
    P), 0, y 1, (1/2) * y 1 + (-1/2) * y 2 + (1/2) * y 3 + (-1/2) * y 4 + (1/2) * (y 11 / P) +
    (-1/2) * (y 12 / P) + (1/2) * (y 13 / P) + (-1/2) * (y 14 / P), 0, y 2, (1/2) * y 1 + (1/2) * y
    2 + (-1/2) * y 3 + (1/2) * y 4 + (-1/2) * (y 11 / P) + (-1/2) * (y 12 / P) + (1/2) * (y 13 / P)
    + (-1/2) * (y 14 / P), y 3, y 4, 0, 0, y 10, 0, y 9, y 8, 0, y 7, y 6, y 5]

theorem r3Lift4_image (P : K) (hP : P ≠ 0) (y : Fin 15 → K) :
    r3Mat P 4 *ᵥ r3Lift4 P y = y := by
  rw [r3Mat4_apply]
  funext r
  fin_cases r <;> simp [r3Lift4] <;> field_simp <;> ring

private def r3Source : Fin 15 → Fin 5 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 3, 3, 3]

private def r3Target : Fin 15 → Fin 5 :=
  ![1, 1, 1, 1, 1, 1, 3, 4, 3, 3, 3, 3, 0, 0, 4]

private def r3Input (k : Fin 15) : Fin 26 → K :=
  (![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1,
    0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0,
    0, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) k

/-- The images of the fifteen kernel witnesses. -/
def r3Basis (P : K) (k : Fin 15) : Fin 15 → K :=
  (![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 2 * P, 0,
    0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1 * P, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
    0, 0, 0, 0], ![0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 2 * P, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0, 0,
    0, 0, 2 * P, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 * P, 0, 0], ![0, 1, 0, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, -1, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1 * P, 0], ![0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1 * P]]) k

private theorem r3Input_kernel (P : K) (k : Fin 15) :
    r3Mat P (r3Source k) *ᵥ r3Input k = 0 := by
  funext r
  fin_cases k <;> fin_cases r <;>
    norm_num [r3Source, r3Input, r3Mat0_apply, r3Mat1_apply,
      r3Mat3_apply, r3Mat4_apply] <;> ring

private theorem r3Input_image (P : K) (k : Fin 15) :
    r3Mat P (r3Target k) *ᵥ r3Input k = r3Basis P k := by
  funext r
  fin_cases k <;> fin_cases r <;>
    norm_num [r3Target, r3Input, r3Basis, r3Mat0_apply, r3Mat1_apply,
      r3Mat3_apply, r3Mat4_apply] <;> ring

def r3Weights (P : K) (y : Fin 15 → K) : Fin 15 → K :=
  ![y 0, -y 1 + y 4 + (y 12 / P) + (-2) * (y 13 / P) + (y 14 / P), -y 1 + -y 2 + y 3 + y 4 + (y 12 /
    P) + (-3) * (y 13 / P) + (y 14 / P), y 7, y 6, y 5, (1/4) * y 1 + (-3/4) * y 2 + (1/4) * y 3 +
    (-1/4) * y 4 + (1/4) * (y 11 / P) + (-1/4) * (y 12 / P) + (-1/4) * (y 13 / P) + (-1/4) * (y 14 /
    P), (1/4) * y 1 + (1/4) * y 2 + (1/4) * y 3 + (-1/4) * y 4 + (1/4) * (y 11 / P) + (-1/4) * (y 12
    / P) + (3/4) * (y 13 / P) + (-1/4) * (y 14 / P), (y 12 / P), y 1 + -(y 12 / P) + (y 13 / P) +
    -(y 14 / P), y 9, y 8, (y 13 / P), y 10, (y 14 / P)]

theorem r3Basis_decomposition (P : K) (hP : P ≠ 0) (y : Fin 15 → K) :
    ∑ k : Fin 15, r3Weights P y k • r3Basis P k = y := by
  funext r
  fin_cases r <;>
    simp [r3Weights, r3Basis, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

/-- The onto part of the R3 certificate. -/
theorem r3_onto (P : K) (hP : P ≠ 0) (i : Fin 5) (hi : i ∈ r3Faces) :
    Function.Surjective (fun n ↦ r3Mat P i *ᵥ n) := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 := by simpa [r3Faces] using hi
  rcases hi' with rfl | rfl | rfl | rfl
  · exact fun y ↦ ⟨r3Lift0 P y, r3Lift0_image P hP y⟩
  · exact fun y ↦ ⟨r3Lift1 P y, r3Lift1_image P hP y⟩
  · exact fun y ↦ ⟨r3Lift3 P y, r3Lift3_image P hP y⟩
  · exact fun y ↦ ⟨r3Lift4 P y, r3Lift4_image P hP y⟩

/-- R3 has full one-step closure using onto sources and onto targets only. -/
theorem r3_full_closure (P : K) (hP : P ≠ 0) (T : Submodule K (Fin 15 → K))
    (hT : ∀ i ∈ r3Faces, ∀ j ∈ r3Faces, ∀ n : Fin 26 → K,
      r3Mat P j *ᵥ n ∈ T → r3Mat P i *ᵥ n ∈ T) (y : Fin 15 → K) : y ∈ T := by
  have hb (k : Fin 15) : r3Basis P k ∈ T := by
    have hs : r3Source k ∈ r3Faces := by fin_cases k <;> decide
    have ht : r3Target k ∈ r3Faces := by fin_cases k <;> decide
    have hm := hT _ ht _ hs (r3Input k) (by rw [r3Input_kernel]; exact T.zero_mem)
    rwa [r3Input_image] at hm
  rw [← r3Basis_decomposition P hP y]
  exact T.sum_mem fun k _ ↦ T.smul_mem _ (hb k)

/-- The cascade contradiction at a single regular R3 point. -/
theorem false_of_r3_matrix [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) (P : K) (hP : P ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      r3Mat P i *ᵥ restrictV5 η) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcr⟩ := sing_reg_setup h hαx hAx
  have honto : ∀ i ∈ (r3Faces : Set (Fin 5)),
      Function.Surjective
        (RegCascade.act (regM Q (layB (x 0) (x 1) (x 2) (x 3)) i)) := by
    intro i hi y
    obtain ⟨n, hn⟩ := r3_onto P hP i hi y
    exact ⟨embedV5 n, (regM_embedV5 hG n i).trans hn⟩
  refine RegCascade.reg_false _ hF0 _ hF1 hcop hA0 hB0
    (r3Faces : Set (Fin 5)) (fun i _ j _ ↦ hcr i j) honto 0 fun T hT e _ ↦ ?_
  apply r3_full_closure P hP T _ e
  intro i hi j hj n hn
  have hmem : RegCascade.act (regM Q (layB (x 0) (x 1) (x 2) (x 3)) j)
      (embedV5 n) ∈ T := by rwa [regM_embedV5 hG]
  have hm := hT i hi j hj (embedV5 n) hmem
  rwa [regM_embedV5 hG] at hm

/-- R3's weight-two signs, in `w2V` order. -/
def r3Sign : Fin 6 → K := ![1, -1, -1, 1, -1, 1]

/-- R3 is impossible at any regular layered point, with no auxiliary geometry hypotheses. -/
theorem false_of_w3Zero_R3 [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) {P : K} (hP : P ≠ 0)
    (hc : normC Q x = 0)
    (ha : ∀ r : Fin 6, normA Q x r = r3Sign r * P)
    (hg : normG Q x = 0) : False := by
  have hgrad : cagVec (normC Q x) (normA Q x) (normG Q x) = r3Grad P := by
    rw [hc, hg]
    funext r
    fin_cases r <;> simp [cagVec, ha, r3Sign, r3Grad]
  apply false_of_r3_matrix h hαx hAx P hP
  intro η i
  have hm := tauUp_eq_tauMat_of_hW123
    (tauUp_layB_lagW3_eq_w123_of_splitProfX
      (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine h.hΔ hαx hAx) η i
  change _ = tauMat (fun _ ↦ cagVec (normC Q x) (normA Q x) (normG Q x)) i *ᵥ
    restrictV5 η at hm
  simpa only [hgrad, r3Mat] using hm

#print axioms r3Lift0_image
#print axioms r3Lift1_image
#print axioms r3Lift3_image
#print axioms r3Lift4_image
#print axioms r3Basis_decomposition
#print axioms r3_onto
#print axioms r3_full_closure
#print axioms false_of_r3_matrix
#print axioms false_of_w3Zero_R3

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
