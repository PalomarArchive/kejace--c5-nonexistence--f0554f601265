/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine

/-!
# R2: exact onto and full-closure certificates

Both charts in Astra's certificate are retained: c nonzero and c zero. Targets are 1 and 3;
all five source faces are required. This module does not assert the missing local-unit and
arbitrary-order usability bridge from SingData.
-/

@[expose] public section

set_option maxHeartbeats 2400000

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

open Matrix IntegrableSystems.Cube
open IntegrableSystems.BHCC

variable {K : Type*} [Field K] [CharZero K]

/-- R2's gradient; c is C/P, with C unrestricted. -/
def r2Grad (P c : K) : Fin 15 → K :=
  ![0, 0, P * c, -P * c, 0, P, -P, 0, P, -P, P, 0, 0, 0, 0]

/-- R2 face matrices. -/
def r2Mat (P c : K) (i : Fin 5) := tauMat (fun _ ↦ r2Grad P c) i

/-- The onto target faces. -/
def r2Faces : Finset (Fin 5) := {1, 3}

private theorem r2_lowCol : ∀ i r, tauLowCol i r =
  (![![1, 6, 7, 8, 9, 21, 20, 19, 18, 17, 16], ![2, 6, 10, 11, 12, 24, 23, 22, 18, 17, 16], ![3, 7,
    10, 13, 14, 25, 23, 22, 20, 19, 16], ![4, 8, 11, 13, 15, 25, 24, 22, 21, 19, 17], ![5, 9, 12,
    14, 15, 25, 24, 23, 21, 20, 18]]) i r := by decide

private theorem r2_w3Col : ∀ i r, tauW3Col i r =
  (![![0, 2, 3, 4, 5, 15, 14, 13, 12, 11, 10, 25, 24, 23, 22], ![0, 1, 3, 4, 5, 15, 14, 13, 9, 8, 7,
    25, 21, 20, 19], ![0, 1, 2, 4, 5, 15, 12, 11, 9, 8, 6, 24, 21, 18, 17], ![0, 1, 2, 3, 5, 14, 12,
    10, 9, 7, 6, 23, 20, 18, 16], ![0, 1, 2, 3, 4, 13, 11, 10, 8, 7, 6, 22, 19, 17, 16]]) i r := by
    decide

private theorem r2Mat0_apply (P c : K) (n : Fin 26 → K) :
    r2Mat P c 0 *ᵥ n =
      ![n 1, n 6, n 7, n 8, n 9, n 21, n 20, n 19, n 18, n 17, n 16, (c) * P * n 3 + (-c) * P * n 4
        + P * n 7 + -P * n 8 + P * n 9 + -P * n 14 + P * n 15, (c) * P * n 2 + (-c) * P * n 4 + P *
        n 6 + -P * n 8 + P * n 9 + -P * n 12 + P * n 15, (c) * P * n 2 + (-c) * P * n 3 + P * n 6 +
        -P * n 7 + P * n 9 + -P * n 12 + P * n 14, (c) * P * n 2 + (-c) * P * n 3 + P * n 6 + -P * n
        7 + P * n 8 + -P * n 11 + P * n 13] := by
  funext r
  fin_cases r
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 0)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 1)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 2)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 3)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 4)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 5)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 6)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 7)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 8)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 9)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 0 n 10)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 0 n 0) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 0 n 1) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 0 n 2) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 0 n 3) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private theorem r2Mat1_apply (P c : K) (n : Fin 26 → K) :
    r2Mat P c 1 *ᵥ n =
      ![n 2, n 6, n 10, n 11, n 12, n 24, n 23, n 22, n 18, n 17, n 16, (c) * P * n 3 + (-c) * P * n
        4 + P * n 10 + -P * n 11 + P * n 12 + -P * n 14 + P * n 15, (c) * P * n 2 + (-c) * P * n 4 +
        P * n 6 + -P * n 8 + P * n 9 + -P * n 12 + P * n 15, (c) * P * n 2 + (-c) * P * n 3 + P * n
        6 + -P * n 7 + P * n 9 + -P * n 12 + P * n 14, (c) * P * n 2 + (-c) * P * n 3 + P * n 6 + -P
        * n 7 + P * n 8 + -P * n 11 + P * n 13] := by
  funext r
  fin_cases r
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 0)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 1)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 2)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 3)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 4)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 5)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 6)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 7)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 8)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 9)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 1 n 10)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 1 n 0) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 1 n 1) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 1 n 2) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 1 n 3) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private theorem r2Mat2_apply (P c : K) (n : Fin 26 → K) :
    r2Mat P c 2 *ᵥ n =
      ![n 3, n 7, n 10, n 13, n 14, n 25, n 23, n 22, n 20, n 19, n 16, (c) * P * n 3 + (-c) * P * n
        4 + P * n 10 + -P * n 11 + P * n 12 + -P * n 14 + P * n 15, (c) * P * n 3 + (-c) * P * n 4 +
        P * n 7 + -P * n 8 + P * n 9 + -P * n 14 + P * n 15, (c) * P * n 2 + (-c) * P * n 3 + P * n
        6 + -P * n 7 + P * n 9 + -P * n 12 + P * n 14, (c) * P * n 2 + (-c) * P * n 3 + P * n 6 + -P
        * n 7 + P * n 8 + -P * n 11 + P * n 13] := by
  funext r
  fin_cases r
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 0)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 1)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 2)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 3)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 4)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 5)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 6)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 7)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 8)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 9)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 2 n 10)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 2 n 0) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 2 n 1) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 2 n 2) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 2 n 3) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private theorem r2Mat3_apply (P c : K) (n : Fin 26 → K) :
    r2Mat P c 3 *ᵥ n =
      ![n 4, n 8, n 11, n 13, n 15, n 25, n 24, n 22, n 21, n 19, n 17, (c) * P * n 3 + (-c) * P * n
        4 + P * n 10 + -P * n 11 + P * n 12 + -P * n 14 + P * n 15, (c) * P * n 3 + (-c) * P * n 4 +
        P * n 7 + -P * n 8 + P * n 9 + -P * n 14 + P * n 15, (c) * P * n 2 + (-c) * P * n 4 + P * n
        6 + -P * n 8 + P * n 9 + -P * n 12 + P * n 15, (c) * P * n 2 + (-c) * P * n 3 + P * n 6 + -P
        * n 7 + P * n 8 + -P * n 11 + P * n 13] := by
  funext r
  fin_cases r
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 0)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 1)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 2)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 3)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 4)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 5)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 6)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 7)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 8)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 9)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 3 n 10)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 3 n 0) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 3 n 1) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 3 n 2) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 3 n 3) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private theorem r2Mat4_apply (P c : K) (n : Fin 26 → K) :
    r2Mat P c 4 *ᵥ n =
      ![n 5, n 9, n 12, n 14, n 15, n 25, n 24, n 23, n 21, n 20, n 18, (c) * P * n 3 + (-c) * P * n
        4 + P * n 10 + -P * n 11 + P * n 12 + -P * n 14 + P * n 15, (c) * P * n 3 + (-c) * P * n 4 +
        P * n 7 + -P * n 8 + P * n 9 + -P * n 14 + P * n 15, (c) * P * n 2 + (-c) * P * n 4 + P * n
        6 + -P * n 8 + P * n 9 + -P * n 12 + P * n 15, (c) * P * n 2 + (-c) * P * n 3 + P * n 6 + -P
        * n 7 + P * n 9 + -P * n 12 + P * n 14] := by
  funext r
  fin_cases r
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 0)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 1)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 2)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 3)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 4)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 5)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 6)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 7)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 8)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 9)
  · simpa [r2Mat, r2_lowCol] using
      (tauMat_mulVec_lt11 (fun _ ↦ r2Grad P c) 4 n 10)
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 4 n 0) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 4 n 1) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 4 n 2) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring
  · convert (tauMat_mulVec_w3 (fun _ ↦ r2Grad P c) 4 n 3) using 1 <;>
      simp [r2Mat, r2Grad, r2_w3Col, Fin.succAbove, Fin.sum_univ_succ] <;> ring

private def r2Lift1 (P c : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, 0, y 0, 0, 0, 0, y 1, (c) * y 0 + y 1 + y 2 + -y 3 + -(y 11 / P) + -(y 13 / P), (c) * y 0 + y
    1 + -y 4 + -(y 12 / P), 0, y 2, y 3, y 4, (-c) * y 0 + -y 1 + y 2 + y 4 + -(y 11 / P) + (y 12 /
    P) + -(y 13 / P) + (y 14 / P), y 2 + -y 3 + y 4 + -(y 11 / P), 0, y 10, y 9, y 8, 0, 0, 0, y 7,
    y 6, y 5, 0]

private theorem r2Lift1_image (P c : K) (hP : P ≠ 0) (y : Fin 15 → K) :
    r2Mat P c 1 *ᵥ r2Lift1 P c y = y := by
  rw [r2Mat1_apply]
  funext r
  fin_cases r <;> simp [r2Lift1] <;> field_simp <;> ring

private def r2Lift3 (P c : K) (y : Fin 15 → K) : Fin 26 → K :=
  ![0, 0, 0, 0, y 0, 0, (c) * y 0 + y 2 + -y 3 + -y 4 + (y 12 / P) + (y 14 / P), (c) * y 0 + y 1 +
    -y 4 + (y 12 / P), y 1, 0, (c) * y 0 + y 1 + y 3 + -y 4 + (y 11 / P) + -(y 12 / P) + (y 13 / P)
    + -(y 14 / P), y 2, -y 1 + y 2 + -y 3 + (y 12 / P) + -(y 13 / P) + (y 14 / P), y 3, 0, y 4, 0, y
    10, 0, y 9, 0, y 8, y 7, 0, y 6, y 5]

private theorem r2Lift3_image (P c : K) (hP : P ≠ 0) (y : Fin 15 → K) :
    r2Mat P c 3 *ᵥ r2Lift3 P c y = y := by
  rw [r2Mat3_apply]
  funext r
  fin_cases r <;> simp [r2Lift3] <;> field_simp <;> ring

private def r2NonzeroSource : Fin 15 → Fin 5 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 4]

private def r2NonzeroTarget : Fin 15 → Fin 5 :=
  ![1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 1]

private def r2NonzeroInput (c : K) (k : Fin 15) : Fin 26 → K :=
  (![![0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1/c, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0,
    0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1/c, 1/c, 0, 0, -1, -1,
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0], ![0, 0, -1/c, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0,
    0, 1/c, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) k

private def r2NonzeroBasis (P c : K) (k : Fin 15) : Fin 15 → K :=
  (![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (1) * P, 0,
    0, 0], ![1/c, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1)
    * P, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
    0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, (1) * P, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1) * P, 0, 0], ![1/c, -1, 0, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1) * P, 0], ![0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![1/c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1) * P]]) k

private theorem r2NonzeroInput_kernel (P c : K) (hc : c ≠ 0) (k : Fin 15) :
    r2Mat P c (r2NonzeroSource k) *ᵥ r2NonzeroInput c k = 0 := by
  funext r
  fin_cases k <;> fin_cases r <;>
    norm_num [r2NonzeroSource, r2NonzeroTarget, r2NonzeroInput, r2NonzeroBasis,
      r2Mat0_apply, r2Mat1_apply, r2Mat2_apply, r2Mat3_apply, r2Mat4_apply] <;> field_simp <;> ring

private theorem r2NonzeroInput_image (P c : K) (hc : c ≠ 0) (k : Fin 15) :
    r2Mat P c (r2NonzeroTarget k) *ᵥ r2NonzeroInput c k = r2NonzeroBasis P c k := by
  funext r
  fin_cases k <;> fin_cases r <;>
    norm_num [r2NonzeroSource, r2NonzeroTarget, r2NonzeroInput, r2NonzeroBasis,
      r2Mat0_apply, r2Mat1_apply, r2Mat2_apply, r2Mat3_apply, r2Mat4_apply] <;> field_simp <;> ring

private def r2NonzeroWeights (P c : K) (y : Fin 15 → K) : Fin 15 → K :=
  ![y 0 + (1/c) * y 1 + (-1/c) * y 4 + (-1/c) * (y 12 / P) + (1/c) * (y 13 / P) + (-1/c) * (y 14 /
    P), y 2, y 4, y 1 + y 3 + -y 4 + -(y 12 / P) + (y 13 / P), y 7, y 6, y 5, y 1 + -y 2 + y 3 + -y
    4 + (y 11 / P) + -(y 12 / P) + (y 13 / P), (y 12 / P), -y 1 + (y 12 / P) + -(y 13 / P), y 9, y
    8, -(y 13 / P), y 10, (y 14 / P)]

private theorem r2NonzeroBasis_decomposition (P c : K) (hP : P ≠ 0) (hc : c ≠ 0)
    (y : Fin 15 → K) :
    ∑ k : Fin 15, r2NonzeroWeights P c y k • r2NonzeroBasis P c k = y := by
  funext r
  fin_cases r <;>
    simp [r2NonzeroWeights, r2NonzeroBasis, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

private theorem r2Nonzero_closure (P c : K) (hP : P ≠ 0) (hc : c ≠ 0)
    (T : Submodule K (Fin 15 → K))
    (hT : ∀ i ∈ r2Faces, ∀ j : Fin 5, ∀ n : Fin 26 → K,
      r2Mat P c j *ᵥ n ∈ T → r2Mat P c i *ᵥ n ∈ T)
    (y : Fin 15 → K) : y ∈ T := by
  have hb (k : Fin 15) : r2NonzeroBasis P c k ∈ T := by
    have ht : r2NonzeroTarget k ∈ r2Faces := by fin_cases k <;> decide
    have hm := hT _ ht _ (r2NonzeroInput c k) (by
      rw [r2NonzeroInput_kernel P c hc]; exact T.zero_mem)
    rwa [r2NonzeroInput_image P c hc] at hm
  rw [← r2NonzeroBasis_decomposition P c hP hc y]
  exact T.sum_mem fun k _ ↦ T.smul_mem _ (hb k)

private def r2ZeroSource : Fin 15 → Fin 5 :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 4]

private def r2ZeroTarget : Fin 15 → Fin 5 :=
  ![1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 1]

private def r2ZeroInput (c : K) (k : Fin 15) : Fin 26 → K :=
  (![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
    1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0,
    1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0,
    0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1,
    0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0,
    0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]) k

private def r2ZeroBasis (P c : K) (k : Fin 15) : Fin 15 → K :=
  (![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, (1) * P, 0,
    0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-1) * P, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
    (1) * P, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0,
    0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, (1) * P, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1) * P, 0, 0], ![0, 1, 0, 0, 1,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0,
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1) * P, 0], ![0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1) * P]]) k

private theorem r2ZeroInput_kernel (P c : K) (k : Fin 15) :
    r2Mat P 0 (r2ZeroSource k) *ᵥ r2ZeroInput c k = 0 := by
  funext r
  fin_cases k <;> fin_cases r <;>
    norm_num [r2ZeroSource, r2ZeroTarget, r2ZeroInput, r2ZeroBasis,
      r2Mat0_apply, r2Mat1_apply, r2Mat2_apply, r2Mat3_apply, r2Mat4_apply] <;> field_simp <;> ring

private theorem r2ZeroInput_image (P c : K) (k : Fin 15) :
    r2Mat P 0 (r2ZeroTarget k) *ᵥ r2ZeroInput c k = r2ZeroBasis P c k := by
  funext r
  fin_cases k <;> fin_cases r <;>
    norm_num [r2ZeroSource, r2ZeroTarget, r2ZeroInput, r2ZeroBasis,
      r2Mat0_apply, r2Mat1_apply, r2Mat2_apply, r2Mat3_apply, r2Mat4_apply] <;> field_simp <;> ring

private def r2ZeroWeights (P c : K) (y : Fin 15 → K) : Fin 15 → K :=
  ![y 0, y 2, y 3, -y 1 + y 4 + (y 12 / P) + -(y 13 / P) + (y 14 / P), y 7, y 6, y 5, y 1 + -y 2 + y
    3 + -y 4 + (y 11 / P) + -(y 12 / P) + (y 13 / P) + -(y 14 / P), (y 12 / P), y 1 + -(y 12 / P) +
    (y 13 / P) + -(y 14 / P), y 9, y 8, -(y 13 / P), y 10, (y 14 / P)]

private theorem r2ZeroBasis_decomposition (P c : K) (hP : P ≠ 0)
    (y : Fin 15 → K) :
    ∑ k : Fin 15, r2ZeroWeights P c y k • r2ZeroBasis P c k = y := by
  funext r
  fin_cases r <;>
    simp [r2ZeroWeights, r2ZeroBasis, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] <;>
    field_simp <;> ring

private theorem r2Zero_closure (P c : K) (hP : P ≠ 0)
    (T : Submodule K (Fin 15 → K))
    (hT : ∀ i ∈ r2Faces, ∀ j : Fin 5, ∀ n : Fin 26 → K,
      r2Mat P 0 j *ᵥ n ∈ T → r2Mat P 0 i *ᵥ n ∈ T)
    (y : Fin 15 → K) : y ∈ T := by
  have hb (k : Fin 15) : r2ZeroBasis P c k ∈ T := by
    have ht : r2ZeroTarget k ∈ r2Faces := by fin_cases k <;> decide
    have hm := hT _ ht _ (r2ZeroInput c k) (by
      rw [r2ZeroInput_kernel P c]; exact T.zero_mem)
    rwa [r2ZeroInput_image P c] at hm
  rw [← r2ZeroBasis_decomposition P c hP y]
  exact T.sum_mem fun k _ ↦ T.smul_mem _ (hb k)

/-- Faces 1 and 3 are onto for every singleton parameter, including zero. -/
theorem r2_onto (P c : K) (hP : P ≠ 0) (i : Fin 5) (hi : i ∈ r2Faces) :
    Function.Surjective (fun n ↦ r2Mat P c i *ᵥ n) := by
  have hi' : i = 1 ∨ i = 3 := by simpa [r2Faces] using hi
  rcases hi' with rfl | rfl
  · exact fun y ↦ ⟨r2Lift1 P c y, r2Lift1_image P c hP y⟩
  · exact fun y ↦ ⟨r2Lift3 P c y, r2Lift3_image P c hP y⟩

/-- Full closure for every parameter, requiring all five sources as in the repaired proof. -/
theorem r2_full_closure (P c : K) (hP : P ≠ 0) (T : Submodule K (Fin 15 → K))
    (hT : ∀ i ∈ r2Faces, ∀ j : Fin 5, ∀ n : Fin 26 → K,
      r2Mat P c j *ᵥ n ∈ T → r2Mat P c i *ᵥ n ∈ T) (y : Fin 15 → K) : y ∈ T := by
  by_cases hc : c = 0
  · subst c
    exact r2Zero_closure P 0 hP T hT y
  · exact r2Nonzero_closure P c hP hc T hT y

#print axioms r2_onto
#print axioms r2_full_closure

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
