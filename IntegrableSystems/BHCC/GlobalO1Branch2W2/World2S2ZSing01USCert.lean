/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01GCore
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USOntoCert
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USPencilCert
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ344
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ311
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ35
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ32
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ18
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ17
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ16
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ14
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ13
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ12
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01USCertZ11

/-!
# Exact Sing {0,1} polynomial certificates (uncompiled drafts)
Generated only in scratch. Every identity is replayed exactly in Python.
Each chart theorem exposes all nonzero denominator hypotheses explicitly.
This module does not assert that E2 chart geometry or pencil classification is proved.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
variable {K : Type*} [Field K] [CharZero K]

/-- Universal onto face 0; selected determinant `g0**4`. -/
theorem s01US_onto0 (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K)
    (hg0 : g0 ≠ 0) (hg1 : g1 ≠ 0) :
    S03Onto (s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1) 0 := by
  intro U hU
  have q0 := hU 1
  rw [s01ColN_0_1] at q0
  have q1 := hU 6
  rw [s01ColN_0_6] at q1
  have q2 := hU 7
  rw [s01ColN_0_7] at q2
  have q3 := hU 8
  rw [s01ColN_0_8] at q3
  have q4 := hU 9
  rw [s01ColN_0_9] at q4
  have q5 := hU 21
  rw [s01ColN_0_21] at q5
  have q6 := hU 20
  rw [s01ColN_0_20] at q6
  have q7 := hU 19
  rw [s01ColN_0_19] at q7
  have q8 := hU 18
  rw [s01ColN_0_18] at q8
  have q9 := hU 17
  rw [s01ColN_0_17] at q9
  have q10 := hU 16
  rw [s01ColN_0_16] at q10
  have q11 := hU 22
  rw [s01ColN_0_22] at q11
  have q12 := hU 23
  rw [s01ColN_0_23] at q12
  have q13 := hU 24
  rw [s01ColN_0_24] at q13
  have q14 := hU 25
  rw [s01ColN_0_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    exact (mul_eq_zero.mp (show g0 * (U 0) = 0 by linear_combination (g0 : K) * q0 + (((-1) * c0) : K) * q11 + (((-1) * c0) : K) * q12 + (((-1) * c0) : K) * q13 + (((-1) * c0) : K) * q14)).resolve_left hg0
  · show U 1 = 0
    exact (mul_eq_zero.mp (show g0 * (U 1) = 0 by linear_combination (g0 : K) * q1 + (((-1) * a5) : K) * q11 + (((-1) * a5) : K) * q12 + (((-1) * a5) : K) * q13)).resolve_left hg0
  · show U 2 = 0
    exact (mul_eq_zero.mp (show g0 * (U 2) = 0 by linear_combination (g0 : K) * q2 + (((-1) * a4) : K) * q11 + (((-1) * a4) : K) * q12 + (((-1) * a5) : K) * q14)).resolve_left hg0
  · show U 3 = 0
    exact (mul_eq_zero.mp (show g0 * (U 3) = 0 by linear_combination (g0 : K) * q3 + (((-1) * a3) : K) * q11 + (((-1) * a4) : K) * q13 + (((-1) * a4) : K) * q14)).resolve_left hg0
  · show U 4 = 0
    exact (mul_eq_zero.mp (show g0 * (U 4) = 0 by linear_combination (g0 : K) * q4 + (((-1) * a3) : K) * q12 + (((-1) * a3) : K) * q13 + (((-1) * a3) : K) * q14)).resolve_left hg0
  · show U 5 = 0
    exact (mul_eq_zero.mp (show g0 * (U 5) = 0 by linear_combination (g0 : K) * q5 + (((-1) * g1) : K) * q13 + (((-1) * g1) : K) * q14)).resolve_left hg0
  · show U 6 = 0
    exact (mul_eq_zero.mp (show g0 * (U 6) = 0 by linear_combination (g0 : K) * q6 + (((-1) * g1) : K) * q12)).resolve_left hg0
  · show U 7 = 0
    exact (mul_eq_zero.mp (show g0 * (U 7) = 0 by linear_combination (g0 : K) * q7 + (((-1) * g1) : K) * q11)).resolve_left hg0
  · show U 8 = 0
    linear_combination (1 : K) * q8
  · show U 9 = 0
    linear_combination (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q10
  · show U 11 = 0
    exact (mul_eq_zero.mp (show g0 * (U 11) = 0 by linear_combination (1 : K) * q14)).resolve_left hg0
  · show U 12 = 0
    exact (mul_eq_zero.mp (show g0 * (U 12) = 0 by linear_combination (1 : K) * q13)).resolve_left hg0
  · show U 13 = 0
    exact (mul_eq_zero.mp (show g0 * (U 13) = 0 by linear_combination (1 : K) * q12)).resolve_left hg0
  · show U 14 = 0
    exact (mul_eq_zero.mp (show g0 * (U 14) = 0 by linear_combination (1 : K) * q11)).resolve_left hg0

/-- Universal onto face 1; selected determinant `g0*g1**3`. -/
theorem s01US_onto1 (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1 : K)
    (hg0 : g0 ≠ 0) (hg1 : g1 ≠ 0) :
    S03Onto (s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 g1) 1 := by
  intro U hU
  have q0 := hU 2
  rw [s01ColN_1_2] at q0
  have q1 := hU 6
  rw [s01ColN_1_6] at q1
  have q2 := hU 10
  rw [s01ColN_1_10] at q2
  have q3 := hU 11
  rw [s01ColN_1_11] at q3
  have q4 := hU 12
  rw [s01ColN_1_12] at q4
  have q5 := hU 24
  rw [s01ColN_1_24] at q5
  have q6 := hU 23
  rw [s01ColN_1_23] at q6
  have q7 := hU 22
  rw [s01ColN_1_22] at q7
  have q8 := hU 18
  rw [s01ColN_1_18] at q8
  have q9 := hU 17
  rw [s01ColN_1_17] at q9
  have q10 := hU 16
  rw [s01ColN_1_16] at q10
  have q11 := hU 19
  rw [s01ColN_1_19] at q11
  have q12 := hU 20
  rw [s01ColN_1_20] at q12
  have q13 := hU 21
  rw [s01ColN_1_21] at q13
  have q14 := hU 25
  rw [s01ColN_1_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    exact (mul_eq_zero.mp (show (g0 * g1) * (U 0) = 0 by linear_combination ((g0 * g1) : K) * q0 + (((-1) * c1 * g0) : K) * q11 + (((-1) * c1 * g0) : K) * q12 + (((-1) * c1 * g0) : K) * q13 + (((-1) * c0 * g1) : K) * q14)).resolve_left (mul_ne_zero hg0 hg1)
  · show U 1 = 0
    exact (mul_eq_zero.mp (show g1 * (U 1) = 0 by linear_combination (g1 : K) * q1 + (((-1) * a5) : K) * q11 + (((-1) * a5) : K) * q12 + (((-1) * a5) : K) * q13)).resolve_left hg1
  · show U 2 = 0
    exact (mul_eq_zero.mp (show (g0 * g1) * (U 2) = 0 by linear_combination ((g0 * g1) : K) * q2 + (((-1) * a2 * g0) : K) * q11 + (((-1) * a2 * g0) : K) * q12 + (((-1) * a5 * g1) : K) * q14)).resolve_left (mul_ne_zero hg0 hg1)
  · show U 3 = 0
    exact (mul_eq_zero.mp (show (g0 * g1) * (U 3) = 0 by linear_combination ((g0 * g1) : K) * q3 + (((-1) * a1 * g0) : K) * q11 + (((-1) * a2 * g0) : K) * q13 + (((-1) * a4 * g1) : K) * q14)).resolve_left (mul_ne_zero hg0 hg1)
  · show U 4 = 0
    exact (mul_eq_zero.mp (show (g0 * g1) * (U 4) = 0 by linear_combination ((g0 * g1) : K) * q4 + (((-1) * a1 * g0) : K) * q12 + (((-1) * a1 * g0) : K) * q13 + (((-1) * a3 * g1) : K) * q14)).resolve_left (mul_ne_zero hg0 hg1)
  · show U 5 = 0
    exact (mul_eq_zero.mp (show (g0 * g1) * (U 5) = 0 by linear_combination ((g0 * g1) : K) * q5 + (((-1) * (g0 ^ 2)) : K) * q13 + (((-1) * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero hg0 hg1)
  · show U 6 = 0
    exact (mul_eq_zero.mp (show g1 * (U 6) = 0 by linear_combination (g1 : K) * q6 + (((-1) * g0) : K) * q12)).resolve_left hg1
  · show U 7 = 0
    exact (mul_eq_zero.mp (show g1 * (U 7) = 0 by linear_combination (g1 : K) * q7 + (((-1) * g0) : K) * q11)).resolve_left hg1
  · show U 8 = 0
    linear_combination (1 : K) * q8
  · show U 9 = 0
    linear_combination (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q10
  · show U 11 = 0
    exact (mul_eq_zero.mp (show g0 * (U 11) = 0 by linear_combination (1 : K) * q14)).resolve_left hg0
  · show U 12 = 0
    exact (mul_eq_zero.mp (show g1 * (U 12) = 0 by linear_combination (1 : K) * q13)).resolve_left hg1
  · show U 13 = 0
    exact (mul_eq_zero.mp (show g1 * (U 13) = 0 by linear_combination (1 : K) * q12)).resolve_left hg1
  · show U 14 = 0
    exact (mul_eq_zero.mp (show g1 * (U 14) = 0 by linear_combination (1 : K) * q11)).resolve_left hg1

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
