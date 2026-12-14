/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01GCore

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

/-- Onto face 2, chart Z32/0. -/
theorem s01US_Z32_b0_onto2 (a0 a3 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : c1 ≠ 0) (hn3 : g1 ≠ 0) :
    S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (a0 : K) * U 0 =
        (a0 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 3 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 := by
      simp only [s01ColN_2_3, s01ColN_2_15]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 3, hU 15] at hid
    have hz : (a0 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((a0 * c1 * g1) : K) * U 1 =
        ((a0 * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + ((a0 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 7 + ((a4 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 + (((-1) * a0 * a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_1, s01ColN_2_7, s01ColN_2_15, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 1, hU 7, hU 15, hU 24] at hid
    have hz : ((a0 * c1 * g1) : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn2) hn3)
  · have hid : ((a0 * c1 * g1) : K) * U 2 =
        (((-1) * a0 * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + ((a0 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 10 + (((-1) * a4 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 + ((a0 * a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_1, s01ColN_2_10, s01ColN_2_15, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 1, hU 10, hU 15, hU 24] at hid
    have hz : ((a0 * c1 * g1) : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn2) hn3)
  · have hid : ((a0 * a3 * g1) : K) * U 3 =
        ((g1 * (a0 ^ 2)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 11 + ((a0 * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 13 + ((a3 * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 + (((-1) * a4 * (a0 ^ 2)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_11, s01ColN_2_13, s01ColN_2_15, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 11, hU 13, hU 15, hU 24] at hid
    have hz : ((a0 * a3 * g1) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn3)
  · have hid : ((a0 * a3 * c1 * g1) : K) * U 4 =
        ((a3 * g1 * (a0 ^ 2)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((-1) * c1 * g1 * (a0 ^ 2)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 11 + ((a0 * a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 14 + (((c1 * g1 * (a3 ^ 2)) + (a0 * a3 * c1 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 + (((a4 * c1 * (a0 ^ 2)) + ((-1) * a3 * c1 * (a0 ^ 2))) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_1, s01ColN_2_11, s01ColN_2_14, s01ColN_2_15, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 1, hU 11, hU 14, hU 15, hU 24] at hid
    have hz : ((a0 * a3 * c1 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3)
  · have hid : (a0 : K) * U 5 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 + (a0 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_15, s01ColN_2_25]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 15, hU 25] at hid
    have hz : (a0 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((a0 * a3 * c1) : K) * U 6 =
        (((-1) * a0 * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + ((a0 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 11 + (((-1) * a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 + ((a0 * a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 23 + (((a0 * a3 * c1) + ((-1) * a0 * a4 * c1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_1, s01ColN_2_11, s01ColN_2_15, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 1, hU 11, hU 15, hU 23, hU 24] at hid
    have hz : ((a0 * a3 * c1) : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : (a3 : K) * U 7 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 11 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 22 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_11, s01ColN_2_22, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 11, hU 22, hU 24] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a0 * a3 * c1) : K) * U 8 =
        ((a0 * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((-1) * a0 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 11 + ((a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 + ((a0 * a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 20 + (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_1, s01ColN_2_11, s01ColN_2_15, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 1, hU 11, hU 15, hU 20, hU 24] at hid
    have hz : ((a0 * a3 * c1) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : (a3 : K) * U 9 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 11 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 19 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_11, s01ColN_2_19, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 11, hU 19, hU 24] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn3
  · have hid : ((a0 * g1) : K) * U 12 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 + (((-1) * a0) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_15, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 15, hU 24] at hid
    have hz : ((a0 * g1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn3)
  · have hid : ((a0 * a3 * c1 * g1) : K) * U 13 =
        (((-1) * a0 * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + ((a0 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 11 + (((-1) * a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 15 + (((a0 * a3 * c1) + ((-1) * a0 * a4 * c1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_1, s01ColN_2_11, s01ColN_2_15, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 1, hU 11, hU 15, hU 24] at hid
    have hz : ((a0 * a3 * c1 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3)
  · have hid : ((a3 * g1) : K) * U 14 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 11 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_11, s01ColN_2_24]
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [hU 11, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn3)

/-- Onto face 2, chart Z32/1. -/
theorem s01US_Z32_b1_onto2 (a0 a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) :
    S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (c1 : K) * U 1 =
        (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 7 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_7, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 7, hU 8, hU 12] at hid
    have hz : (c1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (c1 : K) * U 2 =
        (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 10 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_10, s01ColN_2_12]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 10, hU 12] at hid
    have hz : (c1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a4 * c1) : K) * U 3 =
        (((-1) * (a4 ^ 2)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + ((((-1) * (a4 ^ 2)) + ((-1) * a0 * a4)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + ((a0 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + ((a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_12, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 12, hU 13] at hid
    have hz : ((a4 * c1) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * c1) : K) * U 4 =
        (((a4 ^ 2) + (a0 * a4)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + (((a4 ^ 2) + (2 * a0 * a4)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + ((a0 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-2) * a0 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + ((a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 14 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12, s01ColN_2_14]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12, hU 14] at hid
    have hz : ((a4 * c1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (c1 : K) * U 5 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 25] at hid
    have hz : (c1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a4 * c1) : K) * U 6 =
        (((-1) * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + (((-2) * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + ((2 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + ((a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 23 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12, s01ColN_2_23]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12, hU 23] at hid
    have hz : ((a4 * c1) : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * c1) : K) * U 7 =
        ((a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + ((a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_2, s01ColN_2_12, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 2, hU 12, hU 22] at hid
    have hz : ((a4 * c1) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * c1) : K) * U 8 =
        ((a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + ((2 * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + ((c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-2) * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + ((a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 20 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12, s01ColN_2_20]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12, hU 20] at hid
    have hz : ((a4 * c1) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * c1) : K) * U 9 =
        (((-1) * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + ((c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + ((a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_2, s01ColN_2_12, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 2, hU 12, hU 19] at hid
    have hz : ((a4 * c1) : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a4 * c1) : K) * U 11 =
        (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + (((-2) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12] at hid
    have hz : ((a4 * c1) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * c1) : K) * U 12 =
        (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_2, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 2, hU 8, hU 12] at hid
    have hz : ((a4 * c1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * c1) : K) * U 13 =
        (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 1 + (((-2) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + ((2 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12] at hid
    have hz : ((a4 * c1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * c1) : K) * U 14 =
        (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_2, s01ColN_2_12]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 2, hU 12] at hid
    have hz : ((a4 * c1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z32/2. -/
theorem s01US_Z32_b2_onto2 (a3 a4 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) :
    S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_3]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (c1 : K) * U 1 =
        (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((-1) * a3) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 7 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_7, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 7, hU 8, hU 12] at hid
    have hz : (c1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (c1 : K) * U 2 =
        (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 10 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_10, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 10, hU 12] at hid
    have hz : (c1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (c1 : K) * U 3 =
        (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + ((((-1) * a3) + ((-1) * a4)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_12, s01ColN_2_13]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 12, hU 13] at hid
    have hz : (c1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((a4 * c1) : K) * U 4 =
        (((-1) * (a3 ^ 2)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + ((a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((a4 * c1) + ((-1) * a3 * c1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 14 := by
      simp only [s01ColN_2_2, s01ColN_2_8, s01ColN_2_12, s01ColN_2_14]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 2, hU 8, hU 12, hU 14] at hid
    have hz : ((a4 * c1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : (c1 : K) * U 5 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_25]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 25] at hid
    have hz : (c1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((a3 * a4 * c1) : K) * U 6 =
        (((-1) * a3 * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((g1 * (a3 ^ 2)) + ((-1) * a3 * a4 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((a3 * c1 * g1) + ((-1) * a4 * c1 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 23 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12, s01ColN_2_23]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12, hU 23] at hid
    have hz : ((a3 * a4 * c1) : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : ((a3 * c1) : K) * U 7 =
        ((a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + ((c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_2, s01ColN_2_12, s01ColN_2_22]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 2, hU 12, hU 22] at hid
    have hz : ((a3 * c1) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : ((a3 * a4 * c1) : K) * U 8 =
        ((a3 * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + ((((-1) * g1 * (a3 ^ 2)) + (a3 * a4 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + ((a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 20 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12, s01ColN_2_20]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12, hU 20] at hid
    have hz : ((a3 * a4 * c1) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : ((a3 * c1) : K) * U 9 =
        (((-1) * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_2, s01ColN_2_12, s01ColN_2_19]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 2, hU 12, hU 19] at hid
    have hz : ((a3 * c1) : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a4 * c1) : K) * U 11 =
        (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + ((a3 + ((-1) * a4)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12] at hid
    have hz : ((a4 * c1) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((a4 * c1) : K) * U 12 =
        (((-1) * a3) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_2, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 2, hU 8, hU 12] at hid
    have hz : ((a4 * c1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((a3 * a4 * c1) : K) * U 13 =
        (((-1) * a3 * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((a3 ^ 2) + ((-1) * a3 * a4)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((a3 * c1) + ((-1) * a4 * c1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12] at hid
    have hz : ((a3 * a4 * c1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : ((a3 * c1) : K) * U 14 =
        (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_2, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 2, hU 12] at hid
    have hz : ((a3 * c1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)

/-- Onto face 2, chart Z32/3. -/
theorem s01US_Z32_b3_onto2 (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (g1 : K) * U 0 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 3 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_3, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 1 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 7 + (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 2 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 10 + (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_10, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 10, hU 12, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 3 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 13 + ((2 * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_13, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 14 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 14, hU 21] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a4 : K) * U 6 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 23 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a4 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 7 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a4 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 20 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a4 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 9 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 19 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a4 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a4 * g1) : K) * U 13 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * g1) : K) * U 14 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a4 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z32/4. -/
theorem s01US_Z32_b4_onto2 (a0 a3 a4 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a3 * g1) : K) * U 1 =
        ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 7 + (((-1) * a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 9 + (((a4 ^ 2) + (a3 * a4)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_9, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 9, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 2 =
        ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 9 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 10 + ((((-1) * (a4 ^ 2)) + ((-1) * a3 * a4)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_10, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 10, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 3 =
        (((-1) * a0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 9 + ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 13 + ((a0 * a4) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_13, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 13, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 4 =
        (((a3 * g1) + ((-1) * a0 * g1)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 9 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 14 + ((a0 * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 5 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a3 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 6 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 9 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 23 := by
      simp only [s01ColN_2_9, s01ColN_2_21, s01ColN_2_23]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 21, hU 23] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 9 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 20 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_20, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 20, hU 21] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 19 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a3 * g1) : K) * U 11 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 9 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z32/5. -/
theorem s01US_Z32_b5_onto2 (a0 a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 1 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 7 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 2 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 10 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_10, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 10, hU 12, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a4 * g1) : K) * U 3 =
        ((a0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 13 + (((a4 ^ 2) + ((-1) * a0 * a4)) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + ((a4 ^ 2) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_13, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13, hU 21, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * g1) : K) * U 4 =
        (((-1) * a0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 14 + (((-1) * (a4 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + ((((-1) * (a4 ^ 2)) + ((-1) * a0 * a4)) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 14, hU 21, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a4 : K) * U 6 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 23 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a4 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 7 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a4 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 20 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a4 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 9 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 19 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a4 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a4 * g1) : K) * U 13 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * g1) : K) * U 14 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a4 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z32/6. -/
theorem s01US_Z32_b6_onto2 (a3 a4 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a3 * g1) : K) * U 1 =
        ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 7 + (((-1) * a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a4 ^ 2) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (((-1) * a3 * a4) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 2 =
        ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 10 + (((-1) * a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (((-1) * (a4 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + ((a3 * a4) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_10, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 10, hU 12, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (g1 : K) * U 3 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 13 + ((2 * a4) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_13, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 14 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 14, hU 21] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 19 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z32/7. -/
theorem s01US_Z32_b7_onto2 (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 7 + (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_9]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 9] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 3 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-2) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (((-2) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 13 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_13, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 13, hU 24] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + ((2 * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 14 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (a4 : K) * U 5 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a4 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 6 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 23 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a4 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 7 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 22 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_22, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 22, hU 24] at hid
    have hz : (a4 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 20 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a4 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 9 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 19 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_19, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 19, hU 24] at hid
    have hz : (a4 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a4 * g1) : K) * U 12 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * g1) : K) * U 13 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * g1) : K) * U 14 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z32/8. -/
theorem s01US_Z32_b8_onto2 (a0 a3 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) :
    S03Onto (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (a3 : K) * U 0 =
        (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 1 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 3 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_3, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 3, hU 8, hU 12] at hid
    have hz : (a3 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 3 =
        (((-1) * a0) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (a3 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((a3 * c1 * g1) : K) * U 4 =
        ((((-1) * g1 * (a3 ^ 2)) + (a0 * a3 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 1 + (((a0 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + ((a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + ((a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 14 + ((a0 * a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_1, s01ColN_2_8, s01ColN_2_12, s01ColN_2_14, s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 8, hU 12, hU 14, hU 21] at hid
    have hz : ((a3 * c1 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : ((a3 * c1) : K) * U 5 =
        (((-1) * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 1 + (((-1) * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + ((c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + ((a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_1, s01ColN_2_8, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 8, hU 12, hU 25] at hid
    have hz : ((a3 * c1) : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * c1) : K) * U 6 =
        (((-1) * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 1 + (((-1) * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (((-1) * a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + ((a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 23 := by
      simp only [s01ColN_2_1, s01ColN_2_8, s01ColN_2_21, s01ColN_2_23]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 8, hU 21, hU 23] at hid
    have hz : ((a3 * c1) : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((a3 * c1) : K) * U 8 =
        ((a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 1 + ((c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + ((a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 20 + ((a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_1, s01ColN_2_8, s01ColN_2_20, s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 8, hU 20, hU 21] at hid
    have hz : ((a3 * c1) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a3 * c1 * g1) : K) * U 11 =
        (((-1) * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 1 + (((-1) * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + ((c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (((-1) * a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_1, s01ColN_2_8, s01ColN_2_12, s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 8, hU 12, hU 21] at hid
    have hz : ((a3 * c1 * g1) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((a3 * c1 * g1) : K) * U 13 =
        (((-1) * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 1 + (((-1) * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (((-1) * a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_1, s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 8, hU 21] at hid
    have hz : ((a3 * c1 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : (a3 : K) * U 14 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8] at hid
    have hz : (a3 : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Onto face 2, chart Z32/9. -/
theorem s01US_Z32_b9_onto2 (a3 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (g1 : K) * U 0 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 3 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_3, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        ((-1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 14 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 14, hU 21] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 14 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : (a3 : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Onto face 2, chart Z32/10. -/
theorem s01US_Z32_b10_onto2 (a0 a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 3 =
        (((-1) * a0) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (a3 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((a3 * g1) : K) * U 4 =
        ((a0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 14 + ((a3 ^ 2) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + (((a3 ^ 2) + ((-1) * a0 * a3)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 14, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : (a3 : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Onto face 2, chart Z32/11. -/
theorem s01US_Z32_b11_onto2 (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + ((2 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 14 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (a3 : K) * U 5 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a3 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 12 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : (a3 : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Onto face 2, chart Z32/16. -/
theorem s01US_Z32_b16_onto2 (a3 a4 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) :
    S03Onto (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_3]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (c1 : K) * U 1 =
        (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((-1) * a3) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 7 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_7, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 7, hU 8, hU 12] at hid
    have hz : (c1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (c1 : K) * U 2 =
        (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 10 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_10, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 10, hU 12] at hid
    have hz : (c1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (c1 : K) * U 3 =
        (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_13]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 13] at hid
    have hz : (c1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (c1 : K) * U 4 =
        (((-1) * a3) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((-1) * a3) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 14 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_14]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 14] at hid
    have hz : (c1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (c1 : K) * U 5 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_25]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 25] at hid
    have hz : (c1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((a3 * a4 * c1) : K) * U 6 =
        (((-1) * a3 * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((g1 * (a3 ^ 2)) + ((-1) * a3 * a4 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((a3 * c1 * g1) + ((-1) * a4 * c1 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 23 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12, s01ColN_2_23]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12, hU 23] at hid
    have hz : ((a3 * a4 * c1) : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : ((a3 * c1) : K) * U 7 =
        ((a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + ((c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_2, s01ColN_2_12, s01ColN_2_22]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 2, hU 12, hU 22] at hid
    have hz : ((a3 * c1) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : ((a3 * a4 * c1) : K) * U 8 =
        ((a3 * a4 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + ((((-1) * g1 * (a3 ^ 2)) + (a3 * a4 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + ((a3 * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * a4 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 20 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12, s01ColN_2_20]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12, hU 20] at hid
    have hz : ((a3 * a4 * c1) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : ((a3 * c1) : K) * U 9 =
        (((-1) * a3 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1 * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_2, s01ColN_2_12, s01ColN_2_19]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 2, hU 12, hU 19] at hid
    have hz : ((a3 * c1) : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a4 * c1) : K) * U 11 =
        (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + ((a3 + ((-1) * a4)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12] at hid
    have hz : ((a4 * c1) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((a4 * c1) : K) * U 12 =
        (((-1) * a3) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_2, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 2, hU 8, hU 12] at hid
    have hz : ((a4 * c1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((a3 * a4 * c1) : K) * U 13 =
        (((-1) * a3 * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 1 + (((a3 ^ 2) + ((-1) * a3 * a4)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (((-1) * a3 * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((a3 * c1) + ((-1) * a4 * c1)) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 1, hU 2, hU 8, hU 12] at hid
    have hz : ((a3 * a4 * c1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · have hid : ((a3 * c1) : K) * U 14 =
        (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 2 + (c1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 := by
      simp only [s01ColN_2_2, s01ColN_2_12]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 2, hU 12] at hid
    have hz : ((a3 * c1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)

/-- Onto face 2, chart Z32/17. -/
theorem s01US_Z32_b17_onto2 (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (g1 : K) * U 0 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 3 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_3, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 1 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 7 + (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 2 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 10 + (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_10, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 10, hU 12, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 3 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 13 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_13, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 13, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 14 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 14, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a4 : K) * U 6 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 23 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a4 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 7 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a4 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 20 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a4 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 9 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 19 + (((-1) * a4) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a4 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a4 * g1) : K) * U 13 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * g1) : K) * U 14 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (a4 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a4 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z32/18. -/
theorem s01US_Z32_b18_onto2 (a3 a4 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a3 * g1) : K) * U 1 =
        ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 7 + (((-1) * a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + ((a4 ^ 2) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (((-1) * a3 * a4) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 2 =
        ((a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 10 + (((-1) * a4 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (((-1) * (a4 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + ((a3 * a4) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_10, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 10, hU 12, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (g1 : K) * U 3 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 13 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_13, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 13, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 14 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 14, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 19 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 8 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z32/19. -/
theorem s01US_Z32_b19_onto2 (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 7 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_9]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 9] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 4 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 14 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14] at hid
    have hz : (1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a4 : K) * U 5 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a4 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 6 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 23 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a4 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 7 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 22 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_22, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 22, hU 24] at hid
    have hz : (a4 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 20 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a4 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a4 : K) * U 9 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 19 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_19, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 19, hU 24] at hid
    have hz : (a4 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a4 * g1) : K) * U 12 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * g1) : K) * U 13 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (a4 : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a4 * g1) : K) * U 14 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 12 + (((-1) * a4) : K) * s03Col U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 24] at hid
    have hz : ((a4 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z32/20. -/
theorem s01US_Z32_b20_onto2 (a3 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (g1 : K) * U 0 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 3 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + (((-1) * c1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_3, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 14 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 14, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 14 =
        (1 : K) * s03Col U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : (a3 : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Onto face 2, chart Z32/21. -/
theorem s01US_Z32_b21_onto2 (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 4 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 14 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14] at hid
    have hz : (1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 5 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a3 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 12 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : (a3 : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Onto face 2, chart Z35/0. -/
theorem s01US_Z35_b0_onto2 (a0 a3 a5 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a3 * g1) : K) * U 1 =
        ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 7 + ((a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + ((a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (((a5 ^ 2) + ((-2) * a3 * a5)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_9, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 9, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 2 =
        (((-1) * a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-2) * a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 10 + (((-1) * a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + ((((-1) * (a5 ^ 2)) + (2 * a3 * a5)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_10, s01ColN_2_12, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 10, hU 12, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 3 =
        (((-1) * a0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (((-1) * a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 13 + (((-1) * a0 * a5) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_13, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 13, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 4 =
        (((a3 * g1) + ((-1) * a0 * g1)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 14 + ((a0 * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 5 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a3 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 6 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 23 := by
      simp only [s01ColN_2_9, s01ColN_2_21, s01ColN_2_23]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 21, hU 23] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 20 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_20, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 20, hU 21] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 19 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a3 * g1) : K) * U 11 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z35/1. -/
theorem s01US_Z35_b1_onto2 (a0 a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 1 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 7 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 24] at hid
    have hz : (g1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 2 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 10 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (((-2) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_10, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 10, hU 12, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a5 * g1) : K) * U 3 =
        (((-1) * a0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + ((a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 13 + ((((-1) * (a5 ^ 2)) + ((-1) * a0 * a5)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (((-1) * (a5 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_13, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13, hU 21, hU 24] at hid
    have hz : ((a5 * g1) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a5 * g1) : K) * U 4 =
        ((a0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + ((a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 14 + ((a5 ^ 2) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (((a5 ^ 2) + ((-1) * a0 * a5)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 14, hU 21, hU 24] at hid
    have hz : ((a5 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a5 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 23 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a5 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a5 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 20 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a5 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 19 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a5 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a5 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a5 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a5 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a5 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z35/2. -/
theorem s01US_Z35_b2_onto2 (a3 a5 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a3 * g1) : K) * U 1 =
        ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 7 + ((a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((a5 ^ 2) + ((-1) * a3 * a5)) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + ((a3 * a5) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 2 =
        (((-1) * a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 10 + ((a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((-1) * (a5 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (((-2) * a3 * a5) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_10, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 10, hU 12, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (g1 : K) * U 3 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 13 + (((-2) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_13, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 14 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 14, hU 21] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 19 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z35/3. -/
theorem s01US_Z35_b3_onto2 (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 1 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 7 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 24] at hid
    have hz : (g1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 2 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 10 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_10, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 10, hU 24] at hid
    have hz : (g1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 3 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-2) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (((-2) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 13 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_13, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 13, hU 24] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + ((2 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 14 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (a5 : K) * U 5 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a5 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 23 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a5 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 22 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_22, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 22, hU 24] at hid
    have hz : (a5 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 20 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a5 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 19 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_19, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 19, hU 24] at hid
    have hz : (a5 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a5 * g1) : K) * U 12 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((a5 * g1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a5 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a5 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a5 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 a5 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 24] at hid
    have hz : ((a5 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z35/4. -/
theorem s01US_Z35_b4_onto2 (a0 a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 3 =
        (((-1) * a0) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (a3 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((a3 * g1) : K) * U 4 =
        ((a0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 14 + ((a3 ^ 2) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + (((a3 ^ 2) + ((-1) * a0 * a3)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 14, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : (a3 : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Onto face 2, chart Z35/5. -/
theorem s01US_Z35_b5_onto2 (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + ((2 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 14 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (a3 : K) * U 5 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a3 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 12 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : (a3 : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Onto face 2, chart Z35/9. -/
theorem s01US_Z35_b9_onto2 (a3 a5 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((a3 * g1) : K) * U 1 =
        ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 7 + ((a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((a5 ^ 2) + ((-1) * a3 * a5)) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + ((a3 * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 2 =
        (((-1) * a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + ((a3 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 10 + ((a5 * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((-1) * (a5 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (((-2) * a3 * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_10, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 10, hU 12, hU 21, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (g1 : K) * U 3 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 13 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_13, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 13, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 14 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 14, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_21, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 19 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_19, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19, hU 21] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) a5 a3 ((-1) * a5) a5 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_8, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 21] at hid
    have hz : ((a3 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z35/10. -/
theorem s01US_Z35_b10_onto2 (a5 g1 : K) (hn0 : a5 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 1 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 7 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_7, s01ColN_2_8, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7, hU 8, hU 12, hU 24] at hid
    have hz : (g1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 2 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 10 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_10, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 10, hU 24] at hid
    have hz : (g1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 3 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 4 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 14 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14] at hid
    have hz : (1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a5 : K) * U 5 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a5 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 23 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a5 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 22 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_22, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 22, hU 24] at hid
    have hz : (a5 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 20 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a5 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a5 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 19 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_19, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 19, hU 24] at hid
    have hz : (a5 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a5 * g1) : K) * U 12 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((a5 * g1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a5 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (a5 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a5 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a5 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 12 + (((-1) * a5) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a5) a5 a5 ((-1) * a5) a5 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_8, s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 9, hU 12, hU 24] at hid
    have hz : ((a5 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z35/11. -/
theorem s01US_Z35_b11_onto2 (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 4 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 14 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14] at hid
    have hz : (1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (a3 : K) * U 5 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (a3 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 6 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 23 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (a3 : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 7 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (a3 : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 8 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 20 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (a3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (a3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (a3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((a3 * g1) : K) * U 12 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (((-1) * a3) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((a3 * g1) : K) * U 13 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 12 + (a3 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((a3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (a3 : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : (a3 : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Onto face 2, chart Z311/0. -/
theorem s01US_Z311_b0_onto2 (a0 c3 g0 g1 : K) (hn0 : c3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 3 + (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 4 + (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 5 := by
      simp only [s01ColN_2_3, s01ColN_2_4, s01ColN_2_5]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3, hU 4, hU 5] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((c3 * g1) : K) * U 3 =
        (((-1) * a0 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 4 + ((c3 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 13 + (((-1) * a0 * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 + (((-1) * a0 * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_4, s01ColN_2_13, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 4, hU 13, hU 21, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((c3 * g1) : K) * U 4 =
        (((-1) * a0 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 5 + ((c3 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 14 + ((a0 * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 + ((a0 * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_5, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 5, hU 14, hU 21, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (g1 : K) * U 5 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 + (((-1) * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 + (g1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (g1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((c3 * g1) : K) * U 6 =
        (((-1) * g0 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 5 + ((c3 * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 + ((c3 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 23 + ((c3 * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_5, s01ColN_2_21, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 5, hU 21, hU 23, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((c3 * g1) : K) * U 7 =
        (((-1) * g0 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 4 + (((-1) * c3 * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 + ((c3 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 22 + (((-1) * c3 * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_4, s01ColN_2_21, s01ColN_2_22, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 4, hU 21, hU 22, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (c3 : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 5 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 20 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_5, s01ColN_2_20, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 5, hU 20, hU 21, hU 24] at hid
    have hz : (c3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (c3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 4 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 19 + (((-1) * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 + (((-1) * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_4, s01ColN_2_19, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 4, hU 19, hU 21, hU 24] at hid
    have hz : (c3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((c3 * g1) : K) * U 13 =
        (g1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 5 + (((-1) * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 + (((-1) * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_5, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 5, hU 21, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((c3 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 4 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 21 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 a0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_4, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 4, hU 21, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z311/2. -/
theorem s01US_Z311_b2_onto2 (c3 g0 g1 : K) (hn0 : c3 ≠ 0) (hn1 : g1 ≠ 0) :
    S03Onto (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 3 + (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 4 + (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 5 := by
      simp only [s01ColN_2_3, s01ColN_2_4, s01ColN_2_5]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3, hU 4, hU 5] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 13 := by
      simp only [s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 4 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 14 := by
      simp only [s01ColN_2_14]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 14] at hid
    have hz : (1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 5 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 21 + (((-1) * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 24 + (g1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (g1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((c3 * g1) : K) * U 6 =
        (((-1) * g0 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 5 + ((c3 * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 21 + ((c3 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 23 + ((c3 * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_5, s01ColN_2_21, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 5, hU 21, hU 23, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((c3 * g1) : K) * U 7 =
        (((-1) * g0 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 4 + (((-1) * c3 * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 21 + ((c3 * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 22 + (((-1) * c3 * g0) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_4, s01ColN_2_21, s01ColN_2_22, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 4, hU 21, hU 22, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (c3 : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 5 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 20 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 21 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_5, s01ColN_2_20, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 5, hU 20, hU 21, hU 24] at hid
    have hz : (c3 : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (c3 : K) * U 9 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 4 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 19 + (((-1) * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 21 + (((-1) * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_4, s01ColN_2_19, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 4, hU 19, hU 21, hU 24] at hid
    have hz : (c3 : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((c3 * g1) : K) * U 13 =
        (g1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 5 + (((-1) * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 21 + (((-1) * c3) : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_5, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 5, hU 21, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((c3 * g1) : K) * U 14 =
        (g1 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 4 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 21 + (c3 : K) * s03Col U (s01Nu 0 0 ((-1) * c3) c3 0 0 0 0 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_4, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 4, hU 21, hU 24] at hid
    have hz : ((c3 * g1) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z344/0. -/
theorem s01US_Z344_b0_onto2 (a0 g0 g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((g1 * t) : K) * U 3 =
        (((-1) * a0) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : ((g1 * t) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((t * (g1 ^ 2)) : K) * U 4 =
        (((t * (g0 ^ 2)) + ((-1) * a0 * g1)) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 9 + (((-1) * g0 * g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((t * (g1 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 14 + ((((-1) * (g0 ^ 2) * (t ^ 2)) + (a0 * g1 * t) + ((-1) * g0 * g1 * (t ^ 2))) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 21] at hid
    have hz : ((t * (g1 ^ 2)) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 (pow_ne_zero 2 hn0))
  · have hid : ((t * (g1 ^ 2)) : K) * U 5 =
        ((g0 ^ 2) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 9 + (((-1) * g0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((((-1) * t * (g0 ^ 2)) + ((-1) * g0 * g1 * t)) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + ((t * (g1 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_21, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 21, hU 25] at hid
    have hz : ((t * (g1 ^ 2)) : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 (pow_ne_zero 2 hn0))
  · have hid : ((g1 * t) : K) * U 6 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 9 + ((g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 23 := by
      simp only [s01ColN_2_9, s01ColN_2_21, s01ColN_2_23]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 21, hU 23] at hid
    have hz : ((g1 * t) : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 7 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : ((g1 * t) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (t : K) * U 8 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 9 + (t : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 20 + (t : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_20, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 20, hU 21] at hid
    have hz : (t : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((t * (g1 ^ 2)) : K) * U 11 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 9 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 21] at hid
    have hz : ((t * (g1 ^ 2)) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 (pow_ne_zero 2 hn0))
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((g1 * t) : K) * U 13 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 9 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_9, s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 21] at hid
    have hz : ((g1 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z344/1. -/
theorem s01US_Z344_b1_onto2 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) (hn2 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((g1 ^ 2) : K) * U 3 =
        ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 ^ 2) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : ((g1 ^ 2) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hn1)
  · have hid : (g1 : K) * U 4 =
        ((((-1) * g0) + ((-1) * g1)) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 14 + (((-1) * g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 14, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 5 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (g1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 23 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((g1 * t) : K) * U 7 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : ((g1 * t) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((g0 * t) : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 20 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : ((g0 * t) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((g0 * t) : K) * U 13 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((g0 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((1 / g1) * ((t * (g0 ^ 2)) + (g0 * g1 * t))) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)

/-- Onto face 2, chart Z344/2. -/
theorem s01US_Z344_b2_onto2 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) (hn2 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((g1 ^ 2) : K) * U 3 =
        (((-1) * (g0 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 ^ 2) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : ((g1 ^ 2) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hn1)
  · have hid : (g1 : K) * U 4 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 14 + (((-1) * g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 14, hU 21] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 5 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (g1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 23 + (t : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((g1 * t) : K) * U 7 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : ((g1 * t) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((g0 * t) : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 20 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : ((g0 * t) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((g0 * t) : K) * U 13 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((g0 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (t * (g0 ^ 2) * (1 / g1)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)

/-- Onto face 2, chart Z344/3. -/
theorem s01US_Z344_b3_onto2 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) (hn2 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 3 =
        ((g0 + g1) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((g0 * g1) : K) * U 4 =
        (((g1 ^ 2) + (g0 * g1)) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((g0 * g1) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 14 + (((-1) * t * (g0 ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + ((((-1) * t * (g0 ^ 2)) + ((-1) * t * (g1 ^ 2)) + ((-1) * g0 * g1 * t)) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 14, hU 21, hU 24] at hid
    have hz : ((g0 * g1) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (g1 : K) * U 5 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (g1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 23 + (t : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((g1 * t) : K) * U 7 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : ((g1 * t) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((g0 * t) : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 20 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : ((g0 * t) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((g0 * t) : K) * U 13 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((g0 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (((-1) * g0 * t) + ((-1) * g1 * t)) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)

/-- Onto face 2, chart Z344/4. -/
theorem s01US_Z344_b4_onto2 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) (hn2 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 3 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 14 + (((-1) * g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + (((g1 * t) + ((-1) * g0 * t)) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 14, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 5 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (g1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 23 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((g1 * t) : K) * U 7 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : ((g1 * t) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((g0 * t) : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 20 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : ((g0 * t) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((g0 * t) : K) * U 13 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((g0 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)

/-- Onto face 2, chart Z344/5. -/
theorem s01US_Z344_b5_onto2 (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (2 : K) * U 3 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 8 + (2 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (2 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num : (2 : K) ≠ 0)
  · have hid : (1 : K) * U 4 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 14 + (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 15] at hid
    have hz : (1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (t : K) * U 5 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 15 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 25 := by
      simp only [s01ColN_2_15, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 15, hU 25] at hid
    have hz : (t : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 12 + (2 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 15 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 23 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15, s01ColN_2_23]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15, hU 23] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((2 * t) : K) * U 7 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 8 + ((2 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : ((2 * t) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn1)
  · have hid : (t : K) * U 8 =
        ((-2) : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 9 + ((-2) : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 12 + ((-4) : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 15 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 20 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15, s01ColN_2_20]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15, hU 20] at hid
    have hz : (t : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((g1 * t) : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 9 + (2 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 12 + (2 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15] at hid
    have hz : ((g1 * t) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 12 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 9 + ((-2) : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 12 + ((-4) : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15] at hid
    have hz : ((g1 * t) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 13 =
        (2 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 9 + (2 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 12 + (4 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15] at hid
    have hz : ((g1 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1 / 2) * g1 * t) ((-1 / 2) * g1 * t) 0 (g1 * t) 0 0 ((-1 / 2) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z344/6. -/
theorem s01US_Z344_b6_onto2 (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 8 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (2 : K) * U 4 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 9 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 12 + (2 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 14 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 15] at hid
    have hz : (2 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num : (2 : K) ≠ 0)
  · have hid : (t : K) * U 5 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 15 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 25 := by
      simp only [s01ColN_2_15, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 15, hU 25] at hid
    have hz : (t : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((2 * t) : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 9 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 15 + ((2 * t) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 23 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15, s01ColN_2_23]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15, hU 23] at hid
    have hz : ((2 * t) : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn1)
  · have hid : (t : K) * U 7 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (t : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((2 * t) : K) * U 8 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 9 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 15 + ((2 * t) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 20 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15, s01ColN_2_20]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15, hU 20] at hid
    have hz : ((2 * t) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn1)
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((2 * g1 * t) : K) * U 11 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15] at hid
    have hz : ((2 * g1 * t) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn0) hn1)
  · have hid : ((2 * g1 * t) : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 9 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15] at hid
    have hz : ((2 * g1 * t) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn0) hn1)
  · have hid : ((2 * g1 * t) : K) * U 13 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 12 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15] at hid
    have hz : ((2 * g1 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn0) hn1)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) (g1 * t) 0 (g1 * t) 0 0 g1 g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z344/7. -/
theorem s01US_Z344_b7_onto2 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) (hn2 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 3 =
        (g0 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (g1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 14 + (((-1) * g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + ((((-1) * g0 * t) + ((-1) * g1 * t)) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 14, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 5 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (g1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 23 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((g1 * t) : K) * U 7 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : ((g1 * t) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((g0 * t) : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 20 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : ((g0 * t) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((g0 * t) : K) * U 13 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((g0 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 ((-1) * g0 * t) (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)

/-- Onto face 2, chart Z344/8. -/
theorem s01US_Z344_b8_onto2 (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        ((-2) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 8 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 4 =
        (2 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 9 + (2 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 14 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14] at hid
    have hz : (1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (t : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 15 + (t : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 25 := by
      simp only [s01ColN_2_15, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 15, hU 25] at hid
    have hz : (t : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        ((-2) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 9 + ((-2) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 15 + (t : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 23 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15, s01ColN_2_23]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15, hU 23] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 7 =
        (2 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (t : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((2 * t) : K) * U 8 =
        (2 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 9 + (2 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 12 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 15 + ((2 * t) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 20 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15, s01ColN_2_20]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15, hU 20] at hid
    have hz : ((2 * t) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn1)
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((g1 * t) : K) * U 11 =
        ((-2) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 9 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15] at hid
    have hz : ((g1 * t) : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((2 * g1 * t) : K) * U 12 =
        (4 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 9 + (2 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 12 + ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15] at hid
    have hz : ((2 * g1 * t) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn0) hn1)
  · have hid : ((2 * g1 * t) : K) * U 13 =
        ((-2) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 9 + ((-2) : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 15 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 15] at hid
    have hz : ((2 * g1 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn0) hn1)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (2 * g1 * t) ((-2) * g1 * t) 0 (g1 * t) 0 0 ((-2) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z344/9. -/
theorem s01US_Z344_b9_onto2 (a0 g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : ((g1 * t) : K) * U 3 =
        (((-1) * a0) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : ((g1 * t) : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 4 =
        (a0 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 14 + ((g1 * (t ^ 2)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 21 + (((g1 * (t ^ 2)) + ((-1) * a0 * t)) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 14, hU 21, hU 24] at hid
    have hz : ((g1 * t) : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : (1 : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 21 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 + (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (t : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 23 + (t : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 7 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (t : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 8 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 20 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (t : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((g1 * t) : K) * U 13 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((g1 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 a0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z344/10. -/
theorem s01US_Z344_b10_onto2 (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_8, s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 4 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 9 + (2 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 14 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14, hU 24] at hid
    have hz : (1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (t : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (t : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 23 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 7 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (t : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 8 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 20 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (t : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((g1 * t) : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((g1 * t) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 13 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((g1 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 (g1 * t) ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Onto face 2, chart Z344/12. -/
theorem s01US_Z344_b12_onto2 (g0 g1 t : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) (hn2 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 13 := by
      simp only [s01ColN_2_13]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 4 =
        (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 14 + (((-1) * g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + (((-1) * g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_14, s01ColN_2_21, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 14, hU 21, hU 24] at hid
    have hz : (g1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 5 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 + (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 + (g1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 25 := by
      simp only [s01ColN_2_21, s01ColN_2_24, s01ColN_2_25]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21, hU 24, hU 25] at hid
    have hz : (g1 : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 23 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : ((g1 * t) : K) * U 7 =
        (((-1) * g0) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : ((g1 * t) : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · have hid : ((g0 * t) : K) * U 8 =
        (((-1) * g1) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + ((g0 * t) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 20 + ((g1 * t) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : ((g0 * t) : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (g1 : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 21 := by
      simp only [s01ColN_2_21]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 21] at hid
    have hz : (g1 : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : ((g0 * t) : K) * U 13 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 12 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((g0 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 (g0 * t) 0 (g1 * t) 0 0 g0 g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)

/-- Onto face 2, chart Z344/13. -/
theorem s01US_Z344_b13_onto2 (g1 t : K) (hn0 : g1 ≠ 0) (hn1 : t ≠ 0) :
    S03Onto (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 := by
  intro U hU
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hid : (1 : K) * U 0 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 3 := by
      simp only [s01ColN_2_3]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 3] at hid
    have hz : (1 : K) * U 0 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 1 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 7 := by
      simp only [s01ColN_2_7]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 7] at hid
    have hz : (1 : K) * U 1 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 2 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 10 := by
      simp only [s01ColN_2_10]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 10] at hid
    have hz : (1 : K) * U 2 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 3 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 13 := by
      simp only [s01ColN_2_13]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 13] at hid
    have hz : (1 : K) * U 3 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (1 : K) * U 4 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 14 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_14]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 14] at hid
    have hz : (1 : K) * U 4 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (t : K) * U 5 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 25 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_25]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 25] at hid
    have hz : (t : K) * U 5 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 6 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 23 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_23, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 23, hU 24] at hid
    have hz : (t : K) * U 6 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 7 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 22 := by
      simp only [s01ColN_2_8, s01ColN_2_22]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 22] at hid
    have hz : (t : K) * U 7 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 8 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 20 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_20, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 20, hU 24] at hid
    have hz : (t : K) * U 8 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (t : K) * U 9 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 19 := by
      simp only [s01ColN_2_8, s01ColN_2_19]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8, hU 19] at hid
    have hz : (t : K) * U 9 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · have hid : (1 : K) * U 10 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 16 := by
      simp only [s01ColN_2_16]
    rw [hU 16] at hid
    have hz : (1 : K) * U 10 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · have hid : (g1 : K) * U 11 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 24] at hid
    have hz : (g1 : K) * U 11 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · have hid : ((g1 * t) : K) * U 12 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 9 + (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (((-1) * t) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_9, s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 9, hU 12, hU 24] at hid
    have hz : ((g1 * t) : K) * U 12 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 13 =
        ((-1) : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 12 + (t : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 24 := by
      simp only [s01ColN_2_12, s01ColN_2_24]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 12, hU 24] at hid
    have hz : ((g1 * t) : K) * U 13 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · have hid : ((g1 * t) : K) * U 14 =
        (1 : K) * s03Col U (s01Nu 0 0 0 0 0 ((-1) * g1 * t) 0 (g1 * t) 0 0 ((-1) * g1) g1) 2 8 := by
      simp only [s01ColN_2_8]
      field_simp [hn0, hn1]
      <;> ring
    rw [hU 8] at hid
    have hz : ((g1 * t) : K) * U 14 = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
