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

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil0_degree1 (g1 q : K) (hn0 : g1 ≠ 0) (hn1 : q ≠ 0) :
    ((-1) * g1 * q) ≠ 0 := by
  have hid : ((-1) * g1 * q) = ((-1) * g1 * q) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil0_degree2 (c1 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0) :
    (2 * c1 * g1) ≠ 0 := by
  have hid : (2 * c1 * g1) = (2 * c1 * g1) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil1_degree1 (g1 q : K) (hn0 : g1 ≠ 0) (hn1 : q ≠ 0) :
    (g1 * (q ^ 2)) ≠ 0 := by
  have hid : (g1 * (q ^ 2)) = (g1 * (q ^ 2)) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero hn0 (pow_ne_zero 2 hn1))

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil1_degree2 (g0 g1 q : K) (hn0 : g0 ≠ 0) (hn1 : q ≠ 0) (hn2 : g1 ≠ 0) :
    ((-1) * g0 * (g1 ^ 3) * (q ^ 2)) ≠ 0 := by
  have hid : ((-1) * g0 * (g1 ^ 3) * (q ^ 2)) = ((-1) * g0 * (g1 ^ 3) * (q ^ 2)) := by
    field_simp [hn0, hn1, hn2]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) (pow_ne_zero 2 hn1)) (pow_ne_zero 3 hn2))

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil1_degree3 (g0 g1 q : K) (hn0 : g0 ≠ 0) (hn1 : g1 ≠ 0) (hn2 : q ≠ 0) :
    (g0 * g1 * q) ≠ 0 := by
  have hid : (g0 * g1 * q) = (g0 * g1 * q) := by
    field_simp [hn0, hn1, hn2]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil2_degree1 (c1 q : K) (hn0 : c1 ≠ 0) (hn1 : q ≠ 0) :
    ((-1) * c1 * q) ≠ 0 := by
  have hid : ((-1) * c1 * q) = ((-1) * c1 * q) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil2_degree2 (a4 c1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) :
    (2 * a4 * c1) ≠ 0 := by
  have hid : (2 * a4 * c1) = (2 * a4 * c1) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil3_degree1 (g1 q : K) (hn0 : g1 ≠ 0) (hn1 : q ≠ 0) :
    ((-1) * g1 * q) ≠ 0 := by
  have hid : ((-1) * g1 * q) = ((-1) * g1 * q) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil3_degree2 (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    ((-2) * a4 * g1) ≠ 0 := by
  have hid : ((-2) * a4 * g1) = ((-2) * a4 * g1) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-2) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil4_degree1 (g1 : K) (hn0 : g1 ≠ 0) :
    ((-1) * g1) ≠ 0 := by
  have hid : ((-1) * g1) = ((-1) * g1) := by
    field_simp [hn0]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil4_degree2 (a3 g1 q : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) (hn2 : q ≠ 0) :
    (2 * a3 * g1 * q) ≠ 0 := by
  have hid : (2 * a3 * g1 * q) = (2 * a3 * g1 * q) := by
    field_simp [hn0, hn1, hn2]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn0) hn1) hn2)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil5_degree1 (c1 q : K) (hn0 : c1 ≠ 0) (hn1 : q ≠ 0) :
    ((-1) * c1 * q) ≠ 0 := by
  have hid : ((-1) * c1 * q) = ((-1) * c1 * q) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil5_degree2 (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    ((-2) * a4 * g1) ≠ 0 := by
  have hid : ((-2) * a4 * g1) = ((-2) * a4 * g1) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-2) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil6_degree1 (a3 : K) (hn0 : a3 ≠ 0) :
    ((-1) * a3) ≠ 0 := by
  have hid : ((-1) * a3) = ((-1) * a3) := by
    field_simp [hn0]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil6_degree2 (g1 q : K) (hn0 : q ≠ 0) (hn1 : g1 ≠ 0) :
    (q * (g1 ^ 2)) ≠ 0 := by
  have hid : (q * (g1 ^ 2)) = (q * (g1 ^ 2)) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero hn0 (pow_ne_zero 2 hn1))

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil7_degree1 (a4 : K) (hn0 : a4 ≠ 0) :
    a4 ≠ 0 := by
  have hid : a4 = a4 := by
    field_simp [hn0]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hn0

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil7_degree2 (a4 q : K) (hn0 : q ≠ 0) (hn1 : a4 ≠ 0) :
    ((-1) * q * (a4 ^ 2)) ≠ 0 := by
  have hid : ((-1) * q * (a4 ^ 2)) = ((-1) * q * (a4 ^ 2)) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) (pow_ne_zero 2 hn1))

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil8_degree1 (c1 q : K) (hn0 : c1 ≠ 0) (hn1 : q ≠ 0) :
    ((-1) * c1 * q) ≠ 0 := by
  have hid : ((-1) * c1 * q) = ((-1) * c1 * q) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil8_degree2 (a3 c1 : K) (hn0 : a3 ≠ 0) (hn1 : c1 ≠ 0) :
    (2 * a3 * c1) ≠ 0 := by
  have hid : (2 * a3 * c1) = (2 * a3 * c1) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil9_degree1 (g1 q : K) (hn0 : g1 ≠ 0) (hn1 : q ≠ 0) :
    ((-1) * g1 * q) ≠ 0 := by
  have hid : ((-1) * g1 * q) = ((-1) * g1 * q) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil9_degree2 (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    ((-2) * a3 * g1) ≠ 0 := by
  have hid : ((-2) * a3 * g1) = ((-2) * a3 * g1) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-2) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil10_degree1 (g1 q : K) (hn0 : g1 ≠ 0) (hn1 : q ≠ 0) :
    ((-1) * g1 * q) ≠ 0 := by
  have hid : ((-1) * g1 * q) = ((-1) * g1 * q) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil10_degree2 (g1 q : K) (hn0 : q ≠ 0) (hn1 : g1 ≠ 0) :
    (2 * (g1 ^ 4) * (q ^ 2)) ≠ 0 := by
  have hid : (2 * (g1 ^ 4) * (q ^ 2)) = (2 * (g1 ^ 4) * (q ^ 2)) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) (pow_ne_zero 2 hn0)) (pow_ne_zero 4 hn1))

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil10_degree3 (g1 q : K) (hn0 : q ≠ 0) (hn1 : g1 ≠ 0) :
    ((-1) * q * (g1 ^ 2)) ≠ 0 := by
  have hid : ((-1) * q * (g1 ^ 2)) = ((-1) * q * (g1 ^ 2)) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) (pow_ne_zero 2 hn1))

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil11_degree1 (g1 q : K) (hn0 : g1 ≠ 0) (hn1 : q ≠ 0) :
    ((-1) * g1 * q) ≠ 0 := by
  have hid : ((-1) * g1 * q) = ((-1) * g1 * q) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-1) : K) ≠ 0) hn0) hn1)

/-- Exact coefficient minor; matrix and row labels are in pencil_bounds_01.json. -/
theorem s01US_pencil11_degree2 (g1 t : K) (hn0 : t ≠ 0) (hn1 : g1 ≠ 0) :
    ((-2) * t * (g1 ^ 2)) ≠ 0 := by
  have hid : ((-2) * t * (g1 ^ 2)) = ((-2) * t * (g1 ^ 2)) := by
    field_simp [hn0, hn1]
    <;> ring
  rw [hid]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using (mul_ne_zero (mul_ne_zero (by norm_num : ((-2) : K) ≠ 0) hn0) (pow_ne_zero 2 hn1))

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
