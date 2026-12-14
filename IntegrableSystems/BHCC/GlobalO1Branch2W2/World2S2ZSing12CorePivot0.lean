/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2TwoLagSing12CoreResidual

/-!
# Exact eigen coefficient pivots: faces 0, 1

These are coefficient-system theorems, not yet a polynomial eigen-space classification.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open Matrix MvPolynomial
variable {K : Type*} [Field K]


/-- Saved `12 × 2` coefficient matrix in `eigen_0_1.json`. -/
def eigen0_1 (rho lam : K) : Matrix (Fin 12) (Fin 2) K :=
  ![![(1 + ((-1) * lam)), 0],
    ![(-1), 0],
    ![0, ((-1) * lam * rho)],
    ![lam, 0],
    ![0, (1 + ((-1) * lam) + (lam * rho))],
    ![0, ((-1) + lam)],
    ![(1 + ((-1) * lam)), 0],
    ![(-1), 0],
    ![0, ((-1) * lam * rho)],
    ![lam, 0],
    ![0, (1 + ((-1) * lam) + (lam * rho))],
    ![0, ((-1) + lam)]]

theorem eigen0_1_zero [CharZero K] {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    (a : Fin 2 → K) (h : LinKernel (eigen0_1 rho lam) a) : a = 0 := by
  have h1 := h 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h1
  change ((-1) * a 0 + (0 * a 1 + 0)) = 0 at h1
  have h2 := h 2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h2
  change (0 * a 0 + (((-1) * lam * rho) * a 1 + 0)) = 0 at h2
  have p0 : 1 * a 0 = 0 := by
    linear_combination (-1) * h1
  have z0 : a 0 = 0 := (mul_eq_zero.mp p0).resolve_left (by simp [hr, hl])
  have p1 : (lam * rho) * a 1 = 0 := by
    linear_combination (-1) * h2
  have z1 : a 1 = 0 := (mul_eq_zero.mp p1).resolve_left (by simp [hr, hl])
  funext j
  fin_cases j <;> assumption

/-- Saved `36 × 7` coefficient matrix in `eigen_0_2.json`. -/
def eigen0_2 (rho lam : K) : Matrix (Fin 36) (Fin 7) K :=
  ![![0, 0, 0, 0, 0, ((-1) * rho * ((-1) + lam)), 0],
    ![1, 0, 0, rho, ((-1) * rho * ((-1) + lam)), 0, 0],
    ![0, 0, 0, 0, 0, (1 + ((-1) * lam)), 0],
    ![((-1) * lam), 0, 0, ((-1) * lam * rho), (1 + ((-1) * lam)), 0, 0],
    ![0, 0, 0, (1 + ((-1) * lam)), 0, 0, 0],
    ![0, 0, 0, 0, 0, ((-1) * rho), 0],
    ![(-1), 0, 0, ((-1) * rho), ((-1) * rho), 0, ((-1) * lam * (rho ^ 2))],
    ![0, 0, 0, 0, 0, ((-1) + (lam * rho)), 0],
    ![0, 0, 1, 0, 0, 0, (rho * (1 + ((-1) * lam) + (lam * rho)))],
    ![0, 0, (-1), (-1), (-1), 0, (rho * ((-1) + lam))],
    ![0, 0, ((-1) * lam * rho), 0, 0, 0, ((-1) * lam * rho)],
    ![0, (1 + ((-1) * lam * rho)), 0, 0, 0, 0, 0],
    ![0, (-1), 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, lam, 0],
    ![lam, 0, (lam * ((-1) + rho)), (lam * rho), (lam * rho), 0, (1 + ((-1) * lam) + (lam * rho))],
    ![0, 0, lam, lam, lam, 0, ((-1) + lam)],
    ![0, (lam * ((-1) + rho)), 0, 0, 0, 0, 0],
    ![0, lam, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, ((-1) * rho * ((-1) + lam)), 0],
    ![1, 0, 0, rho, ((-1) * rho * ((-1) + lam)), 0, 0],
    ![0, 0, 0, 0, 0, (1 + ((-1) * lam)), 0],
    ![((-1) * lam), 0, 0, ((-1) * lam * rho), (1 + ((-1) * lam)), 0, 0],
    ![0, 0, 0, (1 + ((-1) * lam)), 0, 0, 0],
    ![0, 0, 0, 0, 0, ((-1) * rho), 0],
    ![(-1), 0, 0, ((-1) * rho), ((-1) * rho), 0, ((-1) * lam * (rho ^ 2))],
    ![0, 0, 0, 0, 0, ((-1) + (lam * rho)), 0],
    ![0, 0, 1, 0, 0, 0, (rho * (1 + ((-1) * lam) + (lam * rho)))],
    ![0, 0, (-1), (-1), (-1), 0, (rho * ((-1) + lam))],
    ![0, 0, ((-1) * lam * rho), 0, 0, 0, ((-1) * lam * rho)],
    ![0, (1 + ((-1) * lam * rho)), 0, 0, 0, 0, 0],
    ![0, (-1), 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, lam, 0],
    ![lam, 0, (lam * ((-1) + rho)), (lam * rho), (lam * rho), 0, (1 + ((-1) * lam) + (lam * rho))],
    ![0, 0, lam, lam, lam, 0, ((-1) + lam)],
    ![0, (lam * ((-1) + rho)), 0, 0, 0, 0, 0],
    ![0, lam, 0, 0, 0, 0, 0]]

theorem eigen0_2_zero_of_free_zero [CharZero K] {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    (a : Fin 7 → K) (h : LinKernel (eigen0_2 rho lam) a) (hf : a 6 = 0) : a = 0 := by
  have h1 := h 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h1
  change (1 * a 0 + (0 * a 1 + (0 * a 2 + (rho * a 3 + (((-1) * rho * ((-1) + lam)) * a 4 + (0 * a 5 + (0 * a 6 + 0))))))) = 0 at h1
  have h5 := h 5
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h5
  change (0 * a 0 + (0 * a 1 + (0 * a 2 + (0 * a 3 + (0 * a 4 + (((-1) * rho) * a 5 + (0 * a 6 + 0))))))) = 0 at h5
  have h6 := h 6
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h6
  change ((-1) * a 0 + (0 * a 1 + (0 * a 2 + (((-1) * rho) * a 3 + (((-1) * rho) * a 4 + (0 * a 5 + (((-1) * lam * (rho ^ 2)) * a 6 + 0))))))) = 0 at h6
  have h8 := h 8
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h8
  change (0 * a 0 + (0 * a 1 + (1 * a 2 + (0 * a 3 + (0 * a 4 + (0 * a 5 + ((rho * (1 + ((-1) * lam) + (lam * rho))) * a 6 + 0))))))) = 0 at h8
  have h9 := h 9
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h9
  change (0 * a 0 + (0 * a 1 + ((-1) * a 2 + ((-1) * a 3 + ((-1) * a 4 + (0 * a 5 + ((rho * ((-1) + lam)) * a 6 + 0))))))) = 0 at h9
  have h12 := h 12
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h12
  change (0 * a 0 + ((-1) * a 1 + (0 * a 2 + (0 * a 3 + (0 * a 4 + (0 * a 5 + (0 * a 6 + 0))))))) = 0 at h12
  have p0 : 1 * a 0 + (lam * (rho ^ 2) * (1 + rho)) * a 6 = 0 := by
    linear_combination (-1) * h6 + rho * h8 + rho * h9
  rw [hf, mul_zero, add_zero] at p0
  have z0 : a 0 = 0 := (mul_eq_zero.mp p0).resolve_left (by simp [hr, hl])
  have p5 : rho * a 5 = 0 := by
    linear_combination (-1) * h5
  have z5 : a 5 = 0 := (mul_eq_zero.mp p5).resolve_left (by simp [hr, hl])
  have p4 : (lam * rho) * a 4 + (lam * (rho ^ 2)) * a 6 = 0 := by
    linear_combination (-1) * h1 + (-1) * h6
  rw [hf, mul_zero, add_zero] at p4
  have z4 : a 4 = 0 := (mul_eq_zero.mp p4).resolve_left (by simp [hr, hl])
  have p2 : 1 * a 2 + (rho * (1 + ((-1) * lam) + (lam * rho))) * a 6 = 0 := by
    linear_combination 1 * h8
  rw [hf, mul_zero, add_zero] at p2
  have z2 : a 2 = 0 := (mul_eq_zero.mp p2).resolve_left (by simp [hr, hl])
  have p3 : (lam * rho) * a 3 + ((-1) * lam * (rho ^ 2) * (1 + (lam * rho))) * a 6 = 0 := by
    linear_combination 1 * h1 + 1 * h6 + ((-1) * lam * rho) * h8 + ((-1) * lam * rho) * h9
  rw [hf, mul_zero, add_zero] at p3
  have z3 : a 3 = 0 := (mul_eq_zero.mp p3).resolve_left (by simp [hr, hl])
  have p1 : 1 * a 1 = 0 := by
    linear_combination (-1) * h12
  have z1 : a 1 = 0 := (mul_eq_zero.mp p1).resolve_left (by simp [hr, hl])
  funext j
  fin_cases j <;> assumption

/-- Saved `58 × 10` coefficient matrix in `eigen_0_3.json`. -/
def eigen0_3 (rho lam : K) : Matrix (Fin 58) (Fin 10) K :=
  ![![0, 0, 0, rho, 0, 0, 0, 0, (rho ^ 2), ((-1) * (rho ^ 2) * ((-1) + lam))],
    ![0, 0, 0, ((-1) * lam * rho), 0, 1, 0, 0, ((-1) * lam * (rho ^ 2)), ((-1) * rho * ((-1) + lam))],
    ![0, 0, 0, 0, 0, (-1), 0, 0, ((-1) * rho * ((-1) + lam)), 0],
    ![0, rho, rho, 0, 0, 0, (rho ^ 2), 0, 0, 0],
    ![0, 0, 0, 1, 0, ((-1) * lam * rho), 0, 0, rho, ((-1) * rho * ((-1) + lam))],
    ![0, 0, (1 + ((-1) * lam * rho)), 0, 0, 0, ((-1) * rho * ((-1) + (lam * rho))), 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, ((-1) * rho * ((-1) + lam)), 0, 0, 0],
    ![0, 0, 0, ((-1) * lam), 0, (lam * ((-1) + rho)), 0, 0, ((-1) * lam * rho), (1 + ((-1) * lam))],
    ![0, 0, 0, 0, 0, lam, 0, 0, (1 + ((-1) * lam)), 0],
    ![0, ((-1) * lam * rho), ((-1) * lam), 0, 0, 0, ((-1) * lam * rho), 0, 0, 0],
    ![0, ((-1) * lam), 0, 0, 0, 0, (1 + ((-1) * lam)), 0, 0, 0],
    ![0, 0, 0, ((-1) * rho), 0, 0, 0, 0, ((-1) * (rho ^ 2)), ((-1) * (rho ^ 2))],
    ![0, 0, 0, 0, 0, 0, 0, rho, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ((-1) * rho), ((-1) * rho), ((-1) * rho)],
    ![0, ((-1) * rho), ((-1) * rho), 0, 0, 0, ((-1) * (rho ^ 2)), 0, 0, 0],
    ![0, 0, 0, (-1), 0, 0, 0, ((-1) * lam * (rho ^ 2)), ((-1) * rho), ((-1) * rho)],
    ![1, 0, 0, 0, ((-1) * rho * ((-1) + (lam * rho))), 0, ((-1) * rho), 0, 0, 0],
    ![(-1), (-1), (-1), 0, ((-1) * rho), 0, ((-1) * rho), 0, 0, 0],
    ![0, 0, 0, (lam * rho), 0, 0, 0, (1 + (lam * (rho ^ 2)) + ((-1) * lam * rho)), (lam * (rho ^ 2)), (lam * (rho ^ 2))],
    ![0, 0, 0, 0, 0, 0, 0, ((-1) + (lam * rho)), ((-1) + (lam * rho)), ((-1) + (lam * rho))],
    ![0, 0, 0, 0, (lam * rho * ((-1) + rho)), 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, (lam * rho), 0, (-1), 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ((-1) * lam * rho), 0, 0],
    ![((-1) * lam * rho), 0, 0, 0, (1 + ((-1) * lam * rho)), 0, (lam * (rho ^ 2)), 0, 0, 0],
    ![0, 0, 0, 0, (-1), 0, (lam * rho), 0, 0, 0],
    ![0, 0, 0, lam, 0, 0, 0, (lam * ((-1) + rho)), (lam * rho), (lam * rho)],
    ![0, 0, 0, 0, 0, 0, 0, lam, lam, lam],
    ![(lam * ((-1) + rho)), (lam * rho), (lam * rho), 0, (lam * ((-1) + rho)), 0, (lam * rho), 0, 0, 0],
    ![lam, lam, lam, 0, lam, 0, lam, 0, 0, 0],
    ![0, 0, 0, rho, 0, 0, 0, 0, (rho ^ 2), ((-1) * (rho ^ 2) * ((-1) + lam))],
    ![0, 0, 0, ((-1) * lam * rho), 0, 1, 0, 0, ((-1) * lam * (rho ^ 2)), ((-1) * rho * ((-1) + lam))],
    ![0, 0, 0, 0, 0, (-1), 0, 0, ((-1) * rho * ((-1) + lam)), 0],
    ![0, rho, rho, 0, 0, 0, (rho ^ 2), 0, 0, 0],
    ![0, 0, 0, 1, 0, ((-1) * lam * rho), 0, 0, rho, ((-1) * rho * ((-1) + lam))],
    ![0, 0, (1 + ((-1) * lam * rho)), 0, 0, 0, ((-1) * rho * ((-1) + (lam * rho))), 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, ((-1) * rho * ((-1) + lam)), 0, 0, 0],
    ![0, 0, 0, ((-1) * lam), 0, (lam * ((-1) + rho)), 0, 0, ((-1) * lam * rho), (1 + ((-1) * lam))],
    ![0, 0, 0, 0, 0, lam, 0, 0, (1 + ((-1) * lam)), 0],
    ![0, ((-1) * lam * rho), ((-1) * lam), 0, 0, 0, ((-1) * lam * rho), 0, 0, 0],
    ![0, ((-1) * lam), 0, 0, 0, 0, (1 + ((-1) * lam)), 0, 0, 0],
    ![0, 0, 0, ((-1) * rho), 0, 0, 0, 0, ((-1) * (rho ^ 2)), ((-1) * (rho ^ 2))],
    ![0, 0, 0, 0, 0, 0, 0, rho, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ((-1) * rho), ((-1) * rho), ((-1) * rho)],
    ![0, ((-1) * rho), ((-1) * rho), 0, 0, 0, ((-1) * (rho ^ 2)), 0, 0, 0],
    ![0, 0, 0, (-1), 0, 0, 0, ((-1) * lam * (rho ^ 2)), ((-1) * rho), ((-1) * rho)],
    ![1, 0, 0, 0, ((-1) * rho * ((-1) + (lam * rho))), 0, ((-1) * rho), 0, 0, 0],
    ![(-1), (-1), (-1), 0, ((-1) * rho), 0, ((-1) * rho), 0, 0, 0],
    ![0, 0, 0, (lam * rho), 0, 0, 0, (1 + (lam * (rho ^ 2)) + ((-1) * lam * rho)), (lam * (rho ^ 2)), (lam * (rho ^ 2))],
    ![0, 0, 0, 0, 0, 0, 0, ((-1) + (lam * rho)), ((-1) + (lam * rho)), ((-1) + (lam * rho))],
    ![0, 0, 0, 0, (lam * rho * ((-1) + rho)), 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, (lam * rho), 0, (-1), 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, ((-1) * lam * rho), 0, 0],
    ![((-1) * lam * rho), 0, 0, 0, (1 + ((-1) * lam * rho)), 0, (lam * (rho ^ 2)), 0, 0, 0],
    ![0, 0, 0, 0, (-1), 0, (lam * rho), 0, 0, 0],
    ![0, 0, 0, lam, 0, 0, 0, (lam * ((-1) + rho)), (lam * rho), (lam * rho)],
    ![0, 0, 0, 0, 0, 0, 0, lam, lam, lam],
    ![(lam * ((-1) + rho)), (lam * rho), (lam * rho), 0, (lam * ((-1) + rho)), 0, (lam * rho), 0, 0, 0],
    ![lam, lam, lam, 0, lam, 0, lam, 0, 0, 0]]

theorem eigen0_3_zero [CharZero K] {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    (a : Fin 10 → K) (h : LinKernel (eigen0_3 rho lam) a) : a = 0 := by
  have h0 := h 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h0
  change (0 * a 0 + (0 * a 1 + (0 * a 2 + (rho * a 3 + (0 * a 4 + (0 * a 5 + (0 * a 6 + (0 * a 7 + ((rho ^ 2) * a 8 + (((-1) * (rho ^ 2) * ((-1) + lam)) * a 9 + 0)))))))))) = 0 at h0
  have h1 := h 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h1
  change (0 * a 0 + (0 * a 1 + (0 * a 2 + (((-1) * lam * rho) * a 3 + (0 * a 4 + (1 * a 5 + (0 * a 6 + (0 * a 7 + (((-1) * lam * (rho ^ 2)) * a 8 + (((-1) * rho * ((-1) + lam)) * a 9 + 0)))))))))) = 0 at h1
  have h3 := h 3
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h3
  change (0 * a 0 + (rho * a 1 + (rho * a 2 + (0 * a 3 + (0 * a 4 + (0 * a 5 + ((rho ^ 2) * a 6 + (0 * a 7 + (0 * a 8 + (0 * a 9 + 0)))))))))) = 0 at h3
  have h6 := h 6
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h6
  change (0 * a 0 + (1 * a 1 + (0 * a 2 + (0 * a 3 + (0 * a 4 + (0 * a 5 + (((-1) * rho * ((-1) + lam)) * a 6 + (0 * a 7 + (0 * a 8 + (0 * a 9 + 0)))))))))) = 0 at h6
  have h11 := h 11
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h11
  change (0 * a 0 + (0 * a 1 + (0 * a 2 + (((-1) * rho) * a 3 + (0 * a 4 + (0 * a 5 + (0 * a 6 + (0 * a 7 + (((-1) * (rho ^ 2)) * a 8 + (((-1) * (rho ^ 2)) * a 9 + 0)))))))))) = 0 at h11
  have h12 := h 12
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h12
  change (0 * a 0 + (0 * a 1 + (0 * a 2 + (0 * a 3 + (0 * a 4 + (0 * a 5 + (0 * a 6 + (rho * a 7 + (0 * a 8 + (0 * a 9 + 0)))))))))) = 0 at h12
  have h13 := h 13
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h13
  change (0 * a 0 + (0 * a 1 + (0 * a 2 + (0 * a 3 + (0 * a 4 + (0 * a 5 + (0 * a 6 + (((-1) * rho) * a 7 + (((-1) * rho) * a 8 + (((-1) * rho) * a 9 + 0)))))))))) = 0 at h13
  have h16 := h 16
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h16
  change (1 * a 0 + (0 * a 1 + (0 * a 2 + (0 * a 3 + (((-1) * rho * ((-1) + (lam * rho))) * a 4 + (0 * a 5 + (((-1) * rho) * a 6 + (0 * a 7 + (0 * a 8 + (0 * a 9 + 0)))))))))) = 0 at h16
  have h17 := h 17
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h17
  change ((-1) * a 0 + ((-1) * a 1 + ((-1) * a 2 + (0 * a 3 + (((-1) * rho) * a 4 + (0 * a 5 + (((-1) * rho) * a 6 + (0 * a 7 + (0 * a 8 + (0 * a 9 + 0)))))))))) = 0 at h17
  have h21 := h 21
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h21
  change (0 * a 0 + (0 * a 1 + (0 * a 2 + (0 * a 3 + ((lam * rho) * a 4 + (0 * a 5 + ((-1) * a 6 + (0 * a 7 + (0 * a 8 + (0 * a 9 + 0)))))))))) = 0 at h21
  have p3 : rho * a 3 = 0 := by
    linear_combination (-1) * h11 + rho * h12 + rho * h13
  have z3 : a 3 = 0 := (mul_eq_zero.mp p3).resolve_left (by simp [hr, hl])
  have p5 : (lam * rho) * a 5 = 0 := by
    linear_combination (1 + ((-1) * lam) + (lam * rho)) * h0 + (lam * rho) * h1 + ((-1) * (1 + (lam * rho)) * ((-1) + lam)) * h11
  have z5 : a 5 = 0 := (mul_eq_zero.mp p5).resolve_left (by simp [hr, hl])
  have p2 : (2 * rho) * a 2 = 0 := by
    linear_combination (2 + lam) * h3 + ((-2) * rho) * h6 + (lam * rho) * h16 + (lam * rho) * h17 + (lam * (rho ^ 2)) * h21
  have z2 : a 2 = 0 := (mul_eq_zero.mp p2).resolve_left (by simp [hr, hl])
  have p1 : (2 * rho) * a 1 = 0 := by
    linear_combination (1 + ((-1) * lam)) * h3 + (2 * rho) * h6 + ((-1) * rho * ((-1) + lam)) * h16 + ((-1) * rho * ((-1) + lam)) * h17 + ((-1) * (rho ^ 2) * ((-1) + lam)) * h21
  have z1 : a 1 = 0 := (mul_eq_zero.mp p1).resolve_left (by simp [hr, hl])
  have p9 : (lam * (rho ^ 2)) * a 9 = 0 := by
    linear_combination (-1) * h0 + (-1) * h11
  have z9 : a 9 = 0 := (mul_eq_zero.mp p9).resolve_left (by simp [hr, hl])
  have p7 : rho * a 7 = 0 := by
    linear_combination 1 * h12
  have z7 : a 7 = 0 := (mul_eq_zero.mp p7).resolve_left (by simp [hr, hl])
  have p8 : (lam * (rho ^ 2)) * a 8 = 0 := by
    linear_combination 1 * h0 + 1 * h11 + ((-1) * lam * rho) * h12 + ((-1) * lam * rho) * h13
  have z8 : a 8 = 0 := (mul_eq_zero.mp p8).resolve_left (by simp [hr, hl])
  have p0 : (2 * lam * (rho ^ 2)) * a 0 = 0 := by
    linear_combination (1 + ((-2) * lam * rho)) * h3 + rho * h16 + ((-1) * rho * ((-1) + (2 * lam * rho))) * h17 + ((-1) * (rho ^ 2)) * h21
  have z0 : a 0 = 0 := (mul_eq_zero.mp p0).resolve_left (by simp [hr, hl])
  have p6 : (2 * (rho ^ 2)) * a 6 = 0 := by
    linear_combination (-1) * h3 + ((-1) * rho) * h16 + ((-1) * rho) * h17 + ((-1) * (rho ^ 2)) * h21
  have z6 : a 6 = 0 := (mul_eq_zero.mp p6).resolve_left (by simp [hr, hl])
  have p4 : (2 * lam * (rho ^ 3)) * a 4 = 0 := by
    linear_combination (-1) * h3 + ((-1) * rho) * h16 + ((-1) * rho) * h17 + (rho ^ 2) * h21
  have z4 : a 4 = 0 := (mul_eq_zero.mp p4).resolve_left (by simp [hr, hl])
  funext j
  fin_cases j <;> assumption

/-- Saved `92 × 7` coefficient matrix in `eigen_0_4.json`. -/
def eigen0_4 (rho lam : K) : Matrix (Fin 92) (Fin 7) K :=
  ![![0, 0, 0, 0, 0, rho, 0],
    ![0, 0, 0, 0, 0, ((-1) * rho), 0],
    ![0, 0, 0, (rho ^ 2), (rho ^ 2), 0, (rho ^ 3)],
    ![0, 0, 0, 0, 0, ((-1) * lam * (rho ^ 2)), 0],
    ![1, 0, 0, 0, ((-1) * rho * ((-1) + (lam * rho))), 0, ((-1) * (rho ^ 2) * ((-1) + (lam * rho)))],
    ![(-1), 0, 0, rho, 0, 0, ((-1) * (rho ^ 2) * ((-1) + lam))],
    ![0, 0, 0, 0, 0, (1 + (lam * (rho ^ 2)) + ((-1) * lam * rho)), 0],
    ![0, 0, 0, 0, 0, ((-1) + (lam * rho)), 0],
    ![0, 0, 0, ((-1) * lam * (rho ^ 2)), ((-1) * lam * rho), 0, ((-1) * lam * (rho ^ 2))],
    ![0, 0, 0, ((-1) * lam * rho), 0, 0, ((-1) * rho * ((-1) + lam))],
    ![0, (rho ^ 2), 0, 0, 0, 0, 0],
    ![0, 0, 0, rho, rho, 0, (rho ^ 2)],
    ![0, rho, 0, 0, 0, 0, 0],
    ![0, rho, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, ((-1) * lam * rho), 0],
    ![((-1) * lam * rho), 0, 0, 0, (1 + ((-1) * lam * rho)), 0, ((-1) * rho * ((-1) + (lam * rho)))],
    ![0, 0, 0, 1, 0, 0, ((-1) * rho * ((-1) + lam))],
    ![0, ((-1) * lam * (rho ^ 2)), 0, 0, 0, 0, 0],
    ![0, (1 + ((-1) * lam * rho)), 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, (lam * ((-1) + rho)), 0],
    ![0, 0, 0, 0, 0, lam, 0],
    ![(lam * ((-1) + rho)), 0, 0, ((-1) * lam * rho), ((-1) * lam), 0, ((-1) * lam * rho)],
    ![lam, 0, 0, ((-1) * lam), 0, 0, (1 + ((-1) * lam))],
    ![0, ((-1) * lam * rho), 0, 0, 0, 0, 0],
    ![0, ((-1) * lam), 0, 0, 0, 0, 0],
    ![0, 0, 0, ((-1) * (rho ^ 2)), ((-1) * (rho ^ 2)), 0, ((-1) * (rho ^ 3))],
    ![0, 0, rho, 0, 0, 0, ((-1) * (rho ^ 2))],
    ![0, 0, ((-1) * rho), ((-1) * rho), ((-1) * rho), 0, ((-1) * (rho ^ 2))],
    ![0, 0, 0, 0, 0, 0, ((-1) * rho)],
    ![0, ((-1) * (rho ^ 2)), 0, 0, 0, 0, 0],
    ![0, 0, 0, ((-1) * rho), ((-1) * rho), 0, ((-1) * (rho ^ 2))],
    ![0, ((-1) * rho), 0, 0, 0, 0, 0],
    ![0, ((-1) * rho), 0, 0, 0, 0, 0],
    ![0, 0, (1 + ((-1) * lam * (rho ^ 2))), 0, 0, 0, (rho * ((-1) + (lam * (rho ^ 2))))],
    ![0, 0, (-1), (-1), (-1), 0, (rho * ((-1) + (lam * rho)))],
    ![0, (-1), 0, 0, 0, 0, 0],
    ![0, 0, (lam * rho * ((-1) + rho)), (lam * (rho ^ 2)), (lam * (rho ^ 2)), 0, (lam * (rho ^ 2))],
    ![0, 0, (lam * rho), (lam * rho), (lam * rho), 0, ((-1) + (lam * rho))],
    ![0, 0, ((-1) * lam * rho), 0, 0, 0, (lam * (rho ^ 2))],
    ![0, 0, 0, 0, 0, 0, (lam * rho)],
    ![0, (lam * (rho ^ 2)), 0, 0, 0, 0, 0],
    ![0, (lam * rho), 0, 0, 0, 0, 0],
    ![0, 0, (lam * ((-1) + rho)), (lam * rho), (lam * rho), 0, (lam * rho)],
    ![0, 0, lam, lam, lam, 0, lam],
    ![0, (lam * rho), 0, 0, 0, 0, 0],
    ![0, lam, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, rho, 0],
    ![0, 0, 0, 0, 0, ((-1) * rho), 0],
    ![0, 0, 0, (rho ^ 2), (rho ^ 2), 0, (rho ^ 3)],
    ![0, 0, 0, 0, 0, ((-1) * lam * (rho ^ 2)), 0],
    ![1, 0, 0, 0, ((-1) * rho * ((-1) + (lam * rho))), 0, ((-1) * (rho ^ 2) * ((-1) + (lam * rho)))],
    ![(-1), 0, 0, rho, 0, 0, ((-1) * (rho ^ 2) * ((-1) + lam))],
    ![0, 0, 0, 0, 0, (1 + (lam * (rho ^ 2)) + ((-1) * lam * rho)), 0],
    ![0, 0, 0, 0, 0, ((-1) + (lam * rho)), 0],
    ![0, 0, 0, ((-1) * lam * (rho ^ 2)), ((-1) * lam * rho), 0, ((-1) * lam * (rho ^ 2))],
    ![0, 0, 0, ((-1) * lam * rho), 0, 0, ((-1) * rho * ((-1) + lam))],
    ![0, (rho ^ 2), 0, 0, 0, 0, 0],
    ![0, 0, 0, rho, rho, 0, (rho ^ 2)],
    ![0, rho, 0, 0, 0, 0, 0],
    ![0, rho, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, ((-1) * lam * rho), 0],
    ![((-1) * lam * rho), 0, 0, 0, (1 + ((-1) * lam * rho)), 0, ((-1) * rho * ((-1) + (lam * rho)))],
    ![0, 0, 0, 1, 0, 0, ((-1) * rho * ((-1) + lam))],
    ![0, ((-1) * lam * (rho ^ 2)), 0, 0, 0, 0, 0],
    ![0, (1 + ((-1) * lam * rho)), 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, (lam * ((-1) + rho)), 0],
    ![0, 0, 0, 0, 0, lam, 0],
    ![(lam * ((-1) + rho)), 0, 0, ((-1) * lam * rho), ((-1) * lam), 0, ((-1) * lam * rho)],
    ![lam, 0, 0, ((-1) * lam), 0, 0, (1 + ((-1) * lam))],
    ![0, ((-1) * lam * rho), 0, 0, 0, 0, 0],
    ![0, ((-1) * lam), 0, 0, 0, 0, 0],
    ![0, 0, 0, ((-1) * (rho ^ 2)), ((-1) * (rho ^ 2)), 0, ((-1) * (rho ^ 3))],
    ![0, 0, rho, 0, 0, 0, ((-1) * (rho ^ 2))],
    ![0, 0, ((-1) * rho), ((-1) * rho), ((-1) * rho), 0, ((-1) * (rho ^ 2))],
    ![0, 0, 0, 0, 0, 0, ((-1) * rho)],
    ![0, ((-1) * (rho ^ 2)), 0, 0, 0, 0, 0],
    ![0, 0, 0, ((-1) * rho), ((-1) * rho), 0, ((-1) * (rho ^ 2))],
    ![0, ((-1) * rho), 0, 0, 0, 0, 0],
    ![0, ((-1) * rho), 0, 0, 0, 0, 0],
    ![0, 0, (1 + ((-1) * lam * (rho ^ 2))), 0, 0, 0, (rho * ((-1) + (lam * (rho ^ 2))))],
    ![0, 0, (-1), (-1), (-1), 0, (rho * ((-1) + (lam * rho)))],
    ![0, (-1), 0, 0, 0, 0, 0],
    ![0, 0, (lam * rho * ((-1) + rho)), (lam * (rho ^ 2)), (lam * (rho ^ 2)), 0, (lam * (rho ^ 2))],
    ![0, 0, (lam * rho), (lam * rho), (lam * rho), 0, ((-1) + (lam * rho))],
    ![0, 0, ((-1) * lam * rho), 0, 0, 0, (lam * (rho ^ 2))],
    ![0, 0, 0, 0, 0, 0, (lam * rho)],
    ![0, (lam * (rho ^ 2)), 0, 0, 0, 0, 0],
    ![0, (lam * rho), 0, 0, 0, 0, 0],
    ![0, 0, (lam * ((-1) + rho)), (lam * rho), (lam * rho), 0, (lam * rho)],
    ![0, 0, lam, lam, lam, 0, lam],
    ![0, (lam * rho), 0, 0, 0, 0, 0],
    ![0, lam, 0, 0, 0, 0, 0]]

theorem eigen0_4_zero [CharZero K] {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    (a : Fin 7 → K) (h : LinKernel (eigen0_4 rho lam) a) : a = 0 := by
  have h0 := h 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h0
  change (0 * a 0 + (0 * a 1 + (0 * a 2 + (0 * a 3 + (0 * a 4 + (rho * a 5 + (0 * a 6 + 0))))))) = 0 at h0
  have h2 := h 2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h2
  change (0 * a 0 + (0 * a 1 + (0 * a 2 + ((rho ^ 2) * a 3 + ((rho ^ 2) * a 4 + (0 * a 5 + ((rho ^ 3) * a 6 + 0))))))) = 0 at h2
  have h4 := h 4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h4
  change (1 * a 0 + (0 * a 1 + (0 * a 2 + (0 * a 3 + (((-1) * rho * ((-1) + (lam * rho))) * a 4 + (0 * a 5 + (((-1) * (rho ^ 2) * ((-1) + (lam * rho))) * a 6 + 0))))))) = 0 at h4
  have h5 := h 5
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h5
  change ((-1) * a 0 + (0 * a 1 + (0 * a 2 + (rho * a 3 + (0 * a 4 + (0 * a 5 + (((-1) * (rho ^ 2) * ((-1) + lam)) * a 6 + 0))))))) = 0 at h5
  have h10 := h 10
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h10
  change (0 * a 0 + ((rho ^ 2) * a 1 + (0 * a 2 + (0 * a 3 + (0 * a 4 + (0 * a 5 + (0 * a 6 + 0))))))) = 0 at h10
  have h26 := h 26
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h26
  change (0 * a 0 + (0 * a 1 + (rho * a 2 + (0 * a 3 + (0 * a 4 + (0 * a 5 + (((-1) * (rho ^ 2)) * a 6 + 0))))))) = 0 at h26
  have h27 := h 27
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h27
  change (0 * a 0 + (0 * a 1 + (((-1) * rho) * a 2 + (((-1) * rho) * a 3 + (((-1) * rho) * a 4 + (0 * a 5 + (((-1) * (rho ^ 2)) * a 6 + 0))))))) = 0 at h27
  have p5 : rho * a 5 = 0 := by
    linear_combination 1 * h0
  have z5 : a 5 = 0 := (mul_eq_zero.mp p5).resolve_left (by simp [hr, hl])
  have p3 : (lam * (rho ^ 3)) * a 3 = 0 := by
    linear_combination (lam * ((-1) + rho)) * h2 + rho * h4 + rho * h5 + ((-1) * rho * ((-1) + lam)) * h26 + ((-1) * rho * ((-1) + lam)) * h27
  have z3 : a 3 = 0 := (mul_eq_zero.mp p3).resolve_left (by simp [hr, hl])
  have p0 : (lam * (rho ^ 2)) * a 0 = 0 := by
    linear_combination (lam * ((-1) + (lam * rho))) * h2 + rho * h4 + ((-1) * rho * ((-1) + (lam * rho))) * h5 + (rho * ((-1) + lam) * ((-1) + (lam * rho))) * h26 + (rho * ((-1) + lam) * ((-1) + (lam * rho))) * h27
  have z0 : a 0 = 0 := (mul_eq_zero.mp p0).resolve_left (by simp [hr, hl])
  have p4 : (lam * (rho ^ 3)) * a 4 = 0 := by
    linear_combination (lam * (1 + rho)) * h2 + ((-1) * rho) * h4 + ((-1) * rho) * h5 + (rho * ((-1) + lam + (lam * rho))) * h26 + (rho * ((-1) + lam + (lam * rho))) * h27
  have z4 : a 4 = 0 := (mul_eq_zero.mp p4).resolve_left (by simp [hr, hl])
  have p1 : (rho ^ 2) * a 1 = 0 := by
    linear_combination 1 * h10
  have z1 : a 1 = 0 := (mul_eq_zero.mp p1).resolve_left (by simp [hr, hl])
  have p2 : (rho ^ 2) * a 2 = 0 := by
    linear_combination (-1) * h2 + ((-1) * rho) * h27
  have z2 : a 2 = 0 := (mul_eq_zero.mp p2).resolve_left (by simp [hr, hl])
  have p6 : (rho ^ 3) * a 6 = 0 := by
    linear_combination (-1) * h2 + ((-1) * rho) * h26 + ((-1) * rho) * h27
  have z6 : a 6 = 0 := (mul_eq_zero.mp p6).resolve_left (by simp [hr, hl])
  funext j
  fin_cases j <;> assumption

/-- Saved `76 × 2` coefficient matrix in `eigen_0_5.json`. -/
def eigen0_5 (rho lam : K) : Matrix (Fin 76) (Fin 2) K :=
  ![![rho, 0],
    ![((-1) * rho), 0],
    ![0, (rho ^ 3)],
    ![0, (rho ^ 2)],
    ![0, (rho ^ 2)],
    ![(1 + ((-1) * lam * (rho ^ 2))), 0],
    ![(-1), 0],
    ![0, ((-1) * lam * (rho ^ 3))],
    ![0, ((-1) * rho * ((-1) + (lam * rho)))],
    ![(lam * rho * ((-1) + rho)), 0],
    ![(lam * rho), 0],
    ![0, ((-1) * lam * (rho ^ 2))],
    ![0, ((-1) * lam * rho)],
    ![0, (rho ^ 2)],
    ![0, rho],
    ![0, rho],
    ![((-1) * lam * rho), 0],
    ![0, ((-1) * lam * (rho ^ 2))],
    ![0, (1 + ((-1) * lam * rho))],
    ![(lam * ((-1) + rho)), 0],
    ![lam, 0],
    ![0, ((-1) * lam * rho)],
    ![0, ((-1) * lam)],
    ![0, ((-1) * (rho ^ 3))],
    ![0, ((-1) * (rho ^ 2))],
    ![0, ((-1) * (rho ^ 2))],
    ![0, ((-1) * rho)],
    ![0, ((-1) * (rho ^ 2))],
    ![0, ((-1) * rho)],
    ![0, ((-1) * rho)],
    ![0, (lam * (rho ^ 3))],
    ![0, ((-1) + (lam * (rho ^ 2)))],
    ![0, (lam * (rho ^ 2))],
    ![0, (lam * rho)],
    ![0, (lam * (rho ^ 2))],
    ![0, (lam * rho)],
    ![0, (lam * rho)],
    ![0, lam],
    ![rho, 0],
    ![((-1) * rho), 0],
    ![0, (rho ^ 3)],
    ![0, (rho ^ 2)],
    ![0, (rho ^ 2)],
    ![(1 + ((-1) * lam * (rho ^ 2))), 0],
    ![(-1), 0],
    ![0, ((-1) * lam * (rho ^ 3))],
    ![0, ((-1) * rho * ((-1) + (lam * rho)))],
    ![(lam * rho * ((-1) + rho)), 0],
    ![(lam * rho), 0],
    ![0, ((-1) * lam * (rho ^ 2))],
    ![0, ((-1) * lam * rho)],
    ![0, (rho ^ 2)],
    ![0, rho],
    ![0, rho],
    ![((-1) * lam * rho), 0],
    ![0, ((-1) * lam * (rho ^ 2))],
    ![0, (1 + ((-1) * lam * rho))],
    ![(lam * ((-1) + rho)), 0],
    ![lam, 0],
    ![0, ((-1) * lam * rho)],
    ![0, ((-1) * lam)],
    ![0, ((-1) * (rho ^ 3))],
    ![0, ((-1) * (rho ^ 2))],
    ![0, ((-1) * (rho ^ 2))],
    ![0, ((-1) * rho)],
    ![0, ((-1) * (rho ^ 2))],
    ![0, ((-1) * rho)],
    ![0, ((-1) * rho)],
    ![0, (lam * (rho ^ 3))],
    ![0, ((-1) + (lam * (rho ^ 2)))],
    ![0, (lam * (rho ^ 2))],
    ![0, (lam * rho)],
    ![0, (lam * (rho ^ 2))],
    ![0, (lam * rho)],
    ![0, (lam * rho)],
    ![0, lam]]

theorem eigen0_5_zero [CharZero K] {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    (a : Fin 2 → K) (h : LinKernel (eigen0_5 rho lam) a) : a = 0 := by
  have h0 := h 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h0
  change (rho * a 0 + (0 * a 1 + 0)) = 0 at h0
  have h2 := h 2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h2
  change (0 * a 0 + ((rho ^ 3) * a 1 + 0)) = 0 at h2
  have p0 : rho * a 0 = 0 := by
    linear_combination 1 * h0
  have z0 : a 0 = 0 := (mul_eq_zero.mp p0).resolve_left (by simp [hr, hl])
  have p1 : (rho ^ 3) * a 1 = 0 := by
    linear_combination 1 * h2
  have z1 : a 1 = 0 := (mul_eq_zero.mp p1).resolve_left (by simp [hr, hl])
  funext j
  fin_cases j <;> assumption

#print axioms eigen0_1_zero
#print axioms eigen0_2_zero_of_free_zero
#print axioms eigen0_3_zero
#print axioms eigen0_4_zero
#print axioms eigen0_5_zero
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
