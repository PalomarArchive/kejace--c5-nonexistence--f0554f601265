/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreMat

/-!
# Image annihilators, exact translation spaces, and L3 private minors
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open Matrix MvPolynomial
variable {K : Type*} [Field K]

/-- The image equation as a linear functional. -/
def ell1Lin (rho : K) : (Fin 15 → K) →ₗ[K] K where
  toFun := ell1 rho
  map_add' := by intros; simp [ell1]; ring
  map_smul' := by intros; simp [ell1]; ring

theorem range_1 {rho : K} (hr : rho ≠ 0) :
    LinearMap.range (Matrix.mulVecLin (J rho 1)) = LinearMap.ker (ell1Lin rho) := by
  ext y
  exact mem_range_1 hr y

theorem rank_1 {rho : K} (hr : rho ≠ 0) : (J rho 1).rank = 14 := by
  have hn : ell1Lin rho ≠ 0 := by
    intro hz
    have hh := LinearMap.congr_fun hz (Pi.single 11 1)
    norm_num [ell1Lin, ell1, Pi.single_apply] at hh
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [Matrix.rank, range_1 hr]
  simp only [Module.finrank_pi, Fintype.card_fin] at hd
  omega

/-- A covector annihilating the image is a multiple of the displayed image equation. -/
theorem ann_1 (rho : K) (U : Fin 15 → K)
    (h : ∀ x, ∑ r, U r * (J rho 1 *ᵥ x) r = 0) :
    ∀ y, ∑ r, U r * y r = U 11 * ell1 rho y := by
  have h0 := h (pre1 rho (Pi.single 0 1))
  rw [act_1] at h0
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h0
  have h1 := h (pre1 rho (Pi.single 1 1))
  rw [act_1] at h1
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h1
  have h2 := h (pre1 rho (Pi.single 2 1))
  rw [act_1] at h2
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h2
  have h3 := h (pre1 rho (Pi.single 3 1))
  rw [act_1] at h3
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h3
  have h4 := h (pre1 rho (Pi.single 4 1))
  rw [act_1] at h4
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h4
  have h5 := h (pre1 rho (Pi.single 5 1))
  rw [act_1] at h5
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h5
  have h6 := h (pre1 rho (Pi.single 6 1))
  rw [act_1] at h6
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h6
  have h7 := h (pre1 rho (Pi.single 7 1))
  rw [act_1] at h7
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h7
  have h8 := h (pre1 rho (Pi.single 8 1))
  rw [act_1] at h8
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h8
  have h9 := h (pre1 rho (Pi.single 9 1))
  rw [act_1] at h9
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h9
  have h10 := h (pre1 rho (Pi.single 10 1))
  rw [act_1] at h10
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h10
  have h12 := h (pre1 rho (Pi.single 12 1))
  rw [act_1] at h12
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h12
  have h13 := h (pre1 rho (Pi.single 13 1))
  rw [act_1] at h13
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h13
  have h14 := h (pre1 rho (Pi.single 14 1))
  rw [act_1] at h14
  simp [pre1, Pi.single_apply, Fin.sum_univ_succ] at h14
  intro y
  simp only [Fin.sum_univ_succ, ell1]
  change (U 0 * y 0 + (U 1 * y 1 + (U 2 * y 2 + (U 3 * y 3 + (U 4 * y 4 + (U 5 * y 5 + (U 6 * y 6 + (U 7 * y 7 + (U 8 * y 8 + (U 9 * y 9 + (U 10 * y 10 + (U 11 * y 11 + (U 12 * y 12 + (U 13 * y 13 + (U 14 * y 14 + 0))))))))))))))) = U 11 * (y 11 - rho * y 9 - y 10)
  linear_combination y 0 * h0 + y 1 * h1 + y 2 * h2 + y 3 * h3 + y 4 * h4 + y 5 * h5 + y 6 * h6 + y 7 * h7 + y 8 * h8 + y 9 * h9 + y 10 * h10 + y 12 * h12 + y 13 * h13 + y 14 * h14

/-- The image equation as a linear functional. -/
def ell3Lin (rho : K) : (Fin 15 → K) →ₗ[K] K where
  toFun := ell3 rho
  map_add' := by intros; simp [ell3]; ring
  map_smul' := by intros; simp [ell3]; ring

theorem range_3 {rho : K} (hr : rho ≠ 0) :
    LinearMap.range (Matrix.mulVecLin (J rho 3)) = LinearMap.ker (ell3Lin rho) := by
  ext y
  exact mem_range_3 hr y

theorem rank_3 {rho : K} (hr : rho ≠ 0) : (J rho 3).rank = 14 := by
  have hn : ell3Lin rho ≠ 0 := by
    intro hz
    have hh := LinearMap.congr_fun hz (Pi.single 14 1)
    norm_num [ell3Lin, ell3, Pi.single_apply] at hh
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hn
  rw [Matrix.rank, range_3 hr]
  simp only [Module.finrank_pi, Fintype.card_fin] at hd
  omega

/-- A covector annihilating the image is a multiple of the displayed image equation. -/
theorem ann_3 (rho : K) (hr : rho ≠ 0) (U : Fin 15 → K)
    (h : ∀ x, ∑ r, U r * (J rho 3 *ᵥ x) r = 0) :
    ∀ y, ∑ r, U r * y r = U 14 * ell3 rho y := by
  have h0 := h (pre3 rho (Pi.single 0 1))
  rw [act_3] at h0
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h0
  have h1 := h (pre3 rho (Pi.single 1 1))
  rw [act_3] at h1
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h1
  have h2 := h (pre3 rho (Pi.single 2 1))
  rw [act_3] at h2
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h2
  have h3 := h (pre3 rho (Pi.single 3 1))
  rw [act_3] at h3
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h3
  have h4 := h (pre3 rho (Pi.single 4 1))
  rw [act_3] at h4
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h4
  have h5 := h (pre3 rho (Pi.single 5 1))
  rw [act_3] at h5
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h5
  have h6 := h (pre3 rho (Pi.single 6 1))
  rw [act_3] at h6
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h6
  have h7 := h (pre3 rho (Pi.single 7 1))
  rw [act_3] at h7
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h7
  have h8 := h (pre3 rho (Pi.single 8 1))
  rw [act_3] at h8
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h8
  have h9 := h (pre3 rho (Pi.single 9 1))
  rw [act_3] at h9
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h9
  have h10 := h (pre3 rho (Pi.single 10 1))
  rw [act_3] at h10
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h10
  have h11 := h (pre3 rho (Pi.single 11 1))
  rw [act_3] at h11
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h11
  have h12 := h (pre3 rho (Pi.single 12 1))
  rw [act_3] at h12
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h12
  have h13 := h (pre3 rho (Pi.single 13 1))
  rw [act_3] at h13
  simp [pre3, hr, Pi.single_apply, Fin.sum_univ_succ] at h13
  intro y
  simp only [Fin.sum_univ_succ, ell3]
  change (U 0 * y 0 + (U 1 * y 1 + (U 2 * y 2 + (U 3 * y 3 + (U 4 * y 4 + (U 5 * y 5 + (U 6 * y 6 + (U 7 * y 7 + (U 8 * y 8 + (U 9 * y 9 + (U 10 * y 10 + (U 11 * y 11 + (U 12 * y 12 + (U 13 * y 13 + (U 14 * y 14 + 0))))))))))))))) = U 14 * (y 14 - rho * y 5 - y 6)
  linear_combination y 0 * h0 + y 1 * h1 + y 2 * h2 + y 3 * h3 + y 4 * h4 + y 5 * h5 + y 6 * h6 + y 7 * h7 + y 8 * h8 + y 9 * h9 + y 10 * h10 + y 11 * h11 + y 12 * h12 + y 13 * h13

/-- The six coordinate covectors in the left closure annihilator. -/
def W012 : Finset (Fin 15) := {7,6,5,12,13,14}
/-- The six coordinate covectors in the right closure annihilator. -/
def W234 : Finset (Fin 15) := {10,9,7,11,12,13}

/-- The common zero space of a set of coordinate covectors. -/
def coordinateKernel (W : Finset (Fin 15)) : Submodule K (Fin 15 → K) where
  carrier := {y | ∀ r ∈ W, y r = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy r hr; simp [hx r hr, hy r hr]
  smul_mem' := by intro a y hy r hr; simp [hy r hr]

/-- Closure under all source-to-target transfers among a specified set of faces. -/
def TransferClosed (rho : K) (S : Finset (Fin 5)) (T : Submodule K (Fin 15 → K)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ x, J rho j *ᵥ x ∈ T → J rho i *ᵥ x ∈ T

/-- One-step closure witness; all pivots are Laurent units. -/
def closurePre012_0 (rho : K) (y : Fin 15 → K) : Fin 25 → K :=
  ![0, 0, y 0, 0, 0, 0, 0, 0, 0, y 2, 0, 0, y 3, y 4, 0, 0, 0, 0, 0, 0, 0, y 8, y 9, (y 11 + ((-1) * rho * y 9)), y 10]
theorem closurePre012_0_ker {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K) :
    J rho 0 *ᵥ closurePre012_0 rho y = 0 := by
  rw [act_0]
  funext r
  fin_cases r <;> simp [closurePre012_0] <;> field_simp [hr] <;> ring

/-- One-step closure witness; all pivots are Laurent units. -/
def closurePre012_1 (rho : K) (y : Fin 15 → K) : Fin 25 → K :=
  ![0, 0, 0, 0, 0, 0, y 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem closurePre012_1_ker {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K) :
    J rho 1 *ᵥ closurePre012_1 rho y = 0 := by
  rw [act_1]
  funext r
  fin_cases r <;> simp [closurePre012_1] <;> field_simp [hr] <;> ring

theorem closurePre012_image {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K)
    (hy : y ∈ coordinateKernel (W012 : Finset (Fin 15))) :
    J rho 2 *ᵥ closurePre012_0 rho y +
      J rho 2 *ᵥ closurePre012_1 rho y = y := by
  have h7 := hy 7 (by decide)
  have h6 := hy 6 (by decide)
  have h5 := hy 5 (by decide)
  have h12 := hy 12 (by decide)
  have h13 := hy 13 (by decide)
  have h14 := hy 14 (by decide)
  rw [act_2, act_2]
  funext r
  fin_cases r <;> simp [closurePre012_0, closurePre012_1, h7, h6, h5, h12, h13, h14] <;> field_simp [hr] <;> ring

theorem W012_0_to_2 {rho : K} (hr : rho ≠ 0) (x : Fin 25 → K)
    (hx : J rho 0 *ᵥ x ∈ coordinateKernel (W012 : Finset (Fin 15))) :
    J rho 2 *ᵥ x ∈ coordinateKernel (W012 : Finset (Fin 15)) := by
  have h7 := hx 7 (by decide)
  rw [act_0] at h7
  change 1 * x 17 = 0 at h7
  have h6 := hx 6 (by decide)
  rw [act_0] at h6
  change 1 * x 16 = 0 at h6
  have h5 := hx 5 (by decide)
  rw [act_0] at h5
  change 1 * x 15 = 0 at h5
  have h12 := hx 12 (by decide)
  rw [act_0] at h12
  change rho * x 17 + 1 * x 20 = 0 at h12
  have h13 := hx 13 (by decide)
  rw [act_0] at h13
  change rho * x 17 + 1 * x 19 = 0 at h13
  have h14 := hx 14 (by decide)
  rw [act_0] at h14
  change rho * x 16 + 1 * x 18 = 0 at h14
  intro r hrW
  have casesW : r = 7 ∨ r = 6 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by simpa [W012] using hrW
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [act_2]
    change 1 * x 19 = 0
    linear_combination ((-1) * rho) * h7 + 1 * h13
  · rw [act_2]
    change 1 * x 18 = 0
    linear_combination ((-1) * rho) * h6 + 1 * h14
  · rw [act_2]
    change 1 * x 15 = 0
    linear_combination 1 * h5
  · rw [act_2]
    change rho * x 19 + 1 * x 20 = 0
    linear_combination ((-1) * rho * (1 + rho)) * h7 + 1 * h12 + rho * h13
  · rw [act_2]
    change rho * x 17 + 1 * x 19 = 0
    linear_combination 1 * h13
  · rw [act_2]
    change rho * x 16 + 1 * x 18 = 0
    linear_combination 1 * h14

theorem W012_2_to_0 {rho : K} (hr : rho ≠ 0) (x : Fin 25 → K)
    (hx : J rho 2 *ᵥ x ∈ coordinateKernel (W012 : Finset (Fin 15))) :
    J rho 0 *ᵥ x ∈ coordinateKernel (W012 : Finset (Fin 15)) := by
  have h7 := hx 7 (by decide)
  rw [act_2] at h7
  change 1 * x 19 = 0 at h7
  have h6 := hx 6 (by decide)
  rw [act_2] at h6
  change 1 * x 18 = 0 at h6
  have h5 := hx 5 (by decide)
  rw [act_2] at h5
  change 1 * x 15 = 0 at h5
  have h12 := hx 12 (by decide)
  rw [act_2] at h12
  change rho * x 19 + 1 * x 20 = 0 at h12
  have h13 := hx 13 (by decide)
  rw [act_2] at h13
  change rho * x 17 + 1 * x 19 = 0 at h13
  have h14 := hx 14 (by decide)
  rw [act_2] at h14
  change rho * x 16 + 1 * x 18 = 0 at h14
  intro r hrW
  have casesW : r = 7 ∨ r = 6 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by simpa [W012] using hrW
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [act_0]
    change 1 * x 17 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination (-1) * h7 + 1 * h13)).resolve_left (by simp [hr])
  · rw [act_0]
    change 1 * x 16 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination (-1) * h6 + 1 * h14)).resolve_left (by simp [hr])
  · rw [act_0]
    change 1 * x 15 = 0
    linear_combination 1 * h5
  · rw [act_0]
    change rho * x 17 + 1 * x 20 = 0
    linear_combination ((-1) + ((-1) * rho)) * h7 + 1 * h12 + 1 * h13
  · rw [act_0]
    change rho * x 17 + 1 * x 19 = 0
    linear_combination 1 * h13
  · rw [act_0]
    change rho * x 16 + 1 * x 18 = 0
    linear_combination 1 * h14

theorem W012_1_to_2 {rho : K} (hr : rho ≠ 0) (x : Fin 25 → K)
    (hx : J rho 1 *ᵥ x ∈ coordinateKernel (W012 : Finset (Fin 15))) :
    J rho 2 *ᵥ x ∈ coordinateKernel (W012 : Finset (Fin 15)) := by
  have h7 := hx 7 (by decide)
  rw [act_1] at h7
  change 1 * x 17 = 0 at h7
  have h6 := hx 6 (by decide)
  rw [act_1] at h6
  change 1 * x 16 = 0 at h6
  have h5 := hx 5 (by decide)
  rw [act_1] at h5
  change 1 * x 15 = 0 at h5
  have h12 := hx 12 (by decide)
  rw [act_1] at h12
  change rho * x 17 + 1 * x 20 = 0 at h12
  have h13 := hx 13 (by decide)
  rw [act_1] at h13
  change rho * x 17 + 1 * x 19 = 0 at h13
  have h14 := hx 14 (by decide)
  rw [act_1] at h14
  change rho * x 16 + 1 * x 18 = 0 at h14
  intro r hrW
  have casesW : r = 7 ∨ r = 6 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by simpa [W012] using hrW
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [act_2]
    change 1 * x 19 = 0
    linear_combination ((-1) * rho) * h7 + 1 * h13
  · rw [act_2]
    change 1 * x 18 = 0
    linear_combination ((-1) * rho) * h6 + 1 * h14
  · rw [act_2]
    change 1 * x 15 = 0
    linear_combination 1 * h5
  · rw [act_2]
    change rho * x 19 + 1 * x 20 = 0
    linear_combination ((-1) * rho * (1 + rho)) * h7 + 1 * h12 + rho * h13
  · rw [act_2]
    change rho * x 17 + 1 * x 19 = 0
    linear_combination 1 * h13
  · rw [act_2]
    change rho * x 16 + 1 * x 18 = 0
    linear_combination 1 * h14

theorem W012_2_to_1 {rho : K} (hr : rho ≠ 0) (x : Fin 25 → K)
    (hx : J rho 2 *ᵥ x ∈ coordinateKernel (W012 : Finset (Fin 15))) :
    J rho 1 *ᵥ x ∈ coordinateKernel (W012 : Finset (Fin 15)) := by
  have h7 := hx 7 (by decide)
  rw [act_2] at h7
  change 1 * x 19 = 0 at h7
  have h6 := hx 6 (by decide)
  rw [act_2] at h6
  change 1 * x 18 = 0 at h6
  have h5 := hx 5 (by decide)
  rw [act_2] at h5
  change 1 * x 15 = 0 at h5
  have h12 := hx 12 (by decide)
  rw [act_2] at h12
  change rho * x 19 + 1 * x 20 = 0 at h12
  have h13 := hx 13 (by decide)
  rw [act_2] at h13
  change rho * x 17 + 1 * x 19 = 0 at h13
  have h14 := hx 14 (by decide)
  rw [act_2] at h14
  change rho * x 16 + 1 * x 18 = 0 at h14
  intro r hrW
  have casesW : r = 7 ∨ r = 6 ∨ r = 5 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by simpa [W012] using hrW
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [act_1]
    change 1 * x 17 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination (-1) * h7 + 1 * h13)).resolve_left (by simp [hr])
  · rw [act_1]
    change 1 * x 16 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination (-1) * h6 + 1 * h14)).resolve_left (by simp [hr])
  · rw [act_1]
    change 1 * x 15 = 0
    linear_combination 1 * h5
  · rw [act_1]
    change rho * x 17 + 1 * x 20 = 0
    linear_combination ((-1) + ((-1) * rho)) * h7 + 1 * h12 + 1 * h13
  · rw [act_1]
    change rho * x 17 + 1 * x 19 = 0
    linear_combination 1 * h13
  · rw [act_1]
    change rho * x 16 + 1 * x 18 = 0
    linear_combination 1 * h14

/-- This explicit nine-axis space is transfer-closed for the three indicated faces. -/
theorem closed012 {rho : K} (hr : rho ≠ 0) :
    TransferClosed rho ({0,1,2} : Finset (Fin 5))
      (coordinateKernel (W012 : Finset (Fin 15))) := by
  intro i hi j hj x hx
  have hmid : J rho 2 *ᵥ x ∈ coordinateKernel (W012 : Finset (Fin 15)) := by
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using hj
    rcases hcases with rfl | rfl | rfl
    · exact W012_0_to_2 hr x hx
    · exact W012_1_to_2 hr x hx
    · exact hx
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by simpa using hi
  rcases hcases with rfl | rfl | rfl
  · exact W012_2_to_0 hr x hmid
  · exact W012_2_to_1 hr x hmid
  · exact hmid

/-- Minimality: every transfer-closed submodule contains this nine-axis space. -/
theorem minimal012 {rho : K} (hr : rho ≠ 0) (T : Submodule K (Fin 15 → K))
    (hT : TransferClosed rho ({0,1,2} : Finset (Fin 5)) T) :
    coordinateKernel (W012 : Finset (Fin 15)) ≤ T := by
  intro y hy
  rw [← closurePre012_image hr y hy]
  apply T.add_mem
  · apply hT 2 (by decide) 0 (by decide)
    rw [closurePre012_0_ker hr y]
    exact T.zero_mem
  · apply hT 2 (by decide) 1 (by decide)
    rw [closurePre012_1_ker hr y]
    exact T.zero_mem
/-- One-step closure witness; all pivots are Laurent units. -/
def closurePre234_3 (rho : K) (y : Fin 15 → K) : Fin 25 → K :=
  ![0, 0, y 0, 0, 0, 0, y 1, 0, 0, y 2, 0, 0, 0, y 4, 0, y 5, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem closurePre234_3_ker {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K) :
    J rho 3 *ᵥ closurePre234_3 rho y = 0 := by
  rw [act_3]
  funext r
  fin_cases r <;> simp [closurePre234_3] <;> field_simp [hr] <;> ring

/-- One-step closure witness; all pivots are Laurent units. -/
def closurePre234_4 (rho : K) (y : Fin 15 → K) : Fin 25 → K :=
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, y 3, 0, 0, 0, ((-1) * (rho ^ 1)⁻¹ * (y 6 + ((-1) * y 14))), 0, y 6, 0, 0, y 8, 0, 0, 0]
theorem closurePre234_4_ker {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K) :
    J rho 4 *ᵥ closurePre234_4 rho y = 0 := by
  rw [act_4]
  funext r
  fin_cases r <;> simp [closurePre234_4] <;> field_simp [hr] <;> ring

theorem closurePre234_image {rho : K} (hr : rho ≠ 0) (y : Fin 15 → K)
    (hy : y ∈ coordinateKernel (W234 : Finset (Fin 15))) :
    J rho 2 *ᵥ closurePre234_3 rho y +
      J rho 2 *ᵥ closurePre234_4 rho y = y := by
  have h10 := hy 10 (by decide)
  have h9 := hy 9 (by decide)
  have h7 := hy 7 (by decide)
  have h11 := hy 11 (by decide)
  have h12 := hy 12 (by decide)
  have h13 := hy 13 (by decide)
  rw [act_2, act_2]
  funext r
  fin_cases r <;> simp [closurePre234_3, closurePre234_4, h10, h9, h7, h11, h12, h13] <;> field_simp [hr] <;> ring

theorem W234_3_to_2 {rho : K} (hr : rho ≠ 0) (x : Fin 25 → K)
    (hx : J rho 3 *ᵥ x ∈ coordinateKernel (W234 : Finset (Fin 15))) :
    J rho 2 *ᵥ x ∈ coordinateKernel (W234 : Finset (Fin 15)) := by
  have h10 := hx 10 (by decide)
  rw [act_3] at h10
  change 1 * x 24 = 0 at h10
  have h9 := hx 9 (by decide)
  rw [act_3] at h9
  change 1 * x 23 = 0 at h9
  have h7 := hx 7 (by decide)
  rw [act_3] at h7
  change 1 * x 20 = 0 at h7
  have h11 := hx 11 (by decide)
  rw [act_3] at h11
  change rho * x 22 + 1 * x 23 = 0 at h11
  have h12 := hx 12 (by decide)
  rw [act_3] at h12
  change rho * x 19 + 1 * x 20 = 0 at h12
  have h13 := hx 13 (by decide)
  rw [act_3] at h13
  change rho * x 17 + 1 * x 20 = 0 at h13
  intro r hrW
  have casesW : r = 10 ∨ r = 9 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by simpa [W234] using hrW
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [act_2]
    change 1 * x 24 = 0
    linear_combination 1 * h10
  · rw [act_2]
    change 1 * x 22 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination (-1) * h9 + 1 * h11)).resolve_left (by simp [hr])
  · rw [act_2]
    change 1 * x 19 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination (-1) * h7 + 1 * h12)).resolve_left (by simp [hr])
  · rw [act_2]
    change rho * x 22 + 1 * x 23 = 0
    linear_combination 1 * h11
  · rw [act_2]
    change rho * x 19 + 1 * x 20 = 0
    linear_combination 1 * h12
  · rw [act_2]
    change rho * x 17 + 1 * x 19 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination ((-1) + ((-1) * rho)) * h7 + 1 * h12 + rho * h13)).resolve_left (by simp [hr])

theorem W234_2_to_3 {rho : K} (hr : rho ≠ 0) (x : Fin 25 → K)
    (hx : J rho 2 *ᵥ x ∈ coordinateKernel (W234 : Finset (Fin 15))) :
    J rho 3 *ᵥ x ∈ coordinateKernel (W234 : Finset (Fin 15)) := by
  have h10 := hx 10 (by decide)
  rw [act_2] at h10
  change 1 * x 24 = 0 at h10
  have h9 := hx 9 (by decide)
  rw [act_2] at h9
  change 1 * x 22 = 0 at h9
  have h7 := hx 7 (by decide)
  rw [act_2] at h7
  change 1 * x 19 = 0 at h7
  have h11 := hx 11 (by decide)
  rw [act_2] at h11
  change rho * x 22 + 1 * x 23 = 0 at h11
  have h12 := hx 12 (by decide)
  rw [act_2] at h12
  change rho * x 19 + 1 * x 20 = 0 at h12
  have h13 := hx 13 (by decide)
  rw [act_2] at h13
  change rho * x 17 + 1 * x 19 = 0 at h13
  intro r hrW
  have casesW : r = 10 ∨ r = 9 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by simpa [W234] using hrW
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [act_3]
    change 1 * x 24 = 0
    linear_combination 1 * h10
  · rw [act_3]
    change 1 * x 23 = 0
    linear_combination ((-1) * rho) * h9 + 1 * h11
  · rw [act_3]
    change 1 * x 20 = 0
    linear_combination ((-1) * rho) * h7 + 1 * h12
  · rw [act_3]
    change rho * x 22 + 1 * x 23 = 0
    linear_combination 1 * h11
  · rw [act_3]
    change rho * x 19 + 1 * x 20 = 0
    linear_combination 1 * h12
  · rw [act_3]
    change rho * x 17 + 1 * x 20 = 0
    linear_combination ((-1) + ((-1) * rho)) * h7 + 1 * h12 + 1 * h13

theorem W234_4_to_2 {rho : K} (hr : rho ≠ 0) (x : Fin 25 → K)
    (hx : J rho 4 *ᵥ x ∈ coordinateKernel (W234 : Finset (Fin 15))) :
    J rho 2 *ᵥ x ∈ coordinateKernel (W234 : Finset (Fin 15)) := by
  have h10 := hx 10 (by decide)
  rw [act_4] at h10
  change 1 * x 24 = 0 at h10
  have h9 := hx 9 (by decide)
  rw [act_4] at h9
  change 1 * x 23 = 0 at h9
  have h7 := hx 7 (by decide)
  rw [act_4] at h7
  change 1 * x 20 = 0 at h7
  have h11 := hx 11 (by decide)
  rw [act_4] at h11
  change rho * x 22 + 1 * x 23 = 0 at h11
  have h12 := hx 12 (by decide)
  rw [act_4] at h12
  change rho * x 19 + 1 * x 20 = 0 at h12
  have h13 := hx 13 (by decide)
  rw [act_4] at h13
  change rho * x 17 + 1 * x 20 = 0 at h13
  intro r hrW
  have casesW : r = 10 ∨ r = 9 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by simpa [W234] using hrW
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [act_2]
    change 1 * x 24 = 0
    linear_combination 1 * h10
  · rw [act_2]
    change 1 * x 22 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination (-1) * h9 + 1 * h11)).resolve_left (by simp [hr])
  · rw [act_2]
    change 1 * x 19 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination (-1) * h7 + 1 * h12)).resolve_left (by simp [hr])
  · rw [act_2]
    change rho * x 22 + 1 * x 23 = 0
    linear_combination 1 * h11
  · rw [act_2]
    change rho * x 19 + 1 * x 20 = 0
    linear_combination 1 * h12
  · rw [act_2]
    change rho * x 17 + 1 * x 19 = 0
    apply (mul_eq_zero.mp (show rho * _ = 0 by
      linear_combination ((-1) + ((-1) * rho)) * h7 + 1 * h12 + rho * h13)).resolve_left (by simp [hr])

theorem W234_2_to_4 {rho : K} (hr : rho ≠ 0) (x : Fin 25 → K)
    (hx : J rho 2 *ᵥ x ∈ coordinateKernel (W234 : Finset (Fin 15))) :
    J rho 4 *ᵥ x ∈ coordinateKernel (W234 : Finset (Fin 15)) := by
  have h10 := hx 10 (by decide)
  rw [act_2] at h10
  change 1 * x 24 = 0 at h10
  have h9 := hx 9 (by decide)
  rw [act_2] at h9
  change 1 * x 22 = 0 at h9
  have h7 := hx 7 (by decide)
  rw [act_2] at h7
  change 1 * x 19 = 0 at h7
  have h11 := hx 11 (by decide)
  rw [act_2] at h11
  change rho * x 22 + 1 * x 23 = 0 at h11
  have h12 := hx 12 (by decide)
  rw [act_2] at h12
  change rho * x 19 + 1 * x 20 = 0 at h12
  have h13 := hx 13 (by decide)
  rw [act_2] at h13
  change rho * x 17 + 1 * x 19 = 0 at h13
  intro r hrW
  have casesW : r = 10 ∨ r = 9 ∨ r = 7 ∨ r = 11 ∨ r = 12 ∨ r = 13 := by simpa [W234] using hrW
  rcases casesW with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [act_4]
    change 1 * x 24 = 0
    linear_combination 1 * h10
  · rw [act_4]
    change 1 * x 23 = 0
    linear_combination ((-1) * rho) * h9 + 1 * h11
  · rw [act_4]
    change 1 * x 20 = 0
    linear_combination ((-1) * rho) * h7 + 1 * h12
  · rw [act_4]
    change rho * x 22 + 1 * x 23 = 0
    linear_combination 1 * h11
  · rw [act_4]
    change rho * x 19 + 1 * x 20 = 0
    linear_combination 1 * h12
  · rw [act_4]
    change rho * x 17 + 1 * x 20 = 0
    linear_combination ((-1) + ((-1) * rho)) * h7 + 1 * h12 + 1 * h13

/-- This explicit nine-axis space is transfer-closed for the three indicated faces. -/
theorem closed234 {rho : K} (hr : rho ≠ 0) :
    TransferClosed rho ({2,3,4} : Finset (Fin 5))
      (coordinateKernel (W234 : Finset (Fin 15))) := by
  intro i hi j hj x hx
  have hmid : J rho 2 *ᵥ x ∈ coordinateKernel (W234 : Finset (Fin 15)) := by
    have hcases : j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
    rcases hcases with rfl | rfl | rfl
    · exact hx
    · exact W234_3_to_2 hr x hx
    · exact W234_4_to_2 hr x hx
  have hcases : i = 2 ∨ i = 3 ∨ i = 4 := by simpa using hi
  rcases hcases with rfl | rfl | rfl
  · exact hmid
  · exact W234_2_to_3 hr x hmid
  · exact W234_2_to_4 hr x hmid

/-- Minimality: every transfer-closed submodule contains this nine-axis space. -/
theorem minimal234 {rho : K} (hr : rho ≠ 0) (T : Submodule K (Fin 15 → K))
    (hT : TransferClosed rho ({2,3,4} : Finset (Fin 5)) T) :
    coordinateKernel (W234 : Finset (Fin 15)) ≤ T := by
  intro y hy
  rw [← closurePre234_image hr y hy]
  apply T.add_mem
  · apply hT 2 (by decide) 3 (by decide)
    rw [closurePre234_3_ker hr y]
    exact T.zero_mem
  · apply hT 2 (by decide) 4 (by decide)
    rw [closurePre234_4_ker hr y]
    exact T.zero_mem
/-- Private input orbit columns on `Delta01`, helper face 2. -/
def private01 : Matrix (Fin 25) (Fin 3) K :=
  ![![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 1],
    ![0, 1, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 0, 0]]

def lagRows01 : Fin 3 → Fin 15 := ![11,13,14]
theorem private01_matrix (rho : K) :
    (J rho 2 * private01).submatrix lagRows01 id =
      ![![1, 0, 0], ![0, rho, 0], ![0, 0, rho]] := by
  ext r c
  simp only [Matrix.submatrix_apply]
  rw [Matrix.mul_apply]
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, private01, lagRows01, J, codes, decode, Fin.sum_univ_succ]

theorem private01_det (rho : K) :
    ((J rho 2 * private01).submatrix lagRows01 id).det = rho^2 := by
  rw [private01_matrix]
  simpa [pow_two] using (Matrix.det_fin_three
    (![![1,0,0],![0,rho,0],![0,0,rho]] : Matrix (Fin 3) (Fin 3) K))
/-- Private input orbit columns on `Delta34`, helper face 2. -/
def private34 : Matrix (Fin 25) (Fin 3) K :=
  ![![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 1],
    ![0, 0, 1],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 1, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![1, 0, 0],
    ![0, 0, 0]]

def lagRows34 : Fin 3 → Fin 15 := ![11,12,14]
theorem private34_matrix (rho : K) :
    (J rho 2 * private34).submatrix lagRows34 id =
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, rho]] := by
  ext r c
  simp only [Matrix.submatrix_apply]
  rw [Matrix.mul_apply]
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, private34, lagRows34, J, codes, decode, Fin.sum_univ_succ]

theorem private34_det (rho : K) :
    ((J rho 2 * private34).submatrix lagRows34 id).det = rho := by
  rw [private34_matrix]
  simpa using (Matrix.det_fin_three
    (![![1,0,0],![0,1,0],![0,0,rho]] : Matrix (Fin 3) (Fin 3) K))

#print axioms rank_1
#print axioms rank_3
#print axioms ann_1
#print axioms ann_3
#print axioms closed012
#print axioms minimal012
#print axioms closed234
#print axioms minimal234
#print axioms private01_det
#print axioms private34_det
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
