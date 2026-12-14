/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12OffCoreBase

/-!
# Off-Core Closure for `Sing {1,2}`: `Z` Stratum, `Z111`, `Z1157`, and `Z11103`

This module closes unconditionally:
* `false_of_sing12_Z_pt`: the 1-parameter `Z` stratum (`c = 0, a = a₃ e_w03, a₃ ≠ 0, g₁, g₂ ≠ 0`),
  using two explicit L1 rank-14 lifts (`pair = 0, 1`, face `d = 2`) and the 14-step dual closure.
* `sing12_Z111_false`: leaf `ZB1.1.1` (`O1Sing12Z111`).
* `sing12_Z1157_false`: leaf `ZB1.1.5.7` (`O1Sing12Z1157`; yields `O1Sing12Z11105` via `revDirPoly`).
* `sing12_Z11103_false`: leaf `ZB1.1.10.3` (`O1Sing12Z11103`).
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.setOption false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore

open MvPolynomial Matrix IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open UnitLinks

variable {K : Type*} [Field K]

/-- The unique annihilator line on `Z` and `Z111`: `-ρ w₀₃ + l₁ + ρ l₂`. -/
def s12ZLam (rho : K) : Fin 15 → K :=
  ![0, 0, 0, 0, 0, 0, 0, 0, (-1) * rho, 0, 0, 0, 1, rho, 0]

/-! ### Section 1: Explicit Rank-14 L1 Lifts on `Z` (`pair = 0, 1`, face `d = 2`) -/

private def s12ZLift12 (rho : K) (w : Fin 14 → K) : Fin 26 → K :=
  sparseVec [
    (2, w 0), (3, w 0),
    (6, w 1), (7, w 1),
    (8, (-rho - 1) * w 8 + w 13),
    (9, (-rho - 1) * w 7 + w 12),
    (10, w 2),
    (11, w 3), (13, w 3),
    (12, -w 4 - rho * w 5 + w 10), (14, -w 4 - rho * w 5 + w 10),
    (16, w 9),
    (17, w 8), (19, w 8),
    (18, w 7), (20, w 7),
    (21, w 7 + w 11 - w 12),
    (22, w 6),
    (23, w 5),
    (24, w 4), (25, w 4)]

private theorem s12ZLift12_delta (rho : K) (w : Fin 14 → K) :
    DeltaDirection (0 : Fin 3).succ (s12ZLift12 rho w) := by
  intro col
  fin_cases col <;>
    simp [s12ZLift12, sparseVec, deltaColumn, deltaVertex, swapVertex,
      Equiv.swap_apply_def, v5Init, v5InitIdx]

private theorem s12ZLift12_img (rho : K) (w : Fin 14 → K) (i : Fin 14) :
    (tauMat (fun _ ↦ s12Nu 0 0 0 0 0 0 0 1 0 0 1 rho) 2 *ᵥ s12ZLift12 rho w)
      ((4 : Fin 15).succAbove i) = w i := by
  rw [mulVec_eq_s03Pair_single, s12ZLift12, s03Pair_sparseVec]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    s12ColN_2_2, s12ColN_2_3, s12ColN_2_6, s12ColN_2_7, s12ColN_2_8, s12ColN_2_9,
    s12ColN_2_10, s12ColN_2_11, s12ColN_2_12, s12ColN_2_13, s12ColN_2_14,
    s12ColN_2_16, s12ColN_2_17, s12ColN_2_18, s12ColN_2_19, s12ColN_2_20,
    s12ColN_2_21, s12ColN_2_22, s12ColN_2_23, s12ColN_2_24, s12ColN_2_25]
  fin_cases i <;> simp [Fin.succAbove] <;> ring

private def s12ZLift23 (rho : K) (w : Fin 14 → K) : Fin 26 → K :=
  sparseVec [
    (3, w 0), (4, w 0),
    (7, w 1), (8, w 1),
    (9, (-rho - 1) * w 8 + w 11),
    (10, w 2), (11, w 2),
    (12, (-rho - 1) * w 6 + w 10),
    (13, w 3),
    (14, w 4), (15, w 4),
    (16, (-w 1 - w 9 + w 13) / rho), (17, (-w 1 - w 9 + w 13) / rho),
    (18, w 8 + (-w 11 + w 12) / rho),
    (19, w 9),
    (20, w 8), (21, w 8),
    (22, w 7),
    (23, w 6), (24, w 6),
    (25, w 5)]

private theorem s12ZLift23_delta (rho : K) (w : Fin 14 → K) :
    DeltaDirection (1 : Fin 3).succ (s12ZLift23 rho w) := by
  intro col
  fin_cases col <;>
    simp [s12ZLift23, sparseVec, deltaColumn, deltaVertex, swapVertex,
      Equiv.swap_apply_def, v5Init, v5InitIdx]

private theorem s12ZLift23_img {rho : K} (hr : rho ≠ 0) (w : Fin 14 → K) (i : Fin 14) :
    (tauMat (fun _ ↦ s12Nu 0 0 0 0 0 0 0 1 0 0 1 rho) 2 *ᵥ s12ZLift23 rho w)
      ((10 : Fin 15).succAbove i) = w i := by
  rw [mulVec_eq_s03Pair_single, s12ZLift23, s03Pair_sparseVec]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    s12ColN_2_3, s12ColN_2_4, s12ColN_2_7, s12ColN_2_8, s12ColN_2_9,
    s12ColN_2_10, s12ColN_2_11, s12ColN_2_12, s12ColN_2_13, s12ColN_2_14, s12ColN_2_15,
    s12ColN_2_16, s12ColN_2_17, s12ColN_2_18, s12ColN_2_19, s12ColN_2_20,
    s12ColN_2_21, s12ColN_2_22, s12ColN_2_23, s12ColN_2_24, s12ColN_2_25]
  fin_cases i <;> simp [Fin.succAbove] <;> field_simp [hr] <;> ring

/-! ### Section 2: Generated `S03Onto` and `RLDualInv` Certificates -/

private theorem s12Z_onto2 (rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 0 0 0 1 0 0 1 rho) 2 := by
  intro U hU
  have q0 := hU 3
  rw [s12ColN_2_3] at q0
  have q1 := hU 7
  rw [s12ColN_2_7] at q1
  have q2 := hU 10
  rw [s12ColN_2_10] at q2
  have q3 := hU 12
  rw [s12ColN_2_12] at q3
  have q4 := hU 13
  rw [s12ColN_2_13] at q4
  have q5 := hU 14
  rw [s12ColN_2_14] at q5
  have q6 := hU 16
  rw [s12ColN_2_16] at q6
  have q7 := hU 17
  rw [s12ColN_2_17] at q7
  have q8 := hU 18
  rw [s12ColN_2_18] at q8
  have q9 := hU 19
  rw [s12ColN_2_19] at q9
  have q10 := hU 20
  rw [s12ColN_2_20] at q10
  have q11 := hU 21
  rw [s12ColN_2_21] at q11
  have q12 := hU 22
  rw [s12ColN_2_22] at q12
  have q13 := hU 23
  rw [s12ColN_2_23] at q13
  have q14 := hU 25
  rw [s12ColN_2_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q1
  · show U 2 = 0
    linear_combination (1 : K) * q2
  · show U 3 = 0
    linear_combination (1 : K) * q4
  · show U 4 = 0
    linear_combination (1 : K) * q5
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (((-1) * rho) : K) * q3 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    exact (mul_eq_zero.mp (show rho * (U 8) = 0 by linear_combination ((-1) : K) * q8 + (rho : K) * q10 + (((-1) * (rho ^ 2)) : K) * q11)).resolve_left hr
  · show U 9 = 0
    exact (mul_eq_zero.mp (show rho * (U 9) = 0 by linear_combination ((-1) : K) * q7 + (rho : K) * q9)).resolve_left hr
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    linear_combination (1 : K) * q3
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    exact (mul_eq_zero.mp (show rho * (U 13) = 0 by linear_combination (1 : K) * q8)).resolve_left hr
  · show U 14 = 0
    exact (mul_eq_zero.mp (show rho * (U 14) = 0 by linear_combination (1 : K) * q7)).resolve_left hr

private theorem s12Z_clos (rho : K) (hr : rho ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({2} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 0 0 0 1 0 0 1 rho) W → ∀ U ∈ W, ∃ s : K, U = s • (s12ZLam rho) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((3 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_3]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_3] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((7 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_7]
        linear_combination (1 : K) * p1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_7] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_13] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((14 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_14]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_14] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_22] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_23] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((25 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_25]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_25] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((8 : Fin 26), ((-1) : K)), ((19 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_8, s12ColN_0_19]
        linear_combination ((-1) : K) * p4 U' hU' + (1 : K) * p6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_8, s12ColN_2_19] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 8 + (rho : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((9 : Fin 26), ((-1) : K)), ((20 : Fin 26), (1 : K)), ((21 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_9, s12ColN_0_20, s12ColN_0_21]
        linear_combination ((-1) : K) * p5 U' hU' + (1 : K) * p7 U' hU' + (1 : K) * p8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_9, s12ColN_2_20, s12ColN_2_21] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_16] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (1 : K) * U 8 + (1 : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((9 : Fin 26), (((-1) * rho) : K)), ((18 : Fin 26), (1 : K)), ((20 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_9, s12ColN_3_18, s12ColN_3_20]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_9, s12ColN_2_18, s12ColN_2_20] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 4 (by decide) (sparseVec [((8 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_8]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_8] at key
    linear_combination key
  intro U hU
  have q0 := p0 U hU
  have q1 := p1 U hU
  have q2 := p2 U hU
  have q3 := p3 U hU
  have q4 := p4 U hU
  have q5 := p5 U hU
  have q6 := p6 U hU
  have q7 := p7 U hU
  have q8 := p8 U hU
  have q9 := p9 U hU
  have q10 := p10 U hU
  have q11 := p11 U hU
  have q12 := p12 U hU
  have q13 := p13 U hU
  refine ⟨U 12, rl_line_of U (s12ZLam rho) (U 12) (s03_eq_zero_of _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)⟩
  · change U 0 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q0
  · change U 1 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q2
  · change U 2 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q1
  · change U 3 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q4
  · change U 4 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q5
  · change U 5 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q8
  · change U 6 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (((-1) * rho) : K) * q3 + (1 : K) * q7
  · change U 7 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q6
  · change U 8 - U 12 * (((-1) * rho)) = 0
    linear_combination (1 : K) * q10
  · change U 9 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q9
  · change U 10 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q11
  · change U 11 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q3
  · change U 12 - U 12 * 1 = 0; ring
  · change U 13 - U 12 * (rho) = 0
    linear_combination ((-1) : K) * q10 + (1 : K) * q12
  · change U 14 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q13

private theorem s12L111m_onto1 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu ((-1)) 0 0 1 0 0 0 u 0 0 1 rho) 1 := by
  intro U hU
  have q0 := hU 1
  rw [s12ColN_1_1] at q0
  have q1 := hU 2
  rw [s12ColN_1_2] at q1
  have q2 := hU 5
  rw [s12ColN_1_5] at q2
  have q3 := hU 6
  rw [s12ColN_1_6] at q3
  have q4 := hU 10
  rw [s12ColN_1_10] at q4
  have q5 := hU 11
  rw [s12ColN_1_11] at q5
  have q6 := hU 12
  rw [s12ColN_1_12] at q6
  have q7 := hU 16
  rw [s12ColN_1_16] at q7
  have q8 := hU 17
  rw [s12ColN_1_17] at q8
  have q9 := hU 18
  rw [s12ColN_1_18] at q9
  have q10 := hU 20
  rw [s12ColN_1_20] at q10
  have q11 := hU 21
  rw [s12ColN_1_21] at q11
  have q12 := hU 22
  rw [s12ColN_1_22] at q12
  have q13 := hU 23
  rw [s12ColN_1_23] at q13
  have q14 := hU 24
  rw [s12ColN_1_24] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q1 + (1 : K) * q2 + ((-1) : K) * q10 + ((-1) : K) * q11
  · show U 1 = 0
    linear_combination (1 : K) * q3
  · show U 2 = 0
    linear_combination (1 : K) * q4
  · show U 3 = 0
    linear_combination (1 : K) * q5
  · show U 4 = 0
    linear_combination (((-1) * u) : K) * q2 + (1 : K) * q6 + (u : K) * q10 + (u : K) * q11
  · show U 5 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q10 + (1 : K) * q11 + (1 : K) * q14
  · show U 6 = 0
    linear_combination (((-1) * rho) : K) * q2 + (rho : K) * q10 + (rho : K) * q11 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q9 + (((-1) * rho) : K) * q10 + (((-1) * rho) : K) * q11
  · show U 9 = 0
    linear_combination (rho : K) * q0 + (1 : K) * q8 + (rho : K) * q10 + (rho : K) * q11
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    linear_combination (1 : K) * q2 + ((-1) : K) * q10 + ((-1) : K) * q11
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination ((-1) : K) * q0 + ((-1) : K) * q10 + ((-1) : K) * q11

private theorem s12L111m_onto2 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu ((-1)) 0 0 1 0 0 0 u 0 0 1 rho) 2 := by
  intro U hU
  have q0 := hU 1
  rw [s12ColN_2_1] at q0
  have q1 := hU 2
  rw [s12ColN_2_2] at q1
  have q2 := hU 3
  rw [s12ColN_2_3] at q2
  have q3 := hU 7
  rw [s12ColN_2_7] at q3
  have q4 := hU 10
  rw [s12ColN_2_10] at q4
  have q5 := hU 13
  rw [s12ColN_2_13] at q5
  have q6 := hU 14
  rw [s12ColN_2_14] at q6
  have q7 := hU 16
  rw [s12ColN_2_16] at q7
  have q8 := hU 17
  rw [s12ColN_2_17] at q8
  have q9 := hU 18
  rw [s12ColN_2_18] at q9
  have q10 := hU 19
  rw [s12ColN_2_19] at q10
  have q11 := hU 20
  rw [s12ColN_2_20] at q11
  have q12 := hU 22
  rw [s12ColN_2_22] at q12
  have q13 := hU 23
  rw [s12ColN_2_23] at q13
  have q14 := hU 25
  rw [s12ColN_2_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q2
  · show U 1 = 0
    linear_combination (1 : K) * q3
  · show U 2 = 0
    linear_combination (1 : K) * q4
  · show U 3 = 0
    linear_combination (1 : K) * q5
  · show U 4 = 0
    linear_combination (1 : K) * q6
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (rho : K) * q1 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    exact (mul_eq_zero.mp (show rho * (U 8) = 0 by linear_combination ((rho ^ 2) : K) * q0 + (rho : K) * q8 + (((-1) + rho) : K) * q9 + (rho : K) * q11)).resolve_left hr
  · show U 9 = 0
    exact (mul_eq_zero.mp (show rho * (U 9) = 0 by linear_combination ((-1) : K) * q8 + (rho : K) * q10)).resolve_left hr
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    linear_combination ((-1) : K) * q1
  · show U 12 = 0
    exact (mul_eq_zero.mp (show rho * (U 12) = 0 by linear_combination (((-1) * rho) : K) * q0 + ((-1) : K) * q8 + ((-1) : K) * q9)).resolve_left hr
  · show U 13 = 0
    exact (mul_eq_zero.mp (show rho * (U 13) = 0 by linear_combination (1 : K) * q9)).resolve_left hr
  · show U 14 = 0
    exact (mul_eq_zero.mp (show rho * (U 14) = 0 by linear_combination (1 : K) * q8)).resolve_left hr

private theorem s12L111m_onto3 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu ((-1)) 0 0 1 0 0 0 u 0 0 1 rho) 3 := by
  intro U hU
  have q0 := hU 1
  rw [s12ColN_3_1] at q0
  have q1 := hU 2
  rw [s12ColN_3_2] at q1
  have q2 := hU 4
  rw [s12ColN_3_4] at q2
  have q3 := hU 8
  rw [s12ColN_3_8] at q3
  have q4 := hU 11
  rw [s12ColN_3_11] at q4
  have q5 := hU 13
  rw [s12ColN_3_13] at q5
  have q6 := hU 15
  rw [s12ColN_3_15] at q6
  have q7 := hU 17
  rw [s12ColN_3_17] at q7
  have q8 := hU 18
  rw [s12ColN_3_18] at q8
  have q9 := hU 19
  rw [s12ColN_3_19] at q9
  have q10 := hU 20
  rw [s12ColN_3_20] at q10
  have q11 := hU 21
  rw [s12ColN_3_21] at q11
  have q12 := hU 22
  rw [s12ColN_3_22] at q12
  have q13 := hU 24
  rw [s12ColN_3_24] at q13
  have q14 := hU 25
  rw [s12ColN_3_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    exact (mul_eq_zero.mp (show rho * (U 0) = 0 by linear_combination (rho : K) * q0 + (rho : K) * q2 + (1 : K) * q8 + (1 : K) * q10)).resolve_left hr
  · show U 1 = 0
    exact (mul_eq_zero.mp (show rho * (U 1) = 0 by linear_combination ((rho * u) : K) * q0 + (rho : K) * q3 + (u : K) * q8 + (u : K) * q10)).resolve_left hr
  · show U 2 = 0
    linear_combination (1 : K) * q4
  · show U 3 = 0
    linear_combination (1 : K) * q5
  · show U 4 = 0
    linear_combination (1 : K) * q6
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q1 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    exact (mul_eq_zero.mp (show rho * (U 8) = 0 by linear_combination ((-1) : K) * q8 + ((-1) : K) * q10 + (rho : K) * q11)).resolve_left hr
  · show U 9 = 0
    exact (mul_eq_zero.mp (show rho * (U 9) = 0 by linear_combination (rho : K) * q0 + (1 : K) * q8 + (rho : K) * q9 + (1 : K) * q10)).resolve_left hr
  · show U 10 = 0
    linear_combination (rho : K) * q0 + (1 : K) * q7 + (1 : K) * q8 + (1 : K) * q10
  · show U 11 = 0
    linear_combination ((-1) : K) * q1
  · show U 12 = 0
    exact (mul_eq_zero.mp (show rho * (U 12) = 0 by linear_combination (1 : K) * q10)).resolve_left hr
  · show U 13 = 0
    exact (mul_eq_zero.mp (show rho * (U 13) = 0 by linear_combination (1 : K) * q8)).resolve_left hr
  · show U 14 = 0
    exact (mul_eq_zero.mp (show rho * (U 14) = 0 by linear_combination (((-1) * rho) : K) * q0 + ((-1) : K) * q8 + ((-1) : K) * q10)).resolve_left hr

private theorem s12L111m_clos (u rho : K) (hr : rho ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu ((-1)) 0 0 1 0 0 0 u 0 0 1 rho) W → ∀ U ∈ W, ∃ s : K, U = s • (s12ZLam rho) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((4 : Fin 26), (((-1) * rho) : K)), ((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_4, s12ColN_1_17] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((5 : Fin 26), (((-1) * u) : K)), ((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_5, s12ColN_2_9, s12ColN_2_12]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_5, s12ColN_1_9, s12ColN_1_12] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((4 : Fin 26), (1 : K)), ((5 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_5]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_4, s12ColN_1_5] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 0 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 8 + (((-1) * rho) : K) * U 11 + (rho : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((5 : Fin 26), (((-1) * rho) : K)), ((18 : Fin 26), (1 : K)), ((21 : Fin 26), (rho : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_5, s12ColN_2_18, s12ColN_2_21]
        linear_combination (((-1) * rho) : K) * p6 U' hU' + (rho : K) * p7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_5, s12ColN_1_18, s12ColN_1_21] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (1 : K) * U 8 + (((-1) * rho) : K) * U 11 + (1 : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((5 : Fin 26), (((-1) * rho) : K)), ((18 : Fin 26), (1 : K)), ((20 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_5, s12ColN_3_18, s12ColN_3_20]
        linear_combination (((-1) * rho) : K) * p6 U' hU' + (rho : K) * p7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_5, s12ColN_1_18, s12ColN_1_20] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((4 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_4]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_4] at key
    linear_combination key
  intro U hU
  have q0 := p0 U hU
  have q1 := p1 U hU
  have q2 := p2 U hU
  have q3 := p3 U hU
  have q4 := p4 U hU
  have q5 := p5 U hU
  have q6 := p6 U hU
  have q7 := p7 U hU
  have q8 := p8 U hU
  have q9 := p9 U hU
  have q10 := p10 U hU
  have q11 := p11 U hU
  have q12 := p12 U hU
  have q13 := p13 U hU
  refine ⟨U 12, rl_line_of U (s12ZLam rho) (U 12) (s03_eq_zero_of _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)⟩
  · change U 0 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q6
  · change U 1 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q3
  · change U 2 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q0
  · change U 3 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q1
  · change U 4 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q5
  · change U 5 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination ((-1) : K) * q6 + (1 : K) * q7 + (1 : K) * q9
  · change U 6 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (((-1) * rho) : K) * q6 + (rho : K) * q7 + (1 : K) * q8
  · change U 7 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q2
  · change U 8 - U 12 * (((-1) * rho)) = 0
    linear_combination (rho : K) * q6 + (((-1) * rho) : K) * q7 + (1 : K) * q10
  · change U 9 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q4
  · change U 10 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q11
  · change U 11 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q6 + ((-1) : K) * q7
  · change U 12 - U 12 * 1 = 0; ring
  · change U 13 - U 12 * (rho) = 0
    linear_combination ((-1) : K) * q10 + (1 : K) * q12
  · change U 14 - U 12 * 0 = 0; rw [mul_zero, sub_zero]
    linear_combination (1 : K) * q13

private theorem s12L1157m_onto1 (u : K) :
    S03Onto (s12Nu 0 0 0 0 1 ((-1)) 1 u 0 0 1 ((-1))) 1 := by
  intro U hU
  have q0 := hU 2
  rw [s12ColN_1_2] at q0
  have q1 := hU 6
  rw [s12ColN_1_6] at q1
  have q2 := hU 10
  rw [s12ColN_1_10] at q2
  have q3 := hU 11
  rw [s12ColN_1_11] at q3
  have q4 := hU 12
  rw [s12ColN_1_12] at q4
  have q5 := hU 13
  rw [s12ColN_1_13] at q5
  have q6 := hU 15
  rw [s12ColN_1_15] at q6
  have q7 := hU 16
  rw [s12ColN_1_16] at q7
  have q8 := hU 17
  rw [s12ColN_1_17] at q8
  have q9 := hU 18
  rw [s12ColN_1_18] at q9
  have q10 := hU 20
  rw [s12ColN_1_20] at q10
  have q11 := hU 21
  rw [s12ColN_1_21] at q11
  have q12 := hU 22
  rw [s12ColN_1_22] at q12
  have q13 := hU 23
  rw [s12ColN_1_23] at q13
  have q14 := hU 24
  rw [s12ColN_1_24] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q1
  · show U 2 = 0
    linear_combination (1 : K) * q2 + ((-1) : K) * q5 + (1 : K) * q6 + ((-1) : K) * q10 + ((-1) : K) * q11
  · show U 3 = 0
    linear_combination (1 : K) * q3 + (1 : K) * q5 + ((-1) : K) * q6
  · show U 4 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q6 + (1 : K) * q10 + ((1 + u) : K) * q11
  · show U 5 = 0
    linear_combination ((-1) : K) * q6 + (1 : K) * q11 + (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q6 + ((-1) : K) * q11 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q9 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q5 + ((-1) : K) * q6 + (1 : K) * q8 + (1 : K) * q11
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    linear_combination (1 : K) * q6 + ((-1) : K) * q11
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination (1 : K) * q5 + ((-1) : K) * q6 + (1 : K) * q11

private theorem s12L1157m_onto2 (u : K) :
    S03Onto (s12Nu 0 0 0 0 1 ((-1)) 1 u 0 0 1 ((-1))) 2 := by
  intro U hU
  have q0 := hU 3
  rw [s12ColN_2_3] at q0
  have q1 := hU 7
  rw [s12ColN_2_7] at q1
  have q2 := hU 10
  rw [s12ColN_2_10] at q2
  have q3 := hU 13
  rw [s12ColN_2_13] at q3
  have q4 := hU 14
  rw [s12ColN_2_14] at q4
  have q5 := hU 15
  rw [s12ColN_2_15] at q5
  have q6 := hU 16
  rw [s12ColN_2_16] at q6
  have q7 := hU 17
  rw [s12ColN_2_17] at q7
  have q8 := hU 18
  rw [s12ColN_2_18] at q8
  have q9 := hU 19
  rw [s12ColN_2_19] at q9
  have q10 := hU 20
  rw [s12ColN_2_20] at q10
  have q11 := hU 22
  rw [s12ColN_2_22] at q11
  have q12 := hU 23
  rw [s12ColN_2_23] at q12
  have q13 := hU 24
  rw [s12ColN_2_24] at q13
  have q14 := hU 25
  rw [s12ColN_2_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q1
  · show U 2 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q7 + (1 : K) * q8
  · show U 3 = 0
    linear_combination (1 : K) * q3 + ((-1) : K) * q5 + (1 : K) * q7
  · show U 4 = 0
    linear_combination (1 : K) * q4 + (1 : K) * q5 + (1 : K) * q8
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    linear_combination (1 : K) * q5 + (1 : K) * q8 + (1 : K) * q10 + ((-1) : K) * q13
  · show U 9 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    linear_combination (1 : K) * q13
  · show U 12 = 0
    linear_combination (1 : K) * q5 + ((-1) : K) * q13
  · show U 13 = 0
    linear_combination ((-1) : K) * q8
  · show U 14 = 0
    linear_combination ((-1) : K) * q7

private theorem s12L1157m_onto3 (u : K) :
    S03Onto (s12Nu 0 0 0 0 1 ((-1)) 1 u 0 0 1 ((-1))) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 8
  rw [s12ColN_3_8] at q1
  have q2 := hU 10
  rw [s12ColN_3_10] at q2
  have q3 := hU 11
  rw [s12ColN_3_11] at q3
  have q4 := hU 13
  rw [s12ColN_3_13] at q4
  have q5 := hU 14
  rw [s12ColN_3_14] at q5
  have q6 := hU 15
  rw [s12ColN_3_15] at q6
  have q7 := hU 17
  rw [s12ColN_3_17] at q7
  have q8 := hU 18
  rw [s12ColN_3_18] at q8
  have q9 := hU 19
  rw [s12ColN_3_19] at q9
  have q10 := hU 20
  rw [s12ColN_3_20] at q10
  have q11 := hU 21
  rw [s12ColN_3_21] at q11
  have q12 := hU 22
  rw [s12ColN_3_22] at q12
  have q13 := hU 24
  rw [s12ColN_3_24] at q13
  have q14 := hU 25
  rw [s12ColN_3_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q1 + (((-1) * u) : K) * q2
  · show U 2 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q3 + (1 : K) * q8
  · show U 3 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q4 + (1 : K) * q5
  · show U 4 = 0
    linear_combination (1 : K) * q5 + (1 : K) * q6 + (1 : K) * q8
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q5 + ((-1) : K) * q10 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q7
  · show U 11 = 0
    linear_combination ((-1) : K) * q5 + (1 : K) * q10
  · show U 12 = 0
    linear_combination ((-1) : K) * q10
  · show U 13 = 0
    linear_combination ((-1) : K) * q8
  · show U 14 = 0
    linear_combination (1 : K) * q2

private theorem s12L1157m_clos (u : K) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 1 ((-1)) 1 u 0 0 1 ((-1))) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p2 : ∀ U ∈ W, ((-1) : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), ((-1) : K)), ((13 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10, s12ColN_0_13, s12ColN_0_14]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10, s12ColN_1_13, s12ColN_1_14] at key
    linear_combination key
  have p3 : ∀ U ∈ W, ((-1) : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), ((-1) : K)), ((13 : Fin 26), ((-1) : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13, s12ColN_0_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13, s12ColN_1_15] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p5 : ∀ U ∈ W, ((-1) : K) * U 2 + ((-1) : K) * U 3 + ((-1) : K) * U 8 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((10 : Fin 26), ((-1) : K)), ((11 : Fin 26), ((-1) : K)), ((18 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_10, s12ColN_2_11, s12ColN_2_18]
        linear_combination (1 : K) * p2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10, s12ColN_1_11, s12ColN_1_18] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), ((-1) : K)), ((21 : Fin 26), (1 : K)), ((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_15, s12ColN_2_21, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_15, s12ColN_1_21, s12ColN_1_24] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 6 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 4 + ((-1) : K) * U 8 + (u : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((18 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_18]
        linear_combination ((-1) : K) * p2 U' hU' + ((-1) : K) * p3 U' hU' + (1 : K) * p5 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((19 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_19]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_19] at key
    linear_combination key
  have p12 : ∀ U ∈ W, ((-1) : K) * U 3 + ((-1) : K) * U 12 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11]
        linear_combination (1 : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11] at key
    linear_combination key
  have p13 : ∀ U ∈ W, ((-1) : K) * U 9 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((17 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_17]
        linear_combination (1 : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_17] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (1 : K) * U 2 + (1 : K) * U 13 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_10]
        linear_combination (1 : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  intro U hU
  have q0 := p0 U hU
  have q1 := p1 U hU
  have q2 := p2 U hU
  have q3 := p3 U hU
  have q4 := p4 U hU
  have q5 := p5 U hU
  have q6 := p6 U hU
  have q7 := p7 U hU
  have q8 := p8 U hU
  have q9 := p9 U hU
  have q10 := p10 U hU
  have q11 := p11 U hU
  have q12 := p12 U hU
  have q13 := p13 U hU
  have q14 := p14 U hU
  refine ⟨0, ?_⟩
  rw [zero_smul]
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q4
  · show U 2 = 0
    linear_combination ((-1) : K) * q2
  · show U 3 = 0
    linear_combination ((-1) : K) * q3
  · show U 4 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q3 + ((-1) : K) * q5 + (u : K) * q6 + (((-1) * u) : K) * q7 + (1 : K) * q9
  · show U 5 = 0
    linear_combination (1 : K) * q6
  · show U 6 = 0
    linear_combination ((-1) : K) * q6 + (1 : K) * q7 + (1 : K) * q8
  · show U 7 = 0
    linear_combination (1 : K) * q1
  · show U 8 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q3 + ((-1) : K) * q5
  · show U 9 = 0
    linear_combination (1 : K) * q11 + ((-1) : K) * q13
  · show U 10 = 0
    linear_combination (1 : K) * q10
  · show U 11 = 0
    linear_combination ((-1) : K) * q6 + (1 : K) * q7
  · show U 12 = 0
    linear_combination (1 : K) * q3 + (1 : K) * q11 + ((-1) : K) * q12
  · show U 13 = 0
    linear_combination (1 : K) * q2 + ((-1) : K) * q11 + (1 : K) * q14
  · show U 14 = 0
    linear_combination (1 : K) * q11

private theorem s12L11103m_onto1 (u : K) :
    S03Onto (s12Nu 0 0 0 0 1 ((-1)) 1 u ((-1)) 1 1 ((-1))) 1 := by
  intro U hU
  have q0 := hU 2
  rw [s12ColN_1_2] at q0
  have q1 := hU 6
  rw [s12ColN_1_6] at q1
  have q2 := hU 10
  rw [s12ColN_1_10] at q2
  have q3 := hU 11
  rw [s12ColN_1_11] at q3
  have q4 := hU 12
  rw [s12ColN_1_12] at q4
  have q5 := hU 13
  rw [s12ColN_1_13] at q5
  have q6 := hU 15
  rw [s12ColN_1_15] at q6
  have q7 := hU 16
  rw [s12ColN_1_16] at q7
  have q8 := hU 17
  rw [s12ColN_1_17] at q8
  have q9 := hU 18
  rw [s12ColN_1_18] at q9
  have q10 := hU 20
  rw [s12ColN_1_20] at q10
  have q11 := hU 21
  rw [s12ColN_1_21] at q11
  have q12 := hU 22
  rw [s12ColN_1_22] at q12
  have q13 := hU 23
  rw [s12ColN_1_23] at q13
  have q14 := hU 24
  rw [s12ColN_1_24] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q1 + ((-1) : K) * q5 + (1 : K) * q6 + ((-1) : K) * q10 + ((-2) : K) * q11
  · show U 2 = 0
    linear_combination (1 : K) * q2 + ((-1) : K) * q5 + ((-1) : K) * q10
  · show U 3 = 0
    linear_combination (1 : K) * q3 + (1 : K) * q5 + ((-1) : K) * q11
  · show U 4 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q6 + (1 : K) * q10 + ((1 + u) : K) * q11
  · show U 5 = 0
    linear_combination ((-1) : K) * q6 + (1 : K) * q11 + (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q6 + ((-1) : K) * q11 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q9 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q5 + ((-1) : K) * q6 + (1 : K) * q8 + (1 : K) * q11
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    linear_combination (1 : K) * q6 + ((-1) : K) * q11
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination (1 : K) * q5 + ((-1) : K) * q6 + (1 : K) * q11

private theorem s12L11103m_onto2 (u : K) :
    S03Onto (s12Nu 0 0 0 0 1 ((-1)) 1 u ((-1)) 1 1 ((-1))) 2 := by
  intro U hU
  have q0 := hU 3
  rw [s12ColN_2_3] at q0
  have q1 := hU 7
  rw [s12ColN_2_7] at q1
  have q2 := hU 10
  rw [s12ColN_2_10] at q2
  have q3 := hU 11
  rw [s12ColN_2_11] at q3
  have q4 := hU 12
  rw [s12ColN_2_12] at q4
  have q5 := hU 13
  rw [s12ColN_2_13] at q5
  have q6 := hU 14
  rw [s12ColN_2_14] at q6
  have q7 := hU 16
  rw [s12ColN_2_16] at q7
  have q8 := hU 17
  rw [s12ColN_2_17] at q8
  have q9 := hU 19
  rw [s12ColN_2_19] at q9
  have q10 := hU 20
  rw [s12ColN_2_20] at q10
  have q11 := hU 21
  rw [s12ColN_2_21] at q11
  have q12 := hU 22
  rw [s12ColN_2_22] at q12
  have q13 := hU 23
  rw [s12ColN_2_23] at q13
  have q14 := hU 25
  rw [s12ColN_2_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q1 + (((-1) * u) : K) * q3 + ((-1) : K) * q4 + (((-1) + u) : K) * q8 + ((-1) : K) * q11
  · show U 2 = 0
    linear_combination (1 : K) * q2 + ((1 + u) : K) * q3 + (1 : K) * q4 + (((-1) * u) : K) * q8
  · show U 3 = 0
    linear_combination (1 : K) * q3 + (1 : K) * q5 + ((-1) : K) * q11
  · show U 4 = 0
    linear_combination (((-1) + u) : K) * q3 + (1 : K) * q4 + (1 : K) * q6 + ((1 + ((-1) * u)) : K) * q8 + (1 : K) * q11
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination ((-1) : K) * q3 + (1 : K) * q8 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (u : K) * q3 + (1 : K) * q4 + (((-1) * u) : K) * q8 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    linear_combination ((-1) : K) * q3 + (1 : K) * q8
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (((-1) * u) : K) * q3 + ((-1) : K) * q4 + (u : K) * q8
  · show U 14 = 0
    linear_combination ((-1) : K) * q8

private theorem s12L11103m_onto3 (u : K) :
    S03Onto (s12Nu 0 0 0 0 1 ((-1)) 1 u ((-1)) 1 1 ((-1))) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 8
  rw [s12ColN_3_8] at q1
  have q2 := hU 10
  rw [s12ColN_3_10] at q2
  have q3 := hU 11
  rw [s12ColN_3_11] at q3
  have q4 := hU 13
  rw [s12ColN_3_13] at q4
  have q5 := hU 14
  rw [s12ColN_3_14] at q5
  have q6 := hU 15
  rw [s12ColN_3_15] at q6
  have q7 := hU 17
  rw [s12ColN_3_17] at q7
  have q8 := hU 18
  rw [s12ColN_3_18] at q8
  have q9 := hU 19
  rw [s12ColN_3_19] at q9
  have q10 := hU 20
  rw [s12ColN_3_20] at q10
  have q11 := hU 21
  rw [s12ColN_3_21] at q11
  have q12 := hU 22
  rw [s12ColN_3_22] at q12
  have q13 := hU 24
  rw [s12ColN_3_24] at q13
  have q14 := hU 25
  rw [s12ColN_3_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q1 + (((-1) * u) : K) * q2 + (((-1) * u) : K) * q5 + ((-1) : K) * q8 + (((-1) + u) : K) * q10
  · show U 2 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q3 + (1 : K) * q8
  · show U 3 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q4 + (1 : K) * q10
  · show U 4 = 0
    linear_combination (1 : K) * q5 + (1 : K) * q6 + (1 : K) * q8
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q5 + ((-1) : K) * q10 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination ((-1) : K) * q2 + ((-1) : K) * q5 + (1 : K) * q9 + (1 : K) * q10
  · show U 10 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q5 + (1 : K) * q7 + ((-1) : K) * q10
  · show U 11 = 0
    linear_combination ((-1) : K) * q5 + (1 : K) * q10
  · show U 12 = 0
    linear_combination ((-1) : K) * q10
  · show U 13 = 0
    linear_combination ((-1) : K) * q8
  · show U 14 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q5 + ((-1) : K) * q10

private theorem s12L11103m_clos (u : K) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 1 ((-1)) 1 u ((-1)) 1 1 ((-1))) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), ((-1) : K)), ((21 : Fin 26), (1 : K)), ((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_15, s12ColN_2_21, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_15, s12ColN_1_21, s12ColN_1_24] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 6 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p5 : ∀ U ∈ W, ((-1) : K) * U 2 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), ((-1) : K)), ((13 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10, s12ColN_0_13, s12ColN_0_14]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10, s12ColN_1_13, s12ColN_1_14] at key
    linear_combination key
  have p6 : ∀ U ∈ W, ((-1) : K) * U 3 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), ((-1) : K)), ((13 : Fin 26), ((-1) : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13, s12ColN_0_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13, s12ColN_1_15] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 3 + (1 : K) * U 4 + (((-1) + u) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((7 : Fin 26), ((-1) : K)), ((11 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_7, s12ColN_0_11, s12ColN_0_12]
        linear_combination (1 : K) * p5 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_7, s12ColN_1_11, s12ColN_1_12] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 4 + ((-1) : K) * U 8 + (u : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((18 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        linear_combination (((-1) * u) : K) * p2 U' hU' + (u : K) * p3 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p10 : ∀ U ∈ W, ((-1) : K) * U 1 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((6 : Fin 26), ((-1) : K)), ((7 : Fin 26), ((-1) : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_6, s12ColN_3_7, s12ColN_3_15]
        linear_combination (((-1) + u) : K) * p2 U' hU' + ((1 + ((-1) * u)) : K) * p3 U' hU' + (1 : K) * p6 U' hU' + (1 : K) * p7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6, s12ColN_1_7, s12ColN_1_15] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 1 + ((-1) : K) * U 2 + ((-1) : K) * U 11 + (1 : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K)), ((10 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6, s12ColN_2_10]
        linear_combination (1 : K) * p5 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6, s12ColN_1_10] at key
    linear_combination key
  have p12 : ∀ U ∈ W, ((-1) : K) * U 3 + (1 : K) * U 9 + (1 : K) * U 11 + ((-1) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), ((-1) : K)), ((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11, s12ColN_2_17]
        linear_combination ((-1) : K) * p2 U' hU' + (1 : K) * p3 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_17] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (1 : K) * U 11 + ((-1) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((14 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_14]
        linear_combination ((-1) : K) * p5 U' hU' + (1 : K) * p10 U' hU' + (1 : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_14] at key
    linear_combination key
  have p14 : ∀ U ∈ W, ((-1) : K) * U 3 + (1 : K) * U 11 + ((-1) : K) * U 12 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((11 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_11]
        linear_combination (1 : K) * p13 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11] at key
    linear_combination key
  intro U hU
  have q0 := p0 U hU
  have q1 := p1 U hU
  have q2 := p2 U hU
  have q3 := p3 U hU
  have q4 := p4 U hU
  have q5 := p5 U hU
  have q6 := p6 U hU
  have q7 := p7 U hU
  have q8 := p8 U hU
  have q9 := p9 U hU
  have q10 := p10 U hU
  have q11 := p11 U hU
  have q12 := p12 U hU
  have q13 := p13 U hU
  have q14 := p14 U hU
  refine ⟨0, ?_⟩
  rw [zero_smul]
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q3 + ((-1) : K) * q10
  · show U 2 = 0
    linear_combination (1 : K) * q2 + ((-1) : K) * q3 + ((-1) : K) * q5
  · show U 3 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q3 + ((-1) : K) * q6
  · show U 4 = 0
    linear_combination (u : K) * q2 + (((-1) * u) : K) * q3 + (1 : K) * q6 + (1 : K) * q7
  · show U 5 = 0
    linear_combination (1 : K) * q2
  · show U 6 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q3 + (1 : K) * q4
  · show U 7 = 0
    linear_combination (1 : K) * q1
  · show U 8 = 0
    linear_combination (1 : K) * q6 + (1 : K) * q7 + ((-1) : K) * q8
  · show U 9 = 0
    linear_combination (1 : K) * q2 + ((-1) : K) * q3 + ((-1) : K) * q5 + ((-1) : K) * q6 + (1 : K) * q10 + (1 : K) * q11 + (1 : K) * q12
  · show U 10 = 0
    linear_combination (1 : K) * q9
  · show U 11 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q3
  · show U 12 = 0
    linear_combination (1 : K) * q2 + ((-1) : K) * q3 + ((-1) : K) * q5 + (1 : K) * q10 + (1 : K) * q11
  · show U 13 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q3 + ((-1) : K) * q13
  · show U 14 = 0
    linear_combination (1 : K) * q2 + ((-1) : K) * q3 + ((-1) : K) * q5 + ((-1) : K) * q6 + (1 : K) * q10 + (1 : K) * q11 + (1 : K) * q14

/-! ### Section 3: Unconditional Closures of `Z`, `Z111`, `Z1157`, and `Z11103` -/

/-- **Unconditional `Z` stratum elimination**: no nondegenerate point can have
`c = 0, a = a₃ e_w03` with `a₃ ≠ 0, g₁ ≠ 0, g₂ ≠ 0`. -/
theorem false_of_sing12_Z_pt [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {a3 g1 g2 : K} (hg1_eq : normG Q x 1 = g1) (hg2_eq : normG Q x 2 = g2)
    (ha3 : a3 ≠ 0) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu 0 0 0 0 0 0 0 a3 0 0 g1 g2) i *ᵥ restrictV5 η) :
    False := by
  let t : K := g1 / a3
  have ht : t ≠ 0 := div_ne_zero hg1 ha3
  have hrho : g2 / g1 ≠ 0 := div_ne_zero hg2 hg1
  have hnu : s12NuSc g1 t 0 0 0 0 0 0 0 a3 0 0 g2 = s12Nu 0 0 0 0 0 0 0 1 0 0 1 (g2 / g1) := by
    simp only [s12NuSc, t, zero_mul, zero_div]
    congr 1; field_simp [ha3, hg1]
  obtain ⟨data⟩ := anchor_two_data_of_singData h hα hA (hg1_eq ▸ hg1) (hg2_eq ▸ hg2)
  obtain ⟨h01, h34⟩ := anchor_two_links data
  have h12 : ∃ d : Fin 5, deltaMap 1 (hatA Q d) ≠ 0 ∨ deltaMap 1 (hatB Q d) ≠ 0 :=
    ⟨2, s12_link_of_rank14_torus h hα hA hg1 ht hG 0 2 4 (s12ZLift12 (g2 / g1))
      (s12ZLift12_delta _) (fun w i ↦ by rw [hnu]; exact s12ZLift12_img _ w i)⟩
  have h23 : ∃ d : Fin 5, deltaMap 2 (hatA Q d) ≠ 0 ∨ deltaMap 2 (hatB Q d) ≠ 0 :=
    ⟨2, s12_link_of_rank14_torus h hα hA hg1 ht hG 1 2 10 (s12ZLift23 (g2 / g1))
      (s12ZLift23_delta _) (fun w i ↦ by rw [hnu]; exact s12ZLift23_img hrho w i)⟩
  have hG12 : eval (baseInit x) (data.G 1) = eval (baseInit x) (data.G 2) :=
    gamma_link data.factorA data.factorB x 1 h12
  have hG23 : eval (baseInit x) (data.G 2) = eval (baseInit x) (data.G 3) :=
    gamma_link data.factorA data.factorB x 2 h23
  have huse : ∀ d : Fin 5, eval (baseInit x) (data.G d) ≠ 0 := by
    intro d; fin_cases d
    · change eval (baseInit x) (data.G 0) ≠ 0; rw [h01, hG12]; exact data.anchor_unit
    · change eval (baseInit x) (data.G 1) ≠ 0; rw [hG12]; exact data.anchor_unit
    · exact data.anchor_unit
    · change eval (baseInit x) (data.G 3) ≠ 0; rw [← hG23]; exact data.anchor_unit
    · change eval (baseInit x) (data.G 4) ≠ 0; rw [← h34, ← hG23]; exact data.anchor_unit
  refine s12_reg_false_of_closure_torus h hα hA data hg1 ht hG {2}
    (by rw [hnu]; exact s12Z_onto2 _ hrho)
    (fun i hi ↦ by
      have hi2 : i = 2 := Finset.mem_singleton.mp hi
      subst hi2; rw [hnu]; exact s12Z_onto2 _ hrho)
    huse (s12ZLam (g2 / g1)) (by rw [hnu]; exact s12Z_clos _ hrho)

/-- **Unconditional closure of leaf `ZB1.1.1` (`O1Sing12Z111`)**. -/
theorem sing12_Z111_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z111 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) :
    False := by
  obtain ⟨x, hnd, -, -, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨ha5, ha4, ha2, ha1, ha0, hc2, hc1, hc03⟩ := hall x hnd
  have hc0_eq : normC Q x 0 = -normC Q x 3 := by linear_combination hc03
  rw [hc0_eq, hc1, hc2, ha0, ha1, ha2, ha4, ha5] at hG
  by_cases hc3 : normC Q x 3 = 0
  · rw [hc3, neg_zero] at hG
    have ha3 : normA Q x 3 ≠ 0 := by
      rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
      · fin_cases p <;> simp_all
      · fin_cases r <;> simp_all
    exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
  · obtain ⟨t, ht, ht2⟩ := exists_sq_eq_ne_zero (div_ne_zero hg1 hc3)
    have hrho : normG Q x 2 / normG Q x 1 ≠ 0 := div_ne_zero hg2 hg1
    set u : K := normA Q x 3 * t / normG Q x 1
    have hnu : s12NuSc (normG Q x 1) t (-normC Q x 3) 0 0 (normC Q x 3) 0 0 0 (normA Q x 3) 0 0
        (normG Q x 2) = s12Nu (-1) 0 0 1 0 0 0 u 0 0 1 (normG Q x 2 / normG Q x 1) := by
      have hc3_sc : normC Q x 3 * t ^ 2 / normG Q x 1 = 1 := by
        rw [ht2]; field_simp [hg1, hc3]
      have hnc3_sc : (-normC Q x 3) * t ^ 2 / normG Q x 1 = -1 := by
        rw [neg_mul, neg_div, hc3_sc]
      simp only [s12NuSc, zero_mul, zero_div, hc3_sc, hnc3_sc, u]
    exact s12_reg_false_of_dom123_torus h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG
      (by rw [hnu]; exact s12L111m_onto1 u _ hrho)
      (by rw [hnu]; exact s12L111m_onto2 u _ hrho)
      (by rw [hnu]; exact s12L111m_onto3 u _ hrho)
      (s12ZLam _) (by rw [hnu]; exact s12L111m_clos u _ hrho)

/-- **Unconditional closure of leaf `ZB1.1.5.7` (`O1Sing12Z1157`)**. -/
theorem sing12_Z1157_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z1157 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
        (normG Q x 1) (normG Q x 2)) :
    False := by
  obtain ⟨x, hnd, -, -, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨hg12, ha5, ha4, ha12, ha02, hc3, hc2, hc1, hc0⟩ := hall x hnd
  have ha1_eq : normA Q x 1 = -normA Q x 2 := by linear_combination ha12
  have ha0_eq : normA Q x 0 = normA Q x 2 := by linear_combination ha02
  have hg2_eq : normG Q x 2 = -normG Q x 1 := by linear_combination hg12
  rw [hc0, hc1, hc2, hc3, ha0_eq, ha1_eq, ha4, ha5] at hG
  by_cases ha2 : normA Q x 2 = 0
  · rw [ha2, neg_zero] at hG
    have ha3 : normA Q x 3 ≠ 0 := by
      rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
      · fin_cases p <;> simp_all
      · fin_cases r <;> simp_all
    exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
  · let t : K := normG Q x 1 / normA Q x 2
    have ht : t ≠ 0 := div_ne_zero hg1 ha2
    set u : K := normA Q x 3 * t / normG Q x 1
    have hnu : s12NuSc (normG Q x 1) t 0 0 0 0 (normA Q x 2) (-normA Q x 2) (normA Q x 2)
        (normA Q x 3) 0 0 (normG Q x 2) = s12Nu 0 0 0 0 1 (-1) 1 u 0 0 1 (-1) := by
      have ha2_sc : normA Q x 2 * t / normG Q x 1 = 1 := by dsimp [t]; field_simp [hg1, ha2]
      have hna2_sc : (-normA Q x 2) * t / normG Q x 1 = -1 := by rw [neg_mul, neg_div, ha2_sc]
      have hg2_sc : normG Q x 2 / normG Q x 1 = -1 := by rw [hg2_eq, neg_div, div_self hg1]
      simp only [s12NuSc, zero_mul, zero_div, ha2_sc, hna2_sc, hg2_sc, u]
    exact s12_reg_false_of_dom123_torus h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG
      (by rw [hnu]; exact s12L1157m_onto1 u)
      (by rw [hnu]; exact s12L1157m_onto2 u)
      (by rw [hnu]; exact s12L1157m_onto3 u)
      0 (by rw [hnu]; exact s12L1157m_clos u)

/-- **Unconditional closure of leaf `ZB1.1.10.3` (`O1Sing12Z11103`)**. -/
theorem sing12_Z11103_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z11103 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
        (normG Q x 1) (normG Q x 2)) :
    False := by
  obtain ⟨x, hnd, -, -, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨hg12, ha45, ha25, ha15, ha05, hc3, hc2, hc1, hc0⟩ := hall x hnd
  have ha4_eq : normA Q x 4 = -normA Q x 5 := by linear_combination ha45
  have ha2_eq : normA Q x 2 = normA Q x 5 := by linear_combination ha25
  have ha1_eq : normA Q x 1 = -normA Q x 5 := by linear_combination ha15
  have ha0_eq : normA Q x 0 = normA Q x 5 := by linear_combination ha05
  have hg2_eq : normG Q x 2 = -normG Q x 1 := by linear_combination hg12
  rw [hc0, hc1, hc2, hc3, ha0_eq, ha1_eq, ha2_eq, ha4_eq] at hG
  by_cases ha5 : normA Q x 5 = 0
  · rw [ha5, neg_zero] at hG
    have ha3 : normA Q x 3 ≠ 0 := by
      rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
      · fin_cases p <;> simp_all
      · fin_cases r <;> simp_all
    exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
  · let t : K := normG Q x 1 / normA Q x 5
    have ht : t ≠ 0 := div_ne_zero hg1 ha5
    set u : K := normA Q x 3 * t / normG Q x 1
    have hnu : s12NuSc (normG Q x 1) t 0 0 0 0 (normA Q x 5) (-normA Q x 5) (normA Q x 5)
        (normA Q x 3) (-normA Q x 5) (normA Q x 5) (normG Q x 2) =
        s12Nu 0 0 0 0 1 (-1) 1 u (-1) 1 1 (-1) := by
      have ha5_sc : normA Q x 5 * t / normG Q x 1 = 1 := by dsimp [t]; field_simp [hg1, ha5]
      have hna5_sc : (-normA Q x 5) * t / normG Q x 1 = -1 := by rw [neg_mul, neg_div, ha5_sc]
      have hg2_sc : normG Q x 2 / normG Q x 1 = -1 := by rw [hg2_eq, neg_div, div_self hg1]
      simp only [s12NuSc, zero_mul, zero_div, ha5_sc, hna5_sc, hg2_sc, u]
    exact s12_reg_false_of_dom123_torus h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG
      (by rw [hnu]; exact s12L11103m_onto1 u)
      (by rw [hnu]; exact s12L11103m_onto2 u)
      (by rw [hnu]; exact s12L11103m_onto3 u)
      0 (by rw [hnu]; exact s12L11103m_clos u)

#print axioms false_of_sing12_Z_pt
#print axioms sing12_Z111_false
#print axioms sing12_Z1157_false
#print axioms sing12_Z11103_false

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore
