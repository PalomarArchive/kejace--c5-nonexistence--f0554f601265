/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12OffCore4

/-!
# Off-Core Closure for `Sing {1,2}`: Leaves `Z1133`, `Z1158`, `Z1156`, and `Z118`

This module closes unconditionally:
* `sing12_Z1133_false`: leaf `ZB1.1.3.3` (`O1Sing12Z1133`; yields `O1Sing12Z1163` via `revDirPoly`).
* `sing12_Z1158_false`: leaf `ZB1.1.5.8` (`O1Sing12Z1158`).
* `sing12_Z1156_false`: leaf `ZB1.1.5.6` (`O1Sing12Z1156`).
* `sing12_Z118_false`: leaf `ZB1.1.8` (`O1Sing12Z118`).

All four leaves have `Dom = {1, 2, 3}` off `Z` and `N1`, so zero `L1`/`L3` link certificates are
needed; the `ρ = -1, a₃ = 0` subcases (`N2`) close uniformly via `s12_false_of_l1l2_shear_torus`.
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
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open UnitLinks

variable {K : Type*} [Field K]

/-! ### Section 1: Generated `S03Onto` and `RLDualInv` Certificates -/

private theorem s12L1133m_onto1 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu (((-1) + ((-1) * rho))) rho 1 0 0 0 0 u 0 0 1 rho) 1 := by
  intro U hU
  have q0 := hU 2
  rw [s12ColN_1_2] at q0
  have q1 := hU 4
  rw [s12ColN_1_4] at q1
  have q2 := hU 6
  rw [s12ColN_1_6] at q2
  have q3 := hU 10
  rw [s12ColN_1_10] at q3
  have q4 := hU 11
  rw [s12ColN_1_11] at q4
  have q5 := hU 12
  rw [s12ColN_1_12] at q5
  have q6 := hU 16
  rw [s12ColN_1_16] at q6
  have q7 := hU 17
  rw [s12ColN_1_17] at q7
  have q8 := hU 18
  rw [s12ColN_1_18] at q8
  have q9 := hU 19
  rw [s12ColN_1_19] at q9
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
    linear_combination (1 : K) * q0 + ((1 + rho) : K) * q1 + (((-1) * rho) : K) * q9 + (((-1) * rho) : K) * q10 + (((-1) + ((-2) * rho)) : K) * q11
  · show U 1 = 0
    linear_combination (1 : K) * q2
  · show U 2 = 0
    linear_combination (1 : K) * q3
  · show U 3 = 0
    linear_combination (1 : K) * q4
  · show U 4 = 0
    linear_combination (((-1) * u) : K) * q1 + (1 : K) * q5 + (u : K) * q11
  · show U 5 = 0
    linear_combination ((-1) : K) * q1 + (1 : K) * q11 + (1 : K) * q14
  · show U 6 = 0
    linear_combination (((-1) * rho) : K) * q1 + (rho : K) * q11 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q8 + (((-1) * rho) : K) * q10 + (((-1) * rho) : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q7 + (((-1) * rho) : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    linear_combination (1 : K) * q1 + ((-1) : K) * q11
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination (1 : K) * q9

private theorem s12L1133m_onto2 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu (((-1) + ((-1) * rho))) rho 1 0 0 0 0 u 0 0 1 rho) 2 := by
  intro U hU
  have q0 := hU 3
  rw [s12ColN_2_3] at q0
  have q1 := hU 4
  rw [s12ColN_2_4] at q1
  have q2 := hU 7
  rw [s12ColN_2_7] at q2
  have q3 := hU 10
  rw [s12ColN_2_10] at q3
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
    exact (mul_eq_zero.mp (show rho * (U 0) = 0 by linear_combination (rho : K) * q0 + (((-1) * (rho ^ 2)) : K) * q1 + ((-1) : K) * q7 + ((-1) : K) * q8)).resolve_left hr
  · show U 1 = 0
    linear_combination (1 : K) * q2
  · show U 2 = 0
    linear_combination (1 : K) * q3
  · show U 3 = 0
    linear_combination (1 : K) * q4
  · show U 4 = 0
    linear_combination (1 : K) * q5
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (((-1) * rho) : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    exact (mul_eq_zero.mp (show rho * (U 8) = 0 by linear_combination (((-1) * (rho ^ 2)) : K) * q1 + ((-1) : K) * q8 + (rho : K) * q10 + ((rho ^ 2) : K) * q13)).resolve_left hr
  · show U 9 = 0
    exact (mul_eq_zero.mp (show rho * (U 9) = 0 by linear_combination ((-1) : K) * q7 + (rho : K) * q9)).resolve_left hr
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    linear_combination (1 : K) * q13
  · show U 12 = 0
    linear_combination (1 : K) * q1 + ((-1) : K) * q13
  · show U 13 = 0
    exact (mul_eq_zero.mp (show rho * (U 13) = 0 by linear_combination (1 : K) * q8)).resolve_left hr
  · show U 14 = 0
    exact (mul_eq_zero.mp (show rho * (U 14) = 0 by linear_combination (1 : K) * q7)).resolve_left hr

private theorem s12L1133m_onto3 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu (((-1) + ((-1) * rho))) rho 1 0 0 0 0 u 0 0 1 rho) 3 := by
  intro U hU
  have q0 := hU 2
  rw [s12ColN_3_2] at q0
  have q1 := hU 3
  rw [s12ColN_3_3] at q1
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
  have q10 := hU 21
  rw [s12ColN_3_21] at q10
  have q11 := hU 22
  rw [s12ColN_3_22] at q11
  have q12 := hU 23
  rw [s12ColN_3_23] at q12
  have q13 := hU 24
  rw [s12ColN_3_24] at q13
  have q14 := hU 25
  rw [s12ColN_3_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    exact (mul_eq_zero.mp (show (rho ^ 3) * (U 0) = 0 by linear_combination (rho : K) * q0 + (((-1) * (rho ^ 2)) : K) * q1 + ((rho ^ 3) : K) * q2 + ((((-1) * rho) + ((-1) * (rho ^ 2))) : K) * q8 + ((1 + rho) : K) * q12)).resolve_left (pow_ne_zero 3 hr)
  · show U 1 = 0
    exact (mul_eq_zero.mp (show (rho ^ 2) * (U 1) = 0 by linear_combination (((-1) * rho * u) : K) * q0 + ((rho ^ 2) : K) * q3 + ((rho * u) : K) * q8 + ((((-1) * u) + ((-1) * rho * u)) : K) * q12)).resolve_left (pow_ne_zero 2 hr)
  · show U 2 = 0
    linear_combination (1 : K) * q4
  · show U 3 = 0
    linear_combination (1 : K) * q5
  · show U 4 = 0
    linear_combination (1 : K) * q6
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    exact (mul_eq_zero.mp (show rho * (U 6) = 0 by linear_combination ((-1) : K) * q12 + (rho : K) * q13)).resolve_left hr
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    exact (mul_eq_zero.mp (show (rho ^ 3) * (U 8) = 0 by linear_combination (rho : K) * q0 + (((-1) * (rho ^ 2)) : K) * q1 + ((((-1) * rho) + ((-1) * (rho ^ 2))) : K) * q8 + ((rho ^ 3) : K) * q10 + ((1 + rho + (rho ^ 2)) : K) * q12)).resolve_left (pow_ne_zero 3 hr)
  · show U 9 = 0
    exact (mul_eq_zero.mp (show (rho ^ 2) * (U 9) = 0 by linear_combination (((-1) * rho) : K) * q0 + (rho : K) * q8 + ((rho ^ 2) : K) * q9 + (((-1) + ((-1) * rho)) : K) * q12)).resolve_left (pow_ne_zero 2 hr)
  · show U 10 = 0
    exact (mul_eq_zero.mp (show rho * (U 10) = 0 by linear_combination (((-1) * rho) : K) * q0 + (rho : K) * q7 + (rho : K) * q8 + (((-1) + ((-1) * rho)) : K) * q12)).resolve_left hr
  · show U 11 = 0
    exact (mul_eq_zero.mp (show rho * (U 11) = 0 by linear_combination (1 : K) * q12)).resolve_left hr
  · show U 12 = 0
    exact (mul_eq_zero.mp (show (rho ^ 3) * (U 12) = 0 by linear_combination (((-1) * rho) : K) * q0 + ((rho ^ 2) : K) * q1 + (rho : K) * q8 + (((-1) + ((-1) * rho) + ((-1) * (rho ^ 2))) : K) * q12)).resolve_left (pow_ne_zero 3 hr)
  · show U 13 = 0
    exact (mul_eq_zero.mp (show rho * (U 13) = 0 by linear_combination (1 : K) * q8)).resolve_left hr
  · show U 14 = 0
    exact (mul_eq_zero.mp (show (rho ^ 2) * (U 14) = 0 by linear_combination (rho : K) * q0 + (((-1) * rho) : K) * q8 + ((1 + rho) : K) * q12)).resolve_left (pow_ne_zero 2 hr)

private theorem s12L1133m_clos (u rho : K) (hr : rho ≠ 0) (hu : u ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu (((-1) + ((-1) * rho))) rho 1 0 0 0 0 u 0 0 1 rho) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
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
  have p4 : ∀ U ∈ W, (u : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((8 : Fin 26), (((-1) * rho) : K)), ((17 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_8, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_8, s12ColN_1_17] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((4 : Fin 26), (((-1) * u) : K)), ((12 : Fin 26), (1 : K)), ((21 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4, s12ColN_2_12, s12ColN_2_21]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_4, s12ColN_1_12, s12ColN_1_21] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 4 + (u : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (((-1) * u) : K) * U 0 + ((u + (u * (rho ^ 2)) + (2 * rho * u)) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (((-1) * u) : K)), ((3 : Fin 26), ((rho * u) : K)), ((4 : Fin 26), ((rho * u) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_4]
        linear_combination ((((-1) * rho) + ((-1) * (rho ^ 2))) : K) * p5 U' hU' + ((rho + (rho ^ 2)) : K) * p6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_3, s12ColN_1_4] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (((-1) * u) : K) * U 0 + (u : K) * U 8 + ((u + (rho * u)) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((2 : Fin 26), (((-1) * u) : K)), ((8 : Fin 26), (rho : K)), ((18 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_8, s12ColN_2_18]
        linear_combination (((-1) + ((-1) * rho)) : K) * p5 U' hU' + ((1 + rho) : K) * p6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_8, s12ColN_1_18] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (u : K) * U 8 + ((rho * u) : K) * U 11 + ((rho * u) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((4 : Fin 26), ((rho * u) : K)), ((9 : Fin 26), (((-1) * rho) : K)), ((18 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4, s12ColN_2_9, s12ColN_2_18]
        linear_combination (((-1) * rho) : K) * p5 U' hU' + (rho : K) * p6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_4, s12ColN_1_9, s12ColN_1_18] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (u : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((20 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_20]
        linear_combination (((rho ^ 2) + (2 * rho)) : K) * p5 U' hU' + ((((-1) * (rho ^ 2)) + ((-2) * rho)) : K) * p6 U' hU' + (1 : K) * p9 U' hU' + ((-1) : K) * p10 U' hU' + (1 : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_20] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (u : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((8 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_8]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_8] at key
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
    exact (mul_eq_zero.mp (show u * (U 0) = 0 by linear_combination (((-1) + ((-1) * (rho ^ 2)) + ((-2) * rho)) : K) * q5 + ((1 + (rho ^ 2) + (2 * rho)) : K) * q6 + ((-1) : K) * q9)).resolve_left hu
  · show U 1 = 0
    linear_combination (1 : K) * q3
  · show U 2 = 0
    linear_combination (1 : K) * q0
  · show U 3 = 0
    linear_combination (1 : K) * q1
  · show U 4 = 0
    linear_combination (1 : K) * q5
  · show U 5 = 0
    exact (mul_eq_zero.mp (show u * (U 5) = 0 by linear_combination (1 : K) * q5 + ((-1) : K) * q6 + (u : K) * q8)).resolve_left hu
  · show U 6 = 0
    exact (mul_eq_zero.mp (show u * (U 6) = 0 by linear_combination (rho : K) * q5 + (((-1) * rho) : K) * q6 + (u : K) * q7)).resolve_left hu
  · show U 7 = 0
    linear_combination (1 : K) * q2
  · show U 8 = 0
    exact (mul_eq_zero.mp (show u * (U 8) = 0 by linear_combination ((((-1) * rho) + ((-1) * (rho ^ 2))) : K) * q5 + ((rho + (rho ^ 2)) : K) * q6 + ((-1) : K) * q9 + (1 : K) * q10)).resolve_left hu
  · show U 9 = 0
    exact (mul_eq_zero.mp (show u * (U 9) = 0 by linear_combination (1 : K) * q4)).resolve_left hu
  · show U 10 = 0
    linear_combination (1 : K) * q12
  · show U 11 = 0
    exact (mul_eq_zero.mp (show u * (U 11) = 0 by linear_combination ((-1) : K) * q5 + (1 : K) * q6)).resolve_left hu
  · show U 12 = 0
    exact (mul_eq_zero.mp (show (rho * u) * (U 12) = 0 by linear_combination (((rho ^ 2) + (2 * rho)) : K) * q5 + ((((-1) * (rho ^ 2)) + ((-2) * rho)) : K) * q6 + (1 : K) * q9 + ((-1) : K) * q10 + (1 : K) * q11)).resolve_left (mul_ne_zero hr hu)
  · show U 13 = 0
    exact (mul_eq_zero.mp (show u * (U 13) = 0 by linear_combination (1 : K) * q13)).resolve_left hu
  · show U 14 = 0
    exact (mul_eq_zero.mp (show u * (U 14) = 0 by linear_combination (1 : K) * q14)).resolve_left hu

private theorem s12L1133z_clos (rho : K) (hr : rho ≠ 0) (hr1 : (1 + rho) ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu (((-1) + ((-1) * rho))) rho 1 0 0 0 0 0 0 0 1 rho) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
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
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((4 : Fin 26), ((-1) : K)), ((21 : Fin 26), (1 : K)), ((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4, s12ColN_2_21, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_4, s12ColN_1_21, s12ColN_1_24] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p8 : ∀ U ∈ W, ((-1) : K) * U 0 + ((1 + (rho ^ 2) + (2 * rho)) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), ((-1) : K)), ((3 : Fin 26), (rho : K)), ((4 : Fin 26), (rho : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_4]
        linear_combination ((((-1) * rho) + ((-1) * (rho ^ 2))) : K) * p5 U' hU' + ((rho + (rho ^ 2)) : K) * p6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_3, s12ColN_1_4] at key
    linear_combination key
  have p9 : ∀ U ∈ W, ((1 + ((-1) * (rho ^ 2))) : K) * U 0 + (((-1) + ((-1) * rho)) : K) * U 11 + ((rho + (rho ^ 2)) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (((-1) * (rho ^ 2)) : K)), ((2 : Fin 26), ((1 + ((-1) * (rho ^ 2))) : K)), ((3 : Fin 26), ((((-1) * rho) + ((-1) * (rho ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_3]
        linear_combination ((1 + (rho ^ 4) + (2 * rho) + (3 * (rho ^ 2)) + (3 * (rho ^ 3))) : K) * p5 U' hU' + (((-1) + ((-1) * (rho ^ 4)) + ((-3) * (rho ^ 2)) + ((-3) * (rho ^ 3)) + ((-2) * rho)) : K) * p6 U' hU' + ((rho + (rho ^ 2)) : K) * p8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p11 : ∀ U ∈ W, ((1 + rho) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((20 : Fin 26), ((1 + rho) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_20]
        linear_combination ((rho + ((-1) * (rho ^ 4)) + ((-2) * (rho ^ 3))) : K) * p5 U' hU' + (((rho ^ 4) + ((-1) * rho) + (2 * (rho ^ 3))) : K) * p6 U' hU' + ((1 + ((-1) * (rho ^ 2))) : K) * p8 U' hU' + (1 : K) * p9 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_20] at key
    linear_combination key
  have p12 : ∀ U ∈ W, ((1 + rho) : K) * U 8 + ((rho + (rho ^ 2)) : K) * U 12 + ((rho + (rho ^ 2)) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((18 : Fin 26), ((1 + rho) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_18]
        linear_combination (rho : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_18] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (((-1) + ((-1) * rho)) : K) * U 9 + ((rho + (rho ^ 2)) : K) * U 12 + ((rho + (rho ^ 2)) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (((-1) * rho) : K)), ((17 : Fin 26), (((-1) + ((-1) * rho)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_17]
        linear_combination ((rho + ((-1) * (rho ^ 4)) + ((-2) * (rho ^ 3))) : K) * p5 U' hU' + (((rho ^ 4) + ((-1) * rho) + (2 * (rho ^ 3))) : K) * p6 U' hU' + ((1 + ((-1) * (rho ^ 2))) : K) * p8 U' hU' + (1 : K) * p9 U' hU' + (rho : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_17] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (1 : K) * U 9 + (rho : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_17] at key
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
    linear_combination (((-1) + ((-1) * (rho ^ 2)) + ((-2) * rho)) : K) * q5 + ((1 + (rho ^ 2) + (2 * rho)) : K) * q6 + ((-1) : K) * q8
  · show U 1 = 0
    linear_combination (1 : K) * q4
  · show U 2 = 0
    linear_combination (1 : K) * q0
  · show U 3 = 0
    linear_combination (1 : K) * q1
  · show U 4 = 0
    linear_combination (1 : K) * q2
  · show U 5 = 0
    linear_combination (1 : K) * q5
  · show U 6 = 0
    linear_combination (rho : K) * q5 + (((-1) * rho) : K) * q6 + (1 : K) * q7
  · show U 7 = 0
    linear_combination (1 : K) * q3
  · show U 8 = 0
    exact (mul_eq_zero.mp (show (1 + rho) * (U 8) = 0 by linear_combination (((rho ^ 4) + ((-1) * rho) + (2 * (rho ^ 3))) : K) * q5 + ((rho + ((-1) * (rho ^ 4)) + ((-2) * (rho ^ 3))) : K) * q6 + (((-1) + (rho ^ 2)) : K) * q8 + ((-1) : K) * q9 + (((-1) * rho) : K) * q11 + (1 : K) * q12)).resolve_left hr1
  · show U 9 = 0
    exact (mul_eq_zero.mp (show (1 + rho) * (U 9) = 0 by linear_combination ((rho + ((-1) * (rho ^ 4)) + ((-2) * (rho ^ 3))) : K) * q5 + (((rho ^ 4) + ((-1) * rho) + (2 * (rho ^ 3))) : K) * q6 + ((1 + ((-1) * (rho ^ 2))) : K) * q8 + (1 : K) * q9 + (rho : K) * q11 + ((-1) : K) * q13)).resolve_left hr1
  · show U 10 = 0
    linear_combination (1 : K) * q10
  · show U 11 = 0
    linear_combination ((-1) : K) * q5 + (1 : K) * q6
  · show U 12 = 0
    exact (mul_eq_zero.mp (show (rho * (1 + rho)) * (U 12) = 0 by linear_combination ((rho + ((-1) * (rho ^ 4)) + ((-2) * (rho ^ 3))) : K) * q5 + (((rho ^ 4) + ((-1) * rho) + (2 * (rho ^ 3))) : K) * q6 + ((1 + ((-1) * (rho ^ 2))) : K) * q8 + (1 : K) * q9)).resolve_left (mul_ne_zero hr hr1)
  · show U 13 = 0
    exact (mul_eq_zero.mp (show (1 + rho) * (U 13) = 0 by linear_combination (1 : K) * q11)).resolve_left hr1
  · show U 14 = 0
    exact (mul_eq_zero.mp (show (rho * (1 + rho)) * (U 14) = 0 by linear_combination (((rho ^ 4) + ((-1) * rho) + (2 * (rho ^ 3))) : K) * q5 + ((rho + ((-1) * (rho ^ 4)) + ((-2) * (rho ^ 3))) : K) * q6 + (((-1) + (rho ^ 2)) : K) * q8 + ((-1) : K) * q9 + (((-1) * rho) : K) * q11 + (1 : K) * q13 + ((1 + rho) : K) * q14)).resolve_left (mul_ne_zero hr hr1)

private theorem s12L1158m_onto1 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 0 0 1 u 0 0 1 rho) 1 := by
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
  have q6 := hU 16
  rw [s12ColN_1_16] at q6
  have q7 := hU 17
  rw [s12ColN_1_17] at q7
  have q8 := hU 18
  rw [s12ColN_1_18] at q8
  have q9 := hU 19
  rw [s12ColN_1_19] at q9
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
    linear_combination (1 : K) * q2 + ((-1) : K) * q9 + ((-1) : K) * q10
  · show U 3 = 0
    linear_combination (1 : K) * q3 + ((-1) : K) * q11
  · show U 4 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q5
  · show U 5 = 0
    linear_combination ((-1) : K) * q5 + (1 : K) * q14
  · show U 6 = 0
    linear_combination (((-1) * rho) : K) * q5 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q8 + (((-1) * rho) : K) * q10 + (((-1) * rho) : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q7 + (((-1) * rho) : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    linear_combination (1 : K) * q5
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination (1 : K) * q9

private theorem s12L1158m_onto2 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 0 0 1 u 0 0 1 rho) 2 := by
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
  have q5 := hU 16
  rw [s12ColN_2_16] at q5
  have q6 := hU 17
  rw [s12ColN_2_17] at q6
  have q7 := hU 18
  rw [s12ColN_2_18] at q7
  have q8 := hU 19
  rw [s12ColN_2_19] at q8
  have q9 := hU 20
  rw [s12ColN_2_20] at q9
  have q10 := hU 21
  rw [s12ColN_2_21] at q10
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
    exact (mul_eq_zero.mp (show rho * (U 2) = 0 by linear_combination (rho : K) * q2 + ((-1) : K) * q6 + ((-1) : K) * q7)).resolve_left hr
  · show U 3 = 0
    linear_combination (1 : K) * q3 + ((-1) : K) * q10 + ((-1) : K) * q13
  · show U 4 = 0
    linear_combination (1 : K) * q4
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (((-1) * rho) : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    exact (mul_eq_zero.mp (show rho * (U 8) = 0 by linear_combination ((-1) : K) * q7 + (rho : K) * q9 + (((-1) * (rho ^ 2)) : K) * q10)).resolve_left hr
  · show U 9 = 0
    exact (mul_eq_zero.mp (show rho * (U 9) = 0 by linear_combination ((-1) : K) * q6 + (rho : K) * q8)).resolve_left hr
  · show U 10 = 0
    linear_combination (1 : K) * q5
  · show U 11 = 0
    linear_combination (1 : K) * q13
  · show U 12 = 0
    linear_combination (1 : K) * q10
  · show U 13 = 0
    exact (mul_eq_zero.mp (show rho * (U 13) = 0 by linear_combination (1 : K) * q7)).resolve_left hr
  · show U 14 = 0
    exact (mul_eq_zero.mp (show rho * (U 14) = 0 by linear_combination (1 : K) * q6)).resolve_left hr

private theorem s12L1158m_onto3 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 0 0 1 u 0 0 1 rho) 3 := by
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
  have q5 := hU 15
  rw [s12ColN_3_15] at q5
  have q6 := hU 17
  rw [s12ColN_3_17] at q6
  have q7 := hU 18
  rw [s12ColN_3_18] at q7
  have q8 := hU 19
  rw [s12ColN_3_19] at q8
  have q9 := hU 20
  rw [s12ColN_3_20] at q9
  have q10 := hU 21
  rw [s12ColN_3_21] at q10
  have q11 := hU 22
  rw [s12ColN_3_22] at q11
  have q12 := hU 23
  rw [s12ColN_3_23] at q12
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
    exact (mul_eq_zero.mp (show rho * (U 2) = 0 by linear_combination (rho : K) * q3 + ((-1) : K) * q7)).resolve_left hr
  · show U 3 = 0
    exact (mul_eq_zero.mp (show rho * (U 3) = 0 by linear_combination (rho : K) * q4 + ((-1) : K) * q9 + ((-1) : K) * q12)).resolve_left hr
  · show U 4 = 0
    linear_combination (1 : K) * q5
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    exact (mul_eq_zero.mp (show rho * (U 6) = 0 by linear_combination ((-1) : K) * q12 + (rho : K) * q13)).resolve_left hr
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    exact (mul_eq_zero.mp (show rho * (U 8) = 0 by linear_combination ((-1) : K) * q7 + ((-1) : K) * q9 + (rho : K) * q10)).resolve_left hr
  · show U 9 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q8
  · show U 10 = 0
    linear_combination (((-1) * rho) : K) * q2 + (1 : K) * q6
  · show U 11 = 0
    exact (mul_eq_zero.mp (show rho * (U 11) = 0 by linear_combination (1 : K) * q12)).resolve_left hr
  · show U 12 = 0
    exact (mul_eq_zero.mp (show rho * (U 12) = 0 by linear_combination (1 : K) * q9)).resolve_left hr
  · show U 13 = 0
    exact (mul_eq_zero.mp (show rho * (U 13) = 0 by linear_combination (1 : K) * q7)).resolve_left hr
  · show U 14 = 0
    linear_combination (1 : K) * q2

private theorem s12L1158m_clos (u rho : K) (hr : rho ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 0 0 1 u 0 0 1 rho) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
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
  have p2 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((19 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_19]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_19] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 9 + (rho : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_17]
        linear_combination (rho : K) * p4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_17] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((14 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_14]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_14] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_24] at key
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
  have p10 : ∀ U ∈ W, ((-1) : K) * U 2 + ((-1) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), ((-1) : K)), ((20 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10, s12ColN_0_20]
        linear_combination ((-1) : K) * p4 U' hU' + (1 : K) * p8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10, s12ColN_1_20] at key
    linear_combination key
  have p11 : ∀ U ∈ W, ((-1) : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), ((-1) : K)), ((21 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_21]
        linear_combination (1 : K) * p9 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_21] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (1 : K) * U 3 + (1 : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (((-1) * rho) : K) * U 2 + (1 : K) * U 8 + (rho : K) * U 12 + (((-1) * rho) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((10 : Fin 26), (((-1) * rho) : K)), ((18 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_10, s12ColN_2_18]
        linear_combination (rho : K) * p10 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10, s12ColN_1_18] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (1 : K) * U 2 + (1 : K) * U 13 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_10]
        linear_combination (1 : K) * p4 U' hU') U hU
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
    linear_combination (1 : K) * q2
  · show U 2 = 0
    linear_combination ((-1) : K) * q4 + ((-1) : K) * q10
  · show U 3 = 0
    linear_combination ((-1) : K) * q11
  · show U 4 = 0
    linear_combination (1 : K) * q6
  · show U 5 = 0
    linear_combination ((-1) : K) * q7 + (1 : K) * q9
  · show U 6 = 0
    linear_combination (((-1) * rho) : K) * q7 + (1 : K) * q8
  · show U 7 = 0
    linear_combination (1 : K) * q1
  · show U 8 = 0
    linear_combination (((-1) * rho) : K) * q10 + (((-1) * rho) : K) * q11 + (((-1) * rho) : K) * q12 + (1 : K) * q13
  · show U 9 = 0
    linear_combination (((-1) * rho) : K) * q4 + (1 : K) * q5
  · show U 10 = 0
    linear_combination (1 : K) * q3
  · show U 11 = 0
    linear_combination (1 : K) * q7
  · show U 12 = 0
    linear_combination (1 : K) * q11 + (1 : K) * q12
  · show U 13 = 0
    linear_combination (1 : K) * q10 + (1 : K) * q14
  · show U 14 = 0
    linear_combination (1 : K) * q4

private theorem s12L1156m_onto1 (u k : K) :
    S03Onto (s12Nu 0 (((-1) * k)) k 0 0 0 1 u 0 0 1 ((-1))) 1 := by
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
  have q6 := hU 16
  rw [s12ColN_1_16] at q6
  have q7 := hU 17
  rw [s12ColN_1_17] at q7
  have q8 := hU 18
  rw [s12ColN_1_18] at q8
  have q9 := hU 19
  rw [s12ColN_1_19] at q9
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
    linear_combination (1 : K) * q0 + (k : K) * q9 + (k : K) * q10 + (k : K) * q11
  · show U 1 = 0
    linear_combination (1 : K) * q1
  · show U 2 = 0
    linear_combination (1 : K) * q2 + ((-1) : K) * q9 + ((-1) : K) * q10
  · show U 3 = 0
    linear_combination (1 : K) * q3 + ((-1) : K) * q11
  · show U 4 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q5
  · show U 5 = 0
    linear_combination ((-1) : K) * q5 + (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q5 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    linear_combination (1 : K) * q5
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination (1 : K) * q9

private theorem s12L1156m_onto2 (u k : K) :
    S03Onto (s12Nu 0 (((-1) * k)) k 0 0 0 1 u 0 0 1 ((-1))) 2 := by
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
  have q5 := hU 16
  rw [s12ColN_2_16] at q5
  have q6 := hU 17
  rw [s12ColN_2_17] at q6
  have q7 := hU 18
  rw [s12ColN_2_18] at q7
  have q8 := hU 19
  rw [s12ColN_2_19] at q8
  have q9 := hU 20
  rw [s12ColN_2_20] at q9
  have q10 := hU 21
  rw [s12ColN_2_21] at q10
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
    linear_combination (1 : K) * q0 + (k : K) * q6 + (k : K) * q7 + (k : K) * q10 + (k : K) * q13
  · show U 1 = 0
    linear_combination (1 : K) * q1
  · show U 2 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q6 + (1 : K) * q7
  · show U 3 = 0
    linear_combination (1 : K) * q3 + ((-1) : K) * q10 + ((-1) : K) * q13
  · show U 4 = 0
    linear_combination (1 : K) * q4
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9 + (1 : K) * q10
  · show U 9 = 0
    linear_combination (1 : K) * q6 + (1 : K) * q8
  · show U 10 = 0
    linear_combination (1 : K) * q5
  · show U 11 = 0
    linear_combination (1 : K) * q13
  · show U 12 = 0
    linear_combination (1 : K) * q10
  · show U 13 = 0
    linear_combination ((-1) : K) * q7
  · show U 14 = 0
    linear_combination ((-1) : K) * q6

private theorem s12L1156m_onto3 (u k : K) :
    S03Onto (s12Nu 0 (((-1) * k)) k 0 0 0 1 u 0 0 1 ((-1))) 3 := by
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
  have q5 := hU 15
  rw [s12ColN_3_15] at q5
  have q6 := hU 17
  rw [s12ColN_3_17] at q6
  have q7 := hU 18
  rw [s12ColN_3_18] at q7
  have q8 := hU 19
  rw [s12ColN_3_19] at q8
  have q9 := hU 20
  rw [s12ColN_3_20] at q9
  have q10 := hU 21
  rw [s12ColN_3_21] at q10
  have q11 := hU 22
  rw [s12ColN_3_22] at q11
  have q12 := hU 23
  rw [s12ColN_3_23] at q12
  have q13 := hU 24
  rw [s12ColN_3_24] at q13
  have q14 := hU 25
  rw [s12ColN_3_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0 + (k : K) * q7 + (k : K) * q9 + (k : K) * q12
  · show U 1 = 0
    linear_combination (1 : K) * q1 + (((-1) * u) : K) * q2
  · show U 2 = 0
    linear_combination (1 : K) * q3 + (1 : K) * q7
  · show U 3 = 0
    linear_combination (1 : K) * q4 + (1 : K) * q9 + (1 : K) * q12
  · show U 4 = 0
    linear_combination (1 : K) * q5
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9 + (1 : K) * q10
  · show U 9 = 0
    linear_combination ((-1) : K) * q2 + (1 : K) * q8
  · show U 10 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q6
  · show U 11 = 0
    linear_combination ((-1) : K) * q12
  · show U 12 = 0
    linear_combination ((-1) : K) * q9
  · show U 13 = 0
    linear_combination ((-1) : K) * q7
  · show U 14 = 0
    linear_combination (1 : K) * q2

private theorem s12L1156m_clos (u k : K) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 (((-1) * k)) k 0 0 0 1 u 0 0 1 ((-1))) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K)), ((4 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_4]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_3, s12ColN_1_4] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((19 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_19]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_19] at key
    linear_combination key
  have p5 : ∀ U ∈ W, ((-1) : K) * U 9 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((17 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_17]
        linear_combination (1 : K) * p4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_17] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((14 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_14]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_14] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_24] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 6 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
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
  have p10 : ∀ U ∈ W, ((-1) : K) * U 2 + ((-1) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), ((-1) : K)), ((20 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10, s12ColN_0_20]
        linear_combination ((-1) : K) * p4 U' hU' + (1 : K) * p8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10, s12ColN_1_20] at key
    linear_combination key
  have p11 : ∀ U ∈ W, ((-1) : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), ((-1) : K)), ((21 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_21]
        linear_combination (1 : K) * p9 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_21] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (1 : K) * U 3 + (1 : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11] at key
    linear_combination key
  have p13 : ∀ U ∈ W, ((-1) : K) * U 2 + ((-1) : K) * U 8 + (1 : K) * U 12 + ((-1) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((10 : Fin 26), ((-1) : K)), ((18 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_10, s12ColN_2_18]
        linear_combination (1 : K) * p10 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10, s12ColN_1_18] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (1 : K) * U 2 + (1 : K) * U 13 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_10]
        linear_combination (1 : K) * p4 U' hU') U hU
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
    linear_combination (1 : K) * q1
  · show U 1 = 0
    linear_combination (1 : K) * q2
  · show U 2 = 0
    linear_combination ((-1) : K) * q4 + ((-1) : K) * q10
  · show U 3 = 0
    linear_combination ((-1) : K) * q11
  · show U 4 = 0
    linear_combination (1 : K) * q6
  · show U 5 = 0
    linear_combination ((-1) : K) * q7 + (1 : K) * q9
  · show U 6 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q8
  · show U 7 = 0
    linear_combination (1 : K) * q0
  · show U 8 = 0
    linear_combination (1 : K) * q10 + (1 : K) * q11 + (1 : K) * q12 + ((-1) : K) * q13
  · show U 9 = 0
    linear_combination (1 : K) * q4 + ((-1) : K) * q5
  · show U 10 = 0
    linear_combination (1 : K) * q3
  · show U 11 = 0
    linear_combination (1 : K) * q7
  · show U 12 = 0
    linear_combination (1 : K) * q11 + (1 : K) * q12
  · show U 13 = 0
    linear_combination (1 : K) * q10 + (1 : K) * q14
  · show U 14 = 0
    linear_combination (1 : K) * q4

private theorem s12L118k_onto1 (u v k : K) (hk : k ≠ 0) :
    S03Onto (s12Nu 0 (((-1) * k)) k 0 (((-1) * u)) u 0 1 (((-1) * v)) v 1 ((-1))) 1 := by
  intro U hU
  have q0 := hU 2
  rw [s12ColN_1_2] at q0
  have q1 := hU 4
  rw [s12ColN_1_4] at q1
  have q2 := hU 6
  rw [s12ColN_1_6] at q2
  have q3 := hU 10
  rw [s12ColN_1_10] at q3
  have q4 := hU 11
  rw [s12ColN_1_11] at q4
  have q5 := hU 12
  rw [s12ColN_1_12] at q5
  have q6 := hU 16
  rw [s12ColN_1_16] at q6
  have q7 := hU 17
  rw [s12ColN_1_17] at q7
  have q8 := hU 18
  rw [s12ColN_1_18] at q8
  have q9 := hU 19
  rw [s12ColN_1_19] at q9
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
    linear_combination (1 : K) * q0 + (k : K) * q9 + (k : K) * q10 + (k : K) * q11
  · show U 1 = 0
    linear_combination (1 : K) * q2 + (((-1) * v) : K) * q9 + (((-1) * v) : K) * q10 + (((-1) * v) : K) * q11
  · show U 2 = 0
    exact (mul_eq_zero.mp (show k * (U 2) = 0 by linear_combination (((-1) * v) : K) * q1 + (k : K) * q3 + ((k * v) : K) * q11)).resolve_left hk
  · show U 3 = 0
    exact (mul_eq_zero.mp (show k * (U 3) = 0 by linear_combination (v : K) * q1 + (k : K) * q4 + (((-1) * k * u) : K) * q9 + (((-1) * k * v) : K) * q11)).resolve_left hk
  · show U 4 = 0
    exact (mul_eq_zero.mp (show k * (U 4) = 0 by linear_combination ((-1) : K) * q1 + (k : K) * q5 + (((-1) * k * u) : K) * q10 + ((k + ((-1) * k * u)) : K) * q11)).resolve_left hk
  · show U 5 = 0
    exact (mul_eq_zero.mp (show k * (U 5) = 0 by linear_combination ((-1) : K) * q1 + (k : K) * q11 + (k : K) * q14)).resolve_left hk
  · show U 6 = 0
    exact (mul_eq_zero.mp (show k * (U 6) = 0 by linear_combination (1 : K) * q1 + (((-1) * k) : K) * q11 + (k : K) * q13)).resolve_left hk
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    exact (mul_eq_zero.mp (show k * (U 11) = 0 by linear_combination (1 : K) * q1 + (((-1) * k) : K) * q11)).resolve_left hk
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination (1 : K) * q9

private theorem s12L118k_onto2 (u v k : K) (hk : k ≠ 0) :
    S03Onto (s12Nu 0 (((-1) * k)) k 0 (((-1) * u)) u 0 1 (((-1) * v)) v 1 ((-1))) 2 := by
  intro U hU
  have q0 := hU 3
  rw [s12ColN_2_3] at q0
  have q1 := hU 4
  rw [s12ColN_2_4] at q1
  have q2 := hU 7
  rw [s12ColN_2_7] at q2
  have q3 := hU 9
  rw [s12ColN_2_9] at q3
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
    linear_combination (1 : K) * q0 + (1 : K) * q1 + (k : K) * q8 + (k : K) * q9
  · show U 1 = 0
    linear_combination (1 : K) * q2 + (((-1) * v) : K) * q3 + (((-1) * v) : K) * q8 + (((-2) * v) : K) * q9
  · show U 2 = 0
    exact (mul_eq_zero.mp (show k * (U 2) = 0 by linear_combination (((-1) * v) : K) * q1 + ((k * v) : K) * q3 + (k : K) * q4 + ((k * v) : K) * q9)).resolve_left hk
  · show U 3 = 0
    linear_combination (1 : K) * q5 + (((-1) * u) : K) * q8
  · show U 4 = 0
    exact (mul_eq_zero.mp (show k * (U 4) = 0 by linear_combination (((-1) * u) : K) * q1 + (k : K) * q6 + (((-1) * k * u) : K) * q9)).resolve_left hk
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    exact (mul_eq_zero.mp (show k * (U 6) = 0 by linear_combination (1 : K) * q1 + (((-1) * k) : K) * q3 + (((-1) * k) : K) * q9 + (k : K) * q13)).resolve_left hk
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q3 + (2 : K) * q9 + (1 : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q10
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    exact (mul_eq_zero.mp (show k * (U 11) = 0 by linear_combination (1 : K) * q1 + (((-1) * k) : K) * q3 + (((-1) * k) : K) * q9)).resolve_left hk
  · show U 12 = 0
    linear_combination (1 : K) * q3 + (1 : K) * q9
  · show U 13 = 0
    linear_combination ((-1) : K) * q9
  · show U 14 = 0
    linear_combination ((-1) : K) * q8

private theorem s12L118k_onto3 (u v k : K) (hk : k ≠ 0) :
    S03Onto (s12Nu 0 (((-1) * k)) k 0 (((-1) * u)) u 0 1 (((-1) * v)) v 1 ((-1))) 3 := by
  intro U hU
  have q0 := hU 3
  rw [s12ColN_3_3] at q0
  have q1 := hU 4
  rw [s12ColN_3_4] at q1
  have q2 := hU 8
  rw [s12ColN_3_8] at q2
  have q3 := hU 9
  rw [s12ColN_3_9] at q3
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
  have q10 := hU 21
  rw [s12ColN_3_21] at q10
  have q11 := hU 22
  rw [s12ColN_3_22] at q11
  have q12 := hU 23
  rw [s12ColN_3_23] at q12
  have q13 := hU 24
  rw [s12ColN_3_24] at q13
  have q14 := hU 25
  rw [s12ColN_3_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q1 + (((-1) * k) : K) * q3 + (k : K) * q12
  · show U 1 = 0
    exact (mul_eq_zero.mp (show k * (U 1) = 0 by linear_combination ((-1) : K) * q0 + (k : K) * q2 + ((((-1) * k) + (k * v)) : K) * q3 + (((-1) * k) : K) * q8 + (k : K) * q12)).resolve_left hk
  · show U 2 = 0
    exact (mul_eq_zero.mp (show k * (U 2) = 0 by linear_combination (((-1) * u) : K) * q0 + (((-1) * k * u) : K) * q3 + (k : K) * q4 + (((-1) * k * u) : K) * q8 + (((k * u) + ((-1) * k * v)) : K) * q12)).resolve_left hk
  · show U 3 = 0
    exact (mul_eq_zero.mp (show k * (U 3) = 0 by linear_combination (u : K) * q0 + ((k * u) : K) * q3 + (k : K) * q5 + ((k * u) : K) * q8 + (((-1) * k * u) : K) * q12)).resolve_left hk
  · show U 4 = 0
    linear_combination (u : K) * q3 + (1 : K) * q6 + (((-1) * u) : K) * q12
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    linear_combination ((-1) : K) * q3 + (1 : K) * q10
  · show U 9 = 0
    exact (mul_eq_zero.mp (show k * (U 9) = 0 by linear_combination ((-1) : K) * q0 + (((-1) * k) : K) * q3 + (((-1) * k) : K) * q8 + (k : K) * q9 + (k : K) * q12)).resolve_left hk
  · show U 10 = 0
    exact (mul_eq_zero.mp (show k * (U 10) = 0 by linear_combination (1 : K) * q0 + (k : K) * q3 + (k : K) * q7 + (k : K) * q8 + (((-1) * k) : K) * q12)).resolve_left hk
  · show U 11 = 0
    linear_combination ((-1) : K) * q12
  · show U 12 = 0
    linear_combination (1 : K) * q3 + (1 : K) * q8
  · show U 13 = 0
    linear_combination ((-1) : K) * q8
  · show U 14 = 0
    exact (mul_eq_zero.mp (show k * (U 14) = 0 by linear_combination (1 : K) * q0 + (k : K) * q3 + (k : K) * q8 + (((-1) * k) : K) * q12)).resolve_left hk

private theorem s12L118k_clos (u v k : K) (hk : k ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 (((-1) * k)) k 0 (((-1) * u)) u 0 1 (((-1) * v)) v 1 ((-1))) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K)), ((4 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_4]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_3, s12ColN_1_4] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (v : K) * U 0 + (k : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((2 : Fin 26), (v : K)), ((6 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_6] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (k : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((4 : Fin 26), ((-1) : K)), ((21 : Fin 26), (k : K)), ((24 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4, s12ColN_2_21, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_4, s12ColN_1_21, s12ColN_1_24] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 2 + (v : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 6 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 3 + (((-1) * v) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (u : K) * U 0 + (k : K) * U 3 + (k : K) * U 4 + ((k + ((-1) * k * v)) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (u : K)), ((11 : Fin 26), (k : K)), ((12 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_11, s12ColN_0_12]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_11, s12ColN_1_12] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (k : K) * U 9 + ((k * v) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((4 : Fin 26), (v : K)), ((8 : Fin 26), (k : K)), ((17 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4, s12ColN_2_8, s12ColN_2_17]
        linear_combination (((-1) * v) : K) * p3 U' hU' + ((k * v) : K) * p4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_4, s12ColN_1_8, s12ColN_1_17] at key
    linear_combination key
  have p10 : ∀ U ∈ W, ((-1) : K) * U 0 + (k : K) * U 8 + (k : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((2 : Fin 26), ((-1) : K)), ((17 : Fin 26), (k : K)), ((18 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_17, s12ColN_2_18]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_17, s12ColN_1_18] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (((-1) * k) : K) * U 8 + (k : K) * U 11 + (k : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((4 : Fin 26), (1 : K)), ((9 : Fin 26), (((-1) * k) : K)), ((18 : Fin 26), (((-1) * k) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4, s12ColN_2_9, s12ColN_2_18]
        linear_combination ((-1) : K) * p3 U' hU' + (k : K) * p4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_4, s12ColN_1_9, s12ColN_1_18] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (((-1) * k) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((20 : Fin 26), (((-1) * k) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_20]
        linear_combination (1 : K) * p1 U' hU' + ((1 + ((-1) * v)) : K) * p3 U' hU' + ((((-1) * k) + (k * v)) : K) * p4 U' hU' + ((-1) : K) * p9 U' hU' + (1 : K) * p10 U' hU' + (1 : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_20] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (((-1) * k * v) : K) * U 12 + (k : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((8 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_8]
        linear_combination (((-1) * v) : K) * p1 U' hU' + (((v ^ 2) + ((-1) * v)) : K) * p3 U' hU' + (((k * v) + ((-1) * k * (v ^ 2))) : K) * p4 U' hU' + (v : K) * p9 U' hU' + (((-1) * v) : K) * p10 U' hU' + (((-1) * v) : K) * p11 U' hU' + (v : K) * p13 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_8] at key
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
    linear_combination (1 : K) * q1
  · show U 1 = 0
    exact (mul_eq_zero.mp (show k * (U 1) = 0 by linear_combination (((-1) * v) : K) * q1 + (1 : K) * q2)).resolve_left hk
  · show U 2 = 0
    exact (mul_eq_zero.mp (show k * (U 2) = 0 by linear_combination (v : K) * q3 + (((-1) * k * v) : K) * q4 + (k : K) * q5)).resolve_left hk
  · show U 3 = 0
    exact (mul_eq_zero.mp (show k * (U 3) = 0 by linear_combination (((-1) * v) : K) * q3 + ((k * v) : K) * q4 + (k : K) * q7)).resolve_left hk
  · show U 4 = 0
    exact (mul_eq_zero.mp (show k * (U 4) = 0 by linear_combination (((-1) * u) : K) * q1 + (1 : K) * q3 + (((-1) * k) : K) * q4 + (((-1) * k) : K) * q7 + (1 : K) * q8)).resolve_left hk
  · show U 5 = 0
    exact (mul_eq_zero.mp (show k * (U 5) = 0 by linear_combination (1 : K) * q3)).resolve_left hk
  · show U 6 = 0
    exact (mul_eq_zero.mp (show k * (U 6) = 0 by linear_combination ((-1) : K) * q3 + (k : K) * q4 + (k : K) * q6)).resolve_left hk
  · show U 7 = 0
    linear_combination (1 : K) * q0
  · show U 8 = 0
    exact (mul_eq_zero.mp (show k * (U 8) = 0 by linear_combination (1 : K) * q1 + (((-1) * v) : K) * q3 + ((k * v) : K) * q4 + ((-1) : K) * q9 + (1 : K) * q10)).resolve_left hk
  · show U 9 = 0
    exact (mul_eq_zero.mp (show k * (U 9) = 0 by linear_combination (v : K) * q3 + (((-1) * k * v) : K) * q4 + (1 : K) * q9)).resolve_left hk
  · show U 10 = 0
    linear_combination (1 : K) * q12
  · show U 11 = 0
    exact (mul_eq_zero.mp (show k * (U 11) = 0 by linear_combination ((-1) : K) * q3 + (k : K) * q4)).resolve_left hk
  · show U 12 = 0
    exact (mul_eq_zero.mp (show k * (U 12) = 0 by linear_combination (1 : K) * q1 + ((1 + ((-1) * v)) : K) * q3 + ((((-1) * k) + (k * v)) : K) * q4 + ((-1) : K) * q9 + (1 : K) * q10 + (1 : K) * q11)).resolve_left hk
  · show U 13 = 0
    exact (mul_eq_zero.mp (show k * (U 13) = 0 by linear_combination ((-1) : K) * q13)).resolve_left hk
  · show U 14 = 0
    exact (mul_eq_zero.mp (show k * (U 14) = 0 by linear_combination (v : K) * q1 + ((v + ((-1) * (v ^ 2))) : K) * q3 + (((k * (v ^ 2)) + ((-1) * k * v)) : K) * q4 + (((-1) * v) : K) * q9 + (v : K) * q10 + (v : K) * q11 + (1 : K) * q14)).resolve_left hk

private theorem s12L118uv_onto1 (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 (((-1) * u)) u 0 1 (((-1) * v)) v 1 ((-1))) 1 := by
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
    exact (mul_eq_zero.mp (show u * (U 1) = 0 by linear_combination (u : K) * q1 + (v : K) * q5 + (((-1) * u * v) : K) * q10 + (((-1) * u * v) : K) * q11)).resolve_left hu
  · show U 2 = 0
    exact (mul_eq_zero.mp (show u * (U 2) = 0 by linear_combination (u : K) * q2 + (v : K) * q6 + ((u * v) : K) * q11)).resolve_left hu
  · show U 3 = 0
    exact (mul_eq_zero.mp (show u * (U 3) = 0 by linear_combination (u : K) * q3 + (u : K) * q5 + (((-1) * v) : K) * q6 + (((-1) * u * v) : K) * q11)).resolve_left hu
  · show U 4 = 0
    exact (mul_eq_zero.mp (show u * (U 4) = 0 by linear_combination (u : K) * q4 + (1 : K) * q6 + (((-1) * (u ^ 2)) : K) * q10 + ((u + ((-1) * (u ^ 2))) : K) * q11)).resolve_left hu
  · show U 5 = 0
    exact (mul_eq_zero.mp (show u * (U 5) = 0 by linear_combination (1 : K) * q6 + (u : K) * q11 + (u : K) * q14)).resolve_left hu
  · show U 6 = 0
    exact (mul_eq_zero.mp (show u * (U 6) = 0 by linear_combination ((-1) : K) * q6 + (((-1) * u) : K) * q11 + (u : K) * q13)).resolve_left hu
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q9 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    exact (mul_eq_zero.mp (show u * (U 9) = 0 by linear_combination ((-1) : K) * q5 + (u : K) * q8)).resolve_left hu
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    exact (mul_eq_zero.mp (show u * (U 11) = 0 by linear_combination ((-1) : K) * q6 + (((-1) * u) : K) * q11)).resolve_left hu
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    exact (mul_eq_zero.mp (show u * (U 14) = 0 by linear_combination ((-1) : K) * q5)).resolve_left hu

private theorem s12L118uv_onto2 (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 (((-1) * u)) u 0 1 (((-1) * v)) v 1 ((-1))) 2 := by
  intro U hU
  have q0 := hU 3
  rw [s12ColN_2_3] at q0
  have q1 := hU 7
  rw [s12ColN_2_7] at q1
  have q2 := hU 10
  rw [s12ColN_2_10] at q2
  have q3 := hU 11
  rw [s12ColN_2_11] at q3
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
    linear_combination (1 : K) * q1 + (((-1) * v) : K) * q7 + (((-1) * v) : K) * q8 + (((-1) * v) : K) * q11
  · show U 2 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q3 + (u : K) * q7
  · show U 3 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q7
  · show U 4 = 0
    exact (mul_eq_zero.mp (show v * (U 4) = 0 by linear_combination (u : K) * q3 + (v : K) * q5 + ((u ^ 2) : K) * q7 + (((-1) * u * v) : K) * q8 + (((-1) * u * v) : K) * q11)).resolve_left hv
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    exact (mul_eq_zero.mp (show v * (U 6) = 0 by linear_combination ((-1) : K) * q3 + (((-1) * u) : K) * q7 + (v : K) * q13)).resolve_left hv
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    exact (mul_eq_zero.mp (show v * (U 11) = 0 by linear_combination ((-1) : K) * q3 + (((-1) * u) : K) * q7)).resolve_left hv
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination ((-1) : K) * q8
  · show U 14 = 0
    linear_combination ((-1) : K) * q7

private theorem s12L118uv_onto3 (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 (((-1) * u)) u 0 1 (((-1) * v)) v 1 ((-1))) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 6
  rw [s12ColN_3_6] at q1
  have q2 := hU 8
  rw [s12ColN_3_8] at q2
  have q3 := hU 11
  rw [s12ColN_3_11] at q3
  have q4 := hU 13
  rw [s12ColN_3_13] at q4
  have q5 := hU 15
  rw [s12ColN_3_15] at q5
  have q6 := hU 17
  rw [s12ColN_3_17] at q6
  have q7 := hU 18
  rw [s12ColN_3_18] at q7
  have q8 := hU 19
  rw [s12ColN_3_19] at q8
  have q9 := hU 20
  rw [s12ColN_3_20] at q9
  have q10 := hU 21
  rw [s12ColN_3_21] at q10
  have q11 := hU 22
  rw [s12ColN_3_22] at q11
  have q12 := hU 23
  rw [s12ColN_3_23] at q12
  have q13 := hU 24
  rw [s12ColN_3_24] at q13
  have q14 := hU 25
  rw [s12ColN_3_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    exact (mul_eq_zero.mp (show v * (U 1) = 0 by linear_combination ((-1) : K) * q1 + (v : K) * q2 + ((((-1) * v) + ((-1) * (v ^ 2))) : K) * q7 + (((-1) * (v ^ 2)) : K) * q9)).resolve_left hv
  · show U 2 = 0
    exact (mul_eq_zero.mp (show v * (U 2) = 0 by linear_combination (((-1) * u) : K) * q1 + (v : K) * q3 + (((-1) * u * v) : K) * q7 + (((-1) * (v ^ 2)) : K) * q12)).resolve_left hv
  · show U 3 = 0
    exact (mul_eq_zero.mp (show v * (U 3) = 0 by linear_combination (u : K) * q1 + (v : K) * q4 + ((u * v) : K) * q7)).resolve_left hv
  · show U 4 = 0
    linear_combination (1 : K) * q5 + (((-1) * u) : K) * q7 + (((-1) * u) : K) * q9 + (((-1) * u) : K) * q12
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9 + (1 : K) * q10
  · show U 9 = 0
    exact (mul_eq_zero.mp (show v * (U 9) = 0 by linear_combination ((-1) : K) * q1 + (((-1) * v) : K) * q7 + (v : K) * q8)).resolve_left hv
  · show U 10 = 0
    exact (mul_eq_zero.mp (show v * (U 10) = 0 by linear_combination (1 : K) * q1 + (v : K) * q6 + (v : K) * q7)).resolve_left hv
  · show U 11 = 0
    linear_combination ((-1) : K) * q12
  · show U 12 = 0
    linear_combination ((-1) : K) * q9
  · show U 13 = 0
    linear_combination ((-1) : K) * q7
  · show U 14 = 0
    exact (mul_eq_zero.mp (show v * (U 14) = 0 by linear_combination (1 : K) * q1 + (v : K) * q7)).resolve_left hv

private theorem s12L118uv_clos (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 (((-1) * u)) u 0 1 (((-1) * v)) v 1 ((-1))) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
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
  have p2 : ∀ U ∈ W, (1 : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((8 : Fin 26), (1 : K)), ((17 : Fin 26), (1 : K)), ((21 : Fin 26), (v : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_8, s12ColN_2_17, s12ColN_2_21]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_8, s12ColN_1_17, s12ColN_1_21] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (u : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), (1 : K)), ((21 : Fin 26), (u : K)), ((24 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_15, s12ColN_2_21, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_15, s12ColN_1_21, s12ColN_1_24] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 2 + (v : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 6 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 3 + (((-1) * v) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 4 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_14, s12ColN_0_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_14, s12ColN_1_15] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (u : K) * U 4 + ((u ^ 2) : K) * U 8 + (u : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (u : K)), ((18 : Fin 26), ((u ^ 2) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        linear_combination ((-1) : K) * p3 U' hU' + (u : K) * p4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p10 : ∀ U ∈ W, ((u ^ 2) : K) * U 1 + (((-1) * u * v) : K) * U 3 + (((-1) * u * v) : K) * U 4 + (((u * (v ^ 2)) + ((-1) * u * v)) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), ((u ^ 2) : K)), ((11 : Fin 26), (((-1) * u * v) : K)), ((12 : Fin 26), (((-1) * u * v) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6, s12ColN_2_11, s12ColN_2_12]
        linear_combination ((v + ((-1) * (v ^ 2))) : K) * p3 U' hU' + (((u * (v ^ 2)) + ((-1) * u * v)) : K) * p4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6, s12ColN_1_11, s12ColN_1_12] at key
    linear_combination key
  have p11 : ∀ U ∈ W, ((2 * u) : K) * U 4 + (((u ^ 2) + (2 * u)) : K) * U 11 + ((u ^ 2) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((9 : Fin 26), (((-1) * (u ^ 2)) : K)), ((12 : Fin 26), ((2 * u) : K)), ((14 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_9, s12ColN_2_12, s12ColN_2_14]
        linear_combination (((-1) + ((-1) * u)) : K) * p3 U' hU' + ((u + (u ^ 2)) : K) * p4 U' hU' + (u : K) * p8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_9, s12ColN_1_12, s12ColN_1_14] at key
    linear_combination key
  have p12 : ∀ U ∈ W, ((u ^ 2) : K) * U 11 + (((-1) * (u ^ 2)) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((14 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_14]
        linear_combination (((-2) * u) : K) * p8 U' hU' + (1 : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_14] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (((-1) * v * (u ^ 2)) : K) * U 12 + ((u ^ 2) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((8 : Fin 26), ((u ^ 2) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_8]
        linear_combination ((2 * u * v) : K) * p8 U' hU' + (((-1) * v) : K) * p11 U' hU' + (v : K) * p12 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_8] at key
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
    exact (mul_eq_zero.mp (show (u ^ 2) * (U 1) = 0 by linear_combination ((u * v) : K) * q7 + ((u * v) : K) * q8 + (1 : K) * q10)).resolve_left (pow_ne_zero 2 hu)
  · show U 2 = 0
    exact (mul_eq_zero.mp (show u * (U 2) = 0 by linear_combination (v : K) * q3 + (((-1) * u * v) : K) * q4 + (u : K) * q5)).resolve_left hu
  · show U 3 = 0
    exact (mul_eq_zero.mp (show u * (U 3) = 0 by linear_combination (((-1) * v) : K) * q3 + ((u * v) : K) * q4 + (u : K) * q7)).resolve_left hu
  · show U 4 = 0
    exact (mul_eq_zero.mp (show u * (U 4) = 0 by linear_combination (1 : K) * q3 + (((-1) * u) : K) * q4 + (u : K) * q8)).resolve_left hu
  · show U 5 = 0
    exact (mul_eq_zero.mp (show u * (U 5) = 0 by linear_combination (1 : K) * q3)).resolve_left hu
  · show U 6 = 0
    exact (mul_eq_zero.mp (show u * (U 6) = 0 by linear_combination ((-1) : K) * q3 + (u : K) * q4 + (u : K) * q6)).resolve_left hu
  · show U 7 = 0
    linear_combination (1 : K) * q1
  · show U 8 = 0
    exact (mul_eq_zero.mp (show (u ^ 2) * (U 8) = 0 by linear_combination (((-1) * u) : K) * q8 + (1 : K) * q9)).resolve_left (pow_ne_zero 2 hu)
  · show U 9 = 0
    linear_combination (1 : K) * q2
  · show U 10 = 0
    linear_combination (1 : K) * q13
  · show U 11 = 0
    exact (mul_eq_zero.mp (show u * (U 11) = 0 by linear_combination ((-1) : K) * q3 + (u : K) * q4)).resolve_left hu
  · show U 12 = 0
    exact (mul_eq_zero.mp (show (u ^ 2) * (U 12) = 0 by linear_combination (u : K) * q3 + (((-1) * (u ^ 2)) : K) * q4 + (((-2) * u) : K) * q8 + (1 : K) * q11)).resolve_left (pow_ne_zero 2 hu)
  · show U 13 = 0
    exact (mul_eq_zero.mp (show (u ^ 2) * (U 13) = 0 by linear_combination (((-1) * u) : K) * q3 + ((u ^ 2) : K) * q4 + ((-1) : K) * q12)).resolve_left (pow_ne_zero 2 hu)
  · show U 14 = 0
    exact (mul_eq_zero.mp (show (u ^ 2) * (U 14) = 0 by linear_combination ((u * v) : K) * q3 + (((-1) * v * (u ^ 2)) : K) * q4 + (((-2) * u * v) : K) * q8 + (v : K) * q11 + (1 : K) * q14)).resolve_left (pow_ne_zero 2 hu)

private theorem s12N2k_onto1 (u v k : K) (hk : k ≠ 0) :
    S03Onto (s12Nu 0 (((-1) * k)) k 0 (((-1) * u)) u 0 0 (((-1) * v)) v 1 ((-1))) 1 := by
  intro U hU
  have q0 := hU 2
  rw [s12ColN_1_2] at q0
  have q1 := hU 4
  rw [s12ColN_1_4] at q1
  have q2 := hU 6
  rw [s12ColN_1_6] at q2
  have q3 := hU 10
  rw [s12ColN_1_10] at q3
  have q4 := hU 11
  rw [s12ColN_1_11] at q4
  have q5 := hU 12
  rw [s12ColN_1_12] at q5
  have q6 := hU 16
  rw [s12ColN_1_16] at q6
  have q7 := hU 17
  rw [s12ColN_1_17] at q7
  have q8 := hU 18
  rw [s12ColN_1_18] at q8
  have q9 := hU 19
  rw [s12ColN_1_19] at q9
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
    linear_combination (1 : K) * q0 + (k : K) * q9 + (k : K) * q10 + (k : K) * q11
  · show U 1 = 0
    linear_combination (1 : K) * q2 + (((-1) * v) : K) * q9 + (((-1) * v) : K) * q10 + (((-1) * v) : K) * q11
  · show U 2 = 0
    exact (mul_eq_zero.mp (show k * (U 2) = 0 by linear_combination (((-1) * v) : K) * q1 + (k : K) * q3 + ((k * v) : K) * q11)).resolve_left hk
  · show U 3 = 0
    exact (mul_eq_zero.mp (show k * (U 3) = 0 by linear_combination (v : K) * q1 + (k : K) * q4 + (((-1) * k * u) : K) * q9 + (((-1) * k * v) : K) * q11)).resolve_left hk
  · show U 4 = 0
    linear_combination (1 : K) * q5 + (((-1) * u) : K) * q10 + (((-1) * u) : K) * q11
  · show U 5 = 0
    exact (mul_eq_zero.mp (show k * (U 5) = 0 by linear_combination ((-1) : K) * q1 + (k : K) * q11 + (k : K) * q14)).resolve_left hk
  · show U 6 = 0
    exact (mul_eq_zero.mp (show k * (U 6) = 0 by linear_combination (1 : K) * q1 + (((-1) * k) : K) * q11 + (k : K) * q13)).resolve_left hk
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    exact (mul_eq_zero.mp (show k * (U 11) = 0 by linear_combination (1 : K) * q1 + (((-1) * k) : K) * q11)).resolve_left hk
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination (1 : K) * q9

private theorem s12N2k_onto2 (u v k : K) (hk : k ≠ 0) :
    S03Onto (s12Nu 0 (((-1) * k)) k 0 (((-1) * u)) u 0 0 (((-1) * v)) v 1 ((-1))) 2 := by
  intro U hU
  have q0 := hU 3
  rw [s12ColN_2_3] at q0
  have q1 := hU 4
  rw [s12ColN_2_4] at q1
  have q2 := hU 7
  rw [s12ColN_2_7] at q2
  have q3 := hU 10
  rw [s12ColN_2_10] at q3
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
    linear_combination (1 : K) * q0 + (1 : K) * q1 + (k : K) * q7 + (k : K) * q8
  · show U 1 = 0
    exact (mul_eq_zero.mp (show k * (U 1) = 0 by linear_combination (((-1) * v) : K) * q1 + (k : K) * q2 + (((-1) * k * v) : K) * q7 + (((-1) * k * v) : K) * q8 + ((k * v) : K) * q13)).resolve_left hk
  · show U 2 = 0
    linear_combination (1 : K) * q3 + (((-1) * v) : K) * q13
  · show U 3 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q7
  · show U 4 = 0
    exact (mul_eq_zero.mp (show k * (U 4) = 0 by linear_combination (((-1) * u) : K) * q1 + (k : K) * q5 + (((-1) * k * u) : K) * q8)).resolve_left hk
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    exact (mul_eq_zero.mp (show k * (U 8) = 0 by linear_combination (1 : K) * q1 + (k : K) * q8 + (k : K) * q10 + (((-1) * k) : K) * q13)).resolve_left hk
  · show U 9 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    linear_combination (1 : K) * q13
  · show U 12 = 0
    exact (mul_eq_zero.mp (show k * (U 12) = 0 by linear_combination (1 : K) * q1 + (((-1) * k) : K) * q13)).resolve_left hk
  · show U 13 = 0
    linear_combination ((-1) : K) * q8
  · show U 14 = 0
    linear_combination ((-1) : K) * q7

private theorem s12N2k_onto3 (u v k : K) (hk : k ≠ 0) :
    S03Onto (s12Nu 0 (((-1) * k)) k 0 (((-1) * u)) u 0 0 (((-1) * v)) v 1 ((-1))) 3 := by
  intro U hU
  have q0 := hU 2
  rw [s12ColN_3_2] at q0
  have q1 := hU 4
  rw [s12ColN_3_4] at q1
  have q2 := hU 8
  rw [s12ColN_3_8] at q2
  have q3 := hU 11
  rw [s12ColN_3_11] at q3
  have q4 := hU 13
  rw [s12ColN_3_13] at q4
  have q5 := hU 15
  rw [s12ColN_3_15] at q5
  have q6 := hU 17
  rw [s12ColN_3_17] at q6
  have q7 := hU 18
  rw [s12ColN_3_18] at q7
  have q8 := hU 19
  rw [s12ColN_3_19] at q8
  have q9 := hU 20
  rw [s12ColN_3_20] at q9
  have q10 := hU 21
  rw [s12ColN_3_21] at q10
  have q11 := hU 22
  rw [s12ColN_3_22] at q11
  have q12 := hU 23
  rw [s12ColN_3_23] at q12
  have q13 := hU 24
  rw [s12ColN_3_24] at q13
  have q14 := hU 25
  rw [s12ColN_3_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q1 + (k : K) * q7 + (k : K) * q9 + (k : K) * q12
  · show U 1 = 0
    linear_combination (1 : K) * q2 + (((-1) * v) : K) * q7 + (((-1) * v) : K) * q9
  · show U 2 = 0
    exact (mul_eq_zero.mp (show k * (U 2) = 0 by linear_combination (u : K) * q0 + (k : K) * q3 + (((-1) * k * u) : K) * q7 + (((-1) * k * v) : K) * q12)).resolve_left hk
  · show U 3 = 0
    exact (mul_eq_zero.mp (show k * (U 3) = 0 by linear_combination (((-1) * u) : K) * q0 + (k : K) * q4 + ((k * u) : K) * q7)).resolve_left hk
  · show U 4 = 0
    linear_combination (1 : K) * q5 + (((-1) * u) : K) * q7 + (((-1) * u) : K) * q9 + (((-1) * u) : K) * q12
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9 + (1 : K) * q10
  · show U 9 = 0
    exact (mul_eq_zero.mp (show k * (U 9) = 0 by linear_combination (1 : K) * q0 + (((-1) * k) : K) * q7 + (k : K) * q8)).resolve_left hk
  · show U 10 = 0
    exact (mul_eq_zero.mp (show k * (U 10) = 0 by linear_combination ((-1) : K) * q0 + (k : K) * q6 + (k : K) * q7)).resolve_left hk
  · show U 11 = 0
    linear_combination ((-1) : K) * q12
  · show U 12 = 0
    linear_combination ((-1) : K) * q9
  · show U 13 = 0
    linear_combination ((-1) : K) * q7
  · show U 14 = 0
    exact (mul_eq_zero.mp (show k * (U 14) = 0 by linear_combination ((-1) : K) * q0 + (k : K) * q7)).resolve_left hk

private theorem s12N2k_clos (u v k : K) (hk : k ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 (((-1) * k)) k 0 (((-1) * u)) u 0 0 (((-1) * v)) v 1 ((-1))) W → ∀ U ∈ W, ∀ r : Fin 15, r ≠ 12 → r ≠ 13 → U r = 0 := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K)), ((4 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_4]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_3, s12ColN_1_4] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (((-1) * u) : K) * U 0 + (((-1) * k) : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (((-1) * u) : K)), ((12 : Fin 26), (((-1) * k) : K)), ((13 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_12, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_12, s12ColN_1_13] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (v : K) * U 0 + (k : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((2 : Fin 26), (v : K)), ((6 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_6] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (k : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((4 : Fin 26), ((-1) : K)), ((21 : Fin 26), (k : K)), ((24 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4, s12ColN_2_21, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_4, s12ColN_1_21, s12ColN_1_24] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 2 + (v : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 6 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 3 + (((-1) * v) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (k : K) * U 9 + (((-1) * k) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((3 : Fin 26), (1 : K)), ((17 : Fin 26), (k : K)), ((20 : Fin 26), (((-1) * k) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_3, s12ColN_3_17, s12ColN_3_20]
        linear_combination (1 : K) * p4 U' hU' + (((-1) * k) : K) * p5 U' hU' + (k : K) * p9 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_3, s12ColN_1_17, s12ColN_1_20] at key
    linear_combination key
  have p11 : ∀ U ∈ W, ((-1) : K) * U 0 + (k : K) * U 8 + (k : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((2 : Fin 26), ((-1) : K)), ((17 : Fin 26), (k : K)), ((18 : Fin 26), (k : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_17, s12ColN_2_18]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_17, s12ColN_1_18] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (1 : K) * U 9 + ((-1) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_17] at key
    linear_combination key
  intro U hU r h12 h13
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
  fin_cases r
  · show U 0 = 0
    linear_combination (1 : K) * q1
  · show U 1 = 0
    exact (mul_eq_zero.mp (show k * (U 1) = 0 by linear_combination (((-1) * v) : K) * q1 + (1 : K) * q3)).resolve_left hk
  · show U 2 = 0
    exact (mul_eq_zero.mp (show k * (U 2) = 0 by linear_combination (v : K) * q4 + (((-1) * k * v) : K) * q5 + (k : K) * q6)).resolve_left hk
  · show U 3 = 0
    exact (mul_eq_zero.mp (show k * (U 3) = 0 by linear_combination (((-1) * v) : K) * q4 + ((k * v) : K) * q5 + (k : K) * q8)).resolve_left hk
  · show U 4 = 0
    exact (mul_eq_zero.mp (show k * (U 4) = 0 by linear_combination (((-1) * u) : K) * q1 + ((-1) : K) * q2)).resolve_left hk
  · show U 5 = 0
    exact (mul_eq_zero.mp (show k * (U 5) = 0 by linear_combination (1 : K) * q4)).resolve_left hk
  · show U 6 = 0
    exact (mul_eq_zero.mp (show k * (U 6) = 0 by linear_combination ((-1) : K) * q4 + (k : K) * q5 + (k : K) * q7)).resolve_left hk
  · show U 7 = 0
    linear_combination (1 : K) * q0
  · show U 8 = 0
    exact (mul_eq_zero.mp (show k * (U 8) = 0 by linear_combination (1 : K) * q1 + (1 : K) * q4 + (((-1) * k) : K) * q5 + ((-1) : K) * q10 + (1 : K) * q11)).resolve_left hk
  · show U 9 = 0
    exact (mul_eq_zero.mp (show k * (U 9) = 0 by linear_combination ((-1) : K) * q4 + (k : K) * q5 + (1 : K) * q10)).resolve_left hk
  · show U 10 = 0
    linear_combination (1 : K) * q9
  · show U 11 = 0
    exact (mul_eq_zero.mp (show k * (U 11) = 0 by linear_combination ((-1) : K) * q4 + (k : K) * q5)).resolve_left hk
  · exact (h12 rfl).elim
  · exact (h13 rfl).elim
  · show U 14 = 0
    exact (mul_eq_zero.mp (show k * (U 14) = 0 by linear_combination ((-1) : K) * q4 + (k : K) * q5 + (1 : K) * q10 + (((-1) * k) : K) * q12)).resolve_left hk

private theorem s12N2uv_onto1 (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 (((-1) * u)) u 0 0 (((-1) * v)) v 1 ((-1))) 1 := by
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
    exact (mul_eq_zero.mp (show u * (U 1) = 0 by linear_combination (u : K) * q1 + (v : K) * q5 + (((-1) * u * v) : K) * q10 + (((-1) * u * v) : K) * q11)).resolve_left hu
  · show U 2 = 0
    exact (mul_eq_zero.mp (show u * (U 2) = 0 by linear_combination (u : K) * q2 + (v : K) * q6 + ((u * v) : K) * q11)).resolve_left hu
  · show U 3 = 0
    exact (mul_eq_zero.mp (show u * (U 3) = 0 by linear_combination (u : K) * q3 + (u : K) * q5 + (((-1) * v) : K) * q6 + (((-1) * u * v) : K) * q11)).resolve_left hu
  · show U 4 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q10 + (((-1) * u) : K) * q11
  · show U 5 = 0
    exact (mul_eq_zero.mp (show u * (U 5) = 0 by linear_combination (1 : K) * q6 + (u : K) * q11 + (u : K) * q14)).resolve_left hu
  · show U 6 = 0
    exact (mul_eq_zero.mp (show u * (U 6) = 0 by linear_combination ((-1) : K) * q6 + (((-1) * u) : K) * q11 + (u : K) * q13)).resolve_left hu
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q9 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    exact (mul_eq_zero.mp (show u * (U 9) = 0 by linear_combination ((-1) : K) * q5 + (u : K) * q8)).resolve_left hu
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    exact (mul_eq_zero.mp (show u * (U 11) = 0 by linear_combination ((-1) : K) * q6 + (((-1) * u) : K) * q11)).resolve_left hu
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    exact (mul_eq_zero.mp (show u * (U 14) = 0 by linear_combination ((-1) : K) * q5)).resolve_left hu

private theorem s12N2uv_onto2 (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 (((-1) * u)) u 0 0 (((-1) * v)) v 1 ((-1))) 2 := by
  intro U hU
  have q0 := hU 3
  rw [s12ColN_2_3] at q0
  have q1 := hU 7
  rw [s12ColN_2_7] at q1
  have q2 := hU 10
  rw [s12ColN_2_10] at q2
  have q3 := hU 11
  rw [s12ColN_2_11] at q3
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
    linear_combination (1 : K) * q1 + (((-1) * v) : K) * q7 + (((-1) * v) : K) * q8 + (((-1) * v) : K) * q11
  · show U 2 = 0
    linear_combination (1 : K) * q2 + (1 : K) * q3 + (u : K) * q7
  · show U 3 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q7
  · show U 4 = 0
    exact (mul_eq_zero.mp (show v * (U 4) = 0 by linear_combination (u : K) * q3 + (v : K) * q5 + ((u ^ 2) : K) * q7 + (((-1) * u * v) : K) * q8 + (((-1) * u * v) : K) * q11)).resolve_left hv
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    exact (mul_eq_zero.mp (show v * (U 6) = 0 by linear_combination ((-1) : K) * q3 + (((-1) * u) : K) * q7 + (v : K) * q13)).resolve_left hv
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q10 + (1 : K) * q11
  · show U 9 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    exact (mul_eq_zero.mp (show v * (U 11) = 0 by linear_combination ((-1) : K) * q3 + (((-1) * u) : K) * q7)).resolve_left hv
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination ((-1) : K) * q8
  · show U 14 = 0
    linear_combination ((-1) : K) * q7

private theorem s12N2uv_onto3 (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 (((-1) * u)) u 0 0 (((-1) * v)) v 1 ((-1))) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 6
  rw [s12ColN_3_6] at q1
  have q2 := hU 8
  rw [s12ColN_3_8] at q2
  have q3 := hU 11
  rw [s12ColN_3_11] at q3
  have q4 := hU 13
  rw [s12ColN_3_13] at q4
  have q5 := hU 15
  rw [s12ColN_3_15] at q5
  have q6 := hU 17
  rw [s12ColN_3_17] at q6
  have q7 := hU 18
  rw [s12ColN_3_18] at q7
  have q8 := hU 19
  rw [s12ColN_3_19] at q8
  have q9 := hU 20
  rw [s12ColN_3_20] at q9
  have q10 := hU 21
  rw [s12ColN_3_21] at q10
  have q11 := hU 22
  rw [s12ColN_3_22] at q11
  have q12 := hU 23
  rw [s12ColN_3_23] at q12
  have q13 := hU 24
  rw [s12ColN_3_24] at q13
  have q14 := hU 25
  rw [s12ColN_3_25] at q14
  refine s03_eq_zero_of U ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q2 + (((-1) * v) : K) * q7 + (((-1) * v) : K) * q9
  · show U 2 = 0
    exact (mul_eq_zero.mp (show v * (U 2) = 0 by linear_combination (((-1) * u) : K) * q1 + (v : K) * q3 + (((-1) * u * v) : K) * q7 + (((-1) * (v ^ 2)) : K) * q12)).resolve_left hv
  · show U 3 = 0
    exact (mul_eq_zero.mp (show v * (U 3) = 0 by linear_combination (u : K) * q1 + (v : K) * q4 + ((u * v) : K) * q7)).resolve_left hv
  · show U 4 = 0
    linear_combination (1 : K) * q5 + (((-1) * u) : K) * q7 + (((-1) * u) : K) * q9 + (((-1) * u) : K) * q12
  · show U 5 = 0
    linear_combination (1 : K) * q14
  · show U 6 = 0
    linear_combination (1 : K) * q12 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q11
  · show U 8 = 0
    linear_combination (1 : K) * q7 + (1 : K) * q9 + (1 : K) * q10
  · show U 9 = 0
    exact (mul_eq_zero.mp (show v * (U 9) = 0 by linear_combination ((-1) : K) * q1 + (((-1) * v) : K) * q7 + (v : K) * q8)).resolve_left hv
  · show U 10 = 0
    exact (mul_eq_zero.mp (show v * (U 10) = 0 by linear_combination (1 : K) * q1 + (v : K) * q6 + (v : K) * q7)).resolve_left hv
  · show U 11 = 0
    linear_combination ((-1) : K) * q12
  · show U 12 = 0
    linear_combination ((-1) : K) * q9
  · show U 13 = 0
    linear_combination ((-1) : K) * q7
  · show U 14 = 0
    exact (mul_eq_zero.mp (show v * (U 14) = 0 by linear_combination (1 : K) * q1 + (v : K) * q7)).resolve_left hv

private theorem s12N2uv_clos (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 (((-1) * u)) u 0 0 (((-1) * v)) v 1 ((-1))) W → ∀ U ∈ W, ∀ r : Fin 15, r ≠ 12 → r ≠ 13 → U r = 0 := by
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
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_14, s12ColN_0_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_14, s12ColN_1_15] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 4 + (u : K) * U 8 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((18 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p4 : ∀ U ∈ W, ((u * v) : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((8 : Fin 26), (((-1) * u) : K)), ((15 : Fin 26), (v : K)), ((24 : Fin 26), ((u * v) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_8, s12ColN_2_15, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_8, s12ColN_1_15, s12ColN_1_24] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 2 + (v : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 6 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 3 + (((-1) * v) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (((-1) * u) : K) * U 3 + (((-1) * (u ^ 2)) : K) * U 9 + ((u * v) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), (((-1) * u) : K)), ((17 : Fin 26), (((-1) * (u ^ 2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11, s12ColN_2_17]
        linear_combination ((-1) : K) * p4 U' hU' + ((u * v) : K) * p5 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_17] at key
    linear_combination key
  have p10 : ∀ U ∈ W, ((u ^ 2) : K) * U 1 + (((-1) * u * v) : K) * U 3 + (((-1) * u * v) : K) * U 4 + ((u * (v ^ 2)) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), ((u ^ 2) : K)), ((11 : Fin 26), (((-1) * u * v) : K)), ((12 : Fin 26), (((-1) * u * v) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6, s12ColN_2_11, s12ColN_2_12]
        linear_combination (((-1) * v) : K) * p4 U' hU' + ((u * (v ^ 2)) : K) * p5 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6, s12ColN_1_11, s12ColN_1_12] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (((-1) * u) : K) * U 3 + ((u * v) : K) * U 11 + (((-1) * (u ^ 2)) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((11 : Fin 26), (((-1) * u) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_11]
        linear_combination ((-1) : K) * p4 U' hU' + ((u * v) : K) * p5 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11] at key
    linear_combination key
  intro U hU r h12 h13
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
  fin_cases r
  · show U 0 = 0
    linear_combination (1 : K) * q0
  · show U 1 = 0
    exact (mul_eq_zero.mp (show (u ^ 2) * (U 1) = 0 by linear_combination ((u * v) : K) * q2 + ((u * v) : K) * q8 + (1 : K) * q10)).resolve_left (pow_ne_zero 2 hu)
  · show U 2 = 0
    exact (mul_eq_zero.mp (show u * (U 2) = 0 by linear_combination (1 : K) * q4 + (((-1) * u * v) : K) * q5 + (u : K) * q6)).resolve_left hu
  · show U 3 = 0
    exact (mul_eq_zero.mp (show u * (U 3) = 0 by linear_combination ((-1) : K) * q4 + ((u * v) : K) * q5 + (u : K) * q8)).resolve_left hu
  · show U 4 = 0
    linear_combination (1 : K) * q2
  · show U 5 = 0
    exact (mul_eq_zero.mp (show (u * v) * (U 5) = 0 by linear_combination (1 : K) * q4)).resolve_left (mul_ne_zero hu hv)
  · show U 6 = 0
    exact (mul_eq_zero.mp (show (u * v) * (U 6) = 0 by linear_combination ((-1) : K) * q4 + ((u * v) : K) * q5 + ((u * v) : K) * q7)).resolve_left (mul_ne_zero hu hv)
  · show U 7 = 0
    linear_combination (1 : K) * q1
  · show U 8 = 0
    exact (mul_eq_zero.mp (show u * (U 8) = 0 by linear_combination ((-1) : K) * q2 + (1 : K) * q3)).resolve_left hu
  · show U 9 = 0
    exact (mul_eq_zero.mp (show (u ^ 2) * (U 9) = 0 by linear_combination (((-1) * u) : K) * q8 + ((-1) : K) * q9)).resolve_left (pow_ne_zero 2 hu)
  · show U 10 = 0
    linear_combination (1 : K) * q11
  · show U 11 = 0
    exact (mul_eq_zero.mp (show (u * v) * (U 11) = 0 by linear_combination ((-1) : K) * q4 + ((u * v) : K) * q5)).resolve_left (mul_ne_zero hu hv)
  · exact (h12 rfl).elim
  · exact (h13 rfl).elim
  · show U 14 = 0
    exact (mul_eq_zero.mp (show (u ^ 2) * (U 14) = 0 by linear_combination (((-1) * u) : K) * q8 + ((-1) : K) * q12)).resolve_left (pow_ne_zero 2 hu)

/-! ### Section 2: Helper for `Dom = {1, 2, 3}` `⟨l₁, l₂⟩`-Shear and Leaf Closures -/

/-- `Dom = {1, 2, 3}` wrapper for `s12_false_of_l1l2_shear_torus` (auto-proves usability of all 5 faces). -/
private theorem s12_shear_dom123_torus [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2 t : K}
    (hg1_eq : normG Q x 1 = g1) (hg2_eq : normG Q x 2 = g2)
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg12 : g1 + g2 = 0) (ht : t ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) i *ᵥ restrictV5 η)
    (honto1 : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) 1)
    (honto2 : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) 2)
    (honto3 : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) 3)
    (hclos' : ∀ W : Set (Fin 15 → K),
      RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
        (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) W →
      ∀ U ∈ W, ∀ r : Fin 15, r ≠ 12 → r ≠ 13 → U r = 0) :
    False := by
  obtain ⟨data⟩ := anchor_two_data_of_singData h hα hA (hg1_eq ▸ hg1) (hg2_eq ▸ hg2)
  obtain ⟨h01, h34⟩ := anchor_two_links data
  have hG1 := anchor_G_ne_zero_of_onto h hα hA data hG (s03Onto_of_torusScale hg1 ht honto1)
  have hG3 := anchor_G_ne_zero_of_onto h hα hA data hG (s03Onto_of_torusScale hg1 ht honto3)
  have huse : ∀ d : Fin 5, eval (baseInit x) (data.G d) ≠ 0 := by
    intro d; fin_cases d
    · change eval (baseInit x) (data.G 0) ≠ 0; rwa [h01]
    · exact hG1
    · exact data.anchor_unit
    · exact hG3
    · change eval (baseInit x) (data.G 4) ≠ 0; rwa [← h34]
  have ho : ∀ i ∈ ({1, 2, 3} : Finset (Fin 5)),
      S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) i := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl; exact honto1; exact honto2; exact honto3
  exact s12_false_of_l1l2_shear_torus h hα hA data hg1 hg12 ht hG {1, 2, 3} ho huse hclos'

/-- Pointwise kill for `N2` with `k ≠ 0` (`g₁ + g₂ = 0, a₃ = 0, c₂ ≠ 0, c₁ = -c₂, a₀ = -a₁, a₄ = -a₅`). -/
private theorem false_of_sing12_N2k_pt [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c2 a1 a5 g1 g2 : K} (hg1_eq : normG Q x 1 = g1) (hg2_eq : normG Q x 2 = g2)
    (hc2 : c2 ≠ 0) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg12 : g1 + g2 = 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu 0 (-c2) c2 0 (-a1) a1 0 0 (-a5) a5 g1 g2) i *ᵥ restrictV5 η) :
    False := by
  have hg2_eq' : g2 = -g1 := by linear_combination hg12
  set u : K := a1 / g1
  set v : K := a5 / g1
  set k : K := c2 / g1
  have hk : k ≠ 0 := div_ne_zero hc2 hg1
  have hnu : s12NuSc g1 1 0 (-c2) c2 0 (-a1) a1 0 0 (-a5) a5 g2 =
      s12Nu 0 (-1 * k) k 0 (-1 * u) u 0 0 (-1 * v) v 1 (-1) := by
    have hg2_sc : g2 / g1 = -1 := by rw [hg2_eq', neg_div, div_self hg1]
    simp only [s12NuSc, one_pow, mul_one, zero_mul, zero_div, neg_div, neg_one_mul, hg2_sc, u, v, k]
  exact s12_shear_dom123_torus h hα hA hg1_eq hg2_eq hg1 hg2 hg12 one_ne_zero hG
    (by rw [hnu]; exact s12N2k_onto1 u v k hk)
    (by rw [hnu]; exact s12N2k_onto2 u v k hk)
    (by rw [hnu]; exact s12N2k_onto3 u v k hk)
    (by rw [hnu]; exact s12N2k_clos u v k hk)

/-- Pointwise kill for `L118` with `a₃ ≠ 0, c₂ ≠ 0` (`g₁ + g₂ = 0`). -/
private theorem false_of_sing12_L118k_pt [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c2 a1 a3 a5 g1 g2 : K} (hg1_eq : normG Q x 1 = g1) (hg2_eq : normG Q x 2 = g2)
    (hc2 : c2 ≠ 0) (ha3 : a3 ≠ 0) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (hg12 : g1 + g2 = 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu 0 (-c2) c2 0 (-a1) a1 0 a3 (-a5) a5 g1 g2) i *ᵥ restrictV5 η) :
    False := by
  have hg2_eq' : g2 = -g1 := by linear_combination hg12
  let t : K := g1 / a3
  have ht : t ≠ 0 := div_ne_zero hg1 ha3
  set u : K := a1 * t / g1
  set v : K := a5 * t / g1
  set k : K := c2 * t ^ 2 / g1
  have hk : k ≠ 0 := div_ne_zero (mul_ne_zero hc2 (pow_ne_zero 2 ht)) hg1
  have hnu : s12NuSc g1 t 0 (-c2) c2 0 (-a1) a1 0 a3 (-a5) a5 g2 =
      s12Nu 0 ((-1) * k) k 0 ((-1) * u) u 0 1 ((-1) * v) v 1 (-1) := by
    have ha3_sc : a3 * t / g1 = 1 := by dsimp [t]; field_simp [hg1, ha3]
    have hg2_sc : g2 / g1 = -1 := by rw [hg2_eq', neg_div, div_self hg1]
    simp only [s12NuSc, zero_mul, zero_div, neg_mul, neg_div, neg_one_mul, one_mul, ha3_sc, hg2_sc, u, v, k]
  exact s12_reg_false_of_dom123_torus h hα hA hg1_eq hg2_eq hg1 hg2 ht hG
    (by rw [hnu]; exact s12L118k_onto1 u v k hk)
    (by rw [hnu]; exact s12L118k_onto2 u v k hk)
    (by rw [hnu]; exact s12L118k_onto3 u v k hk)
    0 (by rw [hnu]; exact s12L118k_clos u v k hk)

/-- **Unconditional closure of leaf `ZB1.1.3.3` (`O1Sing12Z1133`)**. -/
theorem sing12_Z1133_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z1133 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
        (normG Q x 1) (normG Q x 2)) :
    False := by
  obtain ⟨x, hnd, -, -, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨ha5, ha4, ha2, ha1, ha0, hc3, hc012, hrel⟩ := hall x hnd
  have hc1_eq : normC Q x 1 = normC Q x 2 * (normG Q x 2 / normG Q x 1) := by
    field_simp [hg1]; linear_combination hrel
  have hc0_eq : normC Q x 0 = -(normG Q x 2 / normG Q x 1 + 1) * normC Q x 2 := by
    linear_combination hc012 - hc1_eq
  rw [hc0_eq, hc1_eq, hc3, ha0, ha1, ha2, ha4, ha5] at hG
  by_cases hc2 : normC Q x 2 = 0
  · rw [hc2, zero_mul, mul_zero] at hG
    have ha3 : normA Q x 3 ≠ 0 := by
      rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
      · fin_cases p <;> simp_all
      · fin_cases r <;> simp_all
    exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
  · obtain ⟨t, ht, ht2⟩ := exists_sq_eq_ne_zero (div_ne_zero hg1 hc2)
    have hrho : normG Q x 2 / normG Q x 1 ≠ 0 := div_ne_zero hg2 hg1
    set u : K := normA Q x 3 * t / normG Q x 1
    have hnu : s12NuSc (normG Q x 1) t (-(normG Q x 2 / normG Q x 1 + 1) * normC Q x 2)
        (normC Q x 2 * (normG Q x 2 / normG Q x 1)) (normC Q x 2) 0 0 0 0 (normA Q x 3) 0 0
        (normG Q x 2) =
        s12Nu ((-1) + (-1) * (normG Q x 2 / normG Q x 1)) (normG Q x 2 / normG Q x 1) 1 0 0 0 0 u 0 0
          1 (normG Q x 2 / normG Q x 1) := by
      have hc2_sc : normC Q x 2 * t ^ 2 / normG Q x 1 = 1 := by rw [ht2]; field_simp [hg1, hc2]
      have hc1_sc : normC Q x 2 * (normG Q x 2 / normG Q x 1) * t ^ 2 / normG Q x 1 =
          normG Q x 2 / normG Q x 1 := by
        rw [show normC Q x 2 * (normG Q x 2 / normG Q x 1) * t ^ 2 / normG Q x 1 =
          (normC Q x 2 * t ^ 2 / normG Q x 1) * (normG Q x 2 / normG Q x 1) by ring, hc2_sc, one_mul]
      have hc0_sc : -(normG Q x 2 / normG Q x 1 + 1) * normC Q x 2 * t ^ 2 / normG Q x 1 =
          (-1) + (-1) * (normG Q x 2 / normG Q x 1) := by
        rw [show -(normG Q x 2 / normG Q x 1 + 1) * normC Q x 2 * t ^ 2 / normG Q x 1 =
          -(normG Q x 2 / normG Q x 1 + 1) * (normC Q x 2 * t ^ 2 / normG Q x 1) by ring, hc2_sc]
        ring
      simp only [s12NuSc, zero_mul, zero_div, hc2_sc, hc1_sc, hc0_sc, u]
    by_cases ha3 : normA Q x 3 = 0
    · have hu0 : u = 0 := by simp [u, ha3]
      by_cases hr1 : normG Q x 2 / normG Q x 1 + 1 = 0
      · have hg12 : normG Q x 1 + normG Q x 2 = 0 := by
          have h1 : (normG Q x 2 / normG Q x 1 + 1) * normG Q x 1 = 0 := by rw [hr1, zero_mul]
          rw [add_mul, div_mul_cancel₀ _ hg1, one_mul] at h1
          linear_combination h1
        have hrho_m1 : normG Q x 2 / normG Q x 1 = -1 := by linear_combination hr1
        rw [ha3, hrho_m1] at hG
        have hG' : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
            tauMat (fun _ ↦ s12Nu 0 (-normC Q x 2) (normC Q x 2) 0 0 0 0 0 0 0
              (normG Q x 1) (normG Q x 2)) i *ᵥ restrictV5 η := by
          intro η i; convert hG η i using 2; congr 1; funext r; fin_cases r <;> simp [s12Nu]
        have hG'' : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
            tauMat (fun _ ↦ s12Nu 0 (-normC Q x 2) (normC Q x 2) 0 (-0) 0 0 0 (-0) 0
              (normG Q x 1) (normG Q x 2)) i *ᵥ restrictV5 η := by
          simpa using hG'
        exact false_of_sing12_N2k_pt h hnd.1 hnd.2.1 rfl rfl hc2 hg1 hg2 hg12 hG''
      · have hnu0 : s12NuSc (normG Q x 1) t (-(normG Q x 2 / normG Q x 1 + 1) * normC Q x 2)
            (normC Q x 2 * (normG Q x 2 / normG Q x 1)) (normC Q x 2) 0 0 0 0 (normA Q x 3) 0 0
            (normG Q x 2) =
            s12Nu ((-1) + (-1) * (normG Q x 2 / normG Q x 1)) (normG Q x 2 / normG Q x 1) 1 0 0 0 0 0 0 0
              1 (normG Q x 2 / normG Q x 1) := by rw [hnu, hu0]
        exact s12_reg_false_of_dom123_torus h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG
          (by rw [hnu0]; exact s12L1133m_onto1 0 _ hrho)
          (by rw [hnu0]; exact s12L1133m_onto2 0 _ hrho)
          (by rw [hnu0]; exact s12L1133m_onto3 0 _ hrho)
          0 (by rw [hnu0]; exact s12L1133z_clos _ hrho (by intro he; exact hr1 (by linear_combination he)))
    · have hu : u ≠ 0 := div_ne_zero (mul_ne_zero ha3 ht) hg1
      exact s12_reg_false_of_dom123_torus h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG
        (by rw [hnu]; exact s12L1133m_onto1 u _ hrho)
        (by rw [hnu]; exact s12L1133m_onto2 u _ hrho)
        (by rw [hnu]; exact s12L1133m_onto3 u _ hrho)
        0 (by rw [hnu]; exact s12L1133m_clos u _ hrho hu)

/-- **Unconditional closure of leaf `ZB1.1.5.8` (`O1Sing12Z1158`)**. -/
theorem sing12_Z1158_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z1158 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 4) (normA Q x 5)) :
    False := by
  obtain ⟨x, hnd, -, -, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨ha5, ha4, ha1, ha0, hc3, hc2, hc1, hc0⟩ := hall x hnd
  rw [hc0, hc1, hc2, hc3, ha0, ha1, ha4, ha5] at hG
  by_cases ha2 : normA Q x 2 = 0
  · rw [ha2] at hG
    have ha3 : normA Q x 3 ≠ 0 := by
      rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
      · fin_cases p <;> simp_all
      · fin_cases r <;> simp_all
    exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
  · let t : K := normG Q x 1 / normA Q x 2
    have ht : t ≠ 0 := div_ne_zero hg1 ha2
    have hrho : normG Q x 2 / normG Q x 1 ≠ 0 := div_ne_zero hg2 hg1
    set u : K := normA Q x 3 * t / normG Q x 1
    have hnu : s12NuSc (normG Q x 1) t 0 0 0 0 0 0 (normA Q x 2) (normA Q x 3) 0 0 (normG Q x 2) =
        s12Nu 0 0 0 0 0 0 1 u 0 0 1 (normG Q x 2 / normG Q x 1) := by
      have ha2_sc : normA Q x 2 * t / normG Q x 1 = 1 := by dsimp [t]; field_simp [hg1, ha2]
      simp only [s12NuSc, zero_mul, zero_div, ha2_sc, u]
    exact s12_reg_false_of_dom123_torus h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG
      (by rw [hnu]; exact s12L1158m_onto1 u _ hrho)
      (by rw [hnu]; exact s12L1158m_onto2 u _ hrho)
      (by rw [hnu]; exact s12L1158m_onto3 u _ hrho)
      0 (by rw [hnu]; exact s12L1158m_clos u _ hrho)

/-- **Unconditional closure of leaf `ZB1.1.5.6` (`O1Sing12Z1156`)**. -/
theorem sing12_Z1156_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z1156 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 4) (normA Q x 5)
        (normG Q x 1) (normG Q x 2)) :
    False := by
  obtain ⟨x, hnd, -, -, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨hg12, ha5, ha4, ha1, ha0, hc3, hc12, hc0⟩ := hall x hnd
  have hc1_eq : normC Q x 1 = -normC Q x 2 := by linear_combination hc12
  have hg2_eq : normG Q x 2 = -normG Q x 1 := by linear_combination hg12
  rw [hc0, hc1_eq, hc3, ha0, ha1, ha4, ha5] at hG
  by_cases ha2 : normA Q x 2 = 0
  · rw [ha2] at hG
    by_cases hc2 : normC Q x 2 = 0
    · rw [hc2, neg_zero] at hG
      have ha3 : normA Q x 3 ≠ 0 := by
        rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
        · fin_cases p <;> simp_all
        · fin_cases r <;> simp_all
      exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
    · by_cases ha3 : normA Q x 3 = 0
      · rw [ha3] at hG
        have hG' : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
            tauMat (fun _ ↦ s12Nu 0 (-normC Q x 2) (normC Q x 2) 0 (-0) 0 0 0 (-0) 0
              (normG Q x 1) (normG Q x 2)) i *ᵥ restrictV5 η := by simpa using hG
        exact false_of_sing12_N2k_pt h hnd.1 hnd.2.1 rfl rfl hc2 hg1 hg2 hg12 hG'
      · have hG' : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
            tauMat (fun _ ↦ s12Nu 0 (-normC Q x 2) (normC Q x 2) 0 (-0) 0 0 (normA Q x 3) (-0) 0
              (normG Q x 1) (normG Q x 2)) i *ᵥ restrictV5 η := by simpa using hG
        exact false_of_sing12_L118k_pt h hnd.1 hnd.2.1 rfl rfl hc2 ha3 hg1 hg2 hg12 hG'
  · let t : K := normG Q x 1 / normA Q x 2
    have ht : t ≠ 0 := div_ne_zero hg1 ha2
    set u : K := normA Q x 3 * t / normG Q x 1
    set k : K := normC Q x 2 * t ^ 2 / normG Q x 1
    have hnu : s12NuSc (normG Q x 1) t 0 (-normC Q x 2) (normC Q x 2) 0 0 0 (normA Q x 2)
        (normA Q x 3) 0 0 (normG Q x 2) = s12Nu 0 ((-1) * k) k 0 0 0 1 u 0 0 1 (-1) := by
      have ha2_sc : normA Q x 2 * t / normG Q x 1 = 1 := by dsimp [t]; field_simp [hg1, ha2]
      have hg2_sc : normG Q x 2 / normG Q x 1 = -1 := by rw [hg2_eq, neg_div, div_self hg1]
      simp only [s12NuSc, zero_mul, zero_div, neg_mul, neg_div, neg_one_mul, one_mul, ha2_sc, hg2_sc, u, k]
    exact s12_reg_false_of_dom123_torus h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG
      (by rw [hnu]; exact s12L1156m_onto1 u k)
      (by rw [hnu]; exact s12L1156m_onto2 u k)
      (by rw [hnu]; exact s12L1156m_onto3 u k)
      0 (by rw [hnu]; exact s12L1156m_clos u k)

/-- **Unconditional closure of leaf `ZB1.1.8` (`O1Sing12Z118`)**. -/
theorem sing12_Z118_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z118 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
        (normG Q x 1) (normG Q x 2)) :
    False := by
  obtain ⟨x, hnd, hg0, hg3, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨hg12, ha45, ha2, ha01, hc3, hc12, hc0⟩ := hall x hnd
  have ha0_eq : normA Q x 0 = -normA Q x 1 := by linear_combination ha01
  have ha4_eq : normA Q x 4 = -normA Q x 5 := by linear_combination ha45
  have hc1_eq : normC Q x 1 = -normC Q x 2 := by linear_combination hc12
  have hg2_eq : normG Q x 2 = -normG Q x 1 := by linear_combination hg12
  rw [hc0, hc1_eq, hc3, ha0_eq, ha2, ha4_eq] at hG
  by_cases hc2 : normC Q x 2 = 0
  · rw [hc2, neg_zero] at hG
    by_cases ha3 : normA Q x 3 = 0
    · rw [ha3] at hG
      by_cases ha1 : normA Q x 1 = 0
      · rw [ha1, neg_zero] at hG
        have ha5 : normA Q x 5 ≠ 0 := by
          rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
          · fin_cases p <;> simp_all
          · fin_cases r <;> simp_all
        -- Apply `false_of_sing12_N1_pt` to `revDirPoly Q` at the SAME point `x`!
        let Qr := revDirPoly Q
        have hQr : SingData Qr := singData_revDirPoly h
        have hnd_r : NondegOnW3 Qr {1, 2} x := nondegOnW3_12_revDirPoly.mpr hnd
        have hMA_r := (allDegCandidate_of_isBHCCPoly hQr.hQ).1.multiAffine
        have hGr : ∀ η i, restrictV4 (tauUp Qr (baseInit x) η i) =
            tauMat (fun _ ↦ s12Nu 0 0 0 0 (-(-normA Q x 5)) (-normA Q x 5) 0 0 0 0
              (normG Q x 2) (normG Q x 1)) i *ᵥ restrictV5 η := by
          have h0 := tauUp_eq_tauMat_of_hW123
            (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA_r hQr.hΔ hnd_r.1 hnd_r.2.1)
          change ∀ η i, restrictV4 (tauUp Qr (baseInit x) η i) =
            tauMat (fun _ ↦ cagVec (normC Qr x) (normA Qr x) (normG Qr x)) i *ᵥ restrictV5 η at h0
          have hrg0 : normG Qr x 0 = 0 := by simp [Qr, normG_revDirPoly, hg3]
          have hrg3 : normG Qr x 3 = 0 := by simp [Qr, normG_revDirPoly, hg0]
          rw [cagVec_eq_s12Nu _ _ _ hrg0 hrg3] at h0
          intro η i
          convert h0 η i using 2
          congr 1; funext r
          fin_cases r <;>
            simp [Qr, normC_revDirPoly, normA_revDirPoly, normG_revDirPoly, revW2Idx, s12Nu,
              hc0, hc1_eq, hc2, hc3, ha0_eq, ha1, ha2, ha3, ha4_eq]
        exact false_of_sing12_N1_pt hQr hnd_r.1 hnd_r.2.1
          (by simp [Qr, normG_revDirPoly]) (by simp [Qr, normG_revDirPoly]) (neg_ne_zero.mpr ha5) hg2 hg1 hGr
      · by_cases ha5 : normA Q x 5 = 0
        · rw [ha5, neg_zero] at hG
          exact false_of_sing12_N1_pt h hnd.1 hnd.2.1 rfl rfl ha1 hg1 hg2 hG
        · -- `N2_uv`: `a₃ = 0, c = 0, a₁ ≠ 0, a₅ ≠ 0`
          set u : K := normA Q x 1 / normG Q x 1
          set v : K := normA Q x 5 / normG Q x 1
          have hu : u ≠ 0 := div_ne_zero ha1 hg1
          have hv : v ≠ 0 := div_ne_zero ha5 hg1
          have hnu : s12NuSc (normG Q x 1) 1 0 0 0 0 (-normA Q x 1) (normA Q x 1) 0 0
              (-normA Q x 5) (normA Q x 5) (normG Q x 2) =
              s12Nu 0 0 0 0 (-1 * u) u 0 0 (-1 * v) v 1 (-1) := by
            have hg2_sc : normG Q x 2 / normG Q x 1 = -1 := by rw [hg2_eq, neg_div, div_self hg1]
            simp only [s12NuSc, mul_one, zero_mul, zero_div, neg_div, neg_one_mul, hg2_sc, u, v]
          exact s12_shear_dom123_torus h hnd.1 hnd.2.1 rfl rfl hg1 hg2 hg12 one_ne_zero hG
            (by rw [hnu]; exact s12N2uv_onto1 u v hu hv)
            (by rw [hnu]; exact s12N2uv_onto2 u v hu hv)
            (by rw [hnu]; exact s12N2uv_onto3 u v hu hv)
            (by rw [hnu]; exact s12N2uv_clos u v hu hv)
    · -- `c = 0, a₃ ≠ 0`
      by_cases ha1 : normA Q x 1 = 0
      · rw [ha1, neg_zero] at hG
        by_cases ha5 : normA Q x 5 = 0
        · rw [ha5, neg_zero] at hG
          exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
        · -- Apply `false_of_sing12_L4c_pt` to `revDirPoly Q` at the SAME point `x`!
          let Qr := revDirPoly Q
          have hQr : SingData Qr := singData_revDirPoly h
          have hnd_r : NondegOnW3 Qr {1, 2} x := nondegOnW3_12_revDirPoly.mpr hnd
          have hMA_r := (allDegCandidate_of_isBHCCPoly hQr.hQ).1.multiAffine
          have hGr : ∀ η i, restrictV4 (tauUp Qr (baseInit x) η i) =
              tauMat (fun _ ↦ s12Nu 0 0 0 0 (-(-normA Q x 5)) (-normA Q x 5) 0 (normA Q x 3) 0 0
                (normG Q x 2) (normG Q x 1)) i *ᵥ restrictV5 η := by
            have h0 := tauUp_eq_tauMat_of_hW123
              (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA_r hQr.hΔ hnd_r.1 hnd_r.2.1)
            change ∀ η i, restrictV4 (tauUp Qr (baseInit x) η i) =
              tauMat (fun _ ↦ cagVec (normC Qr x) (normA Qr x) (normG Qr x)) i *ᵥ restrictV5 η at h0
            have hrg0 : normG Qr x 0 = 0 := by simp [Qr, normG_revDirPoly, hg3]
            have hrg3 : normG Qr x 3 = 0 := by simp [Qr, normG_revDirPoly, hg0]
            rw [cagVec_eq_s12Nu _ _ _ hrg0 hrg3] at h0
            intro η i
            convert h0 η i using 2
            congr 1; funext r
            fin_cases r <;>
              simp [Qr, normC_revDirPoly, normA_revDirPoly, normG_revDirPoly, revW2Idx, s12Nu,
                hc0, hc1_eq, hc2, hc3, ha0_eq, ha1, ha2, ha4_eq]
          exact false_of_sing12_L4c_pt hQr hnd_r.1 hnd_r.2.1
            (by simp [Qr, normG_revDirPoly]) (by simp [Qr, normG_revDirPoly]) (neg_ne_zero.mpr ha5) ha3 hg2 hg1 hGr
      · by_cases ha5 : normA Q x 5 = 0
        · rw [ha5, neg_zero] at hG
          exact false_of_sing12_L4c_pt h hnd.1 hnd.2.1 rfl rfl ha1 ha3 hg1 hg2 hG
        · -- `L118_k0uv`: `a₃ ≠ 0, c = 0, a₁ ≠ 0, a₅ ≠ 0`
          let t : K := normG Q x 1 / normA Q x 3
          have ht : t ≠ 0 := div_ne_zero hg1 ha3
          set u : K := normA Q x 1 * t / normG Q x 1
          set v : K := normA Q x 5 * t / normG Q x 1
          have hu : u ≠ 0 := div_ne_zero (mul_ne_zero ha1 ht) hg1
          have hv : v ≠ 0 := div_ne_zero (mul_ne_zero ha5 ht) hg1
          have hnu : s12NuSc (normG Q x 1) t 0 0 0 0 (-normA Q x 1) (normA Q x 1) 0 (normA Q x 3)
              (-normA Q x 5) (normA Q x 5) (normG Q x 2) =
              s12Nu 0 0 0 0 ((-1) * u) u 0 1 ((-1) * v) v 1 (-1) := by
            have ha3_sc : normA Q x 3 * t / normG Q x 1 = 1 := by dsimp [t]; field_simp [hg1, ha3]
            have hg2_sc : normG Q x 2 / normG Q x 1 = -1 := by rw [hg2_eq, neg_div, div_self hg1]
            simp only [s12NuSc, zero_mul, zero_div, neg_mul, neg_div, neg_one_mul, one_mul, ha3_sc, hg2_sc, u, v]
          exact s12_reg_false_of_dom123_torus h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG
            (by rw [hnu]; exact s12L118uv_onto1 u v hu hv)
            (by rw [hnu]; exact s12L118uv_onto2 u v hu hv)
            (by rw [hnu]; exact s12L118uv_onto3 u v hu hv)
            0 (by rw [hnu]; exact s12L118uv_clos u v hu hv)
  · -- `c₂ ≠ 0`
    by_cases ha3 : normA Q x 3 = 0
    · rw [ha3] at hG
      exact false_of_sing12_N2k_pt h hnd.1 hnd.2.1 rfl rfl hc2 hg1 hg2 hg12 hG
    · exact false_of_sing12_L118k_pt h hnd.1 hnd.2.1 rfl rfl hc2 ha3 hg1 hg2 hg12 hG

#print axioms sing12_Z1133_false
#print axioms sing12_Z1158_false
#print axioms sing12_Z1156_false
#print axioms sing12_Z118_false

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore
