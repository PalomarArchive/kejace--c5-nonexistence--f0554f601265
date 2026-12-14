/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12OffCoreZ

/-!
# Off-Core Closure for `Sing {1,2}`: Leaves `Z4a`, `Z4b`, `Z4c`, and `N1`

This module closes unconditionally:
* `sing12_Z4a_false`: leaf `ZB4a.1` (`O1Sing12Z4a`; yields `O1Sing12Z5b` via `revDirPoly`).
* `sing12_Z4b_false`: leaf `ZB4b.1` (`O1Sing12Z4b`; yields `O1Sing12Z5a` via `revDirPoly`).
* `false_of_sing12_L4c_pt` & `false_of_sing12_N1_pt`: pointwise kills for `L4c` (`a₃ ≠ 0`) and `N1`
  (`a₃ = 0`), reused in `Z118`.
* `sing12_Z4c_false`: leaf `ZB4c.1` (`O1Sing12Z4c`; yields `O1Sing12Z5c` via `revDirPoly`).

Notice: NO `L1` or `L3` link certificate is needed here! Since `Dom = {1, 2}` already implies
`G 0 = G 1 ≠ 0` and `G 2 ≠ 0`, splitting on `G 3 = 0` vs `G 3 ≠ 0` closes `G 3 = 0` via
`s12_false_of_van_surj_torus` (face `b = 3`) and `G 3 ≠ 0` via `s12_reg_false_of_closure_torus`
(or `s12_false_of_l1l2_shear_torus` on `N1` at `ρ = -1`).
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

/-! ### Section 1: Spanning Bases for `U = {0, 1, 2}` Closures -/

private def wBasis3 : Fin 3 → Fin 15 → K :=
  ![Pi.single 10 1, Pi.single 13 1, Pi.single 14 1]

private def wBasis4b (rho : K) : Fin 4 → Fin 15 → K :=
  ![Pi.single 10 1, Pi.single 13 1, Pi.single 14 1,
    ![0, 0, 0, 0, 0, 0, 0, 0, -rho, 0, 0, 0, 1, 0, 0]]

private def wBasis4N1 : Fin 4 → Fin 15 → K :=
  ![Pi.single 10 1, Pi.single 12 1, Pi.single 13 1, Pi.single 14 1]

/-! ### Section 2: Generated `S03Onto` and `RLDualInv` Certificates -/

private theorem s12L4a_onto1 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 0 1 0 u 0 0 1 rho) 1 := by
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
  have q5 := hU 14
  rw [s12ColN_1_14] at q5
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
    linear_combination (1 : K) * q2
  · show U 3 = 0
    linear_combination (1 : K) * q3 + ((-1) : K) * q9
  · show U 4 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q5 + ((-1) : K) * q10 + ((-1) : K) * q11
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

private theorem s12L4a_onto2 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 0 1 0 u 0 0 1 rho) 2 := by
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
    linear_combination (1 : K) * q2
  · show U 3 = 0
    linear_combination (1 : K) * q3
  · show U 4 = 0
    linear_combination (1 : K) * q4 + ((-1) : K) * q10 + ((-1) : K) * q13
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

private theorem s12L4a_clos (u rho : K) (hr : rho ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 0 1 0 u 0 0 1 rho) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p3 : ∀ U ∈ W, ((-1) : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), ((-1) : K)), ((19 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_19]
        linear_combination (1 : K) * p2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_19] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (((-1) * rho) : K) * U 3 + (1 : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), (((-1) * rho) : K)), ((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_17] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 3 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((11 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_11]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_24] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p11 : ∀ U ∈ W, ((-1) : K) * U 4 + (((-1) * u) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), ((-1) : K)), ((20 : Fin 26), (1 : K)), ((21 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_20, s12ColN_0_21]
        linear_combination (1 : K) * p9 U' hU' + (1 : K) * p10 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_20, s12ColN_1_21] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (rho : K) * U 4 + ((-1) : K) * U 8 + ((rho * u) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (rho : K)), ((18 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        linear_combination ((rho * u) : K) * p8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p13 : ∀ U ∈ W, ((-1) : K) * U 11 + (1 : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((14 : Fin 26), ((-1) : K)), ((21 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_14, s12ColN_2_21]
        linear_combination (((-1) + u) : K) * p8 U' hU' + (1 : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_14, s12ColN_1_21] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (1 : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((20 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_20]
        linear_combination (rho : K) * p8 U' hU' + (rho : K) * p13 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_20] at key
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
    linear_combination (1 : K) * q1
  · show U 3 = 0
    linear_combination ((-1) : K) * q3
  · show U 4 = 0
    linear_combination (((-1) * u) : K) * q8 + ((-1) : K) * q11
  · show U 5 = 0
    linear_combination ((-1) : K) * q8 + (1 : K) * q10
  · show U 6 = 0
    linear_combination (((-1) * rho) : K) * q8 + (1 : K) * q9
  · show U 7 = 0
    linear_combination (1 : K) * q2
  · show U 8 = 0
    linear_combination (((-1) * rho) : K) * q11 + ((-1) : K) * q12
  · show U 9 = 0
    linear_combination (((-1) * rho) : K) * q3 + (1 : K) * q5
  · show U 10 = 0
    linear_combination (1 : K) * q6
  · show U 11 = 0
    linear_combination (1 : K) * q8
  · show U 12 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q13
  · show U 13 = 0
    linear_combination (1 : K) * q14
  · show U 14 = 0
    linear_combination (1 : K) * q3 + (1 : K) * q7

private theorem s12L4a_clos012 (u rho : K) (hr : rho ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2} : Finset (Fin 5)) ({0, 1, 2} : Finset (Fin 5))
      (s12Nu 0 0 0 0 0 1 0 u 0 0 1 rho) W → ∀ U ∈ W, ∃ c : Fin 3 → K, U = ∑ i : Fin 3, c i • wBasis3 i := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p3 : ∀ U ∈ W, ((-1) : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), ((-1) : K)), ((19 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_19]
        linear_combination (1 : K) * p2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_19] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (((-1) * rho) : K) * U 3 + (1 : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), (((-1) * rho) : K)), ((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_17] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_24] at key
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
  have p9 : ∀ U ∈ W, ((-1) : K) * U 4 + (((-1) * u) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), ((-1) : K)), ((20 : Fin 26), (1 : K)), ((21 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_20, s12ColN_0_21]
        linear_combination (1 : K) * p7 U' hU' + (1 : K) * p8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_20, s12ColN_1_21] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (rho : K) * U 4 + ((-1) : K) * U 8 + ((rho * u) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (rho : K)), ((18 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        linear_combination ((rho * u) : K) * p6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p11 : ∀ U ∈ W, ((-1) : K) * U 11 + (1 : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((14 : Fin 26), ((-1) : K)), ((21 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_14, s12ColN_2_21]
        linear_combination (((-1) + u) : K) * p6 U' hU' + (1 : K) * p9 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_14, s12ColN_1_21] at key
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
  refine ⟨![U 10, U 13, U 14], ?_⟩
  apply sub_eq_zero.mp
  refine s03_eq_zero_of _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change U 0 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 0 = 0
    have hgoal : U 0 = 0 := by
      linear_combination (1 : K) * q0
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 1 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 1 = 0
    have hgoal : U 1 = 0 := by
      linear_combination (1 : K) * q4
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 2 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 2 = 0
    have hgoal : U 2 = 0 := by
      linear_combination (1 : K) * q1
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 3 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 3 = 0
    have hgoal : U 3 = 0 := by
      linear_combination ((-1) : K) * q3
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 4 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 4 = 0
    have hgoal : U 4 = 0 := by
      linear_combination (((-1) * u) : K) * q6 + ((-1) : K) * q9
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 5 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 5 = 0
    have hgoal : U 5 = 0 := by
      linear_combination ((-1) : K) * q6 + (1 : K) * q8
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 6 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 6 = 0
    have hgoal : U 6 = 0 := by
      linear_combination (((-1) * rho) : K) * q6 + (1 : K) * q7
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 7 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 7 = 0
    have hgoal : U 7 = 0 := by
      linear_combination (1 : K) * q2
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 8 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 8 = 0
    have hgoal : U 8 = 0 := by
      linear_combination (((-1) * rho) : K) * q9 + ((-1) : K) * q10
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 9 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 9 = 0
    have hgoal : U 9 = 0 := by
      linear_combination (((-1) * rho) : K) * q3 + (1 : K) * q5
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · simp [Fin.sum_univ_succ, wBasis3]
  · change U 11 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 11 = 0
    have hgoal : U 11 = 0 := by
      linear_combination (1 : K) * q6
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 12 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 12 = 0
    have hgoal : U 12 = 0 := by
      linear_combination (1 : K) * q6 + (1 : K) * q11
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · simp [Fin.sum_univ_succ, wBasis3]
  · simp [Fin.sum_univ_succ, wBasis3]

private theorem s12L4b_onto1 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 1 0 0 u 0 0 1 rho) 1 := by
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
    linear_combination (1 : K) * q2
  · show U 3 = 0
    linear_combination (1 : K) * q3
  · show U 4 = 0
    linear_combination (1 : K) * q4 + (((-1) * u) : K) * q6 + (u : K) * q11
  · show U 5 = 0
    linear_combination ((-1) : K) * q6 + (1 : K) * q11 + (1 : K) * q14
  · show U 6 = 0
    linear_combination (((-1) * rho) : K) * q6 + (rho : K) * q11 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q9 + (((-1) * rho) : K) * q10 + (((-1) * rho) : K) * q11
  · show U 9 = 0
    linear_combination (((-1) * rho) : K) * q5 + (1 : K) * q8
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    linear_combination (1 : K) * q6 + ((-1) : K) * q11
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination (1 : K) * q5

private theorem s12L4b_onto2 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 1 0 0 u 0 0 1 rho) 2 := by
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
    linear_combination (1 : K) * q2
  · show U 3 = 0
    exact (mul_eq_zero.mp (show rho * (U 3) = 0 by linear_combination (rho : K) * q3 + ((-1) : K) * q6)).resolve_left hr
  · show U 4 = 0
    exact (mul_eq_zero.mp (show rho * (U 4) = 0 by linear_combination (rho : K) * q4 + ((-1) : K) * q7)).resolve_left hr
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

private theorem s12L4b_clos (u rho : K) (hr : rho ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 1 0 0 u 0 0 1 rho) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11] at key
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
  have p5 : ∀ U ∈ W, ((-1) : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((13 : Fin 26), (rho : K)), ((17 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_13, s12ColN_2_17]
        linear_combination (rho : K) * p2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_13, s12ColN_1_17] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((15 : Fin 26), (((-1) * u) : K)), ((21 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_15, s12ColN_2_21]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_15, s12ColN_1_21] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), ((-1) : K)), ((21 : Fin 26), (1 : K)), ((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_15, s12ColN_2_21, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_15, s12ColN_1_21, s12ColN_1_24] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((14 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_14]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_14] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (rho : K) * U 11 + (rho : K) * U 12 + ((-1) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((15 : Fin 26), (rho : K)), ((20 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_15, s12ColN_3_20]
        linear_combination (rho : K) * p6 U' hU' + (((-1) * rho) : K) * p7 U' hU' + (rho : K) * p8 U' hU' + (rho : K) * p10 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_15, s12ColN_1_20] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (1 : K) * U 8 + (rho : K) * U 12 + (rho : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((18 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_18]
        linear_combination (rho : K) * p10 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_18] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_13] at key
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
    linear_combination (1 : K) * q1
  · show U 3 = 0
    linear_combination (1 : K) * q2
  · show U 4 = 0
    linear_combination (1 : K) * q6
  · show U 5 = 0
    linear_combination (1 : K) * q7
  · show U 6 = 0
    linear_combination (rho : K) * q7 + (((-1) * rho) : K) * q8 + (1 : K) * q9
  · show U 7 = 0
    linear_combination (1 : K) * q3
  · show U 8 = 0
    linear_combination (((-1) * rho) : K) * q7 + (rho : K) * q8 + (((-1) + ((-1) * rho)) : K) * q10 + ((-1) : K) * q12 + (1 : K) * q13
  · show U 9 = 0
    linear_combination ((-1) : K) * q5
  · show U 10 = 0
    linear_combination (1 : K) * q11
  · show U 11 = 0
    linear_combination ((-1) : K) * q7 + (1 : K) * q8
  · show U 12 = 0
    exact (mul_eq_zero.mp (show rho * (U 12) = 0 by linear_combination (rho : K) * q7 + (((-1) * rho) : K) * q8 + (1 : K) * q10 + (1 : K) * q12)).resolve_left hr
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination (1 : K) * q14

private theorem s12L4b_clos012 (u rho : K) (hr : rho ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2} : Finset (Fin 5)) ({0, 1, 2} : Finset (Fin 5))
      (s12Nu 0 0 0 0 1 0 0 u 0 0 1 rho) W → ∀ U ∈ W, ∃ c : Fin 4 → K, U = ∑ i : Fin 4, c i • (wBasis4b rho) i := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11] at key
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
  have p5 : ∀ U ∈ W, ((-1) : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((13 : Fin 26), (rho : K)), ((17 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_13, s12ColN_2_17]
        linear_combination (rho : K) * p2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_13, s12ColN_1_17] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((15 : Fin 26), (((-1) * u) : K)), ((21 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_15, s12ColN_2_21]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_15, s12ColN_1_21] at key
    linear_combination key
  have p7 : ∀ U ∈ W, ((-1) : K) * U 8 + (((-1) * rho) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((14 : Fin 26), (rho : K)), ((18 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_14, s12ColN_2_18]
        linear_combination (rho : K) * p6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_14, s12ColN_1_18] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), ((-1) : K)), ((21 : Fin 26), (1 : K)), ((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_15, s12ColN_2_21, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_15, s12ColN_1_21, s12ColN_1_24] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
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
  refine ⟨![U 10, U 13, U 14, U 12], ?_⟩
  apply sub_eq_zero.mp
  refine s03_eq_zero_of _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change U 0 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 0 = 0
    have hgoal : U 0 = 0 := by
      linear_combination (1 : K) * q0
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 1 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 1 = 0
    have hgoal : U 1 = 0 := by
      linear_combination (1 : K) * q4
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 2 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 2 = 0
    have hgoal : U 2 = 0 := by
      linear_combination (1 : K) * q1
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 3 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 3 = 0
    have hgoal : U 3 = 0 := by
      linear_combination (1 : K) * q2
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 4 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 4 = 0
    have hgoal : U 4 = 0 := by
      linear_combination (1 : K) * q6
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 5 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 5 = 0
    have hgoal : U 5 = 0 := by
      linear_combination (1 : K) * q8
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 6 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 6 = 0
    have hgoal : U 6 = 0 := by
      linear_combination (rho : K) * q8 + (((-1) * rho) : K) * q9 + (1 : K) * q10
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 7 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 7 = 0
    have hgoal : U 7 = 0 := by
      linear_combination (1 : K) * q3
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 8 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 8 = 0
    have hgoal : U 8 - (U 12 * (((-1) * rho))) = 0 := by
      linear_combination ((-1) : K) * q7
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 9 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 9 = 0
    have hgoal : U 9 = 0 := by
      linear_combination ((-1) : K) * q5
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 10 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 10 = 0
    simp [Fin.sum_univ_succ, wBasis4b]
  · change U 11 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 11 = 0
    have hgoal : U 11 = 0 := by
      linear_combination ((-1) : K) * q8 + (1 : K) * q9
    simp [Fin.sum_univ_succ, wBasis4b]
    linear_combination hgoal
  · change U 12 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 12 = 0
    simp [Fin.sum_univ_succ, wBasis4b]
  · change U 13 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 13 = 0
    simp [Fin.sum_univ_succ, wBasis4b]
  · change U 14 - (∑ i : Fin 4, (![U 10, U 13, U 14, U 12] : Fin 4 → K) i • (wBasis4b rho) i) 14 = 0
    simp [Fin.sum_univ_succ, wBasis4b]

private theorem s12L4c_onto1 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 ((-1)) 1 0 u 0 0 1 rho) 1 := by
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
    linear_combination (1 : K) * q2
  · show U 3 = 0
    linear_combination (1 : K) * q3 + (1 : K) * q5
  · show U 4 = 0
    linear_combination (1 : K) * q4 + (u : K) * q6 + ((-1) : K) * q10 + (((-1) + u) : K) * q11
  · show U 5 = 0
    linear_combination (1 : K) * q6 + (1 : K) * q11 + (1 : K) * q14
  · show U 6 = 0
    linear_combination (rho : K) * q6 + (rho : K) * q11 + (1 : K) * q13
  · show U 7 = 0
    linear_combination (1 : K) * q12
  · show U 8 = 0
    linear_combination (1 : K) * q9 + (((-1) * rho) : K) * q10 + (((-1) * rho) : K) * q11
  · show U 9 = 0
    linear_combination (rho : K) * q5 + (1 : K) * q8
  · show U 10 = 0
    linear_combination (1 : K) * q7
  · show U 11 = 0
    linear_combination ((-1) : K) * q6 + ((-1) : K) * q11
  · show U 12 = 0
    linear_combination (1 : K) * q11
  · show U 13 = 0
    linear_combination (1 : K) * q10
  · show U 14 = 0
    linear_combination ((-1) : K) * q5

private theorem s12L4c_onto2 (u rho : K) (hr : rho ≠ 0) :
    S03Onto (s12Nu 0 0 0 0 ((-1)) 1 0 u 0 0 1 rho) 2 := by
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
    linear_combination (1 : K) * q2
  · show U 3 = 0
    exact (mul_eq_zero.mp (show rho * (U 3) = 0 by linear_combination (rho : K) * q3 + (1 : K) * q6)).resolve_left hr
  · show U 4 = 0
    exact (mul_eq_zero.mp (show rho * (U 4) = 0 by linear_combination (rho : K) * q4 + (1 : K) * q7 + (((-1) * rho) : K) * q10 + (((-1) * rho) : K) * q13)).resolve_left hr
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

private theorem s12L4c_clos (u rho : K) (hr : rho ≠ 0) (hu : u ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 ((-1)) 1 0 u 0 0 1 rho) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (u : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((8 : Fin 26), (((-1) * rho) : K)), ((17 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_8, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_8, s12ColN_1_17] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), (1 : K)), ((21 : Fin 26), (1 : K)), ((24 : Fin 26), (1 : K))])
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
  have p8 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 4 + (u : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_14, s12ColN_0_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_14, s12ColN_1_15] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (rho : K) * U 4 + ((-1) : K) * U 8 + ((rho * u) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (rho : K)), ((18 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        linear_combination (((-1) * rho * u) : K) * p6 U' hU' + ((rho * u) : K) * p7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p11 : ∀ U ∈ W, ((2 * u) : K) * U 4 + ((u + (2 * (u ^ 2))) : K) * U 11 + (u : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((9 : Fin 26), ((-1) : K)), ((12 : Fin 26), ((2 * u) : K)), ((14 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_9, s12ColN_2_12, s12ColN_2_14]
        linear_combination ((((-1) * u) + ((-1) * (u ^ 2))) : K) * p6 U' hU' + ((u + (u ^ 2)) : K) * p7 U' hU' + (u : K) * p9 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_9, s12ColN_1_12, s12ColN_1_14] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (u : K) * U 11 + (((-1) * u) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((14 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_14]
        linear_combination (((-2) * u) : K) * p9 U' hU' + (1 : K) * p11 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_14] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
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
    linear_combination (1 : K) * q0
  · show U 1 = 0
    linear_combination (1 : K) * q4
  · show U 2 = 0
    linear_combination (1 : K) * q1
  · show U 3 = 0
    linear_combination (1 : K) * q3
  · show U 4 = 0
    linear_combination (u : K) * q6 + (((-1) * u) : K) * q7 + (1 : K) * q9
  · show U 5 = 0
    linear_combination (1 : K) * q6
  · show U 6 = 0
    linear_combination (rho : K) * q6 + (((-1) * rho) : K) * q7 + (1 : K) * q8
  · show U 7 = 0
    linear_combination (1 : K) * q2
  · show U 8 = 0
    linear_combination (rho : K) * q9 + ((-1) : K) * q10
  · show U 9 = 0
    exact (mul_eq_zero.mp (show u * (U 9) = 0 by linear_combination (1 : K) * q5)).resolve_left hu
  · show U 10 = 0
    linear_combination (1 : K) * q13
  · show U 11 = 0
    linear_combination ((-1) : K) * q6 + (1 : K) * q7
  · show U 12 = 0
    exact (mul_eq_zero.mp (show u * (U 12) = 0 by linear_combination (u : K) * q6 + (((-1) * u) : K) * q7 + (((-2) * u) : K) * q9 + (1 : K) * q11)).resolve_left hu
  · show U 13 = 0
    exact (mul_eq_zero.mp (show u * (U 13) = 0 by linear_combination (((-1) * u) : K) * q6 + (u : K) * q7 + ((-1) : K) * q12)).resolve_left hu
  · show U 14 = 0
    exact (mul_eq_zero.mp (show u * (U 14) = 0 by linear_combination (1 : K) * q14)).resolve_left hu

private theorem s12L4c_clos012 (u rho : K) (hr : rho ≠ 0) (hu : u ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2} : Finset (Fin 5)) ({0, 1, 2} : Finset (Fin 5))
      (s12Nu 0 0 0 0 ((-1)) 1 0 u 0 0 1 rho) W → ∀ U ∈ W, ∃ c : Fin 3 → K, U = ∑ i : Fin 3, c i • wBasis3 i := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (u : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((8 : Fin 26), (((-1) * rho) : K)), ((17 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_8, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_8, s12ColN_1_17] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), (1 : K)), ((21 : Fin 26), (1 : K)), ((24 : Fin 26), (1 : K))])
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
  have p8 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 4 + (u : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_14, s12ColN_0_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_14, s12ColN_1_15] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (rho : K) * U 4 + ((-1) : K) * U 8 + ((rho * u) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (rho : K)), ((18 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        linear_combination (((-1) * rho * u) : K) * p6 U' hU' + ((rho * u) : K) * p7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p11 : ∀ U ∈ W, ((2 * u) : K) * U 4 + ((u + (2 * (u ^ 2))) : K) * U 11 + (u : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((9 : Fin 26), ((-1) : K)), ((12 : Fin 26), ((2 * u) : K)), ((14 : Fin 26), (u : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_9, s12ColN_2_12, s12ColN_2_14]
        linear_combination ((((-1) * u) + ((-1) * (u ^ 2))) : K) * p6 U' hU' + ((u + (u ^ 2)) : K) * p7 U' hU' + (u : K) * p9 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_9, s12ColN_1_12, s12ColN_1_14] at key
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
  refine ⟨![U 10, U 13, U 14], ?_⟩
  apply sub_eq_zero.mp
  refine s03_eq_zero_of _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change U 0 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 0 = 0
    have hgoal : U 0 = 0 := by
      linear_combination (1 : K) * q0
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 1 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 1 = 0
    have hgoal : U 1 = 0 := by
      linear_combination (1 : K) * q4
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 2 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 2 = 0
    have hgoal : U 2 = 0 := by
      linear_combination (1 : K) * q1
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 3 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 3 = 0
    have hgoal : U 3 = 0 := by
      linear_combination (1 : K) * q3
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 4 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 4 = 0
    have hgoal : U 4 = 0 := by
      linear_combination (u : K) * q6 + (((-1) * u) : K) * q7 + (1 : K) * q9
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 5 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 5 = 0
    have hgoal : U 5 = 0 := by
      linear_combination (1 : K) * q6
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 6 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 6 = 0
    have hgoal : U 6 = 0 := by
      linear_combination (rho : K) * q6 + (((-1) * rho) : K) * q7 + (1 : K) * q8
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 7 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 7 = 0
    have hgoal : U 7 = 0 := by
      linear_combination (1 : K) * q2
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 8 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 8 = 0
    have hgoal : U 8 = 0 := by
      linear_combination (rho : K) * q9 + ((-1) : K) * q10
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 9 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 9 = 0
    have hgoal : U 9 = 0 := by
      exact (mul_eq_zero.mp (show u * (U 9) = 0 by linear_combination (1 : K) * q5)).resolve_left hu
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · simp [Fin.sum_univ_succ, wBasis3]
  · change U 11 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 11 = 0
    have hgoal : U 11 = 0 := by
      linear_combination ((-1) : K) * q6 + (1 : K) * q7
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · change U 12 - (∑ i : Fin 3, (![U 10, U 13, U 14] : Fin 3 → K) i • wBasis3 i) 12 = 0
    have hgoal : U 12 = 0 := by
      exact (mul_eq_zero.mp (show u * (U 12) = 0 by linear_combination (u : K) * q6 + (((-1) * u) : K) * q7 + (((-2) * u) : K) * q9 + (1 : K) * q11)).resolve_left hu
    simp [Fin.sum_univ_succ, wBasis3]
    linear_combination hgoal
  · simp [Fin.sum_univ_succ, wBasis3]
  · simp [Fin.sum_univ_succ, wBasis3]

private theorem s12N1_clos012 (rho : K) (hr : rho ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2} : Finset (Fin 5)) ({0, 1, 2} : Finset (Fin 5))
      (s12Nu 0 0 0 0 ((-1)) 1 0 0 0 0 1 rho) W → ∀ U ∈ W, ∃ c : Fin 4 → K, U = ∑ i : Fin 4, c i • wBasis4N1 i := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_14, s12ColN_0_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_14, s12ColN_1_15] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (((-1) * rho) : K) * U 3 + (1 : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), (((-1) * rho) : K)), ((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_17] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (((-1) * rho) : K) * U 4 + (1 : K) * U 8 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (((-1) * rho) : K)), ((18 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), (1 : K)), ((21 : Fin 26), (1 : K)), ((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_15, s12ColN_2_21, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_15, s12ColN_1_21, s12ColN_1_24] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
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
  refine ⟨![U 10, U 12, U 13, U 14], ?_⟩
  apply sub_eq_zero.mp
  refine s03_eq_zero_of _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · change U 0 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 0 = 0
    have hgoal : U 0 = 0 := by
      linear_combination (1 : K) * q0
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · change U 1 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 1 = 0
    have hgoal : U 1 = 0 := by
      linear_combination (1 : K) * q5
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · change U 2 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 2 = 0
    have hgoal : U 2 = 0 := by
      linear_combination (1 : K) * q1
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · change U 3 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 3 = 0
    have hgoal : U 3 = 0 := by
      linear_combination (1 : K) * q3
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · change U 4 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 4 = 0
    have hgoal : U 4 = 0 := by
      linear_combination (1 : K) * q4
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · change U 5 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 5 = 0
    have hgoal : U 5 = 0 := by
      linear_combination (1 : K) * q8
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · change U 6 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 6 = 0
    have hgoal : U 6 = 0 := by
      linear_combination (rho : K) * q8 + (((-1) * rho) : K) * q9 + (1 : K) * q10
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · change U 7 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 7 = 0
    have hgoal : U 7 = 0 := by
      linear_combination (1 : K) * q2
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · change U 8 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 8 = 0
    have hgoal : U 8 = 0 := by
      linear_combination (rho : K) * q4 + (1 : K) * q7
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · change U 9 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 9 = 0
    have hgoal : U 9 = 0 := by
      linear_combination (rho : K) * q3 + (1 : K) * q6
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · simp [Fin.sum_univ_succ, wBasis4N1]
  · change U 11 - (∑ i : Fin 4, (![U 10, U 12, U 13, U 14] : Fin 4 → K) i • wBasis4N1 i) 11 = 0
    have hgoal : U 11 = 0 := by
      linear_combination ((-1) : K) * q8 + (1 : K) * q9
    simp [Fin.sum_univ_succ, wBasis4N1]
    linear_combination hgoal
  · simp [Fin.sum_univ_succ, wBasis4N1]
  · simp [Fin.sum_univ_succ, wBasis4N1]
  · simp [Fin.sum_univ_succ, wBasis4N1]

private theorem s12N1_closAll (rho : K) (hr : rho ≠ 0) (hr1 : (1 + rho) ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 ((-1)) 1 0 0 0 0 1 rho) W → ∀ U ∈ W, ∃ s : K, U = s • (0 : Fin 15 → K) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_14, s12ColN_0_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_14, s12ColN_1_15] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (((-1) * rho) : K) * U 3 + (1 : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), (((-1) * rho) : K)), ((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_17] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (((-1) * rho) : K) * U 4 + (1 : K) * U 8 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (((-1) * rho) : K)), ((18 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p8 : ∀ U ∈ W, ((-1) : K) * U 4 + (((-1) + ((-1) * rho)) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), ((-1) : K)), ((20 : Fin 26), (1 : K)), ((21 : Fin 26), (((-1) * rho) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_20, s12ColN_2_21]
        linear_combination (rho : K) * p4 U' hU' + (1 : K) * p7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_20, s12ColN_1_21] at key
    linear_combination key
  have p9 : ∀ U ∈ W, ((1 + rho) : K) * U 5 + (((-1) + ((-1) * rho)) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), ((1 + rho) : K)), ((24 : Fin 26), ((1 + rho) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_15, s12ColN_2_24]
        linear_combination (1 : K) * p4 U' hU' + (1 : K) * p8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_15, s12ColN_1_24] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 6 + (rho : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p12 : ∀ U ∈ W, ((1 + rho) : K) * U 11 + (((-1) + ((-1) * rho)) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((14 : Fin 26), ((1 + rho) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_14]
        linear_combination ((-1) : K) * p9 U' hU' + ((1 + rho) : K) * p10 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_14] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (1 : K) * U 3 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((11 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_11]
        ring) U hU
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
    linear_combination (1 : K) * q5
  · show U 2 = 0
    linear_combination (1 : K) * q1
  · show U 3 = 0
    linear_combination (1 : K) * q3
  · show U 4 = 0
    linear_combination (1 : K) * q4
  · show U 5 = 0
    exact (mul_eq_zero.mp (show (1 + rho) * (U 5) = 0 by linear_combination ((-1) : K) * q4 + ((-1) : K) * q8 + (1 : K) * q9)).resolve_left hr1
  · show U 6 = 0
    exact (mul_eq_zero.mp (show (1 + rho) * (U 6) = 0 by linear_combination (((-1) * rho) : K) * q4 + (((-1) * rho) : K) * q8 + (rho : K) * q9 + ((((-1) * rho) + ((-1) * (rho ^ 2))) : K) * q10 + ((1 + rho) : K) * q11)).resolve_left hr1
  · show U 7 = 0
    linear_combination (1 : K) * q2
  · show U 8 = 0
    linear_combination (rho : K) * q4 + (1 : K) * q7
  · show U 9 = 0
    linear_combination (rho : K) * q3 + (1 : K) * q6
  · show U 10 = 0
    linear_combination (1 : K) * q13
  · show U 11 = 0
    exact (mul_eq_zero.mp (show (1 + rho) * (U 11) = 0 by linear_combination (1 : K) * q4 + (1 : K) * q8 + ((-1) : K) * q9 + ((1 + rho) : K) * q10)).resolve_left hr1
  · show U 12 = 0
    exact (mul_eq_zero.mp (show (1 + rho) * (U 12) = 0 by linear_combination ((-1) : K) * q4 + ((-1) : K) * q8)).resolve_left hr1
  · show U 13 = 0
    exact (mul_eq_zero.mp (show (1 + rho) * (U 13) = 0 by linear_combination (1 : K) * q4 + (1 : K) * q8 + ((-1) : K) * q9 + ((1 + rho) : K) * q10 + ((-1) : K) * q12)).resolve_left hr1
  · show U 14 = 0
    linear_combination ((-1) : K) * q3 + (1 : K) * q14

private theorem s12N1_m1_clos  :
    ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2} : Finset (Fin 5)) Finset.univ
      (s12Nu 0 0 0 0 ((-1)) 1 0 0 0 0 1 ((-1))) W → ∀ U ∈ W, ∀ r : Fin 15, r ≠ 12 → r ≠ 13 → U r = 0 := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((10 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_10] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_13] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_12, s12ColN_0_14, s12ColN_0_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_14, s12ColN_1_15] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((6 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_6] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 3 + (1 : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((11 : Fin 26), (1 : K)), ((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_11, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_11, s12ColN_1_17] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 4 + (1 : K) * U 8 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((12 : Fin 26), (1 : K)), ((18 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_12, s12ColN_2_18]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_12, s12ColN_1_18] at key
    linear_combination key
  have p8 : ∀ U ∈ W, ((-1) : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((14 : Fin 26), (1 : K)), ((20 : Fin 26), (1 : K)), ((24 : Fin 26), ((-1) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_14, s12ColN_2_20, s12ColN_2_24]
        linear_combination (1 : K) * p7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_14, s12ColN_1_20, s12ColN_1_24] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 5 + (1 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((24 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_24] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 6 + ((-1) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_23] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (1 : K) * U 3 + (1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((11 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_11]
        ring) U hU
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
    linear_combination (1 : K) * q5
  · show U 2 = 0
    linear_combination (1 : K) * q1
  · show U 3 = 0
    linear_combination (1 : K) * q3
  · show U 4 = 0
    linear_combination (1 : K) * q4
  · show U 5 = 0
    linear_combination ((-1) : K) * q8
  · show U 6 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q9 + (1 : K) * q10
  · show U 7 = 0
    linear_combination (1 : K) * q2
  · show U 8 = 0
    linear_combination ((-1) : K) * q4 + (1 : K) * q7
  · show U 9 = 0
    linear_combination ((-1) : K) * q3 + (1 : K) * q6
  · show U 10 = 0
    linear_combination (1 : K) * q11
  · show U 11 = 0
    linear_combination (1 : K) * q8 + (1 : K) * q9
  · exact (h12 rfl).elim
  · exact (h13 rfl).elim
  · show U 14 = 0
    linear_combination ((-1) : K) * q3 + (1 : K) * q12

/-! ### Section 3: VAN-SURJ Face-3 Surjectivity Witnesses and Leaf Closures -/

private lemma sum_single_mul_val (i : Fin 15) (y : Fin 15 → K) :
    ∑ r : Fin 15, (Pi.single i (1 : K) : Fin 15 → K) r * y r = y i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem s12L4a_van_surj (u rho : K) (y : Fin 15 → K) :
    ∃ u' : Fin 26 → K, ∀ i : Fin 3,
      s03Pair (wBasis3 i) (s12Nu 0 0 0 0 0 1 0 u 0 0 1 rho) 3 u' =
        ∑ r : Fin 15, wBasis3 i r * y r := by
  refine ⟨sparseVec [(11, -rho * y 10 + y 14), (12, y 13), (17, y 10)], fun i ↦ ?_⟩
  fin_cases i
  · change s03Pair (Pi.single 10 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 10 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_17]
    simp
  · change s03Pair (Pi.single 13 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 13 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_17]
    simp
  · change s03Pair (Pi.single 14 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 14 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_17]
    simp; ring

private theorem s12L4b_van_surj {u rho : K} (hr : rho ≠ 0) (y : Fin 15 → K) :
    ∃ u' : Fin 26 → K, ∀ i : Fin 4,
      s03Pair (wBasis4b rho i) (s12Nu 0 0 0 0 1 0 0 u 0 0 1 rho) 3 u' =
        ∑ r : Fin 15, wBasis4b rho i r * y r := by
  set t3 : K := y 12 - rho * y 8
  refine ⟨sparseVec [(13, -rho * y 10 + y 14), (15, t3), (17, y 10), (18, (y 13 - t3) / rho)], fun i ↦ ?_⟩
  fin_cases i
  · change s03Pair (Pi.single 10 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 10 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_13, s12ColN_3_15, s12ColN_3_17, s12ColN_3_18]
    simp
  · change s03Pair (Pi.single 13 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 13 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_13, s12ColN_3_15, s12ColN_3_17, s12ColN_3_18]
    simp; field_simp [hr]; ring
  · change s03Pair (Pi.single 14 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 14 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_13, s12ColN_3_15, s12ColN_3_17, s12ColN_3_18]
    simp; ring
  · change s03Pair (![0, 0, 0, 0, 0, 0, 0, 0, -rho, 0, 0, 0, 1, 0, 0]) _ 3 _ =
      ∑ r : Fin 15, (![0, 0, 0, 0, 0, 0, 0, 0, -rho, 0, 0, 0, 1, 0, 0] : Fin 15 → K) r * y r
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_13, s12ColN_3_15, s12ColN_3_17, s12ColN_3_18, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [t3]; ring

private theorem s12L4c_van_surj (u rho : K) (y : Fin 15 → K) :
    ∃ u' : Fin 26 → K, ∀ i : Fin 3,
      s03Pair (wBasis3 i) (s12Nu 0 0 0 0 (-1) 1 0 u 0 0 1 rho) 3 u' =
        ∑ r : Fin 15, wBasis3 i r * y r := by
  refine ⟨sparseVec [(11, -rho * y 10 + y 14), (12, y 13), (17, y 10)], fun i ↦ ?_⟩
  fin_cases i
  · change s03Pair (Pi.single 10 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 10 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_17]
    simp
  · change s03Pair (Pi.single 13 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 13 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_17]
    simp
  · change s03Pair (Pi.single 14 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 14 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_17]
    simp; ring

private theorem s12N1_van_surj (rho : K) (y : Fin 15 → K) :
    ∃ u' : Fin 26 → K, ∀ i : Fin 4,
      s03Pair (wBasis4N1 i) (s12Nu 0 0 0 0 (-1) 1 0 0 0 0 1 rho) 3 u' =
        ∑ r : Fin 15, wBasis4N1 i r * y r := by
  refine ⟨sparseVec [(11, -rho * y 10 + y 14), (12, y 13), (14, y 12), (17, y 10)], fun i ↦ ?_⟩
  fin_cases i
  · change s03Pair (Pi.single 10 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 10 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_14, s12ColN_3_17]
    simp
  · change s03Pair (Pi.single 12 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 12 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_14, s12ColN_3_17]
    simp
  · change s03Pair (Pi.single 13 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 13 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_14, s12ColN_3_17]
    simp
  · change s03Pair (Pi.single 14 (1 : K)) _ 3 _ = ∑ r : Fin 15, (Pi.single 14 (1 : K) : Fin 15 → K) r * y r
    rw [sum_single_mul_val]
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      s12ColN_3_11, s12ColN_3_12, s12ColN_3_14, s12ColN_3_17]
    simp; ring

/-- Helper for `Dom = {1, 2}`: splits `eval (baseInit x) (data.G 3) = 0` vs `≠ 0`. -/
private theorem s12_dom12_split [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2 t : K}
    (hg1_eq : normG Q x 1 = g1) (hg2_eq : normG Q x 2 = g2)
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (ht : t ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) i *ᵥ restrictV5 η)
    (honto1 : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) 1)
    (honto2 : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) 2)
    (hvan3 : ∀ data : AnchorTwoData Q x,
      (∀ j ∈ ({0, 1, 2} : Finset (Fin 5)), eval (baseInit x) (data.G j) ≠ 0) →
      eval (baseInit x) (data.G 3) = 0 → False)
    (hall : ∀ data : AnchorTwoData Q x,
      (∀ j : Fin 5, eval (baseInit x) (data.G j) ≠ 0) → False) :
    False := by
  obtain ⟨data⟩ := anchor_two_data_of_singData h hα hA (hg1_eq ▸ hg1) (hg2_eq ▸ hg2)
  obtain ⟨h01, h34⟩ := anchor_two_links data
  have hG1 := anchor_G_ne_zero_of_onto h hα hA data hG (s03Onto_of_torusScale hg1 ht honto1)
  have h012 : ∀ j ∈ ({0, 1, 2} : Finset (Fin 5)), eval (baseInit x) (data.G j) ≠ 0 := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · rwa [h01]
    · exact hG1
    · exact data.anchor_unit
  by_cases hG3 : eval (baseInit x) (data.G 3) = 0
  · exact hvan3 data h012 hG3
  · refine hall data fun j ↦ ?_
    fin_cases j
    · change eval (baseInit x) (data.G 0) ≠ 0; rwa [h01]
    · exact hG1
    · exact data.anchor_unit
    · exact hG3
    · change eval (baseInit x) (data.G 4) ≠ 0; rwa [← h34]

/-- **Pointwise kill for `L4c` (`c = 0, a₀ = -a₁, a₁ ≠ 0, a₂ = a₄ = a₅ = 0, a₃ ≠ 0`)**. -/
theorem false_of_sing12_L4c_pt [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {a1 a3 g1 g2 : K} (hg1_eq : normG Q x 1 = g1) (hg2_eq : normG Q x 2 = g2)
    (ha1 : a1 ≠ 0) (ha3 : a3 ≠ 0) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu 0 0 0 0 (-a1) a1 0 a3 0 0 g1 g2) i *ᵥ restrictV5 η) :
    False := by
  let t : K := g1 / a1
  have ht : t ≠ 0 := div_ne_zero hg1 ha1
  have hrho : g2 / g1 ≠ 0 := div_ne_zero hg2 hg1
  set u : K := a3 * t / g1
  have hu : u ≠ 0 := div_ne_zero (mul_ne_zero ha3 ht) hg1
  have hnu : s12NuSc g1 t 0 0 0 0 (-a1) a1 0 a3 0 0 g2 =
      s12Nu 0 0 0 0 (-1) 1 0 u 0 0 1 (g2 / g1) := by
    have ha1_sc : a1 * t / g1 = 1 := by dsimp [t]; field_simp [hg1, ha1]
    have hna1_sc : (-a1) * t / g1 = -1 := by rw [neg_mul, neg_div, ha1_sc]
    simp only [s12NuSc, zero_mul, zero_div, ha1_sc, hna1_sc, u]
  have ho1 : S03Onto (s12NuSc g1 t 0 0 0 0 (-a1) a1 0 a3 0 0 g2) 1 := by
    rw [hnu]; exact s12L4c_onto1 u _ hrho
  have ho2 : S03Onto (s12NuSc g1 t 0 0 0 0 (-a1) a1 0 a3 0 0 g2) 2 := by
    rw [hnu]; exact s12L4c_onto2 u _ hrho
  have ho12 : ∀ i ∈ ({1, 2} : Finset (Fin 5)),
      S03Onto (s12NuSc g1 t 0 0 0 0 (-a1) a1 0 a3 0 0 g2) i := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl; exact ho1; exact ho2
  refine s12_dom12_split h hα hA hg1_eq hg2_eq hg1 hg2 ht hG ho1 ho2 (fun data h012 hG3 ↦ ?_)
    (fun data huse ↦ ?_)
  · exact s12_false_of_van_surj_torus h hα hA data hg1 ht hG {1, 2} {0, 1, 2} ho12 h012 hG3
      wBasis3 (by rw [hnu]; exact s12L4c_clos012 u _ hrho hu)
      (by rw [hnu]; exact s12L4c_van_surj u _)
  · exact s12_reg_false_of_closure_torus h hα hA data hg1 ht hG {1, 2} ho2 ho12 huse 0
      (by rw [hnu]; exact s12L4c_clos u _ hrho hu)

/-- **Pointwise kill for `N1` (`c = 0, a₀ = -a₁, a₁ ≠ 0, a₂ = a₃ = a₄ = a₅ = 0`)**. -/
theorem false_of_sing12_N1_pt [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {a1 g1 g2 : K} (hg1_eq : normG Q x 1 = g1) (hg2_eq : normG Q x 2 = g2)
    (ha1 : a1 ≠ 0) (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu 0 0 0 0 (-a1) a1 0 0 0 0 g1 g2) i *ᵥ restrictV5 η) :
    False := by
  let t : K := g1 / a1
  have ht : t ≠ 0 := div_ne_zero hg1 ha1
  have hrho : g2 / g1 ≠ 0 := div_ne_zero hg2 hg1
  have hnu : s12NuSc g1 t 0 0 0 0 (-a1) a1 0 0 0 0 g2 =
      s12Nu 0 0 0 0 (-1) 1 0 0 0 0 1 (g2 / g1) := by
    have ha1_sc : a1 * t / g1 = 1 := by dsimp [t]; field_simp [hg1, ha1]
    have hna1_sc : (-a1) * t / g1 = -1 := by rw [neg_mul, neg_div, ha1_sc]
    simp only [s12NuSc, zero_mul, zero_div, ha1_sc, hna1_sc]
  have ho1 : S03Onto (s12NuSc g1 t 0 0 0 0 (-a1) a1 0 0 0 0 g2) 1 := by
    rw [hnu]; exact s12L4c_onto1 0 _ hrho
  have ho2 : S03Onto (s12NuSc g1 t 0 0 0 0 (-a1) a1 0 0 0 0 g2) 2 := by
    rw [hnu]; exact s12L4c_onto2 0 _ hrho
  have ho12 : ∀ i ∈ ({1, 2} : Finset (Fin 5)),
      S03Onto (s12NuSc g1 t 0 0 0 0 (-a1) a1 0 0 0 0 g2) i := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl; exact ho1; exact ho2
  refine s12_dom12_split h hα hA hg1_eq hg2_eq hg1 hg2 ht hG ho1 ho2 (fun data h012 hG3 ↦ ?_)
    (fun data huse ↦ ?_)
  · exact s12_false_of_van_surj_torus h hα hA data hg1 ht hG {1, 2} {0, 1, 2} ho12 h012 hG3
      wBasis4N1 (by rw [hnu]; exact s12N1_clos012 _ hrho)
      (by rw [hnu]; exact s12N1_van_surj _)
  · by_cases hr1 : g2 / g1 + 1 = 0
    · have hg12 : g1 + g2 = 0 := by
        have h1 : (g2 / g1 + 1) * g1 = 0 := by rw [hr1, zero_mul]
        rw [add_mul, div_mul_cancel₀ _ hg1, one_mul] at h1
        linear_combination h1
      have hrho_m1 : g2 / g1 = -1 := by linear_combination hr1
      have hnu_m1 : s12NuSc g1 t 0 0 0 0 (-a1) a1 0 0 0 0 g2 =
          s12Nu 0 0 0 0 (-1) 1 0 0 0 0 1 (-1) := by rw [hnu, hrho_m1]
      exact s12_false_of_l1l2_shear_torus h hα hA data hg1 hg12 ht hG {1, 2} ho12 huse
        (by rw [hnu_m1]; exact s12N1_m1_clos)
    · exact s12_reg_false_of_closure_torus h hα hA data hg1 ht hG {1, 2} ho2 ho12 huse 0
        (by rw [hnu]; exact s12N1_closAll _ hrho (by intro he; exact hr1 (by linear_combination he)))

/-- **Unconditional closure of leaf `ZB4a.1` (`O1Sing12Z4a`)**. -/
theorem sing12_Z4a_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z4a (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 2) (normA Q x 4) (normA Q x 5)) :
    False := by
  obtain ⟨x, hnd, -, -, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨ha5, ha4, ha2, ha0, hc3, hc2, hc1, hc0⟩ := hall x hnd
  rw [hc0, hc1, hc2, hc3, ha0, ha2, ha4, ha5] at hG
  by_cases ha1 : normA Q x 1 = 0
  · rw [ha1] at hG
    have ha3 : normA Q x 3 ≠ 0 := by
      rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
      · fin_cases p <;> simp_all
      · fin_cases r <;> simp_all
    exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
  · let t : K := normG Q x 1 / normA Q x 1
    have ht : t ≠ 0 := div_ne_zero hg1 ha1
    have hrho : normG Q x 2 / normG Q x 1 ≠ 0 := div_ne_zero hg2 hg1
    set u : K := normA Q x 3 * t / normG Q x 1
    have hnu : s12NuSc (normG Q x 1) t 0 0 0 0 0 (normA Q x 1) 0 (normA Q x 3) 0 0 (normG Q x 2) =
        s12Nu 0 0 0 0 0 1 0 u 0 0 1 (normG Q x 2 / normG Q x 1) := by
      have ha1_sc : normA Q x 1 * t / normG Q x 1 = 1 := by dsimp [t]; field_simp [hg1, ha1]
      simp only [s12NuSc, zero_mul, zero_div, ha1_sc, u]
    have ho1 : S03Onto (s12NuSc (normG Q x 1) t 0 0 0 0 0 (normA Q x 1) 0 (normA Q x 3) 0 0 (normG Q x 2)) 1 := by
      rw [hnu]; exact s12L4a_onto1 u _ hrho
    have ho2 : S03Onto (s12NuSc (normG Q x 1) t 0 0 0 0 0 (normA Q x 1) 0 (normA Q x 3) 0 0 (normG Q x 2)) 2 := by
      rw [hnu]; exact s12L4a_onto2 u _ hrho
    have ho12 : ∀ i ∈ ({1, 2} : Finset (Fin 5)),
        S03Onto (s12NuSc (normG Q x 1) t 0 0 0 0 0 (normA Q x 1) 0 (normA Q x 3) 0 0 (normG Q x 2)) i := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl; exact ho1; exact ho2
    refine s12_dom12_split h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG ho1 ho2 (fun data h012 hG3 ↦ ?_)
      (fun data huse ↦ ?_)
    · exact s12_false_of_van_surj_torus h hnd.1 hnd.2.1 data hg1 ht hG {1, 2} {0, 1, 2} ho12 h012 hG3
        wBasis3 (by rw [hnu]; exact s12L4a_clos012 u _ hrho)
        (by rw [hnu]; exact s12L4a_van_surj u _)
    · exact s12_reg_false_of_closure_torus h hnd.1 hnd.2.1 data hg1 ht hG {1, 2} ho2 ho12 huse 0
        (by rw [hnu]; exact s12L4a_clos u _ hrho)

/-- **Unconditional closure of leaf `ZB4b.1` (`O1Sing12Z4b`)**. -/
theorem sing12_Z4b_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z4b (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) :
    False := by
  obtain ⟨x, hnd, -, -, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨ha5, ha4, ha2, ha1, hc3, hc2, hc1, hc0⟩ := hall x hnd
  rw [hc0, hc1, hc2, hc3, ha1, ha2, ha4, ha5] at hG
  by_cases ha0 : normA Q x 0 = 0
  · rw [ha0] at hG
    have ha3 : normA Q x 3 ≠ 0 := by
      rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
      · fin_cases p <;> simp_all
      · fin_cases r <;> simp_all
    exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
  · let t : K := normG Q x 1 / normA Q x 0
    have ht : t ≠ 0 := div_ne_zero hg1 ha0
    have hrho : normG Q x 2 / normG Q x 1 ≠ 0 := div_ne_zero hg2 hg1
    set u : K := normA Q x 3 * t / normG Q x 1
    have hnu : s12NuSc (normG Q x 1) t 0 0 0 0 (normA Q x 0) 0 0 (normA Q x 3) 0 0 (normG Q x 2) =
        s12Nu 0 0 0 0 1 0 0 u 0 0 1 (normG Q x 2 / normG Q x 1) := by
      have ha0_sc : normA Q x 0 * t / normG Q x 1 = 1 := by dsimp [t]; field_simp [hg1, ha0]
      simp only [s12NuSc, zero_mul, zero_div, ha0_sc, u]
    have ho1 : S03Onto (s12NuSc (normG Q x 1) t 0 0 0 0 (normA Q x 0) 0 0 (normA Q x 3) 0 0 (normG Q x 2)) 1 := by
      rw [hnu]; exact s12L4b_onto1 u _ hrho
    have ho2 : S03Onto (s12NuSc (normG Q x 1) t 0 0 0 0 (normA Q x 0) 0 0 (normA Q x 3) 0 0 (normG Q x 2)) 2 := by
      rw [hnu]; exact s12L4b_onto2 u _ hrho
    have ho12 : ∀ i ∈ ({1, 2} : Finset (Fin 5)),
        S03Onto (s12NuSc (normG Q x 1) t 0 0 0 0 (normA Q x 0) 0 0 (normA Q x 3) 0 0 (normG Q x 2)) i := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl; exact ho1; exact ho2
    refine s12_dom12_split h hnd.1 hnd.2.1 rfl rfl hg1 hg2 ht hG ho1 ho2 (fun data h012 hG3 ↦ ?_)
      (fun data huse ↦ ?_)
    · exact s12_false_of_van_surj_torus h hnd.1 hnd.2.1 data hg1 ht hG {1, 2} {0, 1, 2} ho12 h012 hG3
        (wBasis4b _) (by rw [hnu]; exact s12L4b_clos012 u _ hrho)
        (by rw [hnu]; exact s12L4b_van_surj hrho)
    · exact s12_reg_false_of_closure_torus h hnd.1 hnd.2.1 data hg1 ht hG {1, 2} ho2 ho12 huse 0
        (by rw [hnu]; exact s12L4b_clos u _ hrho)

/-- **Unconditional closure of leaf `ZB4c.1` (`O1Sing12Z4c`)**. -/
theorem sing12_Z4c_false [CharZero K] [IsAlgClosed K]
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z4c (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) :
    False := by
  obtain ⟨x, hnd, -, -, hg1, hg2, hne, hG⟩ := exists_offcore_point h hT
  obtain ⟨ha5, ha4, ha2, ha01, hc3, hc2, hc1, hc0⟩ := hall x hnd
  have ha0_eq : normA Q x 0 = -normA Q x 1 := by linear_combination ha01
  rw [hc0, hc1, hc2, hc3, ha0_eq, ha2, ha4, ha5] at hG
  by_cases ha1 : normA Q x 1 = 0
  · rw [ha1, neg_zero] at hG
    have ha3 : normA Q x 3 ≠ 0 := by
      rcases hne with ⟨p, hp⟩ | ⟨r, hr⟩
      · fin_cases p <;> simp_all
      · fin_cases r <;> simp_all
    exact false_of_sing12_Z_pt h hnd.1 hnd.2.1 rfl rfl ha3 hg1 hg2 hG
  · by_cases ha3 : normA Q x 3 = 0
    · rw [ha3] at hG
      exact false_of_sing12_N1_pt h hnd.1 hnd.2.1 rfl rfl ha1 hg1 hg2 hG
    · exact false_of_sing12_L4c_pt h hnd.1 hnd.2.1 rfl rfl ha1 ha3 hg1 hg2 hG

#print axioms false_of_sing12_L4c_pt
#print axioms false_of_sing12_N1_pt
#print axioms sing12_Z4a_false
#print axioms sing12_Z4b_false
#print axioms sing12_Z4c_false

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore
