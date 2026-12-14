/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegMain
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Onto04
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Universal one-anchor closure certificates for Sing {0} and the N12 support

Finite column replay of Astra's 2026-12-08 closure certificate. The universal containing
line is `c db - a ds1 + dl0`, with arbitrary `a,c` and only `g ≠ 0`. The N12 containing
line is `dl0`, with sources {1,2,3,4}. No nonlinear VAN elimination is asserted here.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ
open MvPolynomial Matrix
open IntegrableSystems.BHCC.RegCascade
open IntegrableSystems.Cube
variable {K : Type*} [Field K]

/-- The universal Sing {0} gradient, in the library's canonical slot order. -/
def nu (a c g : K) : Fin 15 → K :=
  ![0, -c, c, 0, 0, 0, 0, 0, 0, 0, a, g, 0, 0, 0]

/-- The N12 gradient. -/
def n12Nu (c g : K) : Fin 15 → K :=
  ![0, -c, c, 0, 0, 0, 0, 0, 0, 0, 0, 0, g, 0, 0]

/-- One target and an explicit set of usable sources; no other target is assumed onto. -/
def DualClosed (target : Fin 5) (sources : Finset (Fin 5))
    (ν : Fin 15 → K) (W : Set (Fin 15 → K)) : Prop :=
  ∀ j ∈ sources, ∀ x : Fin 26 → K,
    (∀ U ∈ W, s03Pair U ν j x = 0) → ∀ U ∈ W, s03Pair U ν target x = 0

/-- The covector normal to the universal 14-dimensional certificate. -/
def normal (a c : K) : Fin 15 → K :=
  ![c, 0, -a, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- The N12 closure normal. -/
def n12Normal : Fin 15 → K := Pi.single 11 1

private theorem s0_col_0_1 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 1 = U 0 + U 11 * (-c) + U 12 * (-c) + U 13 * (-c) + U 14 * (-c) := by
  rw [s03Col_eq_evalCol U _ 0 1 [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (by decide)]
  simp [nu, s03EvalCol, add_assoc]

private theorem s0_col_0_6 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 6 = U 1 + U 12 * (a) + U 13 * (a) + U 14 * (a) := by
  rw [s03Col_eq_evalCol U _ 0 6 [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide)]
  simp [nu, s03EvalCol, add_assoc]

private theorem s0_col_0_7 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 7 = U 2 + U 11 * (a) := by
  rw [s03Col_eq_evalCol U _ 0 7 [(2, none), (11, some 10), (13, some 9), (14, some 9)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_8 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 8 = U 3 := by
  rw [s03Col_eq_evalCol U _ 0 8 [(3, none), (11, some 9), (12, some 9), (14, some 8)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_9 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 9 = U 4 := by
  rw [s03Col_eq_evalCol U _ 0 9 [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_16 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 16 = U 10 := by
  rw [s03Col_eq_evalCol U _ 0 16 [(10, none), (13, some 14), (14, some 14)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_17 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 17 = U 9 := by
  rw [s03Col_eq_evalCol U _ 0 17 [(9, none), (12, some 14), (14, some 13)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_18 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 18 = U 8 := by
  rw [s03Col_eq_evalCol U _ 0 18 [(8, none), (12, some 13), (13, some 13)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_19 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 19 = U 7 := by
  rw [s03Col_eq_evalCol U _ 0 19 [(7, none), (11, some 14), (14, some 12)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_20 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 20 = U 6 := by
  rw [s03Col_eq_evalCol U _ 0 20 [(6, none), (11, some 13), (13, some 12)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_21 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 21 = U 5 := by
  rw [s03Col_eq_evalCol U _ 0 21 [(5, none), (11, some 12), (12, some 12)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_22 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 22 = U 14 * (g) := by
  rw [s03Col_eq_evalCol U _ 0 22 [(14, some 11)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_23 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 23 = U 13 * (g) := by
  rw [s03Col_eq_evalCol U _ 0 23 [(13, some 11)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_0_24 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 0 24 = U 12 * (g) := by
  rw [s03Col_eq_evalCol U _ 0 24 [(12, some 11)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_1_8 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 1 8 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 8 [(12, some 9), (14, some 8)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_1_9 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 1 9 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 9 [(12, some 8), (13, some 8)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_1_19 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 1 19 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 19 [(14, some 12)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_1_20 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 1 20 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 20 [(13, some 12)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_1_21 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 1 21 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 21 [(12, some 12)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_2_6 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 2 6 = U 13 * (a) + U 14 * (a) := by
  rw [s03Col_eq_evalCol U _ 2 6 [(13, some 10), (14, some 10)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_2_17 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 2 17 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 17 [(14, some 13)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_2_18 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 2 18 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 18 [(13, some 13)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_2_24 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 2 24 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 24 [(11, some 12)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_3_16 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 3 16 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 16 [(14, some 14)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_3_23 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 3 23 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 23 [(11, some 13)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_4_1 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 4 1 = U 12 * (-c) + U 13 * (-c) + U 14 * (-c) := by
  rw [s03Col_eq_evalCol U _ 4 1 [(12, some 1), (13, some 1), (14, some 1)] (by decide)]
  simp [nu, s03EvalCol, add_assoc]

private theorem s0_col_4_7 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 4 7 = U 12 * (a) := by
  rw [s03Col_eq_evalCol U _ 4 7 [(12, some 10), (14, some 9)] (by decide)]
  simp [nu, s03EvalCol]

private theorem s0_col_4_22 (U : Fin 15 → K) (a c g : K) :
    s03Col U (nu a c g) 4 22 = 0 := by
  rw [s03Col_eq_evalCol U _ 4 22 [(11, some 14)] (by decide)]
  simp [nu, s03EvalCol]

/-- Uniform closure: only `g` is cancelled. In particular `a` and `c` may vanish. -/
theorem universal_dualSpan (a c g : K) (hg : g ≠ 0) (W : Set (Fin 15 → K))
    (hW : DualClosed 0 Finset.univ (nu a c g) W) :
    ∀ U ∈ W, ∃ t : K, U = t • normal a c := by
  have p3 : ∀ U ∈ W, U 3 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(8, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_1_8]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_8] at key
    linear_combination key
  have p4 : ∀ U ∈ W, U 4 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(9, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_1_9]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_9] at key
    linear_combination key
  have p7 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(19, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_1_19]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_19] at key
    linear_combination key
  have p6 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_1_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_20] at key
    linear_combination key
  have p5 : ∀ U ∈ W, U 5 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(21, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_1_21]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_21] at key
    linear_combination key
  have p9 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_17] at key
    linear_combination key
  have p8 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_18] at key
    linear_combination key
  have p12 : ∀ U ∈ W, U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(24, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_2_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_24] at key
    exact (mul_eq_zero.mp (show g * U 12 = 0 by linear_combination key)).resolve_left hg
  have p10 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_16] at key
    linear_combination key
  have p13 : ∀ U ∈ W, U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_3_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_23] at key
    exact (mul_eq_zero.mp (show g * U 13 = 0 by linear_combination key)).resolve_left hg
  have p14 : ∀ U ∈ W, U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_4_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_22] at key
    exact (mul_eq_zero.mp (show g * U 14 = 0 by linear_combination key)).resolve_left hg
  have p1 : ∀ U ∈ W, U 1 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_2_6]
      simp [p13 U' hU', p14 U' hU']) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_6] at key
    simpa [p12 U hU, p13 U hU, p14 U hU] using key
  have p2 : ∀ U ∈ W, U 2 + a * U 11 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(7, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_4_7]
      simp [p12 U' hU']) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_7] at key
    simpa [p13 U hU, p14 U hU, mul_comm] using key
  have p0 : ∀ U ∈ W, U 0 - c * U 11 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(1, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, s0_col_4_1]
      simp [p12 U' hU', p13 U' hU', p14 U' hU']) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, s0_col_0_1] at key
    simpa [p12 U hU, p13 U hU, p14 U hU, sub_eq_add_neg, mul_comm] using key
  intro U hU
  refine ⟨U 11, ?_⟩
  funext r
  fin_cases r <;> simp [normal, Pi.smul_apply, smul_eq_mul]
  · linear_combination p0 U hU
  · exact p1 U hU
  · linear_combination p2 U hU
  · exact p3 U hU
  · exact p4 U hU
  · exact p5 U hU
  · exact p6 U hU
  · exact p7 U hU
  · exact p8 U hU
  · exact p9 U hU
  · exact p10 U hU
  · exact p12 U hU
  · exact p13 U hU
  · exact p14 U hU

private theorem n12_col_1_0 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 0 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 0 [(11, some 0), (12, some 0), (13, some 0), (14, some 0)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_1 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 1 = U 12 * (-c) + U 13 * (-c) + U 14 * (-c) := by
  rw [s03Col_eq_evalCol U _ 1 1 [(12, some 1), (13, some 1), (14, some 1)] (by decide)]
  simp [n12Nu, s03EvalCol, add_assoc]

private theorem n12_col_1_2 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 2 = U 0 + U 11 * (-c) + U 12 * (c) + U 13 * (c) + U 14 * (c) := by
  rw [s03Col_eq_evalCol U _ 1 2 [(0, none), (11, some 1), (12, some 2), (13, some 2), (14, some 2)] (by decide)]
  simp [n12Nu, s03EvalCol, add_assoc]

private theorem n12_col_1_3 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 3 = U 11 * (c) := by
  rw [s03Col_eq_evalCol U _ 1 3 [(11, some 2), (13, some 3), (14, some 3)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_4 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 4 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 4 [(11, some 3), (12, some 3), (14, some 4)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_5 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 5 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 5 [(11, some 4), (12, some 4), (13, some 4)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_6 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 6 = U 1 := by
  rw [s03Col_eq_evalCol U _ 1 6 [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_7 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 7 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 7 [(13, some 9), (14, some 9)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_8 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 8 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 8 [(12, some 9), (14, some 8)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_9 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 9 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 9 [(12, some 8), (13, some 8)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_10 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 10 = U 2 := by
  rw [s03Col_eq_evalCol U _ 1 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_11 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 11 = U 3 := by
  rw [s03Col_eq_evalCol U _ 1 11 [(3, none), (11, some 9), (12, some 7), (14, some 6)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_12 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 12 = U 4 := by
  rw [s03Col_eq_evalCol U _ 1 12 [(4, none), (11, some 8), (12, some 6), (13, some 6)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_13 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 13 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 13 [(11, some 7), (14, some 5)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_14 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 14 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 14 [(11, some 6), (13, some 5)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_15 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 15 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 15 [(11, some 5), (12, some 5)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_16 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 16 = U 10 := by
  rw [s03Col_eq_evalCol U _ 1 16 [(10, none), (13, some 14), (14, some 14)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_17 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 17 = U 9 := by
  rw [s03Col_eq_evalCol U _ 1 17 [(9, none), (12, some 14), (14, some 13)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_18 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 18 = U 8 := by
  rw [s03Col_eq_evalCol U _ 1 18 [(8, none), (12, some 13), (13, some 13)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_19 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 19 = U 14 * (g) := by
  rw [s03Col_eq_evalCol U _ 1 19 [(14, some 12)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_20 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 20 = U 13 * (g) := by
  rw [s03Col_eq_evalCol U _ 1 20 [(13, some 12)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_21 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 21 = U 12 * (g) := by
  rw [s03Col_eq_evalCol U _ 1 21 [(12, some 12)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_22 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 22 = U 7 := by
  rw [s03Col_eq_evalCol U _ 1 22 [(7, none), (11, some 14), (14, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_23 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 23 = U 6 := by
  rw [s03Col_eq_evalCol U _ 1 23 [(6, none), (11, some 13), (13, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_24 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 24 = U 5 + U 11 * (g) := by
  rw [s03Col_eq_evalCol U _ 1 24 [(5, none), (11, some 12), (12, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_1_25 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 1 25 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 25 [(11, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_2_1 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 1 = U 12 * (-c) + U 13 * (-c) + U 14 * (-c) := by
  rw [s03Col_eq_evalCol U _ 2 1 [(12, some 1), (13, some 1), (14, some 1)] (by decide)]
  simp [n12Nu, s03EvalCol, add_assoc]

private theorem n12_col_2_2 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 2 = U 11 * (-c) + U 13 * (c) + U 14 * (c) := by
  rw [s03Col_eq_evalCol U _ 2 2 [(11, some 1), (13, some 2), (14, some 2)] (by decide)]
  simp [n12Nu, s03EvalCol, add_assoc]

private theorem n12_col_2_3 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 3 = U 0 + U 11 * (c) + U 12 * (c) := by
  rw [s03Col_eq_evalCol U _ 2 3 [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)] (by decide)]
  simp [n12Nu, s03EvalCol, add_assoc]

private theorem n12_col_2_6 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 6 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 6 [(13, some 10), (14, some 10)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_2_11 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 11 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 11 [(11, some 9), (14, some 6)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_2_12 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 12 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 12 [(11, some 8), (13, some 6)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_2_17 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 17 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 17 [(14, some 13)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_2_18 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 18 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 18 [(13, some 13)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_2_21 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 21 = U 12 * (g) := by
  rw [s03Col_eq_evalCol U _ 2 21 [(12, some 12)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_2_24 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 24 = U 11 * (g) := by
  rw [s03Col_eq_evalCol U _ 2 24 [(11, some 12)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_2_25 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 2 25 = U 5 := by
  rw [s03Col_eq_evalCol U _ 2 25 [(5, none), (11, some 11), (12, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_3_1 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 1 = U 12 * (-c) + U 13 * (-c) + U 14 * (-c) := by
  rw [s03Col_eq_evalCol U _ 3 1 [(12, some 1), (13, some 1), (14, some 1)] (by decide)]
  simp [n12Nu, s03EvalCol, add_assoc]

private theorem n12_col_3_2 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 2 = U 11 * (-c) + U 13 * (c) + U 14 * (c) := by
  rw [s03Col_eq_evalCol U _ 3 2 [(11, some 1), (13, some 2), (14, some 2)] (by decide)]
  simp [n12Nu, s03EvalCol, add_assoc]

private theorem n12_col_3_3 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 3 = U 11 * (c) + U 12 * (c) := by
  rw [s03Col_eq_evalCol U _ 3 3 [(11, some 2), (12, some 2), (14, some 3)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_3_10 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 10 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 10 [(11, some 10), (14, some 7)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_3_16 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 16 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 16 [(14, some 14)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_3_20 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 20 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 20 [(12, some 13)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_3_21 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 21 = U 8 + U 12 * (g) + U 13 * (g) := by
  rw [s03Col_eq_evalCol U _ 3 21 [(8, none), (12, some 12), (13, some 12)] (by decide)]
  simp [n12Nu, s03EvalCol, add_assoc]

private theorem n12_col_3_23 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 23 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 23 [(11, some 13)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_3_24 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 24 = U 6 + U 11 * (g) := by
  rw [s03Col_eq_evalCol U _ 3 24 [(6, none), (11, some 12), (13, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_3_25 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 3 25 = U 5 := by
  rw [s03Col_eq_evalCol U _ 3 25 [(5, none), (11, some 11), (12, some 11)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_4_19 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 4 19 = 0 := by
  rw [s03Col_eq_evalCol U _ 4 19 [(12, some 14)] (by decide)]
  simp [n12Nu, s03EvalCol]

private theorem n12_col_4_22 (U : Fin 15 → K) (c g : K) :
    s03Col U (n12Nu c g) 4 22 = 0 := by
  rw [s03Col_eq_evalCol U _ 4 22 [(11, some 14)] (by decide)]
  simp [n12Nu, s03EvalCol]

/-- Raw N12 certificate: only `c` is cancelled. The lag directions remain scaled by `g`,
so the certificate is valid even at `g=0` (where its minor vanishes). -/
theorem n12_raw_constraints (c g : K) (hc : c ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 {1, 2, 3, 4} (n12Nu c g) W) :
    ∀ U ∈ W, (∀ r : Fin 11, U ⟨r.val, by omega⟩ = 0) ∧
      g * U 12 = 0 ∧ g * U 13 = 0 ∧ g * U 14 = 0 := by
  have p1 : ∀ U ∈ W, U 1 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_2_6]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_6] at key
    linear_combination key
  have p3 : ∀ U ∈ W, U 3 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(11, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_2_11]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_11] at key
    linear_combination key
  have p4 : ∀ U ∈ W, U 4 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(12, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_2_12]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_12] at key
    linear_combination key
  have p9 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_17] at key
    linear_combination key
  have p8 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_18] at key
    linear_combination key
  have p2 : ∀ U ∈ W, U 2 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(10, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_3_10]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_10] at key
    linear_combination key
  have p10 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_16] at key
    linear_combination key
  have p13 : ∀ U ∈ W, g * U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_3_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_20] at key
    linear_combination key
  have p6 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_3_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_23] at key
    linear_combination key
  have p14 : ∀ U ∈ W, g * U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(19, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_4_19]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_19] at key
    linear_combination key
  have p7 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_4_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_22] at key
    linear_combination key
  have p0 : ∀ U ∈ W, U 0 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(1, (1 : K)), (2, (1 : K)), (3, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_3_1, n12_col_3_2, n12_col_3_3]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_1, n12_col_1_2, n12_col_1_3] at key
    linear_combination key
  have p5g : ∀ U ∈ W, U 5 + g * U 12 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(24, (c : K)), (2, (g : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_3_24, n12_col_3_2]
      linear_combination c * p6 U' hU' + c * p13 U' hU' + c * p14 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_24, n12_col_1_2] at key
    exact (mul_eq_zero.mp (show c * (U 5 + g * U 12) = 0 by
      linear_combination key - g * p0 U hU - c * p13 U hU - c * p14 U hU)).resolve_left hc
  have p12 : ∀ U ∈ W, g * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(25, (1 : K)), (21, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, n12_col_2_25, n12_col_2_21]
      linear_combination p5g U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, n12_col_1_25, n12_col_1_21] at key
    linear_combination key
  have p5 : ∀ U ∈ W, U 5 = 0 := fun U hU ↦ by
    simpa [p12 U hU] using p5g U hU
  intro U hU
  refine ⟨?_, p12 U hU, p13 U hU, p14 U hU⟩
  intro r
  fin_cases r
  · exact p0 U hU
  · exact p1 U hU
  · exact p2 U hU
  · exact p3 U hU
  · exact p4 U hU
  · exact p5 U hU
  · exact p6 U hU
  · exact p7 U hU
  · exact p8 U hU
  · exact p9 U hU
  · exact p10 U hU

/-- The four-source N12 closure is contained in the `dl0` line. -/
theorem n12_dualSpan (c g : K) (hc : c ≠ 0) (hg : g ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 {1, 2, 3, 4} (n12Nu c g) W) :
    ∀ U ∈ W, ∃ t : K, U = t • n12Normal := by
  intro U hU
  obtain ⟨hbase, h12, h13, h14⟩ := n12_raw_constraints c g hc W hW U hU
  have p12 := (mul_eq_zero.mp h12).resolve_left hg
  have p13 := (mul_eq_zero.mp h13).resolve_left hg
  have p14 := (mul_eq_zero.mp h14).resolve_left hg
  refine ⟨U 11, ?_⟩
  funext r
  fin_cases r <;> simp [n12Normal, Pi.smul_apply, smul_eq_mul]
  · exact hbase 0
  · exact hbase 1
  · exact hbase 2
  · exact hbase 3
  · exact hbase 4
  · exact hbase 5
  · exact hbase 6
  · exact hbase 7
  · exact hbase 8
  · exact hbase 9
  · exact hbase 10
  · exact p12
  · exact p13
  · exact p14

/-- The uniform certificate bounds the dimension of every invariant covector subspace. -/
theorem universal_finrank_le_one (a c g : K) (hg : g ≠ 0)
    (W : Submodule K (Fin 15 → K)) (hW : DualClosed 0 Finset.univ (nu a c g) W) :
    Module.finrank K W ≤ 1 := by
  have hle : W ≤ Submodule.span K {normal a c} := by
    intro U hU
    obtain ⟨t, rfl⟩ := universal_dualSpan a c g hg W hW U hU
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
  exact (Submodule.finrank_mono hle).trans (by simpa using (finrank_span_le_card (R := K) ({normal a c} : Set (Fin 15 → K))))

/-- The N12 four-source certificate has the same codimension-one bound. -/
theorem n12_finrank_le_one (c g : K) (hc : c ≠ 0) (hg : g ≠ 0)
    (W : Submodule K (Fin 15 → K)) (hW : DualClosed 1 {1, 2, 3, 4} (n12Nu c g) W) :
    Module.finrank K W ≤ 1 := by
  have hle : W ≤ Submodule.span K {n12Normal} := by
    intro U hU
    obtain ⟨t, rfl⟩ := n12_dualSpan c g hc hg W hW U hU
    exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
  exact (Submodule.finrank_mono hle).trans (by simpa using (finrank_span_le_card (R := K) ({n12Normal} : Set (Fin 15 → K))))

/-- Face one is onto on the N12 support; its private pivots are `c,g,g,g`. -/
theorem n12_onto (c g : K) (hc : c ≠ 0) (hg : g ≠ 0) : S03Onto (n12Nu c g) 1 := by
  intro U hU
  have p11 : U 11 = 0 := by
    have h := hU 3
    rw [n12_col_1_3] at h
    exact (mul_eq_zero.mp h).resolve_right hc
  have p12 : U 12 = 0 := by
    have h := hU 21
    rw [n12_col_1_21] at h
    exact (mul_eq_zero.mp h).resolve_right hg
  have p13 : U 13 = 0 := by
    have h := hU 20
    rw [n12_col_1_20] at h
    exact (mul_eq_zero.mp h).resolve_right hg
  have p14 : U 14 = 0 := by
    have h := hU 19
    rw [n12_col_1_19] at h
    exact (mul_eq_zero.mp h).resolve_right hg
  have p0 : U 0 = 0 := by
    have h := hU 2
    simpa [n12_col_1_2, p11, p12, p13, p14] using h
  have p1 : U 1 = 0 := by
    have h := hU 6
    simpa [n12_col_1_6, p11, p12, p13, p14] using h
  have p2 : U 2 = 0 := by
    have h := hU 10
    simpa [n12_col_1_10, p11, p12, p13, p14] using h
  have p3 : U 3 = 0 := by
    have h := hU 11
    simpa [n12_col_1_11, p11, p12, p13, p14] using h
  have p4 : U 4 = 0 := by
    have h := hU 12
    simpa [n12_col_1_12, p11, p12, p13, p14] using h
  have p5 : U 5 = 0 := by
    have h := hU 24
    simpa [n12_col_1_24, p11, p12, p13, p14] using h
  have p6 : U 6 = 0 := by
    have h := hU 23
    simpa [n12_col_1_23, p11, p12, p13, p14] using h
  have p7 : U 7 = 0 := by
    have h := hU 22
    simpa [n12_col_1_22, p11, p12, p13, p14] using h
  have p8 : U 8 = 0 := by
    have h := hU 18
    simpa [n12_col_1_18, p11, p12, p13, p14] using h
  have p9 : U 9 = 0 := by
    have h := hU 17
    simpa [n12_col_1_17, p11, p12, p13, p14] using h
  have p10 : U 10 = 0 := by
    have h := hU 16
    simpa [n12_col_1_16, p11, p12, p13, p14] using h
  funext r
  fin_cases r
  · exact p0
  · exact p1
  · exact p2
  · exact p3
  · exact p4
  · exact p5
  · exact p6
  · exact p7
  · exact p8
  · exact p9
  · exact p10
  · exact p11
  · exact p12
  · exact p13
  · exact p14

/-- Dual line containment supplies exactly the hyperplane required by Theorem R. -/
theorem hyperplane_of_dualSpan (target : Fin 5) (sources : Finset (Fin 5))
    (ν lam : Fin 15 → K)
    (hspan : ∀ W, DualClosed target sources ν W →
      ∀ U ∈ W, ∃ t : K, U = t • lam)
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (T : Submodule K (Fin 15 → K))
    (hT : ∀ j ∈ sources, ∀ n : Vertex 5 → K,
      RegCascade.act (regM Q b j) n ∈ T → RegCascade.act (regM Q b target) n ∈ T)
    (e : Fin 15 → K) (he : ∑ r, lam r * e r = 0) : e ∈ T := by
  obtain ⟨W, hW, hmem⟩ := reg_closure_dual hG {target} sources T
    (fun i hi j hj n hn ↦ by
      have hi' : i = target := by simpa using hi
      subst i
      exact hT j hj n hn)
  have hW' : DualClosed target sources ν W := fun j hj n hn ↦
    hW target (by simp) j hj n hn
  apply hmem e
  intro U hU
  obtain ⟨t, rfl⟩ := hspan W hW' U hU
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]

/-- The one-anchor Theorem R consumer. Source usability remains an explicit hypothesis. -/
theorem one_anchor_reg_false_of_order [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    (target : Fin 5) (sources : Finset (Fin 5)) (htarget : target ∈ sources)
    (ν lam : Fin 15 → K)
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (honto : S03Onto ν target)
    (hspan : ∀ W, DualClosed target sources ν W →
      ∀ U ∈ W, ∃ t : K, U = t • lam)
    (F : Fin 5 → Fin 15 → Ser (Vertex 5) K)
    (hF0 : ∀ i r, PowerSeries.constantCoeff (F i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1 (F i r) = linForm (regM Q b i r))
    {A B : MvPolynomial (Fin 15) K} (hcop : IsRelPrime A B)
    (hA0 : eval (0 : Fin 15 → K) A = 0) (n : ℕ)
    (hAn : A ∈ idealOfVars (Fin 15) K ^ n) (hBn : B ∈ idealOfVars (Fin 15) K ^ n)
    (hL : homogeneousComponent n A ≠ 0)
    (hcross : ∀ i ∈ sources, ∀ j ∈ sources,
      aeval (F i) B * aeval (F j) A = aeval (F j) B * aeval (F i) A)
    (huse : ∀ i ∈ sources, RegCascade.pull (regM Q b i) (homogeneousComponent n A) ≠ 0) :
    False := by
  apply reg_false_of_order F hF0 (regM Q b) hF1 hcop hA0 n hAn hBn hL
    ({target} : Set (Fin 5)) (sources : Set (Fin 5)) (lam := lam)
  · intro i hi
    have hi' : i = target := by simpa using hi
    exact hi' ▸ htarget
  · exact hcross
  · intro i hi
    have hi' : i = target := by simpa using hi
    subst i
    exact regM_onto hG honto
  · exact huse
  · intro T hT e he
    apply hyperplane_of_dualSpan target sources ν lam hspan hG T
      (fun j hj n hn ↦ hT target (by simp) j hj n hn) e he

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ

#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ.universal_dualSpan
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ.n12_dualSpan

#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ.universal_finrank_le_one
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ.n12_finrank_le_one
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ.n12_onto
#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ.one_anchor_reg_false_of_order

#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ.n12_raw_constraints
