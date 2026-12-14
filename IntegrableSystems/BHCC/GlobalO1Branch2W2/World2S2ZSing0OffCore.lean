/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0UnivCert
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01GeoL3

/-!
# Universal `Sing {0}` Closure for Arbitrary `(c, a)` and `g = (g₀, 0, 0, 0)`, `g₀ ≠ 0`

Extends `World2S2ZSing0UnivCert` and `World2S2ZSing0Closure` from the 4 VAN-survivor classes
to **every** `Sing {0}` gradient `(c₀, c₁, c₂, c₃; a₀..a₅; g₀, 0, 0, 0)` with `g₀ ≠ 0`
(no restriction on `c` or `a`, and no `CertOne0Locus` hypothesis needed).

With all five faces usable (given `LINK(01)` or equivalently `¬ VAN(01)`), the 14 single-column
inputs produce a 14-dimensional subspace whose orthogonal complement lies in the single line
`span ![-c₀, 0, -a₅, -a₄, -a₃, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]`, closing every `Sing {0}` stratum
at once via `one_anchor_reg_false_of_order`.
-/

@[expose] public section

set_option maxHeartbeats 1600000
noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0OffCore

open MvPolynomial Matrix
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.RegCascade hiding act pull
open UnitLinks Sing0Univ

variable {K : Type*} [Field K]

/-- The 100% general `Sing {0}` gradient (`g₁ = g₂ = g₃ = 0`, arbitrary `c`, `a`, `g₀`). -/
def sing0GenNu (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) : Fin 15 → K :=
  s03Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 0

/-- The containing normal line for arbitrary `Sing {0}` gradients. -/
def sing0GenNormal (c0 a3 a4 a5 : K) : Fin 15 → K :=
  ![-c0, 0, -a5, -a4, -a3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

private theorem g0_col_0_1 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 1 =
      U 0 + U 11 * c0 + U 12 * c0 + U 13 * c0 + U 14 * c0 := by
  rw [s03Col_eq_evalCol U _ 0 1 [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)]
    (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol, add_assoc]

private theorem g0_col_0_6 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 6 =
      U 1 + U 12 * a5 + U 13 * a5 + U 14 * a5 := by
  rw [s03Col_eq_evalCol U _ 0 6 [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol, add_assoc]

private theorem g0_col_0_7 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 7 =
      U 2 + U 11 * a5 + U 13 * a4 + U 14 * a4 := by
  rw [s03Col_eq_evalCol U _ 0 7 [(2, none), (11, some 10), (13, some 9), (14, some 9)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol, add_assoc]

private theorem g0_col_0_8 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 8 =
      U 3 + U 11 * a4 + U 12 * a4 + U 14 * a3 := by
  rw [s03Col_eq_evalCol U _ 0 8 [(3, none), (11, some 9), (12, some 9), (14, some 8)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol, add_assoc]

private theorem g0_col_0_9 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 9 =
      U 4 + U 11 * a3 + U 12 * a3 + U 13 * a3 := by
  rw [s03Col_eq_evalCol U _ 0 9 [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol, add_assoc]

private theorem g0_col_0_16 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 16 = U 10 := by
  rw [s03Col_eq_evalCol U _ 0 16 [(10, none), (13, some 14), (14, some 14)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_0_17 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 17 = U 9 := by
  rw [s03Col_eq_evalCol U _ 0 17 [(9, none), (12, some 14), (14, some 13)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_0_18 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 18 = U 8 := by
  rw [s03Col_eq_evalCol U _ 0 18 [(8, none), (12, some 13), (13, some 13)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_0_19 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 19 = U 7 := by
  rw [s03Col_eq_evalCol U _ 0 19 [(7, none), (11, some 14), (14, some 12)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_0_20 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 20 = U 6 := by
  rw [s03Col_eq_evalCol U _ 0 20 [(6, none), (11, some 13), (13, some 12)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_0_21 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 21 = U 5 := by
  rw [s03Col_eq_evalCol U _ 0 21 [(5, none), (11, some 12), (12, some 12)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_0_22 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 22 = U 14 * g0 := by
  rw [s03Col_eq_evalCol U _ 0 22 [(14, some 11)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_0_23 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 23 = U 13 * g0 := by
  rw [s03Col_eq_evalCol U _ 0 23 [(13, some 11)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_0_24 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 24 = U 12 * g0 := by
  rw [s03Col_eq_evalCol U _ 0 24 [(12, some 11)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_1_8 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 1 8 = U 12 * a4 + U 14 * a3 := by
  rw [s03Col_eq_evalCol U _ 1 8 [(12, some 9), (14, some 8)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_1_9 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 1 9 = U 12 * a3 + U 13 * a3 := by
  rw [s03Col_eq_evalCol U _ 1 9 [(12, some 8), (13, some 8)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_1_19 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 1 19 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 19 [(14, some 12)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_1_20 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 1 20 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 20 [(13, some 12)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_1_21 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 1 21 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 21 [(12, some 12)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_2_6 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 2 6 = U 13 * a5 + U 14 * a5 := by
  rw [s03Col_eq_evalCol U _ 2 6 [(13, some 10), (14, some 10)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_2_17 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 2 17 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 17 [(14, some 13)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_2_18 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 2 18 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 18 [(13, some 13)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_2_24 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 2 24 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 24 [(11, some 12)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_3_16 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 3 16 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 16 [(14, some 14)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_3_23 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 3 23 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 23 [(11, some 13)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_4_1 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 4 1 =
      U 12 * c0 + U 13 * c0 + U 14 * c0 := by
  rw [s03Col_eq_evalCol U _ 4 1 [(12, some 1), (13, some 1), (14, some 1)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol, add_assoc]

private theorem g0_col_4_7 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 4 7 = U 12 * a5 + U 14 * a4 := by
  rw [s03Col_eq_evalCol U _ 4 7 [(12, some 10), (14, some 9)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

private theorem g0_col_4_22 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) :
    s03Col U (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 4 22 = 0 := by
  rw [s03Col_eq_evalCol U _ 4 22 [(11, some 14)] (by decide)]
  simp [sing0GenNu, s03Nu, s03EvalCol]

/-- **100% Universal `Sing {0}` Dual Closure:** for arbitrary `(c₀..c₃, a₀..a₅)` and any `g₀ ≠ 0`,
all five faces with target `0` close the dual subspace `W` down to a line (`dim W ≤ 1`). -/
theorem sing0_gen_dualSpan (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 : K) (hg0 : g0 ≠ 0)
    (W : Set (Fin 15 → K))
    (hW : DualClosed 0 Finset.univ (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) W) :
    ∀ U ∈ W, ∃ t : K, U = t • sing0GenNormal c0 a3 a4 a5 := by
  have p7 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(19, (1 : K))]) (fun U' _ ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_1_19]; ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_19] at key
    linear_combination key
  have p6 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(20, (1 : K))]) (fun U' _ ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_1_20]; ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_20] at key
    linear_combination key
  have p5 : ∀ U ∈ W, U 5 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(21, (1 : K))]) (fun U' _ ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_1_21]; ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_21] at key
    linear_combination key
  have p9 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' _ ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_2_17]; ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_17] at key
    linear_combination key
  have p8 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' _ ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_2_18]; ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_18] at key
    linear_combination key
  have p12 : ∀ U ∈ W, U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(24, (1 : K))]) (fun U' _ ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_2_24]; ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_24] at key
    exact (mul_eq_zero.mp (show g0 * U 12 = 0 by linear_combination key)).resolve_left hg0
  have p10 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' _ ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_3_16]; ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_16] at key
    linear_combination key
  have p13 : ∀ U ∈ W, U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(23, (1 : K))]) (fun U' _ ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_3_23]; ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_23] at key
    exact (mul_eq_zero.mp (show g0 * U 13 = 0 by linear_combination key)).resolve_left hg0
  have p14 : ∀ U ∈ W, U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(22, (1 : K))]) (fun U' _ ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_4_22]; ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_22] at key
    exact (mul_eq_zero.mp (show g0 * U 14 = 0 by linear_combination key)).resolve_left hg0
  have p1 : ∀ U ∈ W, U 1 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_2_6]
      simp [p13 U' hU', p14 U' hU']) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_6] at key
    simpa [p12 U hU, p13 U hU, p14 U hU] using key
  have p2 : ∀ U ∈ W, U 2 + U 11 * a5 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(7, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_4_7]
      simp [p12 U' hU', p14 U' hU']) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_7] at key
    simpa [p13 U hU, p14 U hU] using key
  have p3 : ∀ U ∈ W, U 3 + U 11 * a4 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(8, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_1_8]
      simp [p12 U' hU', p14 U' hU']) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_8] at key
    simpa [p12 U hU, p14 U hU] using key
  have p4 : ∀ U ∈ W, U 4 + U 11 * a3 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(9, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_1_9]
      simp [p12 U' hU', p13 U' hU']) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_9] at key
    simpa [p12 U hU, p13 U hU] using key
  have p0 : ∀ U ∈ W, U 0 + U 11 * c0 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(1, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, g0_col_4_1]
      simp [p12 U' hU', p13 U' hU', p14 U' hU']) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, g0_col_0_1] at key
    simpa [p12 U hU, p13 U hU, p14 U hU] using key
  intro U hU
  refine ⟨U 11, ?_⟩
  funext r
  fin_cases r <;> simp [sing0GenNormal, Pi.smul_apply, smul_eq_mul]
  · linear_combination p0 U hU
  · exact p1 U hU
  · linear_combination p2 U hU
  · linear_combination p3 U hU
  · linear_combination p4 U hU
  · exact p5 U hU
  · exact p6 U hU
  · exact p7 U hU
  · exact p8 U hU
  · exact p9 U hU
  · exact p10 U hU
  · exact p12 U hU
  · exact p13 U hU
  · exact p14 U hU

/-- **100% Universal `Sing {0}` Closure Given `LINK(01)`:**
every `SingData Q` with a layered point `x` having `g₀ ≠ 0`, `g₁ = g₂ = g₃ = 0` is impossible
once `deltaMap 0 (G 0) = deltaMap 0 (G 1)`. No restriction on `c` or `a` is needed. -/
theorem sing0_all_false_of_link01 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 ≠ 0) (hg1 : normG Q x 1 = 0)
    (hg2 : normG Q x 2 = 0) (hg3 : normG Q x 3 = 0)
    (N D : InitRing K) (G : Fin 5 → InitRing K)
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hlink01 : deltaMap 0 (G 0) = deltaMap 0 (G 1)) : False := by
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hCQ.multiAffine
  set c0 := normC Q x 0
  set c1 := normC Q x 1
  set c2 := normC Q x 2
  set c3 := normC Q x 3
  set a0 := normA Q x 0
  set a1 := normA Q x 1
  set a2 := normA Q x 2
  set a3 := normA Q x 3
  set a4 := normA Q x 4
  set a5 := normA Q x 5
  set g0 := normG Q x 0
  have hnu_eq : cagVec (normC Q x) (normA Q x) (normG Q x) =
      sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 := by
    funext r
    fin_cases r <;> simp [cagVec, sing0GenNu, s03Nu, c0, c1, c2, c3, a0, a1, a2, a3, a4, a5,
      g0, hg1, hg2, hg3]
  have hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) i *ᵥ restrictV5 η := by
    intro η i
    have hm := tauUp_eq_tauMat_of_hW123
      (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hα hA) η i
    change _ = tauMat (fun _ ↦ cagVec (normC Q x) (normA Q x) (normG Q x)) i *ᵥ restrictV5 η at hm
    simpa only [baseInit, hnu_eq] using hm
  have hG0_s01 : ∀ η, restrictV4 (tauUp Q (baseInit x) η 0) =
      tauMat (fun _ ↦ s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 0) 0 *ᵥ restrictV5 η := by
    intro η
    have hs : sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 =
        s01Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 0 := by
      funext r; fin_cases r <;> rfl
    rw [← hs]; exact hG η 0
  let γ : Fin 5 → K := fun i ↦ eval (baseInit x) (G i)
  have hγ0 : γ 0 ≠ 0 := anchor_unit_zero hMA hCQ.irreducible h.hΔ hα hA hg0
    (hfacA 0) (hfacB 0)
  have hlink : ∀ pair : Fin 4, γ pair.castSucc = γ pair.succ := by
    intro pair
    have hh (p : Fin 3) := sing01_geo_l3_hatA_nonzero hMA h.hΔ hα hA hG0_s01 hg0 p
    have hrest (p : Fin 3) : γ p.succ.castSucc = γ p.succ.succ :=
      gamma_link hfacA hfacB x p.succ ⟨0, Or.inl (hh p)⟩
    fin_cases pair
    · have he := congrArg (eval (baseInit x)) hlink01
      simpa [γ, baseInit, eval_deltaMap_layered] using he
    · exact hrest 0
    · exact hrest 1
    · exact hrest 2
  have h0 : S03Onto (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) 0 :=
    s03Onto_face0 c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 0 hg0
  have honto := regM_onto hG h0
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcross⟩ := sing_reg_setup h hα hA
  have hU := upLimB_layB_eq_layU hMA h.hΔ hα hA
  obtain ⟨hclearA, hclearB⟩ := layered_taylor_clearing hMA hA hU
  have huse (P : MvPolynomial (Fin 15) K) (H : Fin 5 → InitRing K)
      (hclear : ∀ i, taylor (baseInit x) (H i) = chartMu Q (baseInit x) i *
        aeval (regF Q (baseInit x) (upperPoint Q x) i) P)
      (hfactor : ∀ d, H d * G 0 = H 0 * G d)
      {n : ℕ} (hPn : P ∈ idealOfVars (Fin 15) K ^ n)
      (hL : homogeneousComponent n P ≠ 0) :
      ∀ i ∈ (Finset.univ : Finset (Fin 5)),
        RegCascade.pull (regM Q (baseInit x) i) (homogeneousComponent n P) ≠ 0 := by
    intro i _
    refine usable_all_of_links (regM Q (baseInit x)) hL honto γ hγ0 hlink ?_ i (Set.mem_univ i)
    intro d
    have he := congrArg (taylor (baseInit x)) (hfactor d)
    rw [map_mul, map_mul, hclear d, hclear 0] at he
    exact transfer_of_series_cross _ hF0 _ hF1 (fun i ↦ taylor (baseInit x) (G i))
      (chartMu Q (baseInit x)) γ ((eval x (allDegA Q)) ^ 4) (pow_ne_zero 4 hA)
      (fun i ↦ constantCoeff_taylor _ _) (constantCoeff_chartMu hMA x) hPn 0 d he
  have hAN : centerA Q x ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hBN : centerB Q x ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨n, hAn, hLn, -⟩ := exists_order hAN
  obtain ⟨m, hBm, hLm, -⟩ := exists_order hBN
  rcases le_total n m with hnm | hmn
  · exact one_anchor_reg_false_of_order 0 Finset.univ (by simp)
      (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) (sing0GenNormal c0 a3 a4 a5)
      hG h0 (sing0_gen_dualSpan c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 hg0) _ hF0 hF1 hcop hA0 n hAn
      (Ideal.pow_le_pow_right hnm hBm) hLn (fun i _ j _ ↦ hcross i j)
      (huse (centerA Q x) (hatA Q) hclearA (fun d ↦ by rw [hfacA d, hfacA 0]; ring) hAn hLn)
  · exact one_anchor_reg_false_of_order 0 Finset.univ (by simp)
      (sing0GenNu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0) (sing0GenNormal c0 a3 a4 a5)
      hG h0 (sing0_gen_dualSpan c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g0 hg0) _ hF0 hF1 hcop.symm hB0 m hBm
      (Ideal.pow_le_pow_right hmn hAn) hLm (fun i _ j _ ↦ by linear_combination hcross j i)
      (huse (centerB Q x) (hatB Q) hclearB (fun d ↦ by rw [hfacB d, hfacB 0]; ring) hBm hLm)

/-- **Reduction of all `Sing {0}` to `VAN(01)`:**
given `SingData Q`, a layered point `x` with `g₀ ≠ 0, g₁ = g₂ = g₃ = 0`, and reduced factorization
`(N, D, G)`, `¬ (deltaMap 0 N = 0 ∧ deltaMap 0 D = 0)` already forces `False`! -/
theorem sing0_all_false_of_not_van01 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 ≠ 0) (hg1 : normG Q x 1 = 0)
    (hg2 : normG Q x 2 = 0) (hg3 : normG Q x 3 = 0)
    (N D : InitRing K) (G : Fin 5 → InitRing K)
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hnotvan : ¬ (deltaMap 0 N = 0 ∧ deltaMap 0 D = 0)) : False := by
  have hlink01 : deltaMap 0 (G 0) = deltaMap 0 (G 1) := by
    by_cases hD0 : deltaMap 0 D = 0
    · have hN0 : deltaMap 0 N ≠ 0 := fun hN ↦ hnotvan ⟨hN, hD0⟩
      have heB := delta_hatB Q 0
      change deltaMap 0 (hatB Q 0) = deltaMap 0 (hatB Q 1) at heB
      rw [hfacB 0, hfacB 1, map_mul, map_mul, map_neg, map_neg] at heB
      exact mul_right_cancel₀ hN0 (neg_injective (by simpa only [neg_mul] using heB))
    · have heA := delta_hatA Q 0
      change deltaMap 0 (hatA Q 0) = deltaMap 0 (hatA Q 1) at heA
      rw [hfacA 0, hfacA 1, map_mul, map_mul] at heA
      exact mul_right_cancel₀ hD0 heA
  exact sing0_all_false_of_link01 h hα hA hg0 hg1 hg2 hg3 N D G hfacA hfacB hlink01

#print axioms sing0_gen_dualSpan
#print axioms sing0_all_false_of_link01
#print axioms sing0_all_false_of_not_van01

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0OffCore
