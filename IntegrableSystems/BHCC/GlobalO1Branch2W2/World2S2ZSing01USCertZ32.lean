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

/-- Chart Z32/0; certificate codimension 1. -/
theorem s01US_Z32_b0_closure (a0 a3 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : a4 ≠ 0) (hn3 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a3 + a4) : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a3 + a4) : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        ((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p0 : ∀ U ∈ W, ((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a3 + a4) : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a0 * a4) : K)), ((3 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), (((-1) * a0 * c1) : K)), ((8 : Fin 26), (((-1) * a0 * c1) : K)), ((13 : Fin 26), ((a3 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_8, s01ColN_1_13]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a0 * a4) : K)), ((3 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), (((-1) * a0 * c1) : K)), ((8 : Fin 26), (((-1) * a0 * c1) : K)), ((13 : Fin 26), ((a3 * c1) : K))]) =
        (((-1) * a0 * a4) : K) * U 0 + (((-1) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_8, s01ColN_0_13]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p1 : ∀ U ∈ W, (((-1) * a0 * a4) : K) * U 0 + (((-1) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a0 * a4) : K)), ((3 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), (((-1) * a0 * c1) : K)), ((8 : Fin 26), (((-1) * a0 * c1) : K)), ((13 : Fin 26), ((a3 * c1) : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * (a4 ^ 2)) : K)), ((3 : Fin 26), ((a4 * (a3 ^ 2)) : K)), ((7 : Fin 26), (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K)), ((8 : Fin 26), ((a0 * a4 * c1) : K)), ((14 : Fin 26), ((a3 * a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_8, s01ColN_1_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * (a4 ^ 2)) : K)), ((3 : Fin 26), ((a4 * (a3 ^ 2)) : K)), ((7 : Fin 26), (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K)), ((8 : Fin 26), ((a0 * a4 * c1) : K)), ((14 : Fin 26), ((a3 * a4 * c1) : K))]) =
        ((a0 * (a4 ^ 2)) : K) * U 0 + (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K) * U 2 + ((a0 * a4 * c1) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_8, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p2 : ∀ U ∈ W, ((a0 * (a4 ^ 2)) : K) * U 0 + (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K) * U 2 + ((a0 * a4 * c1) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * (a4 ^ 2)) : K)), ((3 : Fin 26), ((a4 * (a3 ^ 2)) : K)), ((7 : Fin 26), (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K)), ((8 : Fin 26), ((a0 * a4 * c1) : K)), ((14 : Fin 26), ((a3 * a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), (((-1) * a0 * a4) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), (((-1) * a0 * a4) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) =
        ((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + (((-1) * a0 * a4 * c1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p3 : ∀ U ∈ W, ((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + (((-1) * a0 * a4 * c1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), (((-1) * a0 * a4) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-1) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a3 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-1) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a3 * c1) : K))]) =
        (((-1) * a4 * g1) : K) * U 0 + (((-1) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p4 : ∀ U ∈ W, (((-1) * a4 * g1) : K) * U 0 + (((-1) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-1) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a3 * c1) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K)), ((8 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a3 * a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K)), ((8 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a3 * a4 * c1) : K))]) =
        ((g1 * (a4 ^ 2)) : K) * U 0 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * U 2 + ((a4 * c1 * g1) : K) * U 3 + ((a3 * a4 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p5 : ∀ U ∈ W, ((g1 * (a4 ^ 2)) : K) * U 0 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * U 2 + ((a4 * c1 * g1) : K) * U 3 + ((a3 * a4 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K)), ((8 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a3 * a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p6 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p8 : ∀ U ∈ W, (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((9 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_7, s01ColN_3_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((9 : Fin 26), ((a4 * c1) : K))]) =
        ((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + ((a4 * c1) : K) * U 4 + ((a3 * a4 * c1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p12 : ∀ U ∈ W, ((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + ((a4 * c1) : K) * U 4 + ((a3 * a4 * c1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((9 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * c1) : K) * (U 2 - (U 14 * (0))) =
        (((-1) * a4) : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-1) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + ((-1) : K) * (((a0 * (a4 ^ 2)) : K) * U 0 + (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K) * U 2 + ((a0 * a4 * c1) : K) * U 3) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p2 U hU] at hid
    have hz : ((a0 * a3 * c1) : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn3)
  · change U 3 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * c1) : K) * (U 3 - (U 14 * (0))) =
        ((a4 + ((-1) * a3)) : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-1) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + (1 : K) * (((a0 * (a4 ^ 2)) : K) * U 0 + (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K) * U 2 + ((a0 * a4 * c1) : K) * U 3) + (((-1) * a0 * a3 * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p2 U hU, p11 U hU] at hid
    have hz : ((a0 * a3 * c1) : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn3)
  · change U 4 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 4 - (U 14 * (0))) =
        (a0 : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + (1 : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-1) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + (((-1) * a0 * a3) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p0 U hU, p1 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn3)
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * a4 * c1) : K) * (U 5 - (U 14 * (0))) =
        ((a4 * g1) : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-1) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + (g1 : K) * (((a0 * (a4 ^ 2)) : K) * U 0 + (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K) * U 2 + ((a0 * a4 * c1) : K) * U 3) + ((a0 * a3) : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5) + (((-1) * a0 * a3 * a4 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p2 U hU, p6 U hU, p11 U hU] at hid
    have hz : ((a0 * a3 * a4 * c1) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * a4 * c1) : K) * (U 6 - (U 14 * (0))) =
        (((-1) * g1) : K) * (((a0 * (a4 ^ 2)) : K) * U 0 + (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K) * U 2 + ((a0 * a4 * c1) : K) * U 3) + (a0 : K) * (((g1 * (a4 ^ 2)) : K) * U 0 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * U 2 + ((a4 * c1 * g1) : K) * U 3 + ((a3 * a4 * c1) : K) * U 6) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU, p5 U hU] at hid
    have hz : ((a0 * a3 * a4 * c1) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * c1) : K) * (U 7 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-1) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + (a0 : K) * ((((-1) * a4 * g1) : K) * U 0 + (((-1) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 7) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p4 U hU] at hid
    have hz : ((a0 * a3 * c1) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn3)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * a4 * c1) : K) * (U 11 - (U 14 * (0))) =
        (((-1) * a4) : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-1) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + ((-1) : K) * (((a0 * (a4 ^ 2)) : K) * U 0 + (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K) * U 2 + ((a0 * a4 * c1) : K) * U 3) + (((-1) * a3) : K) * (((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + (((-1) * a0 * a4 * c1) : K) * U 11) + ((a0 * a3 * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p2 U hU, p3 U hU, p11 U hU] at hid
    have hz : ((a0 * a3 * a4 * c1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 0 + ((a0 * c1) : K) * U 12) + (((-1) * a0) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p8 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn3)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * a4 * c1) : K) * (U 13 - (U 14 * (0))) =
        (((-1) * a0 * a4) : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + (1 : K) * (((a0 * (a4 ^ 2)) : K) * U 0 + (((a0 * a4 * c1) + ((-1) * a0 * a3 * c1)) : K) * U 2 + ((a0 * a4 * c1) : K) * U 3) + (a0 : K) * (((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + ((a4 * c1) : K) * U 4 + ((a3 * a4 * c1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p0 U hU, p2 U hU, p12 U hU] at hid
    have hz : ((a0 * a3 * a4 * c1) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn3)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b0_line (a0 a3 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : a4 ≠ 0) (hn3 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b0_closure a0 a3 a4 c1 g1 hn0 hn1 hn2 hn3 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/1; certificate codimension 1. -/
theorem s01US_Z32_b1_closure (a0 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), ((a4 ^ 2) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((8 : Fin 26), ((a0 * c1) : K)), ((13 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_8, s01ColN_1_13]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), ((a4 ^ 2) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((8 : Fin 26), ((a0 * c1) : K)), ((13 : Fin 26), ((a4 * c1) : K))]) =
        ((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + ((a0 * c1) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_8, s01ColN_0_13]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, ((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + ((a0 * c1) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), ((a4 ^ 2) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((8 : Fin 26), ((a0 * c1) : K)), ((13 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a0 * a4) : K)), ((3 : Fin 26), (((-1) * (a4 ^ 2)) : K)), ((7 : Fin 26), (((-2) * a0 * c1) : K)), ((8 : Fin 26), (((-1) * a0 * c1) : K)), ((14 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_8, s01ColN_1_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a0 * a4) : K)), ((3 : Fin 26), (((-1) * (a4 ^ 2)) : K)), ((7 : Fin 26), (((-2) * a0 * c1) : K)), ((8 : Fin 26), (((-1) * a0 * c1) : K)), ((14 : Fin 26), ((a4 * c1) : K))]) =
        (((-1) * a0 * a4) : K) * U 0 + (((-2) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_8, s01ColN_0_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * a0 * a4) : K) * U 0 + (((-2) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a0 * a4) : K)), ((3 : Fin 26), (((-1) * (a4 ^ 2)) : K)), ((7 : Fin 26), (((-2) * a0 * c1) : K)), ((8 : Fin 26), (((-1) * a0 * c1) : K)), ((14 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), (((-1) * a0 * a4) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), (((-1) * a0 * a4) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) =
        ((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + (((-1) * a0 * a4 * c1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, ((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + (((-1) * a0 * a4 * c1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), (((-1) * a0 * a4) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((19 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((19 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((19 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-2) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-2) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a4 * c1) : K))]) =
        (((-1) * a4 * g1) : K) * U 0 + (((-2) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * a4 * g1) : K) * U 0 + (((-2) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-2) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((9 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_7, s01ColN_3_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((9 : Fin 26), (c1 : K))]) =
        (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (c1 : K) * U 4 + (((-1) * a4 * c1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (c1 : K) * U 4 + (((-1) * a4 * c1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((9 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 2 - (U 14 * (0))) =
        ((-1) : K) * (((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + ((a0 * c1) : K) * U 3) + ((-1) : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-2) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p2 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 3 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 3 - (U 14 * (0))) =
        (2 : K) * (((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + ((a0 * c1) : K) * U 3) + (1 : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-2) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + (((-1) * a0 * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p2 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 4 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 4 - (U 14 * (0))) =
        ((a0 * c1) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + ((-1) : K) * (((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + ((a0 * c1) : K) * U 3) + ((a0 * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p1 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * c1) : K) * (U 5 - (U 14 * (0))) =
        (g1 : K) * (((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + ((a0 * c1) : K) * U 3) + (g1 : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-2) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + (a0 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5) + (((-1) * a0 * a4 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p2 U hU, p6 U hU, p11 U hU] at hid
    have hz : ((a0 * a4 * c1) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * c1) : K) * (U 6 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-2) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + (a0 : K) * ((((-1) * a4 * g1) : K) * U 0 + (((-2) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p5 U hU] at hid
    have hz : ((a0 * a4 * c1) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * c1) : K) * (U 7 - (U 14 * (0))) =
        (((-1) * g1) : K) * (((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + ((a0 * c1) : K) * U 3) + (a0 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 7) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p4 U hU] at hid
    have hz : ((a0 * a4 * c1) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * c1) : K) * (U 11 - (U 14 * (0))) =
        ((-1) : K) * (((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + ((a0 * c1) : K) * U 3) + ((-1) : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-2) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + ((-1) : K) * (((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + (((-1) * a0 * a4 * c1) : K) * U 11) + ((a0 * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p2 U hU, p3 U hU, p11 U hU] at hid
    have hz : ((a0 * a4 * c1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 0 + ((a0 * c1) : K) * U 12) + (((-1) * a0) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * c1) : K) * (U 13 - (U 14 * (0))) =
        ((a0 * c1) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((((-1) * a0 * a4) : K) * U 0 + (((-2) * a0 * c1) : K) * U 2 + (((-1) * a0 * c1) : K) * U 3) + (((-1) * a0) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (c1 : K) * U 4 + (((-1) * a4 * c1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p2 U hU, p12 U hU] at hid
    have hz : ((a0 * a4 * c1) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b1_line (a0 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b1_closure a0 a4 c1 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/2; certificate codimension 1. -/
theorem s01US_Z32_b2_closure (a3 a4 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a3 + a4) : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a3 + a4) : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        ((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p0 : ∀ U ∈ W, ((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a3 + a4) : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((3 : Fin 26), (a4 : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((8 : Fin 26), (((-1) * c1) : K)), ((13 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_8, s01ColN_1_13]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((3 : Fin 26), (a4 : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((8 : Fin 26), (((-1) * c1) : K)), ((13 : Fin 26), (c1 : K))]) =
        (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_8, s01ColN_0_13]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((3 : Fin 26), (a4 : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((8 : Fin 26), (((-1) * c1) : K)), ((13 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 ^ 2) : K)), ((3 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), (((a4 * c1) + ((-1) * a3 * c1)) : K)), ((8 : Fin 26), ((a4 * c1) : K)), ((14 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_8, s01ColN_1_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 ^ 2) : K)), ((3 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), (((a4 * c1) + ((-1) * a3 * c1)) : K)), ((8 : Fin 26), ((a4 * c1) : K)), ((14 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 ^ 2) : K) * U 0 + (((a4 * c1) + ((-1) * a3 * c1)) : K) * U 2 + ((a4 * c1) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_8, s01ColN_0_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, ((a4 ^ 2) : K) * U 0 + (((a4 * c1) + ((-1) * a3 * c1)) : K) * U 2 + ((a4 * c1) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 ^ 2) : K)), ((3 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), (((a4 * c1) + ((-1) * a3 * c1)) : K)), ((8 : Fin 26), ((a4 * c1) : K)), ((14 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((3 : Fin 26), (((-1) * a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((3 : Fin 26), (((-1) * a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) =
        ((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + (((-1) * a3 * a4 * c1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, ((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + (((-1) * a3 * a4 * c1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((3 : Fin 26), (((-1) * a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-1) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a3 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-1) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a3 * c1) : K))]) =
        (((-1) * a4 * g1) : K) * U 0 + (((-1) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (((-1) * a4 * g1) : K) * U 0 + (((-1) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-1) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a3 * c1) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K)), ((8 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a3 * a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K)), ((8 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a3 * a4 * c1) : K))]) =
        ((g1 * (a4 ^ 2)) : K) * U 0 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * U 2 + ((a4 * c1 * g1) : K) * U 3 + ((a3 * a4 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, ((g1 * (a4 ^ 2)) : K) * U 0 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * U 2 + ((a4 * c1 * g1) : K) * U 3 + ((a3 * a4 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K)), ((8 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a3 * a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a3 : K)), ((2 : Fin 26), (a3 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a3 : K)), ((2 : Fin 26), (a3 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a3 : K) * U 0 + ((a3 * c1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (a3 : K) * U 0 + ((a3 * c1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a3 : K)), ((2 : Fin 26), (a3 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((9 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_7, s01ColN_3_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((9 : Fin 26), ((a4 * c1) : K))]) =
        ((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + ((a4 * c1) : K) * U 4 + ((a3 * a4 * c1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, ((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + ((a4 * c1) : K) * U 4 + ((a3 * a4 * c1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((9 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 2 - (U 14 * (0))) =
        (((-1) * a4) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + ((-1) : K) * (((a4 ^ 2) : K) * U 0 + (((a4 * c1) + ((-1) * a3 * c1)) : K) * U 2 + ((a4 * c1) : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p2 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 3 - (U 14 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 3 - (U 14 * (0))) =
        ((a4 + ((-1) * a3)) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + (1 : K) * (((a4 ^ 2) : K) * U 0 + (((a4 * c1) + ((-1) * a3 * c1)) : K) * U 2 + ((a4 * c1) : K) * U 3) + (((-1) * a3 * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p2 U hU, p11 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 4 - (U 14 * (0)) = 0
    have hid : (c1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + (1 : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + (((-1) * a3) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p1 U hU, p11 U hU] at hid
    have hz : (c1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * c1) : K) * (U 5 - (U 14 * (0))) =
        ((a4 * g1) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + (g1 : K) * (((a4 ^ 2) : K) * U 0 + (((a4 * c1) + ((-1) * a3 * c1)) : K) * U 2 + ((a4 * c1) : K) * U 3) + (a3 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5) + (((-1) * a3 * a4 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p2 U hU, p6 U hU, p11 U hU] at hid
    have hz : ((a3 * a4 * c1) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * c1) : K) * (U 6 - (U 14 * (0))) =
        (((-1) * g1) : K) * (((a4 ^ 2) : K) * U 0 + (((a4 * c1) + ((-1) * a3 * c1)) : K) * U 2 + ((a4 * c1) : K) * U 3) + (1 : K) * (((g1 * (a4 ^ 2)) : K) * U 0 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * U 2 + ((a4 * c1 * g1) : K) * U 3 + ((a3 * a4 * c1) : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p5 U hU] at hid
    have hz : ((a3 * a4 * c1) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 7 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + (1 : K) * ((((-1) * a4 * g1) : K) * U 0 + (((-1) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 7) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p4 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * c1) : K) * (U 11 - (U 14 * (0))) =
        (((-1) * a4) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + ((-1) : K) * (((a4 ^ 2) : K) * U 0 + (((a4 * c1) + ((-1) * a3 * c1)) : K) * U 2 + ((a4 * c1) : K) * U 3) + ((-1) : K) * (((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + (((-1) * a3 * a4 * c1) : K) * U 11) + ((a3 * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p2 U hU, p3 U hU, p11 U hU] at hid
    have hz : ((a3 * a4 * c1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((a3 : K) * U 0 + ((a3 * c1) : K) * U 12) + (((-1) * a3) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU, p11 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * c1) : K) * (U 13 - (U 14 * (0))) =
        (((-1) * a4) : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + (1 : K) * (((a4 ^ 2) : K) * U 0 + (((a4 * c1) + ((-1) * a3 * c1)) : K) * U 2 + ((a4 * c1) : K) * U 3) + (1 : K) * (((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + ((a4 * c1) : K) * U 4 + ((a3 * a4 * c1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p2 U hU, p12 U hU] at hid
    have hz : ((a3 * a4 * c1) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b2_line (a3 a4 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b2_closure a3 a4 c1 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/3; certificate codimension 1. -/
theorem s01US_Z32_b3_closure (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((3 : Fin 26), (a4 : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((8 : Fin 26), (((-1) * c1) : K)), ((13 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_8, s01ColN_1_13]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((3 : Fin 26), (a4 : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((8 : Fin 26), (((-1) * c1) : K)), ((13 : Fin 26), (c1 : K))]) =
        (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_8, s01ColN_0_13]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((3 : Fin 26), (a4 : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((8 : Fin 26), (((-1) * c1) : K)), ((13 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (a4 : K)), ((3 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), ((2 * c1) : K)), ((8 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_8, s01ColN_1_14]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a4 : K)), ((3 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), ((2 * c1) : K)), ((8 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K))]) =
        (a4 : K) * U 0 + ((2 * c1) : K) * U 2 + (c1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_8, s01ColN_0_14]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, (a4 : K) * U 0 + ((2 * c1) : K) * U 2 + (c1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (a4 : K)), ((3 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), ((2 * c1) : K)), ((8 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((3 : Fin 26), (a4 : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((3 : Fin 26), (a4 : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((15 : Fin 26), (c1 : K))]) =
        (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + ((a4 * c1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + ((a4 * c1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((3 : Fin 26), (a4 : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((19 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((19 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((19 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-2) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-2) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a4 * c1) : K))]) =
        (((-1) * a4 * g1) : K) * U 0 + (((-2) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * a4 * g1) : K) * U 0 + (((-2) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-2) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((2 : Fin 26), (((-1) * a4) : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((2 : Fin 26), (((-1) * a4) : K)), ((15 : Fin 26), (c1 : K))]) =
        (((-1) * a4) : K) * U 0 + (((-1) * a4 * c1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (((-1) * a4) : K) * U 0 + (((-1) * a4 * c1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((2 : Fin 26), (((-1) * a4) : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((9 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_7, s01ColN_3_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((9 : Fin 26), (c1 : K))]) =
        (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (c1 : K) * U 4 + (((-1) * a4 * c1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (c1 : K) * U 4 + (((-1) * a4 * c1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((9 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (c1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + (1 : K) * ((a4 : K) * U 0 + ((2 * c1) : K) * U 2 + (c1 : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p2 U hU] at hid
    have hz : (c1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 3 - (U 14 * (0)) = 0
    have hid : (c1 : K) * (U 3 - (U 14 * (0))) =
        ((-2) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + ((-1) : K) * ((a4 : K) * U 0 + ((2 * c1) : K) * U 2 + (c1 : K) * U 3) + (((-1) * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p2 U hU, p11 U hU] at hid
    have hz : (c1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 4 - (U 14 * (0)) = 0
    have hid : (c1 : K) * (U 4 - (U 14 * (0))) =
        (c1 : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + (a4 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU, p1 U hU, p11 U hU] at hid
    have hz : (c1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 5 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + (((-1) * g1) : K) * ((a4 : K) * U 0 + ((2 * c1) : K) * U 2 + (c1 : K) * U 3) + (1 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5) + (((-1) * a4 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p2 U hU, p6 U hU, p11 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 6 - (U 14 * (0))) =
        (g1 : K) * ((a4 : K) * U 0 + ((2 * c1) : K) * U 2 + (c1 : K) * U 3) + (1 : K) * ((((-1) * a4 * g1) : K) * U 0 + (((-2) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 6) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p5 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 7 - (U 14 * (0))) =
        (g1 : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + (1 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 7) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p4 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 11 - (U 14 * (0))) =
        (1 : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (((-1) * c1) : K) * U 3) + (1 : K) * ((a4 : K) * U 0 + ((2 * c1) : K) * U 2 + (c1 : K) * U 3) + (1 : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + ((a4 * c1) : K) * U 11) + (a4 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p2 U hU, p3 U hU, p11 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 12 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * a4 * c1) : K) * U 12) + (((-1) * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU, p11 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 13 - (U 14 * (0))) =
        (c1 : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + ((-1) : K) * ((a4 : K) * U 0 + ((2 * c1) : K) * U 2 + (c1 : K) * U 3) + ((-1) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (c1 : K) * U 4 + (((-1) * a4 * c1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU, p2 U hU, p12 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b3_line (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b3_closure a4 c1 g1 hn0 hn1 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/4; certificate codimension 1. -/
theorem s01US_Z32_b4_closure (a0 a3 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : (a3 + a4) ≠ 0) (hn3 : a4 ≠ 0) (hn4 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), ((a0 * a3) : K)), ((9 : Fin 26), (((-1) * a0 * a4) : K)), ((13 : Fin 26), (((-1) * (a3 ^ 2)) : K)), ((14 : Fin 26), ((a3 * a4) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_9, s01ColN_1_13, s01ColN_1_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), ((a0 * a3) : K)), ((9 : Fin 26), (((-1) * a0 * a4) : K)), ((13 : Fin 26), (((-1) * (a3 ^ 2)) : K)), ((14 : Fin 26), ((a3 * a4) : K))]) =
        ((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_9, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p1 : ∀ U ∈ W, ((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), ((a0 * a3) : K)), ((9 : Fin 26), (((-1) * a0 * a4) : K)), ((13 : Fin 26), (((-1) * (a3 ^ 2)) : K)), ((14 : Fin 26), ((a3 * a4) : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((a0 * (a3 ^ 2)) + ((-1) * a3 * (a0 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * a3 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K)), ((9 : Fin 26), (((a4 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K)), ((13 : Fin 26), (((a0 * (a3 ^ 2)) + (a0 * a3 * a4)) : K)), ((15 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_13, s01ColN_1_15]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((a0 * (a3 ^ 2)) + ((-1) * a3 * (a0 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * a3 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K)), ((9 : Fin 26), (((a4 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K)), ((13 : Fin 26), (((a0 * (a3 ^ 2)) + (a0 * a3 * a4)) : K)), ((15 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        (((a0 * (a3 ^ 2)) + ((-1) * a3 * (a0 ^ 2))) : K) * U 2 + ((((-1) * a3 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K) * U 3 + (((a4 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K) * U 4 + ((((-1) * a0 * a3 * (a4 ^ 2)) + ((-1) * a0 * a4 * (a3 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_13, s01ColN_0_15]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p2 : ∀ U ∈ W, (((a0 * (a3 ^ 2)) + ((-1) * a3 * (a0 ^ 2))) : K) * U 2 + ((((-1) * a3 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K) * U 3 + (((a4 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K) * U 4 + ((((-1) * a0 * a3 * (a4 ^ 2)) + ((-1) * a0 * a4 * (a3 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((a0 * (a3 ^ 2)) + ((-1) * a3 * (a0 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * a3 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K)), ((9 : Fin 26), (((a4 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K)), ((13 : Fin 26), (((a0 * (a3 ^ 2)) + (a0 * a3 * a4)) : K)), ((15 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * a3 * g1) : K)), ((8 : Fin 26), (((-1) * a3 * g1) : K)), ((9 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), (((a3 ^ 2) + (a3 * a4)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * a3 * g1) : K)), ((8 : Fin 26), (((-1) * a3 * g1) : K)), ((9 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), (((a3 ^ 2) + (a3 * a4)) : K))]) =
        (((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p3 : ∀ U ∈ W, (((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * a3 * g1) : K)), ((8 : Fin 26), (((-1) * a3 * g1) : K)), ((9 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), (((a3 ^ 2) + (a3 * a4)) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a3 * a4 * g1) : K)), ((9 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a3 * a4 * g1) : K)), ((9 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        (((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p4 : ∀ U ∈ W, (((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a3 * a4 * g1) : K)), ((9 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), (((-1) * a4 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((21 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), (((-1) * a4 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((21 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) =
        ((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p5 : ∀ U ∈ W, ((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), (((-1) * a4 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((21 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), ((a0 * a3 * g1) : K)), ((8 : Fin 26), ((a0 * a3 * g1) : K)), ((9 : Fin 26), (((-1) * a0 * a4 * g1) : K)), ((13 : Fin 26), ((((-1) * g1 * (a3 ^ 2)) + ((-1) * a3 * a4 * g1)) : K)), ((25 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_13, s01ColN_1_25]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), ((a0 * a3 * g1) : K)), ((8 : Fin 26), ((a0 * a3 * g1) : K)), ((9 : Fin 26), (((-1) * a0 * a4 * g1) : K)), ((13 : Fin 26), ((((-1) * g1 * (a3 ^ 2)) + ((-1) * a3 * a4 * g1)) : K)), ((25 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        ((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_13, s01ColN_0_25]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p6 : ∀ U ∈ W, ((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), ((a0 * a3 * g1) : K)), ((8 : Fin 26), ((a0 * a3 * g1) : K)), ((9 : Fin 26), (((-1) * a0 * a4 * g1) : K)), ((13 : Fin 26), ((((-1) * g1 * (a3 ^ 2)) + ((-1) * a3 * a4 * g1)) : K)), ((25 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((11 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_11, s01ColN_2_15]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((11 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a4 : K))]) =
        (((-1) * a0) : K) * U 3 + ((a0 * a4) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11, s01ColN_0_15]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p8 : ∀ U ∈ W, (((-1) * a0) : K) * U 3 + ((a0 * a4) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((11 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_9, s01ColN_3_12, s01ColN_3_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 + (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 4 + (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * g1) : K) * (U 2 - (U 14 * (0))) =
        (((-1) * g1) : K) * (((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4) + (1 : K) * (((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU, p6 U hU] at hid
    have hz : ((a0 * a3 * g1) : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn4)
  · change U 3 - (U 14 * (0)) = 0
    have hid : ((a0 * g1 * (a3 ^ 2) * (a3 + a4)) : K) * (U 3 - (U 14 * (0))) =
        (((g1 * (a3 ^ 2)) + (a3 * a4 * g1) + ((-1) * a0 * a3 * g1) + ((-1) * a0 * a4 * g1)) : K) * (((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4) + ((a0 ^ 2) : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + ((a0 * a3) : K) * (((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4) + (((a0 * a3 * g1 * (a4 ^ 2)) + (a0 * a4 * g1 * (a3 ^ 2))) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + ((((-1) * a3 * (a0 ^ 2) * (a4 ^ 2)) + ((-1) * a4 * (a0 ^ 2) * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * g1 * (a3 ^ 2) * (a3 + a4)) : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn4) (pow_ne_zero 2 hn1)) hn2) using 1 <;> ring)
  · change U 4 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 4 - (U 14 * (0))) =
        ((((-1) * a3 * g1) + ((-1) * a4 * g1)) : K) * (((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4) + (a0 : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (a3 : K) * (((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4) + (((a3 * g1 * (a4 ^ 2)) + (a4 * g1 * (a3 ^ 2))) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + ((((-1) * a0 * a3 * (a4 ^ 2)) + ((-1) * a0 * a4 * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 hn3) hn4) hn2)
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * (a3 ^ 2) * (a3 + a4)) : K) * (U 5 - (U 14 * (0))) =
        (((g1 * (a3 ^ 2)) + (a3 * a4 * g1) + ((-1) * a0 * a3 * g1) + ((-1) * a0 * a4 * g1)) : K) * (((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4) + ((a0 ^ 2) : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + ((a0 * (a3 ^ 2)) : K) * (((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5) + ((((-1) * (a3 ^ 2)) + (a0 * a3)) : K) * (((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4) + (((a0 * a3 * g1 * (a4 ^ 2)) + (a0 * a4 * g1 * (a3 ^ 2))) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + ((((-1) * a3 * (a0 ^ 2) * (a4 ^ 2)) + ((-1) * a4 * (a0 ^ 2) * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU, p4 U hU, p5 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * a4 * (a3 ^ 2) * (a3 + a4)) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn3) (pow_ne_zero 2 hn1)) hn2) using 1 <;> ring)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * a4 * (a3 + a4)) : K) * (U 6 - (U 14 * (0))) =
        ((((-1) * a3 * g1) + ((-1) * a4 * g1)) : K) * (((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4) + (a0 : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (a3 : K) * (((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU] at hid
    have hz : ((a0 * a3 * a4 * (a3 + a4)) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn3) hn2)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * (a3 + a4)) : K) * (U 7 - (U 14 * (0))) =
        (a0 : K) * ((((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7) + (1 : K) * (((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p6 U hU] at hid
    have hz : ((a0 * a3 * (a3 + a4)) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * g1 * (a3 ^ 2) * (a3 + a4)) : K) * (U 11 - (U 14 * (0))) =
        ((((-1) * g1 * (a3 ^ 2)) + (a0 * a3 * g1) + (a0 * a4 * g1) + ((-1) * a3 * a4 * g1)) : K) * (((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4) + (((-1) * a3 * g1) : K) * ((((a0 * (a3 ^ 2)) + ((-1) * a3 * (a0 ^ 2))) : K) * U 2 + ((((-1) * a3 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K) * U 3 + (((a4 * (a0 ^ 2)) + ((-1) * a0 * a3 * a4)) : K) * U 4 + ((((-1) * a0 * a3 * (a4 ^ 2)) + ((-1) * a0 * a4 * (a3 ^ 2))) : K) * U 11) + (((-1) * (a0 ^ 2)) : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (((a3 ^ 2) + ((-2) * a0 * a3)) : K) * (((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4) + ((((-1) * a0 * a3 * g1 * (a4 ^ 2)) + ((-1) * a0 * a4 * g1 * (a3 ^ 2))) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + (((a3 * (a0 ^ 2) * (a4 ^ 2)) + (a4 * (a0 ^ 2) * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU, p2 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * a4 * g1 * (a3 ^ 2) * (a3 + a4)) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn3) hn4) (pow_ne_zero 2 hn1)) hn2) using 1 <;> ring)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * g1 * (a3 ^ 2) * (a3 + a4)) : K) * (U 12 - (U 14 * (0))) =
        (((g1 * (a3 ^ 2)) + (a3 * a4 * g1) + ((-1) * a0 * a3 * g1) + ((-1) * a0 * a4 * g1)) : K) * (((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4) + ((a0 ^ 2) : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + ((a0 * a3) : K) * (((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4) + (((g1 * (a3 ^ 3)) + (a4 * g1 * (a3 ^ 2))) : K) * ((((-1) * a0) : K) * U 3 + ((a0 * a4) : K) * U 12) + (((a0 * a3 * g1 * (a4 ^ 2)) + (a0 * a4 * g1 * (a3 ^ 2))) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + ((((-1) * a3 * (a0 ^ 2) * (a4 ^ 2)) + ((-1) * a4 * (a0 ^ 2) * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU, p8 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * a4 * g1 * (a3 ^ 2) * (a3 + a4)) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn3) hn4) (pow_ne_zero 2 hn1)) hn2) using 1 <;> ring)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * a4 * g1 * (a3 + a4)) : K) * (U 13 - (U 14 * (0))) =
        (((a3 * g1) + (a4 * g1)) : K) * (((a0 * a3) : K) * U 3 + (((-1) * a0 * a4) : K) * U 4) + (((-1) * a0) : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (((-1) * a3) : K) * (((a0 * a3 * g1) : K) * U 2 + ((a0 * a3 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 4) + (((a0 * a3 * (a4 ^ 2)) + (a0 * a4 * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU, p13 U hU] at hid
    have hz : ((a0 * a3 * a4 * g1 * (a3 + a4)) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn3) hn4) hn2)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b4_line (a0 a3 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : (a3 + a4) ≠ 0) (hn3 : a4 ≠ 0) (hn4 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b4_closure a0 a3 a4 g1 hn0 hn1 hn2 hn3 hn4 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/5; certificate codimension 1. -/
theorem s01US_Z32_b5_closure (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (a4 : K)), ((14 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_13, s01ColN_1_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (a4 : K)), ((14 : Fin 26), (a4 : K))]) =
        (((-1) * a0) : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * a0) : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (a4 : K)), ((14 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), (((-1) * a0 * g1) : K)), ((15 : Fin 26), (((-1) * a4 * g1) : K)), ((19 : Fin 26), (((a0 ^ 2) + (a0 * a4)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_13, s01ColN_1_15, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), (((-1) * a0 * g1) : K)), ((15 : Fin 26), (((-1) * a4 * g1) : K)), ((19 : Fin 26), (((a0 ^ 2) + (a0 * a4)) : K))]) =
        ((a0 * g1) : K) * U 3 + (((a0 ^ 2) + (a0 * a4)) : K) * U 7 + ((a0 * a4 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_13, s01ColN_0_15, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p3 : ∀ U ∈ W, ((a0 * g1) : K) * U 3 + (((a0 ^ 2) + (a0 * a4)) : K) * U 7 + ((a0 * a4 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), (((-1) * a0 * g1) : K)), ((15 : Fin 26), (((-1) * a4 * g1) : K)), ((19 : Fin 26), (((a0 ^ 2) + (a0 * a4)) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), ((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K)), ((8 : Fin 26), (((-1) * a0 * a4 * g1) : K)), ((13 : Fin 26), ((a0 * a4 * g1) : K)), ((15 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_13, s01ColN_1_15, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), ((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K)), ((8 : Fin 26), (((-1) * a0 * a4 * g1) : K)), ((13 : Fin 26), ((a0 * a4 * g1) : K)), ((15 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K))]) =
        ((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K) * U 2 + (((-1) * a0 * a4 * g1) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 6 + (((-1) * a0 * g1 * (a4 ^ 2)) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_13, s01ColN_0_15, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p4 : ∀ U ∈ W, ((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K) * U 2 + (((-1) * a0 * a4 * g1) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 6 + (((-1) * a0 * g1 * (a4 ^ 2)) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), ((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K)), ((8 : Fin 26), (((-1) * a0 * a4 * g1) : K)), ((13 : Fin 26), ((a0 * a4 * g1) : K)), ((15 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1 * (a0 ^ 2)) : K)), ((13 : Fin 26), (((-1) * a0 * a4 * g1) : K)), ((15 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((21 : Fin 26), (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_13, s01ColN_1_15, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1 * (a0 ^ 2)) : K)), ((13 : Fin 26), (((-1) * a0 * a4 * g1) : K)), ((15 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((21 : Fin 26), (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K))]) =
        (((-1) * g1 * (a0 ^ 2)) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 5 + ((a0 * g1 * (a4 ^ 2)) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_13, s01ColN_0_15, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * g1 * (a0 ^ 2)) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 5 + ((a0 * g1 * (a4 ^ 2)) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1 * (a0 ^ 2)) : K)), ((13 : Fin 26), (((-1) * a0 * a4 * g1) : K)), ((15 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((21 : Fin 26), (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), (((-1) * a4 * g1) : K)), ((15 : Fin 26), ((a4 * g1) : K)), ((25 : Fin 26), (((a4 ^ 2) + (a0 * a4)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_13, s01ColN_1_15, s01ColN_1_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), (((-1) * a4 * g1) : K)), ((15 : Fin 26), ((a4 * g1) : K)), ((25 : Fin 26), (((a4 ^ 2) + (a0 * a4)) : K))]) =
        (((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_13, s01ColN_0_15, s01ColN_0_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p6 : ∀ U ∈ W, (((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), (((-1) * a4 * g1) : K)), ((15 : Fin 26), ((a4 * g1) : K)), ((25 : Fin 26), (((a4 ^ 2) + (a0 * a4)) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((11 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_11, s01ColN_2_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((11 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a4 : K))]) =
        (((-1) * a0) : K) * U 3 + ((a0 * a4) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11, s01ColN_0_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p8 : ∀ U ∈ W, (((-1) * a0) : K) * U 3 + ((a0 * a4) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((11 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_9, s01ColN_3_12, s01ColN_3_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 + (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 4 + (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 2 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * a0) : K) * U 2) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (a0 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 3 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * g1 * (a0 + a4)) : K) * (U 3 - (U 14 * (0))) =
        (((a0 * g1 * (a4 ^ 2)) + (a4 * g1 * (a0 ^ 2))) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (((g1 * (a0 ^ 2)) + (g1 * (a4 ^ 2)) + (2 * a0 * a4 * g1)) : K) * ((((-1) * a0) : K) * U 2) + (((-1) * a0) : K) * (((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K) * U 2 + (((-1) * a0 * a4 * g1) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 6 + (((-1) * a0 * g1 * (a4 ^ 2)) : K) * U 11) + ((a0 * a4) : K) * ((((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11) + ((((-1) * a0 * g1 * (a4 ^ 2)) + ((-1) * a4 * g1 * (a0 ^ 2))) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + (((a4 * (a0 ^ 3)) + ((a0 ^ 2) * (a4 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p2 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * a4 * g1 * (a0 + a4)) : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn2) hn3) hn1)
  · change U 4 - (U 14 * (0)) = 0
    have hid : ((a4 * g1 * (a0 + a4)) : K) * (U 4 - (U 14 * (0))) =
        ((((-1) * a0 * g1) + ((-1) * a4 * g1)) : K) * ((((-1) * a0) : K) * U 2) + (1 : K) * (((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K) * U 2 + (((-1) * a0 * a4 * g1) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 6 + (((-1) * a0 * g1 * (a4 ^ 2)) : K) * U 11) + (((-1) * a4) : K) * ((((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11) + (((g1 * (a4 ^ 2)) + (a0 * a4 * g1)) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + ((((-1) * a0 * (a4 ^ 2)) + ((-1) * a4 * (a0 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a4 * g1 * (a0 + a4)) : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn2 hn3) hn1)
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * (a4 ^ 2) * (a0 + a4)) : K) * (U 5 - (U 14 * (0))) =
        (((a0 * g1 * (a4 ^ 2)) + (a4 * g1 * (a0 ^ 2))) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (((g1 * (a0 ^ 2)) + (g1 * (a4 ^ 2)) + (2 * a0 * a4 * g1)) : K) * ((((-1) * a0) : K) * U 2) + (((-1) * a0) : K) * (((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K) * U 2 + (((-1) * a0 * a4 * g1) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 6 + (((-1) * a0 * g1 * (a4 ^ 2)) : K) * U 11) + (a4 : K) * ((((-1) * g1 * (a0 ^ 2)) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 5 + ((a0 * g1 * (a4 ^ 2)) : K) * U 11) + (((a4 ^ 2) + (a0 * a4)) : K) * ((((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11) + ((((-1) * a0 * g1 * (a4 ^ 2)) + ((-1) * a4 * g1 * (a0 ^ 2))) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + (((a4 * (a0 ^ 3)) + ((a0 ^ 2) * (a4 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p2 U hU, p4 U hU, p5 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * (a4 ^ 2) * (a0 + a4)) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero 2 hn2)) hn1) using 1 <;> ring)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * (a0 + a4)) : K) * (U 6 - (U 14 * (0))) =
        ((((-1) * a0 * g1) + ((-1) * a4 * g1)) : K) * ((((-1) * a0) : K) * U 2) + (1 : K) * (((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K) * U 2 + (((-1) * a0 * a4 * g1) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 6 + (((-1) * a0 * g1 * (a4 ^ 2)) : K) * U 11) + (((-1) * a4) : K) * ((((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU, p4 U hU, p6 U hU] at hid
    have hz : ((a0 * a4 * (a0 + a4)) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn2) hn1)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a0 * (a0 + a4)) : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * (((a0 * g1) : K) * U 3 + (((a0 ^ 2) + (a0 * a4)) : K) * U 7 + ((a0 * a4 * g1) : K) * U 11) + (1 : K) * ((((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p3 U hU, p6 U hU] at hid
    have hz : ((a0 * (a0 + a4)) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * g1 * (a4 ^ 2) * (a0 + a4)) : K) * (U 11 - (U 14 * (0))) =
        ((((-1) * a0 * g1 * (a4 ^ 2)) + ((-1) * a4 * g1 * (a0 ^ 2))) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + ((((-1) * g1 * (a0 ^ 2)) + ((-1) * g1 * (a4 ^ 2)) + ((-2) * a0 * a4 * g1)) : K) * ((((-1) * a0) : K) * U 2) + (a0 : K) * (((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K) * U 2 + (((-1) * a0 * a4 * g1) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 6 + (((-1) * a0 * g1 * (a4 ^ 2)) : K) * U 11) + ((((-1) * (a4 ^ 2)) + ((-2) * a0 * a4)) : K) * ((((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11) + (((a0 * g1 * (a4 ^ 2)) + (a4 * g1 * (a0 ^ 2))) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + ((((-1) * a4 * (a0 ^ 3)) + ((-1) * (a0 ^ 2) * (a4 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p2 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * g1 * (a4 ^ 2) * (a0 + a4)) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn3) (pow_ne_zero 2 hn2)) hn1) using 1 <;> ring)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * g1 * (a4 ^ 2) * (a0 + a4)) : K) * (U 12 - (U 14 * (0))) =
        (((a0 * g1 * (a4 ^ 2)) + (a4 * g1 * (a0 ^ 2))) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (((g1 * (a0 ^ 2)) + (g1 * (a4 ^ 2)) + (2 * a0 * a4 * g1)) : K) * ((((-1) * a0) : K) * U 2) + (((-1) * a0) : K) * (((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K) * U 2 + (((-1) * a0 * a4 * g1) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 6 + (((-1) * a0 * g1 * (a4 ^ 2)) : K) * U 11) + ((a0 * a4) : K) * ((((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11) + (((g1 * (a4 ^ 2)) + (a0 * a4 * g1)) : K) * ((((-1) * a0) : K) * U 3 + ((a0 * a4) : K) * U 12) + ((((-1) * a0 * g1 * (a4 ^ 2)) + ((-1) * a4 * g1 * (a0 ^ 2))) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + (((a4 * (a0 ^ 3)) + ((a0 ^ 2) * (a4 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p2 U hU, p4 U hU, p6 U hU, p8 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * g1 * (a4 ^ 2) * (a0 + a4)) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn3) (pow_ne_zero 2 hn2)) hn1) using 1 <;> ring)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * g1 * (a0 + a4)) : K) * (U 13 - (U 14 * (0))) =
        (((a0 * g1) + (a4 * g1)) : K) * ((((-1) * a0) : K) * U 2) + ((-1) : K) * (((((-1) * g1 * (a0 ^ 2)) + ((-1) * a0 * a4 * g1)) : K) * U 2 + (((-1) * a0 * a4 * g1) : K) * U 3 + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * U 6 + (((-1) * a0 * g1 * (a4 ^ 2)) : K) * U 11) + (a4 : K) * ((((-1) * a0 * g1) : K) * U 3 + (((-1) * a0 * a4 * g1) : K) * U 11) + (((a0 * (a4 ^ 2)) + (a4 * (a0 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU, p4 U hU, p6 U hU, p13 U hU] at hid
    have hz : ((a0 * a4 * g1 * (a0 + a4)) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn2) hn3) hn1)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b5_line (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b5_closure a0 a4 g1 hn0 hn1 hn2 hn3 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/6; certificate codimension 1. -/
theorem s01US_Z32_b6_closure (a3 a4 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (a3 : K)), ((9 : Fin 26), (((-1) * a4) : K)), ((13 : Fin 26), (((-1) * a3) : K)), ((14 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_9, s01ColN_1_13, s01ColN_1_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (a3 : K)), ((9 : Fin 26), (((-1) * a4) : K)), ((13 : Fin 26), (((-1) * a3) : K)), ((14 : Fin 26), (a4 : K))]) =
        (a3 : K) * U 3 + (((-1) * a4) : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_9, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p1 : ∀ U ∈ W, (a3 : K) * U 3 + (((-1) * a4) : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (a3 : K)), ((9 : Fin 26), (((-1) * a4) : K)), ((13 : Fin 26), (((-1) * a3) : K)), ((14 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * a3) : K)), ((13 : Fin 26), (a3 : K)), ((15 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_13, s01ColN_1_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * a3) : K)), ((13 : Fin 26), (a3 : K)), ((15 : Fin 26), (a4 : K))]) =
        (((-1) * a3) : K) * U 3 + (((-1) * a3 * a4) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_13, s01ColN_0_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * a3) : K) * U 3 + (((-1) * a3 * a4) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * a3) : K)), ((13 : Fin 26), (a3 : K)), ((15 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * a3 * g1) : K)), ((8 : Fin 26), (((-1) * a3 * g1) : K)), ((9 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), (((a3 ^ 2) + (a3 * a4)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * a3 * g1) : K)), ((8 : Fin 26), (((-1) * a3 * g1) : K)), ((9 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), (((a3 ^ 2) + (a3 * a4)) : K))]) =
        (((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p3 : ∀ U ∈ W, (((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * a3 * g1) : K)), ((8 : Fin 26), (((-1) * a3 * g1) : K)), ((9 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), (((a3 ^ 2) + (a3 * a4)) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a3 * a4 * g1) : K)), ((9 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a3 * a4 * g1) : K)), ((9 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        (((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p4 : ∀ U ∈ W, (((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a3 * a4 * g1) : K)), ((9 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), (((-1) * a4 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((21 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), (((-1) * a4 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((21 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) =
        ((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p5 : ∀ U ∈ W, ((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), (((-1) * a4 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((21 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), ((a3 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((13 : Fin 26), ((((-1) * a3 * g1) + ((-1) * a4 * g1)) : K)), ((25 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_13, s01ColN_1_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), ((a3 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((13 : Fin 26), ((((-1) * a3 * g1) + ((-1) * a4 * g1)) : K)), ((25 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) =
        ((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_13, s01ColN_0_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p6 : ∀ U ∈ W, ((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), ((a3 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((13 : Fin 26), ((((-1) * a3 * g1) + ((-1) * a4 * g1)) : K)), ((25 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (((-1) * a3) : K)), ((11 : Fin 26), (((-1) * a3) : K)), ((15 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_11, s01ColN_2_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * a3) : K)), ((11 : Fin 26), (((-1) * a3) : K)), ((15 : Fin 26), (a4 : K))]) =
        (((-1) * a3) : K) * U 3 + ((a3 * a4) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11, s01ColN_0_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p8 : ∀ U ∈ W, (((-1) * a3) : K) * U 3 + ((a3 * a4) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * a3) : K)), ((11 : Fin 26), (((-1) * a3) : K)), ((15 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_9, s01ColN_3_12, s01ColN_3_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 + (a3 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 4 + (a3 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : ((a3 * g1) : K) * (U 2 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((a3 : K) * U 3 + (((-1) * a4) : K) * U 4) + (1 : K) * (((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p6 U hU] at hid
    have hz : ((a3 * g1) : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn3)
  · change U 3 - (U 14 * (0)) = 0
    have hid : ((a3 * g1 * (a3 + a4)) : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (a3 : K) * (((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4) + (((g1 * (a4 ^ 2)) + (a3 * a4 * g1)) : K) * ((1 : K) * U 4 + (a3 : K) * U 13) + ((((-1) * a3 * (a4 ^ 2)) + ((-1) * a4 * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a3 * g1 * (a3 + a4)) : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn3) hn1)
  · change U 4 - (U 14 * (0)) = 0
    have hid : ((a4 * g1 * (a3 + a4)) : K) * (U 4 - (U 14 * (0))) =
        ((((-1) * a3 * g1) + ((-1) * a4 * g1)) : K) * ((a3 : K) * U 3 + (((-1) * a4) : K) * U 4) + (1 : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (a3 : K) * (((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4) + (((g1 * (a4 ^ 2)) + (a3 * a4 * g1)) : K) * ((1 : K) * U 4 + (a3 : K) * U 13) + ((((-1) * a3 * (a4 ^ 2)) + ((-1) * a4 * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a4 * g1 * (a3 + a4)) : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn2 hn3) hn1)
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * (a3 + a4)) : K) * (U 5 - (U 14 * (0))) =
        (1 : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (a3 : K) * (((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5) + (((g1 * (a4 ^ 2)) + (a3 * a4 * g1)) : K) * ((1 : K) * U 4 + (a3 : K) * U 13) + ((((-1) * a3 * (a4 ^ 2)) + ((-1) * a4 * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU, p5 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a3 * a4 * (a3 + a4)) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn2) hn1)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * (a3 + a4)) : K) * (U 6 - (U 14 * (0))) =
        ((((-1) * a3 * g1) + ((-1) * a4 * g1)) : K) * ((a3 : K) * U 3 + (((-1) * a4) : K) * U 4) + (1 : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (a3 : K) * (((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU] at hid
    have hz : ((a3 * a4 * (a3 + a4)) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn2) hn1)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a3 * (a3 + a4)) : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7) + (1 : K) * (((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p3 U hU, p6 U hU] at hid
    have hz : ((a3 * (a3 + a4)) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 11 - (U 14 * (0))) =
        ((((-1) * a3 * g1) + ((-1) * a4 * g1)) : K) * ((((-1) * a3) : K) * U 3 + (((-1) * a3 * a4) : K) * U 11) + ((-1) : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (((-1) * a3) : K) * (((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4) + ((((-1) * g1 * (a4 ^ 2)) + ((-1) * a3 * a4 * g1)) : K) * ((1 : K) * U 4 + (a3 : K) * U 13) + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn2) hn3) hn1)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (a3 : K) * (((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4) + (((a3 * g1) + (a4 * g1)) : K) * ((((-1) * a3) : K) * U 3 + ((a3 * a4) : K) * U 12) + (((g1 * (a4 ^ 2)) + (a3 * a4 * g1)) : K) * ((1 : K) * U 4 + (a3 : K) * U 13) + ((((-1) * a3 * (a4 ^ 2)) + ((-1) * a4 * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU, p6 U hU, p8 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn2) hn3) hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 13 - (U 14 * (0))) =
        (((a3 * g1) + (a4 * g1)) : K) * ((a3 : K) * U 3 + (((-1) * a4) : K) * U 4) + ((-1) : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (((-1) * a3) : K) * (((a3 * g1) : K) * U 2 + ((a3 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4) + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU, p13 U hU] at hid
    have hz : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn2) hn3) hn1)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b6_line (a3 a4 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a3 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b6_closure a3 a4 g1 hn0 hn1 hn2 hn3 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/7; certificate codimension 1. -/
theorem s01US_Z32_b7_closure (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_13, s01ColN_1_14]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K)), ((13 : Fin 26), ((-1) : K)), ((15 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_13, s01ColN_1_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K)), ((13 : Fin 26), ((-1) : K)), ((15 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 + (a4 : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_13, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (1 : K) * U 3 + (a4 : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K)), ((13 : Fin 26), ((-1) : K)), ((15 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_19, s01ColN_1_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_19, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (((-1) * a4) : K)), ((21 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_19, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (((-1) * a4) : K)), ((21 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 + (((-1) * a4) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_19, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 + (((-1) * a4) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (((-1) * a4) : K)), ((21 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (((-1) * a4) : K)), ((25 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19, s01ColN_1_25]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (((-1) * a4) : K)), ((25 : Fin 26), (a4 : K))]) =
        (((-1) * a4) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19, s01ColN_0_25]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (((-1) * a4) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (((-1) * a4) : K)), ((25 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_11, s01ColN_2_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 + (((-1) * a4) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 3 + (((-1) * a4) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_9, s01ColN_3_12, s01ColN_3_14]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 + (((-1) * a4) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_14]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 4 + (((-1) * a4) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (g1 : K) * (U 3 - (U 14 * (0))) =
        (g1 : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + (1 : K) * ((((-1) * a4) : K) * U 7) + (((-1) * g1) : K) * ((1 : K) * U 4 + (((-1) * a4) : K) * U 13) + (((-1) * a4) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : (g1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 4 - (U 14 * (0)) = 0
    have hid : (g1 : K) * (U 4 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((1 : K) * U 2) + ((-1) : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + ((-1) : K) * ((((-1) * a4) : K) * U 7) + (g1 : K) * ((1 : K) * U 4 + (((-1) * a4) : K) * U 13) + (a4 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : (g1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 5 - (U 14 * (0)) = 0
    have hid : (a4 : K) * (U 5 - (U 14 * (0))) =
        (g1 : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + (1 : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5 + (((-1) * a4) : K) * U 7) + (((-1) * g1) : K) * ((1 : K) * U 4 + (((-1) * a4) : K) * U 13) + (((-1) * a4) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p4 U hU, p5 U hU, p11 U hU, p13 U hU] at hid
    have hz : (a4 : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 14 * (0)) = 0
    have hid : (a4 : K) * (U 6 - (U 14 * (0))) =
        (g1 : K) * ((1 : K) * U 2) + (1 : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + (1 : K) * ((((-1) * a4) : K) * U 7) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p4 U hU, p6 U hU] at hid
    have hz : (a4 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a4 : K) * (U 7 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * a4) : K) * U 7) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (a4 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a4 * g1) : K) * (U 11 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (g1 : K) * ((1 : K) * U 3 + (a4 : K) * U 11) + ((-1) : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + ((-1) : K) * ((((-1) * a4) : K) * U 7) + (g1 : K) * ((1 : K) * U 4 + (((-1) * a4) : K) * U 13) + (a4 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p3 U hU, p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a4 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a4 * g1) : K) * (U 12 - (U 14 * (0))) =
        (g1 : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + (1 : K) * ((((-1) * a4) : K) * U 7) + (((-1) * g1) : K) * ((1 : K) * U 3 + (((-1) * a4) : K) * U 12) + (((-1) * g1) : K) * ((1 : K) * U 4 + (((-1) * a4) : K) * U 13) + (((-1) * a4) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p4 U hU, p6 U hU, p8 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a4 * g1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a4 * g1) : K) * (U 13 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((1 : K) * U 2) + ((-1) : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + ((-1) : K) * ((((-1) * a4) : K) * U 7) + (a4 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p4 U hU, p6 U hU, p13 U hU] at hid
    have hz : ((a4 * g1) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b7_line (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 ((-1) * a4) a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b7_closure a4 g1 hn0 hn1 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/8; certificate codimension 1. -/
theorem s01US_Z32_b8_closure (a0 a3 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        (a3 : K) * U 0 + (c1 : K) * U 3 + (c1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (a3 : K) * U 0 + (c1 : K) * U 3 + (c1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_13]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (a3 : K))]) =
        (((-1) * a0) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_13]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * a0) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * a3) : K)), ((3 : Fin 26), (((a3 ^ 2) + ((-1) * a0 * a3)) : K)), ((8 : Fin 26), ((a0 * c1) : K)), ((14 : Fin 26), ((a3 * c1) : K)), ((15 : Fin 26), ((a3 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_8, s01ColN_1_14, s01ColN_1_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * a3) : K)), ((3 : Fin 26), (((a3 ^ 2) + ((-1) * a0 * a3)) : K)), ((8 : Fin 26), ((a0 * c1) : K)), ((14 : Fin 26), ((a3 * c1) : K)), ((15 : Fin 26), ((a3 * c1) : K))]) =
        ((a0 * a3) : K) * U 0 + ((a0 * c1) : K) * U 3 + (((-1) * a0 * a3 * c1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_8, s01ColN_0_14, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, ((a0 * a3) : K) * U 0 + ((a0 * c1) : K) * U 3 + (((-1) * a0 * a3 * c1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * a3) : K)), ((3 : Fin 26), (((a3 ^ 2) + ((-1) * a0 * a3)) : K)), ((8 : Fin 26), ((a0 * c1) : K)), ((14 : Fin 26), ((a3 * c1) : K)), ((15 : Fin 26), ((a3 * c1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), (((-1) * a3 * g1) : K)), ((14 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a0 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_14, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), (((-1) * a3 * g1) : K)), ((14 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a0 * c1) : K))]) =
        ((a0 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_14, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, ((a0 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * a3 * g1) : K)), ((14 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a0 * c1) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * a3 * g1) : K)), ((3 : Fin 26), ((g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a0 * c1 * g1) : K)), ((14 : Fin 26), ((a3 * c1 * g1) : K)), ((21 : Fin 26), ((a0 * a3 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_8, s01ColN_1_14, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * a3 * g1) : K)), ((3 : Fin 26), ((g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a0 * c1 * g1) : K)), ((14 : Fin 26), ((a3 * c1 * g1) : K)), ((21 : Fin 26), ((a0 * a3 * c1) : K))]) =
        ((a0 * a3 * g1) : K) * U 0 + ((a0 * c1 * g1) : K) * U 3 + ((a0 * a3 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_8, s01ColN_0_14, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, ((a0 * a3 * g1) : K) * U 0 + ((a0 * c1 * g1) : K) * U 3 + ((a0 * a3 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * a3 * g1) : K)), ((3 : Fin 26), ((g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a0 * c1 * g1) : K)), ((14 : Fin 26), ((a3 * c1 * g1) : K)), ((21 : Fin 26), ((a0 * a3 * c1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (((-1) * a3) : K)), ((2 : Fin 26), (((-1) * a3) : K)), ((14 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a3) : K)), ((2 : Fin 26), (((-1) * a3) : K)), ((14 : Fin 26), (c1 : K))]) =
        (((-1) * a3) : K) * U 0 + ((a0 * c1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (((-1) * a3) : K) * U 0 + ((a0 * c1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a3) : K)), ((2 : Fin 26), (((-1) * a3) : K)), ((14 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 3 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * a0) : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (a0 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 4 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 4 - (U 14 * (0))) =
        (a0 : K) * ((a3 : K) * U 0 + (c1 : K) * U 3 + (c1 : K) * U 4) + (c1 : K) * ((((-1) * a0) : K) * U 3) + (((-1) * a0 * a3) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p2 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * c1) : K) * (U 5 - (U 14 * (0))) =
        ((c1 * g1) : K) * ((((-1) * a0) : K) * U 3) + (1 : K) * (((a0 * a3 * g1) : K) * U 0 + ((a0 * c1 * g1) : K) * U 3 + ((a0 * a3 * c1) : K) * U 5) + (((-1) * a0 * a3 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p6 U hU, p11 U hU] at hid
    have hz : ((a0 * a3 * c1) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * (((a0 * c1) : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a0 * a3) : K) * (U 7 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((((-1) * a0) : K) * U 3) + (a0 : K) * ((((-1) * g1) : K) * U 3 + (a3 : K) * U 7) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p4 U hU] at hid
    have hz : ((a0 * a3) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * c1) : K) * (U 11 - (U 14 * (0))) =
        (((-1) * c1) : K) * ((((-1) * a0) : K) * U 3) + ((-1) : K) * (((a0 * a3) : K) * U 0 + ((a0 * c1) : K) * U 3 + (((-1) * a0 * a3 * c1) : K) * U 11) + ((a0 * a3) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p3 U hU, p11 U hU] at hid
    have hz : ((a0 * a3 * c1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 0 + ((a0 * c1) : K) * U 12) + (((-1) * a0) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 13 - (U 14 * (0))) =
        (a3 : K) * ((1 : K) * U 0) + (1 : K) * ((((-1) * a3) : K) * U 0 + ((a0 * c1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU, p12 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b8_line (a0 a3 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a3 ≠ 0) (hn2 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b8_closure a0 a3 c1 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/9; certificate codimension 1. -/
theorem s01US_Z32_b9_closure (a3 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        (a3 : K) * U 0 + (c1 : K) * U 3 + (c1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (a3 : K) * U 0 + (c1 : K) * U 3 + (c1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), ((-1) : K)), ((13 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_13]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), ((-1) : K)), ((13 : Fin 26), (1 : K))]) =
        ((-1) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_13]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, ((-1) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), ((-1) : K)), ((13 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_8, s01ColN_1_14, s01ColN_1_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a3 : K) * U 0 + (c1 : K) * U 3 + (((-1) * a3 * c1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_8, s01ColN_0_14, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (a3 : K) * U 0 + (c1 : K) * U 3 + (((-1) * a3 * c1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), (((-1) * a3 * g1) : K)), ((14 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a3 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_14, s01ColN_1_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), (((-1) * a3 * g1) : K)), ((14 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a3 * c1) : K))]) =
        ((a3 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_14, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, ((a3 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * a3 * g1) : K)), ((14 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a3 * c1) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a3 * g1) : K)), ((3 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((14 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a3 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_8, s01ColN_1_14, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a3 * g1) : K)), ((3 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((14 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a3 * c1) : K))]) =
        ((a3 * g1) : K) * U 0 + ((c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_8, s01ColN_0_14, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, ((a3 * g1) : K) * U 0 + ((c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a3 * g1) : K)), ((3 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((14 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a3 * c1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a3 : K)), ((2 : Fin 26), (a3 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a3 : K)), ((2 : Fin 26), (a3 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a3 : K) * U 0 + ((a3 * c1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (a3 : K) * U 0 + ((a3 * c1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a3 : K)), ((2 : Fin 26), (a3 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (((-1) * a3) : K)), ((2 : Fin 26), (((-1) * a3) : K)), ((14 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_14]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a3) : K)), ((2 : Fin 26), (((-1) * a3) : K)), ((14 : Fin 26), (c1 : K))]) =
        (((-1) * a3) : K) * U 0 + ((a3 * c1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_14]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (((-1) * a3) : K) * U 0 + ((a3 * c1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a3) : K)), ((2 : Fin 26), (((-1) * a3) : K)), ((14 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        ((-1) : K) * (((-1) : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (c1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((a3 : K) * U 0 + (c1 : K) * U 3 + (c1 : K) * U 4) + (c1 : K) * (((-1) : K) * U 3) + (((-1) * a3) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p2 U hU, p11 U hU] at hid
    have hz : (c1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 5 - (U 14 * (0))) =
        ((c1 * g1) : K) * (((-1) : K) * U 3) + (1 : K) * (((a3 * g1) : K) * U 0 + ((c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 5) + (((-1) * a3 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p6 U hU, p11 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * (((a3 * c1) : K) * U 6) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a3 : K) * (U 7 - (U 14 * (0))) =
        (((-1) * g1) : K) * (((-1) : K) * U 3) + (1 : K) * ((((-1) * g1) : K) * U 3 + (a3 : K) * U 7) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p4 U hU] at hid
    have hz : (a3 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 11 - (U 14 * (0))) =
        (((-1) * c1) : K) * (((-1) : K) * U 3) + ((-1) : K) * ((a3 : K) * U 0 + (c1 : K) * U 3 + (((-1) * a3 * c1) : K) * U 11) + (a3 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p3 U hU, p11 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((a3 : K) * U 0 + ((a3 * c1) : K) * U 12) + (((-1) * a3) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU, p11 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 13 - (U 14 * (0))) =
        (a3 : K) * ((1 : K) * U 0) + (1 : K) * ((((-1) * a3) : K) * U 0 + ((a3 * c1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU, p12 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b9_line (a3 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b9_closure a3 c1 g1 hn0 hn1 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/10; certificate codimension 1. -/
theorem s01US_Z32_b10_closure (a0 a3 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_13]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (a3 : K))]) =
        (((-1) * a0) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_13]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * a0) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p3 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), ((a0 * g1) : K)), ((14 : Fin 26), (((-1) * a0 * g1) : K)), ((15 : Fin 26), (((-1) * a3 * g1) : K)), ((20 : Fin 26), (((a0 ^ 2) + ((-1) * a0 * a3)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9, s01ColN_1_14, s01ColN_1_15, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), ((a0 * g1) : K)), ((14 : Fin 26), (((-1) * a0 * g1) : K)), ((15 : Fin 26), (((-1) * a3 * g1) : K)), ((20 : Fin 26), (((a0 ^ 2) + ((-1) * a0 * a3)) : K))]) =
        ((a0 * g1) : K) * U 4 + (((a0 ^ 2) + ((-1) * a0 * a3)) : K) * U 6 + ((a0 * a3 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_14, s01ColN_0_15, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p4 : ∀ U ∈ W, ((a0 * g1) : K) * U 4 + (((a0 ^ 2) + ((-1) * a0 * a3)) : K) * U 6 + ((a0 * a3 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), ((a0 * g1) : K)), ((14 : Fin 26), (((-1) * a0 * g1) : K)), ((15 : Fin 26), (((-1) * a3 * g1) : K)), ((20 : Fin 26), (((a0 ^ 2) + ((-1) * a0 * a3)) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (((-1) * g1 * (a0 ^ 2)) : K)), ((14 : Fin 26), ((a0 * a3 * g1) : K)), ((15 : Fin 26), ((g1 * (a3 ^ 2)) : K)), ((21 : Fin 26), (((a3 * (a0 ^ 2)) + ((-1) * a0 * (a3 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9, s01ColN_1_14, s01ColN_1_15, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (((-1) * g1 * (a0 ^ 2)) : K)), ((14 : Fin 26), ((a0 * a3 * g1) : K)), ((15 : Fin 26), ((g1 * (a3 ^ 2)) : K)), ((21 : Fin 26), (((a3 * (a0 ^ 2)) + ((-1) * a0 * (a3 ^ 2))) : K))]) =
        (((-1) * g1 * (a0 ^ 2)) : K) * U 4 + (((a3 * (a0 ^ 2)) + ((-1) * a0 * (a3 ^ 2))) : K) * U 5 + (((-1) * a0 * g1 * (a3 ^ 2)) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_14, s01ColN_0_15, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * g1 * (a0 ^ 2)) : K) * U 4 + (((a3 * (a0 ^ 2)) + ((-1) * a0 * (a3 ^ 2))) : K) * U 5 + (((-1) * a0 * g1 * (a3 ^ 2)) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (((-1) * g1 * (a0 ^ 2)) : K)), ((14 : Fin 26), ((a0 * a3 * g1) : K)), ((15 : Fin 26), ((g1 * (a3 ^ 2)) : K)), ((21 : Fin 26), (((a3 * (a0 ^ 2)) + ((-1) * a0 * (a3 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (((-1) * a0 * g1) : K)), ((14 : Fin 26), ((a3 * g1) : K)), ((15 : Fin 26), ((a3 * g1) : K)), ((25 : Fin 26), ((((-1) * (a3 ^ 2)) + (a0 * a3)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9, s01ColN_1_14, s01ColN_1_15, s01ColN_1_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (((-1) * a0 * g1) : K)), ((14 : Fin 26), ((a3 * g1) : K)), ((15 : Fin 26), ((a3 * g1) : K)), ((25 : Fin 26), ((((-1) * (a3 ^ 2)) + (a0 * a3)) : K))]) =
        (((-1) * a0 * g1) : K) * U 4 + (((-1) * a0 * a3 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_14, s01ColN_0_15, s01ColN_0_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p6 : ∀ U ∈ W, (((-1) * a0 * g1) : K) * U 4 + (((-1) * a0 * a3 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (((-1) * a0 * g1) : K)), ((14 : Fin 26), ((a3 * g1) : K)), ((15 : Fin 26), ((a3 * g1) : K)), ((25 : Fin 26), ((((-1) * (a3 ^ 2)) + (a0 * a3)) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((9 : Fin 26), (((-1) * a0) : K)), ((12 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (((-1) * a0) : K)), ((12 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a3 : K))]) =
        (((-1) * a0) : K) * U 4 + ((a0 * a3) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_15]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p8 : ∀ U ∈ W, (((-1) * a0) : K) * U 4 + ((a0 * a3) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((9 : Fin 26), (((-1) * a0) : K)), ((12 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_9, s01ColN_3_12, s01ColN_3_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 + (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 4 + (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 3 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * a0) : K) * U 3) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (a0 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 4 - (U 14 * (0)) = 0
    have hid : ((g1 * (a0 + ((-1) * a3))) : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * (((a0 * g1) : K) * U 4 + (((a0 ^ 2) + ((-1) * a0 * a3)) : K) * U 6 + ((a0 * a3 * g1) : K) * U 11) + (1 : K) * ((((-1) * a0 * g1) : K) * U 4 + (((-1) * a0 * a3 * g1) : K) * U 11) + (((a0 * g1) + ((-1) * a3 * g1)) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + ((((-1) * (a0 ^ 2)) + (a0 * a3)) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((g1 * (a0 + ((-1) * a3))) : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn3 hn1)
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * (a0 + ((-1) * a3))) : K) * (U 5 - (U 14 * (0))) =
        (a0 : K) * (((a0 * g1) : K) * U 4 + (((a0 ^ 2) + ((-1) * a0 * a3)) : K) * U 6 + ((a0 * a3 * g1) : K) * U 11) + (1 : K) * ((((-1) * g1 * (a0 ^ 2)) : K) * U 4 + (((a3 * (a0 ^ 2)) + ((-1) * a0 * (a3 ^ 2))) : K) * U 5 + (((-1) * a0 * g1 * (a3 ^ 2)) : K) * U 11) + ((a0 + ((-1) * a3)) : K) * ((((-1) * a0 * g1) : K) * U 4 + (((-1) * a0 * a3 * g1) : K) * U 11) + (((g1 * (a0 ^ 2)) + ((-1) * a0 * a3 * g1)) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + ((((-1) * (a0 ^ 3)) + (a3 * (a0 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU, p5 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * a3 * (a0 + ((-1) * a3))) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn2) hn1)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * (a0 + ((-1) * a3))) : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * (((a0 * g1) : K) * U 4 + (((a0 ^ 2) + ((-1) * a0 * a3)) : K) * U 6 + ((a0 * a3 * g1) : K) * U 11) + (1 : K) * ((((-1) * a0 * g1) : K) * U 4 + (((-1) * a0 * a3 * g1) : K) * U 11) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU, p6 U hU] at hid
    have hz : ((a0 * (a0 + ((-1) * a3))) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a0 * a3) : K) * (U 7 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((((-1) * a0) : K) * U 3) + (a0 : K) * ((((-1) * g1) : K) * U 3 + (a3 : K) * U 7) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU, p3 U hU] at hid
    have hz : ((a0 * a3) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * g1 * (a0 + ((-1) * a3))) : K) * (U 11 - (U 14 * (0))) =
        (((-1) * a0) : K) * (((a0 * g1) : K) * U 4 + (((a0 ^ 2) + ((-1) * a0 * a3)) : K) * U 6 + ((a0 * a3 * g1) : K) * U 11) + ((a3 + ((-2) * a0)) : K) * ((((-1) * a0 * g1) : K) * U 4 + (((-1) * a0 * a3 * g1) : K) * U 11) + ((((-1) * g1 * (a0 ^ 2)) + (a0 * a3 * g1)) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + (((a0 ^ 3) + ((-1) * a3 * (a0 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * a3 * g1 * (a0 + ((-1) * a3))) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn2) hn3) hn1)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * a3 * g1 * (a0 + ((-1) * a3))) : K) * (U 12 - (U 14 * (0))) =
        (a0 : K) * (((a0 * g1) : K) * U 4 + (((a0 ^ 2) + ((-1) * a0 * a3)) : K) * U 6 + ((a0 * a3 * g1) : K) * U 11) + (a0 : K) * ((((-1) * a0 * g1) : K) * U 4 + (((-1) * a0 * a3 * g1) : K) * U 11) + (((a0 * g1) + ((-1) * a3 * g1)) : K) * ((((-1) * a0) : K) * U 4 + ((a0 * a3) : K) * U 12) + (((g1 * (a0 ^ 2)) + ((-1) * a0 * a3 * g1)) : K) * ((1 : K) * U 4 + (a0 : K) * U 13) + ((((-1) * (a0 ^ 3)) + (a3 * (a0 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU, p6 U hU, p8 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a0 * a3 * g1 * (a0 + ((-1) * a3))) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn2) hn3) hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a0 * g1 * (a0 + ((-1) * a3))) : K) * (U 13 - (U 14 * (0))) =
        ((-1) : K) * (((a0 * g1) : K) * U 4 + (((a0 ^ 2) + ((-1) * a0 * a3)) : K) * U 6 + ((a0 * a3 * g1) : K) * U 11) + ((-1) : K) * ((((-1) * a0 * g1) : K) * U 4 + (((-1) * a0 * a3 * g1) : K) * U 11) + (((a0 ^ 2) + ((-1) * a0 * a3)) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU, p6 U hU, p13 U hU] at hid
    have hz : ((a0 * g1 * (a0 + ((-1) * a3))) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn3) hn1)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b10_line (a0 a3 g1 : K) (hn0 : a0 ≠ 0) (hn1 : (a0 + ((-1) * a3)) ≠ 0) (hn2 : a3 ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b10_closure a0 a3 g1 hn0 hn1 hn2 hn3 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/11; certificate codimension 1. -/
theorem s01US_Z32_b11_closure (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), ((-1) : K)), ((13 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_13]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), ((-1) : K)), ((13 : Fin 26), (1 : K))]) =
        ((-1) : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_13]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, ((-1) : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), ((-1) : K)), ((13 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), ((-1) : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9, s01ColN_1_14, s01ColN_1_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), ((-1) : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))]) =
        ((-1) : K) * U 4 + (((-1) * a3) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_14, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, ((-1) : K) * U 4 + (((-1) * a3) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), ((-1) : K)), ((14 : Fin 26), (1 : K)), ((15 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a3 : K)), ((21 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9, s01ColN_1_20, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a3 : K)), ((21 : Fin 26), (a3 : K))]) =
        (((-1) * g1) : K) * U 4 + (a3 : K) * U 5 + (a3 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_20, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * g1) : K) * U 4 + (a3 : K) * U 5 + (a3 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a3 : K)), ((21 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a3 : K)), ((25 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_14, s01ColN_1_20, s01ColN_1_25]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a3 : K)), ((25 : Fin 26), (a3 : K))]) =
        (a3 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14, s01ColN_0_20, s01ColN_0_25]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (a3 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a3 : K)), ((25 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((9 : Fin 26), ((-1) : K)), ((12 : Fin 26), ((-1) : K)), ((15 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_9, s01ColN_2_12, s01ColN_2_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), ((-1) : K)), ((12 : Fin 26), ((-1) : K)), ((15 : Fin 26), (1 : K))]) =
        ((-1) : K) * U 4 + (a3 : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, ((-1) : K) * U 4 + (a3 : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((9 : Fin 26), ((-1) : K)), ((12 : Fin 26), ((-1) : K)), ((15 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_9, s01ColN_3_12, s01ColN_3_14]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 + (a3 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_14]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 4 + (a3 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        ((-1) : K) * (((-1) : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (g1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((a3 : K) * U 6) + (g1 : K) * ((1 : K) * U 4 + (a3 : K) * U 13) + (((-1) * a3) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : (g1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 5 - (U 14 * (0)) = 0
    have hid : (a3 : K) * (U 5 - (U 14 * (0))) =
        (1 : K) * ((((-1) * g1) : K) * U 4 + (a3 : K) * U 5 + (a3 : K) * U 6) + (g1 : K) * ((1 : K) * U 4 + (a3 : K) * U 13) + (((-1) * a3) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU, p11 U hU, p13 U hU] at hid
    have hz : (a3 : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 14 * (0)) = 0
    have hid : (a3 : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * ((a3 : K) * U 6) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (a3 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a3 : K) * (U 7 - (U 14 * (0))) =
        (((-1) * g1) : K) * (((-1) : K) * U 3) + (1 : K) * ((((-1) * g1) : K) * U 3 + (a3 : K) * U 7) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p4 U hU] at hid
    have hz : (a3 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a3 * g1) : K) * (U 11 - (U 14 * (0))) =
        (((-1) * g1) : K) * (((-1) : K) * U 4 + (((-1) * a3) : K) * U 11) + ((-1) : K) * ((a3 : K) * U 6) + (((-1) * g1) : K) * ((1 : K) * U 4 + (a3 : K) * U 13) + (a3 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p6 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a3 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a3 * g1) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((a3 : K) * U 6) + (g1 : K) * (((-1) : K) * U 4 + (a3 : K) * U 12) + (g1 : K) * ((1 : K) * U 4 + (a3 : K) * U 13) + (((-1) * a3) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU, p8 U hU, p11 U hU, p13 U hU] at hid
    have hz : ((a3 * g1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : ((a3 * g1) : K) * (U 13 - (U 14 * (0))) =
        ((-1) : K) * ((a3 : K) * U 6) + (a3 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU, p13 U hU] at hid
    have hz : ((a3 * g1) : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b11_line (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a3 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b11_closure a3 g1 hn0 hn1 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/12; certificate codimension 1. -/
theorem s01US_Z32_b12_closure (a0 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) =
        (a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p0 : ∀ U ∈ W, (a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), ((a4 ^ 2) : K)), ((7 : Fin 26), (((-1) * a0 * c1) : K)), ((13 : Fin 26), ((a4 * c1) : K)), ((14 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_7, s01ColN_1_13, s01ColN_1_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), ((a4 ^ 2) : K)), ((7 : Fin 26), (((-1) * a0 * c1) : K)), ((13 : Fin 26), ((a4 * c1) : K)), ((14 : Fin 26), ((a4 * c1) : K))]) =
        (((-1) * a0 * c1) : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_7, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * a0 * c1) : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), ((a4 ^ 2) : K)), ((7 : Fin 26), (((-1) * a0 * c1) : K)), ((13 : Fin 26), ((a4 * c1) : K)), ((14 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), (((-1) * a0 * a4) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_7, s01ColN_1_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), (((-1) * a0 * a4) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) =
        ((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + (((-1) * a0 * a4 * c1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_7, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, ((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + (((-1) * a0 * a4 * c1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * a4) : K)), ((3 : Fin 26), (((-1) * a0 * a4) : K)), ((7 : Fin 26), ((a0 * c1) : K)), ((15 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), (((-1) * a4 * g1) : K)), ((13 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a0 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), (((-1) * a4 * g1) : K)), ((13 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a0 * c1) : K))]) =
        ((a0 * c1) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, ((a0 * c1) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * a4 * g1) : K)), ((13 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a0 * c1) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((-1) * a0 * c1 * g1) : K)), ((13 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a0 * a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_7, s01ColN_1_13, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((-1) * a0 * c1 * g1) : K)), ((13 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a0 * a4 * c1) : K))]) =
        (((-1) * a0 * c1 * g1) : K) * U 2 + ((a0 * a4 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_7, s01ColN_0_13, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * a0 * c1 * g1) : K) * U 2 + ((a0 * a4 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((-1) * a0 * c1 * g1) : K)), ((13 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a0 * a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
        (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 2 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * a0 * c1) : K) * U 2) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 3 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 3 - (U 14 * (0))) =
        (a0 : K) * ((a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3) + (1 : K) * ((((-1) * a0 * c1) : K) * U 2) + (((-1) * a0 * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p2 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * c1) : K) * (U 5 - (U 14 * (0))) =
        (g1 : K) * ((((-1) * a0 * c1) : K) * U 2) + (a0 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5) + (((-1) * a0 * a4 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p6 U hU, p11 U hU] at hid
    have hz : ((a0 * a4 * c1) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * c1) : K) * (U 6 - (U 14 * (0))) =
        (((-1) * g1) : K) * ((((-1) * a0 * c1) : K) * U 2) + (1 : K) * ((((-1) * a0 * c1 * g1) : K) * U 2 + ((a0 * a4 * c1) : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p5 U hU] at hid
    have hz : ((a0 * a4 * c1) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * (((a0 * c1) : K) * U 7) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * a4 * c1) : K) * (U 11 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * a0 * c1) : K) * U 2) + ((-1) : K) * (((a0 * a4) : K) * U 0 + ((a0 * c1) : K) * U 2 + (((-1) * a0 * a4 * c1) : K) * U 11) + ((a0 * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p3 U hU, p11 U hU] at hid
    have hz : ((a0 * a4 * c1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 0 + ((a0 * c1) : K) * U 12) + (((-1) * a0) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (a0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b12_line (a0 a4 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b12_closure a0 a4 c1 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/13; certificate codimension 1. -/
theorem s01US_Z32_b13_closure (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 3 * (![0, 0, 0, 1, 0, (g1 * (1 / a4)), 0, 0, 0, 0, 0, ((-1) * (1 / a4)), (1 / a4), 0, ((-1) * (1 / a0))] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * (a0 ^ 2)) : K)), ((8 : Fin 26), (((-1) * a0 * a4) : K)), ((13 : Fin 26), ((a0 * a4) : K)), ((14 : Fin 26), ((a0 * a4) : K)), ((15 : Fin 26), ((a4 ^ 2) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_13, s01ColN_1_14, s01ColN_1_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * (a0 ^ 2)) : K)), ((8 : Fin 26), (((-1) * a0 * a4) : K)), ((13 : Fin 26), ((a0 * a4) : K)), ((14 : Fin 26), ((a0 * a4) : K)), ((15 : Fin 26), ((a4 ^ 2) : K))]) =
        (((-1) * (a0 ^ 2)) : K) * U 2 + (((-1) * a0 * a4) : K) * U 3 + (((-1) * a0 * (a4 ^ 2)) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_13, s01ColN_0_14, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * (a0 ^ 2)) : K) * U 2 + (((-1) * a0 * a4) : K) * U 3 + (((-1) * a0 * (a4 ^ 2)) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * (a0 ^ 2)) : K)), ((8 : Fin 26), (((-1) * a0 * a4) : K)), ((13 : Fin 26), ((a0 * a4) : K)), ((14 : Fin 26), ((a0 * a4) : K)), ((15 : Fin 26), ((a4 ^ 2) : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * a0 * g1) : K)), ((14 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), ((a0 * a4) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_14, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * a0 * g1) : K)), ((14 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), ((a0 * a4) : K))]) =
        (((-1) * a0 * g1) : K) * U 2 + ((a0 * a4) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_14, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, (((-1) * a0 * g1) : K) * U 2 + ((a0 * a4) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * a0 * g1) : K)), ((14 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), ((a0 * a4) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_14, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), (((-1) * a4 * g1) : K)), ((14 : Fin 26), (((-1) * a4 * g1) : K)), ((25 : Fin 26), ((a4 ^ 2) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_13, s01ColN_1_14, s01ColN_1_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), (((-1) * a4 * g1) : K)), ((14 : Fin 26), (((-1) * a4 * g1) : K)), ((25 : Fin 26), ((a4 ^ 2) : K))]) =
        ((a0 * g1) : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_13, s01ColN_0_14, s01ColN_0_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, ((a0 * g1) : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), (((-1) * a4 * g1) : K)), ((14 : Fin 26), (((-1) * a4 * g1) : K)), ((25 : Fin 26), ((a4 ^ 2) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((11 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_11, s01ColN_2_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((11 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a4 : K))]) =
        (((-1) * a0) : K) * U 3 + ((a0 * a4) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (((-1) * a0) : K) * U 3 + ((a0 * a4) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * a0) : K)), ((11 : Fin 26), (((-1) * a0) : K)), ((15 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
        (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 4 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_8, s01ColN_4_11, s01ColN_4_13]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 + (a0 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11, s01ColN_0_13]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 3 + (a0 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 3 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 3 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 3 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 3 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 3 * (0)) = 0
    have hid : ((a0 * g1) : K) * (U 2 - (U 3 * (0))) =
        (1 : K) * (((a0 * g1) : K) * U 2) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU] at hid
    have hz : ((a0 * g1) : K) * (U 2 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 3 - (U 3 * (1)) = 0
    ring
  · change U 4 - (U 3 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 3 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 3 * ((g1 * (1 / a4)))) = 0
    have hid : (a4 : K) * (U 5 - (U 3 * ((g1 * (1 / a4))))) =
        (1 : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (a4 : K) * (U 5 - (U 3 * ((g1 * (1 / a4))))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 6 - (U 3 * (0)) = 0
    have hid : (a0 : K) * (U 6 - (U 3 * (0))) =
        (1 : K) * ((a0 : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 6 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 3 * (0)) = 0
    have hid : ((a0 * a4) : K) * (U 7 - (U 3 * (0))) =
        (1 : K) * ((((-1) * a0 * g1) : K) * U 2 + ((a0 * a4) : K) * U 7) + (1 : K) * (((a0 * g1) : K) * U 2) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU, p6 U hU] at hid
    have hz : ((a0 * a4) : K) * (U 7 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 3 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 3 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 3 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 3 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 3 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 3 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 3 * (((-1) * (1 / a4)))) = 0
    have hid : ((a0 * g1 * (a4 ^ 2)) : K) * (U 11 - (U 3 * (((-1) * (1 / a4))))) =
        (((-1) * g1) : K) * ((((-1) * (a0 ^ 2)) : K) * U 2 + (((-1) * a0 * a4) : K) * U 3 + (((-1) * a0 * (a4 ^ 2)) : K) * U 11) + (((-1) * a0) : K) * (((a0 * g1) : K) * U 2) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p6 U hU] at hid
    have hz : ((a0 * g1 * (a4 ^ 2)) : K) * (U 11 - (U 3 * (((-1) * (1 / a4))))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn0 hn2) (pow_ne_zero 2 hn1)) using 1 <;> ring)
  · change U 12 - (U 3 * ((1 / a4))) = 0
    have hid : ((a0 * a4) : K) * (U 12 - (U 3 * ((1 / a4)))) =
        (1 : K) * ((((-1) * a0) : K) * U 3 + ((a0 * a4) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
    have hz : ((a0 * a4) : K) * (U 12 - (U 3 * ((1 / a4)))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 3 * (0)) = 0
    have hid : (a0 : K) * (U 13 - (U 3 * (0))) =
        (1 : K) * ((a0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (a0 : K) * (U 13 - (U 3 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 3 * (((-1) * (1 / a0)))) = 0
    have hid : (a0 : K) * (U 14 - (U 3 * (((-1) * (1 / a0))))) =
        (1 : K) * ((1 : K) * U 3 + (a0 : K) * U 14) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (a0 : K) * (U 14 - (U 3 * (((-1) * (1 / a0))))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b13_line (a0 a4 g1 : K) (hn0 : a0 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 1, 0, (g1 * (1 / a4)), 0, 0, 0, 0, 0, ((-1) * (1 / a4)), (1 / a4), 0, ((-1) * (1 / a0))] := by
  intro W hW U hU
  refine ⟨U 3, ?_⟩
  funext r
  have hr := s01US_Z32_b13_closure a0 a4 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 3 * (![0, 0, 0, 1, 0, (g1 * (1 / a4)), 0, 0, 0, 0, 0, ((-1) * (1 / a4)), (1 / a4), 0, ((-1) * (1 / a0))] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/14; certificate codimension 1. -/
theorem s01US_Z32_b14_closure (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (a0 : K)), ((3 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_13, s01ColN_1_14, s01ColN_1_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a0 : K)), ((3 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a0 : K) * U 0 + (((-1) * a0 * c1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_13, s01ColN_0_14, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (a0 : K) * U 0 + (((-1) * a0 * c1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (a0 : K)), ((3 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_14, s01ColN_1_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (a0 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), ((c1 * g1) : K)), ((14 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a0 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_13, s01ColN_1_14, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), ((c1 * g1) : K)), ((14 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a0 * c1) : K))]) =
        ((a0 * g1) : K) * U 0 + ((a0 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_13, s01ColN_0_14, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, ((a0 * g1) : K) * U 0 + ((a0 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), ((c1 * g1) : K)), ((14 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a0 * c1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_15]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_15]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (a0 : K) * U 0 + ((a0 * c1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
        (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p13 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 5 - (U 14 * (0))) =
        (1 : K) * (((a0 * g1) : K) * U 0 + ((a0 * c1) : K) * U 5) + (((-1) * a0 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 6 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 6) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (a0 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 11 - (U 14 * (0))) =
        ((-1) : K) * ((a0 : K) * U 0 + (((-1) * a0 * c1) : K) * U 11) + (a0 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 0 + ((a0 * c1) : K) * U 12) + (((-1) * a0) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU, p11 U hU] at hid
    have hz : ((a0 * c1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (a0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b14_line (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z32_b14_closure a0 c1 g1 hn0 hn1 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/15; certificate codimension 1. -/
theorem s01US_Z32_b15_closure (a0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 5 * (![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, ((-1) * (1 / g1)), (1 / g1), 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_14, s01ColN_1_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (a0 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((15 : Fin 26), (g1 : K)), ((21 : Fin 26), (((-1) * a0) : K)), ((25 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_15, s01ColN_1_21, s01ColN_1_25]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((15 : Fin 26), (g1 : K)), ((21 : Fin 26), (((-1) * a0) : K)), ((25 : Fin 26), (a0 : K))]) =
        (((-1) * a0) : K) * U 5 + (((-1) * a0 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_15, s01ColN_0_21, s01ColN_0_25]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (((-1) * a0) : K) * U 5 + (((-1) * a0 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((15 : Fin 26), (g1 : K)), ((21 : Fin 26), (((-1) * a0) : K)), ((25 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((15 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a0 : K)), ((24 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_15, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((15 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a0 : K)), ((24 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 5 + (((-1) * a0 * g1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_15, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (a0 : K) * U 5 + (((-1) * a0 * g1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((15 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a0 : K)), ((24 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
        (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 4 (sparseVec [((13 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_13]
    field_simp [hn0, hn1]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((13 : Fin 26), (1 : K))]) =
        (a0 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13]
    field_simp [hn0, hn1]
    <;> ring
  have p13 : ∀ U ∈ W, (a0 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((13 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 5 * (1)) = 0
    ring
  · change U 6 - (U 5 * (0)) = 0
    have hid : (a0 : K) * (U 6 - (U 5 * (0))) =
        (1 : K) * ((a0 : K) * U 6) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (a0 : K) * (U 6 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 5 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 5 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 5 * (((-1) * (1 / g1)))) = 0
    have hid : ((a0 * g1) : K) * (U 11 - (U 5 * (((-1) * (1 / g1))))) =
        ((-1) : K) * ((((-1) * a0) : K) * U 5 + (((-1) * a0 * g1) : K) * U 11) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU] at hid
    have hz : ((a0 * g1) : K) * (U 11 - (U 5 * (((-1) * (1 / g1))))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 12 - (U 5 * ((1 / g1))) = 0
    have hid : ((a0 * g1) : K) * (U 12 - (U 5 * ((1 / g1)))) =
        ((-1) : K) * ((a0 : K) * U 5 + (((-1) * a0 * g1) : K) * U 12) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : ((a0 * g1) : K) * (U 12 - (U 5 * ((1 / g1)))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 5 * (0)) = 0
    have hid : (a0 : K) * (U 13 - (U 5 * (0))) =
        (1 : K) * ((a0 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (a0 : K) * (U 13 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 5 * (0)) = 0
    have hid : (a0 : K) * (U 14 - (U 5 * (0))) =
        (1 : K) * ((a0 : K) * U 14) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (a0 : K) * (U 14 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z32_b15_line (a0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, ((-1) * (1 / g1)), (1 / g1), 0, 0] := by
  intro W hW U hU
  refine ⟨U 5, ?_⟩
  funext r
  have hr := s01US_Z32_b15_closure a0 g1 hn0 hn1 W hW U hU r
  change U r = U 5 * (![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, ((-1) * (1 / g1)), (1 / g1), 0, 0] r)
  exact sub_eq_zero.mp hr

/-- Chart Z32/16; certificate codimension 2. -/
theorem s01US_Z32_b16_closure (a3 a4 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : a4 ≠ 0) (hn2 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a3 + a4) : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a3 + a4) : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        ((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p0 : ∀ U ∈ W, ((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a3 + a4) : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-1) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a3 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-1) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a3 * c1) : K))]) =
        (((-1) * a4 * g1) : K) * U 0 + (((-1) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (((-1) * a4 * g1) : K) * U 0 + (((-1) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-1) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((19 : Fin 26), ((a3 * c1) : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K)), ((8 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a3 * a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K)), ((8 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a3 * a4 * c1) : K))]) =
        ((g1 * (a4 ^ 2)) : K) * U 0 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * U 2 + ((a4 * c1 * g1) : K) * U 3 + ((a3 * a4 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, ((g1 * (a4 ^ 2)) : K) * U 0 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * U 2 + ((a4 * c1 * g1) : K) * U 3 + ((a3 * a4 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((g1 * (a4 ^ 2)) : K)), ((7 : Fin 26), (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K)), ((8 : Fin 26), ((a4 * c1 * g1) : K)), ((20 : Fin 26), ((a3 * a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a4 : K)), ((2 : Fin 26), (a4 : K)), ((8 : Fin 26), (c1 : K)), ((11 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_11]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a4 : K)), ((2 : Fin 26), (a4 : K)), ((8 : Fin 26), (c1 : K)), ((11 : Fin 26), (c1 : K))]) =
        (a4 : K) * U 0 + (c1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_8, s01ColN_0_11]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (a4 : K) * U 0 + (c1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a4 : K)), ((2 : Fin 26), (a4 : K)), ((8 : Fin 26), (c1 : K)), ((11 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a3 : K)), ((2 : Fin 26), (a3 : K)), ((9 : Fin 26), (c1 : K)), ((12 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_9, s01ColN_2_12]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a3 : K)), ((2 : Fin 26), (a3 : K)), ((9 : Fin 26), (c1 : K)), ((12 : Fin 26), (c1 : K))]) =
        (a3 : K) * U 0 + (c1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_9, s01ColN_0_12]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, (a3 : K) * U 0 + (c1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a3 : K)), ((2 : Fin 26), (a3 : K)), ((9 : Fin 26), (c1 : K)), ((12 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((9 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_7, s01ColN_3_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((9 : Fin 26), ((a4 * c1) : K))]) =
        ((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + ((a4 * c1) : K) * U 4 + ((a3 * a4 * c1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, ((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + ((a4 * c1) : K) * U 4 + ((a3 * a4 * c1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), ((a3 * a4) : K)), ((7 : Fin 26), ((a3 * c1) : K)), ((9 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 4 (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_1, s01ColN_4_7, s01ColN_4_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) =
        (a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + ((a3 * c1) : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + ((a3 * c1) : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + ((-1) : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + ((-1) : K) * ((a3 : K) * U 0 + (c1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p5 U hU, p6 U hU] at hid
    have hz : (c1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · change U 3 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (((-1) * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU, p9 U hU] at hid
    have hz : (c1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · change U 4 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((a3 : K) * U 0 + (c1 : K) * U 4) + (((-1) * a3) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU, p9 U hU] at hid
    have hz : (c1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · change U 5 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 5 - (U 11 * (0) + U 12 * (0))) =
        (((-1) * g1) : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + (1 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5) + (g1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (g1 : K) * ((a3 : K) * U 0 + (c1 : K) * U 4) + (((-1) * a4 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p3 U hU, p5 U hU, p6 U hU, p9 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 5 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · change U 6 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * a4 * c1) : K) * (U 6 - (U 11 * (0) + U 12 * (0))) =
        (((a3 * g1) + ((-1) * a4 * g1)) : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + (1 : K) * (((g1 * (a4 ^ 2)) : K) * U 0 + (((a4 * c1 * g1) + ((-1) * a3 * c1 * g1)) : K) * U 2 + ((a4 * c1 * g1) : K) * U 3 + ((a3 * a4 * c1) : K) * U 6) + (((-1) * a3 * g1) : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (((a4 * g1) + ((-1) * a3 * g1)) : K) * ((a3 : K) * U 0 + (c1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p2 U hU, p5 U hU, p6 U hU] at hid
    have hz : ((a3 * a4 * c1) : K) * (U 6 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 7 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 7 - (U 11 * (0) + U 12 * (0))) =
        (g1 : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + (1 : K) * ((((-1) * a4 * g1) : K) * U 0 + (((-1) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 7) + (((-1) * g1) : K) * ((a3 : K) * U 0 + (c1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p1 U hU, p6 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 7 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 8 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * a4 * c1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) =
        (((-1) * a3) : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + (a3 : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + ((a3 + ((-1) * a4)) : K) * ((a3 : K) * U 0 + (c1 : K) * U 4) + (1 : K) * (((a3 * a4) : K) * U 0 + ((a3 * c1) : K) * U 2 + ((a4 * c1) : K) * U 4 + ((a3 * a4 * c1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p5 U hU, p6 U hU, p10 U hU] at hid
    have hz : ((a3 * a4 * c1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 14 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * (((a3 + a4) : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (c1 : K) * U 4) + (1 : K) * ((a3 : K) * U 0 + (c1 : K) * U 4) + (1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + ((a3 * c1) : K) * U 14) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p6 U hU, p12 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)

/-- Chart Z32/17; certificate codimension 2. -/
theorem s01US_Z32_b17_closure (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((19 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((19 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((19 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-2) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8, s01ColN_1_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-2) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a4 * c1) : K))]) =
        (((-1) * a4 * g1) : K) * U 0 + (((-2) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * a4 * g1) : K) * U 0 + (((-2) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4 * g1) : K)), ((7 : Fin 26), (((-2) * c1 * g1) : K)), ((8 : Fin 26), (((-1) * c1 * g1) : K)), ((20 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a4 : K)), ((2 : Fin 26), (a4 : K)), ((8 : Fin 26), (c1 : K)), ((11 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_11]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a4 : K)), ((2 : Fin 26), (a4 : K)), ((8 : Fin 26), (c1 : K)), ((11 : Fin 26), (c1 : K))]) =
        (a4 : K) * U 0 + (c1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_8, s01ColN_0_11]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (a4 : K) * U 0 + (c1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a4 : K)), ((2 : Fin 26), (a4 : K)), ((8 : Fin 26), (c1 : K)), ((11 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((2 : Fin 26), (((-1) * a4) : K)), ((9 : Fin 26), (c1 : K)), ((12 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_9, s01ColN_2_12]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((2 : Fin 26), (((-1) * a4) : K)), ((9 : Fin 26), (c1 : K)), ((12 : Fin 26), (c1 : K))]) =
        (((-1) * a4) : K) * U 0 + (c1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_9, s01ColN_0_12]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (((-1) * a4) : K) * U 0 + (c1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((2 : Fin 26), (((-1) * a4) : K)), ((9 : Fin 26), (c1 : K)), ((12 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((9 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_7, s01ColN_3_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((9 : Fin 26), (c1 : K))]) =
        (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (c1 : K) * U 4 + (((-1) * a4 * c1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (c1 : K) * U 4 + (((-1) * a4 * c1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * a4) : K)), ((7 : Fin 26), (((-1) * c1) : K)), ((9 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 4 (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_1, s01ColN_4_7, s01ColN_4_8]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) =
        (a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (((-1) * a4 * c1) : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (((-1) * a4 * c1) : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) =
        (c1 : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + ((-1) : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + ((-1) : K) * ((((-1) * a4) : K) * U 0 + (c1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU, p5 U hU, p6 U hU] at hid
    have hz : (c1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 3 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (((-1) * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU, p9 U hU] at hid
    have hz : (c1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 4 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * a4) : K) * U 0 + (c1 : K) * U 4) + (a4 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU, p9 U hU] at hid
    have hz : (c1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 5 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 5 - (U 11 * (0) + U 12 * (0))) =
        (((-1) * c1 * g1) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5) + (g1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (g1 : K) * ((((-1) * a4) : K) * U 0 + (c1 : K) * U 4) + (((-1) * a4 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU, p3 U hU, p5 U hU, p6 U hU, p9 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 5 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 6 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 6 - (U 11 * (0) + U 12 * (0))) =
        ((2 * c1 * g1) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((((-1) * a4 * g1) : K) * U 0 + (((-2) * c1 * g1) : K) * U 2 + (((-1) * c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 6) + (((-1) * g1) : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (((-2) * g1) : K) * ((((-1) * a4) : K) * U 0 + (c1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU, p2 U hU, p5 U hU, p6 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 6 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 7 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 7 - (U 11 * (0) + U 12 * (0))) =
        (((-1) * c1 * g1) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((c1 * g1) : K) * U 3 + ((a4 * c1) : K) * U 7) + (g1 : K) * ((((-1) * a4) : K) * U 0 + (c1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU, p1 U hU, p6 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 7 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) =
        (((-1) * c1) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (2 : K) * ((((-1) * a4) : K) * U 0 + (c1 : K) * U 4) + ((-1) : K) * ((((-1) * a4) : K) * U 0 + (((-1) * c1) : K) * U 2 + (c1 : K) * U 4 + (((-1) * a4 * c1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU, p5 U hU, p6 U hU, p10 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 14 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) =
        (c1 : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + ((-1) : K) * ((((-1) * a4) : K) * U 0 + (c1 : K) * U 4) + ((-1) : K) * ((a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 + (((-1) * a4 * c1) : K) * U 14) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU, p6 U hU, p12 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Chart Z32/18; certificate codimension 2. -/
theorem s01US_Z32_b18_closure (a3 a4 g1 : K) (hn0 : a3 ≠ 0) (hn1 : (a3 + a4) ≠ 0) (hn2 : a4 ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * a3 * g1) : K)), ((8 : Fin 26), (((-1) * a3 * g1) : K)), ((9 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), (((a3 ^ 2) + (a3 * a4)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * a3 * g1) : K)), ((8 : Fin 26), (((-1) * a3 * g1) : K)), ((9 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), (((a3 ^ 2) + (a3 * a4)) : K))]) =
        (((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p1 : ∀ U ∈ W, (((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * a3 * g1) : K)), ((8 : Fin 26), (((-1) * a3 * g1) : K)), ((9 : Fin 26), ((a4 * g1) : K)), ((19 : Fin 26), (((a3 ^ 2) + (a3 * a4)) : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a3 * a4 * g1) : K)), ((9 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a3 * a4 * g1) : K)), ((9 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) =
        (((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * g1 * (a3 ^ 2)) : K)), ((8 : Fin 26), ((a3 * a4 * g1) : K)), ((9 : Fin 26), (((-1) * g1 * (a4 ^ 2)) : K)), ((20 : Fin 26), (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), (((-1) * a4 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((21 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), (((-1) * a4 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((21 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) =
        ((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p3 : ∀ U ∈ W, ((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), (((-1) * a4 * g1) : K)), ((9 : Fin 26), (((-1) * a4 * g1) : K)), ((21 : Fin 26), (((a4 ^ 2) + (a3 * a4)) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (((-1) * a3) : K)), ((9 : Fin 26), (a4 : K)), ((11 : Fin 26), (((-1) * a3) : K)), ((12 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_9, s01ColN_2_11, s01ColN_2_12]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * a3) : K)), ((9 : Fin 26), (a4 : K)), ((11 : Fin 26), (((-1) * a3) : K)), ((12 : Fin 26), (a4 : K))]) =
        (((-1) * a3) : K) * U 3 + (a4 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_9, s01ColN_0_11, s01ColN_0_12]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * a3) : K) * U 3 + (a4 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * a3) : K)), ((9 : Fin 26), (a4 : K)), ((11 : Fin 26), (((-1) * a3) : K)), ((12 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((11 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K)), ((24 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_11, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((11 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K)), ((24 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p8 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((11 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K)), ((24 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_9, s01ColN_3_12, s01ColN_3_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 4 (sparseVec [((19 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) ((-1) * a4) a3 a4 0 ((-1) * g1) g1) 0 (sparseVec [((19 : Fin 26), (1 : K))]) =
        (1 : K) * U 7 + (g1 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 7 + (g1 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((19 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * g1) : K) * (U 2 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * (((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5) + (g1 : K) * ((((-1) * a3) : K) * U 3 + (a4 : K) * U 4) + ((((-1) * a3) + ((-1) * a4)) : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p3 U hU, p5 U hU, p8 U hU] at hid
    have hz : ((a3 * g1) : K) * (U 2 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn3)
  · change U 3 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a3 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * a3) : K) * U 3 + (a4 : K) * U 4) + (a4 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p5 U hU, p9 U hU] at hid
    have hz : (a3 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 4 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * a4) : K) * (U 5 - (U 11 * (0) + U 12 * (0))) =
        (((-1) * g1) : K) * ((((-1) * a3) : K) * U 3 + (a4 : K) * U 4) + (a3 : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) + ((a4 * g1) : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p5 U hU, p8 U hU, p9 U hU] at hid
    have hz : ((a3 * a4) : K) * (U 5 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 6 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * a4 * (a3 + a4)) : K) * (U 6 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (a3 : K) * (((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5) + (((a3 * g1) + (a4 * g1)) : K) * ((((-1) * a3) : K) * U 3 + (a4 : K) * U 4) + ((((-1) * (a3 ^ 2)) + ((-1) * a3 * a4)) : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU, p3 U hU, p5 U hU, p8 U hU] at hid
    have hz : ((a3 * a4 * (a3 + a4)) : K) * (U 6 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn2) hn1)
  · change U 7 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * (a3 + a4)) : K) * (U 7 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7) + (1 : K) * (((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5) + ((((-1) * a3) + ((-1) * a4)) : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p3 U hU, p8 U hU] at hid
    have hz : ((a3 * (a3 + a4)) : K) * (U 7 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * g1 * (a3 ^ 2)) : K) * U 2 + ((a3 * a4 * g1) : K) * U 3 + (((-1) * g1 * (a4 ^ 2)) : K) * U 4 + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * U 6) + (((-1) * a3) : K) * (((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5) + ((((-1) * a3 * g1) + ((-1) * a4 * g1)) : K) * ((((-1) * a3) : K) * U 3 + (a4 : K) * U 4) + (((a3 ^ 2) + (a3 * a4)) : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) + (((a3 * (a4 ^ 2)) + (a4 * (a3 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU, p3 U hU, p5 U hU, p8 U hU, p11 U hU] at hid
    have hz : ((a3 * a4 * g1 * (a3 + a4)) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn2) hn3) hn1)
  · change U 14 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * g1 * (a3 + a4)) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * a3 * g1) : K) * U 2 + (((-1) * a3 * g1) : K) * U 3 + ((a4 * g1) : K) * U 4 + (((a3 ^ 2) + (a3 * a4)) : K) * U 7) + ((-1) : K) * (((a3 * g1) : K) * U 2 + (((-1) * a4 * g1) : K) * U 3 + (((-1) * a4 * g1) : K) * U 4 + (((a4 ^ 2) + (a3 * a4)) : K) * U 5) + ((a3 + a4) : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) + (((a3 ^ 2) + (a3 * a4)) : K) * ((1 : K) * U 7 + (g1 : K) * U 14) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU, p3 U hU, p8 U hU, p12 U hU] at hid
    have hz : ((a3 * g1 * (a3 + a4)) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn3) hn1)

/-- Chart Z32/19; certificate codimension 2. -/
theorem s01US_Z32_b19_closure (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K)), ((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_19, s01ColN_1_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_19, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (((-1) * a4) : K)), ((21 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_19, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (((-1) * a4) : K)), ((21 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 + (((-1) * a4) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_19, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 + (((-1) * a4) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (((-1) * a4) : K)), ((21 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_9, s01ColN_2_11, s01ColN_2_12]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 + (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_9, s01ColN_0_11, s01ColN_0_12]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (1 : K) * U 3 + (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K)), ((9 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((11 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K)), ((24 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_11, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((11 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K)), ((24 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((11 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K)), ((24 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_9, s01ColN_3_12, s01ColN_3_14]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_14]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 4 (sparseVec [((19 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 a4 ((-1) * a4) ((-1) * a4) a4 0 ((-1) * g1) g1) 0 (sparseVec [((19 : Fin 26), (1 : K))]) =
        (1 : K) * U 7 + (g1 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 7 + (g1 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((19 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + ((-1) : K) * ((1 : K) * U 3 + (1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p5 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 3 + (1 : K) * U 4) + ((-1) : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU, p9 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a4 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) =
        (g1 : K) * ((1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) + (((-1) * g1) : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU, p8 U hU, p9 U hU] at hid
    have hz : (a4 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a4 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) =
        (g1 : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + (1 : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5 + (((-1) * a4) : K) * U 7) + (((-1) * g1) : K) * ((1 : K) * U 3 + (1 : K) * U 4) + ((-1) : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p2 U hU, p3 U hU, p5 U hU, p8 U hU] at hid
    have hz : (a4 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a4 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5 + (((-1) * a4) : K) * U 7) + (1 : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p8 U hU] at hid
    have hz : (a4 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * g1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) =
        (((-1) * g1) : K) * ((1 : K) * U 2 + (1 : K) * U 3 + (1 : K) * U 4) + ((-1) : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + ((-1) : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5 + (((-1) * a4) : K) * U 7) + (g1 : K) * ((1 : K) * U 3 + (1 : K) * U 4) + (1 : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) + (a4 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU, p2 U hU, p3 U hU, p5 U hU, p8 U hU, p11 U hU] at hid
    have hz : ((a4 * g1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 14 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * g1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5 + (((-1) * a4) : K) * U 7) + ((-1) : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) + (a4 : K) * ((1 : K) * U 7 + (g1 : K) * U 14) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p8 U hU, p12 U hU] at hid
    have hz : ((a4 * g1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Chart Z32/20; certificate codimension 2. -/
theorem s01US_Z32_b20_closure (a3 c1 g1 : K) (hn0 : a3 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_8, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) =
        (a3 : K) * U 0 + (c1 : K) * U 3 + (c1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_8, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (a3 : K) * U 0 + (c1 : K) * U 3 + (c1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (a3 : K)), ((8 : Fin 26), (c1 : K)), ((9 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((20 : Fin 26), ((a3 * c1) : K)), ((21 : Fin 26), ((a3 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_8, s01ColN_1_20, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((20 : Fin 26), ((a3 * c1) : K)), ((21 : Fin 26), ((a3 * c1) : K))]) =
        ((a3 * g1) : K) * U 0 + ((c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 5 + ((a3 * c1) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_8, s01ColN_0_20, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, ((a3 * g1) : K) * U 0 + ((c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 5 + ((a3 * c1) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a3 * g1) : K)), ((8 : Fin 26), ((c1 * g1) : K)), ((20 : Fin 26), ((a3 * c1) : K)), ((21 : Fin 26), ((a3 * c1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_11]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) =
        (g1 : K) * U 0 + (c1 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (g1 : K) * U 0 + (c1 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 4 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 + (a3 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 3 + (a3 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((a3 : K) * U 0 + (c1 : K) * U 3 + (c1 : K) * U 4) + (((-1) * c1) : K) * ((1 : K) * U 3) + (((-1) * a3) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU, p5 U hU, p9 U hU] at hid
    have hz : (c1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 5 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5) + (((-1) * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU, p9 U hU] at hid
    have hz : (c1 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 6 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * c1) : K) * (U 6 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * (((a3 * g1) : K) * U 0 + ((c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 5 + ((a3 * c1) : K) * U 6) + (((-1) * c1 * g1) : K) * ((1 : K) * U 3) + (((-1) * a3) : K) * ((g1 : K) * U 0 + (c1 : K) * U 5) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU, p5 U hU, p8 U hU] at hid
    have hz : ((a3 * c1) : K) * (U 6 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 7 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a3 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * g1) : K) * U 3 + (a3 : K) * U 7) + (g1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU, p5 U hU] at hid
    have hz : (a3 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * c1 * g1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * (((a3 * g1) : K) * U 0 + ((c1 * g1) : K) * U 3 + ((a3 * c1) : K) * U 5 + ((a3 * c1) : K) * U 6) + ((c1 * g1) : K) * ((1 : K) * U 3) + (a3 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5) + ((a3 * c1) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU, p5 U hU, p8 U hU, p11 U hU] at hid
    have hz : ((a3 * c1 * g1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 14 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a3 : K) * (U 14 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((1 : K) * U 3) + (1 : K) * ((1 : K) * U 3 + (a3 : K) * U 14) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p12 U hU, p5 U hU] at hid
    have hz : (a3 : K) * (U 14 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Chart Z32/21; certificate codimension 2. -/
theorem s01US_Z32_b21_closure (a3 g1 : K) (hn0 : a3 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1, 2} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) =
        (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a3 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a3 : K)), ((21 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9, s01ColN_1_20, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a3 : K)), ((21 : Fin 26), (a3 : K))]) =
        (((-1) * g1) : K) * U 4 + (a3 : K) * U 5 + (a3 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_20, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (((-1) * g1) : K) * U 4 + (a3 : K) * U 5 + (a3 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a3 : K)), ((21 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_8, s01ColN_2_11]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 2 (sparseVec [((9 : Fin 26), (((-1) * g1) : K)), ((12 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a3 : K)), ((24 : Fin 26), (a3 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_9, s01ColN_2_12, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (((-1) * g1) : K)), ((12 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a3 : K)), ((24 : Fin 26), (a3 : K))]) =
        (((-1) * g1) : K) * U 4 + (a3 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (((-1) * g1) : K) * U 4 + (a3 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((9 : Fin 26), (((-1) * g1) : K)), ((12 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a3 : K)), ((24 : Fin 26), (a3 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_9, s01ColN_3_12, s01ColN_3_14]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9, s01ColN_0_12, s01ColN_0_14]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K)), ((12 : Fin 26), (1 : K)), ((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 4 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_8]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 ((-1) * a3) 0 a3 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 + (a3 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 3 + (a3 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a3 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * g1) : K) * U 4 + (a3 : K) * U 5) + (g1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU, p9 U hU] at hid
    have hz : (a3 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a3 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * g1) : K) * U 4 + (a3 : K) * U 5 + (a3 : K) * U 6) + ((-1) : K) * ((((-1) * g1) : K) * U 4 + (a3 : K) * U 5) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p8 U hU] at hid
    have hz : (a3 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a3 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * g1) : K) * U 3 + (a3 : K) * U 7) + (g1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p5 U hU] at hid
    have hz : (a3 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a3 * g1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 4 + (a3 : K) * U 5 + (a3 : K) * U 6) + (1 : K) * ((((-1) * g1) : K) * U 4 + (a3 : K) * U 5) + (a3 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p8 U hU, p11 U hU] at hid
    have hz : ((a3 * g1) : K) * (U 13 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 14 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a3 : K) * (U 14 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((1 : K) * U 3) + (1 : K) * ((1 : K) * U 3 + (a3 : K) * U 14) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p12 U hU, p5 U hU] at hid
    have hz : (a3 : K) * (U 14 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Chart Z32/22; certificate codimension 2. -/
theorem s01US_Z32_b22_closure (a4 c1 g1 : K) (hn0 : a4 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) =
        (a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p0 : ∀ U ∈ W, (a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (a4 : K)), ((7 : Fin 26), (c1 : K)), ((8 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_19, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_19, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_7, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) =
        ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_7, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, ((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a4 * g1) : K)), ((7 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a4 * c1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (a4 : K)), ((2 : Fin 26), (a4 : K)), ((8 : Fin 26), (c1 : K)), ((11 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_8, s01ColN_2_11]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (a4 : K)), ((2 : Fin 26), (a4 : K)), ((8 : Fin 26), (c1 : K)), ((11 : Fin 26), (c1 : K))]) =
        (a4 : K) * U 0 + (c1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_8, s01ColN_0_11]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (a4 : K) * U 0 + (c1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (a4 : K)), ((2 : Fin 26), (a4 : K)), ((8 : Fin 26), (c1 : K)), ((11 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (((-1) * g1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (((-1) * g1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 4 (sparseVec [((19 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((19 : Fin 26), (1 : K))]) =
        (1 : K) * U 7 + (g1 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 7 + (g1 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((19 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3) + ((-1) : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p5 U hU] at hid
    have hz : (c1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 3 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (((-1) * a4) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU, p8 U hU] at hid
    have hz : (c1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 4 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 5 - (U 11 * (0) + U 12 * (0))) =
        (((-1) * g1) : K) * ((a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3) + (1 : K) * (((a4 * g1) : K) * U 0 + ((c1 * g1) : K) * U 2 + ((a4 * c1) : K) * U 5) + (g1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (((-1) * a4 * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p3 U hU, p5 U hU, p8 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 5 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 6 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (1 : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU, p11 U hU] at hid
    have hz : (1 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 7 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * c1) : K) * (U 7 - (U 11 * (0) + U 12 * (0))) =
        (g1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3) + (c1 : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + (((-1) * g1) : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + (((-1) * a4 * c1) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * a4 * c1) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p2 U hU, p5 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a4 * c1) : K) * (U 7 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (g1 : K) * (U 13 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (g1 : K) * (U 13 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · change U 14 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * c1 * g1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) =
        (((-1) * g1) : K) * ((a4 : K) * U 0 + (c1 : K) * U 2 + (c1 : K) * U 3) + (((-1) * c1) : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + (g1 : K) * ((a4 : K) * U 0 + (c1 : K) * U 3) + ((a4 * c1) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + ((a4 * c1) : K) * ((((-1) * g1) : K) * U 13) + ((a4 * c1) : K) * ((1 : K) * U 7 + (g1 : K) * U 14) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU, p2 U hU, p5 U hU, p10 U hU, p11 U hU, p12 U hU] at hid
    have hz : ((a4 * c1 * g1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)

/-- Chart Z32/23; certificate codimension 2. -/
theorem s01US_Z32_b23_closure (a4 g1 : K) (hn0 : a4 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7, s01ColN_1_19, s01ColN_1_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_19, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, (((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a4 : K)), ((20 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K))]) =
        (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (((-1) * g1) : K) * U 3 + (a4 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a4 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((7 : Fin 26), (1 : K)), ((10 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_7, s01ColN_3_10]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K)), ((10 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7, s01ColN_0_10]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K)), ((10 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (((-1) * g1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (((-1) * g1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 4 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_8, s01ColN_4_11, s01ColN_4_13]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8, s01ColN_0_11, s01ColN_0_13]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K)), ((11 : Fin 26), (1 : K)), ((13 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 4 (sparseVec [((19 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 ((-1) * a4) 0 a4 0 ((-1) * g1) g1) 0 (sparseVec [((19 : Fin 26), (1 : K))]) =
        (1 : K) * U 7 + (g1 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 7 + (g1 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((19 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a4 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * g1) : K) * U 3 + (a4 : K) * U 5) + (g1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p11 U hU] at hid
    have hz : (a4 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (1 : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU, p10 U hU] at hid
    have hz : (1 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 7 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (a4 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + (g1 : K) * ((1 : K) * U 2) + (((-1) * a4) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * a4) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p7 U hU, p9 U hU, p10 U hU] at hid
    have hz : (a4 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (g1 : K) * (U 13 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (g1 : K) * (U 13 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 14 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((a4 * g1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 2 + (a4 : K) * U 6 + (a4 : K) * U 7) + (((-1) * g1) : K) * ((1 : K) * U 2) + (a4 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (a4 : K) * ((((-1) * g1) : K) * U 13) + (a4 : K) * ((1 : K) * U 7 + (g1 : K) * U 14) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU, p7 U hU, p9 U hU, p10 U hU, p12 U hU] at hid
    have hz : ((a4 * g1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Chart Z32/24; certificate codimension 2. -/
theorem s01US_Z32_b24_closure (c1 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (g1 : K)), ((19 : Fin 26), (c1 : K)), ((20 : Fin 26), (c1 : K)), ((21 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_19, s01ColN_1_20, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((19 : Fin 26), (c1 : K)), ((20 : Fin 26), (c1 : K)), ((21 : Fin 26), (c1 : K))]) =
        (g1 : K) * U 0 + (c1 : K) * U 5 + (c1 : K) * U 6 + (c1 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_19, s01ColN_0_20, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (g1 : K) * U 0 + (c1 : K) * U 5 + (c1 : K) * U 6 + (c1 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((19 : Fin 26), (c1 : K)), ((20 : Fin 26), (c1 : K)), ((21 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) =
        (g1 : K) * U 0 + (c1 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1]
    <;> ring
  have p7 : ∀ U ∈ W, (g1 : K) * U 0 + (c1 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3]
    field_simp [hn0, hn1]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (((-1) * g1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1]
    <;> ring
  have p11 : ∀ U ∈ W, (((-1) * g1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 4 (sparseVec [((19 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_19]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((19 : Fin 26), (1 : K))]) =
        (1 : K) * U 7 + (g1 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_19]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 7 + (g1 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((19 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5) + (((-1) * g1) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU, p8 U hU] at hid
    have hz : (c1 : K) * (U 5 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (1 : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU, p11 U hU] at hid
    have hz : (1 : K) * (U 6 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 7 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (c1 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (c1 : K) * U 6 + (c1 : K) * U 7) + ((-1) : K) * ((g1 : K) * U 0 + (c1 : K) * U 5) + (((-1) * c1) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * c1) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p7 U hU, p10 U hU, p11 U hU] at hid
    have hz : (c1 : K) * (U 7 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : (g1 : K) * (U 13 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (g1 : K) * (U 13 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 14 - (U 11 * (0) + U 12 * (0)) = 0
    have hid : ((c1 * g1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (c1 : K) * U 6 + (c1 : K) * U 7) + (1 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5) + (c1 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (c1 : K) * ((((-1) * g1) : K) * U 13) + (c1 : K) * ((1 : K) * U 7 + (g1 : K) * U 14) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p7 U hU, p10 U hU, p11 U hU, p12 U hU] at hid
    have hz : ((c1 * g1) : K) * (U 14 - (U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)

/-- Chart Z32/25; certificate codimension 3. -/
theorem s01US_Z32_b25_closure (g1 : K) (hn0 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 5 * (![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] r) + U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
        (1 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1]
    field_simp [hn0]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0]
    <;> ring
  have p3 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0]
    <;> ring
  have p4 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0]
    <;> ring
  have p5 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (((-1) * g1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0]
    <;> ring
  have p9 : ∀ U ∈ W, (((-1) * g1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 4 (sparseVec [((19 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_19]
    field_simp [hn0]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((19 : Fin 26), (1 : K))]) =
        (1 : K) * U 7 + (g1 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_19]
    field_simp [hn0]
    <;> ring
  have p10 : ∀ U ∈ W, (1 : K) * U 7 + (g1 : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((19 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 4 (sparseVec [((22 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_22]
    field_simp [hn0]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((22 : Fin 26), (1 : K))]) =
        (((-1) * g1) : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_22]
    field_simp [hn0]
    <;> ring
  have p11 : ∀ U ∈ W, (((-1) * g1) : K) * U 14 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 4 (by decide)
      (sparseVec [((22 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0]
      <;> ring
    rw [p3 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 5 * (1) + U 11 * (0) + U 12 * (0)) = 0
    ring
  · change U 6 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 6 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (1 : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0]
      <;> ring
    rw [p8 U hU, p9 U hU] at hid
    have hz : (1 : K) * (U 6 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 7 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 7 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 7 + (g1 : K) * U 14) + (1 : K) * ((((-1) * g1) : K) * U 14) := by
      field_simp [hn0]
      <;> ring
    rw [p10 U hU, p11 U hU] at hid
    have hz : (1 : K) * (U 7 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 8 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 5 * (0) + U 11 * (1) + U 12 * (0)) = 0
    ring
  · change U 12 - (U 5 * (0) + U 11 * (0) + U 12 * (1)) = 0
    ring
  · change U 13 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (g1 : K) * (U 13 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (g1 : K) * (U 13 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (g1 : K) * (U 14 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 14) := by
      field_simp [hn0]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (g1 : K) * (U 14 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
