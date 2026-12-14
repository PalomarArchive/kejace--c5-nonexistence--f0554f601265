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

/-- Chart Z11/0; certificate codimension 1. -/
theorem s01US_Z11_b0_closure (a0 c1 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : (c1 + c2) ≠ 0) (hn3 : ((c1 * g0) + (c1 * g1) + (c2 * g0)) ≠ 0) (hn4 : c2 ≠ 0) (hn5 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((a0 * c1 * c2) : K)), ((3 : Fin 26), ((((-1) * a0 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2)) : K)), ((4 : Fin 26), (((a0 * (c1 ^ 2)) + (a0 * c1 * c2)) : K)), ((13 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((14 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_13, s01ColN_1_14]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((a0 * c1 * c2) : K)), ((3 : Fin 26), ((((-1) * a0 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2)) : K)), ((4 : Fin 26), (((a0 * (c1 ^ 2)) + (a0 * c1 * c2)) : K)), ((13 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((14 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        ((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p3 : ∀ U ∈ W, ((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * c1 * c2) : K)), ((3 : Fin 26), ((((-1) * a0 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2)) : K)), ((4 : Fin 26), (((a0 * (c1 ^ 2)) + (a0 * c1 * c2)) : K)), ((13 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((14 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((a0 * c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * a0 * g1 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((a0 * g1 * (c1 ^ 2)) + (a0 * c1 * c2 * g1)) : K)), ((13 : Fin 26), (((g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2)) + (2 * c1 * g1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_13, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((a0 * c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * a0 * g1 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((a0 * g1 * (c1 ^ 2)) + (a0 * c1 * c2 * g1)) : K)), ((13 : Fin 26), (((g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2)) + (2 * c1 * g1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K))]) =
        ((a0 * c1 * c2 * g1) : K) * U 0 + (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K) * U 6 + ((((-1) * a0 * c1 * g1 * (c2 ^ 2)) + ((-1) * a0 * c2 * g1 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_13, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p5 : ∀ U ∈ W, ((a0 * c1 * c2 * g1) : K) * U 0 + (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K) * U 6 + ((((-1) * a0 * c1 * g1 * (c2 ^ 2)) + ((-1) * a0 * c2 * g1 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * a0 * g1 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((a0 * g1 * (c1 ^ 2)) + (a0 * c1 * c2 * g1)) : K)), ((13 : Fin 26), (((g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2)) + (2 * c1 * g1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        ((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p6 : ∀ U ∈ W, ((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        (((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p10 : ∀ U ∈ W, (((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_24]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        ((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_24]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p11 : ∀ U ∈ W, ((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
        (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have p12 : ∀ U ∈ W, (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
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
    have hid : ((a0 * g1 * (c2 ^ 2) * (c1 + c2) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 0 - (U 14 * (0))) =
        (((c1 * c2 * (g1 ^ 2)) + (g0 * g1 * (c2 ^ 2))) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + (((a0 * g0 * (c2 ^ 2)) + (a0 * c1 * c2 * g1)) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + ((((-1) * a0 * g0 * (c2 ^ 2)) + ((-1) * a0 * g1 * (c1 ^ 2)) + ((-1) * a0 * c1 * c2 * g0) + ((-1) * a0 * c1 * c2 * g1)) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + ((((-1) * a0 * g1 * (c1 ^ 2)) + ((-1) * a0 * c1 * c2 * g1)) : K) * (((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p3 U hU, p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * g1 * (c2 ^ 2) * (c1 + c2) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn5) (pow_ne_zero 2 hn4)) hn2) hn3) using 1 <;> ring)
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 5 - (U 14 * (0))) =
        ((c1 * c2 * g0 * g1) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + ((a0 * c1 * c2 * g0) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + (((a0 * g0 * (c2 ^ 2)) + (a0 * g1 * (c1 ^ 2)) + (a0 * c1 * c2 * g0) + (a0 * c1 * c2 * g1)) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + (((a0 * g1 * (c1 ^ 2)) + (a0 * c1 * c2 * g1)) : K) * (((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p3 U hU, p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero 2 hn4)) (pow_ne_zero 2 hn2)) hn3) using 1 <;> ring)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * c2 * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 6 - (U 14 * (0))) =
        (((-1) * g1) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + (1 : K) * (((a0 * c1 * c2 * g1) : K) * U 0 + (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K) * U 6 + ((((-1) * a0 * c1 * g1 * (c2 ^ 2)) + ((-1) * a0 * c2 * g1 * (c1 ^ 2))) : K) * U 11) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p3 U hU, p5 U hU] at hid
    have hz : ((a0 * c2 * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn0 hn4) (pow_ne_zero 2 hn2)) using 1 <;> ring)
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * c1 * g1 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 11 - (U 14 * (0))) =
        ((((-1) * c1 * (c2 ^ 2) * (g1 ^ 2)) + ((-1) * g0 * g1 * (c2 ^ 3)) + ((-1) * c1 * g0 * g1 * (c2 ^ 2)) + ((-1) * c2 * g0 * g1 * (c1 ^ 2))) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + (((a0 * c1 * g0 * (c2 ^ 2)) + (a0 * c2 * g1 * (c1 ^ 2))) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + ((((-1) * a0 * g1 * (c1 ^ 3)) + ((-1) * a0 * c1 * g0 * (c2 ^ 2)) + ((-1) * a0 * c2 * g0 * (c1 ^ 2)) + ((-1) * a0 * c2 * g1 * (c1 ^ 2))) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + ((((-1) * a0 * g1 * (c1 ^ 3)) + ((-1) * a0 * c2 * g1 * (c1 ^ 2))) : K) * (((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p3 U hU, p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * c1 * g1 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn5) (pow_ne_zero 2 hn4)) (pow_ne_zero 2 hn2)) hn3) using 1 <;> ring)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 12 - (U 14 * (0))) =
        (((-1) * c1 * c2 * g1) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + (((-1) * a0 * c1 * c2) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + (((a0 * (c1 ^ 2)) + (a0 * c1 * c2)) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + (((a0 * (c1 ^ 2)) + (a0 * (c2 ^ 2)) + (2 * a0 * c1 * c2)) : K) * (((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p3 U hU, p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero 2 hn4)) (pow_ne_zero 2 hn2)) hn3) using 1 <;> ring)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4, hn5]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (a0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b0_line (a0 c1 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : (c1 + c2) ≠ 0) (hn3 : ((c1 * g0) + (c1 * g1) + (c2 * g0)) ≠ 0) (hn4 : c2 ≠ 0) (hn5 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b0_closure a0 c1 c2 g0 g1 hn0 hn1 hn2 hn3 hn4 hn5 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/1; certificate codimension 1. -/
theorem s01US_Z11_b1_closure (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * a0 * (g1 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * a0 * g0 * g1) : K)), ((13 : Fin 26), ((c2 * (g1 ^ 2)) : K)), ((14 : Fin 26), ((c2 * (g1 ^ 2)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_13, s01ColN_1_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * a0 * (g1 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * a0 * g0 * g1) : K)), ((13 : Fin 26), ((c2 * (g1 ^ 2)) : K)), ((14 : Fin 26), ((c2 * (g1 ^ 2)) : K))]) =
        ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K) * U 0 + ((a0 * c2 * g0 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p3 : ∀ U ∈ W, ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K) * U 0 + ((a0 * c2 * g0 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * a0 * (g1 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * a0 * g0 * g1) : K)), ((13 : Fin 26), ((c2 * (g1 ^ 2)) : K)), ((14 : Fin 26), ((c2 * (g1 ^ 2)) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * a0 * (g1 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * a0 * g0 * g1) : K)), ((13 : Fin 26), ((c2 * (g1 ^ 2)) : K)), ((20 : Fin 26), ((a0 * c2 * g1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_13, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * a0 * (g1 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * a0 * g0 * g1) : K)), ((13 : Fin 26), ((c2 * (g1 ^ 2)) : K)), ((20 : Fin 26), ((a0 * c2 * g1) : K))]) =
        ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K) * U 0 + ((a0 * c2 * g1) : K) * U 6 + ((a0 * c2 * g0 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_13, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p5 : ∀ U ∈ W, ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K) * U 0 + ((a0 * c2 * g1) : K) * U 6 + ((a0 * c2 * g0 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * a0 * (g1 ^ 2)) + ((-1) * a0 * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * a0 * g0 * g1) : K)), ((13 : Fin 26), ((c2 * (g1 ^ 2)) : K)), ((20 : Fin 26), ((a0 * c2 * g1) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K)), ((3 : Fin 26), (((g1 ^ 2) + (g0 * g1)) : K)), ((4 : Fin 26), ((g0 * g1) : K)), ((21 : Fin 26), ((c2 * g1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K)), ((3 : Fin 26), (((g1 ^ 2) + (g0 * g1)) : K)), ((4 : Fin 26), ((g0 * g1) : K)), ((21 : Fin 26), ((c2 * g1) : K))]) =
        (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 5 + (((-1) * c2 * g0 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p6 : ∀ U ∈ W, (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 5 + (((-1) * c2 * g0 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K)), ((3 : Fin 26), (((g1 ^ 2) + (g0 * g1)) : K)), ((4 : Fin 26), ((g0 * g1) : K)), ((21 : Fin 26), ((c2 * g1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g0 * g1)) : K)), ((2 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * (g1 ^ 2)) : K)), ((21 : Fin 26), (((c2 * g0) + (c2 * g1)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g0 * g1)) : K)), ((2 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * (g1 ^ 2)) : K)), ((21 : Fin 26), (((c2 * g0) + (c2 * g1)) : K))]) =
        (((g0 ^ 2) + (g0 * g1)) : K) * U 0 + (((c2 * g0) + (c2 * g1)) : K) * U 5 + ((c2 * g0 * g1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p10 : ∀ U ∈ W, (((g0 ^ 2) + (g0 * g1)) : K) * U 0 + (((c2 * g0) + (c2 * g1)) : K) * U 5 + ((c2 * g0 * g1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g0 * g1)) : K)), ((2 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * (g1 ^ 2)) : K)), ((21 : Fin 26), (((c2 * g0) + (c2 * g1)) : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
        (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p11 : ∀ U ∈ W, (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((3 : Fin 26), (a0 : K)), ((15 : Fin 26), (c2 : K))]) =
        (c2 : K) * ((1 : K) * U 4) := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3, s01ColN_3_15]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((3 : Fin 26), (a0 : K)), ((15 : Fin 26), (c2 : K))]) =
        (a0 : K) * U 0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3, s01ColN_0_15]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p13 : ∀ U ∈ W, (a0 : K) * U 0 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((3 : Fin 26), (a0 : K)), ((15 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        rw [src13]
        rw [p2 U' hU']
        ring) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (a0 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * c2 * g1) : K) * (U 5 - (U 14 * (0))) =
        (1 : K) * (((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K) * U 0 + ((a0 * c2 * g0 * g1) : K) * U 11) + (a0 : K) * ((((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 5 + (((-1) * c2 * g0 * g1) : K) * U 11) + ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K) * ((a0 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p6 U hU, p13 U hU] at hid
    have hz : ((a0 * c2 * g1) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn4)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * c2 * g1) : K) * (U 6 - (U 14 * (0))) =
        ((-1) : K) * (((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K) * U 0 + ((a0 * c2 * g0 * g1) : K) * U 11) + (1 : K) * (((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K) * U 0 + ((a0 * c2 * g1) : K) * U 6 + ((a0 * c2 * g0 * g1) : K) * U 11) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p5 U hU] at hid
    have hz : ((a0 * c2 * g1) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn4)
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p8 U hU] at hid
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
    have hid : ((a0 * c2 * g0 * g1) : K) * (U 11 - (U 14 * (0))) =
        (1 : K) * (((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K) * U 0 + ((a0 * c2 * g0 * g1) : K) * U 11) + (((g0 ^ 2) + (g0 * g1)) : K) * ((a0 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p13 U hU] at hid
    have hz : ((a0 * c2 * g0 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) hn4)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * c2 * g0 * (g1 ^ 2)) : K) * (U 12 - (U 14 * (0))) =
        ((((-1) * g0) + ((-1) * g1)) : K) * (((((-1) * a0 * (g0 ^ 2)) + ((-1) * a0 * g0 * g1)) : K) * U 0 + ((a0 * c2 * g0 * g1) : K) * U 11) + ((((-1) * a0 * g0) + ((-1) * a0 * g1)) : K) * ((((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 5 + (((-1) * c2 * g0 * g1) : K) * U 11) + ((a0 * g1) : K) * ((((g0 ^ 2) + (g0 * g1)) : K) * U 0 + (((c2 * g0) + (c2 * g1)) : K) * U 5 + ((c2 * g0 * g1) : K) * U 12) + (((g1 ^ 3) + (g0 * (g1 ^ 2))) : K) * ((a0 : K) * U 0) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p6 U hU, p10 U hU, p13 U hU] at hid
    have hz : ((a0 * c2 * g0 * (g1 ^ 2)) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn2) (pow_ne_zero 2 hn4)) using 1 <;> ring)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (a0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b1_line (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : (g0 + g1) ≠ 0) (hn4 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b1_closure a0 c2 g0 g1 hn0 hn1 hn2 hn3 hn4 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/2; certificate codimension 1. -/
theorem s01US_Z11_b2_closure (a0 c1 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : (c1 + c2) ≠ 0) (hn3 : c2 ≠ 0) (hn4 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * c1 * c2) : K)), ((3 : Fin 26), ((((-1) * a0 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2)) : K)), ((4 : Fin 26), (((a0 * (c1 ^ 2)) + (a0 * c1 * c2)) : K)), ((13 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((14 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_13, s01ColN_1_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * c1 * c2) : K)), ((3 : Fin 26), ((((-1) * a0 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2)) : K)), ((4 : Fin 26), (((a0 * (c1 ^ 2)) + (a0 * c1 * c2)) : K)), ((13 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((14 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        ((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p3 : ∀ U ∈ W, ((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * c1 * c2) : K)), ((3 : Fin 26), ((((-1) * a0 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2)) : K)), ((4 : Fin 26), (((a0 * (c1 ^ 2)) + (a0 * c1 * c2)) : K)), ((13 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((14 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((a0 * c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * a0 * g1 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((a0 * g1 * (c1 ^ 2)) + (a0 * c1 * c2 * g1)) : K)), ((13 : Fin 26), (((g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2)) + (2 * c1 * g1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_13, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((a0 * c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * a0 * g1 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((a0 * g1 * (c1 ^ 2)) + (a0 * c1 * c2 * g1)) : K)), ((13 : Fin 26), (((g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2)) + (2 * c1 * g1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K))]) =
        ((a0 * c1 * c2 * g1) : K) * U 0 + (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K) * U 6 + ((((-1) * a0 * c1 * g1 * (c2 ^ 2)) + ((-1) * a0 * c2 * g1 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_13, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p5 : ∀ U ∈ W, ((a0 * c1 * c2 * g1) : K) * U 0 + (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K) * U 6 + ((((-1) * a0 * c1 * g1 * (c2 ^ 2)) + ((-1) * a0 * c2 * g1 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * a0 * g1 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((a0 * g1 * (c1 ^ 2)) + (a0 * c1 * c2 * g1)) : K)), ((13 : Fin 26), (((g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2)) + (2 * c1 * g1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        ((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p6 : ∀ U ∈ W, ((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        (((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p10 : ∀ U ∈ W, (((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_24]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        ((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_24]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p11 : ∀ U ∈ W, ((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
        (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p12 : ∀ U ∈ W, (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2, hn3, hn4]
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
    have hid : ((a0 * g1 * (c2 ^ 3) * (c1 + c2)) : K) * (U 0 - (U 14 * (0))) =
        (((g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + (((a0 * (c2 ^ 2)) + ((-1) * a0 * c1 * c2)) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + (((a0 * (c1 ^ 2)) + ((-1) * a0 * (c2 ^ 2))) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + (((a0 * (c1 ^ 2)) + (a0 * c1 * c2)) : K) * (((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * g1 * (c2 ^ 3) * (c1 + c2)) : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn4) (pow_ne_zero 3 hn3)) hn2) using 1 <;> ring)
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 5 - (U 14 * (0))) =
        ((c1 * c2 * g1) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + ((a0 * c1 * c2) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + (((a0 * (c2 ^ 2)) + ((-1) * a0 * (c1 ^ 2))) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + ((((-1) * a0 * (c1 ^ 2)) + ((-1) * a0 * c1 * c2)) : K) * (((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero 3 hn3)) (pow_ne_zero 2 hn2)) using 1 <;> ring)
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * c2 * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 6 - (U 14 * (0))) =
        (((-1) * g1) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + (1 : K) * (((a0 * c1 * c2 * g1) : K) * U 0 + (((a0 * (c2 ^ 3)) + (a0 * c2 * (c1 ^ 2)) + (2 * a0 * c1 * (c2 ^ 2))) : K) * U 6 + ((((-1) * a0 * c1 * g1 * (c2 ^ 2)) + ((-1) * a0 * c2 * g1 * (c1 ^ 2))) : K) * U 11) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p5 U hU] at hid
    have hz : ((a0 * c2 * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn0 hn3) (pow_ne_zero 2 hn2)) using 1 <;> ring)
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((a0 * c1 * g1 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 11 - (U 14 * (0))) =
        ((((-1) * g1 * (c2 ^ 3)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + (((a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + (((a0 * (c1 ^ 3)) + ((-1) * a0 * c1 * (c2 ^ 2))) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + (((a0 * (c1 ^ 3)) + (a0 * c2 * (c1 ^ 2))) : K) * (((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * c1 * g1 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn4) (pow_ne_zero 3 hn3)) (pow_ne_zero 2 hn2)) using 1 <;> ring)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * g1 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 12 - (U 14 * (0))) =
        ((c1 * c2 * g1) : K) * (((a0 * c1 * c2) : K) * U 0 + ((((-1) * a0 * c1 * (c2 ^ 2)) + ((-1) * a0 * c2 * (c1 ^ 2))) : K) * U 11) + ((a0 * c1 * c2) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + ((((-1) * a0 * (c1 ^ 2)) + ((-1) * a0 * c1 * c2)) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + ((((-1) * a0 * (c1 ^ 2)) + ((-1) * a0 * (c2 ^ 2)) + ((-2) * a0 * c1 * c2)) : K) * (((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * g1 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn4) (pow_ne_zero 3 hn3)) (pow_ne_zero 2 hn2)) using 1 <;> ring)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (a0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b2_line (a0 c1 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : (c1 + c2) ≠ 0) (hn3 : c2 ≠ 0) (hn4 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b2_closure a0 c1 c2 g1 hn0 hn1 hn2 hn3 hn4 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/3; certificate codimension 1. -/
theorem s01US_Z11_b3_closure (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_14, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (a0 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((4 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((14 : Fin 26), ((c2 * g1) : K)), ((21 : Fin 26), ((a0 * c2) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_4, s01ColN_1_13, s01ColN_1_14, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((4 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((14 : Fin 26), ((c2 * g1) : K)), ((21 : Fin 26), ((a0 * c2) : K))]) =
        ((a0 * c2) : K) * U 5 + ((a0 * c2 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_4, s01ColN_0_13, s01ColN_0_14, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, ((a0 * c2) : K) * U 5 + ((a0 * c2 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((4 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((14 : Fin 26), ((c2 * g1) : K)), ((21 : Fin 26), ((a0 * c2) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_4, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 + ((c2 * g0) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_4, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (c2 : K) * U 5 + ((c2 * g0) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((2 : Fin 26), (a0 : K)), ((13 : Fin 26), (c2 : K)), ((14 : Fin 26), (c2 : K))]) =
        (c2 : K) * ((1 : K) * U 3) + (c2 : K) * ((1 : K) * U 4) := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_13, s01ColN_2_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((2 : Fin 26), (a0 : K)), ((13 : Fin 26), (c2 : K)), ((14 : Fin 26), (c2 : K))]) =
        (((-1) * a0 * c2) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (((-1) * a0 * c2) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (a0 : K)), ((13 : Fin 26), (c2 : K)), ((14 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        rw [src11]
        rw [p2 U' hU', p3 U' hU']
        ring) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
    rw [p0 U hU] at hid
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
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * c2) : K) * (U 5 - (U 14 * (0))) =
        (a0 : K) * ((c2 : K) * U 5 + ((c2 * g0) : K) * U 12) + (g0 : K) * ((((-1) * a0 * c2) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU, p11 U hU] at hid
    have hz : ((a0 * c2) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 6 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (a0 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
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
    have hid : ((a0 * c2 * g1) : K) * (U 11 - (U 14 * (0))) =
        (1 : K) * (((a0 * c2) : K) * U 5 + ((a0 * c2 * g1) : K) * U 11) + (((-1) * a0) : K) * ((c2 : K) * U 5 + ((c2 * g0) : K) * U 12) + (((-1) * g0) : K) * ((((-1) * a0 * c2) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * c2 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * c2) : K) * (U 12 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * a0 * c2) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : ((a0 * c2) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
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
theorem s01US_Z11_b3_line (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b3_closure a0 c2 g0 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/4; certificate codimension 1. -/
theorem s01US_Z11_b4_closure (a0 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_14, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (a0 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((4 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((14 : Fin 26), ((c2 * g1) : K)), ((21 : Fin 26), ((a0 * c2) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_4, s01ColN_1_13, s01ColN_1_14, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((4 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((14 : Fin 26), ((c2 * g1) : K)), ((21 : Fin 26), ((a0 * c2) : K))]) =
        ((a0 * c2) : K) * U 5 + ((a0 * c2 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_4, s01ColN_0_13, s01ColN_0_14, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, ((a0 * c2) : K) * U 5 + ((a0 * c2 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((4 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((14 : Fin 26), ((c2 * g1) : K)), ((21 : Fin 26), ((a0 * c2) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_4, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 + (((-1) * c2 * g1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_4, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (c2 : K) * U 5 + (((-1) * c2 * g1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((2 : Fin 26), (a0 : K)), ((13 : Fin 26), (c2 : K)), ((14 : Fin 26), (c2 : K))]) =
        (c2 : K) * ((1 : K) * U 3) + (c2 : K) * ((1 : K) * U 4) := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_13, s01ColN_2_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((2 : Fin 26), (a0 : K)), ((13 : Fin 26), (c2 : K)), ((14 : Fin 26), (c2 : K))]) =
        (((-1) * a0 * c2) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_13, s01ColN_0_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (((-1) * a0 * c2) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (a0 : K)), ((13 : Fin 26), (c2 : K)), ((14 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        rw [src11]
        rw [p2 U' hU', p3 U' hU']
        ring) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
    rw [p0 U hU] at hid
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
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * c2) : K) * (U 5 - (U 14 * (0))) =
        (a0 : K) * ((c2 : K) * U 5 + (((-1) * c2 * g1) : K) * U 12) + (((-1) * g1) : K) * ((((-1) * a0 * c2) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU, p11 U hU] at hid
    have hz : ((a0 * c2) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 6 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (a0 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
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
    have hid : ((a0 * c2 * g1) : K) * (U 11 - (U 14 * (0))) =
        (1 : K) * (((a0 * c2) : K) * U 5 + ((a0 * c2 * g1) : K) * U 11) + (((-1) * a0) : K) * ((c2 : K) * U 5 + (((-1) * c2 * g1) : K) * U 12) + (g1 : K) * ((((-1) * a0 * c2) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU, p10 U hU, p11 U hU] at hid
    have hz : ((a0 * c2 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * c2) : K) * (U 12 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * a0 * c2) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : ((a0 * c2) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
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
theorem s01US_Z11_b4_line (a0 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 ((-1) * c2) c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b4_closure a0 c2 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/5; certificate codimension 1. -/
theorem s01US_Z11_b5_closure (a0 c1 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : (g0 + g1) ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (a0 : K)), ((3 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_13, s01ColN_1_14, s01ColN_1_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (a0 : K)), ((3 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K)), ((15 : Fin 26), (c1 : K))]) =
        (a0 : K) * U 0 + (((-1) * a0 * c1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_13, s01ColN_0_14, s01ColN_0_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, (a0 : K) * U 0 + (((-1) * a0 * c1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (a0 : K)), ((3 : Fin 26), (((-1) * a0) : K)), ((13 : Fin 26), (c1 : K)), ((14 : Fin 26), (c1 : K)), ((15 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_14, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (a0 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), ((c1 * g1) : K)), ((14 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a0 * c1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_13, s01ColN_1_14, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), ((c1 * g1) : K)), ((14 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a0 * c1) : K))]) =
        ((a0 * g1) : K) * U 0 + ((a0 * c1) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_13, s01ColN_0_14, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, ((a0 * g1) : K) * U 0 + ((a0 * c1) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((a0 * g1) : K)), ((13 : Fin 26), ((c1 * g1) : K)), ((14 : Fin 26), ((c1 * g1) : K)), ((21 : Fin 26), ((a0 * c1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_15]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (a0 : K)), ((2 : Fin 26), (a0 : K)), ((15 : Fin 26), (c1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) =
        (g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
    have hid : ((a0 * (g0 + g1)) : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * (((a0 * g1) : K) * U 0 + ((a0 * c1) : K) * U 5) + ((g0 + g1) : K) * ((a0 : K) * U 0 + ((a0 * c1) : K) * U 12) + (((-1) * a0) : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU, p8 U hU, p11 U hU] at hid
    have hz : ((a0 * (g0 + g1)) : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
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
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((a0 * c1 * (g0 + g1)) : K) * (U 5 - (U 14 * (0))) =
        (g0 : K) * (((a0 * g1) : K) * U 0 + ((a0 * c1) : K) * U 5) + ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K) * ((a0 : K) * U 0 + ((a0 * c1) : K) * U 12) + ((a0 * g1) : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU, p8 U hU, p11 U hU] at hid
    have hz : ((a0 * c1 * (g0 + g1)) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 6 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (a0 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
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
    have hid : ((a0 * c1 * (g0 + g1)) : K) * (U 11 - (U 14 * (0))) =
        ((((-1) * g0) + ((-1) * g1)) : K) * ((a0 : K) * U 0 + (((-1) * a0 * c1) : K) * U 11) + (1 : K) * (((a0 * g1) : K) * U 0 + ((a0 * c1) : K) * U 5) + ((g0 + g1) : K) * ((a0 : K) * U 0 + ((a0 * c1) : K) * U 12) + (((-1) * a0) : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU, p6 U hU, p8 U hU, p11 U hU] at hid
    have hz : ((a0 * c1 * (g0 + g1)) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((a0 * c1 * (g0 + g1)) : K) * (U 12 - (U 14 * (0))) =
        ((-1) : K) * (((a0 * g1) : K) * U 0 + ((a0 * c1) : K) * U 5) + (a0 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU, p11 U hU] at hid
    have hz : ((a0 * c1 * (g0 + g1)) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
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
theorem s01US_Z11_b5_line (a0 c1 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) (hn2 : (g0 + g1) ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b5_closure a0 c1 g0 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/6; certificate codimension 1. -/
theorem s01US_Z11_b6_closure (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) :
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
theorem s01US_Z11_b6_line (a0 c1 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b6_closure a0 c1 g1 hn0 hn1 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/7; certificate codimension 1. -/
theorem s01US_Z11_b7_closure (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p3 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((20 : Fin 26), ((a0 * c2) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_13, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((20 : Fin 26), ((a0 * c2) : K))]) =
        ((a0 * c2) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_13, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p4 : ∀ U ∈ W, ((a0 * c2) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((20 : Fin 26), ((a0 * c2) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) =
        (g1 : K) * U 0 + (c2 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p5 : ∀ U ∈ W, (g1 : K) * U 0 + (c2 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (((-1) * g0) : K)), ((3 : Fin 26), (((-1) * g0) : K)), ((4 : Fin 26), (((-1) * g0) : K)), ((25 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((-1) * g0) : K)), ((3 : Fin 26), (((-1) * g0) : K)), ((4 : Fin 26), (((-1) * g0) : K)), ((25 : Fin 26), (c2 : K))]) =
        (((-1) * g0) : K) * U 0 + ((c2 * g0) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p6 : ∀ U ∈ W, (((-1) * g0) : K) * U 0 + ((c2 * g0) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * g0) : K)), ((3 : Fin 26), (((-1) * g0) : K)), ((4 : Fin 26), (((-1) * g0) : K)), ((25 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p10 : ∀ U ∈ W, (c2 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_24]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) =
        ((c2 * g0) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_24]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p11 : ∀ U ∈ W, ((c2 * g0) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
        (a0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p12 : ∀ U ∈ W, (a0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((14 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
    have hid : (g1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((g1 : K) * U 0 + (c2 : K) * U 5) + ((-1) : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p5 U hU, p10 U hU] at hid
    have hz : (g1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn3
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
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : (c2 : K) * (U 5 - (U 14 * (0))) =
        (1 : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (c2 : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * c2) : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * (((a0 * c2) : K) * U 6) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p4 U hU] at hid
    have hz : ((a0 * c2) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p3 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p8 U hU] at hid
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
    have hid : ((c2 * g0 * g1) : K) * (U 11 - (U 14 * (0))) =
        (g0 : K) * ((g1 : K) * U 0 + (c2 : K) * U 5) + (g1 : K) * ((((-1) * g0) : K) * U 0 + ((c2 * g0) : K) * U 11) + (((-1) * g0) : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p5 U hU, p6 U hU, p10 U hU] at hid
    have hz : ((c2 * g0 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn1 hn2) hn3)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((c2 * g0) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * (((c2 * g0) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p11 U hU] at hid
    have hz : ((c2 * g0) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (a0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b7_line (a0 c2 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g0 ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b7_closure a0 c2 g0 g1 hn0 hn1 hn2 hn3 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/8; certificate codimension 1. -/
theorem s01US_Z11_b8_closure (a0 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((20 : Fin 26), ((a0 * c2) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_13, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((20 : Fin 26), ((a0 * c2) : K))]) =
        ((a0 * c2) : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_13, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, ((a0 * c2) : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * a0 * g1) : K)), ((13 : Fin 26), ((c2 * g1) : K)), ((20 : Fin 26), ((a0 * c2) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) =
        (g1 : K) * U 0 + (c2 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (g1 : K) * U 0 + (c2 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((4 : Fin 26), (g1 : K)), ((25 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((4 : Fin 26), (g1 : K)), ((25 : Fin 26), (c2 : K))]) =
        (g1 : K) * U 0 + (((-1) * c2 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, (g1 : K) * U 0 + (((-1) * c2 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((4 : Fin 26), (g1 : K)), ((25 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (c2 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) =
        (((-1) * c2 * g1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p11 : ∀ U ∈ W, (((-1) * c2 * g1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
    have hid : (g1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((g1 : K) * U 0 + (c2 : K) * U 5) + ((-1) : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU, p10 U hU] at hid
    have hz : (g1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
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
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : (c2 : K) * (U 5 - (U 14 * (0))) =
        (1 : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (c2 : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 6 - (U 14 * (0)) = 0
    have hid : ((a0 * c2) : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * (((a0 * c2) : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : ((a0 * c2) : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 7 - (U 14 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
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
    have hid : ((c2 * g1) : K) * (U 11 - (U 14 * (0))) =
        (1 : K) * ((g1 : K) * U 0 + (c2 : K) * U 5) + ((-1) : K) * ((g1 : K) * U 0 + (((-1) * c2 * g1) : K) * U 11) + ((-1) : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU, p6 U hU, p10 U hU] at hid
    have hz : ((c2 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((c2 * g1) : K) * (U 12 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * c2 * g1) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : ((c2 * g1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn1 hn2)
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
theorem s01US_Z11_b8_line (a0 c2 g1 : K) (hn0 : a0 ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2) 0 c2 0 a0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b8_closure a0 c2 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/9; certificate codimension 1. -/
theorem s01US_Z11_b9_closure (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 5 * (![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, ((-1) * (1 / g1)), ((-1) * (1 / g0)), 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_13, s01ColN_1_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13, s01ColN_0_19]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (a0 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((13 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_14, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 6 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_14, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (a0 : K) * U 6 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((14 : Fin 26), (((-1) * g1) : K)), ((20 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 1 (sparseVec [((15 : Fin 26), (((-1) * g0 * g1) : K)), ((21 : Fin 26), ((a0 * g0) : K)), ((25 : Fin 26), ((a0 * g1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_15, s01ColN_1_21, s01ColN_1_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((15 : Fin 26), (((-1) * g0 * g1) : K)), ((21 : Fin 26), ((a0 * g0) : K)), ((25 : Fin 26), ((a0 * g1) : K))]) =
        ((a0 * g0) : K) * U 5 + ((a0 * g0 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_15, s01ColN_0_21, s01ColN_0_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, ((a0 * g0) : K) * U 5 + ((a0 * g0 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((15 : Fin 26), (((-1) * g0 * g1) : K)), ((21 : Fin 26), ((a0 * g0) : K)), ((25 : Fin 26), ((a0 * g1) : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 2 (sparseVec [((15 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a0 : K)), ((24 : Fin 26), (a0 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_15, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((15 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a0 : K)), ((24 : Fin 26), (a0 : K))]) =
        (a0 : K) * U 5 + ((a0 * g0) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_15, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (a0 : K) * U 5 + ((a0 * g0) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((15 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (a0 : K)), ((24 : Fin 26), (a0 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((14 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_14]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((14 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 4 (sparseVec [((13 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_13]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) 0 (sparseVec [((13 : Fin 26), (1 : K))]) =
        (a0 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_13]
    field_simp [hn0, hn1, hn2]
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
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 5 * (1)) = 0
    ring
  · change U 6 - (U 5 * (0)) = 0
    have hid : (a0 : K) * (U 6 - (U 5 * (0))) =
        (1 : K) * ((a0 : K) * U 6) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (a0 : K) * (U 6 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 5 * (0)) = 0
    have hid : (a0 : K) * (U 7 - (U 5 * (0))) =
        (1 : K) * ((a0 : K) * U 7) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
    have hz : (a0 : K) * (U 7 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 5 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 5 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 5 * (((-1) * (1 / g1)))) = 0
    have hid : ((a0 * g0 * g1) : K) * (U 11 - (U 5 * (((-1) * (1 / g1))))) =
        (1 : K) * (((a0 * g0) : K) * U 5 + ((a0 * g0 * g1) : K) * U 11) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU] at hid
    have hz : ((a0 * g0 * g1) : K) * (U 11 - (U 5 * (((-1) * (1 / g1))))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 5 * (((-1) * (1 / g0)))) = 0
    have hid : ((a0 * g0) : K) * (U 12 - (U 5 * (((-1) * (1 / g0))))) =
        (1 : K) * ((a0 : K) * U 5 + ((a0 * g0) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : ((a0 * g0) : K) * (U 12 - (U 5 * (((-1) * (1 / g0))))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 5 * (0)) = 0
    have hid : (a0 : K) * (U 13 - (U 5 * (0))) =
        (1 : K) * ((a0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (a0 : K) * (U 13 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 5 * (0)) = 0
    have hid : (a0 : K) * (U 14 - (U 5 * (0))) =
        (1 : K) * ((a0 : K) * U 14) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (a0 : K) * (U 14 - (U 5 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b9_line (a0 g0 g1 : K) (hn0 : a0 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 a0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, ((-1) * (1 / g1)), ((-1) * (1 / g0)), 0, 0] := by
  intro W hW U hU
  refine ⟨U 5, ?_⟩
  funext r
  have hr := s01US_Z11_b9_closure a0 g0 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 5 * (![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, ((-1) * (1 / g1)), ((-1) * (1 / g0)), 0, 0] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/10; certificate codimension 1. -/
theorem s01US_Z11_b10_closure (c1 c2 g0 g1 : K) (hn0 : (c1 + c2) ≠ 0) (hn1 : ((c1 * g0) + (c1 * g1) + (c2 * g0)) ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g0 ≠ 0) (hn4 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((19 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_19, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((19 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        ((c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 6 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 7 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_19, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p3 : ∀ U ∈ W, ((c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 6 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 7 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((19 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        ((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p4 : ∀ U ∈ W, ((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (((-1) * c2 * g0) : K)), ((3 : Fin 26), ((((-1) * c1 * g0) + ((-1) * c2 * g0)) : K)), ((4 : Fin 26), ((((-1) * c1 * g0) + ((-1) * c2 * g0)) : K)), ((25 : Fin 26), (((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_25]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((-1) * c2 * g0) : K)), ((3 : Fin 26), ((((-1) * c1 * g0) + ((-1) * c2 * g0)) : K)), ((4 : Fin 26), ((((-1) * c1 * g0) + ((-1) * c2 * g0)) : K)), ((25 : Fin 26), (((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) : K))]) =
        (((-1) * c2 * g0) : K) * U 0 + (((g0 * (c2 ^ 2)) + (c1 * c2 * g0)) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_25]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * c2 * g0) : K) * U 0 + (((g0 * (c2 ^ 2)) + (c1 * c2 * g0)) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * c2 * g0) : K)), ((3 : Fin 26), ((((-1) * c1 * g0) + ((-1) * c2 * g0)) : K)), ((4 : Fin 26), ((((-1) * c1 * g0) + ((-1) * c2 * g0)) : K)), ((25 : Fin 26), (((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        (((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p9 : ∀ U ∈ W, (((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_24]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        ((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_24]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p10 : ∀ U ∈ W, ((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
        (1 : K) * U 10 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_16]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p11 : ∀ U ∈ W, (1 : K) * U 10 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((16 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src11 _) U hU
    rwa [dst11] at ht
  have src12 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (g0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1, hn2, hn3, hn4]
    <;> ring
  have p13 : ∀ U ∈ W, (g0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : ((g0 * g1 * (c2 ^ 2) * (c1 + c2) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 0 - (U 14 * (0))) =
        ((((c2 ^ 2) * (g0 ^ 2)) + (c1 * c2 * g0 * g1)) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + ((((-1) * c2 * (c1 ^ 2) * (g1 ^ 2)) + ((-1) * c1 * g0 * g1 * (c2 ^ 2))) : K) * ((((-1) * c2 * g0) : K) * U 0 + (((g0 * (c2 ^ 2)) + (c1 * c2 * g0)) : K) * U 11) + ((((-1) * (c2 ^ 2) * (g0 ^ 2)) + ((-1) * c1 * c2 * (g0 ^ 2)) + ((-1) * g0 * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g0 * g1)) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + ((((-1) * g0 * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g0 * g1)) : K) * (((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : ((g0 * g1 * (c2 ^ 2) * (c1 + c2) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn3 hn4) (pow_ne_zero 2 hn2)) hn0) hn1) using 1 <;> ring)
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : (((c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 5 - (U 14 * (0))) =
        ((c1 * c2 * g0) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + (((-1) * c2 * g1 * (c1 ^ 2)) : K) * ((((-1) * c2 * g0) : K) * U 0 + (((g0 * (c2 ^ 2)) + (c1 * c2 * g0)) : K) * U 11) + (((g0 * (c2 ^ 2)) + (g1 * (c1 ^ 2)) + (c1 * c2 * g0) + (c1 * c2 * g1)) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K) * (((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : (((c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hn2) (pow_ne_zero 2 hn0)) hn1) using 1 <;> ring)
  · change U 6 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 6 - (U 14 * (0))) =
        (g0 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * g1) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p12 U hU, p13 U hU] at hid
    have hz : (g0 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn3
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((c2 * g0 * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 7 - (U 14 * (0))) =
        (g0 : K) * (((c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 6 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 7 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 11) + ((c1 * g1) : K) * ((((-1) * c2 * g0) : K) * U 0 + (((g0 * (c2 ^ 2)) + (c1 * c2 * g0)) : K) * U 11) + ((((-1) * g0 * (c2 ^ 3)) + ((-1) * c2 * g0 * (c1 ^ 2)) + ((-2) * c1 * g0 * (c2 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2)) + (2 * c1 * g1 * (c2 ^ 2))) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p3 U hU, p5 U hU, p12 U hU, p13 U hU] at hid
    have hz : ((c2 * g0 * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn2 hn3) (pow_ne_zero 2 hn0)) using 1 <;> ring)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((g0 * g1 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 11 - (U 14 * (0))) =
        ((((c2 ^ 2) * (g0 ^ 2)) + (c1 * c2 * g0 * g1)) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + (((c1 * (c2 ^ 2) * (g1 ^ 2)) + (g0 * g1 * (c2 ^ 3)) + (c1 * g0 * g1 * (c2 ^ 2)) + (c2 * g0 * g1 * (c1 ^ 2))) : K) * ((((-1) * c2 * g0) : K) * U 0 + (((g0 * (c2 ^ 2)) + (c1 * c2 * g0)) : K) * U 11) + ((((-1) * (c2 ^ 2) * (g0 ^ 2)) + ((-1) * c1 * c2 * (g0 ^ 2)) + ((-1) * g0 * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g0 * g1)) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + ((((-1) * g0 * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g0 * g1)) : K) * (((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : ((g0 * g1 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn3 hn4) (pow_ne_zero 2 hn2)) (pow_ne_zero 2 hn0)) hn1) using 1 <;> ring)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((g0 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 12 - (U 14 * (0))) =
        (((-1) * c1 * c2 * g0) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + ((c2 * g1 * (c1 ^ 2)) : K) * ((((-1) * c2 * g0) : K) * U 0 + (((g0 * (c2 ^ 2)) + (c1 * c2 * g0)) : K) * U 11) + (((g0 * (c1 ^ 2)) + (c1 * c2 * g0)) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + (((g0 * (c1 ^ 2)) + (g0 * (c2 ^ 2)) + (2 * c1 * c2 * g0)) : K) * (((c1 * c2 * g1) : K) * U 0 + (((g0 * (c2 ^ 3)) + (c1 * g0 * (c2 ^ 2)) + (c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : ((g0 * (c2 ^ 2) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) * ((c1 * g0) + (c1 * g1) + (c2 * g0))) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn3 (pow_ne_zero 2 hn2)) (pow_ne_zero 2 hn0)) hn1) using 1 <;> ring)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3, hn4]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (g0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn3
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b10_line (c1 c2 g0 g1 : K) (hn0 : (c1 + c2) ≠ 0) (hn1 : ((c1 * g0) + (c1 * g1) + (c2 * g0)) ≠ 0) (hn2 : c2 ≠ 0) (hn3 : g0 ≠ 0) (hn4 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b10_closure c1 c2 g0 g1 hn0 hn1 hn2 hn3 hn4 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/11; certificate codimension 1. -/
theorem s01US_Z11_b11_closure (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p0 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src0 _) U hU
    rwa [dst0] at ht
  have src1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * g0 * g1) : K)), ((19 : Fin 26), ((c2 * g1) : K)), ((20 : Fin 26), ((c2 * g1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_19, s01ColN_1_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * g0 * g1) : K)), ((19 : Fin 26), ((c2 * g1) : K)), ((20 : Fin 26), ((c2 * g1) : K))]) =
        ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 6 + ((c2 * g1) : K) * U 7 + ((c2 * g0 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_19, s01ColN_0_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p3 : ∀ U ∈ W, ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 6 + ((c2 * g1) : K) * U 7 + ((c2 * g0 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * g0 * g1) : K)), ((19 : Fin 26), ((c2 * g1) : K)), ((20 : Fin 26), ((c2 * g1) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K)), ((3 : Fin 26), (((g1 ^ 2) + (g0 * g1)) : K)), ((4 : Fin 26), ((g0 * g1) : K)), ((21 : Fin 26), ((c2 * g1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K)), ((3 : Fin 26), (((g1 ^ 2) + (g0 * g1)) : K)), ((4 : Fin 26), ((g0 * g1) : K)), ((21 : Fin 26), ((c2 * g1) : K))]) =
        (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 5 + (((-1) * c2 * g0 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p4 : ∀ U ∈ W, (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 5 + (((-1) * c2 * g0 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K)), ((3 : Fin 26), (((g1 ^ 2) + (g0 * g1)) : K)), ((4 : Fin 26), ((g0 * g1) : K)), ((21 : Fin 26), ((c2 * g1) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), ((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K)), ((3 : Fin 26), ((((-1) * g0 * (g1 ^ 2)) + ((-1) * g1 * (g0 ^ 2))) : K)), ((4 : Fin 26), ((((-1) * g0 * (g1 ^ 2)) + ((-1) * g1 * (g0 ^ 2))) : K)), ((25 : Fin 26), ((c2 * (g1 ^ 2)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K)), ((3 : Fin 26), ((((-1) * g0 * (g1 ^ 2)) + ((-1) * g1 * (g0 ^ 2))) : K)), ((4 : Fin 26), ((((-1) * g0 * (g1 ^ 2)) + ((-1) * g1 * (g0 ^ 2))) : K)), ((25 : Fin 26), ((c2 * (g1 ^ 2)) : K))]) =
        ((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K) * U 0 + (((c2 * g0 * (g1 ^ 2)) + (c2 * g1 * (g0 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_25]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p5 : ∀ U ∈ W, ((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K) * U 0 + (((c2 * g0 * (g1 ^ 2)) + (c2 * g1 * (g0 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K)), ((3 : Fin 26), ((((-1) * g0 * (g1 ^ 2)) + ((-1) * g1 * (g0 ^ 2))) : K)), ((4 : Fin 26), ((((-1) * g0 * (g1 ^ 2)) + ((-1) * g1 * (g0 ^ 2))) : K)), ((25 : Fin 26), ((c2 * (g1 ^ 2)) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p7 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p8 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src8 _) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g0 * g1)) : K)), ((2 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * (g1 ^ 2)) : K)), ((21 : Fin 26), (((c2 * g0) + (c2 * g1)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g0 * g1)) : K)), ((2 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * (g1 ^ 2)) : K)), ((21 : Fin 26), (((c2 * g0) + (c2 * g1)) : K))]) =
        (((g0 ^ 2) + (g0 * g1)) : K) * U 0 + (((c2 * g0) + (c2 * g1)) : K) * U 5 + ((c2 * g0 * g1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p9 : ∀ U ∈ W, (((g0 ^ 2) + (g0 * g1)) : K) * U 0 + (((c2 * g0) + (c2 * g1)) : K) * U 5 + ((c2 * g0 * g1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (((g0 ^ 2) + (g0 * g1)) : K)), ((2 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K)), ((4 : Fin 26), (((-1) * (g1 ^ 2)) : K)), ((21 : Fin 26), (((c2 * g0) + (c2 * g1)) : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (g0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p12 : ∀ U ∈ W, (g0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((1 : Fin 26), (((-1) * g0 * g1) : K)), ((2 : Fin 26), (((g1 ^ 2) + ((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * (g0 ^ 2)) + ((-2) * g0 * g1)) : K)), ((4 : Fin 26), ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K)), ((19 : Fin 26), ((c2 * g0) : K)), ((22 : Fin 26), ((c2 * g1) : K)), ((24 : Fin 26), ((c2 * g1) : K))]) =
        (1 : K) * (((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 6 + ((c2 * g1) : K) * U 7 + ((c2 * g0 * g1) : K) * U 11) + ((c2 * g0) : K) * ((1 : K) * U 9) := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3, s01ColN_3_4, s01ColN_3_19, s01ColN_3_22, s01ColN_3_24]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((-1) * g0 * g1) : K)), ((2 : Fin 26), (((g1 ^ 2) + ((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * (g0 ^ 2)) + ((-2) * g0 * g1)) : K)), ((4 : Fin 26), ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K)), ((19 : Fin 26), ((c2 * g0) : K)), ((22 : Fin 26), ((c2 * g1) : K)), ((24 : Fin 26), ((c2 * g1) : K))]) =
        (((-1) * g0 * g1) : K) * U 0 + ((c2 * g0) : K) * U 7 + (((-2) * c2 * g0 * g1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3, s01ColN_0_4, s01ColN_0_19, s01ColN_0_22, s01ColN_0_24]
    field_simp [hn0, hn1, hn2, hn3]
    <;> ring
  have p13 : ∀ U ∈ W, (((-1) * g0 * g1) : K) * U 0 + ((c2 * g0) : K) * U 7 + (((-2) * c2 * g0 * g1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * g0 * g1) : K)), ((2 : Fin 26), (((g1 ^ 2) + ((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K)), ((3 : Fin 26), ((((-1) * (g0 ^ 2)) + ((-2) * g0 * g1)) : K)), ((4 : Fin 26), ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K)), ((19 : Fin 26), ((c2 * g0) : K)), ((22 : Fin 26), ((c2 * g1) : K)), ((24 : Fin 26), ((c2 * g1) : K))]) (fun U' hU' ↦ by
        rw [src13]
        rw [p3 U' hU', p7 U' hU']
        ring) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : ((g0 * (g1 ^ 2) * (g0 + g1)) : K) * (U 0 - (U 14 * (0))) =
        (((g0 ^ 2) + (g0 * g1)) : K) * (((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 6 + ((c2 * g1) : K) * U 7 + ((c2 * g0 * g1) : K) * U 11) + (((-1) * g0) : K) * (((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K) * U 0 + (((c2 * g0 * (g1 ^ 2)) + (c2 * g1 * (g0 ^ 2))) : K) * U 11) + ((((-1) * c2 * g0 * (g1 ^ 2)) + ((-1) * c2 * g1 * (g0 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + ((((-1) * c2 * (g1 ^ 3)) + ((-1) * c2 * g0 * (g1 ^ 2))) : K) * ((g0 : K) * U 13) + ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K) * ((((-1) * g0 * g1) : K) * U 0 + ((c2 * g0) : K) * U 7 + (((-2) * c2 * g0 * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p3 U hU, p5 U hU, p11 U hU, p12 U hU, p13 U hU] at hid
    have hz : ((g0 * (g1 ^ 2) * (g0 + g1)) : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn1 (pow_ne_zero 2 hn3)) hn2) using 1 <;> ring)
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((c2 * g0 * (g1 ^ 2) * (g0 + g1)) : K) * (U 5 - (U 14 * (0))) =
        ((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K) * (((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 6 + ((c2 * g1) : K) * U 7 + ((c2 * g0 * g1) : K) * U 11) + (((g0 * (g1 ^ 2)) + (g1 * (g0 ^ 2))) : K) * ((((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 5 + (((-1) * c2 * g0 * g1) : K) * U 11) + (((g0 ^ 2) + (2 * g0 * g1)) : K) * (((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K) * U 0 + (((c2 * g0 * (g1 ^ 2)) + (c2 * g1 * (g0 ^ 2))) : K) * U 11) + (((c2 * g0 * (g1 ^ 3)) + (c2 * g1 * (g0 ^ 3)) + (2 * c2 * (g0 ^ 2) * (g1 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((c2 * (g1 ^ 4)) + (c2 * (g0 ^ 2) * (g1 ^ 2)) + (2 * c2 * g0 * (g1 ^ 3))) : K) * ((g0 : K) * U 13) + (((g1 ^ 3) + (g1 * (g0 ^ 2)) + (2 * g0 * (g1 ^ 2))) : K) * ((((-1) * g0 * g1) : K) * U 0 + ((c2 * g0) : K) * U 7 + (((-2) * c2 * g0 * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p3 U hU, p4 U hU, p5 U hU, p11 U hU, p12 U hU, p13 U hU] at hid
    have hz : ((c2 * g0 * (g1 ^ 2) * (g0 + g1)) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) (pow_ne_zero 2 hn3)) hn2) using 1 <;> ring)
  · change U 6 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 6 - (U 14 * (0))) =
        (g0 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * g1) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p11 U hU, p12 U hU] at hid
    have hz : (g0 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((c2 * g0 * g1 * (g0 + g1)) : K) * (U 7 - (U 14 * (0))) =
        (((g0 ^ 2) + (g0 * g1)) : K) * (((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 6 + ((c2 * g1) : K) * U 7 + ((c2 * g0 * g1) : K) * U 11) + (((-1) * g0) : K) * (((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K) * U 0 + (((c2 * g0 * (g1 ^ 2)) + (c2 * g1 * (g0 ^ 2))) : K) * U 11) + ((((-1) * c2 * g0 * (g1 ^ 2)) + ((-1) * c2 * g1 * (g0 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((c2 * (g1 ^ 3)) + (c2 * g0 * (g1 ^ 2))) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p3 U hU, p5 U hU, p11 U hU, p12 U hU] at hid
    have hz : ((c2 * g0 * g1 * (g0 + g1)) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) hn3) hn2)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((c2 * g0 * (g1 ^ 3) * (g0 + g1)) : K) * (U 11 - (U 14 * (0))) =
        (((g0 ^ 3) + (g0 * (g1 ^ 2)) + (2 * g1 * (g0 ^ 2))) : K) * (((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 6 + ((c2 * g1) : K) * U 7 + ((c2 * g0 * g1) : K) * U 11) + (((g1 ^ 2) + ((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * (((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K) * U 0 + (((c2 * g0 * (g1 ^ 2)) + (c2 * g1 * (g0 ^ 2))) : K) * U 11) + ((((-1) * c2 * g0 * (g1 ^ 3)) + ((-1) * c2 * g1 * (g0 ^ 3)) + ((-2) * c2 * (g0 ^ 2) * (g1 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + ((((-1) * c2 * (g1 ^ 4)) + ((-1) * c2 * (g0 ^ 2) * (g1 ^ 2)) + ((-2) * c2 * g0 * (g1 ^ 3))) : K) * ((g0 : K) * U 13) + ((((-1) * (g1 ^ 3)) + ((-1) * g1 * (g0 ^ 2)) + ((-2) * g0 * (g1 ^ 2))) : K) * ((((-1) * g0 * g1) : K) * U 0 + ((c2 * g0) : K) * U 7 + (((-2) * c2 * g0 * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p3 U hU, p5 U hU, p11 U hU, p12 U hU, p13 U hU] at hid
    have hz : ((c2 * g0 * (g1 ^ 3) * (g0 + g1)) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero (mul_ne_zero hn0 hn1) (pow_ne_zero 3 hn3)) hn2) using 1 <;> ring)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((c2 * (g0 ^ 2) * (g1 ^ 2)) : K) * (U 12 - (U 14 * (0))) =
        (((g0 ^ 2) + (g0 * g1)) : K) * (((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 6 + ((c2 * g1) : K) * U 7 + ((c2 * g0 * g1) : K) * U 11) + ((((-1) * (g0 ^ 2)) + ((-1) * g0 * g1)) : K) * ((((g0 ^ 2) + (g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c2 * g1) : K) * U 5 + (((-1) * c2 * g0 * g1) : K) * U 11) + (((-2) * g0) : K) * (((((-1) * (g0 ^ 3)) + ((-1) * g0 * (g1 ^ 2)) + ((-2) * g1 * (g0 ^ 2))) : K) * U 0 + (((c2 * g0 * (g1 ^ 2)) + (c2 * g1 * (g0 ^ 2))) : K) * U 11) + ((g0 * g1) : K) * ((((g0 ^ 2) + (g0 * g1)) : K) * U 0 + (((c2 * g0) + (c2 * g1)) : K) * U 5 + ((c2 * g0 * g1) : K) * U 12) + ((((-1) * c2 * g0 * (g1 ^ 2)) + ((-1) * c2 * g1 * (g0 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + ((((-1) * c2 * (g1 ^ 3)) + ((-1) * c2 * g0 * (g1 ^ 2))) : K) * ((g0 : K) * U 13) + ((((-1) * (g1 ^ 2)) + ((-1) * g0 * g1)) : K) * ((((-1) * g0 * g1) : K) * U 0 + ((c2 * g0) : K) * U 7 + (((-2) * c2 * g0 * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p3 U hU, p4 U hU, p5 U hU, p9 U hU, p11 U hU, p12 U hU, p13 U hU] at hid
    have hz : ((c2 * (g0 ^ 2) * (g1 ^ 2)) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero 2 hn1)) (pow_ne_zero 2 hn3)) using 1 <;> ring)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2, hn3]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (g0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b11_line (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) (hn3 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2 * g1 * (1 / (g0 + g1))) ((-1) * c2 * g0 * (1 / (g0 + g1))) c2 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b11_closure c2 g0 g1 hn0 hn1 hn2 hn3 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/12; certificate codimension 1. -/
theorem s01US_Z11_b12_closure (c1 c2 g1 : K) (hn0 : (c1 + c2) ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((19 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_19, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((19 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        ((c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 6 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 7 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_19, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, ((c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 6 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 7 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((3 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((19 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K)), ((20 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) =
        ((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, ((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((g1 * (c2 ^ 2)) : K)), ((3 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), ((c2 * g1) : K)), ((3 : Fin 26), (((c1 * g1) + (c2 * g1)) : K)), ((4 : Fin 26), (((c1 * g1) + (c2 * g1)) : K)), ((25 : Fin 26), (((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((c2 * g1) : K)), ((3 : Fin 26), (((c1 * g1) + (c2 * g1)) : K)), ((4 : Fin 26), (((c1 * g1) + (c2 * g1)) : K)), ((25 : Fin 26), (((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) : K))]) =
        ((c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, ((c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), ((c2 * g1) : K)), ((3 : Fin 26), (((c1 * g1) + (c2 * g1)) : K)), ((4 : Fin 26), (((c1 * g1) + (c2 * g1)) : K)), ((25 : Fin 26), (((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2)) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        (((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * c1 * c2 * g1) : K)), ((2 : Fin 26), ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K)), ((4 : Fin 26), ((((-1) * g1 * (c1 ^ 2)) + ((-1) * g1 * (c2 ^ 2)) + ((-2) * c1 * c2 * g1)) : K)), ((21 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_4, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) =
        ((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_4, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, ((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), ((c1 * c2 * g1) : K)), ((2 : Fin 26), (((g1 * (c2 ^ 2)) + (c1 * c2 * g1)) : K)), ((4 : Fin 26), (((g1 * (c1 ^ 2)) + (c1 * c2 * g1)) : K)), ((24 : Fin 26), (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (((-1) * g1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p13 : ∀ U ∈ W, (((-1) * g1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : ((g1 * (c2 ^ 3) * (c1 + c2)) : K) * (U 0 - (U 14 * (0))) =
        (((c2 ^ 2) + ((-1) * c1 * c2)) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + (((c1 * (c2 ^ 2)) + ((-1) * c2 * (c1 ^ 2))) : K) * (((c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K) * U 11) + (((c1 ^ 2) + ((-1) * (c2 ^ 2))) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + (((c1 ^ 2) + (c1 * c2)) : K) * (((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : ((g1 * (c2 ^ 3) * (c1 + c2)) : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn2 (pow_ne_zero 3 hn1)) hn0) using 1 <;> ring)
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU] at hid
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
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : (((c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 5 - (U 14 * (0))) =
        ((c1 * c2) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + ((c2 * (c1 ^ 2)) : K) * (((c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K) * U 11) + (((c2 ^ 2) + ((-1) * (c1 ^ 2))) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + ((((-1) * (c1 ^ 2)) + ((-1) * c1 * c2)) : K) * (((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : (((c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (pow_ne_zero 3 hn1) (pow_ne_zero 2 hn0)) using 1 <;> ring)
  · change U 6 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (1 : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p12 U hU, p13 U hU] at hid
    have hz : (1 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((c2 * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * (((c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 6 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 7 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 11) + (((-1) * c1) : K) * (((c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K) * U 11) + ((((-1) * (c2 ^ 3)) + ((-1) * c2 * (c1 ^ 2)) + ((-2) * c1 * (c2 ^ 2))) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + ((((-1) * (c2 ^ 3)) + ((-1) * c2 * (c1 ^ 2)) + ((-2) * c1 * (c2 ^ 2))) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU, p5 U hU, p12 U hU, p13 U hU] at hid
    have hz : ((c2 * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero hn1 (pow_ne_zero 2 hn0)) using 1 <;> ring)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((g1 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 11 - (U 14 * (0))) =
        (((c2 ^ 2) + ((-1) * c1 * c2)) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + ((((-1) * (c2 ^ 3)) + ((-1) * c2 * (c1 ^ 2))) : K) * (((c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K) * U 11) + (((c1 ^ 2) + ((-1) * (c2 ^ 2))) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + (((c1 ^ 2) + (c1 * c2)) : K) * (((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : ((g1 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn2 (pow_ne_zero 3 hn1)) (pow_ne_zero 2 hn0)) using 1 <;> ring)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((g1 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 12 - (U 14 * (0))) =
        ((c1 * c2) : K) * (((g1 * (c2 ^ 2)) : K) * U 0 + (((c2 ^ 3) + (c2 * (c1 ^ 2)) + (2 * c1 * (c2 ^ 2))) : K) * U 5 + (((c1 * g1 * (c2 ^ 2)) + (c2 * g1 * (c1 ^ 2))) : K) * U 11) + ((c2 * (c1 ^ 2)) : K) * (((c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 2)) + ((-1) * c1 * c2 * g1)) : K) * U 11) + ((((-1) * (c1 ^ 2)) + ((-1) * c1 * c2)) : K) * ((((-1) * c1 * c2 * g1) : K) * U 0 + (((c2 ^ 3) + (c1 * (c2 ^ 2))) : K) * U 5 + ((((-1) * c1 * g1 * (c2 ^ 2)) + ((-1) * c2 * g1 * (c1 ^ 2))) : K) * U 12) + ((((-1) * (c1 ^ 2)) + ((-1) * (c2 ^ 2)) + ((-2) * c1 * c2)) : K) * (((c1 * c2 * g1) : K) * U 0 + ((((-1) * g1 * (c2 ^ 3)) + (c2 * g1 * (c1 ^ 2))) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : ((g1 * (c2 ^ 3) * ((c1 ^ 2) + (c2 ^ 2) + (2 * c1 * c2))) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (by
      convert (mul_ne_zero (mul_ne_zero hn2 (pow_ne_zero 3 hn1)) (pow_ne_zero 2 hn0)) using 1 <;> ring)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (g1 : K) * (U 13 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (g1 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b12_line (c1 c2 g1 : K) (hn0 : (c1 + c2) ≠ 0) (hn1 : c2 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu (((-1) * c1) + ((-1) * c2)) c1 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b12_closure c1 c2 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/13; certificate codimension 1. -/
theorem s01US_Z11_b13_closure (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
        (1 : K) * U 2 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 2 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((7 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_4, s01ColN_1_19, s01ColN_1_20, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K)), ((21 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 + (c2 : K) * U 6 + (c2 : K) * U 7 + ((c2 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_4, s01ColN_0_19, s01ColN_0_20, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (c2 : K) * U 5 + (c2 : K) * U 6 + (c2 : K) * U 7 + ((c2 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((3 : Fin 26), ((g0 * g1) : K)), ((19 : Fin 26), (((-1) * c2 * g0) : K)), ((20 : Fin 26), (((-1) * c2 * g0) : K)), ((25 : Fin 26), ((c2 * g1) : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_19, s01ColN_1_20, s01ColN_1_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((3 : Fin 26), ((g0 * g1) : K)), ((19 : Fin 26), (((-1) * c2 * g0) : K)), ((20 : Fin 26), (((-1) * c2 * g0) : K)), ((25 : Fin 26), ((c2 * g1) : K))]) =
        (((-1) * c2 * g0) : K) * U 6 + (((-1) * c2 * g0) : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_19, s01ColN_0_20, s01ColN_0_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * c2 * g0) : K) * U 6 + (((-1) * c2 * g0) : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), ((g0 * g1) : K)), ((19 : Fin 26), (((-1) * c2 * g0) : K)), ((20 : Fin 26), (((-1) * c2 * g0) : K)), ((25 : Fin 26), ((c2 * g1) : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_4, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 + ((c2 * g0) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_4, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (c2 : K) * U 5 + ((c2 * g0) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((2 : Fin 26), (g0 : K)), ((4 : Fin 26), ((g1 + ((-1) * g0)) : K)), ((21 : Fin 26), (((-1) * c2) : K)), ((22 : Fin 26), (c2 : K)), ((23 : Fin 26), (c2 : K)), ((25 : Fin 26), (c2 : K))]) =
        (1 : K) * ((c2 : K) * U 5 + (c2 : K) * U 6 + (c2 : K) * U 7 + ((c2 * g1) : K) * U 11) := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21, s01ColN_2_22, s01ColN_2_23, s01ColN_2_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((2 : Fin 26), (g0 : K)), ((4 : Fin 26), ((g1 + ((-1) * g0)) : K)), ((21 : Fin 26), (((-1) * c2) : K)), ((22 : Fin 26), (c2 : K)), ((23 : Fin 26), (c2 : K)), ((25 : Fin 26), (c2 : K))]) =
        (((-1) * c2) : K) * U 5 + (((-2) * c2 * g0) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21, s01ColN_0_22, s01ColN_0_23, s01ColN_0_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, (((-1) * c2) : K) * U 5 + (((-2) * c2 * g0) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (g0 : K)), ((4 : Fin 26), ((g1 + ((-1) * g0)) : K)), ((21 : Fin 26), (((-1) * c2) : K)), ((22 : Fin 26), (c2 : K)), ((23 : Fin 26), (c2 : K)), ((25 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        rw [src10]
        rw [p4 U' hU']
        ring) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (g0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p13 : ∀ U ∈ W, (g0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p0 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 1 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 2 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 2 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 2) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 2 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 3 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : (c2 : K) * (U 5 - (U 14 * (0))) =
        (2 : K) * ((c2 : K) * U 5 + ((c2 * g0) : K) * U 12) + (1 : K) * ((((-1) * c2) : K) * U 5 + (((-2) * c2 * g0) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU, p10 U hU] at hid
    have hz : (c2 : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 6 - (U 14 * (0))) =
        (g0 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * g1) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p12 U hU, p13 U hU] at hid
    have hz : (g0 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((c2 * g0) : K) * (U 7 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * c2 * g0) : K) * U 6 + (((-1) * c2 * g0) : K) * U 7) + (((-1) * c2 * g0) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + ((c2 * g1) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU, p12 U hU, p13 U hU] at hid
    have hz : ((c2 * g0) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((c2 * g0 * g1) : K) * (U 11 - (U 14 * (0))) =
        (g0 : K) * ((c2 : K) * U 5 + (c2 : K) * U 6 + (c2 : K) * U 7 + ((c2 * g1) : K) * U 11) + (1 : K) * ((((-1) * c2 * g0) : K) * U 6 + (((-1) * c2 * g0) : K) * U 7) + (((-2) * g0) : K) * ((c2 : K) * U 5 + ((c2 * g0) : K) * U 12) + (((-1) * g0) : K) * ((((-1) * c2) : K) * U 5 + (((-2) * c2 * g0) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : ((c2 * g0 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((c2 * g0) : K) * (U 12 - (U 14 * (0))) =
        ((-1) : K) * ((c2 : K) * U 5 + ((c2 * g0) : K) * U 12) + ((-1) : K) * ((((-1) * c2) : K) * U 5 + (((-2) * c2 * g0) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU, p10 U hU] at hid
    have hz : ((c2 * g0) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (g0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b13_line (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b13_closure c2 g0 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/14; certificate codimension 1. -/
theorem s01US_Z11_b14_closure (c2 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_4, s01ColN_1_19, s01ColN_1_20, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K)), ((21 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 + (c2 : K) * U 6 + (c2 : K) * U 7 + ((c2 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_4, s01ColN_0_19, s01ColN_0_20, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (c2 : K) * U 5 + (c2 : K) * U 6 + (c2 : K) * U 7 + ((c2 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K)), ((25 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_19, s01ColN_1_20, s01ColN_1_25]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K)), ((25 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 6 + (c2 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_19, s01ColN_0_20, s01ColN_0_25]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (c2 : K) * U 6 + (c2 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K)), ((25 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_4, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 + (((-1) * c2 * g1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_4, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (c2 : K) * U 5 + (((-1) * c2 * g1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K)), ((24 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), ((2 * g1) : K)), ((21 : Fin 26), (((-1) * c2) : K)), ((22 : Fin 26), (c2 : K)), ((23 : Fin 26), (c2 : K)), ((25 : Fin 26), (c2 : K))]) =
        (1 : K) * ((c2 : K) * U 5 + (c2 : K) * U 6 + (c2 : K) * U 7 + ((c2 * g1) : K) * U 11) := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21, s01ColN_2_22, s01ColN_2_23, s01ColN_2_25]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), ((2 * g1) : K)), ((21 : Fin 26), (((-1) * c2) : K)), ((22 : Fin 26), (c2 : K)), ((23 : Fin 26), (c2 : K)), ((25 : Fin 26), (c2 : K))]) =
        (((-1) * c2) : K) * U 5 + ((2 * c2 * g1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21, s01ColN_0_22, s01ColN_0_23, s01ColN_0_25]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (((-1) * c2) : K) * U 5 + ((2 * c2 * g1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), ((2 * g1) : K)), ((21 : Fin 26), (((-1) * c2) : K)), ((22 : Fin 26), (c2 : K)), ((23 : Fin 26), (c2 : K)), ((25 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        rw [src10]
        rw [p4 U' hU']
        ring) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (((-1) * g1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1]
    <;> ring
  have p13 : ∀ U ∈ W, (((-1) * g1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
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
    rw [p6 U hU] at hid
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
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : (c2 : K) * (U 5 - (U 14 * (0))) =
        (2 : K) * ((c2 : K) * U 5 + (((-1) * c2 * g1) : K) * U 12) + (1 : K) * ((((-1) * c2) : K) * U 5 + ((2 * c2 * g1) : K) * U 12) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU, p10 U hU] at hid
    have hz : (c2 : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (1 : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p12 U hU, p13 U hU] at hid
    have hz : (1 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 7 - (U 14 * (0)) = 0
    have hid : (c2 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((c2 : K) * U 6 + (c2 : K) * U 7) + (((-1) * c2) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * c2) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p5 U hU, p12 U hU, p13 U hU] at hid
    have hz : (c2 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((c2 * g1) : K) * (U 11 - (U 14 * (0))) =
        (1 : K) * ((c2 : K) * U 5 + (c2 : K) * U 6 + (c2 : K) * U 7 + ((c2 * g1) : K) * U 11) + ((-1) : K) * ((c2 : K) * U 6 + (c2 : K) * U 7) + ((-2) : K) * ((c2 : K) * U 5 + (((-1) * c2 * g1) : K) * U 12) + ((-1) : K) * ((((-1) * c2) : K) * U 5 + ((2 * c2 * g1) : K) * U 12) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU, p10 U hU] at hid
    have hz : ((c2 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((c2 * g1) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * ((c2 : K) * U 5 + (((-1) * c2 * g1) : K) * U 12) + (1 : K) * ((((-1) * c2) : K) * U 5 + ((2 * c2 * g1) : K) * U 12) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU, p10 U hU] at hid
    have hz : ((c2 * g1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (g1 : K) * (U 13 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (g1 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b14_line (c2 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 ((-1) * c2) c2 0 0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b14_closure c2 g1 hn0 hn1 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/15; certificate codimension 1. -/
theorem s01US_Z11_b15_closure (c1 g0 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (g1 : K)), ((19 : Fin 26), (c1 : K)), ((20 : Fin 26), (c1 : K)), ((21 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_19, s01ColN_1_20, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((19 : Fin 26), (c1 : K)), ((20 : Fin 26), (c1 : K)), ((21 : Fin 26), (c1 : K))]) =
        (g1 : K) * U 0 + (c1 : K) * U 5 + (c1 : K) * U 6 + (c1 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_19, s01ColN_0_20, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, (g1 : K) * U 0 + (c1 : K) * U 5 + (c1 : K) * U 6 + (c1 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((19 : Fin 26), (c1 : K)), ((20 : Fin 26), (c1 : K)), ((21 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
        (1 : K) * U 9 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (1 : K) * U 9 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((17 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
        (1 : K) * U 8 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 8 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((18 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_21, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) =
        (g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_21, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p7 : ∀ U ∈ W, (g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((2 : Fin 26), (g1 : K)), ((21 : Fin 26), (c1 : K)), ((24 : Fin 26), (c1 : K))]) (fun U' hU' ↦ by
        exact src7 _) U hU
    rwa [dst7] at ht
  have src8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((1 : Fin 26), (((g1 ^ 2) + (2 * g0 * g1)) : K)), ((2 : Fin 26), (((g1 ^ 2) + (g0 * g1)) : K)), ((3 : Fin 26), ((g1 ^ 2) : K)), ((21 : Fin 26), ((c1 * g0) : K)), ((22 : Fin 26), ((c1 * g1) : K)), ((23 : Fin 26), ((c1 * g1) : K)), ((25 : Fin 26), ((c1 * g1) : K))]) =
        (g1 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (c1 : K) * U 6 + (c1 : K) * U 7) := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_1, s01ColN_2_2, s01ColN_2_3, s01ColN_2_21, s01ColN_2_22, s01ColN_2_23, s01ColN_2_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((g1 ^ 2) + (2 * g0 * g1)) : K)), ((2 : Fin 26), (((g1 ^ 2) + (g0 * g1)) : K)), ((3 : Fin 26), ((g1 ^ 2) : K)), ((21 : Fin 26), ((c1 * g0) : K)), ((22 : Fin 26), ((c1 * g1) : K)), ((23 : Fin 26), ((c1 * g1) : K)), ((25 : Fin 26), ((c1 * g1) : K))]) =
        (((g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c1 * g0) : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_3, s01ColN_0_21, s01ColN_0_22, s01ColN_0_23, s01ColN_0_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p8 : ∀ U ∈ W, (((g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c1 * g0) : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((1 : Fin 26), (((g1 ^ 2) + (2 * g0 * g1)) : K)), ((2 : Fin 26), (((g1 ^ 2) + (g0 * g1)) : K)), ((3 : Fin 26), ((g1 ^ 2) : K)), ((21 : Fin 26), ((c1 * g0) : K)), ((22 : Fin 26), ((c1 * g1) : K)), ((23 : Fin 26), ((c1 * g1) : K)), ((25 : Fin 26), ((c1 * g1) : K))]) (fun U' hU' ↦ by
        rw [src8]
        rw [p3 U' hU']
        ring) U hU
    rwa [dst8] at ht
  have src9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_3]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (g0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (g0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((1 : Fin 26), ((((-1) * g0) + ((-1) * g1)) : K)), ((2 : Fin 26), (((-1) * g1) : K)), ((22 : Fin 26), (((-1) * c1) : K)), ((24 : Fin 26), (((-1) * c1) : K))]) =
        ((-1) : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (c1 : K) * U 6 + (c1 : K) * U 7) + (1 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12) := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_1, s01ColN_3_2, s01ColN_3_22, s01ColN_3_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), ((((-1) * g0) + ((-1) * g1)) : K)), ((2 : Fin 26), (((-1) * g1) : K)), ((22 : Fin 26), (((-1) * c1) : K)), ((24 : Fin 26), (((-1) * c1) : K))]) =
        ((((-1) * g0) + ((-1) * g1)) : K) * U 0 + (((c1 * g0) + (c1 * g1)) : K) * U 11 + ((c1 * g0) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_2, s01ColN_0_22, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p13 : ∀ U ∈ W, ((((-1) * g0) + ((-1) * g1)) : K) * U 0 + (((c1 * g0) + (c1 * g1)) : K) * U 11 + ((c1 * g0) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((1 : Fin 26), ((((-1) * g0) + ((-1) * g1)) : K)), ((2 : Fin 26), (((-1) * g1) : K)), ((22 : Fin 26), (((-1) * c1) : K)), ((24 : Fin 26), (((-1) * c1) : K))]) (fun U' hU' ↦ by
        rw [src13]
        rw [p3 U' hU', p7 U' hU']
        ring) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU] at hid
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
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : ((c1 * g0) : K) * (U 5 - (U 14 * (0))) =
        (1 : K) * ((((g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c1 * g0) : K) * U 5) + ((((-1) * (g1 ^ 2)) + ((-2) * g0 * g1)) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU, p9 U hU] at hid
    have hz : ((c1 * g0) : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 6 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 6 - (U 14 * (0))) =
        (g0 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * g1) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU, p12 U hU] at hid
    have hz : (g0 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((c1 * g0) : K) * (U 7 - (U 14 * (0))) =
        (g0 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (c1 : K) * U 6 + (c1 : K) * U 7) + ((-1) : K) * ((((g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c1 * g0) : K) * U 5) + (((g1 ^ 2) + (g0 * g1)) : K) * ((1 : K) * U 0) + (((-1) * c1 * g0) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + ((c1 * g1) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU, p8 U hU, p9 U hU, p11 U hU, p12 U hU] at hid
    have hz : ((c1 * g0) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p5 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((c1 * (g0 + g1)) : K) * (U 11 - (U 14 * (0))) =
        ((g0 + g1) : K) * ((1 : K) * U 0) + (((-1) * c1) : K) * ((g0 : K) * U 13) + (1 : K) * (((((-1) * g0) + ((-1) * g1)) : K) * U 0 + (((c1 * g0) + (c1 * g1)) : K) * U 11 + ((c1 * g0) : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU, p12 U hU, p13 U hU] at hid
    have hz : ((c1 * (g0 + g1)) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((c1 * g0 * (g0 + g1)) : K) * (U 12 - (U 14 * (0))) =
        (g0 : K) * ((g1 : K) * U 0 + (c1 : K) * U 5 + (((c1 * g0) + (c1 * g1)) : K) * U 12) + ((-1) : K) * ((((g1 ^ 2) + (2 * g0 * g1)) : K) * U 0 + ((c1 * g0) : K) * U 5) + (((g1 ^ 2) + (g0 * g1)) : K) * ((1 : K) * U 0) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU, p8 U hU, p9 U hU] at hid
    have hz : ((c1 * g0 * (g0 + g1)) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p12 U hU] at hid
    have hz : (g0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b15_line (c1 g0 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : (g0 + g1) ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c1) c1 0 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b15_closure c1 g0 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/16; certificate codimension 2. -/
theorem s01US_Z11_b16_closure (c1 g1 : K) (hn0 : c1 ≠ 0) (hn1 : g1 ≠ 0) :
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

/-- Chart Z11/17; certificate codimension 1. -/
theorem s01US_Z11_b17_closure (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
        (1 : K) * U 3 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_8]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p1 : ∀ U ∈ W, (1 : K) * U 3 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((8 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src1 _) U hU
    rwa [dst1] at ht
  have src2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
        (1 : K) * U 4 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_9]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p2 : ∀ U ∈ W, (1 : K) * U 4 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((9 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src2 _) U hU
    rwa [dst2] at ht
  have src3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_19, s01ColN_1_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 6 + (c2 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_19, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p3 : ∀ U ∈ W, (c2 : K) * U 6 + (c2 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) =
        (g1 : K) * U 0 + (c2 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p4 : ∀ U ∈ W, (g1 : K) * U 0 + (c2 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (((-1) * g0) : K)), ((3 : Fin 26), (((-1) * g0) : K)), ((4 : Fin 26), (((-1) * g0) : K)), ((25 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (((-1) * g0) : K)), ((3 : Fin 26), (((-1) * g0) : K)), ((4 : Fin 26), (((-1) * g0) : K)), ((25 : Fin 26), (c2 : K))]) =
        (((-1) * g0) : K) * U 0 + ((c2 * g0) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_25]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p5 : ∀ U ∈ W, (((-1) * g0) : K) * U 0 + ((c2 * g0) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (((-1) * g0) : K)), ((3 : Fin 26), (((-1) * g0) : K)), ((4 : Fin 26), (((-1) * g0) : K)), ((25 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p9 : ∀ U ∈ W, (c2 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) =
        ((c2 * g0) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_24]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p10 : ∀ U ∈ W, ((c2 * g0) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (g0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1, hn2]
    <;> ring
  have p13 : ∀ U ∈ W, (g0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (g1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((g1 : K) * U 0 + (c2 : K) * U 5) + ((-1) : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU, p9 U hU] at hid
    have hz : (g1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn2
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p6 U hU] at hid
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
    have hid : (1 : K) * (U 3 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 3) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p1 U hU] at hid
    have hz : (1 : K) * (U 3 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 4 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 4 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 4) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p2 U hU] at hid
    have hz : (1 : K) * (U 4 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 5 - (U 14 * (0)) = 0
    have hid : (c2 : K) * (U 5 - (U 14 * (0))) =
        (1 : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (c2 : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 6 - (U 14 * (0))) =
        (g0 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * g1) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p12 U hU, p13 U hU] at hid
    have hz : (g0 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 7 - (U 14 * (0)) = 0
    have hid : ((c2 * g0) : K) * (U 7 - (U 14 * (0))) =
        (g0 : K) * ((c2 : K) * U 6 + (c2 : K) * U 7) + (((-1) * c2 * g0) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + ((c2 * g1) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p3 U hU, p12 U hU, p13 U hU] at hid
    have hz : ((c2 * g0) : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((c2 * g0 * g1) : K) * (U 11 - (U 14 * (0))) =
        (g0 : K) * ((g1 : K) * U 0 + (c2 : K) * U 5) + (g1 : K) * ((((-1) * g0) : K) * U 0 + ((c2 * g0) : K) * U 11) + (((-1) * g0) : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU] at hid
    have hz : ((c2 * g0 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero hn0 hn1) hn2)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((c2 * g0) : K) * (U 12 - (U 14 * (0))) =
        (1 : K) * (((c2 * g0) : K) * U 12) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p10 U hU] at hid
    have hz : ((c2 * g0) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (g0 : K) * (U 13 - (U 14 * (0))) =
        (1 : K) * ((g0 : K) * U 13) := by
      field_simp [hn0, hn1, hn2]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (g0 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b17_line (c2 g0 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g0 ≠ 0) (hn2 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b17_closure c2 g0 g1 hn0 hn1 hn2 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/18; certificate codimension 1. -/
theorem s01US_Z11_b18_closure (c2 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0, hn1]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0, hn1]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0, hn1]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_3, s01ColN_1_19, s01ColN_1_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 6 + (c2 : K) * U 7 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_3, s01ColN_0_19, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p3 : ∀ U ∈ W, (c2 : K) * U 6 + (c2 : K) * U 7 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((3 : Fin 26), (((-1) * g1) : K)), ((19 : Fin 26), (c2 : K)), ((20 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src3 _) U hU
    rwa [dst3] at ht
  have src4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) =
        (g1 : K) * U 0 + (c2 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p4 : ∀ U ∈ W, (g1 : K) * U 0 + (c2 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src4 _) U hU
    rwa [dst4] at ht
  have src5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 1 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((4 : Fin 26), (g1 : K)), ((25 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1, s01ColN_1_3, s01ColN_1_4, s01ColN_1_25]
    field_simp [hn0, hn1]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((4 : Fin 26), (g1 : K)), ((25 : Fin 26), (c2 : K))]) =
        (g1 : K) * U 0 + (((-1) * c2 * g1) : K) * U 11 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_1, s01ColN_0_3, s01ColN_0_4, s01ColN_0_25]
    field_simp [hn0, hn1]
    <;> ring
  have p5 : ∀ U ∈ W, (g1 : K) * U 0 + (((-1) * c2 * g1) : K) * U 11 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 1 (by decide)
      (sparseVec [((1 : Fin 26), (g1 : K)), ((3 : Fin 26), (g1 : K)), ((4 : Fin 26), (g1 : K)), ((25 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src5 _) U hU
    rwa [dst5] at ht
  have src6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0, hn1]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
        (1 : K) * U 1 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_6]
    field_simp [hn0, hn1]
    <;> ring
  have p6 : ∀ U ∈ W, (1 : K) * U 1 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((6 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src6 _) U hU
    rwa [dst6] at ht
  have src7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0, hn1]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0, hn1]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_4, s01ColN_2_21]
    field_simp [hn0, hn1]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) =
        (c2 : K) * U 5 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_4, s01ColN_0_21]
    field_simp [hn0, hn1]
    <;> ring
  have p9 : ∀ U ∈ W, (c2 : K) * U 5 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (((-1) * g1) : K)), ((4 : Fin 26), (((-1) * g1) : K)), ((21 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 2 (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_2, s01ColN_2_24]
    field_simp [hn0, hn1]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) =
        (((-1) * c2 * g1) : K) * U 12 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_2, s01ColN_0_24]
    field_simp [hn0, hn1]
    <;> ring
  have p10 : ∀ U ∈ W, (((-1) * c2 * g1) : K) * U 12 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 2 (by decide)
      (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c2 : K))]) (fun U' hU' ↦ by
        exact src10 _) U hU
    rwa [dst10] at ht
  have src11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0, hn1]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0, hn1]
    <;> ring
  have dst12 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
        (1 : K) * U 6 + (g1 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_20]
    field_simp [hn0, hn1]
    <;> ring
  have p12 : ∀ U ∈ W, (1 : K) * U 6 + (g1 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((20 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src12 _) U hU
    rwa [dst12] at ht
  have src13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0, hn1]
    <;> ring
  have dst13 (U : Fin 15 → K) :
      s03Pair U (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (((-1) * g1) : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0, hn1]
    <;> ring
  have p13 : ∀ U ∈ W, (((-1) * g1) : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src13 _) U hU
    rwa [dst13] at ht
  intro U hU r
  fin_cases r
  · change U 0 - (U 14 * (0)) = 0
    have hid : (g1 : K) * (U 0 - (U 14 * (0))) =
        (1 : K) * ((g1 : K) * U 0 + (c2 : K) * U 5) + ((-1) : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU, p9 U hU] at hid
    have hz : (g1 : K) * (U 0 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 1 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 1 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 1) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p6 U hU] at hid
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
    have hid : (c2 : K) * (U 5 - (U 14 * (0))) =
        (1 : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (c2 : K) * (U 5 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 6 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 6 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (1 : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p12 U hU, p13 U hU] at hid
    have hz : (1 : K) * (U 6 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 7 - (U 14 * (0)) = 0
    have hid : (c2 : K) * (U 7 - (U 14 * (0))) =
        (1 : K) * ((c2 : K) * U 6 + (c2 : K) * U 7) + (((-1) * c2) : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * c2) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p3 U hU, p12 U hU, p13 U hU] at hid
    have hz : (c2 : K) * (U 7 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 8 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 8 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 8) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p8 U hU] at hid
    have hz : (1 : K) * (U 8 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 9 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 9 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 9) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p7 U hU] at hid
    have hz : (1 : K) * (U 9 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 10 - (U 14 * (0)) = 0
    have hid : (1 : K) * (U 10 - (U 14 * (0))) =
        (1 : K) * ((1 : K) * U 10) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (1 : K) * (U 10 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left one_ne_zero
  · change U 11 - (U 14 * (0)) = 0
    have hid : ((c2 * g1) : K) * (U 11 - (U 14 * (0))) =
        (1 : K) * ((g1 : K) * U 0 + (c2 : K) * U 5) + ((-1) : K) * ((g1 : K) * U 0 + (((-1) * c2 * g1) : K) * U 11) + ((-1) : K) * ((c2 : K) * U 5) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p4 U hU, p5 U hU, p9 U hU] at hid
    have hz : ((c2 * g1) : K) * (U 11 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 12 - (U 14 * (0)) = 0
    have hid : ((c2 * g1) : K) * (U 12 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * c2 * g1) : K) * U 12) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p10 U hU] at hid
    have hz : ((c2 * g1) : K) * (U 12 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn0 hn1)
  · change U 13 - (U 14 * (0)) = 0
    have hid : (g1 : K) * (U 13 - (U 14 * (0))) =
        ((-1) : K) * ((((-1) * g1) : K) * U 13) := by
      field_simp [hn0, hn1]
      <;> ring
    rw [p13 U hU] at hid
    have hz : (g1 : K) * (U 13 - (U 14 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn1
  · change U 14 - (U 14 * (1)) = 0
    ring

/-- Line form of the rank-fourteen closure certificate. -/
theorem s01US_Z11_b18_line (c2 g1 : K) (hn0 : c2 ≠ 0) (hn1 : g1 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu ((-1) * c2) 0 c2 0 0 0 0 0 0 0 ((-1) * g1) g1) W → ∀ U ∈ W, ∃ t : K, U = t • ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] := by
  intro W hW U hU
  refine ⟨U 14, ?_⟩
  funext r
  have hr := s01US_Z11_b18_closure c2 g1 hn0 hn1 W hW U hU r
  change U r = U 14 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] r)
  exact sub_eq_zero.mp hr

/-- Chart Z11/19; certificate codimension 3. -/
theorem s01US_Z11_b19_closure (g0 g1 : K) (hn0 : g0 ≠ 0) :
    ∀ W : Set (Fin 15 → K), RLDualInv ({0, 1} : Finset (Fin 5)) Finset.univ
      (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) W → ∀ U ∈ W, ∀ r : Fin 15,
        U r - (U 5 * (![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] r) + U 11 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0] r) + U 12 * (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0] r)) = 0 := by
  intro W hW
  have src0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((1 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_1]
    field_simp [hn0]
    <;> ring
  have dst0 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((1 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((7 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_7]
    field_simp [hn0]
    <;> ring
  have dst1 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((7 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((8 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_8]
    field_simp [hn0]
    <;> ring
  have dst2 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((8 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 1 (sparseVec [((9 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_1_9]
    field_simp [hn0]
    <;> ring
  have dst3 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((9 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((6 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_6]
    field_simp [hn0]
    <;> ring
  have dst4 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((6 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((17 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_17]
    field_simp [hn0]
    <;> ring
  have dst5 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((17 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 2 (sparseVec [((18 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_2_18]
    field_simp [hn0]
    <;> ring
  have dst6 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((18 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((16 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_16]
    field_simp [hn0]
    <;> ring
  have dst7 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((16 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((20 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_20]
    field_simp [hn0]
    <;> ring
  have dst8 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((20 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 3 (sparseVec [((23 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_3_23]
    field_simp [hn0]
    <;> ring
  have dst9 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((23 : Fin 26), (1 : K))]) =
        (g0 : K) * U 13 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_23]
    field_simp [hn0]
    <;> ring
  have p9 : ∀ U ∈ W, (g0 : K) * U 13 = 0 := by
    intro U hU
    have ht := hW 0 (by decide) 3 (by decide)
      (sparseVec [((23 : Fin 26), (1 : K))]) (fun U' hU' ↦ by
        exact src9 _) U hU
    rwa [dst9] at ht
  have src10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 4 (sparseVec [((19 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_19]
    field_simp [hn0]
    <;> ring
  have dst10 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((19 : Fin 26), (1 : K))]) =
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
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 4 (sparseVec [((22 : Fin 26), (1 : K))]) =
        0 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_4_22]
    field_simp [hn0]
    <;> ring
  have dst11 (U : Fin 15 → K) :
      s03Pair U (s01Nu 0 0 0 0 0 0 0 0 0 0 g0 g1) 0 (sparseVec [((22 : Fin 26), (1 : K))]) =
        (g0 : K) * U 14 := by
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s01ColN_0_22]
    field_simp [hn0]
    <;> ring
  have p11 : ∀ U ∈ W, (g0 : K) * U 14 = 0 := by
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
    have hid : (g0 : K) * (U 6 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (g0 : K) * ((1 : K) * U 6 + (g1 : K) * U 13) + (((-1) * g1) : K) * ((g0 : K) * U 13) := by
      field_simp [hn0]
      <;> ring
    rw [p8 U hU, p9 U hU] at hid
    have hz : (g0 : K) * (U 6 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 7 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (g0 : K) * (U 7 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (g0 : K) * ((1 : K) * U 7 + (g1 : K) * U 14) + (((-1) * g1) : K) * ((g0 : K) * U 14) := by
      field_simp [hn0]
      <;> ring
    rw [p10 U hU, p11 U hU] at hid
    have hz : (g0 : K) * (U 7 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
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
    have hid : (g0 : K) * (U 13 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((g0 : K) * U 13) := by
      field_simp [hn0]
      <;> ring
    rw [p9 U hU] at hid
    have hz : (g0 : K) * (U 13 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0
  · change U 14 - (U 5 * (0) + U 11 * (0) + U 12 * (0)) = 0
    have hid : (g0 : K) * (U 14 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) =
        (1 : K) * ((g0 : K) * U 14) := by
      field_simp [hn0]
      <;> ring
    rw [p11 U hU] at hid
    have hz : (g0 : K) * (U 14 - (U 5 * (0) + U 11 * (0) + U 12 * (0))) = 0 := by simpa using hid
    exact (mul_eq_zero.mp hz).resolve_left hn0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
