/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12Tab

/-!
# Sing cell `{1,2}`: dual closure certificates, chart `B1p1`, part 19

Data and uniform proofs only.
-/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.setOption false
set_option maxHeartbeats 1600000

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [CharZero K]

theorem s12_cert_B1p1_156 (g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03NoInv ({0, 1, 2, 3, 4} : Finset (Fin 5)) (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) ((g1 * r0)) ((g2 * r0)) g1 g2) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 2 (by decide) (sparseVec [((5 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_5]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_5] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (((g1 * r0 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((2 : Fin 26), ((g1 * g2 * r0) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((6 : Fin 26), ((r2 * (g1 ^ 2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_4, s12ColN_4_6] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 1 + ((((-1) * g1 * r0 * r2 * (g2 ^ 2)) + ((-1) * g2 * r0 * r2 * (g1 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((((-1) * r1 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0) + ((-1) * g1 * g2 * r1)) : K)), ((2 : Fin 26), ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K)), ((4 : Fin 26), ((((-1) * r0 * (g1 ^ 2)) + ((-1) * r0 * (g2 ^ 2)) + ((-2) * g1 * g2 * r0)) : K)), ((8 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K)), ((9 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_8, s12ColN_2_9]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_4, s12ColN_4_8, s12ColN_4_9] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (((r2 * (g1 ^ 3)) + (g1 * r2 * (g2 ^ 2)) + (2 * g2 * r2 * (g1 ^ 2))) : K) * U 2 + (((g1 * r0 * r2 * (g2 ^ 3)) + (r0 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * r0 * (g2 ^ 2)) : K)), ((2 : Fin 26), ((((-1) * r1 * (g1 ^ 3)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r1 * (g2 ^ 2)) + ((-2) * g2 * r1 * (g1 ^ 2))) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + (2 * g1 * r0 * (g2 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * g1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r2 * (g1 ^ 2))) : K)), ((12 : Fin 26), (((r2 * (g1 ^ 3)) + (g1 * r2 * (g2 ^ 2)) + (2 * g2 * r2 * (g1 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_8, s12ColN_2_12]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_4, s12ColN_4_8, s12ColN_4_12] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (r2 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 2 (by decide) (sparseVec [((4 : Fin 26), (((-1) * r1) : K)), ((15 : Fin 26), (r2 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4, s12ColN_2_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_4, s12ColN_4_15] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (((r1 * r2 * (g1 ^ 4)) + (r1 * r2 * (g1 ^ 2) * (g2 ^ 2)) + (2 * g2 * r1 * r2 * (g1 ^ 3))) : K) * U 10 + (((g1 * r1 * r2 * (g2 ^ 4)) + (g2 * r1 * r2 * (g1 ^ 4)) + (r0 * r2 * (g1 ^ 2) * (g2 ^ 3)) + (r0 * r2 * (g1 ^ 3) * (g2 ^ 2)) + (3 * r1 * r2 * (g1 ^ 2) * (g2 ^ 3)) + (3 * r1 * r2 * (g1 ^ 3) * (g2 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (((g1 * r1 * (g2 ^ 3)) + (g2 * r1 * (g1 ^ 3)) + (r0 * (g1 ^ 2) * (g2 ^ 2)) + (2 * r1 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((2 : Fin 26), (((g1 * r1 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 3)) + (g2 * r1 * (g1 ^ 3)) + (r0 * (g1 ^ 2) * (g2 ^ 2)) + (2 * r1 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((4 : Fin 26), (((r1 * (g2 ^ 4)) + (g1 * r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 3)) + (g2 * r1 * (g1 ^ 3)) + (2 * r0 * (g1 ^ 2) * (g2 ^ 2)) + (3 * g1 * r1 * (g2 ^ 3)) + (3 * r1 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * g2 * r2 * (g1 ^ 3)) + ((-1) * r2 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((18 : Fin 26), (((r1 * r2 * (g1 ^ 4)) + (r1 * r2 * (g1 ^ 2) * (g2 ^ 2)) + (2 * g2 * r1 * r2 * (g1 ^ 3))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_8, s12ColN_2_18]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_4, s12ColN_4_8, s12ColN_4_18] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 8 + ((((-1) * g1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r2 * (g1 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (((-1) * g1 * g2) : K)), ((2 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K)), ((4 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * (g2 ^ 2)) + ((-2) * g1 * g2)) : K)), ((21 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_21]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_4, s12ColN_4_21] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 6 + (((g1 * r2 * (g2 ^ 2)) + (g2 * r2 * (g1 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2) : K)), ((2 : Fin 26), (((g1 ^ 2) + (g1 * g2)) : K)), ((4 : Fin 26), (((g2 ^ 2) + (g1 * g2)) : K)), ((24 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_4, s12ColN_4_24] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (((g1 * r0) + (g2 * r0)) : K) * U 0 + ((((-1) * r1 * r2 * (g1 ^ 2)) + ((-1) * r1 * r2 * (g2 ^ 2)) + ((-2) * g1 * g2 * r1 * r2)) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 4 (by decide) (sparseVec [((1 : Fin 26), (((g1 * r0) + (g2 * r0)) : K)), ((2 : Fin 26), ((g2 * r0) : K)), ((3 : Fin 26), (((g1 * r0) + (g2 * r0)) : K)), ((6 : Fin 26), ((g1 * r2) : K)), ((8 : Fin 26), (((g1 * r2) + (g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_6, s12ColN_4_8]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_3, s12ColN_2_6, s12ColN_2_8] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (((g1 * r2) + (g2 * r2)) : K) * U 3 + (((r1 * r2 * (g1 ^ 2)) + (g1 * g2 * r1 * r2)) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 4 (by decide) (sparseVec [((1 : Fin 26), (((-1) * g2 * r0) : K)), ((2 : Fin 26), (((-1) * g2 * r0) : K)), ((6 : Fin 26), (((-1) * g1 * r2) : K)), ((13 : Fin 26), (((g1 * r2) + (g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_6, s12ColN_4_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_6, s12ColN_2_13] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 9 + (g1 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 4 (by decide) (sparseVec [((19 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_19]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_19] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 4 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_22] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (((r0 * r2 * (g2 ^ 3)) + (g1 * r0 * r2 * (g2 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 1 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((3 : Fin 26), ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((7 : Fin 26), (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_3, s12ColN_1_4, s12ColN_1_7]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_3, s12ColN_4_4, s12ColN_4_7] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 1 (by decide) (sparseVec [((25 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_25]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_25] at key
    linear_combination key
  have p14 : ∀ U ∈ W, ((g2 * r0) : K) * U 0 + ((g2 * r2) : K) * U 3 + ((g1 * g2 * r0 * r2) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (((-1) * g1 * r0) : K)), ((3 : Fin 26), ((g2 * r0) : K)), ((11 : Fin 26), (((-1) * g1 * r2) : K)), ((13 : Fin 26), ((g2 * r2) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_3, s12ColN_2_11, s12ColN_2_13] at key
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
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 1 = 0 by linear_combination (1 : K) * q1 + (1 : K) * q2)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 2 = 0 by linear_combination (((-1) * g2) : K) * q1 + (1 : K) * q3)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 3 = 0 by linear_combination ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q0 + (g1 : K) * q8 + ((g1 + g2) : K) * q9)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show r2 * U 4 = 0 by linear_combination (1 : K) * q4)).resolve_left hf0)
    (by linear_combination (1 : K) * q13)
    ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 6 = 0 by linear_combination ((-1) : K) * q1 + (r0 : K) * q7)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf2) hf0) hf1))
    (by linear_combination (1 : K) * q11)
    ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (1 : K) * q1 + (r0 : K) * q6)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf2) hf0) hf1))
    ((mul_eq_zero.mp (show ((r1 * r2) * ((g1 + g2) ^ 2)) * U 9 = 0 by linear_combination ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q0 + (g1 : K) * q8 + (((r1 * r2 * (g1 ^ 2)) + (r1 * r2 * (g2 ^ 2)) + (2 * g1 * g2 * r1 * r2)) : K) * q10)).resolve_left (mul_ne_zero (mul_ne_zero hf3 hf0) (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show ((((r0 * r1) * r2) * (g1 ^ 2)) * ((g1 + g2) ^ 2)) * U 10 = 0 by linear_combination ((((-1) * r1 * (g1 ^ 2)) + ((-1) * r1 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0) + ((-2) * g1 * g2 * r1)) : K) * q1 + (r0 : K) * q5)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf2 hf3) hf0) (pow_ne_zero 2 hz0)) (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * ((g1 + g2) ^ 2)) * U 11 = 0 by linear_combination ((((-1) * r0 * (g2 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q0 + (((-1) * g1 * g2) : K) * q8 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q9 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf2) hf0) (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show (((r0 * r2) * (g2 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination (1 : K) * q12)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf2 hf0) (pow_ne_zero 2 hz1)) hf1))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 13 = 0 by linear_combination (1 : K) * q1)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf2) hf0) hf1))
    ((mul_eq_zero.mp (show ((r1 * r2) * ((g1 + g2) ^ 2)) * U 14 = 0 by linear_combination (((g1 * r0) + (g2 * r0)) : K) * q0 + ((-1) : K) * q8)).resolve_left (mul_ne_zero (mul_ne_zero hf3 hf0) (pow_ne_zero 2 hf1)))

theorem s12_onto_B1p1_156_0 (g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) ((g1 * r0)) ((g2 * r0)) g1 g2) 0 := by
  intro U hU
  have q0 := hU 1
  rw [s12ColN_0_1] at q0
  have q1 := hU 6
  rw [s12ColN_0_6] at q1
  have q2 := hU 7
  rw [s12ColN_0_7] at q2
  have q3 := hU 8
  rw [s12ColN_0_8] at q3
  have q4 := hU 9
  rw [s12ColN_0_9] at q4
  have q5 := hU 16
  rw [s12ColN_0_16] at q5
  have q6 := hU 17
  rw [s12ColN_0_17] at q6
  have q7 := hU 18
  rw [s12ColN_0_18] at q7
  have q8 := hU 19
  rw [s12ColN_0_19] at q8
  have q9 := hU 20
  rw [s12ColN_0_20] at q9
  have q10 := hU 21
  rw [s12ColN_0_21] at q10
  have q11 := hU 2
  rw [s12ColN_0_2] at q11
  have q12 := hU 3
  rw [s12ColN_0_3] at q12
  have q13 := hU 4
  rw [s12ColN_0_4] at q13
  have q14 := hU 11
  rw [s12ColN_0_11] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show r2 * U 1 = 0 by linear_combination (r2 : K) * q1 + (((-1) * r0) : K) * q11)).resolve_left hf0)
    ((mul_eq_zero.mp (show r2 * U 2 = 0 by linear_combination (r2 : K) * q2 + (((-1) * r0) : K) * q12)).resolve_left hf0)
    ((mul_eq_zero.mp (show ((g1 * g2) * r2) * U 3 = 0 by linear_combination ((g1 * g2 * r2) : K) * q3 + ((r0 * (g1 ^ 2)) : K) * q11 + (((-1) * g1 * g2 * r0) : K) * q12 + (((r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hz1) hf0))
    ((mul_eq_zero.mp (show ((g1 * g2) * r2) * U 4 = 0 by linear_combination ((g1 * g2 * r2) : K) * q4 + ((((-1) * r0 * (g1 ^ 2)) + (g1 * g2 * r1)) : K) * q11 + (((g1 * g2 * r0) + (g1 * g2 * r1)) : K) * q12 + ((((-1) * r0 * (g2 ^ 2)) + (g1 * g2 * r1)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hz1) hf0))
    ((mul_eq_zero.mp (show r2 * U 5 = 0 by linear_combination (r2 : K) * q10 + ((-1) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show (((g2 * r1) * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((r1 * r2 * (g2 ^ 2)) + (g1 * g2 * r1 * r2)) : K) * q9 + ((r0 * (g1 ^ 2)) : K) * q11 + ((((-1) * r1 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0) + ((-1) * g1 * g2 * r1)) : K) * q12 + ((r0 * (g2 ^ 2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf3) hf0) hf1))
    ((mul_eq_zero.mp (show (((g2 * r1) * r2) * (g1 + g2)) * U 7 = 0 by linear_combination (((r1 * r2 * (g2 ^ 2)) + (g1 * g2 * r1 * r2)) : K) * q8 + (((-1) * r0 * (g1 ^ 2)) : K) * q11 + ((g1 * g2 * r0) : K) * q12 + (((-1) * r0 * (g2 ^ 2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf3) hf0) hf1))
    ((mul_eq_zero.mp (show (((g1 * r1) * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r1 * r2 * (g1 ^ 2)) + (g1 * g2 * r1 * r2)) : K) * q7 + (((r0 * (g1 ^ 2)) + ((-1) * r1 * (g1 ^ 2)) + ((-1) * g1 * g2 * r1)) : K) * q11 + (((-1) * g1 * g2 * r0) : K) * q12 + ((r0 * (g2 ^ 2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf3) hf0) hf1))
    ((mul_eq_zero.mp (show (((g1 * r1) * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (((r1 * r2 * (g1 ^ 2)) + (g1 * g2 * r1 * r2)) : K) * q6 + (((-1) * r0 * (g1 ^ 2)) : K) * q11 + ((g1 * g2 * r0) : K) * q12 + (((-1) * r0 * (g2 ^ 2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf3) hf0) hf1))
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show ((g2 * r2) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * g1) : K) * q11 + (g2 : K) * q12 + (g2 : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz1 hf0) hf1))
    ((mul_eq_zero.mp (show (((g1 * g2) * r2) * (g1 + g2)) * U 12 = 0 by linear_combination ((g1 ^ 2) : K) * q11 + (((-1) * g1 * g2) : K) * q12 + ((g2 ^ 2) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf0) hf1))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r1) * r2) * (g1 + g2)) * U 13 = 0 by linear_combination ((((-1) * r0 * (g1 ^ 2)) + (g1 * g2 * r1)) : K) * q11 + (((g1 * g2 * r0) + (g1 * g2 * r1)) : K) * q12 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * r1 * (g2 ^ 2))) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf3) hf0) hf1))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r1) * r2) * (g1 + g2)) * U 14 = 0 by linear_combination ((r0 * (g1 ^ 2)) : K) * q11 + (((-1) * g1 * g2 * r0) : K) * q12 + ((r0 * (g2 ^ 2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf3) hf0) hf1))

theorem s12_onto_B1p1_156_1 (g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) ((g1 * r0)) ((g2 * r0)) g1 g2) 1 := by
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
  have q5 := hU 16
  rw [s12ColN_1_16] at q5
  have q6 := hU 17
  rw [s12ColN_1_17] at q6
  have q7 := hU 18
  rw [s12ColN_1_18] at q7
  have q8 := hU 22
  rw [s12ColN_1_22] at q8
  have q9 := hU 23
  rw [s12ColN_1_23] at q9
  have q10 := hU 24
  rw [s12ColN_1_24] at q10
  have q11 := hU 1
  rw [s12ColN_1_1] at q11
  have q12 := hU 3
  rw [s12ColN_1_3] at q12
  have q13 := hU 4
  rw [s12ColN_1_4] at q13
  have q14 := hU 19
  rw [s12ColN_1_19] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show (r2 * (g1 + g2)) * U 1 = 0 by linear_combination (((g1 * r2) + (g2 * r2)) : K) * q1 + ((g2 * r0) : K) * q11)).resolve_left (mul_ne_zero hf0 hf1))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q2 + (((-1) * g1 * g2 * r0) : K) * q11 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 3 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q3 + (((-1) * r0 * (g1 ^ 2)) : K) * q11 + ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q12 + (((r0 * (g2 ^ 2)) + ((-1) * r0 * (g1 ^ 2))) : K) * q13 + ((((-1) * r1 * r2 * (g2 ^ 2)) + ((-1) * g1 * g2 * r1 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show (g1 * r2) * U 4 = 0 by linear_combination ((g1 * r2) : K) * q4 + ((g1 * r1) : K) * q11 + ((g1 * r1) : K) * q12 + ((g1 * r1) : K) * q13 + ((g2 * r1 * r2) : K) * q14)).resolve_left (mul_ne_zero hz0 hf0))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 5 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q10 + (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q9 + (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf1)))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + ((g1 * g2) : K) * q11 + (((r2 * (g2 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show g1 * U 9 = 0 by linear_combination (g1 : K) * q6 + (((-1) * g2) : K) * q14)).resolve_left hz0)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 11 = 0 by linear_combination (g1 : K) * q11 + ((g1 + g2) : K) * q12 + ((g1 + g2) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 12 = 0 by linear_combination (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * r2 * (g2 ^ 2)) + ((-2) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show g1 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz0)

theorem s12_onto_B1p1_156_2 (g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) ((g1 * r0)) ((g2 * r0)) g1 g2) 2 := by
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
  have q6 := hU 19
  rw [s12ColN_2_19] at q6
  have q7 := hU 20
  rw [s12ColN_2_20] at q7
  have q8 := hU 22
  rw [s12ColN_2_22] at q8
  have q9 := hU 23
  rw [s12ColN_2_23] at q9
  have q10 := hU 25
  rw [s12ColN_2_25] at q10
  have q11 := hU 1
  rw [s12ColN_2_1] at q11
  have q12 := hU 2
  rw [s12ColN_2_2] at q12
  have q13 := hU 4
  rw [s12ColN_2_4] at q13
  have q14 := hU 17
  rw [s12ColN_2_17] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q11 + (((r0 * (g1 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q12 + (((r0 * (g1 ^ 3)) + ((-1) * r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q2 + (((-1) * g1 * g2 * r0) : K) * q11 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show ((g1 * g2) * r2) * U 3 = 0 by linear_combination ((g1 * g2 * r2) : K) * q3 + ((r0 * (g2 ^ 2)) : K) * q13 + (((-1) * r1 * r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hz1) hf0))
    ((mul_eq_zero.mp (show (g2 * r2) * U 4 = 0 by linear_combination ((g2 * r2) : K) * q4 + ((g2 * r1) : K) * q11 + ((g2 * r1) : K) * q12 + ((g2 * r1) : K) * q13 + ((g1 * r1 * r2) : K) * q14)).resolve_left (mul_ne_zero hz1 hf0))
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q9 + ((g1 * (g2 ^ 2)) : K) * q11 + (((g1 * (g2 ^ 2)) + (g2 * (g1 ^ 2))) : K) * q12 + (((g2 ^ 3) + (g1 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 8 = 0 by linear_combination (((g2 * r2 * (g1 ^ 3)) + (r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * q7 + (((g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q11 + (((g2 * (g1 ^ 3)) + ((-1) * g1 * (g2 ^ 3))) : K) * q12 + ((((-1) * (g2 ^ 4)) + (g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q13 + (((r2 * (g1 ^ 4)) + (g2 * r2 * (g1 ^ 3))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show g2 * U 9 = 0 by linear_combination (g2 : K) * q6 + (((-1) * g1) : K) * q14)).resolve_left hz1)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show ((g2 * r2) * (g1 ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((-1) * g1 * g2) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show g2 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)

theorem s12_onto_B1p1_156_3 (g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) ((g1 * r0)) ((g2 * r0)) g1 g2) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 8
  rw [s12ColN_3_8] at q1
  have q2 := hU 11
  rw [s12ColN_3_11] at q2
  have q3 := hU 13
  rw [s12ColN_3_13] at q3
  have q4 := hU 15
  rw [s12ColN_3_15] at q4
  have q5 := hU 17
  rw [s12ColN_3_17] at q5
  have q6 := hU 19
  rw [s12ColN_3_19] at q6
  have q7 := hU 21
  rw [s12ColN_3_21] at q7
  have q8 := hU 22
  rw [s12ColN_3_22] at q8
  have q9 := hU 24
  rw [s12ColN_3_24] at q9
  have q10 := hU 25
  rw [s12ColN_3_25] at q10
  have q11 := hU 1
  rw [s12ColN_3_1] at q11
  have q12 := hU 2
  rw [s12ColN_3_2] at q12
  have q13 := hU 3
  rw [s12ColN_3_3] at q13
  have q14 := hU 18
  rw [s12ColN_3_18] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + (r1 * (g2 ^ 3)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + (g2 * r1 * (g1 ^ 2)) + (2 * g1 * r1 * (g2 ^ 2))) : K) * q11 + (((r1 * (g2 ^ 3)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + (g2 * r1 * (g1 ^ 2)) + (2 * g1 * r1 * (g2 ^ 2))) : K) * q12 + (((r0 * (g1 ^ 3)) + (r1 * (g1 ^ 3)) + (r1 * (g2 ^ 3)) + (g1 * r0 * (g2 ^ 2)) + (2 * g2 * r0 * (g1 ^ 2)) + (3 * g1 * r1 * (g2 ^ 2)) + (3 * g2 * r1 * (g1 ^ 2))) : K) * q13 + (((r0 * r2 * (g1 ^ 3)) + (r1 * r2 * (g1 ^ 3)) + (g1 * r1 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2)) + (2 * g2 * r1 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q2 + ((((-1) * r1 * (g2 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g1 * r1 * (g2 ^ 2))) : K) * q11 + (((r0 * (g1 ^ 3)) + ((-1) * r1 * (g2 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g1 * r1 * (g2 ^ 2))) : K) * q12 + ((((-1) * r1 * (g2 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 2)) + ((-1) * g2 * r1 * (g1 ^ 2)) + ((-2) * g1 * r1 * (g2 ^ 2))) : K) * q13 + ((((-1) * g1 * r1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r1 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show (g1 * r2) * U 3 = 0 by linear_combination ((g1 * r2) : K) * q3 + ((((-1) * g2 * r0) + ((-1) * g2 * r1)) : K) * q11 + ((((-1) * g2 * r0) + ((-1) * g2 * r1)) : K) * q12 + ((((-1) * g1 * r1) + ((-1) * g2 * r0) + ((-1) * g2 * r1)) : K) * q13 + ((((-1) * g1 * r0 * r2) + ((-1) * g1 * r1 * r2)) : K) * q14)).resolve_left (mul_ne_zero hz0 hf0))
    ((mul_eq_zero.mp (show r2 * U 4 = 0 by linear_combination (r2 : K) * q4 + (r1 : K) * q11 + (r1 : K) * q12 + (r1 : K) * q13)).resolve_left hf0)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q9 + (((-1) * (g2 ^ 2)) : K) * q11 + (((g1 ^ 2) + ((-1) * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + (((g1 ^ 2) + (g2 ^ 2) + (g1 * g2)) : K) * q11 + (((g2 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show (g1 * r2) * U 9 = 0 by linear_combination ((g1 * r2) : K) * q6 + (((-1) * g2) : K) * q11 + (((-1) * g2) : K) * q12 + ((((-1) * g1) + ((-1) * g2)) : K) * q13 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hz0 hf0))
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 10 = 0 by linear_combination ((r2 * (g1 ^ 2)) : K) * q5 + (((-1) * (g2 ^ 2)) : K) * q11 + (((-1) * (g2 ^ 2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * g1 * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination ((g2 ^ 2) : K) * q11 + (((g2 ^ 2) + ((-1) * (g1 ^ 2))) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2)) + ((-1) * g2 * (g1 ^ 2))) : K) * q11 + ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 3)) + ((-1) * g2 * (g1 ^ 2)) + ((-2) * g1 * (g2 ^ 2))) : K) * q13 + ((((-1) * r2 * (g1 ^ 3)) + ((-1) * g1 * r2 * (g2 ^ 2)) + ((-2) * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show g2 * U 13 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 14 = 0 by linear_combination (g2 : K) * q11 + (g2 : K) * q12 + ((g1 + g2) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz0)))

theorem s12_onto_B1p1_156_4 (g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) ((((-1) * g1 * r1) + ((-1) * g2 * r1))) ((g1 * r0)) ((g2 * r0)) g1 g2) 4 := by
  intro U hU
  have q0 := hU 5
  rw [s12ColN_4_5] at q0
  have q1 := hU 9
  rw [s12ColN_4_9] at q1
  have q2 := hU 12
  rw [s12ColN_4_12] at q2
  have q3 := hU 14
  rw [s12ColN_4_14] at q3
  have q4 := hU 15
  rw [s12ColN_4_15] at q4
  have q5 := hU 18
  rw [s12ColN_4_18] at q5
  have q6 := hU 20
  rw [s12ColN_4_20] at q6
  have q7 := hU 21
  rw [s12ColN_4_21] at q7
  have q8 := hU 23
  rw [s12ColN_4_23] at q8
  have q9 := hU 24
  rw [s12ColN_4_24] at q9
  have q10 := hU 25
  rw [s12ColN_4_25] at q10
  have q11 := hU 1
  rw [s12ColN_4_1] at q11
  have q12 := hU 2
  rw [s12ColN_4_2] at q12
  have q13 := hU 3
  rw [s12ColN_4_3] at q13
  have q14 := hU 6
  rw [s12ColN_4_6] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0)
    ((mul_eq_zero.mp (show r2 * U 1 = 0 by linear_combination (r2 : K) * q1 + (((-1) * r1) : K) * q11)).resolve_left hf0)
    ((mul_eq_zero.mp (show r2 * U 2 = 0 by linear_combination (r2 : K) * q2 + (((-1) * r1) : K) * q12)).resolve_left hf0)
    ((mul_eq_zero.mp (show r2 * U 3 = 0 by linear_combination (r2 : K) * q3 + (((-1) * r1) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show r2 * U 4 = 0 by linear_combination (r2 : K) * q4 + (r1 : K) * q11 + (r1 : K) * q12 + (r1 : K) * q13)).resolve_left hf0)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q9 + ((g1 * r0) : K) * q12 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 7 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q8 + ((g2 * r0) : K) * q12 + (((-1) * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q7 + (((g1 * r0) + (g2 * r0)) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q6 + (((-1) * g2 * r0) : K) * q12 + ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K) * q13 + ((g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show r0 * U 10 = 0 by linear_combination (r0 : K) * q5 + ((-1) : K) * q14)).resolve_left hf2)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * r0) : K) * q12 + (r2 : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show (((g2 * r0) * r2) * (g1 + g2)) * U 12 = 0 by linear_combination (((-1) * g2 * r0) : K) * q11 + ((((-1) * g1 * r2) + ((-1) * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf2) hf0) hf1))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 13 = 0 by linear_combination (((-1) * r0 * (g2 ^ 2)) : K) * q11 + (((-1) * r0 * (g2 ^ 2)) : K) * q12 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13 + ((r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf2) hf0) hf1))
    ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 14 = 0 by linear_combination ((g2 * r0) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf2) hf0) hf1))

theorem s12_cert_B1p1_157 (a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    DualSuppInv ({1, 2, 3, 4} : Finset (Fin 5)) (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) ({11} : Finset (Fin 15)) := by
  intro W hW
  have p0 : ∀ U ∈ W, (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K) * U 0 + (((g1 * r0 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 3 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((2 : Fin 26), ((g1 * g2 * r0) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((6 : Fin 26), ((r2 * (g1 ^ 2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_4, s12ColN_3_6] at key
    linear_combination key
  have p1 : ∀ U ∈ W, ((((-1) * r0 * (g1 ^ 2)) + ((-1) * r0 * (g2 ^ 2)) + ((-2) * g1 * g2 * r0)) : K) * U 0 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 1 + ((((-1) * g1 * r0 * r2 * (g2 ^ 2)) + ((-1) * g2 * r0 * r2 * (g1 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 3 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (((a3 * g1) + ((-1) * g1 * g2 * r0)) : K)), ((2 : Fin 26), ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K)), ((4 : Fin 26), ((((-1) * r0 * (g1 ^ 2)) + ((-1) * r0 * (g2 ^ 2)) + ((-2) * g1 * g2 * r0)) : K)), ((8 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K)), ((9 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_8, s12ColN_2_9]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_4, s12ColN_3_8, s12ColN_3_9] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K) * U 0 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 3 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((2 : Fin 26), (((r0 * (g1 ^ 2)) + (g1 * g2 * r0)) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((11 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_11]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_4, s12ColN_3_11] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 3 (by decide) 2 (by decide) (sparseVec [((15 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_15]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_15] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (((r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + (2 * g1 * r0 * (g2 ^ 2))) : K) * U 0 + ((((-1) * g1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r2 * (g1 ^ 2))) : K) * U 1 + (((a3 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r2)) : K) * U 10 + (((g1 * r0 * r2 * (g2 ^ 3)) + (r0 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 3 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * r0 * (g2 ^ 2)) : K)), ((2 : Fin 26), (((g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2))) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + (2 * g1 * r0 * (g2 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * g1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r2 * (g1 ^ 2))) : K)), ((17 : Fin 26), (((a3 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_8, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_4, s12ColN_3_8, s12ColN_3_17] at key
    linear_combination key
  have p5 : ∀ U ∈ W, ((((-1) * (g1 ^ 2)) + ((-1) * (g2 ^ 2)) + ((-2) * g1 * g2)) : K) * U 0 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 8 + ((((-1) * g1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r2 * (g1 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 3 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (((-1) * g1 * g2) : K)), ((2 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K)), ((4 : Fin 26), ((((-1) * (g1 ^ 2)) + ((-1) * (g2 ^ 2)) + ((-2) * g1 * g2)) : K)), ((21 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_21]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_4, s12ColN_3_21] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (((g2 ^ 2) + (g1 * g2)) : K) * U 0 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 6 + (((g1 * r2 * (g2 ^ 2)) + (g2 * r2 * (g1 ^ 2))) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 3 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2) : K)), ((2 : Fin 26), (((g1 ^ 2) + (g1 * g2)) : K)), ((4 : Fin 26), (((g2 ^ 2) + (g1 * g2)) : K)), ((24 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_4, s12ColN_3_24] at key
    linear_combination key
  have p7 : ∀ U ∈ W, ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * U 0 + (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * U 1 + (((r0 * r2 * (g2 ^ 3)) + (g1 * r0 * r2 * (g2 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 1 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((3 : Fin 26), ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((7 : Fin 26), (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_3, s12ColN_1_4, s12ColN_1_7]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_3, s12ColN_2_4, s12ColN_2_7] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K) * U 0 + (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * U 3 + ((((-1) * g1 * r0 * r2 * (g2 ^ 2)) + ((-1) * g2 * r0 * r2 * (g1 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 1 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((3 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((13 : Fin 26), (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_3, s12ColN_1_4, s12ColN_1_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_3, s12ColN_2_4, s12ColN_2_13] at key
    linear_combination key
  have p9 : ∀ U ∈ W, ((((-1) * r0 * (g1 ^ 3)) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * U 0 + (((a3 * r2 * (g1 ^ 2)) + (a3 * r2 * (g2 ^ 2)) + (2 * a3 * g1 * g2 * r2)) : K) * U 9 + ((((-1) * g2 * r0 * r2 * (g1 ^ 3)) + ((-1) * r0 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 1 (by decide) (sparseVec [((1 : Fin 26), (((-1) * r0 * (g1 ^ 3)) : K)), ((3 : Fin 26), ((((-1) * r0 * (g1 ^ 3)) + ((-1) * g2 * r0 * (g1 ^ 2))) : K)), ((4 : Fin 26), (((g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * r2 * (g1 ^ 3)) + ((-1) * g1 * r2 * (g2 ^ 2)) + ((-2) * g2 * r2 * (g1 ^ 2))) : K)), ((19 : Fin 26), (((a3 * r2 * (g1 ^ 2)) + (a3 * r2 * (g2 ^ 2)) + (2 * a3 * g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_3, s12ColN_1_4, s12ColN_1_8, s12ColN_1_19]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_3, s12ColN_2_4, s12ColN_2_8, s12ColN_2_19] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 1 (by decide) (sparseVec [((25 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_25]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_25] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 1 (by decide) (sparseVec [((5 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_5]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_5] at key
    linear_combination key
  have p12 : ∀ U ∈ W, ((((-1) * r2 * (g1 ^ 2) * (g2 ^ 3) * (r0 ^ 2)) + ((-1) * r2 * (g1 ^ 3) * (g2 ^ 2) * (r0 ^ 2)) + (a3 * g1 * r0 * r2 * (g2 ^ 3)) + (a3 * r0 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 12 + (((a3 * g1 * r0 * r2 * (g2 ^ 3)) + (a3 * g2 * r0 * r2 * (g1 ^ 3)) + (2 * a3 * r0 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 1 (by decide) (sparseVec [((1 : Fin 26), (((a3 * r0 * (g2 ^ 3)) + ((-1) * g2 * (g1 ^ 3) * (r0 ^ 2)) + (a3 * g1 * r0 * (g2 ^ 2)) + (a3 * g2 * r0 * (g1 ^ 2))) : K)), ((2 : Fin 26), (((a3 * r0 * (g2 ^ 3)) + (a3 * g2 * r0 * (g1 ^ 2)) + (2 * a3 * g1 * r0 * (g2 ^ 2))) : K)), ((3 : Fin 26), (((a3 * r0 * (g2 ^ 3)) + ((-1) * g2 * (g1 ^ 3) * (r0 ^ 2)) + ((-1) * (g1 ^ 2) * (g2 ^ 2) * (r0 ^ 2)) + (2 * a3 * g2 * r0 * (g1 ^ 2)) + (3 * a3 * g1 * r0 * (g2 ^ 2))) : K)), ((4 : Fin 26), (((g1 * (g2 ^ 3) * (r0 ^ 2)) + ((g1 ^ 2) * (g2 ^ 2) * (r0 ^ 2)) + (a3 * g1 * r0 * (g2 ^ 2)) + (a3 * g2 * r0 * (g1 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * g1 * r0 * r2 * (g2 ^ 3)) + ((-1) * g2 * r0 * r2 * (g1 ^ 3)) + ((-2) * r0 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3, s12ColN_1_4, s12ColN_1_8]
        linear_combination (((a3 * g1) + (a3 * g2)) : K) * p0 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_4, s12ColN_4_8] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (((a3 * r2 * (g1 ^ 3)) + (a3 * g1 * r2 * (g2 ^ 2)) + (2 * a3 * g2 * r2 * (g1 ^ 2))) : K) * U 7 + ((((-1) * r0 * r2 * (g1 ^ 2) * (g2 ^ 3)) + ((-1) * r0 * r2 * (g1 ^ 3) * (g2 ^ 2))) : K) * U 12 + (((a3 * g1 * r2 * (g2 ^ 3)) + (a3 * g2 * r2 * (g1 ^ 3)) + (2 * a3 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 1 (by decide) (sparseVec [((1 : Fin 26), (((a3 * (g2 ^ 3)) + (a3 * g1 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 3))) : K)), ((2 : Fin 26), (((a3 * (g2 ^ 3)) + (a3 * g2 * (g1 ^ 2)) + (2 * a3 * g1 * (g2 ^ 2))) : K)), ((3 : Fin 26), (((a3 * (g2 ^ 3)) + (a3 * g2 * (g1 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 3)) + ((-1) * r0 * (g1 ^ 2) * (g2 ^ 2)) + (2 * a3 * g1 * (g2 ^ 2))) : K)), ((4 : Fin 26), (((g1 * r0 * (g2 ^ 3)) + (r0 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * g1 * r2 * (g2 ^ 3)) + ((-1) * g2 * r2 * (g1 ^ 3)) + ((-2) * r2 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((23 : Fin 26), (((a3 * r2 * (g1 ^ 3)) + (a3 * g1 * r2 * (g2 ^ 2)) + (2 * a3 * g2 * r2 * (g1 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3, s12ColN_1_4, s12ColN_1_8, s12ColN_1_23]
        linear_combination (((a3 * g1) + (a3 * g2)) : K) * p6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_4, s12ColN_4_8, s12ColN_4_23] at key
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
  exact s03_supp_of _ U
    (Or.inr (by linear_combination (1 : K) * q11))
    (Or.inr ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 1 = 0 by linear_combination (1 : K) * q0 + (1 : K) * q1 + (((r0 * (g1 ^ 2)) + (g1 * g2 * r0)) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1)))
    (Or.inr ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (1 : K) * q2 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1)))
    (Or.inr ((mul_eq_zero.mp (show ((g2 * r2) * ((g1 + g2) ^ 2)) * U 3 = 0 by linear_combination ((((-1) * g1) + ((-1) * g2)) : K) * q0 + ((((-1) * g1) + ((-1) * g2)) : K) * q1 + (g1 : K) * q7 + (g2 : K) * q8 + ((((-1) * r0 * (g2 ^ 3)) + ((-1) * g2 * r0 * (g1 ^ 2)) + ((-2) * g1 * r0 * (g2 ^ 2))) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hf1))))
    (Or.inr (by linear_combination (1 : K) * q3))
    (Or.inr (by linear_combination (1 : K) * q10))
    (Or.inr ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 6 = 0 by linear_combination ((-1) : K) * q0 + (r0 : K) * q6)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf2) hf0) hf1)))
    (Or.inr ((mul_eq_zero.mp (show ((((a3 * g1) * r0) * r2) * ((g1 + g2) ^ 2)) * U 7 = 0 by linear_combination ((((-1) * a3 * g1) + ((-1) * a3 * g2)) : K) * q0 + ((((-1) * a3 * g1) + ((-1) * a3 * g2)) : K) * q1 + ((a3 * g1) : K) * q7 + ((((-1) * a3 * g1 * r0 * (g2 ^ 2)) + ((-1) * a3 * g2 * r0 * (g1 ^ 2))) : K) * q11 + ((-1) : K) * q12 + (r0 : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hz0) hf2) hf0) (pow_ne_zero 2 hf1))))
    (Or.inr ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (1 : K) * q0 + (r0 : K) * q5 + (((r0 * (g1 ^ 2)) + (g1 * g2 * r0)) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf2) hf0) hf1)))
    (Or.inr ((mul_eq_zero.mp (show (((a3 * g2) * r2) * ((g1 + g2) ^ 2)) * U 9 = 0 by linear_combination ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q0 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q1 + ((g1 ^ 2) : K) * q7 + (g2 : K) * q9)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hz1) hf0) (pow_ne_zero 2 hf1))))
    (Or.inr ((mul_eq_zero.mp (show (((a3 * g1) * r2) * (g1 + g2)) * U 10 = 0 by linear_combination (g2 : K) * q1 + (1 : K) * q4)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hz0) hf0) hf1)))
    (Or.inl (by decide))
    (Or.inr ((mul_eq_zero.mp (show ((((g1 * r0) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((((-1) * g1) + ((-1) * g2)) : K) * q0 + ((((-1) * g1) + ((-1) * g2)) : K) * q1 + (g1 : K) * q7 + ((((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf2) hf0) (pow_ne_zero 2 hz1)) hf1)))
    (Or.inr ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 13 = 0 by linear_combination (1 : K) * q0 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf2) hf0) hf1)))
    (Or.inr ((mul_eq_zero.mp (show (((((a3 * g1) * g2) * r0) * r2) * ((g1 + g2) ^ 2)) * U 14 = 0 by linear_combination (((a3 * g1) + (a3 * g2) + ((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q0 + (((a3 * g1) + (a3 * g2) + ((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q1 + (((r0 * (g1 ^ 2)) + ((-1) * a3 * g1)) : K) * q7 + ((((-1) * g2 * (g1 ^ 3) * (r0 ^ 2)) + ((-1) * (g1 ^ 2) * (g2 ^ 2) * (r0 ^ 2)) + (a3 * g1 * r0 * (g2 ^ 2)) + (a3 * g2 * r0 * (g1 ^ 2))) : K) * q11 + (1 : K) * q12)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hz0) hz1) hf2) hf0) (pow_ne_zero 2 hf1))))

theorem s12_onto_B1p1_157_1 (a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 1 := by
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
  have q5 := hU 16
  rw [s12ColN_1_16] at q5
  have q6 := hU 17
  rw [s12ColN_1_17] at q6
  have q7 := hU 18
  rw [s12ColN_1_18] at q7
  have q8 := hU 22
  rw [s12ColN_1_22] at q8
  have q9 := hU 23
  rw [s12ColN_1_23] at q9
  have q10 := hU 24
  rw [s12ColN_1_24] at q10
  have q11 := hU 1
  rw [s12ColN_1_1] at q11
  have q12 := hU 3
  rw [s12ColN_1_3] at q12
  have q13 := hU 4
  rw [s12ColN_1_4] at q13
  have q14 := hU 19
  rw [s12ColN_1_19] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show (r2 * (g1 + g2)) * U 1 = 0 by linear_combination (((g1 * r2) + (g2 * r2)) : K) * q1 + ((g2 * r0) : K) * q11)).resolve_left (mul_ne_zero hf0 hf1))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q2 + (((-1) * g1 * g2 * r0) : K) * q11 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 3 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q3 + (((-1) * r0 * (g1 ^ 2)) : K) * q11 + ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q12 + (((r0 * (g2 ^ 2)) + ((-1) * r0 * (g1 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 4 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q4 + (((-1) * a3 * g1) : K) * q11 + ((((-1) * a3 * g1) + ((-1) * a3 * g2)) : K) * q12 + ((((-1) * a3 * g1) + ((-1) * a3 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 5 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q10 + (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q9 + (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf1)))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + ((g1 * g2) : K) * q11 + (((r2 * (g2 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show g1 * U 9 = 0 by linear_combination (g1 : K) * q6 + (((-1) * g2) : K) * q14)).resolve_left hz0)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 11 = 0 by linear_combination (g1 : K) * q11 + ((g1 + g2) : K) * q12 + ((g1 + g2) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 12 = 0 by linear_combination (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * r2 * (g2 ^ 2)) + ((-2) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf1)))
    ((mul_eq_zero.mp (show g1 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz0)

theorem s12_onto_B1p1_157_2 (a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 2 := by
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
  have q6 := hU 19
  rw [s12ColN_2_19] at q6
  have q7 := hU 20
  rw [s12ColN_2_20] at q7
  have q8 := hU 22
  rw [s12ColN_2_22] at q8
  have q9 := hU 23
  rw [s12ColN_2_23] at q9
  have q10 := hU 25
  rw [s12ColN_2_25] at q10
  have q11 := hU 1
  rw [s12ColN_2_1] at q11
  have q12 := hU 2
  rw [s12ColN_2_2] at q12
  have q13 := hU 4
  rw [s12ColN_2_4] at q13
  have q14 := hU 17
  rw [s12ColN_2_17] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q11 + (((r0 * (g1 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q12 + (((r0 * (g1 ^ 3)) + ((-1) * r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q2 + (((-1) * g1 * g2 * r0) : K) * q11 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show (g1 * r2) * U 3 = 0 by linear_combination ((g1 * r2) : K) * q3 + ((g2 * r0) : K) * q13)).resolve_left (mul_ne_zero hz0 hf0))
    (by linear_combination (1 : K) * q4)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q9 + ((g1 * (g2 ^ 2)) : K) * q11 + (((g1 * (g2 ^ 2)) + (g2 * (g1 ^ 2))) : K) * q12 + (((g2 ^ 3) + (g1 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 8 = 0 by linear_combination (((g2 * r2 * (g1 ^ 3)) + (r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * q7 + (((g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q11 + (((g2 * (g1 ^ 3)) + ((-1) * g1 * (g2 ^ 3))) : K) * q12 + ((((-1) * (g2 ^ 4)) + (g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q13 + (((r2 * (g1 ^ 4)) + (g2 * r2 * (g1 ^ 3))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show g2 * U 9 = 0 by linear_combination (g2 : K) * q6 + (((-1) * g1) : K) * q14)).resolve_left hz1)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show ((g2 * r2) * (g1 ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((-1) * g1 * g2) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show g2 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)

theorem s12_onto_B1p1_157_3 (a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 8
  rw [s12ColN_3_8] at q1
  have q2 := hU 11
  rw [s12ColN_3_11] at q2
  have q3 := hU 13
  rw [s12ColN_3_13] at q3
  have q4 := hU 15
  rw [s12ColN_3_15] at q4
  have q5 := hU 17
  rw [s12ColN_3_17] at q5
  have q6 := hU 19
  rw [s12ColN_3_19] at q6
  have q7 := hU 21
  rw [s12ColN_3_21] at q7
  have q8 := hU 22
  rw [s12ColN_3_22] at q8
  have q9 := hU 24
  rw [s12ColN_3_24] at q9
  have q10 := hU 25
  rw [s12ColN_3_25] at q10
  have q11 := hU 1
  rw [s12ColN_3_1] at q11
  have q12 := hU 2
  rw [s12ColN_3_2] at q12
  have q13 := hU 3
  rw [s12ColN_3_3] at q13
  have q14 := hU 18
  rw [s12ColN_3_18] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + ((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q11 + ((((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q12 + (((r0 * (g1 ^ 3)) + ((-1) * a3 * (g1 ^ 2)) + ((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + ((-2) * a3 * g1 * g2) + (2 * g2 * r0 * (g1 ^ 2))) : K) * q13 + (((r0 * r2 * (g1 ^ 3)) + ((-1) * a3 * r2 * (g1 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q2 + (((-1) * r0 * (g2 ^ 2)) : K) * q11 + (((r0 * (g1 ^ 2)) + ((-1) * r0 * (g2 ^ 2))) : K) * q12 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show (g1 * r2) * U 3 = 0 by linear_combination ((g1 * r2) : K) * q3 + (((-1) * g2 * r0) : K) * q11 + (((-1) * g2 * r0) : K) * q12 + (((-1) * g2 * r0) : K) * q13 + (((-1) * g1 * r0 * r2) : K) * q14)).resolve_left (mul_ne_zero hz0 hf0))
    (by linear_combination (1 : K) * q4)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q9 + (((-1) * (g2 ^ 2)) : K) * q11 + (((g1 ^ 2) + ((-1) * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + (((g1 ^ 2) + (g2 ^ 2) + (g1 * g2)) : K) * q11 + (((g2 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf1))
    ((mul_eq_zero.mp (show (g1 * r2) * U 9 = 0 by linear_combination ((g1 * r2) : K) * q6 + (((-1) * g2) : K) * q11 + (((-1) * g2) : K) * q12 + ((((-1) * g1) + ((-1) * g2)) : K) * q13 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hz0 hf0))
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 10 = 0 by linear_combination ((r2 * (g1 ^ 2)) : K) * q5 + (((-1) * (g2 ^ 2)) : K) * q11 + (((-1) * (g2 ^ 2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * g1 * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination ((g2 ^ 2) : K) * q11 + (((g2 ^ 2) + ((-1) * (g1 ^ 2))) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2)) + ((-1) * g2 * (g1 ^ 2))) : K) * q11 + ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 3)) + ((-1) * g2 * (g1 ^ 2)) + ((-2) * g1 * (g2 ^ 2))) : K) * q13 + ((((-1) * r2 * (g1 ^ 3)) + ((-1) * g1 * r2 * (g2 ^ 2)) + ((-2) * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)) hf1))
    ((mul_eq_zero.mp (show g2 * U 13 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 14 = 0 by linear_combination (g2 : K) * q11 + (g2 : K) * q12 + ((g1 + g2) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz0)))

theorem s12_onto_B1p1_157_4 (a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : (g1 + g2) ≠ 0) (hf2 : r0 ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 4 := by
  intro U hU
  have q0 := hU 5
  rw [s12ColN_4_5] at q0
  have q1 := hU 9
  rw [s12ColN_4_9] at q1
  have q2 := hU 12
  rw [s12ColN_4_12] at q2
  have q3 := hU 14
  rw [s12ColN_4_14] at q3
  have q4 := hU 15
  rw [s12ColN_4_15] at q4
  have q5 := hU 18
  rw [s12ColN_4_18] at q5
  have q6 := hU 20
  rw [s12ColN_4_20] at q6
  have q7 := hU 21
  rw [s12ColN_4_21] at q7
  have q8 := hU 23
  rw [s12ColN_4_23] at q8
  have q9 := hU 24
  rw [s12ColN_4_24] at q9
  have q10 := hU 25
  rw [s12ColN_4_25] at q10
  have q11 := hU 1
  rw [s12ColN_4_1] at q11
  have q12 := hU 2
  rw [s12ColN_4_2] at q12
  have q13 := hU 3
  rw [s12ColN_4_3] at q13
  have q14 := hU 6
  rw [s12ColN_4_6] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0)
    ((mul_eq_zero.mp (show (r2 * (g1 + g2)) * U 1 = 0 by linear_combination (((g1 * r2) + (g2 * r2)) : K) * q1 + (a3 : K) * q11)).resolve_left (mul_ne_zero hf0 hf1))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q2 + ((a3 * r0) : K) * q12 + (((-1) * a3 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    (by linear_combination (1 : K) * q3)
    (by linear_combination (1 : K) * q4)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q9 + ((g1 * r0) : K) * q12 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 7 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q8 + ((g2 * r0) : K) * q12 + (((-1) * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q7 + (((g1 * r0) + (g2 * r0)) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q6 + (((-1) * g2 * r0) : K) * q12 + ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K) * q13 + ((g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show r0 * U 10 = 0 by linear_combination (r0 : K) * q5 + ((-1) : K) * q14)).resolve_left hf2)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * r0) : K) * q12 + (r2 : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf2 hf0) hf1))
    ((mul_eq_zero.mp (show (((g2 * r0) * r2) * (g1 + g2)) * U 12 = 0 by linear_combination (((-1) * g2 * r0) : K) * q11 + ((((-1) * g1 * r2) + ((-1) * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf2) hf0) hf1))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 13 = 0 by linear_combination (((-1) * r0 * (g2 ^ 2)) : K) * q11 + (((-1) * r0 * (g2 ^ 2)) : K) * q12 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13 + ((r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf2) hf0) hf1))
    ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 14 = 0 by linear_combination ((g2 * r0) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf2) hf0) hf1))

theorem s12_cert_B1p1_158 (a3 g1 g2 r0 r1 r2 : K) (hf0 : r0 ≠ 0) (hf1 : r2 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : (a3 + (g1 * r1) + (g2 * r1)) ≠ 0) (hf4 : a3 ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03NoInv ({0, 1, 2, 3, 4} : Finset (Fin 5)) (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) := by
  intro W hW
  have p0 : ∀ U ∈ W, ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K) * U 0 + (((g1 * r2) + (g2 * r2)) : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((2 : Fin 26), (((-1) * g2 * r0) : K)), ((3 : Fin 26), ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K)), ((6 : Fin 26), ((g2 * r2) : K)), ((7 : Fin 26), (((g1 * r2) + (g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_2, s12ColN_3_3, s12ColN_3_6, s12ColN_3_7]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_3, s12ColN_2_6, s12ColN_2_7] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (((a3 * g1 * r0) + (a3 * g2 * r0)) : K) * U 0 + (((a3 * r0 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r0 * r2)) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), (((a3 * g1 * r0) + (a3 * g2 * r0)) : K)), ((2 : Fin 26), ((a3 * g2 * r0) : K)), ((3 : Fin 26), (((a3 * g1 * r0) + (a3 * g2 * r0)) : K)), ((6 : Fin 26), ((a3 * g1 * r2) : K)), ((9 : Fin 26), (((r0 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_3, s12ColN_3_6, s12ColN_3_9]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_3, s12ColN_2_6, s12ColN_2_9] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K) * U 0 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), ((r0 * (g2 ^ 2)) : K)), ((2 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((3 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((10 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_3, s12ColN_3_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_3, s12ColN_2_10] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * U 4 + (((r0 * r1 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r1 * r2)) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), ((g2 * r0 * r1) : K)), ((2 : Fin 26), ((g2 * r0 * r1) : K)), ((6 : Fin 26), ((g1 * r1 * r2) : K)), ((14 : Fin 26), (((g1 * r0 * r2) + (g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_6, s12ColN_3_14]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_6, s12ColN_2_14] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_16] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * U 8 + (((r0 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r2)) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), ((g2 * r0) : K)), ((6 : Fin 26), (((g1 * r2) + (g2 * r2)) : K)), ((20 : Fin 26), (((g1 * r0 * r2) + (g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_6, s12ColN_3_20]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_6, s12ColN_2_20] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * U 6 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((2 : Fin 26), ((g2 * r0) : K)), ((6 : Fin 26), (((-1) * g2 * r2) : K)), ((23 : Fin 26), (((g1 * r0 * r2) + (g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_2, s12ColN_3_6, s12ColN_3_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_6, s12ColN_2_23] at key
    linear_combination key
  have p7 : ∀ U ∈ W, ((g1 * g2 * r0) : K) * U 0 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), ((g1 * g2 * r0) : K)), ((3 : Fin 26), ((g1 * g2 * r0) : K)), ((4 : Fin 26), (((-1) * r0 * (g2 ^ 2)) : K)), ((10 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_4, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_3, s12ColN_2_4, s12ColN_2_10] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (((-1) * g1 * g2 * r0) : K) * U 0 + (((a3 * r2 * (g1 ^ 2)) + (r1 * r2 * (g1 ^ 3)) + (a3 * g1 * g2 * r2) + (g1 * r1 * r2 * (g2 ^ 2)) + (2 * g2 * r1 * r2 * (g1 ^ 2))) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (((r0 * (g1 ^ 2)) + ((-1) * r1 * (g1 ^ 2)) + ((-1) * g1 * g2 * r1)) : K)), ((3 : Fin 26), (((-1) * g1 * g2 * r0) : K)), ((4 : Fin 26), ((r0 * (g2 ^ 2)) : K)), ((11 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K)), ((12 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_4, s12ColN_0_11, s12ColN_0_12]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_3, s12ColN_2_4, s12ColN_2_11, s12ColN_2_12] at key
    linear_combination key
  have p9 : ∀ U ∈ W, ((g2 * r0) : K) * U 0 + ((g2 * r2) : K) * U 3 + ((g1 * g2 * r0 * r2) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (((-1) * g1 * r0) : K)), ((3 : Fin 26), ((g2 * r0) : K)), ((11 : Fin 26), (((-1) * g1 * r2) : K)), ((13 : Fin 26), ((g2 * r2) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_11, s12ColN_0_13]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_3, s12ColN_2_11, s12ColN_2_13] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_22] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((25 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_25]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_25] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (((r0 * r2 * (g2 ^ 3)) + (g1 * r0 * r2 * (g2 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 1 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((3 : Fin 26), ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((7 : Fin 26), (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_3, s12ColN_1_4, s12ColN_1_7]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_3, s12ColN_4_4, s12ColN_4_7] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (((a3 * r2 * (g1 ^ 2)) + (a3 * r2 * (g2 ^ 2)) + (2 * a3 * g1 * g2 * r2)) : K) * U 9 + (((a3 * r2 * (g2 ^ 3)) + (a3 * g1 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 3)) + (r0 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 1 (by decide) (sparseVec [((1 : Fin 26), (((r0 * (g1 ^ 3)) + (a3 * g1 * g2)) : K)), ((3 : Fin 26), (((r0 * (g1 ^ 3)) + ((-1) * a3 * (g1 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K)), ((4 : Fin 26), (((a3 * (g2 ^ 2)) + (a3 * g1 * g2) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 2))) : K)), ((8 : Fin 26), (((r2 * (g1 ^ 3)) + (g1 * r2 * (g2 ^ 2)) + (2 * g2 * r2 * (g1 ^ 2))) : K)), ((20 : Fin 26), (((a3 * r2 * (g1 ^ 2)) + (a3 * r2 * (g2 ^ 2)) + (2 * a3 * g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_3, s12ColN_1_4, s12ColN_1_8, s12ColN_1_20]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_3, s12ColN_4_4, s12ColN_4_8, s12ColN_4_20] at key
    linear_combination key
  have p14 : ∀ U ∈ W, ((((-1) * g2 * r2 * (g1 ^ 3) * (r0 ^ 2)) + ((-1) * r2 * (g1 ^ 2) * (g2 ^ 2) * (r0 ^ 2)) + (a3 * g1 * r0 * r2 * (g2 ^ 2)) + (a3 * g2 * r0 * r2 * (g1 ^ 2))) : K) * U 12 + (((a3 * r0 * r2 * (g1 ^ 3)) + (a3 * g1 * r0 * r2 * (g2 ^ 2)) + (2 * a3 * g2 * r0 * r2 * (g1 ^ 2))) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 1 (by decide) (sparseVec [((1 : Fin 26), ((((-1) * (g1 ^ 3) * (r0 ^ 2)) + (a3 * r0 * (g1 ^ 2)) + (a3 * r0 * (g2 ^ 2)) + (a3 * g1 * g2 * r0)) : K)), ((2 : Fin 26), (((a3 * r0 * (g1 ^ 2)) + (a3 * r0 * (g2 ^ 2)) + (2 * a3 * g1 * g2 * r0)) : K)), ((3 : Fin 26), ((((-1) * (g1 ^ 3) * (r0 ^ 2)) + (a3 * r0 * (g2 ^ 2)) + ((-1) * g2 * (g1 ^ 2) * (r0 ^ 2)) + (2 * a3 * r0 * (g1 ^ 2)) + (3 * a3 * g1 * g2 * r0)) : K)), ((4 : Fin 26), (((a3 * r0 * (g1 ^ 2)) + (g1 * (g2 ^ 2) * (r0 ^ 2)) + (g2 * (g1 ^ 2) * (r0 ^ 2)) + (a3 * g1 * g2 * r0)) : K)), ((8 : Fin 26), ((((-1) * r0 * r2 * (g1 ^ 3)) + ((-1) * g1 * r0 * r2 * (g2 ^ 2)) + ((-2) * g2 * r0 * r2 * (g1 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3, s12ColN_1_4, s12ColN_1_8]
        linear_combination ((g1 + g2) : K) * p1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_4, s12ColN_4_8] at key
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
  exact s02_eq_zero_of U
    ((mul_eq_zero.mp (show (r0 * (g2 ^ 2)) * U 0 = 0 by linear_combination (1 : K) * q2 + ((-1) : K) * q7)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz1)))
    ((mul_eq_zero.mp (show ((r2 * (g2 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination ((g2 ^ 2) : K) * q0 + ((g1 + g2) : K) * q2 + ((((-1) * g1) + ((-1) * g2)) : K) * q7)).resolve_left (mul_ne_zero (mul_ne_zero hf1 (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show (((g1 * g2) * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((-1) * g1) : K) * q2 + ((g1 + g2) : K) * q7)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf1) hf2))
    ((mul_eq_zero.mp (show ((((g1 + g2) * r2) * (g2 ^ 2)) * (a3 + (g1 * r1) + (g2 * r1))) * U 3 = 0 by linear_combination ((((-1) * a3 * g1) + ((-1) * a3 * g2) + ((-1) * r1 * (g1 ^ 2)) + ((-1) * r1 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0) + ((-2) * g1 * g2 * r1)) : K) * q2 + (((a3 * g1) + (a3 * g2) + (r1 * (g1 ^ 2)) + (r1 * (g2 ^ 2)) + (g1 * g2 * r0) + (2 * g1 * g2 * r1)) : K) * q7 + (((-1) * r0 * (g2 ^ 2)) : K) * q8 + (((a3 * (g2 ^ 2)) + (r1 * (g2 ^ 3)) + (a3 * g1 * g2) + (g2 * r1 * (g1 ^ 2)) + (2 * g1 * r1 * (g2 ^ 2))) : K) * q9)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf2 hf1) (pow_ne_zero 2 hz1)) hf3))
    ((mul_eq_zero.mp (show ((((a3 * r0) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 4 = 0 by linear_combination (((-1) * r1 * (g2 ^ 2)) : K) * q1 + (((a3 * g1 * r1) + (a3 * g2 * r1)) : K) * q2 + ((a3 * (g2 ^ 2)) : K) * q3 + ((((-1) * a3 * g1 * r1) + ((-1) * a3 * g2 * r1)) : K) * q7)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf4 hf0) hf1) (pow_ne_zero 2 hz1)) hf2))
    (by linear_combination (1 : K) * q11)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (1 : K) * q6)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hf1) hf2))
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((((a3 * r0) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 8 = 0 by linear_combination (((-1) * (g2 ^ 2)) : K) * q1 + (((a3 * g1) + (a3 * g2)) : K) * q2 + ((a3 * (g2 ^ 2)) : K) * q5 + ((((-1) * a3 * g1) + ((-1) * a3 * g2)) : K) * q7)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf4 hf0) hf1) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show ((((a3 * g2) * r0) * r2) * ((g1 + g2) ^ 2)) * U 9 = 0 by linear_combination ((((-1) * a3 * g2) + ((-1) * r0 * (g1 ^ 2))) : K) * q12 + ((g2 * r0) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf4 hz1) hf0) hf1) (pow_ne_zero 2 hf2)))
    (by linear_combination (1 : K) * q4)
    ((mul_eq_zero.mp (show (((((g1 + g2) * g1) * g2) * r2) * (a3 + (g1 * r1) + (g2 * r1))) * U 11 = 0 by linear_combination (g1 : K) * q2 + (((-1) * g1) : K) * q7 + (g2 : K) * q8)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf2 hz0) hz1) hf1) hf3))
    ((mul_eq_zero.mp (show (((r0 * r2) * (g2 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination (1 : K) * q12)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf0 hf1) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show (((((a3 * g1) * r0) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 13 = 0 by linear_combination ((g2 ^ 2) : K) * q1 + ((((-1) * a3 * g1) + ((-1) * a3 * g2)) : K) * q2 + (((a3 * g1) + (a3 * g2)) : K) * q7)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf4 hz0) hf0) hf1) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show (((((a3 * g1) * g2) * r0) * r2) * ((g1 + g2) ^ 2)) * U 14 = 0 by linear_combination (((r0 * (g1 ^ 2)) + ((-1) * a3 * g1)) : K) * q12 + (g2 : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf4 hz0) hz1) hf0) hf1) (pow_ne_zero 2 hf2)))

theorem s12_onto_B1p1_158_0 (a3 g1 g2 r0 r1 r2 : K) (hf0 : r0 ≠ 0) (hf1 : r2 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : (a3 + (g1 * r1) + (g2 * r1)) ≠ 0) (hf4 : a3 ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 0 := by
  intro U hU
  have q0 := hU 1
  rw [s12ColN_0_1] at q0
  have q1 := hU 6
  rw [s12ColN_0_6] at q1
  have q2 := hU 7
  rw [s12ColN_0_7] at q2
  have q3 := hU 8
  rw [s12ColN_0_8] at q3
  have q4 := hU 9
  rw [s12ColN_0_9] at q4
  have q5 := hU 16
  rw [s12ColN_0_16] at q5
  have q6 := hU 17
  rw [s12ColN_0_17] at q6
  have q7 := hU 18
  rw [s12ColN_0_18] at q7
  have q8 := hU 19
  rw [s12ColN_0_19] at q8
  have q9 := hU 20
  rw [s12ColN_0_20] at q9
  have q10 := hU 21
  rw [s12ColN_0_21] at q10
  have q11 := hU 2
  rw [s12ColN_0_2] at q11
  have q12 := hU 3
  rw [s12ColN_0_3] at q12
  have q13 := hU 4
  rw [s12ColN_0_4] at q13
  have q14 := hU 11
  rw [s12ColN_0_11] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show r2 * U 1 = 0 by linear_combination (r2 : K) * q1 + (((-1) * r0) : K) * q11)).resolve_left hf1)
    ((mul_eq_zero.mp (show r2 * U 2 = 0 by linear_combination (r2 : K) * q2 + (((-1) * r0) : K) * q12)).resolve_left hf1)
    ((mul_eq_zero.mp (show ((((g1 * g2) * r1) * r2) * (g1 + g2)) * U 3 = 0 by linear_combination (((g1 * r1 * r2 * (g2 ^ 2)) + (g2 * r1 * r2 * (g1 ^ 2))) : K) * q3 + (((-1) * a3 * r0 * (g1 ^ 2)) : K) * q11 + ((a3 * g1 * g2 * r0) : K) * q12 + ((((-1) * a3 * r0 * (g2 ^ 2)) + ((-1) * g1 * r0 * r1 * (g2 ^ 2)) + ((-1) * g2 * r0 * r1 * (g1 ^ 2))) : K) * q13 + ((((-1) * a3 * r2 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf5) hf1) hf2))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r1) * r2) * (g1 + g2)) * U 4 = 0 by linear_combination (((g1 * r1 * r2 * (g2 ^ 2)) + (g2 * r1 * r2 * (g1 ^ 2))) : K) * q4 + (((a3 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2 * r1)) : K) * q11 + ((((-1) * a3 * g1 * g2 * r0) + ((-1) * a3 * g1 * g2 * r1)) : K) * q12 + (((a3 * r0 * (g2 ^ 2)) + ((-1) * a3 * g1 * g2 * r1)) : K) * q13 + (((a3 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf5) hf1) hf2))
    ((mul_eq_zero.mp (show r2 * U 5 = 0 by linear_combination (r2 : K) * q10 + ((-1) : K) * q13)).resolve_left hf1)
    ((mul_eq_zero.mp (show (((g2 * r1) * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((r1 * r2 * (g2 ^ 2)) + (g1 * g2 * r1 * r2)) : K) * q9 + ((r0 * (g1 ^ 2)) : K) * q11 + ((((-1) * r1 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0) + ((-1) * g1 * g2 * r1)) : K) * q12 + ((r0 * (g2 ^ 2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf5) hf1) hf2))
    ((mul_eq_zero.mp (show (((g2 * r1) * r2) * (g1 + g2)) * U 7 = 0 by linear_combination (((r1 * r2 * (g2 ^ 2)) + (g1 * g2 * r1 * r2)) : K) * q8 + (((-1) * r0 * (g1 ^ 2)) : K) * q11 + ((g1 * g2 * r0) : K) * q12 + (((-1) * r0 * (g2 ^ 2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf5) hf1) hf2))
    ((mul_eq_zero.mp (show (((g1 * r1) * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r1 * r2 * (g1 ^ 2)) + (g1 * g2 * r1 * r2)) : K) * q7 + (((r0 * (g1 ^ 2)) + ((-1) * r1 * (g1 ^ 2)) + ((-1) * g1 * g2 * r1)) : K) * q11 + (((-1) * g1 * g2 * r0) : K) * q12 + ((r0 * (g2 ^ 2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf5) hf1) hf2))
    ((mul_eq_zero.mp (show (((g1 * r1) * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (((r1 * r2 * (g1 ^ 2)) + (g1 * g2 * r1 * r2)) : K) * q6 + (((-1) * r0 * (g1 ^ 2)) : K) * q11 + ((g1 * g2 * r0) : K) * q12 + (((-1) * r0 * (g2 ^ 2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf5) hf1) hf2))
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show ((g2 * r2) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * g1) : K) * q11 + (g2 : K) * q12 + (g2 : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz1 hf1) hf2))
    ((mul_eq_zero.mp (show (((g1 * g2) * r2) * (g1 + g2)) * U 12 = 0 by linear_combination ((g1 ^ 2) : K) * q11 + (((-1) * g1 * g2) : K) * q12 + ((g2 ^ 2) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf1) hf2))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r1) * r2) * (g1 + g2)) * U 13 = 0 by linear_combination ((((-1) * r0 * (g1 ^ 2)) + (g1 * g2 * r1)) : K) * q11 + (((g1 * g2 * r0) + (g1 * g2 * r1)) : K) * q12 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * r1 * (g2 ^ 2))) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf5) hf1) hf2))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r1) * r2) * (g1 + g2)) * U 14 = 0 by linear_combination ((r0 * (g1 ^ 2)) : K) * q11 + (((-1) * g1 * g2 * r0) : K) * q12 + ((r0 * (g2 ^ 2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf5) hf1) hf2))

theorem s12_onto_B1p1_158_1 (a3 g1 g2 r0 r1 r2 : K) (hf0 : r0 ≠ 0) (hf1 : r2 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : (a3 + (g1 * r1) + (g2 * r1)) ≠ 0) (hf4 : a3 ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 1 := by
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
  have q5 := hU 16
  rw [s12ColN_1_16] at q5
  have q6 := hU 17
  rw [s12ColN_1_17] at q6
  have q7 := hU 18
  rw [s12ColN_1_18] at q7
  have q8 := hU 22
  rw [s12ColN_1_22] at q8
  have q9 := hU 23
  rw [s12ColN_1_23] at q9
  have q10 := hU 24
  rw [s12ColN_1_24] at q10
  have q11 := hU 1
  rw [s12ColN_1_1] at q11
  have q12 := hU 3
  rw [s12ColN_1_3] at q12
  have q13 := hU 4
  rw [s12ColN_1_4] at q13
  have q14 := hU 19
  rw [s12ColN_1_19] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show (r2 * (g1 + g2)) * U 1 = 0 by linear_combination (((g1 * r2) + (g2 * r2)) : K) * q1 + ((g2 * r0) : K) * q11)).resolve_left (mul_ne_zero hf1 hf2))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q2 + (((-1) * g1 * g2 * r0) : K) * q11 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf1) hf2))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 3 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q3 + (((-1) * r0 * (g1 ^ 2)) : K) * q11 + ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q12 + (((r0 * (g2 ^ 2)) + ((-1) * r0 * (g1 ^ 2))) : K) * q13 + ((((-1) * r1 * r2 * (g2 ^ 2)) + ((-1) * g1 * g2 * r1 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf1) hf2))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 4 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g1 * r2 * (g2 ^ 2)) + (2 * g2 * r2 * (g1 ^ 2))) : K) * q4 + ((((-1) * a3 * (g1 ^ 2)) + (g1 * r1 * (g2 ^ 2)) + (g2 * r1 * (g1 ^ 2))) : K) * q11 + ((((-1) * a3 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q12 + ((((-1) * a3 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q13 + (((r1 * r2 * (g2 ^ 3)) + (g2 * r1 * r2 * (g1 ^ 2)) + (2 * g1 * r1 * r2 * (g2 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf1) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 5 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q10 + (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf1 (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q9 + (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf1 (pow_ne_zero 2 hf2)))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + ((g1 * g2) : K) * q11 + (((r2 * (g2 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf1) hf2))
    ((mul_eq_zero.mp (show g1 * U 9 = 0 by linear_combination (g1 : K) * q6 + (((-1) * g2) : K) * q14)).resolve_left hz0)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 11 = 0 by linear_combination (g1 : K) * q11 + ((g1 + g2) : K) * q12 + ((g1 + g2) : K) * q13)).resolve_left (mul_ne_zero hf1 (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 12 = 0 by linear_combination (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf1) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * r2 * (g2 ^ 2)) + ((-2) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf1) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show g1 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz0)

theorem s12_onto_B1p1_158_2 (a3 g1 g2 r0 r1 r2 : K) (hf0 : r0 ≠ 0) (hf1 : r2 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : (a3 + (g1 * r1) + (g2 * r1)) ≠ 0) (hf4 : a3 ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 2 := by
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
  have q6 := hU 19
  rw [s12ColN_2_19] at q6
  have q7 := hU 20
  rw [s12ColN_2_20] at q7
  have q8 := hU 22
  rw [s12ColN_2_22] at q8
  have q9 := hU 23
  rw [s12ColN_2_23] at q9
  have q10 := hU 25
  rw [s12ColN_2_25] at q10
  have q11 := hU 1
  rw [s12ColN_2_1] at q11
  have q12 := hU 2
  rw [s12ColN_2_2] at q12
  have q13 := hU 4
  rw [s12ColN_2_4] at q13
  have q14 := hU 17
  rw [s12ColN_2_17] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q11 + (((r0 * (g1 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q12 + (((r0 * (g1 ^ 3)) + ((-1) * r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf1 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q2 + (((-1) * g1 * g2 * r0) : K) * q11 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf1) hf2))
    ((mul_eq_zero.mp (show ((g1 * g2) * r2) * U 3 = 0 by linear_combination ((g1 * g2 * r2) : K) * q3 + ((r0 * (g2 ^ 2)) : K) * q13 + (((-1) * r1 * r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hz1) hf1))
    ((mul_eq_zero.mp (show (g2 * r2) * U 4 = 0 by linear_combination ((g2 * r2) : K) * q4 + ((g2 * r1) : K) * q11 + ((g2 * r1) : K) * q12 + ((g2 * r1) : K) * q13 + ((g1 * r1 * r2) : K) * q14)).resolve_left (mul_ne_zero hz1 hf1))
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q9 + ((g1 * (g2 ^ 2)) : K) * q11 + (((g1 * (g2 ^ 2)) + (g2 * (g1 ^ 2))) : K) * q12 + (((g2 ^ 3) + (g1 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf1 (pow_ne_zero 2 hz0)) hf2))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 8 = 0 by linear_combination (((g2 * r2 * (g1 ^ 3)) + (r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * q7 + (((g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q11 + (((g2 * (g1 ^ 3)) + ((-1) * g1 * (g2 ^ 3))) : K) * q12 + ((((-1) * (g2 ^ 4)) + (g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q13 + (((r2 * (g1 ^ 4)) + (g2 * r2 * (g1 ^ 3))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf1) (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show g2 * U 9 = 0 by linear_combination (g2 : K) * q6 + (((-1) * g1) : K) * q14)).resolve_left hz1)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf1 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf1 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((g2 * r2) * (g1 ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((-1) * g1 * g2) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz1 hf1) (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show g2 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)

theorem s12_onto_B1p1_158_3 (a3 g1 g2 r0 r1 r2 : K) (hf0 : r0 ≠ 0) (hf1 : r2 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : (a3 + (g1 * r1) + (g2 * r1)) ≠ 0) (hf4 : a3 ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 8
  rw [s12ColN_3_8] at q1
  have q2 := hU 11
  rw [s12ColN_3_11] at q2
  have q3 := hU 13
  rw [s12ColN_3_13] at q3
  have q4 := hU 15
  rw [s12ColN_3_15] at q4
  have q5 := hU 17
  rw [s12ColN_3_17] at q5
  have q6 := hU 19
  rw [s12ColN_3_19] at q6
  have q7 := hU 21
  rw [s12ColN_3_21] at q7
  have q8 := hU 22
  rw [s12ColN_3_22] at q8
  have q9 := hU 24
  rw [s12ColN_3_24] at q9
  have q10 := hU 25
  rw [s12ColN_3_25] at q10
  have q11 := hU 1
  rw [s12ColN_3_1] at q11
  have q12 := hU 2
  rw [s12ColN_3_2] at q12
  have q13 := hU 3
  rw [s12ColN_3_3] at q13
  have q14 := hU 18
  rw [s12ColN_3_18] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + ((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q11 + ((((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q12 + (((r0 * (g1 ^ 3)) + ((-1) * a3 * (g1 ^ 2)) + ((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + ((-2) * a3 * g1 * g2) + (2 * g2 * r0 * (g1 ^ 2))) : K) * q13 + (((r0 * r2 * (g1 ^ 3)) + ((-1) * a3 * r2 * (g1 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q2 + ((((-1) * r1 * (g2 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g1 * r1 * (g2 ^ 2))) : K) * q11 + (((r0 * (g1 ^ 3)) + ((-1) * r1 * (g2 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g1 * r1 * (g2 ^ 2))) : K) * q12 + ((((-1) * r1 * (g2 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 2)) + ((-1) * g2 * r1 * (g1 ^ 2)) + ((-2) * g1 * r1 * (g2 ^ 2))) : K) * q13 + ((((-1) * g1 * r1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r1 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show (g1 * r2) * U 3 = 0 by linear_combination ((g1 * r2) : K) * q3 + ((((-1) * g2 * r0) + ((-1) * g2 * r1)) : K) * q11 + ((((-1) * g2 * r0) + ((-1) * g2 * r1)) : K) * q12 + ((((-1) * g1 * r1) + ((-1) * g2 * r0) + ((-1) * g2 * r1)) : K) * q13 + ((((-1) * g1 * r0 * r2) + ((-1) * g1 * r1 * r2)) : K) * q14)).resolve_left (mul_ne_zero hz0 hf1))
    ((mul_eq_zero.mp (show r2 * U 4 = 0 by linear_combination (r2 : K) * q4 + (r1 : K) * q11 + (r1 : K) * q12 + (r1 : K) * q13)).resolve_left hf1)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q9 + (((-1) * (g2 ^ 2)) : K) * q11 + (((g1 ^ 2) + ((-1) * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf1) hf2))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + (((g1 ^ 2) + (g2 ^ 2) + (g1 * g2)) : K) * q11 + (((g2 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf1) hf2))
    ((mul_eq_zero.mp (show (g1 * r2) * U 9 = 0 by linear_combination ((g1 * r2) : K) * q6 + (((-1) * g2) : K) * q11 + (((-1) * g2) : K) * q12 + ((((-1) * g1) + ((-1) * g2)) : K) * q13 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hz0 hf1))
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 10 = 0 by linear_combination ((r2 * (g1 ^ 2)) : K) * q5 + (((-1) * (g2 ^ 2)) : K) * q11 + (((-1) * (g2 ^ 2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * g1 * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero hf1 (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination ((g2 ^ 2) : K) * q11 + (((g2 ^ 2) + ((-1) * (g1 ^ 2))) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2)) + ((-1) * g2 * (g1 ^ 2))) : K) * q11 + ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 3)) + ((-1) * g2 * (g1 ^ 2)) + ((-2) * g1 * (g2 ^ 2))) : K) * q13 + ((((-1) * r2 * (g1 ^ 3)) + ((-1) * g1 * r2 * (g2 ^ 2)) + ((-2) * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf1) (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show g2 * U 13 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 14 = 0 by linear_combination (g2 : K) * q11 + (g2 : K) * q12 + ((g1 + g2) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hf1 (pow_ne_zero 2 hz0)))

theorem s12_onto_B1p1_158_4 (a3 g1 g2 r0 r1 r2 : K) (hf0 : r0 ≠ 0) (hf1 : r2 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : (a3 + (g1 * r1) + (g2 * r1)) ≠ 0) (hf4 : a3 ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) (((-1) * g2 * r0)) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 4 := by
  intro U hU
  have q0 := hU 5
  rw [s12ColN_4_5] at q0
  have q1 := hU 9
  rw [s12ColN_4_9] at q1
  have q2 := hU 12
  rw [s12ColN_4_12] at q2
  have q3 := hU 14
  rw [s12ColN_4_14] at q3
  have q4 := hU 15
  rw [s12ColN_4_15] at q4
  have q5 := hU 18
  rw [s12ColN_4_18] at q5
  have q6 := hU 20
  rw [s12ColN_4_20] at q6
  have q7 := hU 21
  rw [s12ColN_4_21] at q7
  have q8 := hU 23
  rw [s12ColN_4_23] at q8
  have q9 := hU 24
  rw [s12ColN_4_24] at q9
  have q10 := hU 25
  rw [s12ColN_4_25] at q10
  have q11 := hU 1
  rw [s12ColN_4_1] at q11
  have q12 := hU 2
  rw [s12ColN_4_2] at q12
  have q13 := hU 3
  rw [s12ColN_4_3] at q13
  have q14 := hU 6
  rw [s12ColN_4_6] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0)
    ((mul_eq_zero.mp (show (r2 * (g1 + g2)) * U 1 = 0 by linear_combination (((g1 * r2) + (g2 * r2)) : K) * q1 + (a3 : K) * q11)).resolve_left (mul_ne_zero hf1 hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q2 + ((a3 * r0) : K) * q12 + ((((-1) * a3 * r2) + ((-1) * g1 * r1 * r2) + ((-1) * g2 * r1 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hf1) hf2))
    ((mul_eq_zero.mp (show r2 * U 3 = 0 by linear_combination (r2 : K) * q3 + (((-1) * r1) : K) * q13)).resolve_left hf1)
    ((mul_eq_zero.mp (show r2 * U 4 = 0 by linear_combination (r2 : K) * q4 + (r1 : K) * q11 + (r1 : K) * q12 + (r1 : K) * q13)).resolve_left hf1)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q9 + ((g1 * r0) : K) * q12 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hf1) hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 7 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q8 + ((g2 * r0) : K) * q12 + (((-1) * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hf1) hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q7 + (((g1 * r0) + (g2 * r0)) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hf1) hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q6 + (((-1) * g2 * r0) : K) * q12 + ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K) * q13 + ((g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hf1) hf2))
    ((mul_eq_zero.mp (show r0 * U 10 = 0 by linear_combination (r0 : K) * q5 + ((-1) : K) * q14)).resolve_left hf0)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * r0) : K) * q12 + (r2 : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hf1) hf2))
    ((mul_eq_zero.mp (show (((g2 * r0) * r2) * (g1 + g2)) * U 12 = 0 by linear_combination (((-1) * g2 * r0) : K) * q11 + ((((-1) * g1 * r2) + ((-1) * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) hf1) hf2))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 13 = 0 by linear_combination (((-1) * r0 * (g2 ^ 2)) : K) * q11 + (((-1) * r0 * (g2 ^ 2)) : K) * q12 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13 + ((r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf0) hf1) hf2))
    ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 14 = 0 by linear_combination ((g2 * r0) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf0) hf1) hf2))

theorem s12_cert_B1p1_159 (a2 a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    DualSuppInv ({1, 2, 3, 4} : Finset (Fin 5)) (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) ({11} : Finset (Fin 15)) := by
  intro W hW
  have p0 : ∀ U ∈ W, ((g1 * g2 * r0) : K) * U 0 + ((r2 * (g1 ^ 2)) : K) * U 1 + (((g1 * r0 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((2 : Fin 26), ((g1 * g2 * r0) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((6 : Fin 26), ((r2 * (g1 ^ 2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_4, s12ColN_1_6] at key
    linear_combination key
  have p1 : ∀ U ∈ W, ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * U 0 + ((((-1) * g1 * r0 * r2 * (g2 ^ 2)) + ((-1) * g2 * r0 * r2 * (g1 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (((a3 * g1) + ((-1) * g1 * g2 * r0)) : K)), ((2 : Fin 26), ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K)), ((4 : Fin 26), ((((-1) * r0 * (g1 ^ 2)) + ((-1) * r0 * (g2 ^ 2)) + ((-2) * g1 * g2 * r0)) : K)), ((8 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K)), ((9 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_8, s12ColN_2_9]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_4, s12ColN_1_8, s12ColN_1_9] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (((r0 * (g1 ^ 2)) + (g1 * g2 * r0)) : K) * U 0 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 3 + (((a2 * r2 * (g1 ^ 2)) + (a2 * g1 * g2 * r2) + (g1 * r0 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((2 : Fin 26), (((r0 * (g1 ^ 2)) + (g1 * g2 * r0)) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((11 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_11]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_4, s12ColN_1_11] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (((a3 * (g1 ^ 2)) + (a3 * g1 * g2)) : K) * U 0 + (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * U 4 + (((a3 * g1 * r2 * (g2 ^ 2)) + (a3 * g2 * r2 * (g1 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((a3 * g1 * g2) : K)), ((2 : Fin 26), (((a3 * (g1 ^ 2)) + (a3 * g1 * g2)) : K)), ((4 : Fin 26), (((a3 * (g2 ^ 2)) + (a3 * g1 * g2)) : K)), ((12 : Fin 26), (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_12]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_4, s12ColN_1_12] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (((g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2))) : K) * U 0 + (((a3 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r2)) : K) * U 9 + (((g1 * r0 * r2 * (g2 ^ 3)) + (r0 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * r0 * (g2 ^ 2)) : K)), ((2 : Fin 26), (((g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2))) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + (2 * g1 * r0 * (g2 ^ 2))) : K)), ((8 : Fin 26), ((((-1) * g1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r2 * (g1 ^ 2))) : K)), ((17 : Fin 26), (((a3 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_8, s12ColN_2_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_4, s12ColN_1_8, s12ColN_1_17] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (((a3 * g1 * (g2 ^ 2)) + (a3 * g2 * (g1 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 3)) + ((-1) * r0 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 0 + (((a3 * r2 * (g1 ^ 3)) + (a3 * g2 * r2 * (g1 ^ 2))) : K) * U 8 + (((a3 * g1 * r2 * (g2 ^ 3)) + (a3 * g2 * r2 * (g1 ^ 3)) + ((-1) * r0 * r2 * (g1 ^ 2) * (g2 ^ 3)) + ((-1) * r0 * r2 * (g1 ^ 3) * (g2 ^ 2)) + (2 * a3 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (((a3 * g1 * (g2 ^ 2)) + (a3 * g2 * (g1 ^ 2)) + ((-1) * r0 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((2 : Fin 26), (((a3 * g1 * (g2 ^ 2)) + (a3 * g2 * (g1 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 3)) + ((-1) * r0 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((4 : Fin 26), (((a3 * (g2 ^ 3)) + (a3 * g2 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 3)) + ((-1) * g2 * r0 * (g1 ^ 3)) + ((-2) * r0 * (g1 ^ 2) * (g2 ^ 2)) + (2 * a3 * g1 * (g2 ^ 2))) : K)), ((8 : Fin 26), (((g2 * r2 * (g1 ^ 3)) + (r2 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((18 : Fin 26), (((a3 * r2 * (g1 ^ 3)) + (a3 * g2 * r2 * (g1 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_8, s12ColN_2_18]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_4, s12ColN_1_8, s12ColN_1_18] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (((g1 ^ 2) + (g1 * g2)) : K) * U 0 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 5 + (((g1 * r2 * (g2 ^ 2)) + (g2 * r2 * (g1 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2) : K)), ((2 : Fin 26), (((g1 ^ 2) + (g1 * g2)) : K)), ((4 : Fin 26), (((g2 ^ 2) + (g1 * g2)) : K)), ((24 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_24]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_4, s12ColN_1_24] at key
    linear_combination key
  have p7 : ∀ U ∈ W, ((a3 * g2 * r0) : K) * U 0 + ((a3 * g1 * r2) : K) * U 1 + (((a3 * r0 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r0 * r2)) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), (((a3 * g1 * r0) + (a3 * g2 * r0)) : K)), ((2 : Fin 26), ((a3 * g2 * r0) : K)), ((3 : Fin 26), (((a3 * g1 * r0) + (a3 * g2 * r0)) : K)), ((6 : Fin 26), ((a3 * g1 * r2) : K)), ((9 : Fin 26), (((r0 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_3, s12ColN_3_6, s12ColN_3_9]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3, s12ColN_1_6, s12ColN_1_9] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (((g1 * g2 * (r0 ^ 2)) + ((-1) * a2 * g2 * r0)) : K) * U 0 + ((((-1) * a2 * g1 * r2) + ((-1) * g1 * g2 * r0 * r2)) : K) * U 1 + (((r0 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r2)) : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), (((-1) * a2 * g2 * r0) : K)), ((2 : Fin 26), (((g1 * g2 * (r0 ^ 2)) + ((-1) * a2 * g2 * r0)) : K)), ((3 : Fin 26), ((((-1) * a2 * g1 * r0) + ((-1) * a2 * g2 * r0)) : K)), ((6 : Fin 26), ((((-1) * a2 * g1 * r2) + ((-1) * g1 * g2 * r0 * r2)) : K)), ((10 : Fin 26), (((r0 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_3, s12ColN_3_6, s12ColN_3_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3, s12ColN_1_6, s12ColN_1_10] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p10 : ∀ U ∈ W, ((g2 * r0) : K) * U 0 + (((-1) * g2 * r2) : K) * U 1 + (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * U 6 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((2 : Fin 26), ((g2 * r0) : K)), ((6 : Fin 26), (((-1) * g2 * r2) : K)), ((23 : Fin 26), (((g1 * r0 * r2) + (g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_2, s12ColN_3_6, s12ColN_3_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_6, s12ColN_1_23] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 3 (by decide) (sparseVec [((5 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_5]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_5] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (((r0 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r2)) : K) * U 1 + (((a3 * r0 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r0 * r2)) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), (((a3 * g1 * r0) + (a3 * g2 * r0)) : K)), ((2 : Fin 26), ((a3 * g2 * r0) : K)), ((3 : Fin 26), (((a3 * g1 * r0) + (a3 * g2 * r0)) : K)), ((6 : Fin 26), ((a3 * g1 * r2) : K)), ((9 : Fin 26), (((r0 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_3, s12ColN_3_6, s12ColN_3_9]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_6, s12ColN_4_9] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 4 (by decide) 3 (by decide) (sparseVec [((2 : Fin 26), ((g2 * r0) : K)), ((6 : Fin 26), (((-1) * g2 * r2) : K)), ((23 : Fin 26), (((g1 * r0 * r2) + (g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_2, s12ColN_3_6, s12ColN_3_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_2, s12ColN_4_6, s12ColN_4_23] at key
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
  exact s03_supp_of _ U
    (Or.inr (by linear_combination (1 : K) * q11))
    (Or.inr ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 1 = 0 by linear_combination (1 : K) * q0 + (1 : K) * q1 + ((r0 * (g1 ^ 2)) : K) * q11)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz0))))
    (Or.inr ((mul_eq_zero.mp (show (((r0 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 2 = 0 by linear_combination ((a2 + (g2 * r0)) : K) * q0 + ((a2 + (g2 * r0)) : K) * q1 + (g1 : K) * q8 + (((a2 * r0 * (g1 ^ 2)) + (a2 * g1 * g2 * r0)) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf0) (pow_ne_zero 2 hz0)) hf2)))
    (Or.inr ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 3 = 0 by linear_combination ((a2 + (g2 * r0)) : K) * q1 + ((g2 * r0) : K) * q2 + (((a2 * r0 * (g1 ^ 2)) + (a2 * g1 * g2 * r0)) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf1) hf0) hf2)))
    (Or.inr ((mul_eq_zero.mp (show (((r0 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 4 = 0 by linear_combination (a3 : K) * q1 + (r0 : K) * q3)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf0) (pow_ne_zero 2 hz0)) hf2)))
    (Or.inr ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 5 = 0 by linear_combination (1 : K) * q1 + (r0 : K) * q6)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf1) hf0) hf2)))
    (Or.inr ((mul_eq_zero.mp (show (((r0 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 6 = 0 by linear_combination (g2 : K) * q0 + (g2 : K) * q1 + ((g1 ^ 2) : K) * q10)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf0) (pow_ne_zero 2 hz0)) hf2)))
    (Or.inr ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 7 = 0 by linear_combination (1 : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2)))
    (Or.inr ((mul_eq_zero.mp (show ((((a3 * r0) * r2) * (g1 ^ 2)) * (g1 + g2)) * U 8 = 0 by linear_combination (((a3 * g1) + (a3 * g2) + ((-1) * g1 * g2 * r0)) : K) * q1 + (r0 : K) * q5 + (((a3 * r0 * (g1 ^ 3)) + (a3 * g2 * r0 * (g1 ^ 2))) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hf1) hf0) (pow_ne_zero 2 hz0)) hf2)))
    (Or.inr ((mul_eq_zero.mp (show (((a3 * g1) * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (g2 : K) * q1 + (1 : K) * q4)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hz0) hf0) hf2)))
    (Or.inr (by linear_combination (1 : K) * q9))
    (Or.inl (by decide))
    (Or.inr ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 12 = 0 by linear_combination ((-1) : K) * q1 + ((((-1) * r0 * (g1 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf1) hf0) hf2)))
    (Or.inr ((mul_eq_zero.mp (show ((((a3 * r0) * r2) * (g1 ^ 2)) * (g1 + g2)) * U 13 = 0 by linear_combination (((-1) * a3) : K) * q0 + (((-1) * a3) : K) * q1 + (g1 : K) * q7 + ((((-1) * a3 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2 * r0)) : K) * q11)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hf1) hf0) (pow_ne_zero 2 hz0)) hf2)))
    (Or.inr ((mul_eq_zero.mp (show ((((a3 * r0) * r2) * (g1 ^ 2)) * (g1 + g2)) * U 14 = 0 by linear_combination ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K) * q0 + ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K) * q1 + ((((-1) * (g1 ^ 3) * (r0 ^ 2)) + ((-1) * g2 * (g1 ^ 2) * (r0 ^ 2))) : K) * q11 + (g1 : K) * q12)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hf1) hf0) (pow_ne_zero 2 hz0)) hf2)))

theorem s12_onto_B1p1_159_1 (a2 a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 1 := by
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
  have q5 := hU 16
  rw [s12ColN_1_16] at q5
  have q6 := hU 17
  rw [s12ColN_1_17] at q6
  have q7 := hU 18
  rw [s12ColN_1_18] at q7
  have q8 := hU 22
  rw [s12ColN_1_22] at q8
  have q9 := hU 23
  rw [s12ColN_1_23] at q9
  have q10 := hU 24
  rw [s12ColN_1_24] at q10
  have q11 := hU 1
  rw [s12ColN_1_1] at q11
  have q12 := hU 3
  rw [s12ColN_1_3] at q12
  have q13 := hU 4
  rw [s12ColN_1_4] at q13
  have q14 := hU 19
  rw [s12ColN_1_19] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show (r2 * (g1 + g2)) * U 1 = 0 by linear_combination (((g1 * r2) + (g2 * r2)) : K) * q1 + ((g2 * r0) : K) * q11)).resolve_left (mul_ne_zero hf0 hf2))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g1 * r2 * (g2 ^ 2)) + (2 * g2 * r2 * (g1 ^ 2))) : K) * q2 + (((a2 * g1 * g2) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q11 + ((((-1) * a2 * (g1 ^ 2)) + ((-1) * a2 * g1 * g2) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q12 + (((a2 * (g2 ^ 2)) + (a2 * g1 * g2) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 3 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g1 * r2 * (g2 ^ 2)) + (2 * g2 * r2 * (g1 ^ 2))) : K) * q3 + (((a2 * (g1 ^ 2)) + ((-1) * r0 * (g1 ^ 3))) : K) * q11 + (((a2 * (g1 ^ 2)) + ((-1) * r0 * (g1 ^ 3)) + (a2 * g1 * g2) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q12 + ((((-1) * a2 * (g2 ^ 2)) + ((-1) * r0 * (g1 ^ 3)) + ((-1) * a2 * g1 * g2) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 4 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q4 + (((-1) * a3 * g1) : K) * q11 + ((((-1) * a3 * g1) + ((-1) * a3 * g2)) : K) * q12 + ((((-1) * a3 * g1) + ((-1) * a3 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 5 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q10 + (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q9 + (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf2)))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + ((g1 * g2) : K) * q11 + (((r2 * (g2 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf2))
    ((mul_eq_zero.mp (show g1 * U 9 = 0 by linear_combination (g1 : K) * q6 + (((-1) * g2) : K) * q14)).resolve_left hz0)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 11 = 0 by linear_combination (g1 : K) * q11 + ((g1 + g2) : K) * q12 + ((g1 + g2) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 12 = 0 by linear_combination (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * r2 * (g2 ^ 2)) + ((-2) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show g1 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz0)

theorem s12_onto_B1p1_159_2 (a2 a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 2 := by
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
  have q6 := hU 19
  rw [s12ColN_2_19] at q6
  have q7 := hU 20
  rw [s12ColN_2_20] at q7
  have q8 := hU 22
  rw [s12ColN_2_22] at q8
  have q9 := hU 23
  rw [s12ColN_2_23] at q9
  have q10 := hU 25
  rw [s12ColN_2_25] at q10
  have q11 := hU 1
  rw [s12ColN_2_1] at q11
  have q12 := hU 2
  rw [s12ColN_2_2] at q12
  have q13 := hU 4
  rw [s12ColN_2_4] at q13
  have q14 := hU 17
  rw [s12ColN_2_17] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q11 + (((r0 * (g1 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q12 + (((r0 * (g1 ^ 3)) + ((-1) * r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q2 + (((a2 * (g1 ^ 2)) + (a2 * g1 * g2) + (g1 * r0 * (g2 ^ 2))) : K) * q11 + (((a2 * (g1 ^ 2)) + (a2 * g1 * g2) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2))) : K) * q12 + (((a2 * (g1 ^ 2)) + (a2 * (g2 ^ 2)) + (r0 * (g2 ^ 3)) + (g1 * r0 * (g2 ^ 2)) + (2 * a2 * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show (g1 * r2) * U 3 = 0 by linear_combination ((g1 * r2) : K) * q3 + (((-1) * a2) : K) * q13)).resolve_left (mul_ne_zero hz0 hf0))
    (by linear_combination (1 : K) * q4)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q9 + ((g1 * (g2 ^ 2)) : K) * q11 + (((g1 * (g2 ^ 2)) + (g2 * (g1 ^ 2))) : K) * q12 + (((g2 ^ 3) + (g1 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 8 = 0 by linear_combination (((g2 * r2 * (g1 ^ 3)) + (r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * q7 + (((g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q11 + (((g2 * (g1 ^ 3)) + ((-1) * g1 * (g2 ^ 3))) : K) * q12 + ((((-1) * (g2 ^ 4)) + (g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q13 + (((r2 * (g1 ^ 4)) + (g2 * r2 * (g1 ^ 3))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show g2 * U 9 = 0 by linear_combination (g2 : K) * q6 + (((-1) * g1) : K) * q14)).resolve_left hz1)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((g2 * r2) * (g1 ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((-1) * g1 * g2) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show g2 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)

theorem s12_onto_B1p1_159_3 (a2 a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 8
  rw [s12ColN_3_8] at q1
  have q2 := hU 11
  rw [s12ColN_3_11] at q2
  have q3 := hU 13
  rw [s12ColN_3_13] at q3
  have q4 := hU 15
  rw [s12ColN_3_15] at q4
  have q5 := hU 17
  rw [s12ColN_3_17] at q5
  have q6 := hU 19
  rw [s12ColN_3_19] at q6
  have q7 := hU 21
  rw [s12ColN_3_21] at q7
  have q8 := hU 22
  rw [s12ColN_3_22] at q8
  have q9 := hU 24
  rw [s12ColN_3_24] at q9
  have q10 := hU 25
  rw [s12ColN_3_25] at q10
  have q11 := hU 1
  rw [s12ColN_3_1] at q11
  have q12 := hU 2
  rw [s12ColN_3_2] at q12
  have q13 := hU 3
  rw [s12ColN_3_3] at q13
  have q14 := hU 18
  rw [s12ColN_3_18] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + ((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q11 + ((((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q12 + (((r0 * (g1 ^ 3)) + ((-1) * a3 * (g1 ^ 2)) + ((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + ((-2) * a3 * g1 * g2) + (2 * g2 * r0 * (g1 ^ 2))) : K) * q13 + (((r0 * r2 * (g1 ^ 3)) + ((-1) * a3 * r2 * (g1 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show (((g1 * g2) * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((g1 * r2 * (g2 ^ 2)) + (g2 * r2 * (g1 ^ 2))) : K) * q2 + (((-1) * r0 * (g2 ^ 3)) : K) * q11 + ((((-1) * r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2))) : K) * q12 + ((((-1) * r0 * (g2 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q13 + ((((-1) * a2 * r2 * (g1 ^ 2)) + ((-1) * a2 * g1 * g2 * r2) + ((-1) * g1 * r0 * r2 * (g2 ^ 2)) + ((-1) * g2 * r0 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf0) hf2))
    ((mul_eq_zero.mp (show ((g1 * g2) * r2) * U 3 = 0 by linear_combination ((g1 * g2 * r2) : K) * q3 + ((a2 * g2) : K) * q11 + ((a2 * g2) : K) * q12 + ((a2 * g2) : K) * q13 + ((a2 * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hz1) hf0))
    (by linear_combination (1 : K) * q4)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q9 + (((-1) * (g2 ^ 2)) : K) * q11 + (((g1 ^ 2) + ((-1) * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf2))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + (((g1 ^ 2) + (g2 ^ 2) + (g1 * g2)) : K) * q11 + (((g2 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf2))
    ((mul_eq_zero.mp (show (g1 * r2) * U 9 = 0 by linear_combination ((g1 * r2) : K) * q6 + (((-1) * g2) : K) * q11 + (((-1) * g2) : K) * q12 + ((((-1) * g1) + ((-1) * g2)) : K) * q13 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hz0 hf0))
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 10 = 0 by linear_combination ((r2 * (g1 ^ 2)) : K) * q5 + (((-1) * (g2 ^ 2)) : K) * q11 + (((-1) * (g2 ^ 2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * g1 * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination ((g2 ^ 2) : K) * q11 + (((g2 ^ 2) + ((-1) * (g1 ^ 2))) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2)) + ((-1) * g2 * (g1 ^ 2))) : K) * q11 + ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 3)) + ((-1) * g2 * (g1 ^ 2)) + ((-2) * g1 * (g2 ^ 2))) : K) * q13 + ((((-1) * r2 * (g1 ^ 3)) + ((-1) * g1 * r2 * (g2 ^ 2)) + ((-2) * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show g2 * U 13 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 14 = 0 by linear_combination (g2 : K) * q11 + (g2 : K) * q12 + ((g1 + g2) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz0)))

theorem s12_onto_B1p1_159_4 (a2 a3 g1 g2 r0 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) (0) (0) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 4 := by
  intro U hU
  have q0 := hU 5
  rw [s12ColN_4_5] at q0
  have q1 := hU 9
  rw [s12ColN_4_9] at q1
  have q2 := hU 12
  rw [s12ColN_4_12] at q2
  have q3 := hU 14
  rw [s12ColN_4_14] at q3
  have q4 := hU 15
  rw [s12ColN_4_15] at q4
  have q5 := hU 18
  rw [s12ColN_4_18] at q5
  have q6 := hU 20
  rw [s12ColN_4_20] at q6
  have q7 := hU 21
  rw [s12ColN_4_21] at q7
  have q8 := hU 23
  rw [s12ColN_4_23] at q8
  have q9 := hU 24
  rw [s12ColN_4_24] at q9
  have q10 := hU 25
  rw [s12ColN_4_25] at q10
  have q11 := hU 1
  rw [s12ColN_4_1] at q11
  have q12 := hU 2
  rw [s12ColN_4_2] at q12
  have q13 := hU 3
  rw [s12ColN_4_3] at q13
  have q14 := hU 6
  rw [s12ColN_4_6] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0)
    ((mul_eq_zero.mp (show (r2 * (g1 + g2)) * U 1 = 0 by linear_combination (((g1 * r2) + (g2 * r2)) : K) * q1 + (a3 : K) * q11)).resolve_left (mul_ne_zero hf0 hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q2 + ((a3 * r0) : K) * q12 + (((-1) * a3 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    (by linear_combination (1 : K) * q3)
    (by linear_combination (1 : K) * q4)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q9 + ((g1 * r0) : K) * q12 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 7 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q8 + ((g2 * r0) : K) * q12 + (((-1) * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q7 + (((g1 * r0) + (g2 * r0)) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q6 + (((-1) * g2 * r0) : K) * q12 + ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K) * q13 + ((g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show r0 * U 10 = 0 by linear_combination (r0 : K) * q5 + ((-1) : K) * q14)).resolve_left hf1)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * r0) : K) * q12 + (r2 : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show (((g2 * r0) * r2) * (g1 + g2)) * U 12 = 0 by linear_combination (((-1) * g2 * r0) : K) * q11 + ((((-1) * g1 * r2) + ((-1) * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf1) hf0) hf2))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 13 = 0 by linear_combination (((-1) * r0 * (g2 ^ 2)) : K) * q11 + (((-1) * r0 * (g2 ^ 2)) : K) * q12 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13 + ((r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf1) hf0) hf2))
    ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 14 = 0 by linear_combination ((g2 * r0) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf1) hf0) hf2))

theorem s12_cert_B1p1_160 (a2 a3 g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hf4 : (a2 + (g2 * r0)) ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03NoInv ({0, 1, 2, 3, 4} : Finset (Fin 5)) (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((1 : Fin 26), (1 : K)), ((2 : Fin 26), (1 : K)), ((3 : Fin 26), (1 : K)), ((4 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_4]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3, s12ColN_1_4] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (((-1) * g2 * r0) : K) * U 0 + ((g2 * r2) : K) * U 1 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((2 : Fin 26), (((-1) * g2 * r0) : K)), ((3 : Fin 26), ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K)), ((6 : Fin 26), ((g2 * r2) : K)), ((7 : Fin 26), (((g1 * r2) + (g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_2, s12ColN_4_3, s12ColN_4_6, s12ColN_4_7]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_3, s12ColN_1_6, s12ColN_1_7] at key
    linear_combination key
  have p2 : ∀ U ∈ W, ((g2 * r0) : K) * U 0 + ((g1 * r2) : K) * U 1 + (((a3 * g1 * r2) + (a3 * g2 * r2)) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((1 : Fin 26), (((g1 * r0) + (g2 * r0)) : K)), ((2 : Fin 26), ((g2 * r0) : K)), ((3 : Fin 26), (((g1 * r0) + (g2 * r0)) : K)), ((6 : Fin 26), ((g1 * r2) : K)), ((8 : Fin 26), (((g1 * r2) + (g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_6, s12ColN_4_8]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3, s12ColN_1_6, s12ColN_1_8] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (((g1 * g2 * (r0 ^ 2)) + ((-1) * a2 * g2 * r0)) : K) * U 0 + ((((-1) * a2 * g1 * r2) + ((-1) * g1 * g2 * r0 * r2)) : K) * U 1 + (((r0 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r2)) : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((1 : Fin 26), (((-1) * a2 * g2 * r0) : K)), ((2 : Fin 26), (((g1 * g2 * (r0 ^ 2)) + ((-1) * a2 * g2 * r0)) : K)), ((3 : Fin 26), ((((-1) * a2 * g1 * r0) + ((-1) * a2 * g2 * r0)) : K)), ((6 : Fin 26), ((((-1) * a2 * g1 * r2) + ((-1) * g1 * g2 * r0 * r2)) : K)), ((10 : Fin 26), (((r0 * r2 * (g1 ^ 2)) + (g1 * g2 * r0 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_6, s12ColN_4_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3, s12ColN_1_6, s12ColN_1_10] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (((a2 * r0 * (g2 ^ 2)) + (g2 * (g1 ^ 2) * (r0 ^ 2))) : K) * U 0 + ((((-1) * a2 * r2 * (g1 ^ 2)) + ((-1) * g2 * r0 * r2 * (g1 ^ 2))) : K) * U 1 + (((g1 * r0 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2))) : K) * U 3 + (((g1 * r0 * r1 * r2 * (g2 ^ 3)) + (r0 * r1 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((1 : Fin 26), ((a2 * r0 * (g2 ^ 2)) : K)), ((2 : Fin 26), (((a2 * r0 * (g2 ^ 2)) + (g2 * (g1 ^ 2) * (r0 ^ 2))) : K)), ((3 : Fin 26), (((a2 * r0 * (g2 ^ 2)) + (a2 * g1 * g2 * r0)) : K)), ((6 : Fin 26), ((((-1) * a2 * r2 * (g1 ^ 2)) + ((-1) * g2 * r0 * r2 * (g1 ^ 2))) : K)), ((11 : Fin 26), (((g1 * r0 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_6, s12ColN_4_11]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_3, s12ColN_1_6, s12ColN_1_11] at key
    linear_combination key
  have p5 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_16] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (1 : K) * U 9 + (g2 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((17 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_17]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_17] at key
    linear_combination key
  have p7 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 4 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_22] at key
    linear_combination key
  have p8 : ∀ U ∈ W, (((-1) * a2 * g1) : K) * U 0 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * U 2 + (((a2 * r2 * (g1 ^ 2)) + (a2 * g1 * g2 * r2) + (g1 * r0 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2))) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (((-1) * a2 * g1) : K)), ((3 : Fin 26), (((-1) * a2 * g1) : K)), ((4 : Fin 26), ((a2 * g2) : K)), ((10 : Fin 26), (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_4, s12ColN_0_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_3, s12ColN_2_4, s12ColN_2_10] at key
    linear_combination key
  have p9 : ∀ U ∈ W, ((((-1) * r1 * (g2 ^ 3)) + (a2 * g1 * g2) + ((-1) * g1 * r1 * (g2 ^ 2))) : K) * U 0 + (((r2 * (g2 ^ 3)) + (g1 * r2 * (g2 ^ 2))) : K) * U 4 + (((a2 * r2 * (g1 ^ 3)) + (a2 * g2 * r2 * (g1 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 3)) + (r0 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((2 : Fin 26), (((-1) * a2 * (g1 ^ 2)) : K)), ((3 : Fin 26), ((((-1) * r1 * (g2 ^ 3)) + (a2 * g1 * g2) + ((-1) * g1 * r1 * (g2 ^ 2))) : K)), ((4 : Fin 26), (((-1) * a2 * (g2 ^ 2)) : K)), ((11 : Fin 26), (((g1 * r2 * (g2 ^ 2)) + (g2 * r2 * (g1 ^ 2))) : K)), ((14 : Fin 26), (((r2 * (g2 ^ 3)) + (g1 * r2 * (g2 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_2, s12ColN_0_3, s12ColN_0_4, s12ColN_0_11, s12ColN_0_14]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_3, s12ColN_2_4, s12ColN_2_11, s12ColN_2_14] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (1 : K) * U 6 + (g2 : K) * U 11 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((23 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_23] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (1 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 0 (by decide) (sparseVec [((25 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_25]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_25] at key
    linear_combination key
  have p12 : ∀ U ∈ W, ((g1 * g2 * r0) : K) * U 0 + ((r2 * (g1 ^ 2)) : K) * U 1 + (((g1 * r0 * r2 * (g2 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 0 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), ((g1 * g2 * r0) : K)), ((2 : Fin 26), ((g1 * g2 * r0) : K)), ((4 : Fin 26), (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K)), ((6 : Fin 26), ((r2 * (g1 ^ 2)) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_6]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_1, s12ColN_0_2, s12ColN_0_4, s12ColN_0_6] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (((a3 * g1 * (g2 ^ 2)) + (a3 * g2 * (g1 ^ 2)) + ((-1) * r0 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 0 + (((g2 * r2 * (g1 ^ 3)) + (r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 3 + (((a3 * r2 * (g1 ^ 3)) + (a3 * g2 * r2 * (g1 ^ 2))) : K) * U 8 + (((a3 * g1 * r2 * (g2 ^ 3)) + (a3 * g2 * r2 * (g1 ^ 3)) + ((-1) * r0 * r2 * (g1 ^ 2) * (g2 ^ 3)) + ((-1) * r0 * r2 * (g1 ^ 3) * (g2 ^ 2)) + (2 * a3 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 0 (by decide) 2 (by decide) (sparseVec [((1 : Fin 26), (((a3 * g1 * (g2 ^ 2)) + (a3 * g2 * (g1 ^ 2)) + ((-1) * r0 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((2 : Fin 26), (((a3 * g1 * (g2 ^ 2)) + (a3 * g2 * (g1 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 3)) + ((-1) * r0 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((4 : Fin 26), (((a3 * (g2 ^ 3)) + (a3 * g2 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 3)) + ((-1) * g2 * r0 * (g1 ^ 3)) + ((-2) * r0 * (g1 ^ 2) * (g2 ^ 2)) + (2 * a3 * g1 * (g2 ^ 2))) : K)), ((8 : Fin 26), (((g2 * r2 * (g1 ^ 3)) + (r2 * (g1 ^ 2) * (g2 ^ 2))) : K)), ((18 : Fin 26), (((a3 * r2 * (g1 ^ 3)) + (a3 * g2 * r2 * (g1 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_4, s12ColN_2_8, s12ColN_2_18]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_1, s12ColN_0_2, s12ColN_0_4, s12ColN_0_8, s12ColN_0_18] at key
    linear_combination key
  have p14 : ∀ U ∈ W, (((a3 * r0 * (g1 ^ 2)) + (a3 * r0 * (g2 ^ 2)) + (a3 * g1 * g2 * r0)) : K) * U 0 + (((a3 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r2)) : K) * U 1 + (((r0 * r2 * (g1 ^ 3)) + (g2 * r0 * r2 * (g1 ^ 2))) : K) * U 4 + (((a3 * r0 * r2 * (g1 ^ 3)) + (a3 * g1 * r0 * r2 * (g2 ^ 2)) + (2 * a3 * g2 * r0 * r2 * (g1 ^ 2))) : K) * U 13 + (((a3 * g1 * r0 * r2 * (g2 ^ 2)) + (a3 * g2 * r0 * r2 * (g1 ^ 2))) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 0 (by decide) 4 (by decide) (sparseVec [((1 : Fin 26), (((a3 * r0 * (g1 ^ 2)) + (a3 * r0 * (g2 ^ 2)) + (a3 * g1 * g2 * r0)) : K)), ((2 : Fin 26), (((a3 * r0 * (g2 ^ 2)) + (a3 * g1 * g2 * r0)) : K)), ((3 : Fin 26), (((a3 * r0 * (g1 ^ 2)) + (a3 * r0 * (g2 ^ 2)) + (2 * a3 * g1 * g2 * r0)) : K)), ((5 : Fin 26), (((g1 * (g2 ^ 2) * (r0 ^ 2)) + (g2 * (g1 ^ 2) * (r0 ^ 2))) : K)), ((6 : Fin 26), (((a3 * r2 * (g1 ^ 2)) + (a3 * g1 * g2 * r2)) : K)), ((9 : Fin 26), (((r0 * r2 * (g1 ^ 3)) + (g2 * r0 * r2 * (g1 ^ 2))) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_2, s12ColN_4_3, s12ColN_4_5, s12ColN_4_6, s12ColN_4_9]
        linear_combination (((r0 * (g1 ^ 2)) + (g1 * g2 * r0)) : K) * p2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_1, s12ColN_0_2, s12ColN_0_3, s12ColN_0_5, s12ColN_0_6, s12ColN_0_9] at key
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
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0)
    ((mul_eq_zero.mp (show (g2 * r2) * U 1 = 0 by linear_combination ((g2 * r0) : K) * q0 + (1 : K) * q1)).resolve_left (mul_ne_zero hz1 hf0))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((a2 * r0 * (g2 ^ 2)) + (a2 * g1 * g2 * r0)) : K) * q0 + (((a2 * g1) + (g1 * g2 * r0)) : K) * q1 + (g2 : K) * q3)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf1) hf0) hf2))
    ((mul_eq_zero.mp (show (((((a3 * g1) * r0) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 3 = 0 by linear_combination (((g1 * r1 * (g2 ^ 4) * (r0 ^ 2)) + (r1 * (g1 ^ 2) * (g2 ^ 3) * (r0 ^ 2)) + ((-1) * a2 * a3 * r0 * (g2 ^ 3)) + (a2 * a3 * g2 * r0 * (g1 ^ 2))) : K) * q0 + (((a2 * a3 * (g1 ^ 2)) + (a3 * g2 * r0 * (g1 ^ 2)) + (r0 * r1 * (g1 ^ 2) * (g2 ^ 2))) : K) * q1 + (((-1) * g1 * r0 * r1 * (g2 ^ 3)) : K) * q2 + ((a3 * g2) : K) * q4)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hz0) hf1) hf0) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show (((r0 * r2) * (g2 ^ 3)) * (g1 + g2)) * U 4 = 0 by linear_combination (((r0 * r1 * (g2 ^ 4)) + (g1 * r0 * r1 * (g2 ^ 3))) : K) * q0 + (((a2 * (g1 ^ 2)) + (g2 * r0 * (g1 ^ 2))) : K) * q1 + ((g1 * g2) : K) * q3 + (((-1) * g1 * g2 * r0) : K) * q8 + ((g2 * r0) : K) * q9)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf0) (pow_ne_zero 3 hz1)) hf2))
    (by linear_combination (1 : K) * q11)
    ((mul_eq_zero.mp (show (((((g1 + g2) * g1) * r0) * r2) * (a2 + (g2 * r0))) * U 6 = 0 by linear_combination ((a2 * r0 * (g2 ^ 2)) : K) * q0 + (((a2 * g1) + (g1 * g2 * r0)) : K) * q1 + (g2 : K) * q3 + (((-1) * g2 * r0) : K) * q8 + (((a2 * r0 * r2 * (g1 ^ 2)) + (g1 * r2 * (g2 ^ 2) * (r0 ^ 2)) + (g2 * r2 * (g1 ^ 2) * (r0 ^ 2)) + (a2 * g1 * g2 * r0 * r2)) : K) * q10)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf2 hz0) hf1) hf0) hf4))
    (by linear_combination (1 : K) * q7)
    ((mul_eq_zero.mp (show (((((g2 * r0) * r2) * (a3 ^ 2)) * (g1 ^ 2)) * (g1 + g2)) * U 8 = 0 by linear_combination (((g2 * r0 * (a3 ^ 2) * (g1 ^ 3)) + (r0 * (a3 ^ 2) * (g1 ^ 2) * (g2 ^ 2)) + ((-1) * a3 * (g1 ^ 3) * (g2 ^ 2) * (r0 ^ 2)) + ((-1) * r1 * (g1 ^ 2) * (g2 ^ 4) * (r0 ^ 2)) + ((-1) * r1 * (g1 ^ 3) * (g2 ^ 3) * (r0 ^ 2)) + (a2 * a3 * g1 * r0 * (g2 ^ 3)) + ((-1) * a2 * a3 * g2 * r0 * (g1 ^ 3))) : K) * q0 + ((((a3 ^ 2) * (g1 ^ 3)) + (g2 * (a3 ^ 2) * (g1 ^ 2)) + ((-1) * a2 * a3 * (g1 ^ 3)) + ((-1) * r0 * r1 * (g1 ^ 3) * (g2 ^ 2)) + ((-2) * a3 * g2 * r0 * (g1 ^ 3))) : K) * q1 + ((r0 * r1 * (g1 ^ 2) * (g2 ^ 3)) : K) * q2 + (((-1) * a3 * g1 * g2) : K) * q4 + ((((-1) * (a3 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * g2 * (a3 ^ 2)) + (a3 * g1 * r0 * (g2 ^ 2))) : K) * q12 + ((a3 * g2 * r0) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf1) hf0) (pow_ne_zero 2 hf3)) (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((a3 * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (((r0 * (g2 ^ 2)) + (g1 * g2 * r0)) : K) * q0 + (g1 : K) * q1 + (((-1) * g2) : K) * q2 + (((a3 * g1 * r2) + (a3 * g2 * r2)) : K) * q6)).resolve_left (mul_ne_zero (mul_ne_zero hf3 hf0) hf2))
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show ((((((g1 + g2) * g1) * g2) * r0) * r2) * (a2 + (g2 * r0))) * U 11 = 0 by linear_combination (((-1) * a2 * r0 * (g2 ^ 2)) : K) * q0 + ((((-1) * a2 * g1) + ((-1) * g1 * g2 * r0)) : K) * q1 + (((-1) * g2) : K) * q3 + ((g2 * r0) : K) * q8)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf2 hz0) hz1) hf1) hf0) hf4))
    ((mul_eq_zero.mp (show ((((g1 * r0) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q0 + (((-1) * (g1 ^ 2)) : K) * q1 + (g2 : K) * q12)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf1) hf0) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show (((((a3 * g1) * r0) * r2) * (g2 ^ 3)) * ((g1 + g2) ^ 2)) * U 13 = 0 by linear_combination (((g1 * (g2 ^ 5) * (r0 ^ 2)) + ((g1 ^ 2) * (g2 ^ 4) * (r0 ^ 2)) + ((-1) * a3 * r0 * (g2 ^ 5)) + ((-1) * r0 * r1 * (g1 ^ 2) * (g2 ^ 4)) + ((-1) * r0 * r1 * (g1 ^ 3) * (g2 ^ 3)) + ((-2) * a3 * g1 * r0 * (g2 ^ 4)) + ((-2) * a3 * r0 * (g1 ^ 2) * (g2 ^ 3))) : K) * q0 + ((((-1) * a2 * (g1 ^ 4)) + (r0 * (g1 ^ 2) * (g2 ^ 3)) + ((-1) * a3 * g1 * (g2 ^ 3)) + ((-1) * a3 * (g1 ^ 2) * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 4))) : K) * q1 + (((-1) * g1 * r0 * (g2 ^ 4)) : K) * q2 + (((-1) * g2 * (g1 ^ 3)) : K) * q3 + ((g2 * r0 * (g1 ^ 3)) : K) * q8 + (((-1) * g2 * r0 * (g1 ^ 2)) : K) * q9 + ((g2 ^ 3) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hz0) hf1) hf0) (pow_ne_zero 3 hz1)) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show (((a3 * g2) * r2) * (g1 + g2)) * U 14 = 0 by linear_combination ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q0 + (((-1) * g1) : K) * q1 + (g2 : K) * q2)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf3 hz1) hf0) hf2))

theorem s12_onto_B1p1_160_0 (a2 a3 g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hf4 : (a2 + (g2 * r0)) ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 0 := by
  intro U hU
  have q0 := hU 1
  rw [s12ColN_0_1] at q0
  have q1 := hU 6
  rw [s12ColN_0_6] at q1
  have q2 := hU 7
  rw [s12ColN_0_7] at q2
  have q3 := hU 8
  rw [s12ColN_0_8] at q3
  have q4 := hU 9
  rw [s12ColN_0_9] at q4
  have q5 := hU 16
  rw [s12ColN_0_16] at q5
  have q6 := hU 17
  rw [s12ColN_0_17] at q6
  have q7 := hU 18
  rw [s12ColN_0_18] at q7
  have q8 := hU 19
  rw [s12ColN_0_19] at q8
  have q9 := hU 20
  rw [s12ColN_0_20] at q9
  have q10 := hU 21
  rw [s12ColN_0_21] at q10
  have q11 := hU 2
  rw [s12ColN_0_2] at q11
  have q12 := hU 3
  rw [s12ColN_0_3] at q12
  have q13 := hU 4
  rw [s12ColN_0_4] at q13
  have q14 := hU 11
  rw [s12ColN_0_11] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show r2 * U 1 = 0 by linear_combination (r2 : K) * q1 + (((-1) * r0) : K) * q11)).resolve_left hf0)
    ((mul_eq_zero.mp (show r2 * U 2 = 0 by linear_combination (r2 : K) * q2 + (((-1) * r0) : K) * q12)).resolve_left hf0)
    ((mul_eq_zero.mp (show ((((g1 * r1) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 3 = 0 by linear_combination (((g1 * r1 * r2 * (g2 ^ 3)) + (r1 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * q3 + ((a2 * a3 * (g1 ^ 2)) : K) * q11 + (((-1) * a2 * a3 * g1 * g2) : K) * q12 + (((a2 * a3 * (g2 ^ 2)) + ((-1) * g1 * r0 * r1 * (g2 ^ 3)) + ((-1) * r0 * r1 * (g1 ^ 2) * (g2 ^ 2))) : K) * q13 + ((((-1) * a3 * g1 * r2 * (g2 ^ 2)) + ((-1) * a3 * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf5) hf0) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show ((((g1 * r1) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 4 = 0 by linear_combination (((g1 * r1 * r2 * (g2 ^ 3)) + (r1 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * q4 + ((((-1) * a2 * a3 * (g1 ^ 2)) + ((-1) * a3 * g1 * r1 * (g2 ^ 2))) : K) * q11 + (((a2 * a3 * g1 * g2) + ((-1) * a3 * g1 * r1 * (g2 ^ 2))) : K) * q12 + ((((-1) * a2 * a3 * (g2 ^ 2)) + ((-1) * a3 * g1 * r1 * (g2 ^ 2))) : K) * q13 + (((a3 * g1 * r2 * (g2 ^ 2)) + (a3 * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf5) hf0) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show r2 * U 5 = 0 by linear_combination (r2 : K) * q10 + ((-1) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show (((r1 * r2) * (g2 ^ 2)) * (g1 + g2)) * U 6 = 0 by linear_combination (((r1 * r2 * (g2 ^ 3)) + (g1 * r1 * r2 * (g2 ^ 2))) : K) * q9 + (((-1) * a2 * (g1 ^ 2)) : K) * q11 + ((((-1) * r1 * (g2 ^ 3)) + (a2 * g1 * g2) + ((-1) * g1 * r1 * (g2 ^ 2))) : K) * q12 + (((-1) * a2 * (g2 ^ 2)) : K) * q13 + (((g1 * r2 * (g2 ^ 2)) + (g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf5 hf0) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show (((r1 * r2) * (g2 ^ 2)) * (g1 + g2)) * U 7 = 0 by linear_combination (((r1 * r2 * (g2 ^ 3)) + (g1 * r1 * r2 * (g2 ^ 2))) : K) * q8 + ((a2 * (g1 ^ 2)) : K) * q11 + (((-1) * a2 * g1 * g2) : K) * q12 + ((a2 * (g2 ^ 2)) : K) * q13 + ((((-1) * g1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf5 hf0) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r1) * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((g1 * r1 * r2 * (g2 ^ 2)) + (g2 * r1 * r2 * (g1 ^ 2))) : K) * q7 + ((((-1) * a2 * (g1 ^ 2)) + ((-1) * g1 * r1 * (g2 ^ 2)) + ((-1) * g2 * r1 * (g1 ^ 2))) : K) * q11 + ((a2 * g1 * g2) : K) * q12 + (((-1) * a2 * (g2 ^ 2)) : K) * q13 + (((g1 * r2 * (g2 ^ 2)) + (g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf5) hf0) hf2))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r1) * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (((g1 * r1 * r2 * (g2 ^ 2)) + (g2 * r1 * r2 * (g1 ^ 2))) : K) * q6 + ((a2 * (g1 ^ 2)) : K) * q11 + (((-1) * a2 * g1 * g2) : K) * q12 + ((a2 * (g2 ^ 2)) : K) * q13 + ((((-1) * g1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf5) hf0) hf2))
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show ((g2 * r2) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * g1) : K) * q11 + (g2 : K) * q12 + (g2 : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz1 hf0) hf2))
    ((mul_eq_zero.mp (show (((g1 * g2) * r2) * (g1 + g2)) * U 12 = 0 by linear_combination ((g1 ^ 2) : K) * q11 + (((-1) * g1 * g2) : K) * q12 + ((g2 ^ 2) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf0) hf2))
    ((mul_eq_zero.mp (show ((((g1 * r1) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 13 = 0 by linear_combination (((a2 * (g1 ^ 2)) + (g1 * r1 * (g2 ^ 2))) : K) * q11 + (((g1 * r1 * (g2 ^ 2)) + ((-1) * a2 * g1 * g2)) : K) * q12 + (((a2 * (g2 ^ 2)) + ((-1) * r1 * (g2 ^ 3))) : K) * q13 + ((((-1) * g1 * r2 * (g2 ^ 2)) + ((-1) * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf5) hf0) (pow_ne_zero 2 hz1)) hf2))
    ((mul_eq_zero.mp (show ((((g1 * r1) * r2) * (g2 ^ 2)) * (g1 + g2)) * U 14 = 0 by linear_combination (((-1) * a2 * (g1 ^ 2)) : K) * q11 + ((a2 * g1 * g2) : K) * q12 + (((-1) * a2 * (g2 ^ 2)) : K) * q13 + (((g1 * r2 * (g2 ^ 2)) + (g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf5) hf0) (pow_ne_zero 2 hz1)) hf2))

theorem s12_onto_B1p1_160_1 (a2 a3 g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hf4 : (a2 + (g2 * r0)) ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 1 := by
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
  have q5 := hU 16
  rw [s12ColN_1_16] at q5
  have q6 := hU 17
  rw [s12ColN_1_17] at q6
  have q7 := hU 18
  rw [s12ColN_1_18] at q7
  have q8 := hU 22
  rw [s12ColN_1_22] at q8
  have q9 := hU 23
  rw [s12ColN_1_23] at q9
  have q10 := hU 24
  rw [s12ColN_1_24] at q10
  have q11 := hU 1
  rw [s12ColN_1_1] at q11
  have q12 := hU 3
  rw [s12ColN_1_3] at q12
  have q13 := hU 4
  rw [s12ColN_1_4] at q13
  have q14 := hU 19
  rw [s12ColN_1_19] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show (r2 * (g1 + g2)) * U 1 = 0 by linear_combination (((g1 * r2) + (g2 * r2)) : K) * q1 + ((g2 * r0) : K) * q11)).resolve_left (mul_ne_zero hf0 hf2))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g1 * r2 * (g2 ^ 2)) + (2 * g2 * r2 * (g1 ^ 2))) : K) * q2 + (((a2 * g1 * g2) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q11 + ((((-1) * a2 * (g1 ^ 2)) + ((-1) * a2 * g1 * g2) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q12 + (((a2 * (g2 ^ 2)) + (a2 * g1 * g2) + ((-1) * g1 * r0 * (g2 ^ 2)) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 3 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g1 * r2 * (g2 ^ 2)) + (2 * g2 * r2 * (g1 ^ 2))) : K) * q3 + (((a2 * (g1 ^ 2)) + ((-1) * r0 * (g1 ^ 3))) : K) * q11 + (((a2 * (g1 ^ 2)) + ((-1) * r0 * (g1 ^ 3)) + (a2 * g1 * g2) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q12 + ((((-1) * a2 * (g2 ^ 2)) + ((-1) * r0 * (g1 ^ 3)) + ((-1) * a2 * g1 * g2) + ((-1) * g2 * r0 * (g1 ^ 2))) : K) * q13 + ((((-1) * r1 * r2 * (g2 ^ 3)) + ((-1) * g2 * r1 * r2 * (g1 ^ 2)) + ((-2) * g1 * r1 * r2 * (g2 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 4 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g1 * r2 * (g2 ^ 2)) + (2 * g2 * r2 * (g1 ^ 2))) : K) * q4 + ((((-1) * a3 * (g1 ^ 2)) + (g1 * r1 * (g2 ^ 2)) + (g2 * r1 * (g1 ^ 2))) : K) * q11 + ((((-1) * a3 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q12 + ((((-1) * a3 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q13 + (((r1 * r2 * (g2 ^ 3)) + (g2 * r1 * r2 * (g1 ^ 2)) + (2 * g1 * r1 * r2 * (g2 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 5 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q10 + (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (r2 * (g2 ^ 2)) + (2 * g1 * g2 * r2)) : K) * q9 + (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf2)))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + ((g1 * g2) : K) * q11 + (((r2 * (g2 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf2))
    ((mul_eq_zero.mp (show g1 * U 9 = 0 by linear_combination (g1 : K) * q6 + (((-1) * g2) : K) * q14)).resolve_left hz0)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show (r2 * ((g1 + g2) ^ 2)) * U 11 = 0 by linear_combination (g1 : K) * q11 + ((g1 + g2) : K) * q12 + ((g1 + g2) : K) * q13)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 12 = 0 by linear_combination (((-1) * (g1 ^ 2)) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show ((g1 * r2) * ((g1 + g2) ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * r2 * (g2 ^ 2)) + ((-2) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) (pow_ne_zero 2 hf2)))
    ((mul_eq_zero.mp (show g1 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz0)

theorem s12_onto_B1p1_160_2 (a2 a3 g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hf4 : (a2 + (g2 * r0)) ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 2 := by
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
  have q6 := hU 19
  rw [s12ColN_2_19] at q6
  have q7 := hU 20
  rw [s12ColN_2_20] at q7
  have q8 := hU 22
  rw [s12ColN_2_22] at q8
  have q9 := hU 23
  rw [s12ColN_2_23] at q9
  have q10 := hU 25
  rw [s12ColN_2_25] at q10
  have q11 := hU 1
  rw [s12ColN_2_1] at q11
  have q12 := hU 2
  rw [s12ColN_2_2] at q12
  have q13 := hU 4
  rw [s12ColN_2_4] at q13
  have q14 := hU 17
  rw [s12ColN_2_17] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q11 + (((r0 * (g1 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q12 + (((r0 * (g1 ^ 3)) + ((-1) * r0 * (g2 ^ 3)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * g1 * r0 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 2 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q2 + (((a2 * (g1 ^ 2)) + (a2 * g1 * g2) + (g1 * r0 * (g2 ^ 2))) : K) * q11 + (((a2 * (g1 ^ 2)) + (a2 * g1 * g2) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2))) : K) * q12 + (((a2 * (g1 ^ 2)) + (a2 * (g2 ^ 2)) + (r0 * (g2 ^ 3)) + (g1 * r0 * (g2 ^ 2)) + (2 * a2 * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((g1 * g2) * r2) * U 3 = 0 by linear_combination ((g1 * g2 * r2) : K) * q3 + (((-1) * a2 * g2) : K) * q13 + (((-1) * r1 * r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hz1) hf0))
    ((mul_eq_zero.mp (show (g2 * r2) * U 4 = 0 by linear_combination ((g2 * r2) : K) * q4 + ((g2 * r1) : K) * q11 + ((g2 * r1) : K) * q12 + ((g2 * r1) : K) * q13 + ((g1 * r1 * r2) : K) * q14)).resolve_left (mul_ne_zero hz1 hf0))
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q9 + ((g1 * (g2 ^ 2)) : K) * q11 + (((g1 * (g2 ^ 2)) + (g2 * (g1 ^ 2))) : K) * q12 + (((g2 ^ 3) + (g1 * (g2 ^ 2))) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 8 = 0 by linear_combination (((g2 * r2 * (g1 ^ 3)) + (r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * q7 + (((g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q11 + (((g2 * (g1 ^ 3)) + ((-1) * g1 * (g2 ^ 3))) : K) * q12 + ((((-1) * (g2 ^ 4)) + (g2 * (g1 ^ 3)) + ((g1 ^ 2) * (g2 ^ 2)) + ((-1) * g1 * (g2 ^ 3))) : K) * q13 + (((r2 * (g1 ^ 4)) + (g2 * r2 * (g1 ^ 3))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show g2 * U 9 = 0 by linear_combination (g2 : K) * q6 + (((-1) * g1) : K) * q14)).resolve_left hz1)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + ((((-1) * (g1 ^ 2)) + ((-1) * g1 * g2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((g1 * g2) : K) * q11 + (((g1 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((g2 * r2) * (g1 ^ 2)) * U 13 = 0 by linear_combination (((-1) * g1 * g2) : K) * q11 + (((-1) * g1 * g2) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show g2 * U 14 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)

theorem s12_onto_B1p1_160_3 (a2 a3 g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hf4 : (a2 + (g2 * r0)) ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 8
  rw [s12ColN_3_8] at q1
  have q2 := hU 11
  rw [s12ColN_3_11] at q2
  have q3 := hU 13
  rw [s12ColN_3_13] at q3
  have q4 := hU 15
  rw [s12ColN_3_15] at q4
  have q5 := hU 17
  rw [s12ColN_3_17] at q5
  have q6 := hU 19
  rw [s12ColN_3_19] at q6
  have q7 := hU 21
  rw [s12ColN_3_21] at q7
  have q8 := hU 22
  rw [s12ColN_3_22] at q8
  have q9 := hU 24
  rw [s12ColN_3_24] at q9
  have q10 := hU 25
  rw [s12ColN_3_25] at q10
  have q11 := hU 1
  rw [s12ColN_3_1] at q11
  have q12 := hU 2
  rw [s12ColN_3_2] at q12
  have q13 := hU 3
  rw [s12ColN_3_3] at q13
  have q14 := hU 18
  rw [s12ColN_3_18] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 1 = 0 by linear_combination (((r2 * (g1 ^ 3)) + (g2 * r2 * (g1 ^ 2))) : K) * q1 + (((r0 * (g1 ^ 3)) + ((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q11 + ((((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + (g2 * r0 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2)) : K) * q12 + (((r0 * (g1 ^ 3)) + ((-1) * a3 * (g1 ^ 2)) + ((-1) * a3 * (g2 ^ 2)) + (g1 * r0 * (g2 ^ 2)) + ((-2) * a3 * g1 * g2) + (2 * g2 * r0 * (g1 ^ 2))) : K) * q13 + (((r0 * r2 * (g1 ^ 3)) + ((-1) * a3 * r2 * (g1 ^ 2)) + (g2 * r0 * r2 * (g1 ^ 2)) + ((-1) * a3 * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 2 = 0 by linear_combination (((g2 * r2 * (g1 ^ 3)) + (r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * q2 + ((((-1) * r1 * (g2 ^ 4)) + ((-1) * g1 * r0 * (g2 ^ 3)) + ((-1) * g1 * r1 * (g2 ^ 3))) : K) * q11 + ((((-1) * r1 * (g2 ^ 4)) + (g2 * r0 * (g1 ^ 3)) + ((-1) * g1 * r0 * (g2 ^ 3)) + ((-1) * g1 * r1 * (g2 ^ 3))) : K) * q12 + ((((-1) * r1 * (g2 ^ 4)) + ((-1) * g1 * r0 * (g2 ^ 3)) + ((-1) * r0 * (g1 ^ 2) * (g2 ^ 2)) + ((-1) * r1 * (g1 ^ 2) * (g2 ^ 2)) + ((-2) * g1 * r1 * (g2 ^ 3))) : K) * q13 + ((((-1) * a2 * r2 * (g1 ^ 3)) + ((-1) * a2 * g2 * r2 * (g1 ^ 2)) + ((-1) * g1 * r1 * r2 * (g2 ^ 3)) + ((-1) * g2 * r0 * r2 * (g1 ^ 3)) + ((-1) * r0 * r2 * (g1 ^ 2) * (g2 ^ 2)) + ((-1) * r1 * r2 * (g1 ^ 2) * (g2 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show ((g1 * g2) * r2) * U 3 = 0 by linear_combination ((g1 * g2 * r2) : K) * q3 + (((a2 * g2) + ((-1) * r1 * (g2 ^ 2))) : K) * q11 + (((a2 * g2) + ((-1) * r1 * (g2 ^ 2))) : K) * q12 + (((a2 * g2) + ((-1) * r1 * (g2 ^ 2)) + ((-1) * g1 * g2 * r1)) : K) * q13 + (((a2 * g1 * r2) + ((-1) * g1 * g2 * r1 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hz1) hf0))
    ((mul_eq_zero.mp (show r2 * U 4 = 0 by linear_combination (r2 : K) * q4 + (r1 : K) * q11 + (r1 : K) * q12 + (r1 : K) * q13)).resolve_left hf0)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q9 + (((-1) * (g2 ^ 2)) : K) * q11 + (((g1 ^ 2) + ((-1) * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + ((((-1) * r2 * (g1 ^ 2)) + ((-1) * g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf2))
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show ((g1 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q7 + (((g1 ^ 2) + (g2 ^ 2) + (g1 * g2)) : K) * q11 + (((g2 ^ 2) + (g1 * g2)) : K) * q12 + (((g1 ^ 2) + (g2 ^ 2) + (2 * g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hz0 hf0) hf2))
    ((mul_eq_zero.mp (show (g1 * r2) * U 9 = 0 by linear_combination ((g1 * r2) : K) * q6 + (((-1) * g2) : K) * q11 + (((-1) * g2) : K) * q12 + ((((-1) * g1) + ((-1) * g2)) : K) * q13 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hz0 hf0))
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 10 = 0 by linear_combination ((r2 * (g1 ^ 2)) : K) * q5 + (((-1) * (g2 ^ 2)) : K) * q11 + (((-1) * (g2 ^ 2)) : K) * q12 + ((((-1) * (g2 ^ 2)) + ((-1) * g1 * g2)) : K) * q13 + (((-1) * g1 * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz0)))
    ((mul_eq_zero.mp (show ((r2 * (g1 ^ 2)) * (g1 + g2)) * U 11 = 0 by linear_combination ((g2 ^ 2) : K) * q11 + (((g2 ^ 2) + ((-1) * (g1 ^ 2))) : K) * q12 + (((g2 ^ 2) + (g1 * g2)) : K) * q13 + (((r2 * (g1 ^ 2)) + (g1 * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show (((g2 * r2) * (g1 ^ 2)) * (g1 + g2)) * U 12 = 0 by linear_combination ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2)) + ((-1) * g2 * (g1 ^ 2))) : K) * q11 + ((((-1) * (g2 ^ 3)) + ((-1) * g1 * (g2 ^ 2))) : K) * q12 + ((((-1) * (g2 ^ 3)) + ((-1) * g2 * (g1 ^ 2)) + ((-2) * g1 * (g2 ^ 2))) : K) * q13 + ((((-1) * r2 * (g1 ^ 3)) + ((-1) * g1 * r2 * (g2 ^ 2)) + ((-2) * g2 * r2 * (g1 ^ 2))) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf0) (pow_ne_zero 2 hz0)) hf2))
    ((mul_eq_zero.mp (show g2 * U 13 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)
    ((mul_eq_zero.mp (show (r2 * (g1 ^ 2)) * U 14 = 0 by linear_combination (g2 : K) * q11 + (g2 : K) * q12 + ((g1 + g2) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero hf0 (pow_ne_zero 2 hz0)))

theorem s12_onto_B1p1_160_4 (a2 a3 g1 g2 r0 r1 r2 : K) (hf0 : r2 ≠ 0) (hf1 : r0 ≠ 0) (hf2 : (g1 + g2) ≠ 0) (hf3 : a3 ≠ 0) (hf4 : (a2 + (g2 * r0)) ≠ 0) (hf5 : r1 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu ((((-1) * g1 * r2) + ((-1) * g2 * r2))) ((g2 * r2)) ((g1 * r2)) (0) ((g1 * r1)) ((g2 * r1)) a2 a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 4 := by
  intro U hU
  have q0 := hU 5
  rw [s12ColN_4_5] at q0
  have q1 := hU 9
  rw [s12ColN_4_9] at q1
  have q2 := hU 12
  rw [s12ColN_4_12] at q2
  have q3 := hU 14
  rw [s12ColN_4_14] at q3
  have q4 := hU 15
  rw [s12ColN_4_15] at q4
  have q5 := hU 18
  rw [s12ColN_4_18] at q5
  have q6 := hU 20
  rw [s12ColN_4_20] at q6
  have q7 := hU 21
  rw [s12ColN_4_21] at q7
  have q8 := hU 23
  rw [s12ColN_4_23] at q8
  have q9 := hU 24
  rw [s12ColN_4_24] at q9
  have q10 := hU 25
  rw [s12ColN_4_25] at q10
  have q11 := hU 1
  rw [s12ColN_4_1] at q11
  have q12 := hU 2
  rw [s12ColN_4_2] at q12
  have q13 := hU 3
  rw [s12ColN_4_3] at q13
  have q14 := hU 6
  rw [s12ColN_4_6] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0)
    ((mul_eq_zero.mp (show (r2 * (g1 + g2)) * U 1 = 0 by linear_combination (((g1 * r2) + (g2 * r2)) : K) * q1 + (a3 : K) * q11)).resolve_left (mul_ne_zero hf0 hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 2 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q2 + ((a3 * r0) : K) * q12 + ((((-1) * a3 * r2) + ((-1) * g1 * r1 * r2) + ((-1) * g2 * r1 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show r2 * U 3 = 0 by linear_combination (r2 : K) * q3 + (((-1) * r1) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show r2 * U 4 = 0 by linear_combination (r2 : K) * q4 + (r1 : K) * q11 + (r1 : K) * q12 + (r1 : K) * q13)).resolve_left hf0)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 6 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q9 + ((g1 * r0) : K) * q12 + (((-1) * g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 7 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q8 + ((g2 * r0) : K) * q12 + (((-1) * g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 8 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q7 + (((g1 * r0) + (g2 * r0)) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 9 = 0 by linear_combination (((g1 * r0 * r2) + (g2 * r0 * r2)) : K) * q6 + (((-1) * g2 * r0) : K) * q12 + ((((-1) * g1 * r0) + ((-1) * g2 * r0)) : K) * q13 + ((g2 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show r0 * U 10 = 0 by linear_combination (r0 : K) * q5 + ((-1) : K) * q14)).resolve_left hf1)
    ((mul_eq_zero.mp (show ((r0 * r2) * (g1 + g2)) * U 11 = 0 by linear_combination (((-1) * r0) : K) * q12 + (r2 : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf1 hf0) hf2))
    ((mul_eq_zero.mp (show (((g2 * r0) * r2) * (g1 + g2)) * U 12 = 0 by linear_combination (((-1) * g2 * r0) : K) * q11 + ((((-1) * g1 * r2) + ((-1) * g2 * r2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz1 hf1) hf0) hf2))
    ((mul_eq_zero.mp (show ((((g1 * g2) * r0) * r2) * (g1 + g2)) * U 13 = 0 by linear_combination (((-1) * r0 * (g2 ^ 2)) : K) * q11 + (((-1) * r0 * (g2 ^ 2)) : K) * q12 + ((((-1) * r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13 + ((r2 * (g1 ^ 2)) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hz1) hf1) hf0) hf2))
    ((mul_eq_zero.mp (show (((g1 * r0) * r2) * (g1 + g2)) * U 14 = 0 by linear_combination ((g2 * r0) : K) * q11 + ((g2 * r0) : K) * q12 + (((g1 * r0) + (g2 * r0)) : K) * q13 + ((g1 * r2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hz0 hf1) hf0) hf2))

theorem s12_cert_B1p1_161 (a3 c3 g1 g2 r0 : K) (hf0 : c3 ≠ 0) (hf1 : r0 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    DualSuppInv ({1, 2, 3, 4} : Finset (Fin 5)) (s12Nu (((-1) * c3)) (0) (0) c3 (0) (0) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) ({11} : Finset (Fin 15)) := by
  intro W hW
  have p0 : ∀ U ∈ W, (1 : K) * U 0 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((3 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_3]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_3] at key
    linear_combination key
  have p1 : ∀ U ∈ W, (c3 : K) * U 1 + ((c3 * g1 * r0) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), (((g1 * r0) + (g2 * r0)) : K)), ((2 : Fin 26), ((g1 * r0) : K)), ((5 : Fin 26), ((g1 * r0) : K)), ((6 : Fin 26), (c3 : K)), ((7 : Fin 26), (c3 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_5, s12ColN_3_6, s12ColN_3_7]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_2, s12ColN_2_5, s12ColN_2_6, s12ColN_2_7] at key
    linear_combination key
  have p2 : ∀ U ∈ W, (c3 : K) * U 2 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((2 : Fin 26), ((g2 * r0) : K)), ((10 : Fin 26), (c3 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_2, s12ColN_3_10]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_10] at key
    linear_combination key
  have p3 : ∀ U ∈ W, (1 : K) * U 4 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((14 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_14]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_14] at key
    linear_combination key
  have p4 : ∀ U ∈ W, (1 : K) * U 10 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((16 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_16]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_16] at key
    linear_combination key
  have p5 : ∀ U ∈ W, ((c3 * r0) : K) * U 8 + ((c3 * g1 * r0) : K) * U 13 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), ((g2 * r0) : K)), ((6 : Fin 26), (c3 : K)), ((20 : Fin 26), ((c3 * r0) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_6, s12ColN_3_20]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_6, s12ColN_2_20] at key
    linear_combination key
  have p6 : ∀ U ∈ W, (c3 : K) * U 6 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 3 (by decide) (sparseVec [((2 : Fin 26), (g2 : K)), ((23 : Fin 26), (c3 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_2, s12ColN_3_23]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_2, s12ColN_2_23] at key
    linear_combination key
  have p7 : ∀ U ∈ W, ((a3 * g2) : K) * U 0 + ((c3 * g1) : K) * U 1 + ((c3 * g1 * g2 * r0) : K) * U 12 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), (((a3 * g2) + (g1 * g2 * r0)) : K)), ((2 : Fin 26), ((a3 * g2) : K)), ((5 : Fin 26), ((a3 * g2) : K)), ((6 : Fin 26), ((c3 * g1) : K)), ((8 : Fin 26), ((c3 * g2) : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_5, s12ColN_3_6, s12ColN_3_8]
        linear_combination (g2 : K) * p1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_5, s12ColN_1_6, s12ColN_1_8] at key
    linear_combination key
  have p8 : ∀ U ∈ W, ((g1 * r0) : K) * U 0 + (c3 : K) * U 3 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((2 : Fin 26), ((g1 * r0) : K)), ((11 : Fin 26), (c3 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_2, s12ColN_3_11]
        linear_combination (1 : K) * p2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_11] at key
    linear_combination key
  have p9 : ∀ U ∈ W, (g2 : K) * U 0 + (c3 : K) * U 9 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((1 : Fin 26), (g2 : K)), ((2 : Fin 26), (g2 : K)), ((5 : Fin 26), (g2 : K)), ((17 : Fin 26), (c3 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_1, s12ColN_3_2, s12ColN_3_5, s12ColN_3_17]
        linear_combination (c3 : K) * p4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_1, s12ColN_1_2, s12ColN_1_5, s12ColN_1_17] at key
    linear_combination key
  have p10 : ∀ U ∈ W, (g1 : K) * U 0 + (c3 : K) * U 5 = 0 := fun U hU ↦ by
    have key := hW 1 (by decide) 3 (by decide) (sparseVec [((2 : Fin 26), (g1 : K)), ((24 : Fin 26), (c3 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_2, s12ColN_3_24]
        linear_combination (1 : K) * p6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_1_2, s12ColN_1_24] at key
    linear_combination key
  have p11 : ∀ U ∈ W, (c3 : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 4 (by decide) (sparseVec [((4 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_4]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_4] at key
    linear_combination key
  have p12 : ∀ U ∈ W, (c3 : K) * U 1 + ((a3 * c3) : K) * U 14 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 4 (by decide) (sparseVec [((1 : Fin 26), (((g1 * r0) + (g2 * r0)) : K)), ((6 : Fin 26), (c3 : K)), ((7 : Fin 26), (c3 : K)), ((8 : Fin 26), (c3 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_1, s12ColN_4_6, s12ColN_4_7, s12ColN_4_8]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_1, s12ColN_2_6, s12ColN_2_7, s12ColN_2_8] at key
    linear_combination key
  have p13 : ∀ U ∈ W, (1 : K) * U 7 = 0 := fun U hU ↦ by
    have key := hW 2 (by decide) 4 (by decide) (sparseVec [((22 : Fin 26), (1 : K))])
      (fun U' hU' ↦ by
        simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_4_22]
        ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_22] at key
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
  exact s03_supp_of _ U
    (Or.inr (by linear_combination (1 : K) * q0))
    (Or.inr ((mul_eq_zero.mp (show c3 * U 1 = 0 by linear_combination (((-1) * a3) : K) * q11 + (1 : K) * q12)).resolve_left hf0))
    (Or.inr ((mul_eq_zero.mp (show c3 * U 2 = 0 by linear_combination (1 : K) * q2)).resolve_left hf0))
    (Or.inr ((mul_eq_zero.mp (show c3 * U 3 = 0 by linear_combination (((-1) * g1 * r0) : K) * q0 + (1 : K) * q8)).resolve_left hf0))
    (Or.inr (by linear_combination (1 : K) * q3))
    (Or.inr ((mul_eq_zero.mp (show c3 * U 5 = 0 by linear_combination (((-1) * g1) : K) * q0 + (1 : K) * q10)).resolve_left hf0))
    (Or.inr ((mul_eq_zero.mp (show c3 * U 6 = 0 by linear_combination (1 : K) * q6)).resolve_left hf0))
    (Or.inr (by linear_combination (1 : K) * q13))
    (Or.inr ((mul_eq_zero.mp (show (c3 * r0) * U 8 = 0 by linear_combination ((-1) : K) * q1 + (1 : K) * q5 + (((-1) * a3) : K) * q11 + (1 : K) * q12)).resolve_left (mul_ne_zero hf0 hf1)))
    (Or.inr ((mul_eq_zero.mp (show c3 * U 9 = 0 by linear_combination (((-1) * g2) : K) * q0 + (1 : K) * q9)).resolve_left hf0))
    (Or.inr (by linear_combination (1 : K) * q4))
    (Or.inl (by decide))
    (Or.inr ((mul_eq_zero.mp (show (((c3 * g1) * g2) * r0) * U 12 = 0 by linear_combination (((-1) * a3 * g2) : K) * q0 + (1 : K) * q7 + ((a3 * g1) : K) * q11 + (((-1) * g1) : K) * q12)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf0 hz0) hz1) hf1)))
    (Or.inr ((mul_eq_zero.mp (show ((c3 * g1) * r0) * U 13 = 0 by linear_combination (1 : K) * q1 + (a3 : K) * q11 + ((-1) : K) * q12)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hz0) hf1)))
    (Or.inr ((mul_eq_zero.mp (show c3 * U 14 = 0 by linear_combination (1 : K) * q11)).resolve_left hf0))

theorem s12_onto_B1p1_161_1 (a3 c3 g1 g2 r0 : K) (hf0 : c3 ≠ 0) (hf1 : r0 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 (0) (0) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 1 := by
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
  have q5 := hU 16
  rw [s12ColN_1_16] at q5
  have q6 := hU 17
  rw [s12ColN_1_17] at q6
  have q7 := hU 18
  rw [s12ColN_1_18] at q7
  have q8 := hU 22
  rw [s12ColN_1_22] at q8
  have q9 := hU 23
  rw [s12ColN_1_23] at q9
  have q10 := hU 24
  rw [s12ColN_1_24] at q10
  have q11 := hU 1
  rw [s12ColN_1_1] at q11
  have q12 := hU 4
  rw [s12ColN_1_4] at q12
  have q13 := hU 5
  rw [s12ColN_1_5] at q13
  have q14 := hU 20
  rw [s12ColN_1_20] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show c3 * U 1 = 0 by linear_combination (c3 : K) * q1 + ((g2 * r0) : K) * q11)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 2 = 0 by linear_combination (c3 : K) * q2 + (((-1) * g2 * r0) : K) * q11 + (((-1) * g2 * r0) : K) * q12 + (((-1) * g2 * r0) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 3 = 0 by linear_combination (c3 : K) * q3 + (((-1) * g1 * r0) : K) * q11 + (((-1) * g1 * r0) : K) * q12 + (((-1) * g1 * r0) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 4 = 0 by linear_combination (c3 : K) * q4 + (((-1) * a3) : K) * q11 + (((-1) * a3) : K) * q12 + (((-1) * a3) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 5 = 0 by linear_combination (c3 : K) * q10 + (((-1) * g1) : K) * q11 + (((-1) * g1) : K) * q12 + (((-1) * g1) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 6 = 0 by linear_combination (c3 : K) * q9 + (((-1) * g2) : K) * q11 + (((-1) * g2) : K) * q12 + (((-1) * g2) : K) * q13)).resolve_left hf0)
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show c3 * U 8 = 0 by linear_combination (c3 : K) * q7 + (g2 : K) * q11 + (g2 : K) * q12)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 9 = 0 by linear_combination (c3 : K) * q6 + (((-1) * g2) : K) * q12)).resolve_left hf0)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show c3 * U 11 = 0 by linear_combination (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show (c3 * g1) * U 12 = 0 by linear_combination (((-1) * g1) : K) * q11 + (((-1) * g1) : K) * q12 + (((-1) * c3) : K) * q14)).resolve_left (mul_ne_zero hf0 hz0))
    ((mul_eq_zero.mp (show g1 * U 13 = 0 by linear_combination (1 : K) * q14)).resolve_left hz0)
    ((mul_eq_zero.mp (show c3 * U 14 = 0 by linear_combination (1 : K) * q12)).resolve_left hf0)

theorem s12_onto_B1p1_161_2 (a3 c3 g1 g2 r0 : K) (hf0 : c3 ≠ 0) (hf1 : r0 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 (0) (0) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 2 := by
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
  have q6 := hU 19
  rw [s12ColN_2_19] at q6
  have q7 := hU 20
  rw [s12ColN_2_20] at q7
  have q8 := hU 22
  rw [s12ColN_2_22] at q8
  have q9 := hU 23
  rw [s12ColN_2_23] at q9
  have q10 := hU 25
  rw [s12ColN_2_25] at q10
  have q11 := hU 1
  rw [s12ColN_2_1] at q11
  have q12 := hU 2
  rw [s12ColN_2_2] at q12
  have q13 := hU 4
  rw [s12ColN_2_4] at q13
  have q14 := hU 18
  rw [s12ColN_2_18] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0)
    ((mul_eq_zero.mp (show (c3 * g2) * U 1 = 0 by linear_combination ((c3 * g2) : K) * q1 + ((r0 * (g2 ^ 2)) : K) * q11 + (((r0 * (g2 ^ 2)) + ((-1) * g1 * g2 * r0)) : K) * q13 + (((c3 * g2 * r0) + ((-1) * c3 * g1 * r0)) : K) * q14)).resolve_left (mul_ne_zero hf0 hz1))
    ((mul_eq_zero.mp (show c3 * U 2 = 0 by linear_combination (c3 : K) * q2 + ((g2 * r0) : K) * q12)).resolve_left hf0)
    (by linear_combination (1 : K) * q3)
    (by linear_combination (1 : K) * q4)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show c3 * U 6 = 0 by linear_combination (c3 : K) * q9 + (g2 : K) * q12)).resolve_left hf0)
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show (c3 * g2) * U 8 = 0 by linear_combination ((c3 * g2) : K) * q7 + ((g2 ^ 2) : K) * q11 + ((g2 ^ 2) : K) * q13 + (((c3 * g2) + ((-1) * c3 * g1)) : K) * q14)).resolve_left (mul_ne_zero hf0 hz1))
    ((mul_eq_zero.mp (show c3 * U 9 = 0 by linear_combination (c3 : K) * q6 + (((-1) * g1) : K) * q13)).resolve_left hf0)
    (by linear_combination (1 : K) * q5)
    ((mul_eq_zero.mp (show c3 * U 11 = 0 by linear_combination ((-1) : K) * q12)).resolve_left hf0)
    ((mul_eq_zero.mp (show (c3 * g2) * U 12 = 0 by linear_combination (((-1) * g2) : K) * q11 + (((-1) * g2) : K) * q13 + (((-1) * c3) : K) * q14)).resolve_left (mul_ne_zero hf0 hz1))
    ((mul_eq_zero.mp (show g2 * U 13 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)
    ((mul_eq_zero.mp (show c3 * U 14 = 0 by linear_combination (1 : K) * q13)).resolve_left hf0)

theorem s12_onto_B1p1_161_3 (a3 c3 g1 g2 r0 : K) (hf0 : c3 ≠ 0) (hf1 : r0 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 (0) (0) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 3 := by
  intro U hU
  have q0 := hU 4
  rw [s12ColN_3_4] at q0
  have q1 := hU 8
  rw [s12ColN_3_8] at q1
  have q2 := hU 11
  rw [s12ColN_3_11] at q2
  have q3 := hU 13
  rw [s12ColN_3_13] at q3
  have q4 := hU 15
  rw [s12ColN_3_15] at q4
  have q5 := hU 17
  rw [s12ColN_3_17] at q5
  have q6 := hU 19
  rw [s12ColN_3_19] at q6
  have q7 := hU 21
  rw [s12ColN_3_21] at q7
  have q8 := hU 22
  rw [s12ColN_3_22] at q8
  have q9 := hU 24
  rw [s12ColN_3_24] at q9
  have q10 := hU 25
  rw [s12ColN_3_25] at q10
  have q11 := hU 1
  rw [s12ColN_3_1] at q11
  have q12 := hU 2
  rw [s12ColN_3_2] at q12
  have q13 := hU 5
  rw [s12ColN_3_5] at q13
  have q14 := hU 18
  rw [s12ColN_3_18] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12 + (1 : K) * q13)
    ((mul_eq_zero.mp (show c3 * U 1 = 0 by linear_combination (c3 : K) * q1 + (a3 : K) * q11 + ((a3 + ((-1) * g1 * r0)) : K) * q12 + ((a3 + ((-1) * g1 * r0)) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 2 = 0 by linear_combination (c3 : K) * q2 + ((g1 * r0) : K) * q12)).resolve_left hf0)
    (by linear_combination (1 : K) * q3)
    (by linear_combination (1 : K) * q4)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show c3 * U 6 = 0 by linear_combination (c3 : K) * q9 + (g1 : K) * q12)).resolve_left hf0)
    (by linear_combination (1 : K) * q8)
    ((mul_eq_zero.mp (show c3 * U 8 = 0 by linear_combination (c3 : K) * q7 + (((-1) * g1) : K) * q12 + (((-1) * g1) : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 9 = 0 by linear_combination (c3 : K) * q6 + (g1 : K) * q11 + (g1 : K) * q12 + (g1 : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 10 = 0 by linear_combination (c3 : K) * q5 + (g2 : K) * q11 + (g2 : K) * q12 + (g2 : K) * q13)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 11 = 0 by linear_combination ((-1) : K) * q12)).resolve_left hf0)
    ((mul_eq_zero.mp (show (c3 * g2) * U 12 = 0 by linear_combination (g2 : K) * q12 + (g2 : K) * q13 + (((-1) * c3) : K) * q14)).resolve_left (mul_ne_zero hf0 hz1))
    ((mul_eq_zero.mp (show g2 * U 13 = 0 by linear_combination (1 : K) * q14)).resolve_left hz1)
    ((mul_eq_zero.mp (show c3 * U 14 = 0 by linear_combination ((-1) : K) * q11 + ((-1) : K) * q12 + ((-1) : K) * q13)).resolve_left hf0)

theorem s12_onto_B1p1_161_4 (a3 c3 g1 g2 r0 : K) (hf0 : c3 ≠ 0) (hf1 : r0 ≠ 0) (hz0 : g1 ≠ 0) (hz1 : g2 ≠ 0) :
    S03Onto (s12Nu (((-1) * c3)) (0) (0) c3 (0) (0) (0) a3 ((g1 * r0)) ((g2 * r0)) g1 g2) 4 := by
  intro U hU
  have q0 := hU 5
  rw [s12ColN_4_5] at q0
  have q1 := hU 9
  rw [s12ColN_4_9] at q1
  have q2 := hU 12
  rw [s12ColN_4_12] at q2
  have q3 := hU 14
  rw [s12ColN_4_14] at q3
  have q4 := hU 15
  rw [s12ColN_4_15] at q4
  have q5 := hU 18
  rw [s12ColN_4_18] at q5
  have q6 := hU 20
  rw [s12ColN_4_20] at q6
  have q7 := hU 21
  rw [s12ColN_4_21] at q7
  have q8 := hU 23
  rw [s12ColN_4_23] at q8
  have q9 := hU 24
  rw [s12ColN_4_24] at q9
  have q10 := hU 25
  rw [s12ColN_4_25] at q10
  have q11 := hU 1
  rw [s12ColN_4_1] at q11
  have q12 := hU 2
  rw [s12ColN_4_2] at q12
  have q13 := hU 6
  rw [s12ColN_4_6] at q13
  have q14 := hU 7
  rw [s12ColN_4_7] at q14
  exact s02_eq_zero_of U
    (by linear_combination (1 : K) * q0 + (1 : K) * q11 + (1 : K) * q12)
    ((mul_eq_zero.mp (show c3 * U 1 = 0 by linear_combination (c3 : K) * q1 + (a3 : K) * q11)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 2 = 0 by linear_combination (c3 : K) * q2 + (a3 : K) * q12)).resolve_left hf0)
    (by linear_combination (1 : K) * q3)
    (by linear_combination (1 : K) * q4)
    (by linear_combination (1 : K) * q10)
    ((mul_eq_zero.mp (show c3 * U 6 = 0 by linear_combination (c3 : K) * q9 + (g1 : K) * q12)).resolve_left hf0)
    ((mul_eq_zero.mp (show c3 * U 7 = 0 by linear_combination (c3 : K) * q8 + (g2 : K) * q12)).resolve_left hf0)
    ((mul_eq_zero.mp (show (c3 * r0) * U 8 = 0 by linear_combination ((c3 * r0) : K) * q7 + (((g1 * r0) + (g2 * r0)) : K) * q11 + (c3 : K) * q13 + (c3 : K) * q14)).resolve_left (mul_ne_zero hf0 hf1))
    ((mul_eq_zero.mp (show r0 * U 9 = 0 by linear_combination (r0 : K) * q6 + ((-1) : K) * q14)).resolve_left hf1)
    ((mul_eq_zero.mp (show r0 * U 10 = 0 by linear_combination (r0 : K) * q5 + ((-1) : K) * q13)).resolve_left hf1)
    ((mul_eq_zero.mp (show c3 * U 11 = 0 by linear_combination ((-1) : K) * q12)).resolve_left hf0)
    ((mul_eq_zero.mp (show ((c3 * g2) * r0) * U 12 = 0 by linear_combination (((-1) * g2 * r0) : K) * q11 + (((-1) * c3) : K) * q13)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hz1) hf1))
    ((mul_eq_zero.mp (show (((c3 * g1) * g2) * r0) * U 13 = 0 by linear_combination (((-1) * r0 * (g2 ^ 2)) : K) * q11 + (((c3 * g1) + ((-1) * c3 * g2)) : K) * q13 + (((-1) * c3 * g2) : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hf0 hz0) hz1) hf1))
    ((mul_eq_zero.mp (show ((c3 * g1) * r0) * U 14 = 0 by linear_combination ((g2 * r0) : K) * q11 + (c3 : K) * q13 + (c3 : K) * q14)).resolve_left (mul_ne_zero (mul_ne_zero hf0 hz0) hf1))


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
