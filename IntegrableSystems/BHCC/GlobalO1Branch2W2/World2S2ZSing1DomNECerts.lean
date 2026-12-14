/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1DomNEBase

/-!
# Explicit Algebraic Certificates for `O1SingCell1` `Dom ≠ ∅` Closure (`World2S2ZSing1DomNECerts`)

All certificates run on the `g₁ = 1` normalized `Sing {1}` gradient `sing1Nu`, with ZERO
Gröbner bases and ZERO spurious denominators:
1. **Section 1**: `S03Onto` certificates for Faces 1, 2, 4, plus the 3 `CertOne1Locus` `surjBlock4 4`
   minors pinning Detail B to `(a4, a5) ∈ {(0, 0), (-a2, 0), (-a2, a2)}`.
2. **Section 2**: All 13 pure-pivot `DualClosed` containment certificates (Cases 1A, 1B, 1-{0,1,3,4},
   5, 6, Detail A, Detail B-01/C-01).
3. **Section 3**: Explicit VAN-surjectivity and `CLOSED-MA` right inverses for Details A, B-01, C-01,
   and B.
4. **Section 4**: All 9 L3 symmetric lifts and 1 L1 rank-14 lift.
-/

@[expose] public section

set_option maxHeartbeats 1600000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1DomNE

open MvPolynomial Matrix IntegrableSystems.Cube
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ

variable {K : Type*} [Field K]

/-- Normalized `Sing {1}` gradient with `g = (0, 1, 0, 0)`. -/
def sing1Nu (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) : Fin 15 → K :=
  ![0, c0, c1, c2, c3, a0, a1, a2, a3, a4, a5, 0, 1, 0, 0]

theorem normNu_cagVec_sing1 {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0) :
    normNu (g 1) (cagVec c a g) =
      sing1Nu (c 0 / g 1) (c 1 / g 1) (c 2 / g 1) (c 3 / g 1)
        (a 0 / g 1) (a 1 / g 1) (a 2 / g 1) (a 3 / g 1) (a 4 / g 1) (a 5 / g 1) := by
  funext r
  fin_cases r <;> simp [normNu, cagVec, sing1Nu, hg0, hg2, hg3, div_self hg1]

private theorem sum_univ_8 {M : Type*} [AddCommMonoid M] (f : Fin 8 → M) :
    ∑ i : Fin 8, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem sum_univ_15 {M : Type*} [AddCommMonoid M] (f : Fin 15 → M) :
    ∑ i : Fin 15, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 +
        f 11 + f 12 + f 13 + f 14 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem tauMat_w3_sing1 (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) (d : Fin 5) (q : Fin 4)
    (u : Fin 26 → K) :
    (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) d *ᵥ u) ⟨q.1 + 11, by omega⟩ =
      c0 * u (tauW3Col (d.succAbove q) 1) + c1 * u (tauW3Col (d.succAbove q) 2) +
      c2 * u (tauW3Col (d.succAbove q) 3) + c3 * u (tauW3Col (d.succAbove q) 4) +
      a0 * u (tauW3Col (d.succAbove q) 5) + a1 * u (tauW3Col (d.succAbove q) 6) +
      a2 * u (tauW3Col (d.succAbove q) 7) + a3 * u (tauW3Col (d.succAbove q) 8) +
      a4 * u (tauW3Col (d.succAbove q) 9) + a5 * u (tauW3Col (d.succAbove q) 10) +
      u (tauW3Col (d.succAbove q) 12) := by
  rw [tauMat_mulVec_w3, sum_univ_15]
  simp [sing1Nu, add_assoc]

private theorem delta19Index4_deltaColumn :
    ∀ (pair : Fin 4) (col : Fin 26),
      delta19Index4 pair (deltaColumn pair col) = delta19Index4 pair col := by decide

/-- Unit vector `e₁₁` (normal line for Case 1A). -/
def e11Vec : Fin 15 → K := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- Normal line `e₁₂ - a₅ e₁` for Cases 1B and 5. -/
def e12MinusA5 (a5 : K) : Fin 15 → K := ![0, -a5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]

/-- Normal line `e₁₁ - a₅ e₂ - a₄ e₃ - e₅` for Case 1 `{0,1,3,4}`. -/
def e11Span0134 (a4 a5 : K) : Fin 15 → K := ![0, 0, -a5, -a4, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0]

/-- Explicit 8-vector basis of `W(1, {1, 2})` on Detail A. -/
def detailABasis (c1 a1 a5 : K) : Fin 8 → Fin 15 → K :=
  ![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![-c1, -a5, 0, 0, -a1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- Explicit 8-vector basis of `W(1, {0, 1})` on Details B-01 and C-01. -/
def detailB01Basis (a4 a5 : K) : Fin 8 → Fin 15 → K :=
  ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, -a5, -a4, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-! ### Section 1: Column Evaluations, `S03Onto`, and Detail B `CertOne1Locus` Minors -/

private theorem sing1_col_0_1 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 1 = U 0 + U 11 * c0 + U 12 * c0 + U 13 * c0 + U 14 * c0 := by
  rw [s03Col_eq_evalCol U _ 0 1 [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_0_2 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 2 = U 12 * c1 + U 13 * c1 + U 14 * c1 := by
  rw [s03Col_eq_evalCol U _ 0 2 [(12, some 2), (13, some 2), (14, some 2)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_0_3 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 3 = U 11 * c1 + U 13 * c2 + U 14 * c2 := by
  rw [s03Col_eq_evalCol U _ 0 3 [(11, some 2), (13, some 3), (14, some 3)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_0_5 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 5 = U 11 * c3 + U 12 * c3 + U 13 * c3 := by
  rw [s03Col_eq_evalCol U _ 0 5 [(11, some 4), (12, some 4), (13, some 4)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_0_6 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 6 = U 1 + U 12 * a5 + U 13 * a5 + U 14 * a5 := by
  rw [s03Col_eq_evalCol U _ 0 6 [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_0_7 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 7 = U 2 + U 11 * a5 + U 13 * a4 + U 14 * a4 := by
  rw [s03Col_eq_evalCol U _ 0 7 [(2, none), (11, some 10), (13, some 9), (14, some 9)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_0_8 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 8 = U 3 + U 11 * a4 + U 12 * a4 + U 14 * a3 := by
  rw [s03Col_eq_evalCol U _ 0 8 [(3, none), (11, some 9), (12, some 9), (14, some 8)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_0_9 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 9 = U 4 + U 11 * a3 + U 12 * a3 + U 13 * a3 := by
  rw [s03Col_eq_evalCol U _ 0 9 [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_0_10 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 10 = U 13 * a2 + U 14 * a2 := by
  rw [s03Col_eq_evalCol U _ 0 10 [(13, some 7), (14, some 7)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_11 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 11 = U 12 * a2 + U 14 * a1 := by
  rw [s03Col_eq_evalCol U _ 0 11 [(12, some 7), (14, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_12 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 12 = U 12 * a1 + U 13 * a1 := by
  rw [s03Col_eq_evalCol U _ 0 12 [(12, some 6), (13, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_13 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 13 = U 11 * a2 + U 14 * a0 := by
  rw [s03Col_eq_evalCol U _ 0 13 [(11, some 7), (14, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_14 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 14 = U 11 * a1 + U 13 * a0 := by
  rw [s03Col_eq_evalCol U _ 0 14 [(11, some 6), (13, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_15 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 15 = U 11 * a0 + U 12 * a0 := by
  rw [s03Col_eq_evalCol U _ 0 15 [(11, some 5), (12, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_16 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 16 = U 10 := by
  rw [s03Col_eq_evalCol U _ 0 16 [(10, none), (13, some 14), (14, some 14)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_17 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 17 = U 9 := by
  rw [s03Col_eq_evalCol U _ 0 17 [(9, none), (12, some 14), (14, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_18 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 18 = U 8 := by
  rw [s03Col_eq_evalCol U _ 0 18 [(8, none), (12, some 13), (13, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_19 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 19 = U 7 + U 14 := by
  rw [s03Col_eq_evalCol U _ 0 19 [(7, none), (11, some 14), (14, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_20 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 20 = U 6 + U 13 := by
  rw [s03Col_eq_evalCol U _ 0 20 [(6, none), (11, some 13), (13, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_21 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 21 = U 5 + U 11 + U 12 := by
  rw [s03Col_eq_evalCol U _ 0 21 [(5, none), (11, some 12), (12, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_0_22 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 22 = 0 := by
  rw [s03Col_eq_evalCol U _ 0 22 [(14, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_23 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 23 = 0 := by
  rw [s03Col_eq_evalCol U _ 0 23 [(13, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_24 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 24 = 0 := by
  rw [s03Col_eq_evalCol U _ 0 24 [(12, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_0_25 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 0 25 = 0 := by
  rw [s03Col_eq_evalCol U _ 0 25 [(11, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_2 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 2 = U 0 + U 11 * c0 + U 12 * c1 + U 13 * c1 + U 14 * c1 := by
  rw [s03Col_eq_evalCol U _ 1 2 [(0, none), (11, some 1), (12, some 2), (13, some 2), (14, some 2)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_1_3 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 3 = U 11 * c1 + U 13 * c2 + U 14 * c2 := by
  rw [s03Col_eq_evalCol U _ 1 3 [(11, some 2), (13, some 3), (14, some 3)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_1_4 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 4 = U 11 * c2 + U 12 * c2 + U 14 * c3 := by
  rw [s03Col_eq_evalCol U _ 1 4 [(11, some 3), (12, some 3), (14, some 4)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_1_5 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 5 = U 11 * c3 + U 12 * c3 + U 13 * c3 := by
  rw [s03Col_eq_evalCol U _ 1 5 [(11, some 4), (12, some 4), (13, some 4)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_1_6 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 6 = U 1 + U 12 * a5 + U 13 * a5 + U 14 * a5 := by
  rw [s03Col_eq_evalCol U _ 1 6 [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_1_9 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 9 = U 12 * a3 + U 13 * a3 := by
  rw [s03Col_eq_evalCol U _ 1 9 [(12, some 8), (13, some 8)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_10 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 10 = U 2 + U 11 * a5 + U 13 * a2 + U 14 * a2 := by
  rw [s03Col_eq_evalCol U _ 1 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_1_11 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 11 = U 3 + U 11 * a4 + U 12 * a2 + U 14 * a1 := by
  rw [s03Col_eq_evalCol U _ 1 11 [(3, none), (11, some 9), (12, some 7), (14, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_1_12 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 12 = U 4 + U 11 * a3 + U 12 * a1 + U 13 * a1 := by
  rw [s03Col_eq_evalCol U _ 1 12 [(4, none), (11, some 8), (12, some 6), (13, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_1_13 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 13 = U 11 * a2 + U 14 * a0 := by
  rw [s03Col_eq_evalCol U _ 1 13 [(11, some 7), (14, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_14 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 14 = U 11 * a1 + U 13 * a0 := by
  rw [s03Col_eq_evalCol U _ 1 14 [(11, some 6), (13, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_15 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 15 = U 11 * a0 + U 12 * a0 := by
  rw [s03Col_eq_evalCol U _ 1 15 [(11, some 5), (12, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_16 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 16 = U 10 := by
  rw [s03Col_eq_evalCol U _ 1 16 [(10, none), (13, some 14), (14, some 14)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_17 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 17 = U 9 := by
  rw [s03Col_eq_evalCol U _ 1 17 [(9, none), (12, some 14), (14, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_18 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 18 = U 8 := by
  rw [s03Col_eq_evalCol U _ 1 18 [(8, none), (12, some 13), (13, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_19 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 19 = U 14 := by
  rw [s03Col_eq_evalCol U _ 1 19 [(14, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_20 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 20 = U 13 := by
  rw [s03Col_eq_evalCol U _ 1 20 [(13, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_21 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 21 = U 12 := by
  rw [s03Col_eq_evalCol U _ 1 21 [(12, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_22 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 22 = U 7 := by
  rw [s03Col_eq_evalCol U _ 1 22 [(7, none), (11, some 14), (14, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_23 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 23 = U 6 := by
  rw [s03Col_eq_evalCol U _ 1 23 [(6, none), (11, some 13), (13, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_24 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 24 = U 5 + U 11 := by
  rw [s03Col_eq_evalCol U _ 1 24 [(5, none), (11, some 12), (12, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_1_25 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 25 = 0 := by
  rw [s03Col_eq_evalCol U _ 1 25 [(11, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_2 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 2 = U 11 * c0 + U 13 * c1 + U 14 * c1 := by
  rw [s03Col_eq_evalCol U _ 2 2 [(11, some 1), (13, some 2), (14, some 2)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_2_3 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 3 = U 0 + U 11 * c1 + U 12 * c1 + U 13 * c2 + U 14 * c2 := by
  rw [s03Col_eq_evalCol U _ 2 3 [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_2_4 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 4 = U 11 * c2 + U 12 * c2 + U 14 * c3 := by
  rw [s03Col_eq_evalCol U _ 2 4 [(11, some 3), (12, some 3), (14, some 4)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_2_5 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 5 = U 11 * c3 + U 12 * c3 + U 13 * c3 := by
  rw [s03Col_eq_evalCol U _ 2 5 [(11, some 4), (12, some 4), (13, some 4)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_2_6 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 6 = U 13 * a5 + U 14 * a5 := by
  rw [s03Col_eq_evalCol U _ 2 6 [(13, some 10), (14, some 10)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_7 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 7 = U 1 + U 12 * a5 + U 13 * a4 + U 14 * a4 := by
  rw [s03Col_eq_evalCol U _ 2 7 [(1, none), (12, some 10), (13, some 9), (14, some 9)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_2_8 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 8 = U 12 * a4 + U 14 * a3 := by
  rw [s03Col_eq_evalCol U _ 2 8 [(12, some 9), (14, some 8)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_9 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 9 = U 12 * a3 + U 13 * a3 := by
  rw [s03Col_eq_evalCol U _ 2 9 [(12, some 8), (13, some 8)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_10 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 10 = U 2 + U 11 * a5 + U 13 * a2 + U 14 * a2 := by
  rw [s03Col_eq_evalCol U _ 2 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_2_11 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 11 = U 11 * a4 + U 14 * a1 := by
  rw [s03Col_eq_evalCol U _ 2 11 [(11, some 9), (14, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_12 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 12 = U 11 * a3 + U 13 * a1 := by
  rw [s03Col_eq_evalCol U _ 2 12 [(11, some 8), (13, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_13 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 13 = U 3 + U 11 * a2 + U 12 * a2 + U 14 * a0 := by
  rw [s03Col_eq_evalCol U _ 2 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_2_14 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 14 = U 4 + U 11 * a1 + U 12 * a1 + U 13 * a0 := by
  rw [s03Col_eq_evalCol U _ 2 14 [(4, none), (11, some 6), (12, some 6), (13, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_2_15 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 15 = U 11 * a0 + U 12 * a0 := by
  rw [s03Col_eq_evalCol U _ 2 15 [(11, some 5), (12, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_16 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 16 = U 10 := by
  rw [s03Col_eq_evalCol U _ 2 16 [(10, none), (13, some 14), (14, some 14)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_17 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 17 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 17 [(14, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_18 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 18 = 0 := by
  rw [s03Col_eq_evalCol U _ 2 18 [(13, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_19 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 19 = U 9 + U 14 := by
  rw [s03Col_eq_evalCol U _ 2 19 [(9, none), (12, some 14), (14, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_20 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 20 = U 8 + U 13 := by
  rw [s03Col_eq_evalCol U _ 2 20 [(8, none), (12, some 13), (13, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_21 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 21 = U 12 := by
  rw [s03Col_eq_evalCol U _ 2 21 [(12, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_22 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 22 = U 7 := by
  rw [s03Col_eq_evalCol U _ 2 22 [(7, none), (11, some 14), (14, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_23 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 23 = U 6 := by
  rw [s03Col_eq_evalCol U _ 2 23 [(6, none), (11, some 13), (13, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_24 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 24 = U 11 := by
  rw [s03Col_eq_evalCol U _ 2 24 [(11, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_2_25 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 25 = U 5 := by
  rw [s03Col_eq_evalCol U _ 2 25 [(5, none), (11, some 11), (12, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_2 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 2 = U 11 * c0 + U 13 * c1 + U 14 * c1 := by
  rw [s03Col_eq_evalCol U _ 3 2 [(11, some 1), (13, some 2), (14, some 2)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_3_3 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 3 = U 11 * c1 + U 12 * c1 + U 14 * c2 := by
  rw [s03Col_eq_evalCol U _ 3 3 [(11, some 2), (12, some 2), (14, some 3)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_3_4 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 4 = U 0 + U 11 * c2 + U 12 * c2 + U 13 * c2 + U 14 * c3 := by
  rw [s03Col_eq_evalCol U _ 3 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_3_6 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 6 = U 13 * a5 + U 14 * a5 := by
  rw [s03Col_eq_evalCol U _ 3 6 [(13, some 10), (14, some 10)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_8 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 8 = U 1 + U 12 * a4 + U 13 * a4 + U 14 * a3 := by
  rw [s03Col_eq_evalCol U _ 3 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_3_10 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 10 = U 11 * a5 + U 14 * a2 := by
  rw [s03Col_eq_evalCol U _ 3 10 [(11, some 10), (14, some 7)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_11 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 11 = U 2 + U 11 * a4 + U 13 * a2 + U 14 * a1 := by
  rw [s03Col_eq_evalCol U _ 3 11 [(2, none), (11, some 9), (13, some 7), (14, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_3_12 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 12 = U 11 * a3 + U 13 * a1 := by
  rw [s03Col_eq_evalCol U _ 3 12 [(11, some 8), (13, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_13 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 13 = U 3 + U 11 * a2 + U 12 * a2 + U 14 * a0 := by
  rw [s03Col_eq_evalCol U _ 3 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_3_14 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 14 = U 11 * a1 + U 12 * a1 := by
  rw [s03Col_eq_evalCol U _ 3 14 [(11, some 6), (12, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_15 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 15 = U 4 + U 11 * a0 + U 12 * a0 + U 13 * a0 := by
  rw [s03Col_eq_evalCol U _ 3 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_3_16 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 16 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 16 [(14, some 14)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_17 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 17 = U 10 := by
  rw [s03Col_eq_evalCol U _ 3 17 [(10, none), (13, some 14), (14, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_18 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 18 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 18 [(13, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_19 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 19 = U 9 + U 14 := by
  rw [s03Col_eq_evalCol U _ 3 19 [(9, none), (12, some 14), (14, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_20 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 20 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 20 [(12, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_21 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 21 = U 8 + U 12 + U 13 := by
  rw [s03Col_eq_evalCol U _ 3 21 [(8, none), (12, some 12), (13, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_3_22 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 22 = U 7 := by
  rw [s03Col_eq_evalCol U _ 3 22 [(7, none), (11, some 14), (14, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_23 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 23 = 0 := by
  rw [s03Col_eq_evalCol U _ 3 23 [(11, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_24 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 24 = U 6 + U 11 := by
  rw [s03Col_eq_evalCol U _ 3 24 [(6, none), (11, some 12), (13, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_3_25 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 3 25 = U 5 := by
  rw [s03Col_eq_evalCol U _ 3 25 [(5, none), (11, some 11), (12, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_5 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 5 = U 0 + U 11 * c3 + U 12 * c3 + U 13 * c3 + U 14 * c3 := by
  rw [s03Col_eq_evalCol U _ 4 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_4_6 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 6 = U 13 * a5 + U 14 * a5 := by
  rw [s03Col_eq_evalCol U _ 4 6 [(13, some 10), (14, some 10)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_7 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 7 = U 12 * a5 + U 14 * a4 := by
  rw [s03Col_eq_evalCol U _ 4 7 [(12, some 10), (14, some 9)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_8 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 8 = U 12 * a4 + U 13 * a4 := by
  rw [s03Col_eq_evalCol U _ 4 8 [(12, some 9), (13, some 9)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_9 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 9 = U 1 + U 12 * a3 + U 13 * a3 + U 14 * a3 := by
  rw [s03Col_eq_evalCol U _ 4 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_4_10 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 10 = U 11 * a5 + U 14 * a2 := by
  rw [s03Col_eq_evalCol U _ 4 10 [(11, some 10), (14, some 7)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_11 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 11 = U 11 * a4 + U 13 * a2 := by
  rw [s03Col_eq_evalCol U _ 4 11 [(11, some 9), (13, some 7)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_12 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 12 = U 2 + U 11 * a3 + U 13 * a1 + U 14 * a1 := by
  rw [s03Col_eq_evalCol U _ 4 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_4_13 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 13 = U 11 * a2 + U 12 * a2 := by
  rw [s03Col_eq_evalCol U _ 4 13 [(11, some 7), (12, some 7)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_14 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 14 = U 3 + U 11 * a1 + U 12 * a1 + U 14 * a0 := by
  rw [s03Col_eq_evalCol U _ 4 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_4_15 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 15 = U 4 + U 11 * a0 + U 12 * a0 + U 13 * a0 := by
  rw [s03Col_eq_evalCol U _ 4 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_4_18 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 18 = U 10 := by
  rw [s03Col_eq_evalCol U _ 4 18 [(10, none), (13, some 13), (14, some 13)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_19 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 19 = 0 := by
  rw [s03Col_eq_evalCol U _ 4 19 [(12, some 14)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_20 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 20 = U 9 + U 14 := by
  rw [s03Col_eq_evalCol U _ 4 20 [(9, none), (12, some 13), (14, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_21 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 21 = U 8 + U 12 + U 13 := by
  rw [s03Col_eq_evalCol U _ 4 21 [(8, none), (12, some 12), (13, some 12)] (by decide)]
  simp [sing1Nu, s03EvalCol, add_assoc]

private theorem sing1_col_4_22 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 22 = 0 := by
  rw [s03Col_eq_evalCol U _ 4 22 [(11, some 14)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_23 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 23 = U 7 := by
  rw [s03Col_eq_evalCol U _ 4 23 [(7, none), (11, some 13), (14, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_24 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 24 = U 6 + U 11 := by
  rw [s03Col_eq_evalCol U _ 4 24 [(6, none), (11, some 12), (13, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]

private theorem sing1_col_4_25 (U : Fin 15 → K) (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) :
    s03Col U (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 4 25 = U 5 := by
  rw [s03Col_eq_evalCol U _ 4 25 [(5, none), (11, some 11), (12, some 11)] (by decide)]
  simp [sing1Nu, s03EvalCol]


theorem onto_face1 (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K)
    (hne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0) :
    S03Onto (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 := by
  intro U hU
  have p12 : U 12 = 0 := by have h := hU 21; simpa [sing1_col_1_21] using h
  have p13 : U 13 = 0 := by have h := hU 20; simpa [sing1_col_1_20] using h
  have p14 : U 14 = 0 := by have h := hU 19; simpa [sing1_col_1_19] using h
  have p11 : U 11 = 0 := by
    rcases hne with hc1 | hc2 | hc3 | ha0 | ha1 | ha2
    · have h := hU 3; rw [sing1_col_1_3] at h
      exact (mul_eq_zero.mp (show U 11 * c1 = 0 by linear_combination h - c2 * p13 - c2 * p14)).resolve_right hc1
    · have h := hU 4; rw [sing1_col_1_4] at h
      exact (mul_eq_zero.mp (show U 11 * c2 = 0 by linear_combination h - c2 * p12 - c3 * p14)).resolve_right hc2
    · have h := hU 5; rw [sing1_col_1_5] at h
      exact (mul_eq_zero.mp (show U 11 * c3 = 0 by linear_combination h - c3 * p12 - c3 * p13)).resolve_right hc3
    · have h := hU 15; rw [sing1_col_1_15] at h
      exact (mul_eq_zero.mp (show U 11 * a0 = 0 by linear_combination h - a0 * p12)).resolve_right ha0
    · have h := hU 14; rw [sing1_col_1_14] at h
      exact (mul_eq_zero.mp (show U 11 * a1 = 0 by linear_combination h - a0 * p13)).resolve_right ha1
    · have h := hU 13; rw [sing1_col_1_13] at h
      exact (mul_eq_zero.mp (show U 11 * a2 = 0 by linear_combination h - a0 * p14)).resolve_right ha2
  have p0 : U 0 = 0 := by have h := hU 2; simpa [sing1_col_1_2, p11, p12, p13, p14] using h
  have p1 : U 1 = 0 := by have h := hU 6; simpa [sing1_col_1_6, p11, p12, p13, p14] using h
  have p2 : U 2 = 0 := by have h := hU 10; simpa [sing1_col_1_10, p11, p12, p13, p14] using h
  have p3 : U 3 = 0 := by have h := hU 11; simpa [sing1_col_1_11, p11, p12, p13, p14] using h
  have p4 : U 4 = 0 := by have h := hU 12; simpa [sing1_col_1_12, p11, p12, p13, p14] using h
  have p5 : U 5 = 0 := by have h := hU 24; simpa [sing1_col_1_24, p11, p12, p13, p14] using h
  have p6 : U 6 = 0 := by have h := hU 23; simpa [sing1_col_1_23, p11, p12, p13, p14] using h
  have p7 : U 7 = 0 := by have h := hU 22; simpa [sing1_col_1_22, p11, p12, p13, p14] using h
  have p8 : U 8 = 0 := by have h := hU 18; simpa [sing1_col_1_18, p11, p12, p13, p14] using h
  have p9 : U 9 = 0 := by have h := hU 17; simpa [sing1_col_1_17, p11, p12, p13, p14] using h
  have p10 : U 10 = 0 := by have h := hU 16; simpa [sing1_col_1_16, p11, p12, p13, p14] using h
  funext r; fin_cases r <;> assumption

theorem onto_face2_of_a1 (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) (ha1 : a1 ≠ 0) :
    S03Onto (sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 2 := by
  intro U hU
  have h0 := hU 11; rw [sing1_col_2_11] at h0
  have h1 := hU 12; rw [sing1_col_2_12] at h1
  have h2 := hU 21; rw [sing1_col_2_21] at h2
  have h3 := hU 24; rw [sing1_col_2_24] at h3
  have p11 : U 11 = 0 := by linear_combination (1 * h3)
  have p12 : U 12 = 0 := by linear_combination (1 * h2)
  have p13_raw : (a1 : K) * U 13 = 0 := by linear_combination 1 * h1 + (-a3) * h3
  have p13_ne : (a1 : K) ≠ 0 := by
    have hne := ha1
    intro hz; exact hne (by linear_combination hz)
  have p13 : U 13 = 0 := (mul_eq_zero.mp p13_raw).resolve_left p13_ne
  have p14_raw : (a1 : K) * U 14 = 0 := by linear_combination 1 * h0 + (-a4) * h3
  have p14_ne : (a1 : K) ≠ 0 := by
    have hne := ha1
    intro hz; exact hne (by linear_combination hz)
  have p14 : U 14 = 0 := (mul_eq_zero.mp p14_raw).resolve_left p14_ne
  have p0 : U 0 = 0 := by have h := hU 3; simpa [sing1_col_2_3, p11, p12, p13, p14] using h
  have p1 : U 1 = 0 := by have h := hU 7; simpa [sing1_col_2_7, p11, p12, p13, p14] using h
  have p2 : U 2 = 0 := by have h := hU 10; simpa [sing1_col_2_10, p11, p12, p13, p14] using h
  have p3 : U 3 = 0 := by have h := hU 13; simpa [sing1_col_2_13, p11, p12, p13, p14] using h
  have p4 : U 4 = 0 := by have h := hU 14; simpa [sing1_col_2_14, p11, p12, p13, p14] using h
  have p5 : U 5 = 0 := by have h := hU 25; simpa [sing1_col_2_25, p11, p12, p13, p14] using h
  have p6 : U 6 = 0 := by have h := hU 23; simpa [sing1_col_2_23, p11, p12, p13, p14] using h
  have p7 : U 7 = 0 := by have h := hU 22; simpa [sing1_col_2_22, p11, p12, p13, p14] using h
  have p8 : U 8 = 0 := by have h := hU 20; simpa [sing1_col_2_20, p11, p12, p13, p14] using h
  have p9 : U 9 = 0 := by have h := hU 19; simpa [sing1_col_2_19, p11, p12, p13, p14] using h
  have p10 : U 10 = 0 := by have h := hU 16; simpa [sing1_col_2_16, p11, p12, p13, p14] using h
  funext r; fin_cases r <;> assumption

theorem onto_face2_of_a3 (a3 a4 a5 : K) (ha3 : a3 ≠ 0) :
    S03Onto (sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 := by
  intro U hU
  have h0 := hU 8; rw [sing1_col_2_8] at h0
  have h1 := hU 9; rw [sing1_col_2_9] at h1
  have h2 := hU 12; rw [sing1_col_2_12] at h2
  have h3 := hU 21; rw [sing1_col_2_21] at h3
  have p11_raw : (a3 : K) * U 11 = 0 := by linear_combination 1 * h2
  have p11_ne : (a3 : K) ≠ 0 := by
    have hne := ha3
    intro hz; exact hne (by linear_combination hz)
  have p11 : U 11 = 0 := (mul_eq_zero.mp p11_raw).resolve_left p11_ne
  have p12 : U 12 = 0 := by linear_combination (1 * h3)
  have p13_raw : (a3 : K) * U 13 = 0 := by linear_combination 1 * h1 + (-a3) * h3
  have p13_ne : (a3 : K) ≠ 0 := by
    have hne := ha3
    intro hz; exact hne (by linear_combination hz)
  have p13 : U 13 = 0 := (mul_eq_zero.mp p13_raw).resolve_left p13_ne
  have p14_raw : (a3 : K) * U 14 = 0 := by linear_combination 1 * h0 + (-a4) * h3
  have p14_ne : (a3 : K) ≠ 0 := by
    have hne := ha3
    intro hz; exact hne (by linear_combination hz)
  have p14 : U 14 = 0 := (mul_eq_zero.mp p14_raw).resolve_left p14_ne
  have p0 : U 0 = 0 := by have h := hU 3; simpa [sing1_col_2_3, p11, p12, p13, p14] using h
  have p1 : U 1 = 0 := by have h := hU 7; simpa [sing1_col_2_7, p11, p12, p13, p14] using h
  have p2 : U 2 = 0 := by have h := hU 10; simpa [sing1_col_2_10, p11, p12, p13, p14] using h
  have p3 : U 3 = 0 := by have h := hU 13; simpa [sing1_col_2_13, p11, p12, p13, p14] using h
  have p4 : U 4 = 0 := by have h := hU 14; simpa [sing1_col_2_14, p11, p12, p13, p14] using h
  have p5 : U 5 = 0 := by have h := hU 25; simpa [sing1_col_2_25, p11, p12, p13, p14] using h
  have p6 : U 6 = 0 := by have h := hU 23; simpa [sing1_col_2_23, p11, p12, p13, p14] using h
  have p7 : U 7 = 0 := by have h := hU 22; simpa [sing1_col_2_22, p11, p12, p13, p14] using h
  have p8 : U 8 = 0 := by have h := hU 20; simpa [sing1_col_2_20, p11, p12, p13, p14] using h
  have p9 : U 9 = 0 := by have h := hU 19; simpa [sing1_col_2_19, p11, p12, p13, p14] using h
  have p10 : U 10 = 0 := by have h := hU 16; simpa [sing1_col_2_16, p11, p12, p13, p14] using h
  funext r; fin_cases r <;> assumption

theorem onto_face4_of_a45 (a4 a5 : K) (ha4 : a4 ≠ 0) (ha5 : a5 ≠ 0) (ha45 : a4 + a5 ≠ 0) :
    S03Onto (sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 := by
  intro U hU
  have h0 := hU 6; rw [sing1_col_4_6] at h0
  have h1 := hU 7; rw [sing1_col_4_7] at h1
  have h2 := hU 8; rw [sing1_col_4_8] at h2
  have h3 := hU 10; rw [sing1_col_4_10] at h3
  have p11_raw : (a5 : K) * U 11 = 0 := by linear_combination 1 * h3
  have p11_ne : (a5 : K) ≠ 0 := by
    have hne := ha5
    intro hz; exact hne (by linear_combination hz)
  have p11 : U 11 = 0 := (mul_eq_zero.mp p11_raw).resolve_left p11_ne
  have p12_raw : ((a4*a5 + a5 ^ 2) : K) * U 12 = 0 := by linear_combination (-a4) * h0 + a5 * h1 + a5 * h2
  have p12_ne : ((a4*a5 + a5 ^ 2) : K) ≠ 0 := by
    have hne := mul_ne_zero (ha5) (ha45)
    intro hz; exact hne (by linear_combination hz)
  have p12 : U 12 = 0 := (mul_eq_zero.mp p12_raw).resolve_left p12_ne
  have p13_raw : ((a4 ^ 2*a5 + a4*a5 ^ 2) : K) * U 13 = 0 := by linear_combination (a4 ^ 2) * h0 + (-a4*a5) * h1 + (a5 ^ 2) * h2
  have p13_ne : ((a4 ^ 2*a5 + a4*a5 ^ 2) : K) ≠ 0 := by
    have hne := mul_ne_zero (mul_ne_zero (ha4) (ha5)) (ha45)
    intro hz; exact hne (by linear_combination hz)
  have p13 : U 13 = 0 := (mul_eq_zero.mp p13_raw).resolve_left p13_ne
  have p14_raw : ((a4 ^ 2 + a4*a5) : K) * U 14 = 0 := by linear_combination a4 * h0 + a4 * h1 + (-a5) * h2
  have p14_ne : ((a4 ^ 2 + a4*a5) : K) ≠ 0 := by
    have hne := mul_ne_zero (ha4) (ha45)
    intro hz; exact hne (by linear_combination hz)
  have p14 : U 14 = 0 := (mul_eq_zero.mp p14_raw).resolve_left p14_ne
  have p0 : U 0 = 0 := by have h := hU 5; simpa [sing1_col_4_5, p11, p12, p13, p14] using h
  have p1 : U 1 = 0 := by have h := hU 9; simpa [sing1_col_4_9, p11, p12, p13, p14] using h
  have p2 : U 2 = 0 := by have h := hU 12; simpa [sing1_col_4_12, p11, p12, p13, p14] using h
  have p3 : U 3 = 0 := by have h := hU 14; simpa [sing1_col_4_14, p11, p12, p13, p14] using h
  have p4 : U 4 = 0 := by have h := hU 15; simpa [sing1_col_4_15, p11, p12, p13, p14] using h
  have p5 : U 5 = 0 := by have h := hU 25; simpa [sing1_col_4_25, p11, p12, p13, p14] using h
  have p6 : U 6 = 0 := by have h := hU 24; simpa [sing1_col_4_24, p11, p12, p13, p14] using h
  have p7 : U 7 = 0 := by have h := hU 23; simpa [sing1_col_4_23, p11, p12, p13, p14] using h
  have p8 : U 8 = 0 := by have h := hU 21; simpa [sing1_col_4_21, p11, p12, p13, p14] using h
  have p9 : U 9 = 0 := by have h := hU 20; simpa [sing1_col_4_20, p11, p12, p13, p14] using h
  have p10 : U 10 = 0 := by have h := hU 18; simpa [sing1_col_4_18, p11, p12, p13, p14] using h
  funext r; fin_cases r <;> assumption


private theorem surjBlock4_eq_code {G : Fin 15 → K} (i : Fin 5) (cols : Fin 4 → Fin 15)
    (M : Matrix (Fin 4) (Fin 4) (Option (Fin 15)))
    (hM : ∀ q k, tauW3Src (i.succAbove q) (tauW3Col i (cols k)) = M q k) :
    surjBlock4 (fun _ ↦ G) i cols = Matrix.of fun q k ↦ (M q k).elim 0 G := by
  ext q k
  simp only [surjBlock4, Matrix.of_apply, hM q k]

/-- On Detail B (`c = a0 = a1 = a3 = 0, a2 ≠ 0, g = (0, g1, 0, 0)`), `CertOne1Locus` kills three
explicit `surjBlock4 4` minors and pins `(a4, a5) ∈ {(0, 0), (-a2, 0), (-a2, a2)}`. -/
theorem detailB_points_of_certOne1 {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (ha2 : a 2 ≠ 0) (hg1 : g 1 ≠ 0)
    (hcert : CertOne1Locus c a g) :
    (a 4 = 0 ∧ a 5 = 0) ∨ (a 4 = -a 2 ∧ a 5 = 0) ∨ (a 4 = -a 2 ∧ a 5 = a 2) := by
  have hd1 : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![7, 12, 13, 14]).det ≠ 0 := by
    have hval : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![7, 12, 13, 14]).det = a 2 * g 1 ^ 3 := by
      rw [surjBlock4_eq_code 1 ![7, 12, 13, 14] ![![some 7, none, none, none], ![none, some 12, none, none], ![none, none, some 12, none], ![some 5, none, none, some 12]] (by decide), det_fin_four_ce]
      simp [cagVec, pow_succ, mul_assoc]
    rw [hval]
    exact mul_ne_zero ha2 (pow_ne_zero 3 hg1)
  have hm1 : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![5, 6, 7, 8]).det = 0 :=
    (hcert.2.2 ![7, 12, 13, 14] ![5, 6, 7, 8]).resolve_left hd1
  have hm2 : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![5, 6, 7, 9]).det = 0 :=
    (hcert.2.2 ![7, 12, 13, 14] ![5, 6, 7, 9]).resolve_left hd1
  have hm3 : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![5, 6, 7, 10]).det = 0 :=
    (hcert.2.2 ![7, 12, 13, 14] ![5, 6, 7, 10]).resolve_left hd1
  rw [surjBlock4_eq_code 4 ![5, 6, 7, 8] ![![some 7, some 9, some 10, none], ![some 7, none, none, some 9], ![none, some 7, none, some 9], ![none, none, some 7, none]] (by decide), det_fin_four_ce] at hm1
  rw [surjBlock4_eq_code 4 ![5, 6, 7, 9] ![![some 7, some 9, some 10, none], ![some 7, none, none, some 10], ![none, some 7, none, none], ![none, none, some 7, some 9]] (by decide), det_fin_four_ce] at hm2
  rw [surjBlock4_eq_code 4 ![5, 6, 7, 10] ![![some 7, some 9, some 10, none], ![some 7, none, none, none], ![none, some 7, none, some 10], ![none, none, some 7, some 10]] (by decide), det_fin_four_ce] at hm3
  simp [cagVec] at hm1 hm2 hm3
  have he1 : a 2 ^ 2 * a 4 * (a 2 + a 4) = 0 := by linear_combination hm1
  have he2 : a 2 ^ 2 * a 5 * (a 2 + a 4) = 0 := by linear_combination hm2
  have he3 : a 2 ^ 2 * a 5 * (a 4 + a 5) = 0 := by linear_combination hm3
  have h1 : a 4 * (a 2 + a 4) = 0 :=
    (mul_eq_zero.mp (show a 2 ^ 2 * (a 4 * (a 2 + a 4)) = 0 by linear_combination he1)).resolve_left
      (pow_ne_zero 2 ha2)
  have h2 : a 5 * (a 2 + a 4) = 0 :=
    (mul_eq_zero.mp (show a 2 ^ 2 * (a 5 * (a 2 + a 4)) = 0 by linear_combination he2)).resolve_left
      (pow_ne_zero 2 ha2)
  have h3 : a 5 * (a 4 + a 5) = 0 :=
    (mul_eq_zero.mp (show a 2 ^ 2 * (a 5 * (a 4 + a 5)) = 0 by linear_combination he3)).resolve_left
      (pow_ne_zero 2 ha2)
  rcases mul_eq_zero.mp h1 with ha4 | ha24
  · left
    refine ⟨ha4, (mul_eq_zero.mp h2).resolve_right (by rw [ha4, add_zero]; exact ha2)⟩
  · have ha4_eq : a 4 = -a 2 := by linear_combination ha24
    rcases mul_eq_zero.mp h3 with ha5 | ha45
    · exact Or.inr (Or.inl ⟨ha4_eq, ha5⟩)
    · exact Or.inr (Or.inr ⟨ha4_eq, by linear_combination ha45 - ha4_eq⟩)

/-! ### Section 2: Pure-Pivot `DualClosed` Containment Certificates -/

theorem case1A_dualSpan_c1 (c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) (hc1 : c1 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({1, 2, 3, 4} : Finset (Fin 5))
      (sing1Nu (-c1 - c2 - c3) c1 c2 c3 a0 a1 a2 a3 a4 a5) W) :
    ∀ U ∈ W, ∃ t : K, U = t • (e11Vec) := by
  have h0 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_17] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_18] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_16] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_20] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_23] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(19, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_19]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_19] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_22] at key
    linear_combination key
  have h7 : ∀ U ∈ W, U 1 + a5 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K)), (19, ((-a5) : K)), (20, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_6, sing1_col_2_19, sing1_col_2_20]
      linear_combination (-a5) * h0 U' hU' + (-a5) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_6, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  have h8 : ∀ U ∈ W, U 3 + (-a4) * U 5 + a2 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(11, (1 : K)), (19, ((-a1) : K)), (24, ((-a4) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_11, sing1_col_2_19, sing1_col_2_24]
      linear_combination (-a1) * h0 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11, sing1_col_1_19, sing1_col_1_24] at key
    linear_combination key
  have h9 : ∀ U ∈ W, U 4 + (-a3) * U 5 + a1 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(12, (1 : K)), (20, ((-a1) : K)), (24, ((-a3) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_12, sing1_col_2_20, sing1_col_2_24]
      linear_combination (-a1) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12, sing1_col_1_20, sing1_col_1_24] at key
    linear_combination key
  have h10 : ∀ U ∈ W, U 0 + (c1 + c2 + c3) * U 5 + c1 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(2, (1 : K)), (19, ((-c1) : K)), (20, ((-c1) : K)), (24, ((c1 + c2 + c3) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_2, sing1_col_2_19, sing1_col_2_20, sing1_col_2_24]
      linear_combination (-c1) * h0 U' hU' + (-c1) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2, sing1_col_1_19, sing1_col_1_20, sing1_col_1_24] at key
    linear_combination key
  have h11 : ∀ U ∈ W, U 2 + (-a5) * U 5 + a2 * U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(10, (1 : K)), (19, ((-a2) : K)), (24, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_10, sing1_col_3_19, sing1_col_3_24]
      linear_combination (-a2) * h0 U' hU' + (-a5) * h4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_10, sing1_col_1_19, sing1_col_1_24] at key
    linear_combination key
  have h12 : ∀ U ∈ W, (-c1) * U 5 + (-c1) * U 12 + c2 * U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(3, (1 : K)), (19, ((-c2) : K)), (21, ((-c1) : K)), (24, ((-c1) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_3, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24]
      linear_combination (-c2) * h0 U' hU' + (-c1) * h1 U' hU' + (-c1) * h3 U' hU' + (-c1) * h4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_3, sing1_col_1_19, sing1_col_1_21, sing1_col_1_24] at key
    linear_combination key
  have h13 : ∀ U ∈ W, c1 * U 12 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(21, (c1 : K)), (25, (c1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_21, sing1_col_4_25]
      linear_combination c1 * h1 U' hU' + (c1 + c2) * h3 U' hU' + (-1) * h12 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_21, sing1_col_1_25] at key
    linear_combination key
  intro U hU
  have u12_raw : c1 * (U 12 - (0)) = 0 := by
    linear_combination 1 * h13 U hU
  have u12_ne : (c1 : K) ≠ 0 := by
    have hne := hc1
    intro h0; exact hne (by linear_combination h0)
  have u12 : U 12 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u12_raw).resolve_left u12_ne)
  have u5_raw : (-c1) * (U 5 - (0)) = 0 := by
    linear_combination (-c2) * h3 U hU + 1 * h12 U hU + c1 * u12
  have u5_ne : ((-c1) : K) ≠ 0 := by
    have hne := neg_ne_zero.mpr (hc1)
    intro h0; exact hne (by linear_combination h0)
  have u5 : U 5 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u5_raw).resolve_left u5_ne)
  have u2 : U 2 = 0 := by
    linear_combination (-a2) * h3 U hU + 1 * h11 U hU + a5 * u5
  have u0 : U 0 = 0 := by
    linear_combination 1 * h10 U hU + (-c1 - c2 - c3) * u5 + (-c1) * u12
  have u4 : U 4 = 0 := by
    linear_combination 1 * h9 U hU + a3 * u5 + (-a1) * u12
  have u3 : U 3 = 0 := by
    linear_combination 1 * h8 U hU + a4 * u5 + (-a2) * u12
  have u1 : U 1 = 0 := by
    linear_combination 1 * h7 U hU + (-a5) * u12
  have u7 : U 7 = 0 := by
    linear_combination 1 * h6 U hU
  have u14 : U 14 = 0 := by
    linear_combination 1 * h5 U hU
  have u6 : U 6 = 0 := by
    linear_combination 1 * h4 U hU
  have u13 : U 13 = 0 := by
    linear_combination 1 * h3 U hU
  have u10 : U 10 = 0 := by
    linear_combination 1 * h2 U hU
  have u8 : U 8 = 0 := by
    linear_combination 1 * h1 U hU
  have u9 : U 9 = 0 := by
    linear_combination 1 * h0 U hU
  refine ⟨U 11, ?_⟩
  funext r; fin_cases r <;> simp [e11Vec, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7
  · linear_combination u8
  · linear_combination u9
  · linear_combination u10
  · linear_combination u12
  · linear_combination u13
  · linear_combination u14

theorem case1A_dualSpan_a1 (c2 c3 a0 a1 a2 a3 a4 a5 : K) (ha1 : a1 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({1, 2, 3, 4} : Finset (Fin 5))
      (sing1Nu (-c2 - c3) 0 c2 c3 a0 a1 a2 a3 a4 a5) W) :
    ∀ U ∈ W, ∃ t : K, U = t • (e11Vec) := by
  have h0 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_17] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_18] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_16] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_20] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_23] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(19, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_19]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_19] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_22] at key
    linear_combination key
  have h7 : ∀ U ∈ W, U 0 + (c2 + c3) * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(2, (1 : K)), (24, ((c2 + c3) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_2, sing1_col_2_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2, sing1_col_1_24] at key
    linear_combination key
  have h8 : ∀ U ∈ W, U 1 + a5 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K)), (19, ((-a5) : K)), (20, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_6, sing1_col_2_19, sing1_col_2_20]
      linear_combination (-a5) * h0 U' hU' + (-a5) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_6, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  have h9 : ∀ U ∈ W, U 3 + (-a4) * U 5 + a2 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(11, (1 : K)), (19, ((-a1) : K)), (24, ((-a4) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_11, sing1_col_2_19, sing1_col_2_24]
      linear_combination (-a1) * h0 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11, sing1_col_1_19, sing1_col_1_24] at key
    linear_combination key
  have h10 : ∀ U ∈ W, U 4 + (-a3) * U 5 + a1 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(12, (1 : K)), (20, ((-a1) : K)), (24, ((-a3) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_12, sing1_col_2_20, sing1_col_2_24]
      linear_combination (-a1) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12, sing1_col_1_20, sing1_col_1_24] at key
    linear_combination key
  have h11 : ∀ U ∈ W, U 2 + (-a5) * U 5 + a2 * U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(10, (1 : K)), (19, ((-a2) : K)), (24, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_10, sing1_col_3_19, sing1_col_3_24]
      linear_combination (-a2) * h0 U' hU' + (-a5) * h4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_10, sing1_col_1_19, sing1_col_1_24] at key
    linear_combination key
  have h12 : ∀ U ∈ W, (-a1) * U 5 + (-a1) * U 12 + a0 * U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(14, (1 : K)), (21, ((-a1) : K)), (24, ((-a1) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_14, sing1_col_3_21, sing1_col_3_24]
      linear_combination (-a1) * h1 U' hU' + (-a1) * h3 U' hU' + (-a1) * h4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_14, sing1_col_1_21, sing1_col_1_24] at key
    linear_combination key
  have h13 : ∀ U ∈ W, a1 * U 12 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(21, (a1 : K)), (25, (a1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_21, sing1_col_4_25]
      linear_combination a1 * h1 U' hU' + (a0 + a1) * h3 U' hU' + (-1) * h12 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_21, sing1_col_1_25] at key
    linear_combination key
  intro U hU
  have u12_raw : a1 * (U 12 - (0)) = 0 := by
    linear_combination 1 * h13 U hU
  have u12_ne : (a1 : K) ≠ 0 := by
    have hne := ha1
    intro h0; exact hne (by linear_combination h0)
  have u12 : U 12 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u12_raw).resolve_left u12_ne)
  have u5_raw : (-a1) * (U 5 - (0)) = 0 := by
    linear_combination (-a0) * h3 U hU + 1 * h12 U hU + a1 * u12
  have u5_ne : ((-a1) : K) ≠ 0 := by
    have hne := neg_ne_zero.mpr (ha1)
    intro h0; exact hne (by linear_combination h0)
  have u5 : U 5 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u5_raw).resolve_left u5_ne)
  have u2 : U 2 = 0 := by
    linear_combination (-a2) * h3 U hU + 1 * h11 U hU + a5 * u5
  have u4 : U 4 = 0 := by
    linear_combination 1 * h10 U hU + a3 * u5 + (-a1) * u12
  have u3 : U 3 = 0 := by
    linear_combination 1 * h9 U hU + a4 * u5 + (-a2) * u12
  have u1 : U 1 = 0 := by
    linear_combination 1 * h8 U hU + (-a5) * u12
  have u0 : U 0 = 0 := by
    linear_combination 1 * h7 U hU + (-c2 - c3) * u5
  have u7 : U 7 = 0 := by
    linear_combination 1 * h6 U hU
  have u14 : U 14 = 0 := by
    linear_combination 1 * h5 U hU
  have u6 : U 6 = 0 := by
    linear_combination 1 * h4 U hU
  have u13 : U 13 = 0 := by
    linear_combination 1 * h3 U hU
  have u10 : U 10 = 0 := by
    linear_combination 1 * h2 U hU
  have u8 : U 8 = 0 := by
    linear_combination 1 * h1 U hU
  have u9 : U 9 = 0 := by
    linear_combination 1 * h0 U hU
  refine ⟨U 11, ?_⟩
  funext r; fin_cases r <;> simp [e11Vec, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7
  · linear_combination u8
  · linear_combination u9
  · linear_combination u10
  · linear_combination u12
  · linear_combination u13
  · linear_combination u14

theorem case1A_dualSpan_a2 (c2 c3 a0 a2 a3 a4 a5 : K) (ha2 : a2 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({1, 2, 3, 4} : Finset (Fin 5))
      (sing1Nu (-c2 - c3) 0 c2 c3 a0 0 a2 a3 a4 a5) W) :
    ∀ U ∈ W, ∃ t : K, U = t • (e11Vec) := by
  have h0 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_17] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_18] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_16] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_20] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_23] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(19, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_19]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_19] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_22] at key
    linear_combination key
  have h7 : ∀ U ∈ W, U 3 + (-a4) * U 5 + a2 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(11, (1 : K)), (24, ((-a4) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_11, sing1_col_2_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11, sing1_col_1_24] at key
    linear_combination key
  have h8 : ∀ U ∈ W, U 4 + (-a3) * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(12, (1 : K)), (24, ((-a3) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_12, sing1_col_2_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12, sing1_col_1_24] at key
    linear_combination key
  have h9 : ∀ U ∈ W, U 0 + (c2 + c3) * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(2, (1 : K)), (24, ((c2 + c3) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_2, sing1_col_2_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2, sing1_col_1_24] at key
    linear_combination key
  have h10 : ∀ U ∈ W, U 1 + a5 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K)), (19, ((-a5) : K)), (20, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_6, sing1_col_2_19, sing1_col_2_20]
      linear_combination (-a5) * h0 U' hU' + (-a5) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_6, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  have h11 : ∀ U ∈ W, U 2 + (-a5) * U 5 + a2 * U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(10, (1 : K)), (19, ((-a2) : K)), (24, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_10, sing1_col_3_19, sing1_col_3_24]
      linear_combination (-a2) * h0 U' hU' + (-a5) * h4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_10, sing1_col_1_19, sing1_col_1_24] at key
    linear_combination key
  have h12 : ∀ U ∈ W, (-a2) * U 5 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(13, (1 : K)), (19, ((-a0) : K)), (24, ((-a2) : K)), (25, ((-a4) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_13, sing1_col_3_19, sing1_col_3_24, sing1_col_3_25]
      linear_combination (-a0) * h0 U' hU' + (-a2) * h4 U' hU' + 1 * h7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_13, sing1_col_1_19, sing1_col_1_24, sing1_col_1_25] at key
    linear_combination key
  have h13 : ∀ U ∈ W, (-a2) * U 5 + (-a2) * U 12 + a0 * U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(13, (1 : K)), (21, ((-a2) : K)), (24, ((-a2) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_13, sing1_col_4_21, sing1_col_4_24]
      linear_combination (-a2) * h1 U' hU' + (-a2) * h3 U' hU' + (-a2) * h4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_13, sing1_col_1_21, sing1_col_1_24] at key
    linear_combination key
  intro U hU
  have u12_raw : a2 * (U 12 - (0)) = 0 := by
    linear_combination a0 * h5 U hU + 1 * h12 U hU + (-1) * h13 U hU
  have u12_ne : (a2 : K) ≠ 0 := by
    have hne := ha2
    intro h0; exact hne (by linear_combination h0)
  have u12 : U 12 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u12_raw).resolve_left u12_ne)
  have u5_raw : (-a2) * (U 5 - (0)) = 0 := by
    linear_combination 1 * h12 U hU
  have u5_ne : ((-a2) : K) ≠ 0 := by
    have hne := neg_ne_zero.mpr (ha2)
    intro h0; exact hne (by linear_combination h0)
  have u5 : U 5 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u5_raw).resolve_left u5_ne)
  have u2 : U 2 = 0 := by
    linear_combination (-a2) * h3 U hU + 1 * h11 U hU + a5 * u5
  have u1 : U 1 = 0 := by
    linear_combination 1 * h10 U hU + (-a5) * u12
  have u0 : U 0 = 0 := by
    linear_combination 1 * h9 U hU + (-c2 - c3) * u5
  have u4 : U 4 = 0 := by
    linear_combination 1 * h8 U hU + a3 * u5
  have u3 : U 3 = 0 := by
    linear_combination 1 * h7 U hU + a4 * u5 + (-a2) * u12
  have u7 : U 7 = 0 := by
    linear_combination 1 * h6 U hU
  have u14 : U 14 = 0 := by
    linear_combination 1 * h5 U hU
  have u6 : U 6 = 0 := by
    linear_combination 1 * h4 U hU
  have u13 : U 13 = 0 := by
    linear_combination 1 * h3 U hU
  have u10 : U 10 = 0 := by
    linear_combination 1 * h2 U hU
  have u8 : U 8 = 0 := by
    linear_combination 1 * h1 U hU
  have u9 : U 9 = 0 := by
    linear_combination 1 * h0 U hU
  refine ⟨U 11, ?_⟩
  funext r; fin_cases r <;> simp [e11Vec, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7
  · linear_combination u8
  · linear_combination u9
  · linear_combination u10
  · linear_combination u12
  · linear_combination u13
  · linear_combination u14

theorem case1B_dualSpan_a0 (c2 c3 a0 a3 a4 a5 : K) (ha0 : a0 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({0, 1, 2, 3, 4} : Finset (Fin 5))
      (sing1Nu (-c2 - c3) 0 c2 c3 a0 0 0 a3 a4 a5) W) :
    ∀ U ∈ W, ∃ t : K, U = t • (e12MinusA5 a5) := by
  have h0 : ∀ U ∈ W, U 0 + (-c2 - c3) * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(2, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_2]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 2 + a5 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(10, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_10]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_10] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 3 + a4 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(11, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_11]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 4 + a3 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(12, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_12]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_22] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_23] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 5 + U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(24, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_24] at key
    linear_combination key
  have h7 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_17] at key
    linear_combination key
  have h8 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_18] at key
    linear_combination key
  have h9 : ∀ U ∈ W, a0 * U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(14, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_14]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_14] at key
    linear_combination key
  have h10 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_16] at key
    linear_combination key
  have h11 : ∀ U ∈ W, a0 * U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(13, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_13]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_13] at key
    linear_combination key
  have h12 : ∀ U ∈ W, U 1 + a5 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K)), (19, ((-a5) : K)), (20, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_6, sing1_col_2_19, sing1_col_2_20]
      linear_combination (-a5) * h7 U' hU' + (-a5) * h8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_6, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  have h13 : ∀ U ∈ W, (-a0) * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(15, (1 : K)), (21, ((-a0) : K)), (24, ((-a0) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_15, sing1_col_2_21, sing1_col_2_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_15, sing1_col_1_21, sing1_col_1_24] at key
    linear_combination key
  intro U hU
  have u11_raw : a0 * (U 11 - (0)) = 0 := by
    linear_combination a0 * h6 U hU + 1 * h13 U hU
  have u11_ne : (a0 : K) ≠ 0 := by
    have hne := ha0
    intro h0; exact hne (by linear_combination h0)
  have u11 : U 11 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u11_raw).resolve_left u11_ne)
  have u1 : U 1 = (-a5) * U 12 := by
    linear_combination 1 * h12 U hU
  have u14_raw : a0 * (U 14 - (0)) = 0 := by
    linear_combination 1 * h11 U hU
  have u14_ne : (a0 : K) ≠ 0 := by
    have hne := ha0
    intro h0; exact hne (by linear_combination h0)
  have u14 : U 14 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u14_raw).resolve_left u14_ne)
  have u10 : U 10 = 0 := by
    linear_combination 1 * h10 U hU
  have u13_raw : a0 * (U 13 - (0)) = 0 := by
    linear_combination 1 * h9 U hU
  have u13_ne : (a0 : K) ≠ 0 := by
    have hne := ha0
    intro h0; exact hne (by linear_combination h0)
  have u13 : U 13 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u13_raw).resolve_left u13_ne)
  have u8 : U 8 = 0 := by
    linear_combination 1 * h8 U hU
  have u9 : U 9 = 0 := by
    linear_combination 1 * h7 U hU
  have u5 : U 5 = 0 := by
    linear_combination 1 * h6 U hU + (-1) * u11
  have u6 : U 6 = 0 := by
    linear_combination 1 * h5 U hU
  have u7 : U 7 = 0 := by
    linear_combination 1 * h4 U hU
  have u4 : U 4 = 0 := by
    linear_combination 1 * h3 U hU + (-a3) * u11
  have u3 : U 3 = 0 := by
    linear_combination 1 * h2 U hU + (-a4) * u11
  have u2 : U 2 = 0 := by
    linear_combination 1 * h1 U hU + (-a5) * u11
  have u0 : U 0 = 0 := by
    linear_combination 1 * h0 U hU + (c2 + c3) * u11
  refine ⟨U 12, ?_⟩
  funext r; fin_cases r <;> simp [e12MinusA5, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7
  · linear_combination u8
  · linear_combination u9
  · linear_combination u10
  · linear_combination u11
  · linear_combination u13
  · linear_combination u14

theorem case1B_dualSpan_c3 (c2 c3 a3 a4 a5 : K) (hc3 : c3 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({0, 1, 2, 3, 4} : Finset (Fin 5))
      (sing1Nu (-c2 - c3) 0 c2 c3 0 0 0 a3 a4 a5) W) :
    ∀ U ∈ W, ∃ t : K, U = t • (e12MinusA5 a5) := by
  have h0 : ∀ U ∈ W, U 0 + (-c2 - c3) * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(2, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_2]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 2 + a5 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(10, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_10]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_10] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 3 + a4 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(11, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_11]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 4 + a3 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(12, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_12]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_22] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_23] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 5 + U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(24, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_24] at key
    linear_combination key
  have h7 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_17] at key
    linear_combination key
  have h8 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_18] at key
    linear_combination key
  have h9 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_16] at key
    linear_combination key
  have h10 : ∀ U ∈ W, U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_20] at key
    linear_combination key
  have h11 : ∀ U ∈ W, U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(19, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_19]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_19] at key
    linear_combination key
  have h12 : ∀ U ∈ W, U 1 + a5 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K)), (19, ((-a5) : K)), (20, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_6, sing1_col_2_19, sing1_col_2_20]
      linear_combination (-a5) * h7 U' hU' + (-a5) * h8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_6, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  have h13 : ∀ U ∈ W, (-c3) * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(5, (1 : K)), (20, ((-c3) : K)), (21, ((-c3) : K)), (24, ((-c3) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_5, sing1_col_2_20, sing1_col_2_21, sing1_col_2_24]
      linear_combination (-c3) * h8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_5, sing1_col_1_20, sing1_col_1_21, sing1_col_1_24] at key
    linear_combination key
  intro U hU
  have u11_raw : c3 * (U 11 - (0)) = 0 := by
    linear_combination c3 * h6 U hU + 1 * h13 U hU
  have u11_ne : (c3 : K) ≠ 0 := by
    have hne := hc3
    intro h0; exact hne (by linear_combination h0)
  have u11 : U 11 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u11_raw).resolve_left u11_ne)
  have u1 : U 1 = (-a5) * U 12 := by
    linear_combination 1 * h12 U hU
  have u14 : U 14 = 0 := by
    linear_combination 1 * h11 U hU
  have u13 : U 13 = 0 := by
    linear_combination 1 * h10 U hU
  have u10 : U 10 = 0 := by
    linear_combination 1 * h9 U hU
  have u8 : U 8 = 0 := by
    linear_combination 1 * h8 U hU
  have u9 : U 9 = 0 := by
    linear_combination 1 * h7 U hU
  have u5 : U 5 = 0 := by
    linear_combination 1 * h6 U hU + (-1) * u11
  have u6 : U 6 = 0 := by
    linear_combination 1 * h5 U hU
  have u7 : U 7 = 0 := by
    linear_combination 1 * h4 U hU
  have u4 : U 4 = 0 := by
    linear_combination 1 * h3 U hU + (-a3) * u11
  have u3 : U 3 = 0 := by
    linear_combination 1 * h2 U hU + (-a4) * u11
  have u2 : U 2 = 0 := by
    linear_combination 1 * h1 U hU + (-a5) * u11
  have u0 : U 0 = 0 := by
    linear_combination 1 * h0 U hU + (c2 + c3) * u11
  refine ⟨U 12, ?_⟩
  funext r; fin_cases r <;> simp [e12MinusA5, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7
  · linear_combination u8
  · linear_combination u9
  · linear_combination u10
  · linear_combination u11
  · linear_combination u13
  · linear_combination u14

theorem case1B_dualSpan_c2 (c2 a3 a4 a5 : K) (hc2 : c2 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({0, 1, 2, 3, 4} : Finset (Fin 5))
      (sing1Nu (-c2) 0 c2 0 0 0 0 a3 a4 a5) W) :
    ∀ U ∈ W, ∃ t : K, U = t • (e12MinusA5 a5) := by
  have h0 : ∀ U ∈ W, U 0 + (-c2) * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(2, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_2]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 2 + a5 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(10, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_10]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_10] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 3 + a4 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(11, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_11]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 4 + a3 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(12, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_12]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_22] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_23] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 5 + U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(24, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_24] at key
    linear_combination key
  have h7 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_17] at key
    linear_combination key
  have h8 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_18] at key
    linear_combination key
  have h9 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_16] at key
    linear_combination key
  have h10 : ∀ U ∈ W, U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_20] at key
    linear_combination key
  have h11 : ∀ U ∈ W, U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(19, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_19]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_19] at key
    linear_combination key
  have h12 : ∀ U ∈ W, (-c2) * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(4, (1 : K)), (21, ((-c2) : K)), (24, ((-c2) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_4, sing1_col_2_21, sing1_col_2_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_4, sing1_col_1_21, sing1_col_1_24] at key
    linear_combination key
  have h13 : ∀ U ∈ W, U 1 + a5 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K)), (19, ((-a5) : K)), (20, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_6, sing1_col_2_19, sing1_col_2_20]
      linear_combination (-a5) * h7 U' hU' + (-a5) * h8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_6, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  intro U hU
  have u1 : U 1 = (-a5) * U 12 := by
    linear_combination 1 * h13 U hU
  have u11_raw : c2 * (U 11 - (0)) = 0 := by
    linear_combination c2 * h6 U hU + 1 * h12 U hU
  have u11_ne : (c2 : K) ≠ 0 := by
    have hne := hc2
    intro h0; exact hne (by linear_combination h0)
  have u11 : U 11 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u11_raw).resolve_left u11_ne)
  have u14 : U 14 = 0 := by
    linear_combination 1 * h11 U hU
  have u13 : U 13 = 0 := by
    linear_combination 1 * h10 U hU
  have u10 : U 10 = 0 := by
    linear_combination 1 * h9 U hU
  have u8 : U 8 = 0 := by
    linear_combination 1 * h8 U hU
  have u9 : U 9 = 0 := by
    linear_combination 1 * h7 U hU
  have u5 : U 5 = 0 := by
    linear_combination 1 * h6 U hU + (-1) * u11
  have u6 : U 6 = 0 := by
    linear_combination 1 * h5 U hU
  have u7 : U 7 = 0 := by
    linear_combination 1 * h4 U hU
  have u4 : U 4 = 0 := by
    linear_combination 1 * h3 U hU + (-a3) * u11
  have u3 : U 3 = 0 := by
    linear_combination 1 * h2 U hU + (-a4) * u11
  have u2 : U 2 = 0 := by
    linear_combination 1 * h1 U hU + (-a5) * u11
  have u0 : U 0 = 0 := by
    linear_combination 1 * h0 U hU + c2 * u11
  refine ⟨U 12, ?_⟩
  funext r; fin_cases r <;> simp [e12MinusA5, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7
  · linear_combination u8
  · linear_combination u9
  · linear_combination u10
  · linear_combination u11
  · linear_combination u13
  · linear_combination u14

theorem case1_0134_dualSpan (c1 a4 a5 : K) (hc1 : c1 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({0, 1, 3, 4} : Finset (Fin 5))
      (sing1Nu 0 c1 (-c1) 0 0 0 0 0 a4 a5) W) :
    ∀ U ∈ W, ∃ t : K, U = t • (e11Span0134 a4 a5) := by
  have h0 : ∀ U ∈ W, U 2 + a5 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(10, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_10]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_10] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 3 + a4 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(11, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_11]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 4 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(12, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_12]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_22] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_23] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 5 + U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(24, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_24] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_16] at key
    linear_combination key
  have h7 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_17]
      linear_combination 1 * h6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_17] at key
    linear_combination key
  have h8 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_18] at key
    linear_combination key
  have h9 : ∀ U ∈ W, U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_20] at key
    linear_combination key
  have h10 : ∀ U ∈ W, U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(19, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_19]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_19] at key
    linear_combination key
  have h11 : ∀ U ∈ W, U 0 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(2, (1 : K)), (19, ((-c1) : K)), (20, ((-c1) : K)), (21, ((-c1) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_2, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21]
      linear_combination (-c1) * h3 U' hU' + (-c1) * h4 U' hU' + (-c1) * h5 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2, sing1_col_1_19, sing1_col_1_20, sing1_col_1_21] at key
    linear_combination key
  have h12 : ∀ U ∈ W, U 0 + c1 * U 12 + c1 * U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(2, (1 : K)), (19, ((-c1) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_2, sing1_col_3_19]
      linear_combination (-c1) * h7 U' hU' + c1 * h9 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2, sing1_col_1_19] at key
    linear_combination key
  have h13 : ∀ U ∈ W, U 1 + a5 * U 12 + a5 * U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(6, (1 : K)), (19, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_6, sing1_col_3_19]
      linear_combination (-a5) * h7 U' hU' + a5 * h9 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_6, sing1_col_1_19] at key
    linear_combination key
  intro U hU
  have u1_raw : c1 * (U 1 - (0)) = 0 := by
    linear_combination a5 * h11 U hU + (-a5) * h12 U hU + c1 * h13 U hU
  have u1_ne : (c1 : K) ≠ 0 := by
    have hne := hc1
    intro h0; exact hne (by linear_combination h0)
  have u1 : U 1 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u1_raw).resolve_left u1_ne)
  have u12_raw : c1 * (U 12 - (0)) = 0 := by
    linear_combination (-c1) * h9 U hU + (-1) * h11 U hU + 1 * h12 U hU
  have u12_ne : (c1 : K) ≠ 0 := by
    have hne := hc1
    intro h0; exact hne (by linear_combination h0)
  have u12 : U 12 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u12_raw).resolve_left u12_ne)
  have u0 : U 0 = 0 := by
    linear_combination 1 * h11 U hU
  have u14 : U 14 = 0 := by
    linear_combination 1 * h10 U hU
  have u13 : U 13 = 0 := by
    linear_combination 1 * h9 U hU
  have u8 : U 8 = 0 := by
    linear_combination 1 * h8 U hU
  have u9 : U 9 = 0 := by
    linear_combination 1 * h7 U hU
  have u10 : U 10 = 0 := by
    linear_combination 1 * h6 U hU
  have u5 : U 5 = -U 11 := by
    linear_combination 1 * h5 U hU
  have u6 : U 6 = 0 := by
    linear_combination 1 * h4 U hU
  have u7 : U 7 = 0 := by
    linear_combination 1 * h3 U hU
  have u4 : U 4 = 0 := by
    linear_combination 1 * h2 U hU
  have u3 : U 3 = (-a4) * U 11 := by
    linear_combination 1 * h1 U hU
  have u2 : U 2 = (-a5) * U 11 := by
    linear_combination 1 * h0 U hU
  refine ⟨U 11, ?_⟩
  funext r; fin_cases r <;> simp [e11Span0134, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7
  · linear_combination u8
  · linear_combination u9
  · linear_combination u10
  · linear_combination u12
  · linear_combination u13
  · linear_combination u14

theorem case5_dualSpan (a3 a4 a5 : K) (ha3 : a3 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 2 ({0, 1, 2, 3, 4} : Finset (Fin 5))
      (sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) W) :
    ∀ U ∈ W, ∃ t : K, U = t • (e12MinusA5 a5) := by
  have h0 : ∀ U ∈ W, U 0 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(3, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_3]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_3] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 2 + a5 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(10, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_10]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_10] at key
    linear_combination key
  have h2 : ∀ U ∈ W, a3 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(12, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_12]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_12] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 3 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(13, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_13]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_13] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 4 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(14, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_14]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_14] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_22] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_23] at key
    linear_combination key
  have h7 : ∀ U ∈ W, U 5 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(25, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_25]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_25] at key
    linear_combination key
  have h8 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(16, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_16]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_16] at key
    linear_combination key
  have h9 : ∀ U ∈ W, U 8 + U 13 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_20] at key
    linear_combination key
  have h10 : ∀ U ∈ W, U 9 + U 14 = 0 := by
    intro U hU
    have key := hW 4 (by decide) (sparseVec [(19, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_4_19]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_19] at key
    linear_combination key
  have h11 : ∀ U ∈ W, U 1 + (-a4) * U 8 + (-a4) * U 9 + a5 * U 12 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(7, (1 : K)), (19, ((-a4) : K)), (20, ((-a4) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_7, sing1_col_0_19, sing1_col_0_20]
      linear_combination 1 * h1 U' hU' + (-a4) * h5 U' hU' + (-a4) * h6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_7, sing1_col_2_19, sing1_col_2_20] at key
    linear_combination key
  have h12 : ∀ U ∈ W, (-a3) * U 9 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(8, (1 : K)), (19, ((-a3) : K)), (21, ((-a4) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_8, sing1_col_0_19, sing1_col_0_21]
      linear_combination 1 * h3 U' hU' + (-a3) * h5 U' hU' + (-a4) * h7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_8, sing1_col_2_19, sing1_col_2_21] at key
    linear_combination key
  have h13 : ∀ U ∈ W, (-a3) * U 8 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(9, (1 : K)), (20, ((-a3) : K)), (21, ((-a3) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_9, sing1_col_0_20, sing1_col_0_21]
      linear_combination 1 * h4 U' hU' + (-a3) * h6 U' hU' + (-a3) * h7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_9, sing1_col_2_20, sing1_col_2_21] at key
    linear_combination key
  intro U hU
  have u13_raw : a3 * (U 13 - (0)) = 0 := by
    linear_combination a3 * h9 U hU + 1 * h13 U hU
  have u13_ne : (a3 : K) ≠ 0 := by
    have hne := ha3
    intro h0; exact hne (by linear_combination h0)
  have u13 : U 13 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u13_raw).resolve_left u13_ne)
  have u14_raw : a3 * (U 14 - (0)) = 0 := by
    linear_combination a3 * h10 U hU + 1 * h12 U hU
  have u14_ne : (a3 : K) ≠ 0 := by
    have hne := ha3
    intro h0; exact hne (by linear_combination h0)
  have u14 : U 14 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u14_raw).resolve_left u14_ne)
  have u1 : U 1 = (-a5) * U 12 := by
    linear_combination a4 * h9 U hU + a4 * h10 U hU + 1 * h11 U hU + (-a4) * u13 + (-a4) * u14
  have u9 : U 9 = 0 := by
    linear_combination 1 * h10 U hU + (-1) * u14
  have u8 : U 8 = 0 := by
    linear_combination 1 * h9 U hU + (-1) * u13
  have u10 : U 10 = 0 := by
    linear_combination 1 * h8 U hU
  have u5 : U 5 = 0 := by
    linear_combination 1 * h7 U hU
  have u6 : U 6 = 0 := by
    linear_combination 1 * h6 U hU
  have u7 : U 7 = 0 := by
    linear_combination 1 * h5 U hU
  have u4 : U 4 = 0 := by
    linear_combination 1 * h4 U hU
  have u3 : U 3 = 0 := by
    linear_combination 1 * h3 U hU
  have u11_raw : a3 * (U 11 - (0)) = 0 := by
    linear_combination 1 * h2 U hU
  have u11_ne : (a3 : K) ≠ 0 := by
    have hne := ha3
    intro h0; exact hne (by linear_combination h0)
  have u11 : U 11 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u11_raw).resolve_left u11_ne)
  have u2 : U 2 = 0 := by
    linear_combination 1 * h1 U hU + (-a5) * u11
  have u0 : U 0 = 0 := by
    linear_combination 1 * h0 U hU
  refine ⟨U 12, ?_⟩
  funext r; fin_cases r <;> simp [e12MinusA5, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7
  · linear_combination u8
  · linear_combination u9
  · linear_combination u10
  · linear_combination u11
  · linear_combination u13
  · linear_combination u14

theorem case6_dualSpan (a4 a5 : K) (ha4 : a4 ≠ 0) (ha5 : a5 ≠ 0) (ha45 : a4 + a5 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 4 ({0, 1, 2, 3, 4} : Finset (Fin 5))
      (sing1Nu 0 0 0 0 0 0 0 0 a4 a5) W) :
    ∀ U ∈ W, ∃ t : K, U = t • (0 : Fin 15 → K) := by
  have h0 : ∀ U ∈ W, U 0 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(5, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_5]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5] at key
    linear_combination key
  have h1 : ∀ U ∈ W, a5 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(10, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_10]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_10] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 2 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(12, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_12]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_12] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 3 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(14, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_14]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_14] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 4 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(15, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_15]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_15] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_23] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 6 + U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(24, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_24] at key
    linear_combination key
  have h7 : ∀ U ∈ W, U 5 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(25, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_25]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_25] at key
    linear_combination key
  have h8 : ∀ U ∈ W, U 1 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(9, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_1_9]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_9] at key
    linear_combination key
  have h9 : ∀ U ∈ W, U 10 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_18] at key
    linear_combination key
  have h10 : ∀ U ∈ W, U 9 + U 14 = 0 := by
    intro U hU
    have key := hW 3 (by decide) (sparseVec [(20, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_3_20]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_20] at key
    linear_combination key
  have h11 : ∀ U ∈ W, (-a4) * U 8 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(8, (1 : K)), (21, ((-a4) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_8, sing1_col_0_21]
      linear_combination 1 * h3 U' hU' + (-a4) * h7 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_8, sing1_col_4_21] at key
    linear_combination key
  have h12 : ∀ U ∈ W, a4*a5 * U 9 + (-a5 ^ 2) * U 12 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(7, ((-a5) : K)), (19, (a4*a5 : K)), (20, (a4*a5 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_7, sing1_col_0_19, sing1_col_0_20]
      linear_combination (-a4 - a5) * h1 U' hU' + (-a5) * h2 U' hU' + a4*a5 * h5 U' hU' + a4*a5 * h6 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_7, sing1_col_4_19, sing1_col_4_20] at key
    linear_combination key
  have h13 : ∀ U ∈ W, (-a4*a5) * U 8 + (-a4*a5 - a5 ^ 2) * U 12 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(6, (a4 : K)), (7, ((-a5) : K)), (21, ((-a4*a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_6, sing1_col_0_7, sing1_col_0_21]
      linear_combination (-a4 - a5) * h1 U' hU' + (-a5) * h2 U' hU' + (-a4*a5) * h7 U' hU' + a4 * h8 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_6, sing1_col_4_7, sing1_col_4_21] at key
    linear_combination key
  have h14 : ∀ U ∈ W, (a5 ^ 2) * U 8 + (a5 ^ 2) * U 12 + (a5 ^ 2) * U 13 = 0 := by
    intro U hU
    have key := hW 1 (by decide) (sparseVec [(19, (a4*a5 : K)), (21, ((a5 ^ 2) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_1_19, sing1_col_1_21]
      linear_combination a4*a5 * h10 U' hU' + (-1) * h12 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_19, sing1_col_4_21] at key
    linear_combination key
  intro U hU
  have u13_raw : (a4 ^ 2*a5 ^ 2 + a4*a5 ^ 3) * (U 13 - (0)) = 0 := by
    linear_combination (a5 ^ 3) * h11 U hU + a4*a5 * h13 U hU + (a4 ^ 2 + a4*a5) * h14 U hU
  have u13_ne : ((a4 ^ 2*a5 ^ 2 + a4*a5 ^ 3) : K) ≠ 0 := by
    have hne := mul_ne_zero (mul_ne_zero (ha4) (pow_ne_zero 2 (ha5))) (ha45)
    intro h0; exact hne (by linear_combination h0)
  have u13 : U 13 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u13_raw).resolve_left u13_ne)
  have u14_raw : (a4 ^ 2*a5 + a4*a5 ^ 2) * (U 14 - (0)) = 0 := by
    linear_combination (a4 ^ 2*a5 + a4*a5 ^ 2) * h10 U hU + (-a5 ^ 2) * h11 U hU + (-a4 - a5) * h12 U hU + a5 * h13 U hU
  have u14_ne : ((a4 ^ 2*a5 + a4*a5 ^ 2) : K) ≠ 0 := by
    have hne := mul_ne_zero (mul_ne_zero (ha4) (ha5)) (ha45)
    intro h0; exact hne (by linear_combination h0)
  have u14 : U 14 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u14_raw).resolve_left u14_ne)
  have u12_raw : (-a5 ^ 2) * (U 12 - (0)) = 0 := by
    linear_combination (-a4*a5) * h10 U hU + 1 * h12 U hU + a4*a5 * u14
  have u12_ne : ((-a5 ^ 2) : K) ≠ 0 := by
    have hne := neg_ne_zero.mpr (pow_ne_zero 2 (ha5))
    intro h0; exact hne (by linear_combination h0)
  have u12 : U 12 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u12_raw).resolve_left u12_ne)
  have u8_raw : (-a4) * (U 8 - (0)) = 0 := by
    linear_combination 1 * h11 U hU
  have u8_ne : ((-a4) : K) ≠ 0 := by
    have hne := neg_ne_zero.mpr (ha4)
    intro h0; exact hne (by linear_combination h0)
  have u8 : U 8 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u8_raw).resolve_left u8_ne)
  have u9 : U 9 = 0 := by
    linear_combination 1 * h10 U hU + (-1) * u14
  have u10 : U 10 = 0 := by
    linear_combination 1 * h9 U hU
  have u1 : U 1 = 0 := by
    linear_combination 1 * h8 U hU
  have u5 : U 5 = 0 := by
    linear_combination 1 * h7 U hU
  have u6_raw : a5 * (U 6 - (0)) = 0 := by
    linear_combination (-1) * h1 U hU + a5 * h6 U hU
  have u6_ne : (a5 : K) ≠ 0 := by
    have hne := ha5
    intro h0; exact hne (by linear_combination h0)
  have u6 : U 6 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u6_raw).resolve_left u6_ne)
  have u7 : U 7 = 0 := by
    linear_combination 1 * h5 U hU
  have u4 : U 4 = 0 := by
    linear_combination 1 * h4 U hU
  have u3 : U 3 = 0 := by
    linear_combination 1 * h3 U hU
  have u2 : U 2 = 0 := by
    linear_combination 1 * h2 U hU
  have u11_raw : a5 * (U 11 - (0)) = 0 := by
    linear_combination 1 * h1 U hU
  have u11_ne : (a5 : K) ≠ 0 := by
    have hne := ha5
    intro h0; exact hne (by linear_combination h0)
  have u11 : U 11 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u11_raw).resolve_left u11_ne)
  have u0 : U 0 = 0 := by
    linear_combination 1 * h0 U hU
  refine ⟨0, ?_⟩
  funext r; fin_cases r <;> simp [u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14]

theorem detailA_dualSpan_c1 (c1 a1 a4 a5 : K) (hc1 : c1 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({1, 2} : Finset (Fin 5))
      (sing1Nu 0 c1 (-c1) 0 (-a1) a1 0 0 a4 a5) W) :
    ∀ U ∈ W, ∃ c : Fin 8 → K, U = ∑ i : Fin 8, c i • (detailABasis c1 a1 a5 i) := by
  have h0 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_17] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_18] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 4 + a1 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(12, (1 : K)), (20, ((-a1) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_12, sing1_col_2_20]
      linear_combination (-a1) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12, sing1_col_1_20] at key
    linear_combination key
  have h3 : ∀ U ∈ W, c1 * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(4, (1 : K)), (21, (c1 : K)), (24, (c1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_4, sing1_col_2_21, sing1_col_2_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_4, sing1_col_1_21, sing1_col_1_24] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 0 + c1 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(2, (1 : K)), (19, ((-c1) : K)), (20, ((-c1) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_2, sing1_col_2_19, sing1_col_2_20]
      linear_combination (-c1) * h0 U' hU' + (-c1) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 1 + a5 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K)), (19, ((-a5) : K)), (20, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_6, sing1_col_2_19, sing1_col_2_20]
      linear_combination (-a5) * h0 U' hU' + (-a5) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_6, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 3 + (-a4) * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(11, (1 : K)), (19, ((-a1) : K)), (24, ((-a4) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_11, sing1_col_2_19, sing1_col_2_24]
      linear_combination (-a1) * h0 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11, sing1_col_1_19, sing1_col_1_24] at key
    linear_combination key
  intro U hU
  have u3_raw : c1 * (U 3 - (0)) = 0 := by
    linear_combination a4 * h3 U hU + c1 * h6 U hU
  have u3_ne : (c1 : K) ≠ 0 := by
    have hne := hc1
    intro h0; exact hne (by linear_combination h0)
  have u3 : U 3 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u3_raw).resolve_left u3_ne)
  have u1 : U 1 = (-a5) * U 12 := by
    linear_combination 1 * h5 U hU
  have u0 : U 0 = (-c1) * U 12 := by
    linear_combination 1 * h4 U hU
  have u5_raw : c1 * (U 5 - (0)) = 0 := by
    linear_combination 1 * h3 U hU
  have u5_ne : (c1 : K) ≠ 0 := by
    have hne := hc1
    intro h0; exact hne (by linear_combination h0)
  have u5 : U 5 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u5_raw).resolve_left u5_ne)
  have u4 : U 4 = (-a1) * U 12 := by
    linear_combination 1 * h2 U hU
  have u8 : U 8 = 0 := by
    linear_combination 1 * h1 U hU
  have u9 : U 9 = 0 := by
    linear_combination 1 * h0 U hU
  refine ⟨![U 2, U 6, U 7, U 10, U 11, U 12, U 13, U 14], ?_⟩
  funext r; fin_cases r <;> simp [detailABasis, sum_univ_8, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u8
  · linear_combination u9

theorem detailA_dualSpan_a1 (a1 a4 a5 : K) (ha1 : a1 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({1, 2} : Finset (Fin 5))
      (sing1Nu 0 0 0 0 (-a1) a1 0 0 a4 a5) W) :
    ∀ U ∈ W, ∃ c : Fin 8 → K, U = ∑ i : Fin 8, c i • (detailABasis 0 a1 a5 i) := by
  have h0 : ∀ U ∈ W, U 0 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(2, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_2]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 9 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(17, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_17]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_17] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 8 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(18, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_18]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_18] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 4 + a1 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(12, (1 : K)), (20, ((-a1) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_12, sing1_col_2_20]
      linear_combination (-a1) * h2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12, sing1_col_1_20] at key
    linear_combination key
  have h4 : ∀ U ∈ W, a1 * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(15, (1 : K)), (21, (a1 : K)), (24, (a1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_15, sing1_col_2_21, sing1_col_2_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_15, sing1_col_1_21, sing1_col_1_24] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 1 + a5 * U 12 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(6, (1 : K)), (19, ((-a5) : K)), (20, ((-a5) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_6, sing1_col_2_19, sing1_col_2_20]
      linear_combination (-a5) * h1 U' hU' + (-a5) * h2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_6, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 3 + (-a4) * U 5 = 0 := by
    intro U hU
    have key := hW 2 (by decide) (sparseVec [(11, (1 : K)), (19, ((-a1) : K)), (24, ((-a4) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_2_11, sing1_col_2_19, sing1_col_2_24]
      linear_combination (-a1) * h1 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11, sing1_col_1_19, sing1_col_1_24] at key
    linear_combination key
  intro U hU
  have u3_raw : a1 * (U 3 - (0)) = 0 := by
    linear_combination a4 * h4 U hU + a1 * h6 U hU
  have u3_ne : (a1 : K) ≠ 0 := by
    have hne := ha1
    intro h0; exact hne (by linear_combination h0)
  have u3 : U 3 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u3_raw).resolve_left u3_ne)
  have u1 : U 1 = (-a5) * U 12 := by
    linear_combination 1 * h5 U hU
  have u5_raw : a1 * (U 5 - (0)) = 0 := by
    linear_combination 1 * h4 U hU
  have u5_ne : (a1 : K) ≠ 0 := by
    have hne := ha1
    intro h0; exact hne (by linear_combination h0)
  have u5 : U 5 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp u5_raw).resolve_left u5_ne)
  have u4 : U 4 = (-a1) * U 12 := by
    linear_combination 1 * h3 U hU
  have u8 : U 8 = 0 := by
    linear_combination 1 * h2 U hU
  have u9 : U 9 = 0 := by
    linear_combination 1 * h1 U hU
  have u0 : U 0 = 0 := by
    linear_combination 1 * h0 U hU
  refine ⟨![U 2, U 6, U 7, U 10, U 11, U 12, U 13, U 14], ?_⟩
  funext r; fin_cases r <;> simp [detailABasis, sum_univ_8, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u1
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u8
  · linear_combination u9

theorem detailB01_dualSpan_c1 (c1 a2 a4 a5 : K) (_hc1 : c1 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({0, 1} : Finset (Fin 5))
      (sing1Nu 0 c1 (-c1) 0 0 0 a2 0 a4 a5) W) :
    ∀ U ∈ W, ∃ c : Fin 8 → K, U = ∑ i : Fin 8, c i • (detailB01Basis a4 a5 i) := by
  have h0 : ∀ U ∈ W, U 4 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(12, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_12]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_22] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_23] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 5 + U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(24, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_24] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 3 + a4 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(11, (1 : K)), (21, ((-a2) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_11, sing1_col_0_21]
      linear_combination (-a2) * h3 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11, sing1_col_1_21] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 2 + a5 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(10, (1 : K)), (19, ((-a2) : K)), (20, ((-a2) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_10, sing1_col_0_19, sing1_col_0_20]
      linear_combination (-a2) * h1 U' hU' + (-a2) * h2 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_10, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 0 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(2, (1 : K)), (19, ((-c1) : K)), (20, ((-c1) : K)), (21, ((-c1) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_2, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21]
      linear_combination (-c1) * h1 U' hU' + (-c1) * h2 U' hU' + (-c1) * h3 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2, sing1_col_1_19, sing1_col_1_20, sing1_col_1_21] at key
    linear_combination key
  intro U hU
  have u0 : U 0 = 0 := by
    linear_combination 1 * h6 U hU
  have u2 : U 2 = (-a5) * U 11 := by
    linear_combination 1 * h5 U hU
  have u3 : U 3 = (-a4) * U 11 := by
    linear_combination 1 * h4 U hU
  have u5 : U 5 = -U 11 := by
    linear_combination 1 * h3 U hU
  have u6 : U 6 = 0 := by
    linear_combination 1 * h2 U hU
  have u7 : U 7 = 0 := by
    linear_combination 1 * h1 U hU
  have u4 : U 4 = 0 := by
    linear_combination 1 * h0 U hU
  refine ⟨![U 1, U 8, U 9, U 10, U 11, U 12, U 13, U 14], ?_⟩
  funext r; fin_cases r <;> simp [detailB01Basis, sum_univ_8, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7

theorem detailB01_dualSpan_a2 (a2 a4 a5 : K) (_ha2 : a2 ≠ 0)
    (W : Set (Fin 15 → K)) (hW : DualClosed 1 ({0, 1} : Finset (Fin 5))
      (sing1Nu 0 0 0 0 0 0 a2 0 a4 a5) W) :
    ∀ U ∈ W, ∃ c : Fin 8 → K, U = ∑ i : Fin 8, c i • (detailB01Basis a4 a5 i) := by
  have h0 : ∀ U ∈ W, U 0 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(2, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_2]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_2] at key
    linear_combination key
  have h1 : ∀ U ∈ W, U 4 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(12, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_12]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_12] at key
    linear_combination key
  have h2 : ∀ U ∈ W, U 7 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(22, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_22]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_22] at key
    linear_combination key
  have h3 : ∀ U ∈ W, U 6 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(23, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_23]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_23] at key
    linear_combination key
  have h4 : ∀ U ∈ W, U 5 + U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(24, (1 : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_24]
      ring) U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_24] at key
    linear_combination key
  have h5 : ∀ U ∈ W, U 3 + a4 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(11, (1 : K)), (21, ((-a2) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_11, sing1_col_0_21]
      linear_combination (-a2) * h4 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_11, sing1_col_1_21] at key
    linear_combination key
  have h6 : ∀ U ∈ W, U 2 + a5 * U 11 = 0 := by
    intro U hU
    have key := hW 0 (by decide) (sparseVec [(10, (1 : K)), (19, ((-a2) : K)), (20, ((-a2) : K))]) (fun U' hU' ↦ by
      simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        sing1_col_0_10, sing1_col_0_19, sing1_col_0_20]
      linear_combination (-a2) * h2 U' hU' + (-a2) * h3 U' hU') U hU
    simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_1_10, sing1_col_1_19, sing1_col_1_20] at key
    linear_combination key
  intro U hU
  have u2 : U 2 = (-a5) * U 11 := by
    linear_combination 1 * h6 U hU
  have u3 : U 3 = (-a4) * U 11 := by
    linear_combination 1 * h5 U hU
  have u5 : U 5 = -U 11 := by
    linear_combination 1 * h4 U hU
  have u6 : U 6 = 0 := by
    linear_combination 1 * h3 U hU
  have u7 : U 7 = 0 := by
    linear_combination 1 * h2 U hU
  have u4 : U 4 = 0 := by
    linear_combination 1 * h1 U hU
  have u0 : U 0 = 0 := by
    linear_combination 1 * h0 U hU
  refine ⟨![U 1, U 8, U 9, U 10, U 11, U 12, U 13, U 14], ?_⟩
  funext r; fin_cases r <;> simp [detailB01Basis, sum_univ_8, Pi.smul_apply, smul_eq_mul]
  · linear_combination u0
  · linear_combination u2
  · linear_combination u3
  · linear_combination u4
  · linear_combination u5
  · linear_combination u6
  · linear_combination u7

/-! ### Section 3: VAN-Surjectivity & `CLOSED-MA` Right-Inverse Lifts -/

theorem detailA_surj_c1 (c1 a1 a4 a5 : K) (hc1 : c1 ≠ 0) (y : Fin 15 → K) :
    ∃ u : Fin 26 → K, ∀ i : Fin 8,
      s03Pair (detailABasis c1 a1 a5 i) (sing1Nu 0 c1 (-c1) 0 (-a1) a1 0 0 a4 a5) 3 u =
        ∑ r : Fin 15, (detailABasis c1 a1 a5 i r) * y r := by
  refine ⟨sparseVec [
      (2, ((a1*(y 4) - a4*(y 2) + a5*(y 1) + c1*(y 0) + (y 11) - (y 12) + (y 13) - (y 6)) / c1)),
      (4, ((a4*(y 2) - (y 11) + (y 6)) / c1)),
      (11, ((y 2))),
      (17, ((y 10))),
      (19, (-a1*(y 2) - a1*(y 4) + a4*(y 2) - a5*(y 1) - c1*(y 0) - (y 11) + (y 12) - (y 13) + (y 14) + (y 6))),
      (21, (-a1*(y 4) + 2*a4*(y 2) - a5*(y 1) - c1*(y 0) - 2*(y 11) + (y 12) + 2*(y 6))),
      (22, ((y 7))),
      (24, ((y 6)))], fun i ↦ ?_⟩
  fin_cases i
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_11, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_11, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_11, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_11, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_11, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
    field_simp [hc1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_11, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
    field_simp [hc1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_11, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
    field_simp [hc1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_11, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
    field_simp [hc1]; ring

theorem detailA_surj_a1 (a1 a4 a5 : K) (ha1 : a1 ≠ 0) (y : Fin 15 → K) :
    ∃ u : Fin 26 → K, ∀ i : Fin 8,
      s03Pair (detailABasis 0 a1 a5 i) (sing1Nu 0 0 0 0 (-a1) a1 0 0 a4 a5) 3 u =
        ∑ r : Fin 15, (detailABasis 0 a1 a5 i r) * y r := by
  refine ⟨sparseVec [
      (11, ((y 2))),
      (12, ((a1*(y 4) - a4*(y 2) + a5*(y 1) + (y 11) - (y 12) + (y 13) - (y 6)) / a1)),
      (14, ((a1*(y 4) - 2*a4*(y 2) + a5*(y 1) + 2*(y 11) - (y 12) - 2*(y 6)) / a1)),
      (15, ((a1*(y 4) - a4*(y 2) + a5*(y 1) + (y 11) - (y 12) - (y 6)) / a1)),
      (17, ((y 10))),
      (19, (-a1*(y 2) + (y 14))),
      (22, ((y 7))),
      (24, ((y 6)))], fun i ↦ ?_⟩
  fin_cases i
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_11, sing1_col_3_12, sing1_col_3_14, sing1_col_3_15, sing1_col_3_17, sing1_col_3_19, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_11, sing1_col_3_12, sing1_col_3_14, sing1_col_3_15, sing1_col_3_17, sing1_col_3_19, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_11, sing1_col_3_12, sing1_col_3_14, sing1_col_3_15, sing1_col_3_17, sing1_col_3_19, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_11, sing1_col_3_12, sing1_col_3_14, sing1_col_3_15, sing1_col_3_17, sing1_col_3_19, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_11, sing1_col_3_12, sing1_col_3_14, sing1_col_3_15, sing1_col_3_17, sing1_col_3_19, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
    field_simp [ha1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_11, sing1_col_3_12, sing1_col_3_14, sing1_col_3_15, sing1_col_3_17, sing1_col_3_19, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
    field_simp [ha1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_11, sing1_col_3_12, sing1_col_3_14, sing1_col_3_15, sing1_col_3_17, sing1_col_3_19, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
    field_simp [ha1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_11, sing1_col_3_12, sing1_col_3_14, sing1_col_3_15, sing1_col_3_17, sing1_col_3_19, sing1_col_3_22, sing1_col_3_24, sum_univ_15]
    simp [detailABasis]
    ring

theorem detailB01_surj_a2 (c1 a2 a4 a5 : K) (ha2 : a2 ≠ 0) (y : Fin 15 → K) :
    ∃ u : Fin 26 → K, ∀ i : Fin 8,
      s03Pair (detailB01Basis a4 a5 i) (sing1Nu 0 c1 (-c1) 0 0 0 a2 0 a4 a5) 3 u =
        ∑ r : Fin 15, (detailB01Basis a4 a5 i r) * y r := by
  refine ⟨sparseVec [
      (8, ((y 1))),
      (10, (((y 14) - (y 9)) / a2)),
      (11, ((-a4*(y 1) + (y 13) - (y 8)) / a2)),
      (13, ((-a4*(y 1) + (y 12) - (y 8)) / a2)),
      (17, ((y 10))),
      (19, ((y 9))),
      (21, ((y 8))),
      (24, ((a2*a4*(y 1) - a2*a4*(y 3) - a2*a5*(y 2) + a2*(y 11) - a2*(y 12) - a2*(y 5) + a2*(y 8) - a4*a5*(y 1) + a4*(y 12) - a4*(y 13) + a5*(y 13) - a5*(y 14) - a5*(y 8) + a5*(y 9)) / a2))], fun i ↦ ?_⟩
  fin_cases i
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_8, sing1_col_3_10, sing1_col_3_11, sing1_col_3_13, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_8, sing1_col_3_10, sing1_col_3_11, sing1_col_3_13, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_8, sing1_col_3_10, sing1_col_3_11, sing1_col_3_13, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_8, sing1_col_3_10, sing1_col_3_11, sing1_col_3_13, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_8, sing1_col_3_10, sing1_col_3_11, sing1_col_3_13, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_8, sing1_col_3_10, sing1_col_3_11, sing1_col_3_13, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_8, sing1_col_3_10, sing1_col_3_11, sing1_col_3_13, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_8, sing1_col_3_10, sing1_col_3_11, sing1_col_3_13, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [ha2]; ring

theorem detailC01_ma_j2 (c1 a4 a5 : K) (hc1 : c1 ≠ 0) (y : Fin 15 → K)
    (hy : ∑ s : Fin 15, (![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, 1] : Fin 15 → K) s * y s = 0) :
    ∃ z : Fin 26 → K, ∀ i : Fin 8,
      s03Pair ((detailB01Basis a4 a5) i) (sing1Nu 0 c1 (-c1) 0 0 0 0 0 a4 a5) 2 z =
        ∑ r : Fin 15, ((detailB01Basis a4 a5) i r) * y r := by
  rw [sum_univ_15] at hy
  simp at hy
  refine ⟨sparseVec [
      (2, ((-a4*(y 1) + (y 14) - (y 9)) / c1)),
      (7, ((y 1))),
      (16, ((y 10))),
      (19, ((y 9))),
      (20, ((y 13) - (y 14) + (y 9))),
      (21, (-a5*(y 1) + (y 12))),
      (24, (-a4*(y 3) - a5*(y 2) + (y 11) - (y 5)))], fun i ↦ ?_⟩
  fin_cases i
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_2, sing1_col_2_7, sing1_col_2_16, sing1_col_2_19, sing1_col_2_20, sing1_col_2_21, sing1_col_2_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_2, sing1_col_2_7, sing1_col_2_16, sing1_col_2_19, sing1_col_2_20, sing1_col_2_21, sing1_col_2_24, sum_univ_15]
    simp [detailB01Basis]
    linear_combination ((-1)) * hy
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_2, sing1_col_2_7, sing1_col_2_16, sing1_col_2_19, sing1_col_2_20, sing1_col_2_21, sing1_col_2_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_2, sing1_col_2_7, sing1_col_2_16, sing1_col_2_19, sing1_col_2_20, sing1_col_2_21, sing1_col_2_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_2, sing1_col_2_7, sing1_col_2_16, sing1_col_2_19, sing1_col_2_20, sing1_col_2_21, sing1_col_2_24, sum_univ_15]
    simp [detailB01Basis]
    ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_2, sing1_col_2_7, sing1_col_2_16, sing1_col_2_19, sing1_col_2_20, sing1_col_2_21, sing1_col_2_24, sum_univ_15]
    simp [detailB01Basis]
    ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_2, sing1_col_2_7, sing1_col_2_16, sing1_col_2_19, sing1_col_2_20, sing1_col_2_21, sing1_col_2_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [hc1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_2_2, sing1_col_2_7, sing1_col_2_16, sing1_col_2_19, sing1_col_2_20, sing1_col_2_21, sing1_col_2_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [hc1]; ring

theorem detailC01_ma_j3 (c1 a4 a5 : K) (hc1 : c1 ≠ 0) (y : Fin 15 → K)
    (hy : ∑ s : Fin 15, (![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, -1, 1] : Fin 15 → K) s * y s = 0) :
    ∃ z : Fin 26 → K, ∀ i : Fin 8,
      s03Pair ((detailB01Basis a4 a5) i) (sing1Nu 0 c1 (-c1) 0 0 0 0 0 a4 a5) 3 z =
        ∑ r : Fin 15, ((detailB01Basis a4 a5) i r) * y r := by
  rw [sum_univ_15] at hy
  simp at hy
  refine ⟨sparseVec [
      (2, ((-(y 12) + (y 13)) / c1)),
      (4, ((a4*(y 1) - (y 12) + (y 8)) / c1)),
      (8, ((y 1))),
      (17, ((y 10))),
      (19, ((y 9))),
      (21, ((y 8))),
      (24, (a4*(y 1) - a4*(y 3) - a5*(y 2) + (y 11) - (y 12) - (y 5) + (y 8)))], fun i ↦ ?_⟩
  fin_cases i
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_8, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_8, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_8, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_8, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_8, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [hc1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_8, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [hc1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_8, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [hc1]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_3_2, sing1_col_3_4, sing1_col_3_8, sing1_col_3_17, sing1_col_3_19, sing1_col_3_21, sing1_col_3_24, sum_univ_15]
    simp [detailB01Basis]
    field_simp [hc1]
    linear_combination ((-1)) * hy

theorem detailB_ma_j0 (a2 a4 a5 : K) (ha2 : a2 ≠ 0) (y : Fin 15 → K)
    (hy : ∑ s : Fin 15, (![0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, -1, 1] : Fin 15 → K) s * y s = 0) :
    ∃ z : Fin 26 → K, ∀ i : Fin 15,
      s03Pair ((fun i : Fin 15 ↦ (Pi.single i (1 : K) : Fin 15 → K)) i) (sing1Nu 0 0 0 0 0 0 a2 0 a4 a5) 0 z =
        ∑ r : Fin 15, ((fun i : Fin 15 ↦ (Pi.single i (1 : K) : Fin 15 → K)) i r) * y r := by
  rw [sum_univ_15] at hy
  simp at hy
  refine ⟨sparseVec [
      (1, ((y 0))),
      (6, ((y 1))),
      (7, ((y 2))),
      (8, ((y 3))),
      (9, ((y 4))),
      (10, ((-a4*(y 2) - a5*(y 1) + (y 13) - (y 6)) / a2)),
      (11, ((-a4*(y 3) - a5*(y 1) + (y 12) - (y 5)) / a2)),
      (13, ((-a4*(y 3) - a5*(y 2) + (y 11) - (y 5)) / a2)),
      (16, ((y 10))),
      (17, ((y 9))),
      (18, ((y 8))),
      (19, ((y 7))),
      (20, ((y 6))),
      (21, ((y 5)))], fun i ↦ ?_⟩
  fin_cases i
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_0_1, sing1_col_0_6, sing1_col_0_7, sing1_col_0_8, sing1_col_0_9, sing1_col_0_10, sing1_col_0_11, sing1_col_0_13, sing1_col_0_16, sing1_col_0_17, sing1_col_0_18, sing1_col_0_19, sing1_col_0_20, sing1_col_0_21, sum_univ_15]
    simp
    field_simp [ha2]
    linear_combination ((-1)) * hy

theorem detailB_ma_j4_00 (a2 : K) (ha2 : a2 ≠ 0) (y : Fin 15 → K)
    (hy : ∑ s : Fin 15, (![0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1, 1, 0, 0] : Fin 15 → K) s * y s = 0) :
    ∃ z : Fin 26 → K, ∀ i : Fin 15,
      s03Pair ((fun i : Fin 15 ↦ (Pi.single i (1 : K) : Fin 15 → K)) i) (sing1Nu 0 0 0 0 0 0 a2 0 0 0) 4 z =
        ∑ r : Fin 15, ((fun i : Fin 15 ↦ (Pi.single i (1 : K) : Fin 15 → K)) i r) * y r := by
  rw [sum_univ_15] at hy
  simp at hy
  refine ⟨sparseVec [
      (5, ((y 0))),
      (9, ((y 1))),
      (10, (((y 14) - (y 9)) / a2)),
      (11, (((y 13) - (y 8)) / a2)),
      (12, ((y 2))),
      (13, (((y 11) - (y 6)) / a2)),
      (14, ((y 3))),
      (15, ((y 4))),
      (18, ((y 10))),
      (20, ((y 9))),
      (21, ((y 8))),
      (23, ((y 7))),
      (24, ((y 6))),
      (25, ((y 5)))], fun i ↦ ?_⟩
  fin_cases i
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]
    linear_combination ((-1)) * hy
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_9, sing1_col_4_10, sing1_col_4_11, sing1_col_4_12, sing1_col_4_13, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]; ring

theorem detailB_ma_j4_m0 (a2 : K) (ha2 : a2 ≠ 0) (y : Fin 15 → K)
    (hy : ∑ s : Fin 15, (![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, -1, 1, 0] : Fin 15 → K) s * y s = 0) :
    ∃ z : Fin 26 → K, ∀ i : Fin 15,
      s03Pair ((fun i : Fin 15 ↦ (Pi.single i (1 : K) : Fin 15 → K)) i) (sing1Nu 0 0 0 0 0 0 a2 0 (-a2) 0) 4 z =
        ∑ r : Fin 15, ((fun i : Fin 15 ↦ (Pi.single i (1 : K) : Fin 15 → K)) i r) * y r := by
  rw [sum_univ_15] at hy
  simp at hy
  refine ⟨sparseVec [
      (5, ((y 0))),
      (7, ((-(y 14) + (y 9)) / a2)),
      (8, ((-(y 12) + (y 8)) / a2)),
      (9, ((y 1))),
      (11, ((-(y 11) + (y 6)) / a2)),
      (12, ((y 2))),
      (14, ((y 3))),
      (15, ((y 4))),
      (18, ((y 10))),
      (20, ((y 9))),
      (21, ((y 8))),
      (23, ((y 7))),
      (24, ((y 6))),
      (25, ((y 5)))], fun i ↦ ?_⟩
  fin_cases i
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]
    linear_combination ((-1)) * hy
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_7, sing1_col_4_8, sing1_col_4_9, sing1_col_4_11, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]; ring

theorem detailB_ma_j4_mp (a2 : K) (ha2 : a2 ≠ 0) (y : Fin 15 → K)
    (hy : ∑ s : Fin 15, (![0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, -1, 1, -1, 1] : Fin 15 → K) s * y s = 0) :
    ∃ z : Fin 26 → K, ∀ i : Fin 15,
      s03Pair ((fun i : Fin 15 ↦ (Pi.single i (1 : K) : Fin 15 → K)) i) (sing1Nu 0 0 0 0 0 0 a2 0 (-a2) a2) 4 z =
        ∑ r : Fin 15, ((fun i : Fin 15 ↦ (Pi.single i (1 : K) : Fin 15 → K)) i r) * y r := by
  rw [sum_univ_15] at hy
  simp at hy
  refine ⟨sparseVec [
      (5, ((y 0))),
      (6, (((y 13) - (y 8)) / a2)),
      (7, (((y 12) - (y 8)) / a2)),
      (9, ((y 1))),
      (10, (((y 11) - (y 6)) / a2)),
      (12, ((y 2))),
      (14, ((y 3))),
      (15, ((y 4))),
      (18, ((y 10))),
      (20, ((y 9))),
      (21, ((y 8))),
      (23, ((y 7))),
      (24, ((y 6))),
      (25, ((y 5)))], fun i ↦ ?_⟩
  fin_cases i
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]; ring
  · simp only [s03Pair_sparseVec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sing1_col_4_5, sing1_col_4_6, sing1_col_4_7, sing1_col_4_9, sing1_col_4_10, sing1_col_4_12, sing1_col_4_14, sing1_col_4_15, sing1_col_4_18, sing1_col_4_20, sing1_col_4_21, sing1_col_4_23, sing1_col_4_24, sing1_col_4_25, sum_univ_15]
    simp
    field_simp [ha2]
    linear_combination ((-1)) * hy

/-! ### Section 4: Uniform L3 Symmetric Lifts and L1 Rank-14 Lift -/

theorem l3_case5_01_d2 (a3 a4 a5 : K) (ha3 : a3 ≠ 0) :
    ∃ lift : (Fin 11 → K) → Fin 26 → K,
      (∀ w : Fin 11 → K, DeltaDirection 0 (lift w)) ∧
      (∀ (w : Fin 11 → K) (r : Fin 11),
        (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ lift w)
          (sigmaRows (localSwap 0 2) r) = w r) := by
  let orb (w : Fin 11 → K) : Fin 19 → K := ![
    0,
    0,
    ((w 0)),
    0,
    0,
    0,
    ((w 1)),
    ((-a4*(w 1) + (w 10) - (w 6)) / a3),
    ((-a4*(w 1) - (w 5) + (w 9)) / a3),
    ((w 2)),
    ((w 3)),
    0,
    ((w 7)),
    0,
    0,
    ((w 6)),
    ((w 5)),
    ((a3*a4*(w 1) - a3*a5*(w 1) + a3*(w 5) + a3*(w 8) - a3*(w 9) + a4 ^ 2*(w 1) - a4*(w 10) + a4*(w 6)) / a3),
    ((w 4))]
  refine ⟨fun w col ↦ orb w (delta19Index4 0 col), fun w col ↦ ?_, fun w r ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases r
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 2 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(2 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (2 : Fin 11)]
      change orb w 6 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(3 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (3 : Fin 11)]
      change orb w 9 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 10 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 18 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(6 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (6 : Fin 11)]
      change orb w 16 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(7 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (7 : Fin 11)]
      change orb w 15 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(10 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (10 : Fin 11)]
      change orb w 12 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 8
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 2 + 0 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 10 + 0 * orb w 9 + a3 * orb w 8 + a4 * orb w 7 + a5 * orb w 6 + orb w 17 = w 8
      simp [orb]
      field_simp [ha3]; ring
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(2 : Fin 4).1 + 11, by omega⟩ = w 9
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 1 + 0 * orb w 2 + 0 * orb w 4 + 0 * orb w 10 + 0 * orb w 8 + 0 * orb w 6 + a3 * orb w 8 + a4 * orb w 6 + a5 * orb w 5 + orb w 16 = w 9
      simp [orb]
      field_simp [ha3]; ring
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 a3 a4 a5) 2 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(3 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 1 + 0 * orb w 2 + 0 * orb w 3 + 0 * orb w 9 + 0 * orb w 7 + 0 * orb w 6 + a3 * orb w 7 + a4 * orb w 6 + a5 * orb w 5 + orb w 15 = w 10
      simp [orb]
      field_simp [ha3]; ring

theorem l3_case6_01_d4 (a4 a5 : K) (ha4 : a4 ≠ 0) (ha5 : a5 ≠ 0) (ha45 : a4 + a5 ≠ 0) :
    ∃ lift : (Fin 11 → K) → Fin 26 → K,
      (∀ w : Fin 11 → K, DeltaDirection 0 (lift w)) ∧
      (∀ (w : Fin 11 → K) (r : Fin 11),
        (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ lift w)
          (sigmaRows (localSwap 0 4) r) = w r) := by
  let orb (w : Fin 11 → K) : Fin 19 → K := ![
    0,
    0,
    0,
    0,
    ((w 0)),
    ((-a4*(w 8) + a4*(w 9) + a5*(w 10) - a5*(w 6)) / (a4*a5 + a5 ^ 2)),
    (((w 10) - (w 6) + (w 8) - (w 9)) / (a4 + a5)),
    ((-a4*(w 5) + a4*(w 8) - a5*(w 10) - a5*(w 5) + a5*(w 6) + a5*(w 9)) / (a4 ^ 2 + a4*a5)),
    ((w 1)),
    0,
    ((w 2)),
    ((w 3)),
    0,
    0,
    ((w 7)),
    0,
    ((w 6)),
    ((w 5)),
    ((w 4))]
  refine ⟨fun w col ↦ orb w (delta19Index4 0 col), fun w col ↦ ?_, fun w r ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases r
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 4 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(2 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (2 : Fin 11)]
      change orb w 8 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(3 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (3 : Fin 11)]
      change orb w 10 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 11 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 18 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(6 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (6 : Fin 11)]
      change orb w 17 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(7 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (7 : Fin 11)]
      change orb w 16 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(10 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (10 : Fin 11)]
      change orb w 14 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 8
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 2 + 0 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 10 + 0 * orb w 9 + 0 * orb w 8 + a4 * orb w 7 + a5 * orb w 6 + orb w 17 = w 8
      simp [orb]
      field_simp [ha4, ha5, ha45]; ring
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(2 : Fin 4).1 + 11, by omega⟩ = w 9
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 1 + 0 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 8 + 0 * orb w 7 + 0 * orb w 8 + a4 * orb w 7 + a5 * orb w 5 + orb w 17 = w 9
      simp [orb]
      field_simp [ha4, ha5, ha45]; ring
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 0 col)) ⟨(3 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 1 + 0 * orb w 2 + 0 * orb w 4 + 0 * orb w 10 + 0 * orb w 8 + 0 * orb w 6 + 0 * orb w 8 + a4 * orb w 6 + a5 * orb w 5 + orb w 16 = w 10
      simp [orb]
      field_simp [ha4, ha5, ha45]; ring

theorem l3_case6_12_d4 (a4 a5 : K) (ha4 : a4 ≠ 0) (ha5 : a5 ≠ 0) (ha45 : a4 + a5 ≠ 0) :
    ∃ lift : (Fin 11 → K) → Fin 26 → K,
      (∀ w : Fin 11 → K, DeltaDirection 1 (lift w)) ∧
      (∀ (w : Fin 11 → K) (r : Fin 11),
        (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ lift w)
          (sigmaRows (localSwap 1 4) r) = w r) := by
  let orb (w : Fin 11 → K) : Fin 19 → K := ![
    0,
    0,
    0,
    0,
    ((w 0)),
    (((w 10) - (w 7)) / (a4 + a5)),
    ((-a4*(w 6) + a4*(w 9) - a5*(w 10) - a5*(w 6) + a5*(w 7) + a5*(w 9)) / (a4 ^ 2 + a4*a5)),
    ((w 1)),
    ((-(w 4) + (w 8)) / a5),
    0,
    ((w 2)),
    ((w 3)),
    0,
    0,
    ((w 7)),
    ((w 6)),
    0,
    ((w 5)),
    ((w 4))]
  refine ⟨fun w col ↦ orb w (delta19Index4 1 col), fun w col ↦ ?_, fun w r ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases r
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 4 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(1 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (1 : Fin 11)]
      change orb w 7 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(3 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (3 : Fin 11)]
      change orb w 10 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 11 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 18 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(7 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (7 : Fin 11)]
      change orb w 17 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(8 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (8 : Fin 11)]
      change orb w 15 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(9 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (9 : Fin 11)]
      change orb w 14 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 8
      rw [tauMat_w3_sing1]
      change 0 * orb w 2 + 0 * orb w 2 + 0 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 10 + 0 * orb w 9 + 0 * orb w 10 + a4 * orb w 9 + a5 * orb w 8 + orb w 18 = w 8
      simp [orb]
      field_simp [ha4, ha5, ha45]; ring
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(1 : Fin 4).1 + 11, by omega⟩ = w 9
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 2 + 0 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 10 + 0 * orb w 9 + 0 * orb w 7 + a4 * orb w 6 + a5 * orb w 5 + orb w 15 = w 9
      simp [orb]
      field_simp [ha4, ha5, ha45]; ring
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(3 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 2 + 0 * orb w 2 + 0 * orb w 4 + 0 * orb w 10 + 0 * orb w 10 + 0 * orb w 8 + 0 * orb w 7 + a4 * orb w 5 + a5 * orb w 5 + orb w 14 = w 10
      simp [orb]
      field_simp [ha4, ha5, ha45]; ring

theorem l3_case6_23_d4 (a4 a5 : K) (_ha4 : a4 ≠ 0) (ha5 : a5 ≠ 0) (ha45 : a4 + a5 ≠ 0) :
    ∃ lift : (Fin 11 → K) → Fin 26 → K,
      (∀ w : Fin 11 → K, DeltaDirection 2 (lift w)) ∧
      (∀ (w : Fin 11 → K) (r : Fin 11),
        (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ lift w)
          (sigmaRows (localSwap 2 4) r) = w r) := by
  let orb (w : Fin 11 → K) : Fin 19 → K := ![
    0,
    0,
    0,
    0,
    ((w 0)),
    ((a4*(w 10) - a4*(w 9) + a5*(w 10) - a5*(w 6)) / (a4*a5 + a5 ^ 2)),
    ((-(w 6) + (w 9)) / (a4 + a5)),
    ((w 1)),
    ((-(w 5) + (w 8)) / (a4 + a5)),
    ((w 2)),
    0,
    ((w 3)),
    0,
    ((w 7)),
    0,
    ((w 6)),
    0,
    ((w 5)),
    ((w 4))]
  refine ⟨fun w col ↦ orb w (delta19Index4 2 col), fun w col ↦ ?_, fun w r ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases r
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 4 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (1 : Fin 11)]
      change orb w 7 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(2 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (2 : Fin 11)]
      change orb w 9 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 11 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 18 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(6 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (6 : Fin 11)]
      change orb w 17 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(8 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (8 : Fin 11)]
      change orb w 15 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(10 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (10 : Fin 11)]
      change orb w 13 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 8
      rw [tauMat_w3_sing1]
      change 0 * orb w 2 + 0 * orb w 3 + 0 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 11 + 0 * orb w 10 + 0 * orb w 9 + a4 * orb w 8 + a5 * orb w 8 + orb w 17 = w 8
      simp [orb]
      field_simp [ha5, ha45]; ring
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 4).1 + 11, by omega⟩ = w 9
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 3 + 0 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 11 + 0 * orb w 10 + 0 * orb w 7 + a4 * orb w 6 + a5 * orb w 6 + orb w 15 = w 9
      simp [orb]
      field_simp [ha5, ha45]; ring
    · change (tauMat (fun _ ↦ sing1Nu 0 0 0 0 0 0 0 0 a4 a5) 4 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(2 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change 0 * orb w 1 + 0 * orb w 2 + 0 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 9 + 0 * orb w 8 + 0 * orb w 7 + a4 * orb w 6 + a5 * orb w 5 + orb w 15 = w 10
      simp [orb]
      field_simp [ha5, ha45]; ring

theorem l3_case1_12_d0 (c0 c1 c2 c3 a0 a2 a3 a4 a5 : K) (ha0 : a0 ≠ 0) :
    ∃ lift : (Fin 11 → K) → Fin 26 → K,
      (∀ w : Fin 11 → K, DeltaDirection 1 (lift w)) ∧
      (∀ (w : Fin 11 → K) (r : Fin 11),
        (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ lift w)
          (sigmaRows (localSwap 1 0) r) = w r) := by
  let orb (w : Fin 11 → K) : Fin 19 → K := ![
    0,
    ((w 0)),
    0,
    0,
    0,
    ((w 1)),
    ((w 2)),
    ((w 3)),
    0,
    ((-a3*(w 2) - a4*(w 1) - a5*(w 1) - c0*(w 0) + (w 10) - (w 6)) / a0),
    ((-a3*(w 3) - a4*(w 1) - a5*(w 1) - c0*(w 0) - (w 5) + (w 9)) / a0),
    ((-a0*a3*(w 3) - a0*a4*(w 2) - a0*a5*(w 1) - a0*c0*(w 0) - a0*(w 4) + a0*(w 8) + a2*a3*(w 2) + a2*a4*(w 1) + a2*a5*(w 1) + a2*c0*(w 0) - a2*(w 10) + a2*(w 6)) / (a0 ^ 2)),
    ((w 7)),
    ((w 6)),
    ((w 5)),
    ((w 4)),
    0,
    0,
    0]
  refine ⟨fun w col ↦ orb w (delta19Index4 1 col), fun w col ↦ ?_, fun w r ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases r
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 1 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(2 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (2 : Fin 11)]
      change orb w 5 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(3 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (3 : Fin 11)]
      change orb w 6 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 7 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 15 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(6 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (6 : Fin 11)]
      change orb w 14 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(7 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (7 : Fin 11)]
      change orb w 13 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(10 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (10 : Fin 11)]
      change orb w 12 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 8
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 3 + c3 * orb w 4 + a0 * orb w 11 + 0 * orb w 10 + a2 * orb w 9 + a3 * orb w 7 + a4 * orb w 6 + a5 * orb w 5 + orb w 15 = w 8
      simp [orb]
      field_simp [ha0]; ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(2 : Fin 4).1 + 11, by omega⟩ = w 9
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 2 + c3 * orb w 4 + a0 * orb w 10 + 0 * orb w 10 + a2 * orb w 8 + a3 * orb w 7 + a4 * orb w 5 + a5 * orb w 5 + orb w 14 = w 9
      simp [orb]
      field_simp [ha0]; ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 0 a2 a3 a4 a5) 0 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(3 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 2 + c3 * orb w 3 + a0 * orb w 9 + 0 * orb w 9 + a2 * orb w 8 + a3 * orb w 6 + a4 * orb w 5 + a5 * orb w 5 + orb w 13 = w 10
      simp [orb]
      field_simp [ha0]; ring

theorem l3_case1_23_d1_c3 (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) (hc3 : c3 ≠ 0) :
    ∃ lift : (Fin 11 → K) → Fin 26 → K,
      (∀ w : Fin 11 → K, DeltaDirection 2 (lift w)) ∧
      (∀ (w : Fin 11 → K) (r : Fin 11),
        (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ lift w)
          (sigmaRows (localSwap 2 1) r) = w r) := by
  let orb (w : Fin 11 → K) : Fin 19 → K := ![
    0,
    0,
    ((w 0)),
    0,
    ((-a3*(w 3) - a4*(w 2) - a5*(w 2) - c0*(w 0) - (w 4) + (w 8)) / c3),
    ((w 1)),
    0,
    0,
    ((w 2)),
    ((w 3)),
    0,
    0,
    ((w 7)),
    ((w 6)),
    (-a1*(w 2) - a2*(w 2) - a5*(w 1) - c1*(w 0) + (w 10)),
    (-a1*(w 3) - a2*(w 2) + a3*(w 3) + a4*(w 2) - a5*(w 1) + a5*(w 2) + c0*(w 0) - c1*(w 0) + (w 4) - (w 8) + (w 9)),
    ((w 5)),
    ((w 4)),
    0]
  refine ⟨fun w col ↦ orb w (delta19Index4 2 col), fun w col ↦ ?_, fun w r ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases r
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 2 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (1 : Fin 11)]
      change orb w 5 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(3 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (3 : Fin 11)]
      change orb w 8 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 9 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 17 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(7 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (7 : Fin 11)]
      change orb w 16 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(8 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (8 : Fin 11)]
      change orb w 13 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(9 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (9 : Fin 11)]
      change orb w 12 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 8
      rw [tauMat_w3_sing1]
      change c0 * orb w 2 + c1 * orb w 3 + c2 * orb w 3 + c3 * orb w 4 + a0 * orb w 11 + a1 * orb w 11 + a2 * orb w 10 + a3 * orb w 9 + a4 * orb w 8 + a5 * orb w 8 + orb w 17 = w 8
      simp [orb]
      field_simp [hc3]; ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 4).1 + 11, by omega⟩ = w 9
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 3 + c3 * orb w 4 + a0 * orb w 11 + a1 * orb w 9 + a2 * orb w 8 + a3 * orb w 7 + a4 * orb w 6 + a5 * orb w 5 + orb w 15 = w 9
      simp [orb]
      field_simp [hc3]; ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(3 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 3 + c3 * orb w 3 + a0 * orb w 10 + a1 * orb w 8 + a2 * orb w 8 + a3 * orb w 6 + a4 * orb w 6 + a5 * orb w 5 + orb w 14 = w 10
      simp [orb]
      ring

theorem l3_case1_23_d1_c12 (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) (hc12 : c1 + c2 ≠ 0) :
    ∃ lift : (Fin 11 → K) → Fin 26 → K,
      (∀ w : Fin 11 → K, DeltaDirection 2 (lift w)) ∧
      (∀ (w : Fin 11 → K) (r : Fin 11),
        (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ lift w)
          (sigmaRows (localSwap 2 1) r) = w r) := by
  let orb (w : Fin 11 → K) : Fin 19 → K := ![
    0,
    0,
    ((w 0)),
    ((-a3*(w 3) - a4*(w 2) - a5*(w 2) - c0*(w 0) - (w 4) + (w 8)) / (c1 + c2)),
    0,
    ((w 1)),
    0,
    0,
    ((w 2)),
    ((w 3)),
    0,
    0,
    ((w 7)),
    ((w 6)),
    ((-a1*c1*(w 2) - a1*c2*(w 2) - a2*c1*(w 2) - a2*c2*(w 2) + a3*c2*(w 3) + a3*c3*(w 3) + a4*c2*(w 2) + a4*c3*(w 2) - a5*c1*(w 1) - a5*c2*(w 1) + a5*c2*(w 2) + a5*c3*(w 2) + c0*c2*(w 0) + c0*c3*(w 0) - c1 ^ 2*(w 0) - c1*c2*(w 0) + c1*(w 10) + c2*(w 10) + c2*(w 4) - c2*(w 8) + c3*(w 4) - c3*(w 8)) / (c1 + c2)),
    ((-a1*c1*(w 3) - a1*c2*(w 3) - a2*c1*(w 2) - a2*c2*(w 2) + a3*c2*(w 3) + a4*c2*(w 2) - a5*c1*(w 1) - a5*c2*(w 1) + a5*c2*(w 2) + c0*c2*(w 0) - c1 ^ 2*(w 0) - c1*c2*(w 0) + c1*(w 9) + c2*(w 4) - c2*(w 8) + c2*(w 9)) / (c1 + c2)),
    ((w 5)),
    ((w 4)),
    0]
  refine ⟨fun w col ↦ orb w (delta19Index4 2 col), fun w col ↦ ?_, fun w r ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases r
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 2 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (1 : Fin 11)]
      change orb w 5 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(3 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (3 : Fin 11)]
      change orb w 8 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 9 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 17 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(7 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (7 : Fin 11)]
      change orb w 16 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(8 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (8 : Fin 11)]
      change orb w 13 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(9 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (9 : Fin 11)]
      change orb w 12 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 8
      rw [tauMat_w3_sing1]
      change c0 * orb w 2 + c1 * orb w 3 + c2 * orb w 3 + c3 * orb w 4 + a0 * orb w 11 + a1 * orb w 11 + a2 * orb w 10 + a3 * orb w 9 + a4 * orb w 8 + a5 * orb w 8 + orb w 17 = w 8
      simp [orb]
      field_simp [hc12]; ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 4).1 + 11, by omega⟩ = w 9
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 3 + c3 * orb w 4 + a0 * orb w 11 + a1 * orb w 9 + a2 * orb w 8 + a3 * orb w 7 + a4 * orb w 6 + a5 * orb w 5 + orb w 15 = w 9
      simp [orb]
      field_simp [hc12]; ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(3 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 3 + c3 * orb w 3 + a0 * orb w 10 + a1 * orb w 8 + a2 * orb w 8 + a3 * orb w 6 + a4 * orb w 6 + a5 * orb w 5 + orb w 14 = w 10
      simp [orb]
      field_simp [hc12]; ring

theorem l3_case1_23_d1_a01 (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) (ha01 : a0 + a1 ≠ 0) :
    ∃ lift : (Fin 11 → K) → Fin 26 → K,
      (∀ w : Fin 11 → K, DeltaDirection 2 (lift w)) ∧
      (∀ (w : Fin 11 → K) (r : Fin 11),
        (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ lift w)
          (sigmaRows (localSwap 2 1) r) = w r) := by
  let orb (w : Fin 11 → K) : Fin 19 → K := ![
    0,
    0,
    ((w 0)),
    0,
    0,
    ((w 1)),
    0,
    0,
    ((w 2)),
    ((w 3)),
    0,
    ((-a3*(w 3) - a4*(w 2) - a5*(w 2) - c0*(w 0) - (w 4) + (w 8)) / (a0 + a1)),
    ((w 7)),
    ((w 6)),
    (-a1*(w 2) - a2*(w 2) - a5*(w 1) - c1*(w 0) + (w 10)),
    ((-a0*a1*(w 3) - a0*a2*(w 2) + a0*a3*(w 3) + a0*a4*(w 2) - a0*a5*(w 1) + a0*a5*(w 2) + a0*c0*(w 0) - a0*c1*(w 0) + a0*(w 4) - a0*(w 8) + a0*(w 9) - a1 ^ 2*(w 3) - a1*a2*(w 2) - a1*a5*(w 1) - a1*c1*(w 0) + a1*(w 9)) / (a0 + a1)),
    ((w 5)),
    ((w 4)),
    0]
  refine ⟨fun w col ↦ orb w (delta19Index4 2 col), fun w col ↦ ?_, fun w r ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases r
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 2 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (1 : Fin 11)]
      change orb w 5 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(3 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (3 : Fin 11)]
      change orb w 8 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 9 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 17 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(7 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (7 : Fin 11)]
      change orb w 16 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(8 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (8 : Fin 11)]
      change orb w 13 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(9 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (9 : Fin 11)]
      change orb w 12 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 8
      rw [tauMat_w3_sing1]
      change c0 * orb w 2 + c1 * orb w 3 + c2 * orb w 3 + c3 * orb w 4 + a0 * orb w 11 + a1 * orb w 11 + a2 * orb w 10 + a3 * orb w 9 + a4 * orb w 8 + a5 * orb w 8 + orb w 17 = w 8
      simp [orb]
      field_simp [ha01]; ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 4).1 + 11, by omega⟩ = w 9
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 3 + c3 * orb w 4 + a0 * orb w 11 + a1 * orb w 9 + a2 * orb w 8 + a3 * orb w 7 + a4 * orb w 6 + a5 * orb w 5 + orb w 15 = w 9
      simp [orb]
      field_simp [ha01]; ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(3 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 3 + c3 * orb w 3 + a0 * orb w 10 + a1 * orb w 8 + a2 * orb w 8 + a3 * orb w 6 + a4 * orb w 6 + a5 * orb w 5 + orb w 14 = w 10
      simp [orb]
      ring

theorem l3_case1_23_d1_a2 (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 : K) (ha2 : a2 ≠ 0) :
    ∃ lift : (Fin 11 → K) → Fin 26 → K,
      (∀ w : Fin 11 → K, DeltaDirection 2 (lift w)) ∧
      (∀ (w : Fin 11 → K) (r : Fin 11),
        (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ lift w)
          (sigmaRows (localSwap 2 1) r) = w r) := by
  let orb (w : Fin 11 → K) : Fin 19 → K := ![
    0,
    0,
    ((w 0)),
    0,
    0,
    ((w 1)),
    0,
    0,
    ((w 2)),
    ((w 3)),
    ((-a3*(w 3) - a4*(w 2) - a5*(w 2) - c0*(w 0) - (w 4) + (w 8)) / a2),
    0,
    ((w 7)),
    ((w 6)),
    ((a0*a3*(w 3) + a0*a4*(w 2) + a0*a5*(w 2) + a0*c0*(w 0) + a0*(w 4) - a0*(w 8) - a1*a2*(w 2) - a2 ^ 2*(w 2) - a2*a5*(w 1) - a2*c1*(w 0) + a2*(w 10)) / a2),
    (-a1*(w 3) - a2*(w 2) - a5*(w 1) - c1*(w 0) + (w 9)),
    ((w 5)),
    ((w 4)),
    0]
  refine ⟨fun w col ↦ orb w (delta19Index4 2 col), fun w col ↦ ?_, fun w r ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases r
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 2 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (1 : Fin 11)]
      change orb w 5 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(3 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (3 : Fin 11)]
      change orb w 8 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 9 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 17 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(7 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (7 : Fin 11)]
      change orb w 16 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(8 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (8 : Fin 11)]
      change orb w 13 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(9 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (9 : Fin 11)]
      change orb w 12 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 8
      rw [tauMat_w3_sing1]
      change c0 * orb w 2 + c1 * orb w 3 + c2 * orb w 3 + c3 * orb w 4 + a0 * orb w 11 + a1 * orb w 11 + a2 * orb w 10 + a3 * orb w 9 + a4 * orb w 8 + a5 * orb w 8 + orb w 17 = w 8
      simp [orb]
      field_simp [ha2]; ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(1 : Fin 4).1 + 11, by omega⟩ = w 9
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 3 + c3 * orb w 4 + a0 * orb w 11 + a1 * orb w 9 + a2 * orb w 8 + a3 * orb w 7 + a4 * orb w 6 + a5 * orb w 5 + orb w 15 = w 9
      simp [orb]
      ring
    · change (tauMat (fun _ ↦ sing1Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 2 col)) ⟨(3 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change c0 * orb w 1 + c1 * orb w 2 + c2 * orb w 3 + c3 * orb w 3 + a0 * orb w 10 + a1 * orb w 8 + a2 * orb w 8 + a3 * orb w 6 + a4 * orb w 6 + a5 * orb w 5 + orb w 14 = w 10
      simp [orb]
      field_simp [ha2]; ring

theorem l1_case1_12_d1 (c2 a2 a4 a5 : K) (hc2 : c2 ≠ 0) :
    ∃ lift : (Fin 14 → K) → Fin 26 → K,
      (∀ w : Fin 14 → K, DeltaDirection 1 (lift w)) ∧
      (∀ (w : Fin 14 → K) (i : Fin 14),
        (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ lift w)
          ((8 : Fin 15).succAbove i) = w i) := by
  let orb (w : Fin 14 → K) : Fin 19 → K := ![
    0,
    ((a2*(w 2) + a4*(w 1) + a5*(w 1) + c2*(w 0) - (w 13) + (w 8)) / c2),
    ((w 0)),
    ((-a2*(w 3) - a4*(w 3) - a5*(w 2) + c2*(w 0) + (w 10) - (w 5)) / c2),
    0,
    ((w 1)),
    0,
    0,
    ((w 2)),
    ((w 3)),
    ((w 4)),
    0,
    ((w 9)),
    ((w 8)),
    ((w 12) - (w 13) + (w 8)),
    (a2*(w 2) + a4*(w 1) + a4*(w 3) + a5*(w 2) - (w 10) + (w 11) - (w 13) + (w 5) + (w 8)),
    ((w 7)),
    ((w 6)),
    ((w 5))]
  refine ⟨fun w col ↦ orb w (delta19Index4 1 col), fun w col ↦ ?_, fun w i ↦ ?_⟩
  · dsimp only; rw [delta19Index4_deltaColumn]
  · fin_cases i
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(0 : Fin 11).1, by omega⟩ = w 0
      rw [tauMat_mulVec_lt11 _ _ _ (0 : Fin 11)]
      change orb w 2 = w 0
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(1 : Fin 11).1, by omega⟩ = w 1
      rw [tauMat_mulVec_lt11 _ _ _ (1 : Fin 11)]
      change orb w 5 = w 1
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(2 : Fin 11).1, by omega⟩ = w 2
      rw [tauMat_mulVec_lt11 _ _ _ (2 : Fin 11)]
      change orb w 8 = w 2
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(3 : Fin 11).1, by omega⟩ = w 3
      rw [tauMat_mulVec_lt11 _ _ _ (3 : Fin 11)]
      change orb w 9 = w 3
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(4 : Fin 11).1, by omega⟩ = w 4
      rw [tauMat_mulVec_lt11 _ _ _ (4 : Fin 11)]
      change orb w 10 = w 4
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(5 : Fin 11).1, by omega⟩ = w 5
      rw [tauMat_mulVec_lt11 _ _ _ (5 : Fin 11)]
      change orb w 18 = w 5
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(6 : Fin 11).1, by omega⟩ = w 6
      rw [tauMat_mulVec_lt11 _ _ _ (6 : Fin 11)]
      change orb w 17 = w 6
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(7 : Fin 11).1, by omega⟩ = w 7
      rw [tauMat_mulVec_lt11 _ _ _ (7 : Fin 11)]
      change orb w 16 = w 7
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(9 : Fin 11).1, by omega⟩ = w 8
      rw [tauMat_mulVec_lt11 _ _ _ (9 : Fin 11)]
      change orb w 13 = w 8
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(10 : Fin 11).1, by omega⟩ = w 9
      rw [tauMat_mulVec_lt11 _ _ _ (10 : Fin 11)]
      change orb w 12 = w 9
      simp [orb]
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(0 : Fin 4).1 + 11, by omega⟩ = w 10
      rw [tauMat_w3_sing1]
      change (-c2) * orb w 2 + 0 * orb w 2 + c2 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 10 + a2 * orb w 9 + 0 * orb w 10 + a4 * orb w 9 + a5 * orb w 8 + orb w 18 = w 10
      simp [orb]
      field_simp [hc2]; ring
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(1 : Fin 4).1 + 11, by omega⟩ = w 11
      rw [tauMat_w3_sing1]
      change (-c2) * orb w 1 + 0 * orb w 2 + c2 * orb w 3 + 0 * orb w 4 + 0 * orb w 11 + 0 * orb w 10 + a2 * orb w 9 + 0 * orb w 7 + a4 * orb w 6 + a5 * orb w 5 + orb w 15 = w 11
      simp [orb]
      field_simp [hc2]; ring
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(2 : Fin 4).1 + 11, by omega⟩ = w 12
      rw [tauMat_w3_sing1]
      change (-c2) * orb w 1 + 0 * orb w 2 + c2 * orb w 2 + 0 * orb w 4 + 0 * orb w 10 + 0 * orb w 10 + a2 * orb w 8 + 0 * orb w 7 + a4 * orb w 5 + a5 * orb w 5 + orb w 14 = w 12
      simp [orb]
      field_simp [hc2]; ring
    · change (tauMat (fun _ ↦ sing1Nu (-c2) 0 c2 0 0 0 a2 0 a4 a5) 1 *ᵥ fun col ↦ orb w (delta19Index4 1 col)) ⟨(3 : Fin 4).1 + 11, by omega⟩ = w 13
      rw [tauMat_w3_sing1]
      change (-c2) * orb w 1 + 0 * orb w 2 + c2 * orb w 2 + 0 * orb w 3 + 0 * orb w 9 + 0 * orb w 9 + a2 * orb w 8 + 0 * orb w 6 + a4 * orb w 5 + a5 * orb w 5 + orb w 13 = w 13
      simp [orb]
      field_simp [hc2]; ring

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1DomNE
