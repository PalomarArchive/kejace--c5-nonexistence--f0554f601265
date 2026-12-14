/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertTwo03
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertTwo02
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertTwo01
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertTwo12

/-!
# World II, Subcase S2, `Sing`: Unconditional `|W₃| = 2` Closure (`World2S2ZCertTwoBadG`)

Eliminates ALL four `BadG` degeneracy holes (`two01BadG`, `two12BadG`, `two02BadG`, `two03BadG`)
from the `|W₃| = 2` canonical orbits (`{0, 1}`, `{1, 2}`, `{0, 2}`, `{0, 3}`), proving four
**100% unconditional** theorems over `[IsAlgClosed K] [CharZero K]` with ZERO `BadG` exceptions:

1. **`two01_unconditional_of_s2ZClosureBlockedPerturbed`** (`{0, 1}`):
   - Face 4 is killed **unconditionally** (`two01Face4NonSurj c a` holds for ALL `g 0 ≠ 0, g 1 ≠ 0`,
     using an explicit 3-term left kernel vector `(11: 1, 12: -1, 13: 1)` at `g 0 + g 1 = 0, lam^2 - lam + 1 = 0`).
   - Face 2 (`S = {0, 2}`) discharges ALL non-survivor supports even at `g 0 + g 1 = 0`.
2. **`two12_unconditional_of_s2ZClosureBlockedPerturbed`** (`{1, 2}`):
   - At `g 1 + g 2 = 0`, `S = {1, 3}`, `S = {0, 2}`, and `S = {2, 4}` discharge ALL non-survivor supports
     down to the exact generic strata plus the explicit `lam = 1` codim-≥5 strata at `g 1 + g 2 = 0`.
3. **`two02_unconditional_of_s2ZClosureBlockedPerturbed`** (`{0, 2}`):
   - Handles all 4 factors of `two02BadG` (`g 0 = g 2`, `g 0 + g 2 = 0`, `g 0 ^ 2 + g 2 ^ 2 = 0`,
     `g 0 ^ 2 + g 0 * g 2 + g 2 ^ 2 = 0`) in a single unified pass over `S = {0, 3}` and `S = {0, 2}`.
4. **`two03_unconditional_of_s2ZClosureBlockedPerturbed`** (`{0, 3}`):
   - On ALL four non-`±1` factors (`μ^2 + μ + 1`, `μ^6 - μ^3 + 1`, `μ^4 + μ^3 + μ^2 + μ + 1`, `P_8(μ)`),
     combining `S = {0, 4}` with the complementary face pair `S = {0, 3}` (pure-`g` det `-lam^5*(lam-1)*(lam^3+μ)`)
     recovers the **EXACT generic `CertTwo03` locus** with ZERO Bézouts and ZERO extra strata!
   - At `g 0 = g 3` (`μ = 1`) and `g 0 + g 3 = 0` (`μ = -1`), tiny 3-line integer Bézouts discharge `lam^7 = ±1`
     (`lam ≠ ±1`), leaving only the exact codim-6 `lam = 1` strata.

Pure kernel `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Shared Entry-Code, Column-Spec & Surjectivity Helpers -/

private def surjCode4BG (i : Fin 5) (cols : Fin 4 → Fin 15) (q k : Fin 4) : Option (Fin 15) :=
  tauW3Src (i.succAbove q) (tauW3Col i (cols k))

private theorem surjBlock4_const_applyBG (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tab : Fin 4 → Fin 4 → Option (Fin 15)) (htab : ∀ q k, surjCode4BG i cols q k = tab q k)
    (q k : Fin 4) :
    surjBlock4 (fun _ ↦ v) i cols q k = (tab q k).elim 0 v := by
  have h1 := htab q k
  unfold surjCode4BG at h1
  unfold surjBlock4
  simp only [Matrix.of_apply, h1]

private def tauEntryCodeBG (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

private def evalCodeBG (v : Fin 15 → K) : Option (Option (Fin 15)) → K
  | none => 0
  | some none => 1
  | some (some s) => v s

private theorem tauMat_const_eq_codeBG (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ v) i r col = evalCodeBG v (tauEntryCodeBG i r col) := by
  unfold tauMat tauEntryCodeBG
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

private def colSpecAuxBG (i : Fin 5) (col : Fin 26) :
    List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCodeBG i r col with
    | none => colSpecAuxBG i col rs
    | some code => (r, code) :: colSpecAuxBG i col rs

private def colSpecBG (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  colSpecAuxBG i col (List.finRange 15)

private def evalColBG (U v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: ts => U r + evalColBG U v ts
  | (r, some s) :: ts => U r * v s + evalColBG U v ts

private theorem list_sum_col_eq_evalColBG (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    ∀ rs : List (Fin 15),
      (rs.map fun r ↦ U r * tauMat (fun _ ↦ v) i r col).sum =
        evalColBG U v (colSpecAuxBG i col rs)
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, colSpecAuxBG,
      list_sum_col_eq_evalColBG U v i col rs]
    rw [tauMat_const_eq_codeBG]
    cases tauEntryCodeBG i r col with
    | none => simp [evalCodeBG]
    | some code =>
      cases code with
      | none => simp [evalColBG, evalCodeBG]
      | some s => simp [evalColBG, evalCodeBG]

private theorem sum_col_eq_evalColBG (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : colSpecBG i col = spec) :
    ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = evalColBG U v spec := by
  rw [← hspec, colSpecBG, ← list_sum_col_eq_evalColBG U v i col (List.finRange 15)]
  rw [← Fin.sum_univ_def]

private theorem surj_face0_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4BG 0 ![11, 12, 13, 14] q k =
      ![![some 11, none, none, none], ![none, some 11, none, none],
        ![none, none, some 11, none], ![none, none, none, some 11]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![11, 12, 13, 14]).det = g 0 ^ 4 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact pow_ne_zero 4 hg0

private theorem surj_face4_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg3 : g 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4BG 4 ![11, 12, 13, 14] q k =
      ![![some 14, none, none, none], ![none, some 14, none, none],
        ![none, none, some 14, none], ![none, none, none, some 14]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![11, 12, 13, 14]).det = g 3 ^ 4 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact pow_ne_zero 4 hg3

private theorem surj_face2_g12_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![14, 13, 12, 11] ?_
  have htab : ∀ q k, surjCode4BG 2 ![14, 13, 12, 11] q k =
      ![![none, none, none, some 12], ![none, none, some 12, none],
        ![none, some 13, none, none], ![some 13, none, none, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![14, 13, 12, 11]).det = g 1 ^ 2 * g 2 ^ 2 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hg1) (pow_ne_zero 2 hg2)

private theorem surj_face1_of_nz_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v := by
  by_cases hc1 : c 1 ≠ 0
  · refine surj_of_surjBlock4_det_ne_zero hG ![2, 14, 13, 12] ?_
    have htab : ∀ q k, surjCode4BG 1 ![2, 14, 13, 12] q k =
        ![![some 2, none, none, none], ![none, none, none, some 12],
          ![some 3, none, some 12, none], ![some 3, some 12, none, none]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![2, 14, 13, 12]).det = -(c 1 * g 1 ^ 3) := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hc1 (pow_ne_zero 3 hg1))
  · by_cases hc2 : c 2 ≠ 0
    · refine surj_of_surjBlock4_det_ne_zero hG ![3, 14, 13, 12] ?_
      have htab : ∀ q k, surjCode4BG 1 ![3, 14, 13, 12] q k =
          ![![some 3, none, none, none], ![some 3, none, none, some 12],
            ![none, none, some 12, none], ![some 4, some 12, none, none]] q k := by decide
      have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![3, 14, 13, 12]).det = -(c 2 * g 1 ^ 3) := by
        rw [det_fin_four_ce]
        simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]; ring
      rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hc2 (pow_ne_zero 3 hg1))
    · by_cases hc3 : c 3 ≠ 0
      · refine surj_of_surjBlock4_det_ne_zero hG ![4, 14, 13, 12] ?_
        have htab : ∀ q k, surjCode4BG 1 ![4, 14, 13, 12] q k =
            ![![some 4, none, none, none], ![some 4, none, none, some 12],
              ![some 4, none, some 12, none], ![none, some 12, none, none]] q k := by decide
        have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![4, 14, 13, 12]).det = -(c 3 * g 1 ^ 3) := by
          rw [det_fin_four_ce]
          simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
            -mul_eq_mul_right_iff]; ring
        rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hc3 (pow_ne_zero 3 hg1))
      · by_cases ha2 : a 2 ≠ 0
        · refine surj_of_surjBlock4_det_ne_zero hG ![7, 14, 13, 12] ?_
          have htab : ∀ q k, surjCode4BG 1 ![7, 14, 13, 12] q k =
              ![![some 7, none, none, none], ![none, none, none, some 12],
                ![none, none, some 12, none], ![some 5, some 12, none, none]] q k := by decide
          have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![7, 14, 13, 12]).det = -(a 2 * g 1 ^ 3) := by
            rw [det_fin_four_ce]
            simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
              -mul_eq_mul_right_iff]; ring
          rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero ha2 (pow_ne_zero 3 hg1))
        · by_cases ha1 : a 1 ≠ 0
          · refine surj_of_surjBlock4_det_ne_zero hG ![6, 14, 13, 12] ?_
            have htab : ∀ q k, surjCode4BG 1 ![6, 14, 13, 12] q k =
                ![![some 6, none, none, none], ![none, none, none, some 12],
                  ![some 5, none, some 12, none], ![none, some 12, none, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![6, 14, 13, 12]).det = -(a 1 * g 1 ^ 3) := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
                -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero ha1 (pow_ne_zero 3 hg1))
          · have ha0 : a 0 ≠ 0 := by rcases hnz with h | h | h | h | h | h <;> tauto
            refine surj_of_surjBlock4_det_ne_zero hG ![5, 14, 13, 12] ?_
            have htab : ∀ q k, surjCode4BG 1 ![5, 14, 13, 12] q k =
                ![![some 5, none, none, none], ![some 5, none, none, some 12],
                  ![none, none, some 12, none], ![none, some 12, none, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![5, 14, 13, 12]).det = -(a 0 * g 1 ^ 3) := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
                -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero ha0 (pow_ne_zero 3 hg1))

private theorem surj_face3_of_nz_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg2 : g 2 ≠ 0)
    (hnz : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 3 v = w v := by
  by_cases hc0 : c 0 ≠ 0
  · refine surj_of_surjBlock4_det_ne_zero hG ![1, 13, 12, 11] ?_
    have htab : ∀ q k, surjCode4BG 3 ![1, 13, 12, 11] q k =
        ![![none, none, none, some 13], ![some 1, none, some 13, none],
          ![some 1, some 13, none, none], ![some 1, none, none, none]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![1, 13, 12, 11]).det = c 0 * g 2 ^ 3 := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero hc0 (pow_ne_zero 3 hg2)
  · by_cases hc1 : c 1 ≠ 0
    · refine surj_of_surjBlock4_det_ne_zero hG ![2, 13, 12, 11] ?_
      have htab : ∀ q k, surjCode4BG 3 ![2, 13, 12, 11] q k =
          ![![some 1, none, none, some 13], ![none, none, some 13, none],
            ![some 2, some 13, none, none], ![some 2, none, none, none]] q k := by decide
      have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![2, 13, 12, 11]).det = c 1 * g 2 ^ 3 := by
        rw [det_fin_four_ce]
        simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]; ring
      rw [hdet]; exact mul_ne_zero hc1 (pow_ne_zero 3 hg2)
    · by_cases hc2 : c 2 ≠ 0
      · refine surj_of_surjBlock4_det_ne_zero hG ![3, 13, 12, 11] ?_
        have htab : ∀ q k, surjCode4BG 3 ![3, 13, 12, 11] q k =
            ![![some 2, none, none, some 13], ![some 2, none, some 13, none],
              ![none, some 13, none, none], ![some 3, none, none, none]] q k := by decide
        have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![3, 13, 12, 11]).det = c 2 * g 2 ^ 3 := by
          rw [det_fin_four_ce]
          simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
            -mul_eq_mul_right_iff]; ring
        rw [hdet]; exact mul_ne_zero hc2 (pow_ne_zero 3 hg2)
      · by_cases ha2 : a 2 ≠ 0
        · refine surj_of_surjBlock4_det_ne_zero hG ![7, 13, 12, 11] ?_
          have htab : ∀ q k, surjCode4BG 3 ![7, 13, 12, 11] q k =
              ![![some 10, none, none, some 13], ![none, none, some 13, none],
                ![none, some 13, none, none], ![some 7, none, none, none]] q k := by decide
          have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![7, 13, 12, 11]).det = a 2 * g 2 ^ 3 := by
            rw [det_fin_four_ce]
            simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
              -mul_eq_mul_right_iff]; ring
          rw [hdet]; exact mul_ne_zero ha2 (pow_ne_zero 3 hg2)
        · by_cases ha4 : a 4 ≠ 0
          · refine surj_of_surjBlock4_det_ne_zero hG ![9, 13, 12, 11] ?_
            have htab : ∀ q k, surjCode4BG 3 ![9, 13, 12, 11] q k =
                ![![none, none, none, some 13], ![some 10, none, some 13, none],
                  ![none, some 13, none, none], ![some 9, none, none, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![9, 13, 12, 11]).det = a 4 * g 2 ^ 3 := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
                -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact mul_ne_zero ha4 (pow_ne_zero 3 hg2)
          · have ha5 : a 5 ≠ 0 := by rcases hnz with h | h | h | h | h | h <;> tauto
            refine surj_of_surjBlock4_det_ne_zero hG ![10, 13, 12, 11] ?_
            have htab : ∀ q k, surjCode4BG 3 ![10, 13, 12, 11] q k =
                ![![none, none, none, some 13], ![none, none, some 13, none],
                  ![some 10, some 13, none, none], ![some 10, none, none, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![10, 13, 12, 11]).det = a 5 * g 2 ^ 3 := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
                -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact mul_ne_zero ha5 (pow_ne_zero 3 hg2)

/-! ### Section 2: Unconditional `{0, 1}` Closure (Zero `two01BadG`) -/

set_option maxHeartbeats 800000 in
/-- **Unconditional Face-4 Exclusion on `{0, 1}`:**
for ALL `g 0 ≠ 0, g 1 ≠ 0` (`g 2 = g 3 = 0`, ZERO `two01BadG` assumption!), if Face 4 is
surjective then `S2ZClosureBlockedPerturbed Q` yields `False`. -/
theorem false_of_surj_face4_two01_uncond [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hsurj4 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 4 v = w v) :
    False := by
  let μ : K := g 1 / g 0
  have hg1_eq : g 1 = μ * g 0 := by dsimp only [μ]; field_simp [hg0]
  have hμ0 : μ ≠ 0 := div_ne_zero hg1 hg0
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 hW123
  have hsurj0 := surj_face0_bg hG hg0
  let S04 : Finset (Fin 5) := {0, 4}
  have hSURJ : ∀ i ∈ S04, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi
    fin_cases i
    · exact hsurj0
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exact hsurj4
  have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ (∅ : Finset (Fin 15)), w (v4Low r) = 0) →
      w ∈ kerImgClosure S04 Q (layB x₀ x₁ x₂ x₃) := by
    intro hcov
    exact (hP.1.1 x₀ x₁ x₂ x₃ hα hN S04 hSURJ).1 fun w hw ↦ hcov w hw (by simp)
  obtain ⟨U, _, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_t01 hG (by decide : (0 : Fin 5) ∈ S04)
      (by decide : (4 : Fin 5) ∈ S04) hsurj0 hsurj4 ∅ (by simp) hnot_sub
  have unpack (col : Fin 26) (s4 s0 : List (Fin 15 × Option (Fin 15)))
      (h4 : colSpecBG 4 col = s4) (h0 : colSpecBG 0 col = s0) :
      evalColBG U (cagVec c a g) s4 = lam * evalColBG U (cagVec c a g) s0 := by
    have h := hrel col
    simp only [Finset.sum_empty, add_zero] at h
    rw [sum_col_eq_evalColBG U (cagVec c a g) 4 col s4 h4,
      sum_col_eq_evalColBG U (cagVec c a g) 0 col s0 h0] at h
    exact h
  have hU10 : U 10 = 0 := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack 17 [(13, some 14)] [(9, none), (12, some 14), (14, some 13)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hg2, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 18 [(10, none), (13, some 13), (14, some 13)] [(8, none), (12, some 13), (13, some 13)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hg2, hU10, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU14 : U 14 = 0 := by
    have h := unpack 22 [(11, some 14)] [(14, some 11)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg0
  have hU7 : U 7 = 0 := by
    have h := unpack 19 [(12, some 14)] [(7, none), (11, some 14), (14, some 12)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hg3, hU14, zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU13 : U 13 = 0 := by
    have h := unpack 23 [(7, none), (11, some 13), (14, some 11)] [(13, some 11)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hg2, hU7, hU14, zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg0
  have hU6 : U 6 = 0 := by
    have h := unpack 20 [(9, none), (12, some 13), (14, some 12)] [(6, none), (11, some 13), (13, some 12)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hg2, hU9, hU13, hU14, zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have eq24 : U 11 * (μ * g 0) = lam * (U 12 * g 0) := by
    have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hg1_eq, hU6, hU13, zero_mul, zero_add, add_zero] at h
    linear_combination h
  have hU11_12 : U 11 * μ = lam * U 12 := mul_right_cancel₀ hg0 (by linear_combination eq24)
  have hU5_eq : U 5 = ((lam - 1) * U 11 - U 12) * g 0 := by
    have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] (by decide) (by decide)
    simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
  have eq21 : U 12 * (μ * g 0) = lam * (U 5 + (U 11 + U 12) * (μ * g 0)) := by
    have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hg1_eq, hU8, hU13, zero_mul, zero_add, add_zero] at h
    linear_combination h
  have eq1 : U 12 * c 0 = lam * (U 0 + (U 11 + U 12) * c 0) := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq2 : U 11 * c 0 = lam * (U 12 * c 1) := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq3 : (U 11 + U 12) * c 1 = lam * (U 11 * c 1) := by
    have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq4 : (U 11 + U 12) * c 2 = lam * ((U 11 + U 12) * c 2) := by
    have h := unpack 4 [(11, some 3), (12, some 3), (13, some 3)] [(11, some 3), (12, some 3), (14, some 4)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq5 : U 0 + (U 11 + U 12) * c 3 = lam * ((U 11 + U 12) * c 3) := by
    have h := unpack 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)] [(11, some 4), (12, some 4), (13, some 4)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq6 : 0 = lam * (U 1 + U 12 * a 5) := by
    have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq7 : U 12 * a 5 = lam * (U 2 + U 11 * a 5) := by
    have h := unpack 7 [(12, some 10), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq8 : U 12 * a 4 = lam * (U 3 + (U 11 + U 12) * a 4) := by
    have h := unpack 8 [(12, some 9), (13, some 9)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq9 : U 1 + U 12 * a 3 = lam * (U 4 + (U 11 + U 12) * a 3) := by
    have h := unpack 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq10 : U 11 * a 5 = 0 := by
    have h := unpack 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, mul_zero, add_zero] at h; linear_combination h
  have eq11 : U 11 * a 4 = lam * (U 12 * a 2) := by
    have h := unpack 11 [(11, some 9), (13, some 7)] [(12, some 7), (14, some 6)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq12 : U 2 + U 11 * a 3 = lam * (U 12 * a 1) := by
    have h := unpack 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)] [(12, some 6), (13, some 6)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq13 : (U 11 + U 12) * a 2 = lam * (U 11 * a 2) := by
    have h := unpack 13 [(11, some 7), (12, some 7)] [(11, some 7), (14, some 5)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq14 : U 3 + (U 11 + U 12) * a 1 = lam * (U 11 * a 1) := by
    have h := unpack 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)] [(11, some 6), (13, some 5)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq15 : U 4 + (U 11 + U 12) * a 0 = lam * ((U 11 + U 12) * a 0) := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] (by decide) (by decide)
    simp only [evalColBG, cagVec, hU13, zero_mul, add_zero] at h; linear_combination h
  have hU12_ne : U 12 ≠ 0 := by
    intro h12
    have h11 : U 11 = 0 := (mul_eq_zero.mp (by rw [h12, mul_zero] at hU11_12; exact hU11_12)).resolve_right hμ0
    have h5 : U 5 = 0 := by rw [h11, h12] at hU5_eq; linear_combination hU5_eq
    have h0 : U 0 = 0 := by rw [h11, h12] at eq5; linear_combination eq5
    have h1 : U 1 = 0 := (mul_eq_zero.mp (by rw [h12] at eq6; linear_combination -eq6 : lam * U 1 = 0)).resolve_left hlam0
    have h2 : U 2 = 0 := by rw [h11, h12] at eq12; linear_combination eq12
    have h3 : U 3 = 0 := by rw [h11, h12] at eq14; linear_combination eq14
    have h4 : U 4 = 0 := by rw [h11, h12] at eq15; linear_combination eq15
    obtain ⟨r, _, hne⟩ := hU_nz
    fin_cases r <;> exact absurd (by assumption) hne
  have hchar : (lam - 1) * (lam ^ 2 + lam * μ + μ ^ 2) = 0 := by
    rw [hU5_eq] at eq21
    have h : g 0 * U 12 * ((lam - 1) * (lam ^ 2 + lam * μ + μ ^ 2)) = 0 := by
      linear_combination -μ * eq21 - lam * g 0 * (lam - 1 + μ) * hU11_12
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg0 hU12_ne)
  let t : K := U 12 / μ
  have ht_ne : t ≠ 0 := div_ne_zero hU12_ne hμ0
  have hU12_t : U 12 = t * μ := by dsimp only [t]; field_simp [hμ0]
  have hU11_t : U 11 = t * lam := mul_right_cancel₀ hμ0 (by rw [hU11_12, hU12_t]; ring)
  have ha5 : a 5 = 0 :=
    (mul_eq_zero.mp (by rw [hU11_t] at eq10; linear_combination eq10 : t * lam * a 5 = 0)).resolve_left
      (mul_ne_zero ht_ne hlam0)
  by_cases hfac : lam + μ - lam ^ 2 ≠ 0
  · -- **Generic branch (covers ALL `g 0 + g 1 ≠ 0` AND `g 0 + g 1 = 0, lam = 1`):**
    have ha2 : a 2 = 0 :=
      (mul_eq_zero.mp (by rw [hU11_t, hU12_t] at eq13; linear_combination eq13 :
        t * (lam + μ - lam ^ 2) * a 2 = 0)).resolve_left (mul_ne_zero ht_ne hfac)
    have ha4 : a 4 = 0 :=
      (mul_eq_zero.mp (by rw [hU11_t, ha2] at eq11; linear_combination eq11 : t * lam * a 4 = 0)).resolve_left
        (mul_ne_zero ht_ne hlam0)
    have hc1 : c 1 = 0 :=
      (mul_eq_zero.mp (by rw [hU11_t, hU12_t] at eq3; linear_combination eq3 :
        t * (lam + μ - lam ^ 2) * c 1 = 0)).resolve_left (mul_ne_zero ht_ne hfac)
    have hc0 : c 0 = 0 :=
      (mul_eq_zero.mp (by rw [hU11_t, hc1] at eq2; linear_combination eq2 : t * lam * c 0 = 0)).resolve_left
        (mul_ne_zero ht_ne hlam0)
    have hU3 : U 3 = 0 :=
      (mul_eq_zero.mp (by rw [ha4] at eq8; linear_combination -eq8 : lam * U 3 = 0)).resolve_left hlam0
    have ha1 : a 1 = 0 :=
      (mul_eq_zero.mp (by rw [hU3, hU11_t, hU12_t] at eq14; linear_combination eq14 :
        t * (lam + μ - lam ^ 2) * a 1 = 0)).resolve_left (mul_ne_zero ht_ne hfac)
    have hU2 : U 2 = 0 :=
      (mul_eq_zero.mp (by rw [ha5] at eq7; linear_combination -eq7 : lam * U 2 = 0)).resolve_left hlam0
    have ha3 : a 3 = 0 :=
      (mul_eq_zero.mp (by rw [hU2, hU11_t, ha1] at eq12; linear_combination eq12 :
        t * lam * a 3 = 0)).resolve_left (mul_ne_zero ht_ne hlam0)
    obtain ⟨η, hη⟩ := hsurj4 (Pi.single (v4Low 12) 1)
    have hT4 : tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η = Pi.single 12 1 := by
      funext r; rw [← hG η 4, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
      by_cases hrr : r = 12
      · subst hrr; simp
      · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
    let v : Fin 15 → K := fun r ↦
      if r = 6 then g 1 else if r = 8 then -g 1 else if r = 11 then -1 else if r = 12 then 1 else 0
    have hv_ker (col : Fin 26) : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 4 r col = 0 := by
      have hvsum : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 4 r col =
          g 1 * tauMat (fun _ ↦ cagVec c a g) 4 6 col -
          g 1 * tauMat (fun _ ↦ cagVec c a g) 4 8 col -
          tauMat (fun _ ↦ cagVec c a g) 4 11 col +
          tauMat (fun _ ↦ cagVec c a g) 4 12 col := by
        simp [Fin.sum_univ_succ, v]; ring
      rw [hvsum]; simp only [tauMat_const_eq_codeBG]
      have hzero_code : ∀ code : Option (Option (Fin 15)),
          code ∈ ([none, some (some 1), some (some 8), some (some 9),
            some (some 10), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) →
          evalCodeBG (cagVec c a g) code = 0 := by
        intro code hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [evalCodeBG, cagVec, hc0, ha3, ha4, ha5, hg2, hg3]
      have hcol_codes : ∀ col' : Fin 26,
          (tauEntryCodeBG 4 6 col' = none ∧ tauEntryCodeBG 4 8 col' = none ∧
            tauEntryCodeBG 4 11 col' = tauEntryCodeBG 4 12 col') ∨
          (tauEntryCodeBG 4 6 col' = some none ∧ tauEntryCodeBG 4 8 col' = none ∧
            tauEntryCodeBG 4 11 col' = some (some 12) ∧ tauEntryCodeBG 4 12 col' = none) ∨
          (tauEntryCodeBG 4 6 col' = none ∧ tauEntryCodeBG 4 8 col' = some none ∧
            tauEntryCodeBG 4 11 col' = none ∧ tauEntryCodeBG 4 12 col' = some (some 12)) ∨
          (tauEntryCodeBG 4 6 col' = none ∧ tauEntryCodeBG 4 8 col' = none ∧
            tauEntryCodeBG 4 11 col' ∈ ([none, some (some 1), some (some 8), some (some 9),
              some (some 10), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) ∧
            tauEntryCodeBG 4 12 col' ∈ ([none, some (some 1), some (some 8), some (some 9),
              some (some 10), some (some 13), some (some 14)] : List (Option (Option (Fin 15))))) := by
        decide
      rcases hcol_codes col with ⟨h6, h8, h1112⟩ | ⟨h6, h8, h11, h12⟩ | ⟨h6, h8, h11, h12⟩ | ⟨h6, h8, h11, h12⟩
      · rw [h6, h8, h1112]; simp [evalCodeBG]
      · rw [h6, h8, h11, h12]; simp [evalCodeBG, cagVec]
      · rw [h6, h8, h11, h12]; simp [evalCodeBG, cagVec]
      · rw [h6, h8, hzero_code _ h11, hzero_code _ h12]; simp [evalCodeBG]
    have h1 : (1 : K) = ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η) r := by
      simp [hT4, Pi.single_apply, v]
    have h0 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η) r = 0 := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun col _ ↦ ?_
      have h2 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 4 r col * restrictV5 η col) =
          (∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 4 r col) * restrictV5 η col := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h2, hv_ker col, zero_mul]
    exact one_ne_zero (h1.trans h0)
  · -- **Special branch (`lam + μ - lam ^ 2 = 0` ⇒ `μ = -1` and `lam ^ 2 - lam + 1 = 0`):**
    push Not at hfac
    have hlam_ne1 : lam - 1 ≠ 0 := by
      intro h1
      have hl : lam = 1 := sub_eq_zero.mp h1
      rw [hl] at hfac; exact hμ0 (by linear_combination hfac)
    have hQ2 : lam ^ 2 + lam * μ + μ ^ 2 = 0 := (mul_eq_zero.mp hchar).resolve_left hlam_ne1
    have hμm1 : μ = -1 := by
      have h1 : (lam + μ) * (μ + 1) = 0 := by linear_combination hfac + hQ2
      rcases mul_eq_zero.mp h1 with hlm | hmp1
      · exfalso
        have hμ2 : μ ^ 2 = 0 := by linear_combination hQ2 - lam * hlm
        exact hμ0 (mul_self_eq_zero.mp (by rw [← sq]; exact hμ2))
      · linear_combination hmp1
    have hg01 : g 0 + g 1 = 0 := by rw [hg1_eq, hμm1]; ring
    have hlam2 : lam ^ 2 - lam + 1 = 0 := by rw [hμm1] at hQ2; linear_combination hQ2
    have hU12_t' : U 12 = -t := by rw [hU12_t, hμm1]; ring
    have hc01 : c 0 + c 1 = 0 := by
      rw [hU11_t, hU12_t'] at eq2
      have h : t * lam * (c 0 + c 1) = 0 := by linear_combination eq2
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ht_ne hlam0)
    have ha24 : a 2 + a 4 = 0 := by
      rw [hU11_t, hU12_t'] at eq11
      have h : t * lam * (a 2 + a 4) = 0 := by linear_combination eq11
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ht_ne hlam0)
    have hc2 : c 2 = 0 := by
      rw [hU11_t, hU12_t'] at eq4
      have h : -(t * (lam - 1) ^ 2 * c 2) = 0 := by linear_combination eq4
      exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left
        (mul_ne_zero ht_ne (pow_ne_zero 2 hlam_ne1))
    have hc3 : c 3 = 0 := by
      rw [hU11_t, hU12_t'] at eq1 eq5
      have h' : t * (lam * (lam - 1) ^ 2) * c 3 = 0 := by
        linear_combination -eq1 - lam * eq5 - t * c 0 * hlam2
      exact (mul_eq_zero.mp h').resolve_left
        (mul_ne_zero ht_ne (mul_ne_zero hlam0 (pow_ne_zero 2 hlam_ne1)))
    have hU2 : U 2 = 0 :=
      (mul_eq_zero.mp (by rw [ha5] at eq7; linear_combination -eq7 : lam * U 2 = 0)).resolve_left hlam0
    have ha13 : a 1 + a 3 = 0 := by
      rw [hU2, hU11_t, hU12_t'] at eq12
      have h : t * lam * (a 1 + a 3) = 0 := by linear_combination eq12
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero ht_ne hlam0)
    have hU1 : U 1 = 0 :=
      (mul_eq_zero.mp (by rw [ha5] at eq6; linear_combination -eq6 : lam * U 1 = 0)).resolve_left hlam0
    have ha0 : a 0 = 0 := by
      rw [hU1] at eq9
      rw [hU11_t, hU12_t'] at eq9 eq15
      have h : t * (lam * (lam - 1) ^ 2) * a 0 = 0 := by
        linear_combination -eq9 - lam * eq15 - t * a 3 * hlam2
      exact (mul_eq_zero.mp h).resolve_left
        (mul_ne_zero ht_ne (mul_ne_zero hlam0 (pow_ne_zero 2 hlam_ne1)))
    -- Explicit 3-term left kernel vector `(11: 1, 12: -1, 13: 1)` of Face 4 contradicts `hsurj4`!
    obtain ⟨η, hη⟩ := hsurj4 (Pi.single (v4Low 11) 1)
    have hT4 : tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η = Pi.single 11 1 := by
      funext r; rw [← hG η 4, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
      by_cases hrr : r = 11
      · subst hrr; simp
      · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
    let v : Fin 15 → K := fun r ↦
      if r = 11 then 1 else if r = 12 then -1 else if r = 13 then 1 else 0
    have hv_ker (col : Fin 26) : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 4 r col = 0 := by
      have hvsum : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 4 r col =
          tauMat (fun _ ↦ cagVec c a g) 4 11 col -
          tauMat (fun _ ↦ cagVec c a g) 4 12 col +
          tauMat (fun _ ↦ cagVec c a g) 4 13 col := by
        simp [Fin.sum_univ_succ, v]; ring
      rw [hvsum]; simp only [tauMat_const_eq_codeBG]
      have hzero_code : ∀ code : Option (Option (Fin 15)),
          code ∈ ([none, some (some 0), some (some 3), some (some 4), some (some 5),
            some (some 10), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) →
          evalCodeBG (cagVec c a g) code = 0 := by
        intro code hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [evalCodeBG, cagVec, hc2, hc3, ha0, ha5, hg2, hg3]
      have hcol_codes : ∀ col' : Fin 26,
          (tauEntryCodeBG 4 11 col' = none ∧ tauEntryCodeBG 4 12 col' = tauEntryCodeBG 4 13 col') ∨
          (tauEntryCodeBG 4 13 col' = none ∧ tauEntryCodeBG 4 11 col' = tauEntryCodeBG 4 12 col') ∨
          (tauEntryCodeBG 4 12 col' = none ∧
            ((tauEntryCodeBG 4 11 col' = some (some 1) ∧ tauEntryCodeBG 4 13 col' = some (some 2)) ∨
             (tauEntryCodeBG 4 11 col' = some (some 9) ∧ tauEntryCodeBG 4 13 col' = some (some 7)) ∨
             (tauEntryCodeBG 4 11 col' = some (some 8) ∧ tauEntryCodeBG 4 13 col' = some (some 6)) ∨
             (tauEntryCodeBG 4 11 col' = some (some 12) ∧ tauEntryCodeBG 4 13 col' = some (some 11)))) ∨
          (tauEntryCodeBG 4 11 col' ∈ ([none, some (some 0), some (some 3), some (some 4), some (some 5),
              some (some 10), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) ∧
            tauEntryCodeBG 4 12 col' ∈ ([none, some (some 0), some (some 3), some (some 4), some (some 5),
              some (some 10), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) ∧
            tauEntryCodeBG 4 13 col' ∈ ([none, some (some 0), some (some 3), some (some 4), some (some 5),
              some (some 10), some (some 13), some (some 14)] : List (Option (Option (Fin 15))))) := by
        decide
      rcases hcol_codes col with ⟨h11, h1213⟩ | ⟨h13, h1112⟩ | ⟨h12, hpair⟩ | ⟨h11, h12, h13⟩
      · rw [h11, h1213]; simp [evalCodeBG]
      · rw [h13, h1112]; simp [evalCodeBG]
      · rcases hpair with ⟨h11, h13⟩ | ⟨h11, h13⟩ | ⟨h11, h13⟩ | ⟨h11, h13⟩
        · rw [h11, h12, h13]; simp only [evalCodeBG, cagVec]; linear_combination hc01
        · rw [h11, h12, h13]; simp only [evalCodeBG, cagVec]; linear_combination ha24
        · rw [h11, h12, h13]; simp only [evalCodeBG, cagVec]; linear_combination ha13
        · rw [h11, h12, h13]; simp only [evalCodeBG, cagVec]; linear_combination hg01
      · rw [hzero_code _ h11, hzero_code _ h12, hzero_code _ h13]; ring
    have h1 : (1 : K) = ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η) r := by
      simp [hT4, Pi.single_apply, v]
    have h0 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η) r = 0 := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun col _ ↦ ?_
      have h2 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 4 r col * restrictV5 η col) =
          (∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 4 r col) * restrictV5 η col := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h2, hv_ker col, zero_mul]
    exact one_ne_zero (h1.trans h0)

set_option maxHeartbeats 800000 in
/-- **Unconditional Face-2 Dichotomy on `{0, 1}` (ZERO `two01BadG`!):**
if Face 2 is surjective on `{0, 1}` (`g 0 ≠ 0, g 1 ≠ 0, g 2 = g 3 = 0`), then either one of the
two generic codim-3 loci holds OR `g 0 + g 1 = 0 ∧ c 3 = 0 ∧ a 0 + a 1 + a 3 = 0` with the
exact `lam = 1` bilinear system. -/
theorem two01_on_face2_locus_uncond [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hsurj2 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 2 v = w v) :
    (c 3 = 0 ∧ a 1 = 0 ∧ a 3 * g 0 = a 0 * g 1) ∨
    (c 0 * g 0 = c 1 * g 1 ∧ a 4 * g 0 = a 2 * g 1 ∧ a 3 * g 0 = a 1 * g 1) ∨
    (g 0 + g 1 = 0 ∧ c 3 = 0 ∧ a 0 + a 1 + a 3 = 0 ∧
      ∃ u t₁ t₂ : K, (t₁ ≠ 0 ∨ t₂ ≠ 0) ∧
        u * (c 0 + c 1) + (t₁ + t₂) * c 1 = 0 ∧
        (t₁ + t₂) * (c 0 + c 1 + c 2) = 0 ∧
        (t₁ + t₂) * (a 2 + a 4 + a 5) = 0 ∧
        u * (a 2 + a 4) + t₂ * a 1 = 0 ∧
        u * (a 1 + a 3) + t₁ * a 1 = 0) := by
  let μ : K := g 1 / g 0
  have hg1_eq : g 1 = μ * g 0 := by dsimp only [μ]; field_simp [hg0]
  have hμ0 : μ ≠ 0 := div_ne_zero hg1 hg0
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 hW123
  have hsurj0 := surj_face0_bg hG hg0
  let S02 : Finset (Fin 5) := {0, 2}
  let U3 : Finset (Fin 15) := {10, 13, 14}
  have hSURJ : ∀ i ∈ S02, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi
    fin_cases i
    · exact hsurj0
    · exfalso; revert hi; decide
    · exact hsurj2
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
  have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ U3, w (v4Low r) = 0) → w ∈ kerImgClosure S02 Q (layB x₀ x₁ x₂ x₃) := by
    intro hcov
    refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S02 hSURJ ⟨U3.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
    · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
    · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
      have hr0 : r = 0 := v4Low_injective heq
      subst hr0; revert hr; decide
    · intro u hu i hi j hj
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      revert r hr i hi j hj; decide
    · intro w hw_top hw_U
      exact hcov w hw_top fun r hr ↦ hw_U (v4Low r) (Finset.mem_image_of_mem v4Low hr)
  have hsame_row : ∀ r ∈ U3, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 2 r col = tauMat (fun _ ↦ cagVec c a g) 0 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U3, ∀ col' : Fin 26,
        tauEntryCodeBG 2 r' col' = tauEntryCodeBG 0 r' col' := by decide
    rw [tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_t01 hG (by decide : (0 : Fin 5) ∈ S02)
      (by decide : (2 : Fin 5) ∈ S02) hsurj0 hsurj2 U3 hsame_row hnot_sub
  let m10 : K := M 10; let m13 : K := M 13; let m14 : K := M 14
  have unpack2 (col : Fin 26) (s2 s0 : List (Fin 15 × Option (Fin 15)))
      (c10 c13 c14 : Option (Option (Fin 15)))
      (h2 : colSpecBG 2 col = s2) (h0 : colSpecBG 0 col = s0)
      (h10 : tauEntryCodeBG 0 10 col = c10)
      (h13 : tauEntryCodeBG 0 13 col = c13)
      (h14 : tauEntryCodeBG 0 14 col = c14) :
      evalColBG U (cagVec c a g) s2 =
        lam * evalColBG U (cagVec c a g) s0 +
          (m10 * evalCodeBG (cagVec c a g) c10 +
           m13 * evalCodeBG (cagVec c a g) c13 +
           m14 * evalCodeBG (cagVec c a g) c14) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 0 r col =
        m10 * tauMat (fun _ ↦ cagVec c a g) 0 10 col +
        m13 * tauMat (fun _ ↦ cagVec c a g) 0 13 col +
        m14 * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
      simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (10 : Fin 15) ≠ 13 by decide, show (10 : Fin 15) ≠ 14 by decide,
        show (13 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m10, m13, m14]
      ring
    rw [hsumU, sum_col_eq_evalColBG U (cagVec c a g) 2 col s2 h2,
      sum_col_eq_evalColBG U (cagVec c a g) 0 col s0 h0,
      tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, tauMat_const_eq_codeBG,
      h10, h13, h14] at h
    exact h
  let m13' : K := m13 + (lam - 1) * U 13
  let m14' : K := m14 + (lam - 1) * U 14
  have eq17 : 0 = lam * U 9 := by
    have h := unpack2 17 [(14, some 13)] [(9, none), (12, some 14), (14, some 13)]
      none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg2, hg3, mul_zero, add_zero] at h; linear_combination h
  have eq18 : 0 = lam * U 8 := by
    have h := unpack2 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)]
      none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg2, mul_zero, add_zero] at h; linear_combination h
  have eq19 : U 9 = lam * U 7 + m14' * (μ * g 0) := by
    have h := unpack2 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
      none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg1_eq, hg3, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq20 : U 8 = lam * U 6 + m13' * (μ * g 0) := by
    have h := unpack2 20 [(8, none), (12, some 13), (13, some 12)] [(6, none), (11, some 13), (13, some 12)]
      none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg1_eq, hg2, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq22 : U 7 = m14' * g 0 := by
    have h := unpack2 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)]
      none none (some (some 11)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq23 : U 6 = m13' * g 0 := by
    have h := unpack2 23 [(6, none), (11, some 13), (13, some 11)] [(13, some 11)]
      none (some (some 11)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg2, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq24 : U 11 * (μ * g 0) = lam * (U 12 * g 0) := by
    have h := unpack2 24 [(11, some 12)] [(12, some 11)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg1_eq, mul_zero, add_zero] at h; linear_combination h
  have eq25 : U 5 + U 11 * g 0 + U 12 * g 0 = lam * (U 11 * g 0) := by
    have h := unpack2 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
  have eq21 : U 12 * (μ * g 0) = lam * (U 5 + (U 11 + U 12) * (μ * g 0)) := by
    have h := unpack2 21 [(12, some 12)] [(5, none), (11, some 12), (12, some 12)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg1_eq, mul_zero, add_zero] at h; linear_combination h
  have eq2 : U 11 * c 0 = lam * (U 12 * c 1) + (m13' + m14') * c 1 := by
    have h := unpack2 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)]
      none (some (some 2)) (some (some 2)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13', m14']; linear_combination h
  have eq3 : U 0 + (U 11 + U 12) * c 1 = lam * (U 11 * c 1) + (m13' + m14') * c 2 := by
    have h := unpack2 3 [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)]
      [(11, some 2), (13, some 3), (14, some 3)] none (some (some 3)) (some (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13', m14']; linear_combination h
  have eq1 : U 12 * c 0 = lam * (U 0 + (U 11 + U 12) * c 0) + (m13' + m14') * c 0 := by
    have h := unpack2 1 [(12, some 1), (13, some 1), (14, some 1)]
      [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] none (some (some 1)) (some (some 1))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13', m14']; linear_combination h
  have eq4 : (U 11 + U 12) * c 2 = lam * ((U 11 + U 12) * c 2) + m14' * c 3 := by
    have h := unpack2 4 [(11, some 3), (12, some 3), (14, some 4)] [(11, some 3), (12, some 3), (14, some 4)]
      none none (some (some 4)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq5 : (U 11 + U 12) * c 3 = lam * ((U 11 + U 12) * c 3) + m13' * c 3 := by
    have h := unpack2 5 [(11, some 4), (12, some 4), (13, some 4)] [(11, some 4), (12, some 4), (13, some 4)]
      none (some (some 4)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq6 : 0 = lam * (U 1 + U 12 * a 5) + (m13' + m14') * a 5 := by
    have h := unpack2 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)]
      none (some (some 10)) (some (some 10)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13', m14']; linear_combination h
  have eq7 : U 1 + U 12 * a 5 = lam * (U 2 + U 11 * a 5) + (m13' + m14') * a 4 := by
    have h := unpack2 7 [(1, none), (12, some 10), (13, some 9), (14, some 9)]
      [(2, none), (11, some 10), (13, some 9), (14, some 9)] none (some (some 9)) (some (some 9))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13', m14']; linear_combination h
  have eq8 : U 12 * a 4 = lam * (U 3 + (U 11 + U 12) * a 4) + m14' * a 3 := by
    have h := unpack2 8 [(12, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)]
      none none (some (some 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq9 : U 12 * a 3 = lam * (U 4 + (U 11 + U 12) * a 3) + m13' * a 3 := by
    have h := unpack2 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)]
      none (some (some 8)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq10 : U 2 + U 11 * a 5 = (m13' + m14') * a 2 := by
    have h := unpack2 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)] [(13, some 7), (14, some 7)]
      none (some (some 7)) (some (some 7)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13', m14']; linear_combination h
  have eq11 : U 11 * a 4 = lam * (U 12 * a 2) + m14' * a 1 := by
    have h := unpack2 11 [(11, some 9), (14, some 6)] [(12, some 7), (14, some 6)]
      none none (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq12 : U 11 * a 3 = lam * (U 12 * a 1) + m13' * a 1 := by
    have h := unpack2 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)]
      none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq13 : U 3 + (U 11 + U 12) * a 2 = lam * (U 11 * a 2) + m14' * a 0 := by
    have h := unpack2 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)]
      none none (some (some 5)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq14 : U 4 + (U 11 + U 12) * a 1 = lam * (U 11 * a 1) + m13' * a 0 := by
    have h := unpack2 14 [(4, none), (11, some 6), (12, some 6), (13, some 5)] [(11, some 6), (13, some 5)]
      none (some (some 5)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have hU9 : U 9 = 0 := (mul_eq_zero.mp eq17.symm).resolve_left hlam0
  have hU8 : U 8 = 0 := (mul_eq_zero.mp eq18.symm).resolve_left hlam0
  have hU11_12 : U 11 * μ = lam * U 12 := mul_right_cancel₀ hg0 (by linear_combination eq24)
  have hU5_eq : U 5 = ((lam - 1) * U 11 - U 12) * g 0 := by linear_combination eq25
  have hchar_U12 : (lam - 1) * (lam ^ 2 + lam * μ + μ ^ 2) * U 12 = 0 := by
    rw [hU5_eq] at eq21
    have h : g 0 * ((lam - 1) * (lam ^ 2 + lam * μ + μ ^ 2) * U 12) = 0 := by
      linear_combination -μ * eq21 - lam * g 0 * (lam - 1 + μ) * hU11_12
    exact (mul_eq_zero.mp h).resolve_left hg0
  have hm14_fac : (lam + μ) * m14' = 0 := by
    rw [hU9, eq22] at eq19
    have h : g 0 * ((lam + μ) * m14') = 0 := by linear_combination -eq19
    exact (mul_eq_zero.mp h).resolve_left hg0
  have hm13_fac : (lam + μ) * m13' = 0 := by
    rw [hU8, eq23] at eq20
    have h : g 0 * ((lam + μ) * m13') = 0 := by linear_combination -eq20
    exact (mul_eq_zero.mp h).resolve_left hg0
  have hnot_all0 : ¬ (U 12 = 0 ∧ m13' = 0 ∧ m14' = 0) := by
    rintro ⟨h12, hm13, hm14⟩
    have h11 : U 11 = 0 := (mul_eq_zero.mp (by rw [h12, mul_zero] at hU11_12; exact hU11_12)).resolve_right hμ0
    have h5 : U 5 = 0 := by rw [h11, h12] at hU5_eq; linear_combination hU5_eq
    have h6 : U 6 = 0 := by rw [hm13, zero_mul] at eq23; exact eq23
    have h7 : U 7 = 0 := by rw [hm14, zero_mul] at eq22; exact eq22
    have h0 : U 0 = 0 := by rw [h11, h12, hm13, hm14] at eq3; linear_combination eq3
    have h2 : U 2 = 0 := by rw [h11, hm13, hm14] at eq10; linear_combination eq10
    have h1 : U 1 = 0 := by rw [h11, h12, h2, hm13, hm14] at eq7; linear_combination eq7
    have h3 : U 3 = 0 := by rw [h11, h12, hm14] at eq13; linear_combination eq13
    have h4 : U 4 = 0 := by rw [h11, h12, hm13] at eq14; linear_combination eq14
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  by_cases hlm : lam + μ = 0
  · -- **`lam = -μ`:**
    have hlam_eq : lam = -μ := eq_neg_of_add_eq_zero_left hlm
    by_cases hμm1 : μ + 1 = 0
    · -- **`μ = -1` (`g 0 + g 1 = 0`) and `lam = 1`:**
      have hμ_eq : μ = -1 := eq_neg_of_add_eq_zero_left hμm1
      have hg01 : g 0 + g 1 = 0 := by rw [hg1_eq, hμ_eq]; ring
      have hlam1 : lam = 1 := by rw [hlam_eq, hμ_eq]; ring
      have hU11_eq : U 11 = -U 12 := by
        rw [hμ_eq, hlam1] at hU11_12; linear_combination -hU11_12
      by_cases hm_nz : m13' ≠ 0 ∨ m14' ≠ 0
      · right; right
        have hc3 : c 3 = 0 := by
          rcases hm_nz with h13 | h14
          · rw [hlam1] at eq5
            exact (mul_eq_zero.mp (by linear_combination -eq5 : m13' * c 3 = 0)).resolve_left h13
          · rw [hlam1] at eq4
            exact (mul_eq_zero.mp (by linear_combination -eq4 : m14' * c 3 = 0)).resolve_left h14
        have ha013 : a 0 + a 1 + a 3 = 0 := by
          rcases hm_nz with h13 | h14
          · rw [hlam1, hU11_eq] at eq9 eq12 eq14
            have h : m13' * (a 0 + a 1 + a 3) = 0 := by linear_combination -eq9 - eq12 - eq14
            exact (mul_eq_zero.mp h).resolve_left h13
          · rw [hlam1, hU11_eq] at eq8 eq11 eq13
            have h : m14' * (a 0 + a 1 + a 3) = 0 := by linear_combination -eq8 - eq11 - eq13
            exact (mul_eq_zero.mp h).resolve_left h14
        refine ⟨hg01, hc3, ha013, U 12, m13', m14', hm_nz, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hlam1, hU11_eq] at eq2; linear_combination -eq2
        · rw [hlam1, hU11_eq] at eq1 eq2 eq3; linear_combination -eq1 - eq2 - eq3
        · rw [hlam1] at eq6; rw [hlam1, hU11_eq] at eq7; rw [hU11_eq] at eq10; linear_combination -eq6 - eq7 - eq10
        · rw [hlam1, hU11_eq] at eq11; linear_combination -eq11
        · rw [hlam1, hU11_eq] at eq12; linear_combination -eq12
      · push Not at hm_nz
        obtain ⟨hm13, hm14⟩ := hm_nz
        have hU12_ne : U 12 ≠ 0 := fun h12 ↦ hnot_all0 ⟨h12, hm13, hm14⟩
        right; left
        rw [hlam1, hU11_eq] at eq2 eq11 eq12
        rw [hm13, hm14] at eq2; rw [hm14] at eq11; rw [hm13] at eq12
        have hc01 : c 0 + c 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq2 : U 12 * (c 0 + c 1) = 0)).resolve_left hU12_ne
        have ha24 : a 2 + a 4 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq11 : U 12 * (a 2 + a 4) = 0)).resolve_left hU12_ne
        have ha13 : a 1 + a 3 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq12 : U 12 * (a 1 + a 3) = 0)).resolve_left hU12_ne
        refine ⟨by rw [hg1_eq, hμ_eq]; linear_combination g 0 * hc01,
          by rw [hg1_eq, hμ_eq]; linear_combination g 0 * ha24,
          by rw [hg1_eq, hμ_eq]; linear_combination g 0 * ha13⟩
    · -- **`μ + 1 ≠ 0` and `lam = -μ`:** exact generic Branch 1!
      left
      have hU12_0 : U 12 = 0 := by
        rw [hlam_eq] at hchar_U12
        have h : -((μ + 1) * μ ^ 2) * U 12 = 0 := by linear_combination hchar_U12
        exact (mul_eq_zero.mp h).resolve_left
          (neg_ne_zero.mpr (mul_ne_zero hμm1 (pow_ne_zero 2 hμ0)))
      have hU11_0 : U 11 = 0 :=
        (mul_eq_zero.mp (by rw [hU12_0, mul_zero] at hU11_12; exact hU11_12)).resolve_right hμ0
      have hm_nz : m13' ≠ 0 ∨ m14' ≠ 0 := by
        by_contra hall; push Not at hall; exact hnot_all0 ⟨hU12_0, hall.1, hall.2⟩
      have hc3 : c 3 = 0 := by
        rcases hm_nz with hm13 | hm14
        · rw [hU11_0, hU12_0] at eq5
          exact (mul_eq_zero.mp (by linear_combination -eq5 : m13' * c 3 = 0)).resolve_left hm13
        · rw [hU11_0, hU12_0] at eq4
          exact (mul_eq_zero.mp (by linear_combination -eq4 : m14' * c 3 = 0)).resolve_left hm14
      have ha1 : a 1 = 0 := by
        rcases hm_nz with hm13 | hm14
        · rw [hU11_0, hU12_0] at eq12
          exact (mul_eq_zero.mp (by linear_combination -eq12 : m13' * a 1 = 0)).resolve_left hm13
        · rw [hU11_0, hU12_0] at eq11
          exact (mul_eq_zero.mp (by linear_combination -eq11 : m14' * a 1 = 0)).resolve_left hm14
      have ha30 : a 3 - μ * a 0 = 0 := by
        rcases hm_nz with hm13 | hm14
        · rw [hU11_0, hU12_0, hlam_eq] at eq9 eq14
          have h : m13' * (a 3 - μ * a 0) = 0 := by linear_combination -eq9 + μ * eq14
          exact (mul_eq_zero.mp h).resolve_left hm13
        · rw [hU11_0, hU12_0, hlam_eq] at eq8 eq13
          have h : m14' * (a 3 - μ * a 0) = 0 := by linear_combination -eq8 + μ * eq13
          exact (mul_eq_zero.mp h).resolve_left hm14
      exact ⟨hc3, ha1, by rw [hg1_eq]; linear_combination g 0 * ha30⟩
  · -- **`lam + μ ≠ 0` (`m13' = m14' = 0` ⇒ exact generic Branch 2, for ALL `μ` including `μ = -1`!):**
    right; left
    have hm13 : m13' = 0 := (mul_eq_zero.mp hm13_fac).resolve_left hlm
    have hm14 : m14' = 0 := (mul_eq_zero.mp hm14_fac).resolve_left hlm
    have hU12_ne : U 12 ≠ 0 := fun h12 ↦ hnot_all0 ⟨h12, hm13, hm14⟩
    have hfac_ne : lam * U 12 ≠ 0 := mul_ne_zero hlam0 hU12_ne
    rw [hm13, hm14] at eq2; rw [hm14] at eq11; rw [hm13] at eq12
    have hc01 : c 0 - μ * c 1 = 0 := by
      have h : (lam * U 12) * (c 0 - μ * c 1) = 0 := by linear_combination μ * eq2 - c 0 * hU11_12
      exact (mul_eq_zero.mp h).resolve_left hfac_ne
    have ha42 : a 4 - μ * a 2 = 0 := by
      have h : (lam * U 12) * (a 4 - μ * a 2) = 0 := by linear_combination μ * eq11 - a 4 * hU11_12
      exact (mul_eq_zero.mp h).resolve_left hfac_ne
    have ha31 : a 3 - μ * a 1 = 0 := by
      have h : (lam * U 12) * (a 3 - μ * a 1) = 0 := by linear_combination μ * eq12 - a 3 * hU11_12
      exact (mul_eq_zero.mp h).resolve_left hfac_ne
    exact ⟨by rw [hg1_eq]; linear_combination g 0 * hc01,
      by rw [hg1_eq]; linear_combination g 0 * ha42,
      by rw [hg1_eq]; linear_combination g 0 * ha31⟩

/-- **Unconditional Master Theorem for `{0, 1}` (ZERO `two01BadG`!):**
for ALL `g 0 ≠ 0, g 1 ≠ 0` (`g 2 = g 3 = 0`), `S2ZClosureBlockedPerturbed Q` forces
`two01Face4NonSurj c a` AND the exact Face-2 dichotomy with zero `BadG` exceptions. -/
theorem two01_unconditional_of_s2ZClosureBlockedPerturbed [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    two01Face4NonSurj c a ∧
      ((a 1 = 0 ∧ a 3 = 0 ∧ c 3 = 0) ∨
       (c 3 = 0 ∧ a 1 = 0 ∧ a 3 * g 0 = a 0 * g 1) ∨
       (c 0 * g 0 = c 1 * g 1 ∧ a 4 * g 0 = a 2 * g 1 ∧ a 3 * g 0 = a 1 * g 1) ∨
       (g 0 + g 1 = 0 ∧ c 3 = 0 ∧ a 0 + a 1 + a 3 = 0 ∧
         ∃ u t₁ t₂ : K, (t₁ ≠ 0 ∨ t₂ ≠ 0) ∧
           u * (c 0 + c 1) + (t₁ + t₂) * c 1 = 0 ∧
           (t₁ + t₂) * (c 0 + c 1 + c 2) = 0 ∧
           (t₁ + t₂) * (a 2 + a 4 + a 5) = 0 ∧
           u * (a 2 + a 4) + t₂ * a 1 = 0 ∧
           u * (a 1 + a 3) + t₁ * a 1 = 0)) := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 hW123
  have hkill4 (cols : Fin 4 → Fin 15)
      (hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols).det ≠ 0) : False :=
    false_of_surj_face4_two01_uncond hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG cols hdet)
  have hF4 : two01Face4NonSurj c a := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · by_contra hne; refine hkill4 ![1, 5, 6, 7] ?_
      have htab : ∀ q k, surjCode4BG 4 ![1, 5, 6, 7] q k =
          ![![none, some 7, some 9, some 10], ![some 1, some 7, none, none],
            ![some 1, none, some 7, none], ![some 1, none, none, some 7]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![1, 5, 6, 7]).det =
          -(a 2 ^ 2 * c 0 * (a 2 + a 4 + a 5)) := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact neg_ne_zero.mpr hne
    · by_contra hne; refine hkill4 ![1, 3, 6, 8] ?_
      have htab : ∀ q k, surjCode4BG 4 ![1, 3, 6, 8] q k =
          ![![none, some 2, some 9, none], ![some 1, some 2, none, some 9],
            ![some 1, none, some 7, some 9], ![some 1, some 3, none, none]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![1, 3, 6, 8]).det =
          a 4 * c 0 * c 1 * (a 2 + a 4) := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact hne
    · by_contra hne; refine hkill4 ![1, 2, 8, 9] ?_
      have htab : ∀ q k, surjCode4BG 4 ![1, 2, 8, 9] q k =
          ![![none, some 1, none, none], ![some 1, none, some 9, some 10],
            ![some 1, some 2, some 9, none], ![some 1, some 2, none, some 9]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![1, 2, 8, 9]).det =
          a 4 * a 5 * c 0 ^ 2 := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact hne
    · by_contra hne; refine hkill4 ![1, 2, 3, 10] ?_
      have htab : ∀ q k, surjCode4BG 4 ![1, 2, 3, 10] q k =
          ![![none, some 1, some 2, none], ![some 1, none, some 2, none],
            ![some 1, some 2, none, some 10], ![some 1, some 2, some 3, some 10]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![1, 2, 3, 10]).det =
          a 5 * c 0 ^ 2 * c 2 := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact hne
    · by_contra hne; refine hkill4 ![2, 4, 8, 9] ?_
      have htab : ∀ q k, surjCode4BG 4 ![2, 4, 8, 9] q k =
          ![![some 1, some 3, none, none], ![none, some 3, some 9, some 10],
            ![some 2, some 3, some 9, none], ![some 2, none, none, some 9]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![2, 4, 8, 9]).det =
          a 4 * c 1 * c 2 * (a 4 + a 5) := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact hne
    · by_contra hne; refine hkill4 ![4, 7, 9, 10] ?_
      have htab : ∀ q k, surjCode4BG 4 ![4, 7, 9, 10] q k =
          ![![some 3, some 10, none, none], ![some 3, none, some 10, none],
            ![some 3, none, none, some 10], ![none, some 7, some 9, some 10]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![4, 7, 9, 10]).det =
          a 5 ^ 2 * c 2 * (a 2 + a 4 + a 5) := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact hne
    · by_contra hne; refine hkill4 ![3, 4, 7, 10] ?_
      have htab : ∀ q k, surjCode4BG 4 ![3, 4, 7, 10] q k =
          ![![some 2, some 3, some 10, none], ![some 2, some 3, none, none],
            ![none, some 3, none, some 10], ![some 3, none, some 7, some 10]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![3, 4, 7, 10]).det =
          a 5 ^ 2 * c 2 * (c 1 + c 2) := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact hne
    · by_contra hne; refine hkill4 ![5, 6, 7, 8] ?_
      have htab : ∀ q k, surjCode4BG 4 ![5, 6, 7, 8] q k =
          ![![some 7, some 9, some 10, none], ![some 7, none, none, some 9],
            ![none, some 7, none, some 9], ![none, none, some 7, none]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![5, 6, 7, 8]).det =
          a 2 ^ 2 * a 4 * (a 2 + a 4) := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact hne
    · by_contra hne; refine hkill4 ![5, 6, 7, 9] ?_
      have htab : ∀ q k, surjCode4BG 4 ![5, 6, 7, 9] q k =
          ![![some 7, some 9, some 10, none], ![some 7, none, none, some 10],
            ![none, some 7, none, none], ![none, none, some 7, some 9]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![5, 6, 7, 9]).det =
          a 2 ^ 2 * a 5 * (a 2 + a 4) := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact hne
    · by_contra hne; refine hkill4 ![6, 8, 9, 10] ?_
      have htab : ∀ q k, surjCode4BG 4 ![6, 8, 9, 10] q k =
          ![![some 9, none, none, none], ![none, some 9, some 10, none],
            ![some 7, some 9, none, some 10], ![none, none, some 9, some 10]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![6, 8, 9, 10]).det =
          -(a 4 ^ 2 * a 5 * (a 4 + a 5)) := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact neg_ne_zero.mpr hne
  refine ⟨hF4, ?_⟩
  by_cases ha1 : a 1 ≠ 0
  · right
    refine two01_on_face2_locus_uncond hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG ![6, 7, 11, 12] ?_)
    have htab : ∀ q k, surjCode4BG 2 ![6, 7, 11, 12] q k =
        ![![some 8, some 9, some 12, none], ![none, none, none, some 12],
          ![some 6, none, none, none], ![none, some 6, none, none]] q k := by decide
    have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![6, 7, 11, 12]).det = a 1 ^ 2 * g 1 ^ 2 := by
      rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
    rw [hd]; exact mul_ne_zero (pow_ne_zero 2 ha1) (pow_ne_zero 2 hg1)
  · by_cases ha3 : a 3 ≠ 0
    · right
      refine two01_on_face2_locus_uncond hP hα hN hg0 hg1 hg2 hg3 hW123
        (surj_of_surjBlock4_det_ne_zero hG ![6, 8, 9, 12] ?_)
      have htab : ∀ q k, surjCode4BG 2 ![6, 8, 9, 12] q k =
          ![![some 8, none, none, none], ![none, some 8, some 9, some 12],
            ![some 6, some 8, none, none], ![none, none, some 8, none]] q k := by decide
      have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![6, 8, 9, 12]).det = a 3 ^ 3 * g 1 := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
      rw [hd]; exact mul_ne_zero (pow_ne_zero 3 ha3) hg1
    · by_cases hc3 : c 3 ≠ 0
      · right
        refine two01_on_face2_locus_uncond hP hα hN hg0 hg1 hg2 hg3 hW123
          (surj_of_surjBlock4_det_ne_zero hG ![3, 4, 11, 12] ?_)
        have htab : ∀ q k, surjCode4BG 2 ![3, 4, 11, 12] q k =
            ![![some 3, some 4, some 12, none], ![some 3, some 4, none, some 12],
              ![none, some 4, none, none], ![some 4, none, none, none]] q k := by decide
        have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![3, 4, 11, 12]).det = -(c 3 ^ 2 * g 1 ^ 2) := by
          rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
            -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
        rw [hd]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hc3) (pow_ne_zero 2 hg1))
      · push Not at ha1 ha3 hc3
        exact Or.inl ⟨ha1, ha3, hc3⟩

/-! ### Section 3: Unconditional `{1, 2}` Closure (Zero `two12BadG`) -/

private theorem surj_face0_a2c3_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hc2 : c 2 = 0) (ha2 : a 2 ≠ 0) (hc3 : c 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![3, 4, 10, 9] ?_
  have htab : ∀ q k, surjCode4BG 0 ![3, 4, 10, 9] q k =
      ![![some 3, some 4, none, none], ![some 3, some 4, none, some 7],
        ![none, some 4, some 7, none], ![some 4, none, some 7, some 6]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![3, 4, 10, 9]).det = a 2 ^ 2 * c 3 ^ 2 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, hc2, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 ha2) (pow_ne_zero 2 hc3)

private theorem surj_face0_a0a1_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (ha2 : a 2 = 0) (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0) (ha01 : a 0 + a 1 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![9, 8, 6, 5] ?_
  have htab : ∀ q k, surjCode4BG 0 ![9, 8, 6, 5] q k =
      ![![none, none, some 6, some 5], ![some 7, some 6, none, some 5],
        ![none, some 6, some 5, none], ![some 6, none, none, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![9, 8, 6, 5]).det =
      -(a 0 * a 1 ^ 2 * (a 0 + a 1)) := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, ha2, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero 2 ha1)) ha01)

private theorem surj_face4_a2c0_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hc1 : c 1 = 0) (ha2 : a 2 ≠ 0) (hc0 : c 0 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![1, 2, 7, 6] ?_
  have htab : ∀ q k, surjCode4BG 4 ![1, 2, 7, 6] q k =
      ![![none, some 1, some 10, some 9], ![some 1, none, none, none],
        ![some 1, some 2, none, some 7], ![some 1, some 2, some 7, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![1, 2, 7, 6]).det = a 2 ^ 2 * c 0 ^ 2 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, hc1, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 ha2) (pow_ne_zero 2 hc0)

private theorem surj_face4_a4a5_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (ha2 : a 2 = 0) (ha4 : a 4 ≠ 0) (ha5 : a 5 ≠ 0) (ha45 : a 4 + a 5 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![10, 9, 8, 6] ?_
  have htab : ∀ q k, surjCode4BG 4 ![10, 9, 8, 6] q k =
      ![![none, none, none, some 9], ![none, some 10, some 9, none],
        ![some 10, none, some 9, some 7], ![some 10, some 9, none, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![10, 9, 8, 6]).det =
      -(a 4 ^ 2 * a 5 * (a 4 + a 5)) := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, ha2, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha4) ha5) ha45)

set_option maxHeartbeats 600000 in
/-- Helper on `{1, 2}` at `g 1 + g 2 = 0`: `S = {0, 2}` kills `(a 2 ≠ 0, c 3 ≠ 0, a 0 = a 1 = 0)`
and forces `c 3 = 0 ∧ a 0 + a 1 + a 3 = 0` when `(a 2 = 0, a 0 ≠ 0, a 1 ≠ 0, a 0 + a 1 ≠ 0)`. -/
private theorem s02_t12_badG [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 = 0)
    (hg12 : g 1 + g 2 = 0)
    (hc2 : c 2 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hsurj0 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 0 v = w v) :
    (c 3 = 0 ∧ a 0 + a 1 + a 3 = 0) ∨ (a 1 = 0 ∧ a 2 = 0) := by
  let S02 : Finset (Fin 5) := {0, 2}
  let U3 : Finset (Fin 15) := {10, 13, 14}
  have hsurj2 := surj_face2_g12_bg hG hg1 hg2
  have hSURJ : ∀ i ∈ S02, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exact hsurj0
    · exfalso; revert hi; decide
    · exact hsurj2
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
  have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ U3, w (v4Low r) = 0) → w ∈ kerImgClosure S02 Q (layB x₀ x₁ x₂ x₃) := by
    intro hcov
    refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S02 hSURJ ⟨U3.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
    · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
    · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
      have hr0 : r = 0 := v4Low_injective heq
      subst hr0; revert hr; decide
    · intro u hu i hi j hj
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      revert r hr i hi j hj; decide
    · intro w hw_top hw_U
      exact hcov w hw_top fun r hr ↦ hw_U (v4Low r) (Finset.mem_image_of_mem v4Low hr)
  have hsame_row : ∀ r ∈ U3, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 2 r col = tauMat (fun _ ↦ cagVec c a g) 0 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U3, ∀ col' : Fin 26,
        tauEntryCodeBG 2 r' col' = tauEntryCodeBG 0 r' col' := by decide
    rw [tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_t01 hG (by decide : (0 : Fin 5) ∈ S02)
      (by decide : (2 : Fin 5) ∈ S02) hsurj0 hsurj2 U3 hsame_row hnot_sub
  let m10 : K := M 10; let m13 : K := M 13; let m14 : K := M 14
  let m13' : K := m13 + (lam - 1) * U 13
  let m14' : K := m14 + (lam - 1) * U 14
  have unpack (col : Fin 26) (s2 s0 : List (Fin 15 × Option (Fin 15)))
      (c10 c13 c14 : Option (Option (Fin 15)))
      (h2 : colSpecBG 2 col = s2) (h0 : colSpecBG 0 col = s0)
      (h10 : tauEntryCodeBG 0 10 col = c10)
      (h13 : tauEntryCodeBG 0 13 col = c13)
      (h14 : tauEntryCodeBG 0 14 col = c14) :
      evalColBG U (cagVec c a g) s2 =
        lam * evalColBG U (cagVec c a g) s0 +
          (m10 * evalCodeBG (cagVec c a g) c10 +
           m13 * evalCodeBG (cagVec c a g) c13 +
           m14 * evalCodeBG (cagVec c a g) c14) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 0 r col =
        m10 * tauMat (fun _ ↦ cagVec c a g) 0 10 col +
        m13 * tauMat (fun _ ↦ cagVec c a g) 0 13 col +
        m14 * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
      simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (10 : Fin 15) ≠ 13 by decide, show (10 : Fin 15) ≠ 14 by decide,
        show (13 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m10, m13, m14]
      ring
    rw [hsumU, sum_col_eq_evalColBG U (cagVec c a g) 2 col s2 h2,
      sum_col_eq_evalColBG U (cagVec c a g) 0 col s0 h0,
      tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, tauMat_const_eq_codeBG,
      h10, h13, h14] at h
    exact h
  have eq3 : U 0 + (U 11 + U 12) * c 1 = lam * (U 11 * c 1) := by
    have h := unpack 3 [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)]
      [(11, some 2), (13, some 3), (14, some 3)] none (some (some 3)) (some (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hc2, mul_zero, add_zero] at h; linear_combination h
  have eq4 : 0 = m14' * c 3 := by
    have h := unpack 4 [(11, some 3), (12, some 3), (14, some 4)]
      [(11, some 3), (12, some 3), (14, some 4)] none none (some (some 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hc2, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq5 : (U 11 + U 12) * c 3 = lam * ((U 11 + U 12) * c 3) + m13' * c 3 := by
    have h := unpack 5 [(11, some 4), (12, some 4), (13, some 4)]
      [(11, some 4), (12, some 4), (13, some 4)] none (some (some 4)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq6 : 0 = lam * U 1 := by
    have h := unpack 6 [(13, some 10), (14, some 10)]
      [(1, none), (12, some 10), (13, some 10), (14, some 10)] none (some (some 10)) (some (some 10))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, ha5, mul_zero, add_zero] at h; linear_combination h
  have hU1 : U 1 = 0 := (mul_eq_zero.mp eq6.symm).resolve_left hlam0
  have eq7 : 0 = lam * U 2 := by
    have h := unpack 7 [(1, none), (12, some 10), (13, some 9), (14, some 9)]
      [(2, none), (11, some 10), (13, some 9), (14, some 9)] none (some (some 9)) (some (some 9))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, ha4, ha5, hU1, mul_zero, add_zero] at h; linear_combination h
  have hU2 : U 2 = 0 := (mul_eq_zero.mp eq7.symm).resolve_left hlam0
  have eq8 : 0 = lam * U 3 + m14' * a 3 := by
    have h := unpack 8 [(12, some 9), (14, some 8)]
      [(3, none), (11, some 9), (12, some 9), (14, some 8)] none none (some (some 8))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, ha4, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq9 : U 12 * a 3 = lam * (U 4 + (U 11 + U 12) * a 3) + m13' * a 3 := by
    have h := unpack 9 [(12, some 8), (13, some 8)]
      [(4, none), (11, some 8), (12, some 8), (13, some 8)] none (some (some 8)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq11 : 0 = lam * (U 12 * a 2) + m14' * a 1 := by
    have h := unpack 11 [(11, some 9), (14, some 6)] [(12, some 7), (14, some 6)]
      none none (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, ha4, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq12 : U 11 * a 3 = lam * (U 12 * a 1) + m13' * a 1 := by
    have h := unpack 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)]
      none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq13 : U 3 + (U 11 + U 12) * a 2 = lam * (U 11 * a 2) + m14' * a 0 := by
    have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)]
      none none (some (some 5)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq14 : U 4 + (U 11 + U 12) * a 1 = lam * (U 11 * a 1) + m13' * a 0 := by
    have h := unpack 14 [(4, none), (11, some 6), (12, some 6), (13, some 5)] [(11, some 6), (13, some 5)]
      none (some (some 5)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq17 : 0 = lam * U 9 + m14' * g 2 := by
    have h := unpack 17 [(14, some 13)] [(9, none), (12, some 14), (14, some 13)]
      none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq18 : 0 = lam * (U 8 + U 12 * g 2) + m13' * g 2 := by
    have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)]
      none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq19 : U 9 = lam * U 7 + m14' * g 1 := by
    have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
      none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq20 : U 8 + U 12 * g 2 = lam * (U 6 + U 11 * g 2) + m13' * g 1 := by
    have h := unpack 20 [(8, none), (12, some 13), (13, some 12)] [(6, none), (11, some 13), (13, some 12)]
      none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq21 : U 12 * g 1 = lam * (U 5 + (U 11 + U 12) * g 1) := by
    have h := unpack 21 [(12, some 12)] [(5, none), (11, some 12), (12, some 12)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
  have eq22 : U 7 = 0 := by
    have h := unpack 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)]
      none none (some (some 11)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg0, hg3, mul_zero, add_zero] at h; linear_combination h
  have eq23 : U 6 + U 11 * g 2 = 0 := by
    have h := unpack 23 [(6, none), (11, some 13), (13, some 11)] [(13, some 11)]
      none (some (some 11)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg0, mul_zero, add_zero] at h; linear_combination h
  have eq24 : U 11 * g 1 = 0 := by
    have h := unpack 24 [(11, some 12)] [(12, some 11)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg0, mul_zero, add_zero] at h; linear_combination h
  have eq25 : U 5 = 0 := by
    have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg0, mul_zero, add_zero] at h; linear_combination h
  have hU11 : U 11 = 0 := (mul_eq_zero.mp eq24).resolve_right hg1
  have hU6 : U 6 = 0 := by rw [hU11, zero_mul, add_zero] at eq23; exact eq23
  have hnot_all0 : ¬ (U 12 = 0 ∧ m13' = 0 ∧ m14' = 0) := by
    rintro ⟨h12, hm13, hm14⟩
    have h9 : U 9 = 0 := by rw [eq22, hm14] at eq19; linear_combination eq19
    have h8 : U 8 = 0 := by rw [h12, hU6, hU11, hm13] at eq20; linear_combination eq20
    have h0 : U 0 = 0 := by rw [hU11, h12] at eq3; linear_combination eq3
    have h3 : U 3 = 0 := by rw [hU11, h12, hm14] at eq13; linear_combination eq13
    have h4 : U 4 = 0 := by rw [hU11, h12, hm13] at eq14; linear_combination eq14
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hlam1 : lam = 1 := by
    by_contra hne1
    have h1l : lam - 1 ≠ 0 := sub_ne_zero.mpr hne1
    have h12 : U 12 = 0 := by
      rw [eq25, hU11] at eq21
      have h : U 12 * g 1 * (1 - lam) = 0 := by linear_combination eq21
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
        (sub_ne_zero.mpr (Ne.symm hne1)))).resolve_right hg1
    have hm14 : m14' = 0 := by
      rw [eq22] at eq19
      have h : g 1 * (lam - 1) * m14' = 0 := by linear_combination -eq17 - lam * eq19 - m14' * hg12
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg1 h1l)
    have hm13 : m13' = 0 := by
      rw [hU6, hU11] at eq20
      have h : g 1 * (lam - 1) * m13' = 0 := by linear_combination -eq18 - lam * eq20 - m13' * hg12
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg1 h1l)
    exact hnot_all0 ⟨h12, hm13, hm14⟩
  subst hlam1
  by_cases hm_nz : m13' ≠ 0 ∨ m14' ≠ 0
  · left
    have hc3 : c 3 = 0 := by
      rcases hm_nz with hm13 | hm14
      · exact (mul_eq_zero.mp (by linear_combination -eq5 : m13' * c 3 = 0)).resolve_left hm13
      · exact (mul_eq_zero.mp eq4.symm).resolve_left hm14
    have ha013 : a 0 + a 1 + a 3 = 0 := by
      rcases hm_nz with hm13 | hm14
      · rw [hU11] at eq9 eq12 eq14
        have h : m13' * (a 0 + a 1 + a 3) = 0 := by linear_combination -eq9 - eq12 - eq14
        exact (mul_eq_zero.mp h).resolve_left hm13
      · rw [hU11] at eq13
        have h : m14' * (a 0 + a 1 + a 3) = 0 := by linear_combination -eq8 - eq11 - eq13
        exact (mul_eq_zero.mp h).resolve_left hm14
    exact ⟨hc3, ha013⟩
  · push Not at hm_nz
    obtain ⟨hm13, hm14⟩ := hm_nz
    have hU12_ne : U 12 ≠ 0 := fun h12 ↦ hnot_all0 ⟨h12, hm13, hm14⟩
    right
    rw [hU11, hm13] at eq12
    rw [hm14] at eq11
    exact ⟨(mul_eq_zero.mp (by linear_combination -eq12 : U 12 * a 1 = 0)).resolve_left hU12_ne,
      (mul_eq_zero.mp (by linear_combination -eq11 : U 12 * a 2 = 0)).resolve_left hU12_ne⟩

set_option maxHeartbeats 600000 in
/-- Mirror helper on `{1, 2}` at `g 1 + g 2 = 0`: `S = {2, 4}` kills `(a 2 ≠ 0, c 0 ≠ 0, a 4 = a 5 = 0)`
and forces `c 0 = 0 ∧ a 3 + a 4 + a 5 = 0` when `(a 2 = 0, a 4 ≠ 0, a 5 ≠ 0, a 4 + a 5 ≠ 0)`. -/
private theorem s24_t12_badG [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 = 0)
    (hg12 : g 1 + g 2 = 0)
    (hc1 : c 1 = 0) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hsurj4 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 4 v = w v) :
    (c 0 = 0 ∧ a 3 + a 4 + a 5 = 0) ∨ (a 2 = 0 ∧ a 4 = 0) := by
  let S24 : Finset (Fin 5) := {2, 4}
  let U3 : Finset (Fin 15) := {5, 11, 12}
  have hsurj2 := surj_face2_g12_bg hG hg1 hg2
  have hSURJ : ∀ i ∈ S24, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exact hsurj2
    · exfalso; revert hi; decide
    · exact hsurj4
  have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ U3, w (v4Low r) = 0) → w ∈ kerImgClosure S24 Q (layB x₀ x₁ x₂ x₃) := by
    intro hcov
    refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S24 hSURJ ⟨U3.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
    · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
    · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
      have hr0 : r = 0 := v4Low_injective heq
      subst hr0; revert hr; decide
    · intro u hu i hi j hj
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      revert r hr i hi j hj; decide
    · intro w hw_top hw_U
      exact hcov w hw_top fun r hr ↦ hw_U (v4Low r) (Finset.mem_image_of_mem v4Low hr)
  have hsame_row : ∀ r ∈ U3, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 4 r col = tauMat (fun _ ↦ cagVec c a g) 2 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U3, ∀ col' : Fin 26,
        tauEntryCodeBG 4 r' col' = tauEntryCodeBG 2 r' col' := by decide
    rw [tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_t01 hG (by decide : (2 : Fin 5) ∈ S24)
      (by decide : (4 : Fin 5) ∈ S24) hsurj2 hsurj4 U3 hsame_row hnot_sub
  let m5 : K := M 5; let m11 : K := M 11; let m12 : K := M 12
  let m11' : K := m11 + (lam - 1) * U 11
  let m12' : K := m12 + (lam - 1) * U 12
  have unpack (col : Fin 26) (s4 s2 : List (Fin 15 × Option (Fin 15)))
      (c5 c11 c12 : Option (Option (Fin 15)))
      (h4 : colSpecBG 4 col = s4) (h2 : colSpecBG 2 col = s2)
      (h5 : tauEntryCodeBG 2 5 col = c5)
      (h11 : tauEntryCodeBG 2 11 col = c11)
      (h12 : tauEntryCodeBG 2 12 col = c12) :
      evalColBG U (cagVec c a g) s4 =
        lam * evalColBG U (cagVec c a g) s2 +
          (m5 * evalCodeBG (cagVec c a g) c5 +
           m11 * evalCodeBG (cagVec c a g) c11 +
           m12 * evalCodeBG (cagVec c a g) c12) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 2 r col =
        m5 * tauMat (fun _ ↦ cagVec c a g) 2 5 col +
        m11 * tauMat (fun _ ↦ cagVec c a g) 2 11 col +
        m12 * tauMat (fun _ ↦ cagVec c a g) 2 12 col := by
      simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (5 : Fin 15) ≠ 11 by decide, show (5 : Fin 15) ≠ 12 by decide,
        show (11 : Fin 15) ≠ 12 by decide, or_self, not_false_eq_true, m5, m11, m12]
      ring
    rw [hsumU, sum_col_eq_evalColBG U (cagVec c a g) 4 col s4 h4,
      sum_col_eq_evalColBG U (cagVec c a g) 2 col s2 h2,
      tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, tauMat_const_eq_codeBG,
      h5, h11, h12] at h
    exact h
  have eq1 : U 13 * c 0 + U 14 * c 0 = lam * ((U 13 + U 14) * c 0) + m12' * c 0 := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)]
      [(12, some 1), (13, some 1), (14, some 1)] none none (some (some 1))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq2 : 0 = m11' * c 0 := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)]
      [(11, some 1), (13, some 2), (14, some 2)] none (some (some 1)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hc1, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq5 : U 0 + (U 13 + U 14) * c 3 = lam * (U 13 * c 3) + (m11' + m12') * c 3 := by
    have h := unpack 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)]
      [(11, some 4), (12, some 4), (13, some 4)] none (some (some 4)) (some (some 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m11', m12']; linear_combination h
  have eq7 : U 14 * a 4 = lam * (U 1 + (U 13 + U 14) * a 4) + m12' * a 5 := by
    have h := unpack 7 [(12, some 10), (14, some 9)]
      [(1, none), (12, some 10), (13, some 9), (14, some 9)] none none (some (some 10))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq8 : U 13 * a 4 = lam * (U 14 * a 3) + m12' * a 4 := by
    have h := unpack 8 [(12, some 9), (13, some 9)] [(12, some 9), (14, some 8)]
      none none (some (some 9)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq9 : U 1 + (U 13 + U 14) * a 3 = lam * (U 13 * a 3) + m12' * a 3 := by
    have h := unpack 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)]
      [(12, some 8), (13, some 8)] none none (some (some 8))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq10 : U 14 * a 2 = lam * (U 2 + (U 13 + U 14) * a 2) + m11' * a 5 := by
    have h := unpack 10 [(11, some 10), (14, some 7)]
      [(2, none), (11, some 10), (13, some 7), (14, some 7)] none (some (some 10)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq11 : U 13 * a 2 = m11' * a 4 := by
    have h := unpack 11 [(11, some 9), (13, some 7)] [(11, some 9), (14, some 6)]
      none (some (some 9)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, ha1, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq12 : U 2 = m11' * a 3 := by
    have h := unpack 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)]
      [(11, some 8), (13, some 6)] none (some (some 8)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, ha1, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq15 : U 4 = 0 := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)]
      [(11, some 5), (12, some 5)] none (some (some 5)) (some (some 5))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, ha0, mul_zero, add_zero] at h; linear_combination h
  have eq14 : U 3 = lam * U 4 := by
    have h := unpack 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)]
      [(4, none), (11, some 6), (12, some 6), (13, some 5)] none (some (some 6)) (some (some 6))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, ha0, ha1, mul_zero, add_zero] at h; linear_combination h
  have hU3 : U 3 = 0 := by rw [eq14, eq15, mul_zero]
  have eq16 : 0 = lam * U 10 := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h; linear_combination h
  have hU10 : U 10 = 0 := (mul_eq_zero.mp eq16.symm).resolve_left hlam0
  have eq17 : 0 = lam * (U 14 * g 2) := by
    have h := unpack 17 [(13, some 14)] [(14, some 13)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h; linear_combination h
  have hU14 : U 14 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp eq17.symm).resolve_left hlam0)).resolve_right hg2
  have eq18 : U 10 + (U 13 + U 14) * g 2 = lam * (U 13 * g 2) := by
    have h := unpack 18 [(10, none), (13, some 13), (14, some 13)] [(13, some 13)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
  have eq19 : 0 = lam * U 9 := by
    have h := unpack 19 [(12, some 14)] [(9, none), (12, some 14), (14, some 12)]
      none none (some (some 14)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg3, hU14, mul_zero, zero_mul, add_zero] at h; linear_combination h
  have hU9 : U 9 = 0 := (mul_eq_zero.mp eq19.symm).resolve_left hlam0
  have eq20' : U 9 = lam * (U 8 + U 13 * g 1) + m12' * g 2 := by
    have h := unpack 20 [(9, none), (12, some 13), (14, some 12)] [(8, none), (12, some 13), (13, some 12)]
      none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU14, zero_mul, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq21 : U 8 + U 13 * g 1 = m12' * g 1 := by
    have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(12, some 12)]
      none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq22 : 0 = lam * U 7 := by
    have h := unpack 22 [(11, some 14)] [(7, none), (11, some 14), (14, some 11)]
      none (some (some 14)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg0, hg3, mul_zero, add_zero] at h; linear_combination h
  have hU7 : U 7 = 0 := (mul_eq_zero.mp eq22.symm).resolve_left hlam0
  have eq23 : U 7 = lam * U 6 + m11' * g 2 := by
    have h := unpack 23 [(7, none), (11, some 13), (14, some 11)] [(6, none), (11, some 13), (13, some 11)]
      none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg0, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq24 : U 6 = m11' * g 1 := by
    have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(11, some 12)]
      none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg0, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have hnot_all0 : ¬ (U 13 = 0 ∧ m11' = 0 ∧ m12' = 0) := by
    rintro ⟨h13, hm11, hm12⟩
    have h6 : U 6 = 0 := by rw [hm11, zero_mul] at eq24; exact eq24
    have h8 : U 8 = 0 := by rw [h13, hm12] at eq21; linear_combination eq21
    have h0 : U 0 = 0 := by rw [h13, hU14, hm11, hm12] at eq5; linear_combination eq5
    have h1 : U 1 = 0 := by rw [h13, hU14, hm12] at eq9; linear_combination eq9
    have h2 : U 2 = 0 := by rw [hm11, zero_mul] at eq12; exact eq12
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hlam1 : lam = 1 := by
    by_contra hne1
    have h1l : lam - 1 ≠ 0 := sub_ne_zero.mpr hne1
    have h13 : U 13 = 0 := by
      rw [hU10, hU14] at eq18
      have h : U 13 * g 2 * (1 - lam) = 0 := by linear_combination eq18
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
        (sub_ne_zero.mpr (Ne.symm hne1)))).resolve_right hg2
    have hm11 : m11' = 0 := by
      rw [hU7] at eq23
      have h : g 1 * (lam - 1) * m11' = 0 := by linear_combination -eq23 - lam * eq24 - m11' * hg12
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg1 h1l)
    have hm12 : m12' = 0 := by
      rw [hU9] at eq20'
      have h : g 1 * (lam - 1) * m12' = 0 := by linear_combination -eq20' - lam * eq21 - m12' * hg12
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg1 h1l)
    exact hnot_all0 ⟨h13, hm11, hm12⟩
  subst hlam1
  by_cases hm_nz : m11' ≠ 0 ∨ m12' ≠ 0
  · left
    have hc0 : c 0 = 0 := by
      rcases hm_nz with hm11 | hm12
      · exact (mul_eq_zero.mp eq2.symm).resolve_left hm11
      · exact (mul_eq_zero.mp (by linear_combination -eq1 : m12' * c 0 = 0)).resolve_left hm12
    have ha345 : a 3 + a 4 + a 5 = 0 := by
      rcases hm_nz with hm11 | hm12
      · rw [hU14] at eq10
        have h : m11' * (a 3 + a 4 + a 5) = 0 := by linear_combination -eq10 - eq11 - eq12
        exact (mul_eq_zero.mp h).resolve_left hm11
      · rw [hU14] at eq7 eq8 eq9
        have h : m12' * (a 3 + a 4 + a 5) = 0 := by linear_combination -eq7 - eq8 - eq9
        exact (mul_eq_zero.mp h).resolve_left hm12
    exact ⟨hc0, ha345⟩
  · push Not at hm_nz
    obtain ⟨hm11, hm12⟩ := hm_nz
    have hU13_ne : U 13 ≠ 0 := fun h13 ↦ hnot_all0 ⟨h13, hm11, hm12⟩
    right
    rw [hm11] at eq11
    rw [hU14, hm12] at eq8
    exact ⟨(mul_eq_zero.mp (by linear_combination eq11 : U 13 * a 2 = 0)).resolve_left hU13_ne,
      (mul_eq_zero.mp (by linear_combination eq8 : U 13 * a 4 = 0)).resolve_left hU13_ne⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Master Theorem for `{1, 2}` (ZERO `two12BadG`!):**
for ALL `g 1 ≠ 0, g 2 ≠ 0` (`g 0 = g 3 = 0`), `S2ZClosureBlockedPerturbed Q` forces either one
of the exact generic `CertTwo12` strata OR one of the explicit codim-≥5 `g 1 + g 2 = 0` strata. -/
theorem two12_unconditional_of_s2ZClosureBlockedPerturbed [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (c 1 * g 1 = c 2 * g 2 ∧ a 5 * g 1 = a 4 * g 2 ∧ a 1 * g 1 = a 0 * g 2 ∧
      (c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0)) ∨
    (c 1 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
    (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
    (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧
      (a 0 = 0 ∨ a 1 = 0 ∨ a 0 + a 1 = 0 ∨ (g 1 + g 2 = 0 ∧ c 3 = 0 ∧ a 0 + a 1 + a 3 = 0))) ∨
    (c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧
      (a 4 = 0 ∨ a 5 = 0 ∨ a 4 + a 5 = 0 ∨ (g 1 + g 2 = 0 ∧ c 0 = 0 ∧ a 3 + a 4 + a 5 = 0))) ∨
    (∃ t₀ t₁ : K, (t₀ ≠ 0 ∨ t₁ ≠ 0) ∧
      c 0 * t₁ = 0 ∧ c 3 * t₀ = 0 ∧
      c 1 * t₀ + c 2 * t₁ = 0 ∧
      (c 0 * g 1 - c 2 * g 2) * t₀ + (c 1 * g 1 - c 3 * g 2) * t₁ = 0 ∧
      a 4 * t₁ = 0 ∧ a 1 * t₀ = 0 ∧
      (a 3 * g 2 - a 5 * g 1) * t₁ = 0 ∧
      (a 0 * g 2 - a 3 * g 1) * t₀ = 0 ∧
      (a 0 * g 2 ^ 2 - a 1 * g 1 * g 2 + a 2 * g 1 ^ 2) * t₁ +
        (a 2 * g 2 ^ 2 - a 4 * g 1 * g 2 + a 5 * g 1 ^ 2) * t₀ = 0) ∨
    (g 1 + g 2 = 0 ∧ ∃ u t₁ t₂ : K, (t₁ ≠ 0 ∨ t₂ ≠ 0) ∧
      c 0 * t₂ = 0 ∧ c 3 * t₁ = 0 ∧
      u * (c 1 + c 2) + c 1 * t₁ + c 2 * t₂ = 0 ∧
      (c 0 + c 1 + c 2) * t₁ + (c 1 + c 2 + c 3) * t₂ = 0 ∧
      (a 3 + a 4 + a 5) * t₂ = 0 ∧ (a 0 + a 1 + a 3) * t₁ = 0 ∧
      (a 0 + a 1 + a 2) * t₂ + (a 2 + a 4 + a 5) * t₁ = 0) := by
  by_cases hg12 : g 1 + g 2 = 0
  · -- **`g 1 + g 2 = 0` (`two12BadG`):** run `S = {1, 3}`, `S = {0, 2}`, `S = {2, 4}`!
    have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
        tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 hW123
    by_cases hnz1 : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0
    · by_cases hnz3 : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0
      · -- **Pencil 1 (`S = {1, 3}`, `U_same = {7, 11, 14}`):**
        let S13 : Finset (Fin 5) := {1, 3}
        let U3 : Finset (Fin 15) := {7, 11, 14}
        have hsurj1 := surj_face1_of_nz_bg hG hg1 hnz1
        have hsurj3 := surj_face3_of_nz_bg hG hg2 hnz3
        have hSURJ : ∀ i ∈ S13, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
            ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
          intro i hi; fin_cases i
          · exfalso; revert hi; decide
          · exact hsurj1
          · exfalso; revert hi; decide
          · exact hsurj3
          · exfalso; revert hi; decide
        have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
            (∀ r ∈ U3, w (v4Low r) = 0) → w ∈ kerImgClosure S13 Q (layB x₀ x₁ x₂ x₃) := by
          intro hcov
          refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S13 hSURJ ⟨U3.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
          · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
          · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
            have hr0 : r = 0 := v4Low_injective heq
            subst hr0; revert hr; decide
          · intro u hu i hi j hj
            rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
            revert r hr i hi j hj; decide
          · intro w hw_top hw_U
            exact hcov w hw_top fun r hr ↦ hw_U (v4Low r) (Finset.mem_image_of_mem v4Low hr)
        have hsame_row : ∀ r ∈ U3, ∀ col : Fin 26,
            tauMat (fun _ ↦ cagVec c a g) 3 r col = tauMat (fun _ ↦ cagVec c a g) 1 r col := by
          intro r hr col
          have hcode : ∀ r' ∈ U3, ∀ col' : Fin 26,
              tauEntryCodeBG 3 r' col' = tauEntryCodeBG 1 r' col' := by decide
          rw [tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, hcode r hr col]
        obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
          exists_left_eigenvector_mod_same_t01 hG (by decide : (1 : Fin 5) ∈ S13)
            (by decide : (3 : Fin 5) ∈ S13) hsurj1 hsurj3 U3 hsame_row hnot_sub
        let m7 : K := M 7; let m11 : K := M 11; let m14 : K := M 14
        let m11' : K := m11 + (lam - 1) * U 11
        let m14' : K := m14 + (lam - 1) * U 14
        have unpack (col : Fin 26) (s3 s1 : List (Fin 15 × Option (Fin 15)))
            (c7 c11 c14 : Option (Option (Fin 15)))
            (h3 : colSpecBG 3 col = s3) (h1 : colSpecBG 1 col = s1)
            (h7 : tauEntryCodeBG 1 7 col = c7)
            (h11 : tauEntryCodeBG 1 11 col = c11)
            (h14 : tauEntryCodeBG 1 14 col = c14) :
            evalColBG U (cagVec c a g) s3 =
              lam * evalColBG U (cagVec c a g) s1 +
                (m7 * evalCodeBG (cagVec c a g) c7 +
                 m11 * evalCodeBG (cagVec c a g) c11 +
                 m14 * evalCodeBG (cagVec c a g) c14) := by
          have h := hrel col
          have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 1 r col =
              m7 * tauMat (fun _ ↦ cagVec c a g) 1 7 col +
              m11 * tauMat (fun _ ↦ cagVec c a g) 1 11 col +
              m14 * tauMat (fun _ ↦ cagVec c a g) 1 14 col := by
            simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              show (7 : Fin 15) ≠ 11 by decide, show (7 : Fin 15) ≠ 14 by decide,
              show (11 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m7, m11, m14]
            ring
          rw [hsumU, sum_col_eq_evalColBG U (cagVec c a g) 3 col s3 h3,
            sum_col_eq_evalColBG U (cagVec c a g) 1 col s1 h1,
            tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, tauMat_const_eq_codeBG,
            h7, h11, h14] at h
          exact h
        have eq16 : 0 = lam * U 10 := by
          have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)]
            none none (some (some 14)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h; linear_combination h
        have hU10 : U 10 = 0 := (mul_eq_zero.mp eq16.symm).resolve_left hlam0
        have eq17 : U 10 = lam * U 9 + m14' * g 2 := by
          have h := unpack 17 [(10, none), (13, some 14), (14, some 13)]
            [(9, none), (12, some 14), (14, some 13)] none none (some (some 13))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq19 : U 9 = m14' * g 1 := by
          have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(14, some 12)]
            none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq20 : U 12 * g 2 = lam * (U 13 * g 1) := by
          have h := unpack 20 [(12, some 13)] [(13, some 12)]
            none none none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
        have eq21 : (U 12 + U 13) * g 1 + U 8 = lam * (U 12 * g 1) := by
          have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(12, some 12)]
            none none none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
        have eq23 : 0 = lam * U 6 + m11' * g 2 := by
          have h := unpack 23 [(11, some 13)] [(6, none), (11, some 13), (13, some 11)]
            none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg0, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq24 : U 6 = lam * U 5 + m11' * g 1 := by
          have h := unpack 24 [(6, none), (11, some 12), (13, some 11)]
            [(5, none), (11, some 12), (12, some 11)] none (some (some 12)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg0, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq25 : U 5 = 0 := by
          have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)]
            none (some (some 11)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg0, mul_zero, add_zero] at h; linear_combination h
        have eq1 : (U 12 + U 13) * c 0 = lam * ((U 12 + U 13) * c 0) + m14' * c 0 := by
          have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)]
            [(12, some 1), (13, some 1), (14, some 1)] none none (some (some 1))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq2 : U 13 * c 1 = lam * (U 0 + (U 12 + U 13) * c 1) + m11' * c 0 + m14' * c 1 := by
          have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)]
            [(0, none), (11, some 1), (12, some 2), (13, some 2), (14, some 2)]
            none (some (some 1)) (some (some 2)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq3 : U 12 * c 1 = lam * (U 13 * c 2) + m11' * c 1 + m14' * c 2 := by
          have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)]
            [(11, some 2), (13, some 3), (14, some 3)] none (some (some 2)) (some (some 3))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq4 : U 0 + (U 12 + U 13) * c 2 = lam * (U 12 * c 2) + m11' * c 2 + m14' * c 3 := by
          have h := unpack 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)]
            [(11, some 3), (12, some 3), (14, some 4)] none (some (some 3)) (some (some 4))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq5 : (U 12 + U 13) * c 3 = lam * ((U 12 + U 13) * c 3) + m11' * c 3 := by
          have h := unpack 5 [(11, some 4), (12, some 4), (13, some 4)]
            [(11, some 4), (12, some 4), (13, some 4)] none (some (some 4)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq6 : U 13 * a 5 = lam * (U 1 + (U 12 + U 13) * a 5) + m14' * a 5 := by
          have h := unpack 6 [(13, some 10), (14, some 10)]
            [(1, none), (12, some 10), (13, some 10), (14, some 10)] none none (some (some 10))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq7 : U 12 * a 5 = lam * (U 13 * a 4) + m14' * a 4 := by
          have h := unpack 7 [(12, some 10), (14, some 9)] [(13, some 9), (14, some 9)]
            none none (some (some 9)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq8 : U 1 + (U 12 + U 13) * a 4 = lam * (U 12 * a 4) + m14' * a 3 := by
          have h := unpack 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)]
            [(12, some 9), (14, some 8)] none none (some (some 8))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq10 : 0 = lam * (U 2 + U 13 * a 2) + m14' * a 2 + m11' * a 5 := by
          have h := unpack 10 [(11, some 10), (14, some 7)]
            [(2, none), (11, some 10), (13, some 7), (14, some 7)] none (some (some 10)) (some (some 7))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq11 : U 2 + U 13 * a 2 = lam * (U 3 + U 12 * a 2) + m14' * a 1 + m11' * a 4 := by
          have h := unpack 11 [(2, none), (11, some 9), (13, some 7), (14, some 6)]
            [(3, none), (11, some 9), (12, some 7), (14, some 6)] none (some (some 9)) (some (some 6))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq12 : U 13 * a 1 = lam * (U 4 + (U 12 + U 13) * a 1) + m11' * a 3 := by
          have h := unpack 12 [(11, some 8), (13, some 6)]
            [(4, none), (11, some 8), (12, some 6), (13, some 6)] none (some (some 8)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq13 : U 3 + U 12 * a 2 = m14' * a 0 + m11' * a 2 := by
          have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)]
            [(11, some 7), (14, some 5)] none (some (some 7)) (some (some 5))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq14 : U 12 * a 1 = lam * (U 13 * a 0) + m11' * a 1 := by
          have h := unpack 14 [(11, some 6), (12, some 6)] [(11, some 6), (13, some 5)]
            none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq15 : U 4 + (U 12 + U 13) * a 0 = lam * (U 12 * a 0) + m11' * a 0 := by
          have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)]
            [(11, some 5), (12, some 5)] none (some (some 5)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have hnot_all0 : ¬ (U 13 = 0 ∧ m11' = 0 ∧ m14' = 0) := by
          rintro ⟨h13, hm11, hm14⟩
          have h12 : U 12 = 0 := by
            rw [h13, zero_mul, mul_zero] at eq20; exact (mul_eq_zero.mp eq20).resolve_right hg2
          have h6 : U 6 = 0 := by rw [eq25, hm11] at eq24; linear_combination eq24
          have h8 : U 8 = 0 := by rw [h12, h13] at eq21; linear_combination eq21
          have h9 : U 9 = 0 := by rw [hm14, zero_mul] at eq19; exact eq19
          have h0 : U 0 = 0 := by rw [h12, h13, hm11, hm14] at eq4; linear_combination eq4
          have h1 : U 1 = 0 := by rw [h12, h13, hm14] at eq8; linear_combination eq8
          have h3 : U 3 = 0 := by rw [h12, hm11, hm14] at eq13; linear_combination eq13
          have h2 : U 2 = 0 := by rw [h12, h13, h3, hm11, hm14] at eq11; linear_combination eq11
          have h4 : U 4 = 0 := by rw [h12, h13, hm11] at eq15; linear_combination eq15
          obtain ⟨r, hr, hne⟩ := hU_nz
          fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
        -- Helper for the `m11' = m14' = 0, U 13 ≠ 0` common path (`lam ≠ 1` OR `lam = 1, m11'=m14'=0`):
        have hfinish_gen (hm11 : m11' = 0) (hm14 : m14' = 0) :
            (c 1 * g 1 = c 2 * g 2 ∧ a 5 * g 1 = a 4 * g 2 ∧ a 1 * g 1 = a 0 * g 2 ∧
              (c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0)) ∨
            (c 1 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
            (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 4 = 0 ∧ a 5 = 0) := by
          have hU13_ne : U 13 ≠ 0 := fun h13 ↦ hnot_all0 ⟨h13, hm11, hm14⟩
          have hfac_ne : U 13 * lam ≠ 0 := mul_ne_zero hU13_ne hlam0
          have hc12 : c 1 * g 1 = c 2 * g 2 := by
            rw [hm11, hm14] at eq3
            have h : U 13 * lam * (c 1 * g 1 - c 2 * g 2) = 0 := by
              linear_combination g 2 * eq3 - c 1 * eq20
            exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfac_ne)
          have ha54 : a 5 * g 1 = a 4 * g 2 := by
            rw [hm14] at eq7
            have h : U 13 * lam * (a 5 * g 1 - a 4 * g 2) = 0 := by
              linear_combination g 2 * eq7 - a 5 * eq20
            exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfac_ne)
          have ha10 : a 1 * g 1 = a 0 * g 2 := by
            rw [hm11] at eq14
            have h : U 13 * lam * (a 1 * g 1 - a 0 * g 2) = 0 := by
              linear_combination g 2 * eq14 - a 1 * eq20
            exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hfac_ne)
          by_cases hnz6 : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0
          · exact Or.inl ⟨hc12, ha54, ha10, hnz6⟩
          · push Not at hnz6
            obtain ⟨hc1, hc2, ha0, ha1, ha4, ha5⟩ := hnz6
            by_cases ha2 : a 2 = 0
            · exact Or.inr (Or.inl ⟨hc1, hc2, ha0, ha1, ha2, ha4, ha5⟩)
            · by_cases hc3 : c 3 = 0
              · by_cases hc0 : c 0 = 0
                · exact Or.inr (Or.inr ⟨hc0, hc1, hc2, hc3, ha0, ha1, ha4, ha5⟩)
                · exfalso
                  rcases s24_t12_badG hP hα hN hG hg0 hg1 hg2 hg3 hg12 hc1 ha0 ha1
                      (surj_face4_a2c0_bg hG hc1 ha2 hc0) with ⟨hc0', _⟩ | ⟨ha2', _⟩
                  · exact hc0 hc0'
                  · exact ha2 ha2'
              · exfalso
                rcases s02_t12_badG hP hα hN hG hg0 hg1 hg2 hg3 hg12 hc2 ha4 ha5
                    (surj_face0_a2c3_bg hG hc2 ha2 hc3) with ⟨hc3', _⟩ | ⟨_, ha2'⟩
                · exact hc3 hc3'
                · exact ha2 ha2'
        by_cases hlam1 : lam = 1
        · subst hlam1
          by_cases hm_nz : m11' ≠ 0 ∨ m14' ≠ 0
          · right; right; right; right; right; right
            have hU12_eq : U 12 = -U 13 := by
              have h : g 2 * (U 12 + U 13) = 0 := by linear_combination eq20 + U 13 * hg12
              exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hg2)
            refine ⟨hg12, U 13, m11', m14', hm_nz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · linear_combination -eq1
            · linear_combination -eq5
            · rw [hU12_eq] at eq3; linear_combination -eq3
            · rw [hU12_eq] at eq2 eq3 eq4; linear_combination -eq2 - eq3 - eq4
            · rw [hU12_eq] at eq6 eq7 eq8; linear_combination -eq6 - eq7 - eq8
            · rw [hU12_eq] at eq12 eq14 eq15; linear_combination -eq12 - eq14 - eq15
            · rw [hU12_eq] at eq11 eq13; linear_combination -eq10 - eq11 - eq13
          · push Not at hm_nz
            rcases hfinish_gen hm_nz.1 hm_nz.2 with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
        · have h1l : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
          have hm14 : m14' = 0 := by
            rw [hU10] at eq17
            have h : g 1 * (lam - 1) * m14' = 0 := by linear_combination -eq17 - lam * eq19 - m14' * hg12
            exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg1 h1l)
          have hm11 : m11' = 0 := by
            rw [eq25] at eq24
            have h : g 1 * (lam - 1) * m11' = 0 := by linear_combination -eq23 - lam * eq24 - m11' * hg12
            exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg1 h1l)
          rcases hfinish_gen hm11 hm14 with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
      · -- **Face `3` fails (`c 0 = c 1 = c 2 = a 2 = a 4 = a 5 = 0`):** apply `s02_t12_badG`!
        push Not at hnz3
        obtain ⟨hc0, hc1, hc2, ha2, ha4, ha5⟩ := hnz3
        by_cases hspec : a 0 = 0 ∨ a 1 = 0 ∨ a 0 + a 1 = 0
        · rcases hspec with h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha4, ha5, Or.inl h⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha4, ha5, Or.inr (Or.inl h)⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha4, ha5, Or.inr (Or.inr (Or.inl h))⟩)))
        · push Not at hspec
          rcases s02_t12_badG hP hα hN hG hg0 hg1 hg2 hg3 hg12 hc2 ha4 ha5
              (surj_face0_a0a1_bg hG ha2 hspec.1 hspec.2.1 hspec.2.2) with ⟨hc3, ha013⟩ | ⟨ha1, _⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha4, ha5,
              Or.inr (Or.inr (Or.inr ⟨hg12, hc3, ha013⟩))⟩)))
          · exact absurd ha1 hspec.2.1
    · -- **Face `1` fails (`c 1 = c 2 = c 3 = a 0 = a 1 = a 2 = 0`):** apply `s24_t12_badG`!
      push Not at hnz1
      obtain ⟨hc1, hc2, hc3, ha0, ha1, ha2⟩ := hnz1
      by_cases hspec : a 4 = 0 ∨ a 5 = 0 ∨ a 4 + a 5 = 0
      · rcases hspec with h | h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hc3, ha0, ha1, ha2, Or.inl h⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hc3, ha0, ha1, ha2, Or.inr (Or.inl h)⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hc3, ha0, ha1, ha2, Or.inr (Or.inr (Or.inl h))⟩))))
      · push Not at hspec
        rcases s24_t12_badG hP hα hN hG hg0 hg1 hg2 hg3 hg12 hc1 ha0 ha1
            (surj_face4_a4a5_bg hG ha2 hspec.1 hspec.2.1 hspec.2.2) with ⟨hc0, ha345⟩ | ⟨_, ha4⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hc3, ha0, ha1, ha2,
            Or.inr (Or.inr (Or.inr ⟨hg12, hc0, ha345⟩))⟩))))
        · exact absurd ha4 hspec.1
  · -- **`g 1 + g 2 ≠ 0`:** delegate directly to `World2S2ZCertTwo12`!
    rcases two12_on_special_locus_of_s2ZClosureBlockedPerturbed hP hα hN hg0 hg1 hg2 hg3 hW123 with
      hbad | h1 | h2 | h3 | h4 | h5 | h6
    · exact absurd hbad hg12
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · obtain ⟨hc0, hc1, hc2, ha2, ha4, ha5, hs⟩ := h4
      rcases hs with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha4, ha5, Or.inl h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha4, ha5, Or.inr (Or.inl h)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha4, ha5, Or.inr (Or.inr (Or.inl h))⟩)))
    · obtain ⟨hc1, hc2, hc3, ha0, ha1, ha2, hs⟩ := h5
      rcases hs with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hc3, ha0, ha1, ha2, Or.inl h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hc3, ha0, ha1, ha2, Or.inr (Or.inl h)⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hc3, ha0, ha1, ha2, Or.inr (Or.inr (Or.inl h))⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))

/-! ### Section 4: Unconditional `{0, 2}` Closure (Zero `two02BadG`) -/

private theorem surj_face2_of_a3_bg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg2 : g 2 ≠ 0) (ha4 : a 4 = 0) (ha3 : a 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![6, 8, 9, 13] ?_
  have htab : ∀ q k, surjCode4BG 2 ![6, 8, 9, 13] q k =
      ![![some 8, none, none, none], ![none, some 8, some 9, none],
        ![some 6, some 8, none, some 13], ![none, none, some 8, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![6, 8, 9, 13]).det = -(a 3 ^ 3 * g 2) := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec, ha4, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 ha3) hg2)

set_option maxHeartbeats 1200000 in
/-- **Unconditional Master Theorem for `{0, 2}` (ZERO `two02BadG`!):**
for ALL `g 0 ≠ 0, g 2 ≠ 0` (`g 1 = g 3 = 0`), `S2ZClosureBlockedPerturbed Q` forces either one
of the 3 exact generic `CertTwo02` strata OR one of the explicit high-codimension strata on
`g 0 = g 2`, `g 0 + g 2 = 0`, or `g 0 ^ 2 + g 2 ^ 2 = 0`. -/
theorem two02_unconditional_of_s2ZClosureBlockedPerturbed [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (c 0 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2) ∨
    (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
    (c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ ∃ lam : K,
      lam ^ 2 * g 0 + g 2 = 0 ∧ c 0 + lam * c 3 = 0 ∧ a 4 + lam * a 1 = 0 ∧
      a 5 * g 0 + lam * a 3 * g 0 - a 0 * g 2 = 0) ∨
    (g 0 = g 2 ∧ a 2 = a 5 ∧ ((c 1 = 0 ∧ a 1 = 0) ∨
      (c 0 = c 2 ∧ a 0 = a 3 ∧ c 0 * a 1 = c 1 * a 0))) ∨
    (g 0 + g 2 = 0 ∧ ((a 0 = 0 ∧ a 3 = 0 ∧ ∃ t : K,
        c 0 + t * c 1 = 0 ∧ (1 + t) * c 2 = 0 ∧ c 0 + c 2 - t * (c 0 + c 3) = 0 ∧
        a 2 + a 5 + t * a 2 = 0 ∧ 2 * a 4 - t * a 5 = 0) ∨
      (c 3 = 0 ∧ a 0 = a 3 ∧ a 0 + a 1 = 0 ∧ ∃ t : K,
        c 0 + c 1 - t * c 1 = 0 ∧ c 1 + c 2 - t * c 2 = 0 ∧
        a 2 + a 5 - t * a 2 = 0 ∧ t * (a 1 - a 4) = 0) ∨
      (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧
        a 0 + a 1 + a 3 = 0))) ∨
    (g 0 ^ 2 + g 2 ^ 2 = 0 ∧ c 3 = 0 ∧ a 4 = 0 ∧ c 0 + c 2 = 0 ∧ a 0 + a 3 = 0 ∧
      a 5 * g 0 = a 2 * g 2 ∧ c 0 * g 0 = c 1 * g 2 ∧ a 1 * g 0 = a 0 * g 2) := by
  by_cases hbad : two02BadG (g 0) (g 2)
  · -- **`two02BadG (g 0) (g 2)`:** single unified pass over `S = {0, 3}` and `S = {0, 2}`!
    let μ : K := g 2 / g 0
    have hg2_eq : g 2 = μ * g 0 := (div_mul_cancel₀ (g 2) hg0).symm
    have hμ0 : μ ≠ 0 := div_ne_zero hg2 hg0
    have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
        tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 hW123
    have hsurj0 := surj_face0_bg hG hg0
    by_cases hnz : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0
    · -- **HALF 1: Face 3 is surjective (`S = {0, 3}`, `U_same = {14}`).**
      let S03 : Finset (Fin 5) := {0, 3}
      let U14 : Finset (Fin 15) := {14}
      have hsurj3 := surj_face3_of_nz_bg hG hg2 hnz
      have hSURJ : ∀ i ∈ S03, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
          ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
        intro i hi; fin_cases i
        · exact hsurj0
        · exfalso; revert hi; decide
        · exfalso; revert hi; decide
        · exact hsurj3
        · exfalso; revert hi; decide
      have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
          (∀ r ∈ U14, w (v4Low r) = 0) → w ∈ kerImgClosure S03 Q (layB x₀ x₁ x₂ x₃) := by
        intro hcov
        refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S03 hSURJ ⟨U14.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
        · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
        · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
          have hr0 : r = 0 := v4Low_injective heq
          subst hr0; revert hr; decide
        · intro u hu i hi j hj
          rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
          revert r hr i hi j hj; decide
        · intro w hw_top hw_U
          exact hcov w hw_top fun r hr ↦ hw_U (v4Low r) (Finset.mem_image_of_mem v4Low hr)
      have hsame_row : ∀ r ∈ U14, ∀ col : Fin 26,
          tauMat (fun _ ↦ cagVec c a g) 3 r col = tauMat (fun _ ↦ cagVec c a g) 0 r col := by
        intro r hr col
        have hr14 : r = 14 := Finset.mem_singleton.mp hr
        subst hr14
        rw [tauMat_const_eq_codeBG, tauMat_const_eq_codeBG]
        have hcode : ∀ col' : Fin 26, tauEntryCodeBG 3 14 col' = tauEntryCodeBG 0 14 col' := by decide
        rw [hcode col]
      obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
        exists_left_eigenvector_mod_same_t01 hG (by decide : (0 : Fin 5) ∈ S03)
          (by decide : (3 : Fin 5) ∈ S03) hsurj0 hsurj3 U14 hsame_row hnot_sub
      let ms : K := M 14
      let ms' : K := ms + (lam - 1) * U 14
      have unpack (col : Fin 26) (s3 s0 : List (Fin 15 × Option (Fin 15)))
          (c14 : Option (Option (Fin 15)))
          (h3 : colSpecBG 3 col = s3) (h0 : colSpecBG 0 col = s0)
          (h14 : tauEntryCodeBG 0 14 col = c14) :
          evalColBG U (cagVec c a g) s3 =
            lam * evalColBG U (cagVec c a g) s0 + ms * evalCodeBG (cagVec c a g) c14 := by
        have h : ∑ r : Fin 15, U r * tauMat (fun _ ↦ cagVec c a g) 3 r col =
            lam * ∑ r : Fin 15, U r * tauMat (fun _ ↦ cagVec c a g) 0 r col +
              ms * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
          simpa [U14, ms] using hrel col
        rw [sum_col_eq_evalColBG U (cagVec c a g) 3 col s3 h3,
          sum_col_eq_evalColBG U (cagVec c a g) 0 col s0 h0,
          tauMat_const_eq_codeBG, h14] at h
        exact h
      -- Pure-`g` equations (`cols 16..25`) using `ms'`:
      have eq16 : 0 = lam * U 10 := by
        have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (some (some 14))
          (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h; linear_combination h
      have hU10 : U 10 = 0 := (mul_eq_zero.mp eq16.symm).resolve_left hlam0
      have eq17 : U 10 = lam * U 9 + ms' * (μ * g 0) := by
        have h := unpack 17 [(10, none), (13, some 14), (14, some 13)] [(9, none), (12, some 14), (14, some 13)]
          (some (some 13)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, hg3, hg2_eq, mul_zero, add_zero] at h
        dsimp only [ms']; linear_combination h
      have eq18 : U 13 * (μ * g 0) = lam * (U 8 + U 12 * (μ * g 0) + U 13 * (μ * g 0)) := by
        have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none
          (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, hg2_eq, mul_zero, add_zero] at h; linear_combination h
      have eq19 : U 9 = lam * U 7 := by
        have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
          (some (some 12)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, hg1, hg3, mul_zero, add_zero] at h; linear_combination h
      have eq20 : U 12 * (μ * g 0) = lam * (U 6 + U 11 * (μ * g 0)) := by
        have h := unpack 20 [(12, some 13)] [(6, none), (11, some 13), (13, some 12)] none
          (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, hg1, hg2_eq, mul_zero, add_zero] at h; linear_combination h
      have eq21 : U 8 = lam * U 5 := by
        have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] none
          (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
      have eq22 : U 7 = ms' * g 0 := by
        have h := unpack 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)] (some (some 11))
          (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h
        dsimp only [ms']; linear_combination h
      have eq23 : U 11 * (μ * g 0) = lam * (U 13 * g 0) := by
        have h := unpack 23 [(11, some 13)] [(13, some 11)] none (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, hg2_eq, mul_zero, add_zero] at h; linear_combination h
      have eq24 : U 6 + U 13 * g 0 = lam * (U 12 * g 0) := by
        have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] none
          (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
      have eq25 : U 5 + U 11 * g 0 + U 12 * g 0 = lam * (U 11 * g 0) := by
        have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] none
          (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
      -- `(c, a)` equations (`cols 1..15`) in terms of `ms'`:
      have eq1 : (U 12 + U 13) * c 0 = lam * (U 0 + (U 11 + U 12 + U 13) * c 0) + ms' * c 0 := by
        have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (some (some 1)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq2 : U 11 * c 0 + U 13 * c 1 = lam * ((U 12 + U 13) * c 1) + ms' * c 1 := by
        have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)] (some (some 2)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq3 : (U 11 + U 12) * c 1 = lam * (U 11 * c 1 + U 13 * c 2) + ms' * c 2 := by
        have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] (some (some 3)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq4 : U 0 + (U 11 + U 12 + U 13) * c 2 = lam * ((U 11 + U 12) * c 2) + ms' * c 3 := by
        have h := unpack 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)] [(11, some 3), (12, some 3), (14, some 4)] (some (some 4)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq5 : (U 11 + U 12 + U 13) * c 3 = lam * ((U 11 + U 12 + U 13) * c 3) := by
        have h := unpack 5 [(11, some 4), (12, some 4), (13, some 4)] [(11, some 4), (12, some 4), (13, some 4)] none (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
      have eq6 : U 13 * a 5 = lam * (U 1 + (U 12 + U 13) * a 5) + ms' * a 5 := by
        have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] (some (some 10)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq7 : U 12 * a 5 = lam * (U 2 + U 11 * a 5 + U 13 * a 4) + ms' * a 4 := by
        have h := unpack 7 [(12, some 10), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (some (some 9)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq8 : U 1 + (U 12 + U 13) * a 4 = lam * (U 3 + (U 11 + U 12) * a 4) + ms' * a 3 := by
        have h := unpack 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (some (some 8)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq9 : (U 12 + U 13) * a 3 = lam * (U 4 + (U 11 + U 12 + U 13) * a 3) := by
        have h := unpack 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] none (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
      have eq10 : U 11 * a 5 = lam * (U 13 * a 2) + ms' * a 2 := by
        have h := unpack 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (some (some 7)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq11 : U 2 + U 11 * a 4 + U 13 * a 2 = lam * (U 12 * a 2) + ms' * a 1 := by
        have h := unpack 11 [(2, none), (11, some 9), (13, some 7), (14, some 6)] [(12, some 7), (14, some 6)] (some (some 6)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq12 : U 11 * a 3 + U 13 * a 1 = lam * ((U 12 + U 13) * a 1) := by
        have h := unpack 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)] none (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
      have eq13 : U 3 + (U 11 + U 12) * a 2 = lam * (U 11 * a 2) + ms' * a 0 := by
        have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)] (some (some 5)) (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, add_zero] at h; dsimp only [ms']; linear_combination h
      have eq14 : (U 11 + U 12) * a 1 = lam * (U 11 * a 1 + U 13 * a 0) := by
        have h := unpack 14 [(11, some 6), (12, some 6)] [(11, some 6), (13, some 5)] none (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
      have eq15 : U 4 + (U 11 + U 12 + U 13) * a 0 = lam * ((U 11 + U 12) * a 0) := by
        have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] none (by decide) (by decide) (by decide)
        simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
      have eq_e0 : (U 12 + U 13) * c 0 - lam * (U 11 + U 12 + U 13) * c 0 - ms' * c 0 +
          lam * ((U 11 + U 12 + U 13) * c 2 - lam * ((U 11 + U 12) * c 2) - ms' * c 3) = 0 := by
        linear_combination eq1 + lam * eq4
      have eq_e2 : U 12 * a 5 - lam * (U 11 * a 5 + U 13 * a 4) - ms' * a 4 +
          lam * (U 11 * a 4 + U 13 * a 2 - lam * (U 12 * a 2) - ms' * a 1) = 0 := by
        linear_combination eq7 + lam * eq11
      have eq_e4 : (U 12 + U 13) * a 3 - lam * (U 11 + U 12 + U 13) * a 3 +
          lam * ((U 11 + U 12 + U 13) * a 0 - lam * (U 11 + U 12) * a 0) = 0 := by
        linear_combination eq9 + lam * eq15
      have eq_e13 : U 13 * a 5 - lam * (U 12 + U 13) * a 5 - ms' * a 5 +
          lam * ((U 12 + U 13) * a 4 - lam * ((U 11 + U 12) * a 4) - ms' * a 3) +
          lam ^ 2 * ((U 11 + U 12) * a 2 - lam * (U 11 * a 2) - ms' * a 0) = 0 := by
        linear_combination eq6 + lam * eq8 + lam ^ 2 * eq13
      have hnot_hi0 : ¬ (U 11 = 0 ∧ U 12 = 0 ∧ U 13 = 0 ∧ ms' = 0) := by
        rintro ⟨h11, h12, h13, hms⟩
        have h5 : U 5 = 0 := by rw [h11, h12] at eq25; linear_combination eq25
        have h6 : U 6 = 0 := by rw [h12, h13] at eq24; linear_combination eq24
        have h7 : U 7 = 0 := by rw [hms, zero_mul] at eq22; exact eq22
        have h8 : U 8 = 0 := by rw [h5] at eq21; linear_combination eq21
        have h9 : U 9 = 0 := by rw [h7] at eq19; linear_combination eq19
        have h0 : U 0 = 0 := by rw [h11, h12, h13, hms] at eq4; linear_combination eq4
        have h2 : U 2 = 0 := by rw [h11, h12, h13, hms] at eq11; linear_combination eq11
        have h3 : U 3 = 0 := by rw [h11, h12, hms] at eq13; linear_combination eq13
        have h4 : U 4 = 0 := by rw [h11, h12, h13] at eq15; linear_combination eq15
        have h1 : U 1 = 0 := by rw [h3, h11, h12, h13, hms] at eq8; linear_combination eq8
        obtain ⟨r, hr, hne⟩ := hU_nz
        fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
      have hQ2_ms : (lam ^ 2 + μ) * ms' = 0 := by
        rw [hU10] at eq17
        have h : g 0 * ((lam ^ 2 + μ) * ms') = 0 := by linear_combination -eq17 - lam * eq19 - lam ^ 2 * eq22
        exact (mul_eq_zero.mp h).resolve_left hg0
      have hU11_13 : U 11 * μ = lam * U 13 := mul_right_cancel₀ hg0 (by linear_combination eq23)
      have hU6_eq : U 6 = (lam * U 12 - U 13) * g 0 := by linear_combination eq24
      have hU5_eq : U 5 = ((lam - 1) * U 11 - U 12) * g 0 := by linear_combination eq25
      have hU12_rel : (lam ^ 2 - μ) * U 12 = lam * (1 - lam) * U 13 := by
        rw [hU6_eq] at eq20
        have h : g 0 * ((lam ^ 2 - μ) * U 12 - lam * (1 - lam) * U 13) = 0 := by
          linear_combination -eq20 - lam * g 0 * hU11_13
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hg0)
      have hchar_13 : (lam - 1) * (lam ^ 5 - μ ^ 3) * U 13 = 0 := by
        have h0 : lam ^ 2 * U 5 + lam * (U 12 * (μ * g 0)) + (lam - 1) * (U 13 * (μ * g 0)) = 0 := by
          linear_combination -eq18 - lam * eq21
        rw [hU5_eq] at h0
        have h1' : lam ^ 2 * ((lam - 1) * U 11 - U 12) + lam * μ * U 12 + (lam - 1) * μ * U 13 = 0 :=
          (mul_eq_zero.mp (by linear_combination h0 :
            g 0 * (lam ^ 2 * ((lam - 1) * U 11 - U 12) + lam * μ * U 12 +
              (lam - 1) * μ * U 13) = 0)).resolve_left hg0
        linear_combination (lam ^ 2 - μ) * μ * h1' - lam ^ 2 * (lam - 1) * (lam ^ 2 - μ) * hU11_13 +
          (lam ^ 2 - lam * μ) * μ * hU12_rel
      -- Helper for generic Branch 3 when `lam ^ 2 + μ = 0` and `U 11 = U 12 = U 13 = 0, ms' ≠ 0`:
      have hbranch3 (hQ2 : lam ^ 2 + μ = 0) (h11 : U 11 = 0) (h12 : U 12 = 0) (h13 : U 13 = 0) :
          c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ ∃ lam' : K,
            lam' ^ 2 * g 0 + g 2 = 0 ∧ c 0 + lam' * c 3 = 0 ∧ a 4 + lam' * a 1 = 0 ∧
            a 5 * g 0 + lam' * a 3 * g 0 - a 0 * g 2 = 0 := by
        have hms_ne : ms' ≠ 0 := fun hms ↦ hnot_hi0 ⟨h11, h12, h13, hms⟩
        simp only [h11, h12, h13, zero_add, add_zero, zero_mul, mul_zero] at eq2 eq3 eq10 eq_e0 eq_e2 eq_e13
        have hc1 : c 1 = 0 := (mul_eq_zero.mp eq2.symm).resolve_left hms_ne
        have hc2 : c 2 = 0 := (mul_eq_zero.mp eq3.symm).resolve_left hms_ne
        have ha2 : a 2 = 0 := (mul_eq_zero.mp eq10.symm).resolve_left hms_ne
        have hc03 : c 0 + lam * c 3 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq_e0 : ms' * (c 0 + lam * c 3) = 0)).resolve_left hms_ne
        have ha41 : a 4 + lam * a 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq_e2 : ms' * (a 4 + lam * a 1) = 0)).resolve_left hms_ne
        have ha530 : a 5 + lam * a 3 + lam ^ 2 * a 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq_e13 : ms' * (a 5 + lam * a 3 + lam ^ 2 * a 0) = 0)).resolve_left hms_ne
        refine ⟨hc1, hc2, ha2, lam, ?_, hc03, ha41, ?_⟩
        · rw [hg2_eq]; linear_combination g 0 * hQ2
        · rw [hg2_eq]; linear_combination g 0 * ha530 - a 0 * g 0 * hQ2
      by_cases hQ2 : lam ^ 2 + μ = 0
      · -- **`lam ^ 2 + μ = 0`:**
        have hμ_eq : μ = -(lam ^ 2) := eq_neg_of_add_eq_zero_right hQ2
        by_cases hlam1 : lam = 1
        · -- `lam = 1, μ = -1` (`g 0 + g 2 = 0`):
          subst hlam1
          have hμ_m1 : μ = -1 := by rw [hμ_eq]; ring
          have hg02 : g 0 + g 2 = 0 := by rw [hg2_eq, hμ_m1]; ring
          have hU12_0 : U 12 = 0 := by
            rw [hμ_m1] at hU12_rel
            have h : (2 : K) * U 12 = 0 := by linear_combination hU12_rel
            exact (mul_eq_zero.mp h).resolve_left (by norm_num)
          have hU11_eq : U 11 = -U 13 := by rw [hμ_m1] at hU11_13; linear_combination -hU11_13
          by_cases h13 : U 13 = 0
          · exact Or.inr (Or.inr (Or.inl (hbranch3 hQ2 (by rw [hU11_eq, h13, neg_zero]) hU12_0 h13)))
          · right; right; right; right; left
            refine ⟨hg02, Or.inl ?_⟩
            simp only [hU11_eq, hU12_0] at eq2 eq3 eq10 eq12 eq14 eq_e0 eq_e2 eq_e13
            have ha3 : a 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination -eq12 : U 13 * a 3 = 0)).resolve_left h13
            have ha0 : a 0 = 0 :=
              (mul_eq_zero.mp (by linear_combination -eq14 : U 13 * a 0 = 0)).resolve_left h13
            let t : K := ms' / U 13
            have hms_t : ms' = t * U 13 := by dsimp only [t]; field_simp [h13]
            rw [hms_t] at eq2 eq3 eq10 eq_e0 eq_e2 eq_e13
            refine ⟨ha0, ha3, t, ?_, ?_, ?_, ?_, ?_⟩
            · exact (mul_eq_zero.mp (by linear_combination -eq2 : U 13 * (c 0 + t * c 1) = 0)).resolve_left h13
            · exact (mul_eq_zero.mp (by linear_combination -eq3 : U 13 * ((1 + t) * c 2) = 0)).resolve_left h13
            · exact (mul_eq_zero.mp (by linear_combination eq_e0 : U 13 * (c 0 + c 2 - t * (c 0 + c 3)) = 0)).resolve_left h13
            · exact (mul_eq_zero.mp (by linear_combination -eq10 : U 13 * (a 2 + a 5 + t * a 2) = 0)).resolve_left h13
            · rw [ha0, ha3] at eq_e13
              exact (mul_eq_zero.mp (by linear_combination eq_e13 : U 13 * (2 * a 4 - t * a 5) = 0)).resolve_left h13
        · by_cases hlamm1 : lam = -1
          · -- `lam = -1, μ = -1` (`g 0 + g 2 = 0`):
            subst hlamm1
            have hμ_m1 : μ = -1 := by rw [hμ_eq]; ring
            have hg02 : g 0 + g 2 = 0 := by rw [hg2_eq, hμ_m1]; ring
            have hU11_eq : U 11 = U 13 := by rw [hμ_m1] at hU11_13; linear_combination -hU11_13
            have hU12_eq : U 12 = -U 13 := by
              rw [hμ_m1] at hU12_rel
              have h : (2 : K) * (U 12 + U 13) = 0 := by linear_combination hU12_rel
              exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (by norm_num))
            by_cases h13 : U 13 = 0
            · exact Or.inr (Or.inr (Or.inl (hbranch3 hQ2 (by rw [hU11_eq, h13]) (by rw [hU12_eq, h13, neg_zero]) h13)))
            · right; right; right; right; left
              refine ⟨hg02, Or.inr (Or.inl ?_)⟩
              simp only [hU11_eq, hU12_eq] at eq2 eq3 eq5 eq10 eq12 eq14 eq_e2 eq_e4
              have hc3 : c 3 = 0 :=
                (mul_eq_zero.mp (by linear_combination eq5 : (2 * U 13) * c 3 = 0)).resolve_left
                  (mul_ne_zero (by norm_num) h13)
              have ha13 : a 1 + a 3 = 0 :=
                (mul_eq_zero.mp (by linear_combination eq12 : U 13 * (a 1 + a 3) = 0)).resolve_left h13
              have ha01 : a 0 + a 1 = 0 :=
                (mul_eq_zero.mp (by linear_combination eq14 : U 13 * (a 0 + a 1) = 0)).resolve_left h13
              have ha03 : a 0 = a 3 := by linear_combination ha01 - ha13
              let t : K := ms' / U 13
              have hms_t : ms' = t * U 13 := by dsimp only [t]; field_simp [h13]
              rw [hms_t] at eq2 eq3 eq10 eq_e2
              refine ⟨hc3, ha03, ha01, t, ?_, ?_, ?_, ?_⟩
              · exact (mul_eq_zero.mp (by linear_combination eq2 : U 13 * (c 0 + c 1 - t * c 1) = 0)).resolve_left h13
              · exact (mul_eq_zero.mp (by linear_combination eq3 : U 13 * (c 1 + c 2 - t * c 2) = 0)).resolve_left h13
              · exact (mul_eq_zero.mp (by linear_combination eq10 : U 13 * (a 2 + a 5 - t * a 2) = 0)).resolve_left h13
              · exact (mul_eq_zero.mp (by linear_combination eq_e2 : U 13 * (t * (a 1 - a 4)) = 0)).resolve_left h13
          · -- `lam ≠ 1 ∧ lam ≠ -1` (`lam^2 + μ = 0` ⇒ `U 11 = U 12 = U 13 = 0` ⇒ generic Branch 3!):
            have h13 : U 13 = 0 := by
              rw [hμ_eq] at hchar_13
              have h : lam ^ 5 * (lam - 1) * (lam + 1) * U 13 = 0 := by linear_combination hchar_13
              exact (mul_eq_zero.mp h).resolve_left
                (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 hlam0) (sub_ne_zero.mpr hlam1))
                  (fun h' ↦ hlamm1 (by linear_combination h')))
            have h11 : U 11 = 0 :=
              (mul_eq_zero.mp (by rw [h13, mul_zero] at hU11_13; exact hU11_13)).resolve_right hμ0
            have h12 : U 12 = 0 := by
              rw [hμ_eq, h13, mul_zero] at hU12_rel
              have h : (2 * lam ^ 2) * U 12 = 0 := by linear_combination hU12_rel
              exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam0))
            exact Or.inr (Or.inr (Or.inl (hbranch3 hQ2 h11 h12 h13)))
      · -- **`lam ^ 2 + μ ≠ 0` ⇒ `ms' = 0`:**
        have hms0 : ms' = 0 := (mul_eq_zero.mp hQ2_ms).resolve_left hQ2
        by_cases hlam1 : lam = 1
        · -- **`lam = 1`:**
          subst hlam1
          by_cases hμ1 : μ = 1
          · -- **`μ = 1` (`g 0 = g 2`):**
            have hg02 : g 0 = g 2 := by rw [hg2_eq, hμ1, one_mul]
            have hU11_eq : U 11 = U 13 := by rw [hμ1] at hU11_13; linear_combination hU11_13
            simp only [hU11_eq, hms0, zero_mul, add_zero, one_mul] at eq2 eq3 eq10 eq12 eq14 eq_e0 eq_e4
            have ha25 : a 2 = a 5 := by
              by_cases h13 : U 13 = 0
              · have h12 : U 12 ≠ 0 := fun h12 ↦ hnot_hi0 ⟨by rw [hU11_eq, h13], h12, h13, hms0⟩
                exact sub_eq_zero.mp ((mul_eq_zero.mp (by rw [hU11_eq, h13, hms0] at eq_e2; linear_combination -eq_e2 :
                  U 12 * (a 2 - a 5) = 0)).resolve_left h12)
              · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -eq10 :
                  U 13 * (a 2 - a 5) = 0)).resolve_left h13)
            right; right; right; left
            refine ⟨hg02, ha25, ?_⟩
            by_cases h13 : U 13 = 0
            · left
              have h12 : U 12 ≠ 0 := fun h12 ↦ hnot_hi0 ⟨by rw [hU11_eq, h13], h12, h13, hms0⟩
              rw [h13] at eq2 eq12
              exact ⟨(mul_eq_zero.mp (by linear_combination -eq2 : U 12 * c 1 = 0)).resolve_left h12,
                (mul_eq_zero.mp (by linear_combination -eq12 : U 12 * a 1 = 0)).resolve_left h12⟩
            · right
              have hc02 : c 0 = c 2 :=
                sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -eq_e0 : U 13 * (c 0 - c 2) = 0)).resolve_left h13)
              have ha03 : a 0 = a 3 :=
                sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination eq_e4 : U 13 * (a 0 - a 3) = 0)).resolve_left h13)
              have hc0a1 : c 0 * a 1 = c 1 * a 0 := by
                have h : U 13 * (c 0 * a 1 - c 1 * a 0) = 0 := by
                  linear_combination a 1 * eq2 + c 1 * eq14
                exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h13)
              exact ⟨hc02, ha03, hc0a1⟩
          · -- **`μ ≠ 1, lam = 1`:** exact generic Branch 1!
            left
            have hD : (1 : K) ^ 2 - μ ≠ 0 := fun h ↦ hμ1 (by linear_combination -h)
            have h12 : U 12 = 0 :=
              (mul_eq_zero.mp (by rw [sub_self, mul_zero, zero_mul] at hU12_rel; exact hU12_rel)).resolve_left hD
            have h13_ne : U 13 ≠ 0 := fun h13 ↦
              hnot_hi0 ⟨(mul_eq_zero.mp (by rw [h13, mul_zero] at hU11_13; exact hU11_13)).resolve_right hμ0,
                h12, h13, hms0⟩
            have h11_ne : U 11 ≠ 0 := fun h11 ↦
              h13_ne (by rw [h11, zero_mul, one_mul] at hU11_13; exact hU11_13.symm)
            simp only [h12, hms0, zero_mul, add_zero, zero_add, one_mul] at eq2 eq3 eq10 eq12 eq14 eq_e0 eq_e2 eq_e4
            have hc0 : c 0 = 0 :=
              (mul_eq_zero.mp (by linear_combination eq2 : U 11 * c 0 = 0)).resolve_left h11_ne
            have hc2 : c 2 = 0 :=
              (mul_eq_zero.mp (by linear_combination -eq3 : U 13 * c 2 = 0)).resolve_left h13_ne
            have ha3 : a 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination eq12 : U 11 * a 3 = 0)).resolve_left h11_ne
            have ha0 : a 0 = 0 :=
              (mul_eq_zero.mp (by linear_combination -eq14 : U 13 * a 0 = 0)).resolve_left h13_ne
            have ha52 : a 5 * g 0 = a 2 * g 2 := by
              have h : U 13 * (a 5 - a 2 * μ) = 0 := by linear_combination μ * eq10 - a 5 * hU11_13
              have h' : a 5 = a 2 * μ := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h13_ne)
              rw [h', hg2_eq]; ring
            have ha4 : a 4 = 0 := by
              have h : U 13 * (1 - μ) * a 4 = 0 := by
                have h1 : (U 11 - U 13) * a 4 = 0 := by linear_combination eq_e2 + eq10
                linear_combination μ * h1 - a 4 * hU11_13
              exact (mul_eq_zero.mp h).resolve_left
                (mul_ne_zero h13_ne (fun h' ↦ hμ1 (by linear_combination -h')))
            exact ⟨hc0, hc2, ha0, ha3, ha4, ha52⟩
        · -- **`lam ≠ 1` (`ms' = 0`):** `lam ^ 5 - μ ^ 3 = 0`!
          have h13_ne : U 13 ≠ 0 := by
            intro h13
            have h11 : U 11 = 0 :=
              (mul_eq_zero.mp (by rw [h13, mul_zero] at hU11_13; exact hU11_13)).resolve_right hμ0
            by_cases hD2 : lam ^ 2 - μ = 0
            · have h12 : U 12 = 0 := by
                have h1 : -(U 12 * g 0 * lam * (lam - μ)) = 0 := by
                  have h0 : lam ^ 2 * U 5 + lam * (U 12 * (μ * g 0)) = 0 := by
                    rw [h13] at eq18; linear_combination -eq18 - lam * eq21
                  rw [hU5_eq, h11] at h0; linear_combination h0
                have hlm : lam - μ ≠ 0 := fun hl ↦ by
                  have hl' : lam = μ := sub_eq_zero.mp hl
                  rw [hl'] at hD2
                  have h : μ * (μ - 1) = 0 := by linear_combination hD2
                  exact hlam1 (hl'.trans (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hμ0)))
                exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right hlm)).resolve_right
                  hlam0)).resolve_right hg0
              exact hnot_hi0 ⟨h11, h12, h13, hms0⟩
            · have h12 : U 12 = 0 :=
                (mul_eq_zero.mp (by rw [h13, mul_zero] at hU12_rel; exact hU12_rel)).resolve_left hD2
              exact hnot_hi0 ⟨h11, h12, h13, hms0⟩
          have hlam5_eq : lam ^ 5 - μ ^ 3 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp hchar_13).resolve_right h13_ne)).resolve_left (sub_ne_zero.mpr hlam1)
          have hD2_ne : lam ^ 2 - μ ≠ 0 := by
            intro hD2
            have hμ_eq : μ = lam ^ 2 := (sub_eq_zero.mp hD2).symm
            have h1 : lam ^ 5 * (1 - lam) = 0 := by
              have : lam ^ 5 - (lam ^ 2) ^ 3 = 0 := hμ_eq ▸ hlam5_eq
              linear_combination this
            exact hlam1 (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 5 hlam0))).symm
          have hlm_ne : lam - μ ≠ 0 := by
            intro hlm
            have hl : lam = μ := sub_eq_zero.mp hlm
            rw [hl] at hlam5_eq
            have h1 : μ ^ 3 * ((μ - 1) * (μ + 1)) = 0 := by linear_combination hlam5_eq
            rcases mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 3 hμ0)) with h1' | hm1'
            · exact hlam1 (hl.trans (sub_eq_zero.mp h1'))
            · exact hQ2 (by rw [hl]; linear_combination μ * hm1')
          let t : K := U 13 / (μ * (lam ^ 2 - μ))
          have ht_ne : t ≠ 0 := div_ne_zero h13_ne (mul_ne_zero hμ0 hD2_ne)
          have hU13_t : U 13 = t * (μ * (lam ^ 2 - μ)) := by dsimp only [t]; field_simp [hμ0, hD2_ne]
          have hU11_t : U 11 = t * (lam * (lam ^ 2 - μ)) := by
            apply mul_right_cancel₀ hμ0; rw [hU11_13, hU13_t]; ring
          have hU12_t : U 12 = t * (lam * μ * (1 - lam)) := by
            apply mul_left_cancel₀ hD2_ne; rw [hU12_rel, hU13_t]; ring
          have hc_r0 : lam * (lam ^ 2 - μ) * c 0 + μ ^ 2 * (lam - 1) * c 1 = 0 := by
            simp only [hU11_t, hU12_t, hU13_t, hms0] at eq2
            exact (mul_eq_zero.mp (by linear_combination eq2 :
              t * (lam * (lam ^ 2 - μ) * c 0 + μ ^ 2 * (lam - 1) * c 1) = 0)).resolve_left ht_ne
          have hc_r1 : lam ^ 2 * (lam - 1) * c 1 + μ * (lam ^ 2 - μ) * c 2 = 0 := by
            simp only [hU11_t, hU12_t, hU13_t, hms0] at eq3
            exact (mul_eq_zero.mp (by linear_combination -eq3 :
              t * lam * (lam ^ 2 * (lam - 1) * c 1 + μ * (lam ^ 2 - μ) * c 2) = 0)).resolve_left
              (mul_ne_zero ht_ne hlam0)
          have hc_e0 : (-lam ^ 4 + lam * μ ^ 2 + lam * μ - μ ^ 2) * c 0 +
              (-lam ^ 5 + lam ^ 4 * μ + lam ^ 4 - lam * μ ^ 2) * c 2 = 0 := by
            simp only [hU11_t, hU12_t, hU13_t, hms0] at eq_e0
            exact (mul_eq_zero.mp (by linear_combination eq_e0 :
              t * ((-lam ^ 4 + lam * μ ^ 2 + lam * μ - μ ^ 2) * c 0 +
                (-lam ^ 5 + lam ^ 4 * μ + lam ^ 4 - lam * μ ^ 2) * c 2) = 0)).resolve_left ht_ne
          have hc0_eq : c 0 = lam ^ 2 * c 2 := by
            have h1 : lam ^ 3 * (lam ^ 2 - μ) * (c 0 - lam ^ 2 * c 2) = 0 := by
              linear_combination lam ^ 2 * hc_r0 - μ ^ 2 * hc_r1 - (lam ^ 2 - μ) * c 2 * hlam5_eq
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (pow_ne_zero 3 hlam0) hD2_ne))
          have ha5_eq : a 5 = a 2 * μ := by
            simp only [hU11_t, hU13_t, hms0] at eq10
            have h1 : t * lam * (lam ^ 2 - μ) * (a 5 - a 2 * μ) = 0 := by linear_combination eq10
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
              (mul_ne_zero (mul_ne_zero ht_ne hlam0) hD2_ne))
          have ha52 : a 5 * g 0 = a 2 * g 2 := by rw [ha5_eq, hg2_eq]; ring
          have ha4 : a 4 = 0 := by
            simp only [hU11_t, hU12_t, hU13_t, hms0, ha5_eq] at eq_e2
            have h1 : t * lam * (lam - μ) * (lam ^ 2 - μ) * a 4 = 0 := by linear_combination eq_e2
            exact (mul_eq_zero.mp h1).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero ht_ne hlam0) hlm_ne) hD2_ne)
          have ha_r12 : lam * (lam ^ 2 - μ) * a 3 + μ ^ 2 * (lam - 1) * a 1 = 0 := by
            simp only [hU11_t, hU12_t, hU13_t] at eq12
            exact (mul_eq_zero.mp (by linear_combination eq12 :
              t * (lam * (lam ^ 2 - μ) * a 3 + μ ^ 2 * (lam - 1) * a 1) = 0)).resolve_left ht_ne
          have ha_r14 : lam ^ 2 * (lam - 1) * a 1 + μ * (lam ^ 2 - μ) * a 0 = 0 := by
            simp only [hU11_t, hU12_t, hU13_t] at eq14
            exact (mul_eq_zero.mp (by linear_combination -eq14 :
              t * lam * (lam ^ 2 * (lam - 1) * a 1 + μ * (lam ^ 2 - μ) * a 0) = 0)).resolve_left
              (mul_ne_zero ht_ne hlam0)
          have ha_e4 : (-lam ^ 4 + lam * μ ^ 2 + lam * μ - μ ^ 2) * a 3 +
              (-lam ^ 5 + lam ^ 4 * μ + lam ^ 4 - lam * μ ^ 2) * a 0 = 0 := by
            simp only [hU11_t, hU12_t, hU13_t] at eq_e4
            exact (mul_eq_zero.mp (by linear_combination eq_e4 :
              t * ((-lam ^ 4 + lam * μ ^ 2 + lam * μ - μ ^ 2) * a 3 +
                (-lam ^ 5 + lam ^ 4 * μ + lam ^ 4 - lam * μ ^ 2) * a 0) = 0)).resolve_left ht_ne
          have ha3_eq : a 3 = lam ^ 2 * a 0 := by
            have h1 : lam ^ 3 * (lam ^ 2 - μ) * (a 3 - lam ^ 2 * a 0) = 0 := by
              linear_combination lam ^ 2 * ha_r12 - μ ^ 2 * ha_r14 - (lam ^ 2 - μ) * a 0 * hlam5_eq
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (pow_ne_zero 3 hlam0) hD2_ne))
          by_cases hlpm : lam + μ = 0
          · -- **`lam = -μ` ⇒ `μ ^ 2 + 1 = 0` (`g 0 ^ 2 + g 2 ^ 2 = 0`):** exact codim-8 locus!
            right; right; right; right; right
            have hlam_eq : lam = -μ := eq_neg_of_add_eq_zero_left hlpm
            have hμ2p1 : μ ^ 2 + 1 = 0 := by
              rw [hlam_eq] at hlam5_eq
              have h : -(μ ^ 3 * (μ ^ 2 + 1)) = 0 := by linear_combination hlam5_eq
              exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left (pow_ne_zero 3 hμ0)
            have hg02sq : g 0 ^ 2 + g 2 ^ 2 = 0 := by rw [hg2_eq]; linear_combination g 0 ^ 2 * hμ2p1
            have hc3 : c 3 = 0 := by
              simp only [hU11_t, hU12_t, hU13_t, hlam_eq] at eq5
              have h2 : (2 * t * μ) * c 3 = 0 := by
                linear_combination eq5 + t * μ * (μ + 2) * c 3 * hμ2p1
              exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) ht_ne) hμ0)
            have hc02 : c 0 + c 2 = 0 := by
              rw [hc0_eq, hlam_eq]; linear_combination c 2 * hμ2p1
            have ha03 : a 0 + a 3 = 0 := by
              rw [ha3_eq, hlam_eq]; linear_combination a 0 * hμ2p1
            have hμm1_ne : μ - 1 ≠ 0 := fun h' ↦ by
              have : (2 : K) = 0 := by linear_combination hμ2p1 - (μ + 1) * h'
              norm_num at this
            have hμp1_ne : μ + 1 ≠ 0 := fun h' ↦ by
              have : (2 : K) = 0 := by linear_combination hμ2p1 - (μ - 1) * h'
              norm_num at this
            have hc01 : c 0 * g 0 = c 1 * g 2 := by
              rw [hlam_eq] at hc_r0
              have h : (μ - 1) * (c 0 - μ * c 1) = 0 := by
                linear_combination hc_r0 + (c 0 * (μ - 1) + c 1 * μ) * hμ2p1
              have h' : c 0 = μ * c 1 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hμm1_ne)
              rw [h', hg2_eq]; ring
            have ha10 : a 1 * g 0 = a 0 * g 2 := by
              rw [hlam_eq] at ha_r14
              have h : (μ + 1) * (a 1 - μ * a 0) = 0 := by
                linear_combination ha_r14 + (a 1 * (μ + 1) - a 0 * μ) * hμ2p1
              have h' : a 1 = μ * a 0 := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hμp1_ne)
              rw [h', hg2_eq]; ring
            exact ⟨hg02sq, hc3, ha4, hc02, ha03, ha52, hc01, ha10⟩
          · -- **`lam + μ ≠ 0`:** show `p3 := lam ^ 3 * (μ + 1) - μ ^ 2 * (lam + 1) ≠ 0` on ALL 4 `two02BadG` factors!
            left
            have hp3_ne : lam ^ 3 * (μ + 1) - μ ^ 2 * (lam + 1) ≠ 0 := by
              intro hp3
              by_cases hμ1 : μ = 1
              · have hf4 : lam ^ 4 + lam ^ 3 + lam ^ 2 + lam + 1 = 0 := by
                  rw [hμ1] at hlam5_eq
                  exact (mul_eq_zero.mp (by linear_combination hlam5_eq :
                    (lam - 1) * (lam ^ 4 + lam ^ 3 + lam ^ 2 + lam + 1) = 0)).resolve_left (sub_ne_zero.mpr hlam1)
                have hp2 : 2 * lam ^ 2 + 2 * lam + 1 = 0 := by
                  rw [hμ1] at hp3
                  exact (mul_eq_zero.mp (by linear_combination hp3 :
                    (lam - 1) * (2 * lam ^ 2 + 2 * lam + 1) = 0)).resolve_left (sub_ne_zero.mpr hlam1)
                have h5 : (5 : K) = 0 := by
                  linear_combination (4 * lam ^ 3 - 2 * lam ^ 2 + 2 * lam + 1) * hp2 + (4 - 8 * lam) * hf4
                norm_num at h5
              · by_cases hμm1 : μ = -1
                · rw [hμm1] at hp3
                  have hlp1 : lam + 1 = 0 := by linear_combination -hp3
                  exact hQ2 (by rw [hμm1]; linear_combination (lam - 1) * hlp1)
                · by_cases hμ2p1 : μ ^ 2 + 1 = 0
                  · have hF4 : lam ^ 4 - μ * lam ^ 3 - lam ^ 2 + μ * lam + 1 = 0 := by
                      have hfac : (lam + μ) * (lam ^ 4 - μ * lam ^ 3 - lam ^ 2 + μ * lam + 1) = 0 := by
                        linear_combination hlam5_eq + (-lam ^ 3 + lam + μ) * hμ2p1
                      exact (mul_eq_zero.mp hfac).resolve_left hlpm
                    have h5 : (5 : K) = 0 := by
                      linear_combination
                        (-lam ^ 3 * μ - 6 * lam ^ 3 + 2 * lam ^ 2 * μ - 2 * lam ^ 2 - 2 * lam * μ + 3 * lam - 4 * μ + 4) * hp3 +
                        (7 * lam ^ 2 * μ + 5 * lam ^ 2 + 5 * lam * μ - 3 * lam + 4 * μ + 1) * hF4 -
                        (-lam ^ 6 - 5 * lam ^ 5 - lam ^ 4 + 7 * lam ^ 3 + 4 * lam ^ 2 - 3 * lam +
                          μ * (lam ^ 4 - lam ^ 3 + 6 * lam + 4) - 4) * hμ2p1
                    norm_num at h5
                  · have hbez :
                        (lam ^ 4 * (2 * μ ^ 3 + μ ^ 2 + μ + 1) + lam ^ 3 * (μ ^ 4 + μ ^ 3 + 2 * μ ^ 2 + μ) +
                          lam ^ 2 * (μ ^ 5 + μ ^ 4 + μ ^ 3 + μ ^ 2 + μ) + lam * (μ ^ 5 + 2 * μ ^ 4 + μ ^ 3 + μ ^ 2) +
                          μ ^ 6 + μ ^ 5 + μ ^ 4 + 2 * μ ^ 3) * (lam ^ 3 * (μ + 1) - μ ^ 2 * (lam + 1)) +
                        (lam ^ 2 * (-2 * μ ^ 4 - 3 * μ ^ 3 - 2 * μ ^ 2 - 2 * μ - 1) +
                          lam * (-μ ^ 5 - 2 * μ ^ 4 - 3 * μ ^ 3 - 3 * μ ^ 2 - μ) -
                          μ ^ 6 - μ ^ 4 - μ ^ 3 - μ ^ 2 - μ) * (lam ^ 5 - μ ^ 3) =
                        μ ^ 4 * (μ - 1) ^ 2 * (μ + 1) * (μ ^ 2 + 1) := by ring
                    rw [hp3, hlam5_eq, mul_zero, mul_zero, add_zero] at hbez
                    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hμ0)
                      (pow_ne_zero 2 (sub_ne_zero.mpr hμ1)))
                      (fun h ↦ hμm1 (eq_neg_of_add_eq_zero_left h))) hμ2p1 hbez.symm
            have hc2 : c 2 = 0 := by
              rw [hc0_eq] at hc_e0
              have h1 : (lam + μ) * (lam ^ 3 * (μ + 1) - μ ^ 2 * (lam + 1)) * c 2 = 0 := by
                linear_combination hc_e0 + (lam + 1) * c 2 * hlam5_eq
              exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hlpm hp3_ne)
            have hc0 : c 0 = 0 := by rw [hc0_eq, hc2, mul_zero]
            have ha0 : a 0 = 0 := by
              rw [ha3_eq] at ha_e4
              have h1 : (lam + μ) * (lam ^ 3 * (μ + 1) - μ ^ 2 * (lam + 1)) * a 0 = 0 := by
                linear_combination ha_e4 + (lam + 1) * a 0 * hlam5_eq
              exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hlpm hp3_ne)
            have ha3 : a 3 = 0 := by rw [ha3_eq, ha0, mul_zero]
            exact ⟨hc0, hc2, ha0, ha3, ha4, ha52⟩
    · -- **HALF 2: `c 0 = c 1 = c 2 = a 2 = a 4 = a 5 = 0`:**
      push Not at hnz
      obtain ⟨hc0, hc1, hc2, ha2, ha4, ha5⟩ := hnz
      by_cases ha3 : a 3 = 0
      · exact Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha3, ha4, ha5⟩)
      · let S02 : Finset (Fin 5) := {0, 2}
        let U3 : Finset (Fin 15) := {10, 13, 14}
        have hsurj2 := surj_face2_of_a3_bg hG hg2 ha4 ha3
        have hSURJ : ∀ i ∈ S02, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
            ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
          intro i hi; fin_cases i
          · exact hsurj0
          · exfalso; revert hi; decide
          · exact hsurj2
          · exfalso; revert hi; decide
          · exfalso; revert hi; decide
        have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
            (∀ r ∈ U3, w (v4Low r) = 0) → w ∈ kerImgClosure S02 Q (layB x₀ x₁ x₂ x₃) := by
          intro hcov
          refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S02 hSURJ ⟨U3.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
          · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
          · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
            have hr0 : r = 0 := v4Low_injective heq
            subst hr0; revert hr; decide
          · intro u hu i hi j hj
            rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
            revert r hr i hi j hj; decide
          · intro w hw_top hw_U
            exact hcov w hw_top fun r hr ↦ hw_U (v4Low r) (Finset.mem_image_of_mem v4Low hr)
        have hsame_row : ∀ r ∈ U3, ∀ col : Fin 26,
            tauMat (fun _ ↦ cagVec c a g) 2 r col = tauMat (fun _ ↦ cagVec c a g) 0 r col := by
          intro r hr col
          have hcode : ∀ r' ∈ U3, ∀ col' : Fin 26,
              tauEntryCodeBG 2 r' col' = tauEntryCodeBG 0 r' col' := by decide
          rw [tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, hcode r hr col]
        obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
          exists_left_eigenvector_mod_same_t01 hG (by decide : (0 : Fin 5) ∈ S02)
            (by decide : (2 : Fin 5) ∈ S02) hsurj0 hsurj2 U3 hsame_row hnot_sub
        let m10 : K := M 10; let m13 : K := M 13; let m14 : K := M 14
        let m13' : K := m13 + (lam - 1) * U 13
        let m14' : K := m14 + (lam - 1) * U 14
        have unpack2 (col : Fin 26) (s2 s0 : List (Fin 15 × Option (Fin 15)))
            (c10 c13 c14 : Option (Option (Fin 15)))
            (h2 : colSpecBG 2 col = s2) (h0 : colSpecBG 0 col = s0)
            (h10 : tauEntryCodeBG 0 10 col = c10)
            (h13 : tauEntryCodeBG 0 13 col = c13)
            (h14 : tauEntryCodeBG 0 14 col = c14) :
            evalColBG U (cagVec c a g) s2 =
              lam * evalColBG U (cagVec c a g) s0 +
                (m10 * evalCodeBG (cagVec c a g) c10 +
                 m13 * evalCodeBG (cagVec c a g) c13 +
                 m14 * evalCodeBG (cagVec c a g) c14) := by
          have h := hrel col
          have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 0 r col =
              m10 * tauMat (fun _ ↦ cagVec c a g) 0 10 col +
              m13 * tauMat (fun _ ↦ cagVec c a g) 0 13 col +
              m14 * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
            simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              show (10 : Fin 15) ≠ 13 by decide, show (10 : Fin 15) ≠ 14 by decide,
              show (13 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m10, m13, m14]
            ring
          rw [hsumU, sum_col_eq_evalColBG U (cagVec c a g) 2 col s2 h2,
            sum_col_eq_evalColBG U (cagVec c a g) 0 col s0 h0,
            tauMat_const_eq_codeBG, tauMat_const_eq_codeBG, tauMat_const_eq_codeBG,
            h10, h13, h14] at h
          exact h
        have eq3 : U 0 = 0 := by
          have h := unpack2 3 [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)]
            [(11, some 2), (13, some 3), (14, some 3)] none (some (some 3)) (some (some 3))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hc1, hc2, mul_zero, add_zero] at h; linear_combination h
        have eq10 : U 2 = 0 := by
          have h := unpack2 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)]
            [(13, some 7), (14, some 7)] none (some (some 7)) (some (some 7))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, ha2, ha5, mul_zero, add_zero] at h; linear_combination h
        have eq7 : U 1 = lam * U 2 := by
          have h := unpack2 7 [(1, none), (12, some 10), (13, some 9), (14, some 9)]
            [(2, none), (11, some 10), (13, some 9), (14, some 9)] none (some (some 9)) (some (some 9))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, ha4, ha5, mul_zero, add_zero] at h; linear_combination h
        have hU1_0 : U 1 = 0 := by rw [eq7, eq10, mul_zero]
        have eq21 : lam * U 5 = 0 := by
          have h := unpack2 21 [(12, some 12)] [(5, none), (11, some 12), (12, some 12)] none none none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg1, mul_zero, add_zero] at h; linear_combination -h
        have hU5_0 : U 5 = 0 := (mul_eq_zero.mp eq21).resolve_left hlam0
        have eq24 : lam * (U 12 * g 0) = 0 := by
          have h := unpack2 24 [(11, some 12)] [(12, some 11)] none none none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg1, mul_zero, add_zero] at h; linear_combination -h
        have hU12_0 : U 12 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp eq24).resolve_left hlam0)).resolve_right hg0
        have eq17 : 0 = lam * U 9 + m14' * g 2 := by
          have h := unpack2 17 [(14, some 13)] [(9, none), (12, some 14), (14, some 13)] none none (some (some 13))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq18 : 0 = lam * (U 8 + U 12 * g 2) + m13' * g 2 := by
          have h := unpack2 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none (some (some 13)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq19 : U 9 = lam * U 7 := by
          have h := unpack2 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
            none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg1, hg3, mul_zero, add_zero] at h; linear_combination h
        have eq20 : U 8 + U 12 * g 2 = lam * (U 6 + U 11 * g 2) := by
          have h := unpack2 20 [(8, none), (12, some 13), (13, some 12)] [(6, none), (11, some 13), (13, some 12)]
            none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
        have eq22 : U 7 = m14' * g 0 := by
          have h := unpack2 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)] none none (some (some 11))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hg3, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq23 : U 6 + U 11 * g 2 = m13' * g 0 := by
          have h := unpack2 23 [(6, none), (11, some 13), (13, some 11)] [(13, some 11)] none (some (some 11)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq25 : U 5 + U 11 * g 0 + U 12 * g 0 = lam * (U 11 * g 0) := by
          have h := unpack2 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] none none none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
        have eq4 : 0 = m14' * c 3 := by
          have h := unpack2 4 [(11, some 3), (12, some 3), (14, some 4)] [(11, some 3), (12, some 3), (14, some 4)]
            none none (some (some 4)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, hc2, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq5 : (U 11 + U 12) * c 3 = lam * ((U 11 + U 12) * c 3) + m13' * c 3 := by
          have h := unpack2 5 [(11, some 4), (12, some 4), (13, some 4)] [(11, some 4), (12, some 4), (13, some 4)]
            none (some (some 4)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq8 : 0 = lam * U 3 + m14' * a 3 := by
          have h := unpack2 8 [(12, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)]
            none none (some (some 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, ha4, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq9 : U 12 * a 3 = lam * (U 4 + (U 11 + U 12) * a 3) + m13' * a 3 := by
          have h := unpack2 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)]
            none (some (some 8)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq11 : 0 = m14' * a 1 := by
          have h := unpack2 11 [(11, some 9), (14, some 6)] [(12, some 7), (14, some 6)]
            none none (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, ha2, ha4, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq12 : U 11 * a 3 = lam * (U 12 * a 1) + m13' * a 1 := by
          have h := unpack2 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)]
            none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq13 : U 3 = m14' * a 0 := by
          have h := unpack2 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)]
            none none (some (some 5)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, ha2, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq14 : U 4 + (U 11 + U 12) * a 1 = lam * (U 11 * a 1) + m13' * a 0 := by
          have h := unpack2 14 [(4, none), (11, some 6), (12, some 6), (13, some 5)] [(11, some 6), (13, some 5)]
            none (some (some 5)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have hm14_Q2 : (lam ^ 2 * g 0 + g 2) * m14' = 0 := by
          linear_combination -eq17 - lam * eq19 - lam ^ 2 * eq22
        have hm13_Q2 : (lam ^ 2 * g 0 + g 2) * m13' = 0 := by
          rw [hU12_0] at eq18 eq20
          linear_combination -eq18 - lam * eq20 - lam ^ 2 * eq23
        have hnot_m0 : ¬ (m13' = 0 ∧ m14' = 0) := by
          rintro ⟨hm13, hm14⟩
          have hU11 : U 11 = 0 :=
            (mul_eq_zero.mp (by rw [hU12_0, hm13] at eq12; linear_combination eq12)).resolve_right ha3
          have hU6 : U 6 = 0 := by rw [hU11, hm13] at eq23; linear_combination eq23
          have hU7 : U 7 = 0 := by rw [hm14] at eq22; linear_combination eq22
          have hU8 : U 8 = 0 := by rw [hU12_0, hU6, hU11] at eq20; linear_combination eq20
          have hU9 : U 9 = 0 := by rw [hU7] at eq19; linear_combination eq19
          have hU3 : U 3 = 0 := by rw [hm14] at eq13; linear_combination eq13
          have hU4 : U 4 = 0 := by rw [hU11, hU12_0, hm13] at eq14; linear_combination eq14
          obtain ⟨r, hr, hne⟩ := hU_nz
          fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
        have hQ2_0 : lam ^ 2 * g 0 + g 2 = 0 := by
          by_contra hQ2_ne
          exact hnot_m0 ⟨(mul_eq_zero.mp hm13_Q2).resolve_left hQ2_ne,
            (mul_eq_zero.mp hm14_Q2).resolve_left hQ2_ne⟩
        by_cases hlam1 : lam = 1
        · subst hlam1
          have hg02 : g 0 + g 2 = 0 := by linear_combination hQ2_0
          by_cases hm13 : m13' = 0
          · have hm14 : m14' ≠ 0 := fun h14 ↦ hnot_m0 ⟨hm13, h14⟩
            have hc3 : c 3 = 0 := (mul_eq_zero.mp eq4.symm).resolve_left hm14
            have ha1 : a 1 = 0 := (mul_eq_zero.mp eq11.symm).resolve_left hm14
            have ha30 : a 0 + a 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination -eq8 - eq13 : m14' * (a 0 + a 3) = 0)).resolve_left hm14
            refine Or.inr (Or.inr (Or.inl ⟨hc1, hc2, ha2, 1, hQ2_0, by simp [hc0, hc3], by simp [ha4, ha1], ?_⟩))
            rw [ha5]; linear_combination g 0 * ha30 - a 0 * hg02
          · have hc3 : c 3 = 0 := by
              rw [hU12_0] at eq5
              exact (mul_eq_zero.mp (by linear_combination -eq5 : m13' * c 3 = 0)).resolve_left hm13
            have ha013 : a 0 + a 1 + a 3 = 0 := by
              rw [hU12_0] at eq9 eq12 eq14
              have h : m13' * (a 0 + a 1 + a 3) = 0 := by linear_combination -eq9 - eq12 - eq14
              exact (mul_eq_zero.mp h).resolve_left hm13
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hg02, Or.inr (Or.inr
              ⟨hc0, hc1, hc2, hc3, ha2, ha4, ha5, ha013⟩)⟩))))
        · have hU11_0 : U 11 = 0 := by
            rw [hU5_0, hU12_0] at eq25
            have h : U 11 * g 0 * (1 - lam) = 0 := by linear_combination eq25
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (Ne.symm hlam1)))).resolve_right hg0
          have hm_nz : m13' ≠ 0 ∨ m14' ≠ 0 := by
            by_contra hall; push Not at hall; exact hnot_m0 hall
          have hc3 : c 3 = 0 := by
            rcases hm_nz with hm13 | hm14
            · rw [hU11_0, hU12_0] at eq5
              exact (mul_eq_zero.mp (by linear_combination -eq5 : m13' * c 3 = 0)).resolve_left hm13
            · exact (mul_eq_zero.mp eq4.symm).resolve_left hm14
          have ha1 : a 1 = 0 := by
            rcases hm_nz with hm13 | hm14
            · rw [hU11_0, hU12_0] at eq12
              exact (mul_eq_zero.mp (by linear_combination -eq12 : m13' * a 1 = 0)).resolve_left hm13
            · exact (mul_eq_zero.mp eq11.symm).resolve_left hm14
          have ha30 : lam * a 0 + a 3 = 0 := by
            rcases hm_nz with hm13 | hm14
            · rw [hU11_0, hU12_0] at eq9 eq14
              have h : m13' * (lam * a 0 + a 3) = 0 := by linear_combination -eq9 - lam * eq14
              exact (mul_eq_zero.mp h).resolve_left hm13
            · have h : m14' * (lam * a 0 + a 3) = 0 := by linear_combination -eq8 - lam * eq13
              exact (mul_eq_zero.mp h).resolve_left hm14
          refine Or.inr (Or.inr (Or.inl ⟨hc1, hc2, ha2, lam, hQ2_0, by simp [hc0, hc3], by simp [ha4, ha1], ?_⟩))
          rw [ha5, zero_mul, zero_add]
          linear_combination lam * g 0 * ha30 - a 0 * hQ2_0
  · -- **`¬ two02BadG (g 0) (g 2)`:** delegate directly to `World2S2ZCertTwo02`!
    rcases two02_on_special_locus_of_s2ZClosureBlockedPerturbed hP hα hN hg0 hg1 hg2 hg3 hW123 with
      hbad' | h1 | h2 | h3
    · exact absurd hbad' hbad
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))

/-! ### Section 5: Unconditional `{0, 3}` Closure (Zero `two03BadG`) -/

set_option maxHeartbeats 600000 in
/-- **Complementary Face-Pair Dichotomy (`S = {0, 3}`, `U_same = {14}`) on `{0, 3}`:**
whenever `g 0 ≠ 0, g 3 ≠ 0, g 1 = g 2 = 0`, `g 0 + g 3 ≠ 0`, and Face 3 is surjective, the
degree-4 pure-`g` characteristic polynomial `-lam^5 * (lam - 1) * (lam^3 + μ)` forces EITHER:
- (`lam = 1`): `c 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0`, OR
- (`lam^3 + μ = 0`): `c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ ∃ lam₃, lam₃^3 * g 0 + g 3 = 0 ∧ a 1 * lam₃ + a 4 = 0`. -/
private theorem two03_S03_dichotomy [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0)
    (hg03_add : g 0 + g 3 ≠ 0)
    (hsurj3 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 3 v = w v) :
    (c 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
    (c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ ∃ lam₃ : K, lam₃ ^ 3 * g 0 + g 3 = 0 ∧ a 1 * lam₃ + a 4 = 0) := by
  let μ : K := g 3 / g 0
  have hg3_eq : g 3 = μ * g 0 := (div_mul_cancel₀ (g 3) hg0).symm
  have hμm1 : μ + 1 ≠ 0 := fun h ↦ hg03_add (by rw [hg3_eq]; linear_combination g 0 * h)
  have hsurj0 := surj_face0_bg hG hg0
  let S03 : Finset (Fin 5) := {0, 3}
  let U14 : Finset (Fin 15) := {14}
  have hSURJ : ∀ i ∈ S03, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exact hsurj0
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exact hsurj3
    · exfalso; revert hi; decide
  have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ U14, w (v4Low r) = 0) → w ∈ kerImgClosure S03 Q (layB x₀ x₁ x₂ x₃) := by
    intro hcov
    refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S03 hSURJ ⟨U14.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
    · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
    · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
      have hr0 : r = 0 := v4Low_injective heq
      subst hr0; revert hr; decide
    · intro u hu i hi j hj
      rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
      revert r hr i hi j hj; decide
    · intro w hw_top hw_U
      exact hcov w hw_top fun r hr ↦ hw_U (v4Low r) (Finset.mem_image_of_mem v4Low hr)
  have hsame_row : ∀ r ∈ U14, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 3 r col = tauMat (fun _ ↦ cagVec c a g) 0 r col := by
    intro r hr col
    have hr14 : r = 14 := Finset.mem_singleton.mp hr
    subst hr14
    rw [tauMat_const_eq_codeBG, tauMat_const_eq_codeBG]
    have hcode : ∀ col' : Fin 26, tauEntryCodeBG 3 14 col' = tauEntryCodeBG 0 14 col' := by decide
    rw [hcode col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_t01 hG (by decide : (0 : Fin 5) ∈ S03)
      (by decide : (3 : Fin 5) ∈ S03) hsurj0 hsurj3 U14 hsame_row hnot_sub
  let ms : K := M 14
  let ms' : K := ms + (lam - 1) * U 14
  have unpack (col : Fin 26) (s3 s0 : List (Fin 15 × Option (Fin 15)))
      (c14 : Option (Option (Fin 15)))
      (h3 : colSpecBG 3 col = s3) (h0 : colSpecBG 0 col = s0)
      (h14 : tauEntryCodeBG 0 14 col = c14) :
      evalColBG U (cagVec c a g) s3 =
        lam * evalColBG U (cagVec c a g) s0 + ms * evalCodeBG (cagVec c a g) c14 := by
    have h : ∑ r : Fin 15, U r * tauMat (fun _ ↦ cagVec c a g) 3 r col =
        lam * ∑ r : Fin 15, U r * tauMat (fun _ ↦ cagVec c a g) 0 r col +
          ms * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
      simpa [U14, ms] using hrel col
    rw [sum_col_eq_evalColBG U (cagVec c a g) 3 col s3 h3,
      sum_col_eq_evalColBG U (cagVec c a g) 0 col s0 h0,
      tauMat_const_eq_codeBG, h14] at h
    exact h
  have eq16 : 0 = lam * (U 10 + U 13 * (μ * g 0)) + ms' * (μ * g 0) := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (some (some 14))
      (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg3_eq, add_zero] at h
    dsimp only [ms']; linear_combination h
  have eq17 : U 10 + U 13 * (μ * g 0) = lam * (U 9 + U 12 * (μ * g 0)) := by
    have h := unpack 17 [(10, none), (13, some 14), (14, some 13)] [(9, none), (12, some 14), (14, some 13)]
      (some (some 13)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg2, hg3_eq, mul_zero, add_zero] at h; linear_combination h
  have eq18 : 0 = lam * U 8 := by
    have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none
      (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg2, mul_zero, add_zero] at h; linear_combination h
  have hU8 : U 8 = 0 := (mul_eq_zero.mp eq18.symm).resolve_left hlam0
  have eq19 : U 9 + U 12 * (μ * g 0) = lam * (U 7 + U 11 * (μ * g 0)) := by
    have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
      (some (some 12)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg1, hg3_eq, mul_zero, add_zero] at h; linear_combination h
  have eq20 : 0 = lam * U 6 := by
    have h := unpack 20 [(12, some 13)] [(6, none), (11, some 13), (13, some 12)] none
      (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg1, hg2, mul_zero, add_zero] at h; linear_combination h
  have hU6 : U 6 = 0 := (mul_eq_zero.mp eq20.symm).resolve_left hlam0
  have eq21 : U 8 = lam * U 5 := by
    have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] none
      (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
  have hU5 : U 5 = 0 := (mul_eq_zero.mp (by rw [hU8] at eq21; exact eq21.symm)).resolve_left hlam0
  have eq22 : U 7 + U 11 * (μ * g 0) = ms' * g 0 := by
    have h := unpack 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)] (some (some 11))
      (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg3_eq, add_zero] at h
    dsimp only [ms']; linear_combination h
  have eq23 : 0 = lam * (U 13 * g 0) := by
    have h := unpack 23 [(11, some 13)] [(13, some 11)] none (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg2, mul_zero, add_zero] at h; linear_combination h
  have hU13 : U 13 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp eq23.symm).resolve_left hlam0)).resolve_right hg0
  have eq24 : U 6 + U 13 * g 0 = lam * (U 12 * g 0) := by
    have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] none
      (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
  have hU12 : U 12 = 0 := by
    rw [hU6, hU13, zero_mul, add_zero] at eq24
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq24.symm).resolve_left hlam0)).resolve_right hg0
  have eq25 : U 5 + U 11 * g 0 + U 12 * g 0 = lam * (U 11 * g 0) := by
    have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] none
      (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, mul_zero, add_zero] at h; linear_combination h
  have hU11_fac : (1 - lam) * U 11 = 0 := by
    rw [hU5, hU12] at eq25
    have h : g 0 * ((1 - lam) * U 11) = 0 := by linear_combination eq25
    exact (mul_eq_zero.mp h).resolve_left hg0
  have hms_fac : (lam ^ 3 + μ) * ms' = 0 := by
    rw [hU13] at eq16 eq17
    rw [hU12] at eq17 eq19
    have h : g 0 * ((lam ^ 3 + μ) * ms') = 0 := by
      linear_combination -eq16 - lam * eq17 - lam ^ 2 * eq19 - lam ^ 3 * eq22
    exact (mul_eq_zero.mp h).resolve_left hg0
  -- Relevant `(c, a)` equations (already substituting `U 12 = U 13 = 0`):
  have eq2 : U 11 * c 0 = ms' * c 1 := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)] (some (some 2)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU12, hU13, zero_mul, add_zero] at h; dsimp only [ms']; linear_combination h
  have eq3 : U 11 * c 1 = lam * (U 11 * c 1) + ms' * c 2 := by
    have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] (some (some 3)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU12, hU13, zero_mul, add_zero] at h; dsimp only [ms']; linear_combination h
  have eq4 : U 0 + U 11 * c 2 = lam * (U 11 * c 2) + ms' * c 3 := by
    have h := unpack 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)] [(11, some 3), (12, some 3), (14, some 4)] (some (some 4)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU12, hU13, zero_mul, add_zero] at h; dsimp only [ms']; linear_combination h
  have eq7 : 0 = lam * (U 2 + U 11 * a 5) + ms' * a 4 := by
    have h := unpack 7 [(12, some 10), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (some (some 9)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU12, hU13, zero_mul, add_zero] at h; dsimp only [ms']; linear_combination h
  have eq8 : U 1 = lam * (U 3 + U 11 * a 4) + ms' * a 3 := by
    have h := unpack 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (some (some 8)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU12, hU13, zero_mul, add_zero] at h; dsimp only [ms']; linear_combination h
  have eq10 : U 11 * a 5 = ms' * a 2 := by
    have h := unpack 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (some (some 7)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU13, zero_mul, add_zero] at h; dsimp only [ms']; linear_combination h
  have eq11 : U 2 + U 11 * a 4 = ms' * a 1 := by
    have h := unpack 11 [(2, none), (11, some 9), (13, some 7), (14, some 6)] [(12, some 7), (14, some 6)] (some (some 6)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU12, hU13, zero_mul, add_zero] at h; dsimp only [ms']; linear_combination h
  have eq12 : U 11 * a 3 = 0 := by
    have h := unpack 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)] none (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU12, hU13, zero_mul, mul_zero, add_zero] at h; linear_combination h
  have eq13 : U 3 + U 11 * a 2 = lam * (U 11 * a 2) + ms' * a 0 := by
    have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)] (some (some 5)) (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU12, zero_mul, add_zero] at h; dsimp only [ms']; linear_combination h
  have eq15 : U 4 + U 11 * a 0 = lam * (U 11 * a 0) := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] none (by decide) (by decide) (by decide)
    simp only [evalColBG, evalCodeBG, cagVec, hU12, hU13, zero_mul, mul_zero, add_zero] at h; linear_combination h
  have hnot_both0 : ¬ (U 11 = 0 ∧ ms' = 0) := by
    rintro ⟨h11, hms⟩
    have h7 : U 7 = 0 := by rw [h11, hms] at eq22; linear_combination eq22
    have h9 : U 9 = 0 := by rw [h7, h11, hU12] at eq19; linear_combination eq19
    have h10 : U 10 = 0 := by rw [h9, hU12, hU13] at eq17; linear_combination eq17
    have h0 : U 0 = 0 := by rw [h11, hms] at eq4; linear_combination eq4
    have h2 : U 2 = 0 := by rw [h11, hms] at eq11; linear_combination eq11
    have h3 : U 3 = 0 := by rw [h11, hms] at eq13; linear_combination eq13
    have h4 : U 4 = 0 := by rw [h11] at eq15; linear_combination eq15
    have h1 : U 1 = 0 := by rw [h3, h11, hms] at eq8; linear_combination eq8
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  by_cases hlam1 : lam = 1
  · left
    subst hlam1
    have hms0 : ms' = 0 := (mul_eq_zero.mp hms_fac).resolve_left (fun h ↦ hμm1 (by linear_combination h))
    have h11_ne : U 11 ≠ 0 := fun h11 ↦ hnot_both0 ⟨h11, hms0⟩
    rw [hms0, zero_mul] at eq2 eq10 eq11 eq7
    have hc0 : c 0 = 0 := (mul_eq_zero.mp eq2).resolve_left h11_ne
    have ha3 : a 3 = 0 := (mul_eq_zero.mp eq12).resolve_left h11_ne
    have ha5 : a 5 = 0 := (mul_eq_zero.mp eq10).resolve_left h11_ne
    have hU2 : U 2 = 0 := by rw [ha5] at eq7; linear_combination -eq7
    have ha4 : a 4 = 0 := (mul_eq_zero.mp (by rw [hU2, zero_add] at eq11; exact eq11)).resolve_left h11_ne
    exact ⟨hc0, ha3, ha4, ha5⟩
  · right
    have h11 : U 11 = 0 := (mul_eq_zero.mp hU11_fac).resolve_left (sub_ne_zero.mpr (Ne.symm hlam1))
    have hms_ne : ms' ≠ 0 := fun hms ↦ hnot_both0 ⟨h11, hms⟩
    have hcub : lam ^ 3 + μ = 0 := (mul_eq_zero.mp hms_fac).resolve_right hms_ne
    simp only [h11, zero_mul, mul_zero, zero_add, add_zero] at eq2 eq3 eq10 eq7 eq11
    have hc1 : c 1 = 0 := (mul_eq_zero.mp eq2.symm).resolve_left hms_ne
    have hc2 : c 2 = 0 := (mul_eq_zero.mp eq3.symm).resolve_left hms_ne
    have ha2 : a 2 = 0 := (mul_eq_zero.mp eq10.symm).resolve_left hms_ne
    have ha14 : a 1 * lam + a 4 = 0 :=
      (mul_eq_zero.mp (by linear_combination -eq7 - lam * eq11 : ms' * (a 1 * lam + a 4) = 0)).resolve_left hms_ne
    exact ⟨hc1, hc2, ha2, lam, by rw [hg3_eq]; linear_combination g 0 * hcub, ha14⟩

set_option maxHeartbeats 1200000 in
/-- **Unconditional Master Theorem for `{0, 3}` (ZERO `two03BadG`!):**
for ALL `g 0 ≠ 0, g 3 ≠ 0` (`g 1 = g 2 = 0`), `S2ZClosureBlockedPerturbed Q` forces either one
of the 2 exact generic `CertTwo03` strata (which hold verbatim on ALL 4 non-`±1` `two03BadG`
factors via `two03_S03_dichotomy`!), OR one of the explicit codim-≥6 `lam = 1` strata at
`g 0 = g 3` or `g 0 + g 3 = 0`. -/
theorem two03_unconditional_of_s2ZClosureBlockedPerturbed [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (c 0 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
    (c 1 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 2 = 0 ∧ a 5 = 0 ∧ a 1 = a 4) ∨
    (g 0 = g 3 ∧ a 0 = a 5 ∧ ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
      u * c 1 = v * c 0 ∧ u * (c 1 - c 2) = 0 ∧ u * c 2 = v * c 3 ∧ v * (c 0 - c 3) = 0 ∧
      u * a 2 = v * a 5 ∧ v * (a 1 - a 4) = 0 ∧
      u * (a 1 + a 4 - a 5) = v * (a 1 + a 3 - a 5)) ∨
    (g 0 + g 3 = 0 ∧ ((c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ a 0 + a 5 = 0 ∧ a 1 - a 4 = a 5) ∨
      (a 0 = a 5 ∧ c 0 + c 3 = 0 ∧ a 1 + a 4 + 2 * a 5 = 0 ∧ ∃ t : K,
        c 0 = t * c 1 ∧ c 3 = t * c 2 ∧ t * (c 1 + c 2) = 0 ∧
        a 5 = -(t * a 2) ∧ a 3 = -(t * a 5)))) := by
  by_cases hbad : two03BadG (g 0) (g 3)
  · -- **`two03BadG (g 0) (g 3)`:** single unified pass over `S = {0, 4}` (plus `S = {0, 3}` off `μ = ±1`)!
    let μ : K := g 3 / g 0
    have hg3_eq : g 3 = μ * g 0 := (div_mul_cancel₀ (g 3) hg0).symm
    have hμ0 : μ ≠ 0 := div_ne_zero hg3 hg0
    have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
        tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 hW123
    let S04 : Finset (Fin 5) := {0, 4}
    have hsurj0 := surj_face0_bg hG hg0
    have hsurj4 := surj_face4_bg hG hg3
    have hSURJ : ∀ i ∈ S04, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
      intro i hi; fin_cases i
      · exact hsurj0
      · exfalso; revert hi; decide
      · exfalso; revert hi; decide
      · exfalso; revert hi; decide
      · exact hsurj4
    have hproper : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
        w ∈ kerImgClosure S04 Q (layB x₀ x₁ x₂ x₃) :=
      (hP.1.1 x₀ x₁ x₂ x₃ hα hN S04 hSURJ).1
    obtain ⟨U, lam, hU_ne, hrel⟩ :=
      exists_left_eigenvector_of_proper_kerImgClosure hG (by decide : (0 : Fin 5) ∈ S04)
        (by decide : (4 : Fin 5) ∈ S04) hsurj0 hproper
    have unpack (col : Fin 26) (s4 s0 : List (Fin 15 × Option (Fin 15)))
        (h4 : colSpecBG 4 col = s4) (h0 : colSpecBG 0 col = s0) :
        evalColBG U (cagVec c a g) s4 = lam * evalColBG U (cagVec c a g) s0 := by
      have h := hrel col
      rw [sum_col_eq_evalColBG U (cagVec c a g) 4 col s4 h4,
        sum_col_eq_evalColBG U (cagVec c a g) 0 col s0 h0] at h
      exact h
    -- Pure-`g` equations (`cols 16..25`):
    have eq16 : U 14 * (μ * g 0) = lam * (U 10 + U 13 * (μ * g 0) + U 14 * (μ * g 0)) := by
      have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (by decide) (by decide)
      simp only [evalColBG, cagVec, hg3_eq, add_zero] at h; linear_combination h
    have eq17 : U 13 * (μ * g 0) = lam * (U 9 + U 12 * (μ * g 0)) := by
      have h := unpack 17 [(13, some 14)] [(9, none), (12, some 14), (14, some 13)] (by decide) (by decide)
      simp only [evalColBG, cagVec, hg2, hg3_eq, mul_zero, add_zero] at h; linear_combination h
    have eq18 : U 10 = lam * U 8 := by
      have h := unpack 18 [(10, none), (13, some 13), (14, some 13)] [(8, none), (12, some 13), (13, some 13)] (by decide) (by decide)
      simp only [evalColBG, cagVec, hg2, mul_zero, add_zero] at h; linear_combination h
    have eq19 : U 12 * (μ * g 0) = lam * (U 7 + U 11 * (μ * g 0)) := by
      have h := unpack 19 [(12, some 14)] [(7, none), (11, some 14), (14, some 12)] (by decide) (by decide)
      simp only [evalColBG, cagVec, hg1, hg3_eq, mul_zero, add_zero] at h; linear_combination h
    have eq20 : U 9 = lam * U 6 := by
      have h := unpack 20 [(9, none), (12, some 13), (14, some 12)] [(6, none), (11, some 13), (13, some 12)] (by decide) (by decide)
      simp only [evalColBG, cagVec, hg1, hg2, mul_zero, add_zero] at h; linear_combination h
    have eq21 : U 8 = lam * U 5 := by
      have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] (by decide) (by decide)
      simp only [evalColBG, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
    have eq22 : U 11 * (μ * g 0) = lam * (U 14 * g 0) := by
      have h := unpack 22 [(11, some 14)] [(14, some 11)] (by decide) (by decide)
      simp only [evalColBG, cagVec, hg3_eq, add_zero] at h; linear_combination h
    have eq23 : U 7 + U 14 * g 0 = lam * (U 13 * g 0) := by
      have h := unpack 23 [(7, none), (11, some 13), (14, some 11)] [(13, some 11)] (by decide) (by decide)
      simp only [evalColBG, cagVec, hg2, mul_zero, add_zero] at h; linear_combination h
    have eq24 : U 6 + U 13 * g 0 = lam * (U 12 * g 0) := by
      have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] (by decide) (by decide)
      simp only [evalColBG, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
    have eq25 : U 5 + U 11 * g 0 + U 12 * g 0 = lam * (U 11 * g 0) := by
      have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    -- `(c, a)` equations (`cols 1..15`):
    have eq1 : (U 12 + U 13 + U 14) * c 0 = lam * (U 0 + (U 11 + U 12 + U 13 + U 14) * c 0) := by
      have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq2 : U 11 * c 0 + (U 13 + U 14) * c 1 = lam * ((U 12 + U 13 + U 14) * c 1) := by
      have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq3 : (U 11 + U 12) * c 1 + U 14 * c 2 = lam * (U 11 * c 1 + (U 13 + U 14) * c 2) := by
      have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq4 : (U 11 + U 12 + U 13) * c 2 = lam * ((U 11 + U 12) * c 2 + U 14 * c 3) := by
      have h := unpack 4 [(11, some 3), (12, some 3), (13, some 3)] [(11, some 3), (12, some 3), (14, some 4)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq5 : U 0 + (U 11 + U 12 + U 13 + U 14) * c 3 = lam * ((U 11 + U 12 + U 13) * c 3) := by
      have h := unpack 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)] [(11, some 4), (12, some 4), (13, some 4)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq6 : (U 13 + U 14) * a 5 = lam * (U 1 + (U 12 + U 13 + U 14) * a 5) := by
      have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq7 : U 12 * a 5 + U 14 * a 4 = lam * (U 2 + U 11 * a 5 + (U 13 + U 14) * a 4) := by
      have h := unpack 7 [(12, some 10), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq8 : (U 12 + U 13) * a 4 = lam * (U 3 + (U 11 + U 12) * a 4 + U 14 * a 3) := by
      have h := unpack 8 [(12, some 9), (13, some 9)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq9 : U 1 + (U 12 + U 13 + U 14) * a 3 = lam * (U 4 + (U 11 + U 12 + U 13) * a 3) := by
      have h := unpack 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq10 : U 11 * a 5 + U 14 * a 2 = lam * ((U 13 + U 14) * a 2) := by
      have h := unpack 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq11 : U 11 * a 4 + U 13 * a 2 = lam * (U 12 * a 2 + U 14 * a 1) := by
      have h := unpack 11 [(11, some 9), (13, some 7)] [(12, some 7), (14, some 6)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq12 : U 2 + U 11 * a 3 + (U 13 + U 14) * a 1 = lam * ((U 12 + U 13) * a 1) := by
      have h := unpack 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)] [(12, some 6), (13, some 6)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq13 : (U 11 + U 12) * a 2 = lam * (U 11 * a 2 + U 14 * a 0) := by
      have h := unpack 13 [(11, some 7), (12, some 7)] [(11, some 7), (14, some 5)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq14 : U 3 + (U 11 + U 12) * a 1 + U 14 * a 0 = lam * (U 11 * a 1 + U 13 * a 0) := by
      have h := unpack 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)] [(11, some 6), (13, some 5)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq15 : U 4 + (U 11 + U 12 + U 13) * a 0 = lam * ((U 11 + U 12) * a 0) := by
      have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] (by decide) (by decide)
      simp only [evalColBG, cagVec, add_zero] at h; linear_combination h
    have eq_e0 : (U 12 + U 13 + U 14) * c 0 - lam * (U 11 + U 12 + U 13 + U 14) * c 0 +
        lam * (U 11 + U 12 + U 13 + U 14) * c 3 - lam ^ 2 * (U 11 + U 12 + U 13) * c 3 = 0 := by
      linear_combination eq1 + lam * eq5
    have eq_e2 : U 12 * a 5 + U 14 * a 4 - lam * U 11 * a 5 - lam * (U 13 + U 14) * a 4 +
        lam * (U 11 * a 3 + (U 13 + U 14) * a 1) - lam ^ 2 * (U 12 + U 13) * a 1 = 0 := by
      linear_combination eq7 + lam * eq12
    have eq_e3 : (U 12 + U 13) * a 4 - lam * ((U 11 + U 12) * a 4 + U 14 * a 3) +
        lam * ((U 11 + U 12) * a 1 + U 14 * a 0) - lam ^ 2 * (U 11 * a 1 + U 13 * a 0) = 0 := by
      linear_combination eq8 + lam * eq14
    have eq_e14 : (U 13 + U 14) * a 5 - lam * (U 12 + U 13 + U 14) * a 5 +
        lam * ((U 12 + U 13 + U 14) * a 3 - lam * (U 11 + U 12 + U 13) * a 3) +
        lam ^ 2 * ((U 11 + U 12 + U 13) * a 0 - lam * (U 11 + U 12) * a 0) = 0 := by
      linear_combination eq6 + lam * eq9 + lam ^ 2 * eq15
    have hnot_hi0 : ¬ (U 11 = 0 ∧ U 12 = 0 ∧ U 13 = 0 ∧ U 14 = 0 ∧ U 6 = 0) := by
      rintro ⟨h11, h12, h13, h14, h6⟩
      have h5 : U 5 = 0 := by rw [h11, h12] at eq25; linear_combination eq25
      have h7 : U 7 = 0 := by rw [h13, h14] at eq23; linear_combination eq23
      have h8 : U 8 = 0 := by rw [h5] at eq21; linear_combination eq21
      have h9 : U 9 = 0 := by rw [h6] at eq20; linear_combination eq20
      have h10 : U 10 = 0 := by rw [h8] at eq18; linear_combination eq18
      have h0 : U 0 = 0 := by rw [h11, h12, h13, h14] at eq5; linear_combination eq5
      have h4 : U 4 = 0 := by rw [h11, h12, h13] at eq15; linear_combination eq15
      have h1 : U 1 = 0 := by rw [h4, h11, h12, h13, h14] at eq9; linear_combination eq9
      have h2 : U 2 = 0 := by rw [h11, h12, h13, h14] at eq12; linear_combination eq12
      have h3 : U 3 = 0 := by rw [h11, h12, h13, h14] at eq14; linear_combination eq14
      apply hU_ne; funext r; fin_cases r <;> assumption
    have hlam0 : lam ≠ 0 := by
      intro h0; subst h0
      have h14 : U 14 = 0 := (mul_eq_zero.mp (by linear_combination eq16)).resolve_right (mul_ne_zero hμ0 hg0)
      have h13 : U 13 = 0 := (mul_eq_zero.mp (by linear_combination eq17)).resolve_right (mul_ne_zero hμ0 hg0)
      have h12 : U 12 = 0 := (mul_eq_zero.mp (by linear_combination eq19)).resolve_right (mul_ne_zero hμ0 hg0)
      have h11 : U 11 = 0 := (mul_eq_zero.mp (by linear_combination eq22)).resolve_right (mul_ne_zero hμ0 hg0)
      have h6 : U 6 = 0 := by rw [h13] at eq24; linear_combination eq24
      exact hnot_hi0 ⟨h11, h12, h13, h14, h6⟩
    have hQ2_U6 : (lam ^ 2 + μ) * U 6 = 0 := by
      have h1 : g 0 * (U 13 * μ - lam * (U 12 * μ)) = lam * U 9 := by linear_combination eq17
      have h2 : U 13 * g 0 - lam * (U 12 * g 0) = -U 6 := by linear_combination eq24
      linear_combination -h1 + μ * h2 - lam * eq20
    have hU11_14 : U 11 * μ = lam * U 14 := mul_right_cancel₀ hg0 (by linear_combination eq22)
    by_cases hQ2 : lam ^ 2 + μ = 0
    · -- **CASE 2 (`lam ^ 2 + μ = 0`):**
      have hμ_eq : μ = -(lam ^ 2) := eq_neg_of_add_eq_zero_right hQ2
      have hlin1 : (U 12 + U 13) * lam + U 14 * (lam - 1) = 0 := by
        have h1 : (U 12 * μ - lam * U 11 * μ) * g 0 = lam * U 7 := by linear_combination eq19
        have h2 : U 7 = (lam * U 13 - U 14) * g 0 := by linear_combination eq23
        rw [h2, hμ_eq] at h1
        have h11' : U 11 * (-(lam ^ 2)) = lam * U 14 := by rwa [hμ_eq] at hU11_14
        have h3 : -(g 0 * lam) * ((U 12 + U 13) * lam + U 14 * (lam - 1)) = 0 := by
          linear_combination h1 + g 0 * lam * h11'
        exact (mul_eq_zero.mp h3).resolve_left (neg_ne_zero.mpr (mul_ne_zero hg0 hlam0))
      have hlin2 : (U 12 + U 13) * lam + 2 * U 14 * (lam - 1) = 0 := by
        have h1 : lam ^ 3 * U 5 = (U 14 * (1 - lam) - lam * U 13) * (μ * g 0) := by
          linear_combination -eq16 - lam * eq18 - lam ^ 2 * eq21
        have h2 : U 5 = ((lam - 1) * U 11 - U 12) * g 0 := by linear_combination eq25
        rw [h2, hμ_eq] at h1
        have h11' : U 11 * (-(lam ^ 2)) = lam * U 14 := by rwa [hμ_eq] at hU11_14
        have h3 : -(g 0 * lam ^ 2) * ((U 12 + U 13) * lam + 2 * U 14 * (lam - 1)) = 0 := by
          linear_combination h1 + g 0 * lam * (lam - 1) * h11'
        exact (mul_eq_zero.mp h3).resolve_left (neg_ne_zero.mpr (mul_ne_zero hg0 (pow_ne_zero 2 hlam0)))
      by_cases hlam1 : lam = 1
      · -- **`lam = 1, μ = -1` (`g 0 + g 3 = 0`):**
        subst hlam1
        have hμ_m1 : μ = -1 := by rw [hμ_eq]; ring
        have hg03 : g 0 + g 3 = 0 := by rw [hg3_eq, hμ_m1]; ring
        have hU11_eq : U 11 = -U 14 := by rw [hμ_m1] at hU11_14; linear_combination -hU11_14
        have hU12_eq : U 12 = -U 13 := by linear_combination hlin1
        right; right; right
        refine ⟨hg03, ?_⟩
        simp only [hU11_eq, hU12_eq, one_mul, one_pow] at eq2 eq3 eq4 eq10 eq11 eq13 eq_e0 eq_e2 eq_e3 eq_e14
        by_cases h14 : U 14 = 0
        · left
          have h13_ne : U 13 ≠ 0 := by
            intro h13
            have h6 : U 6 = 0 := by rw [hU12_eq, h13, neg_zero] at eq24; linear_combination eq24
            exact hnot_hi0 ⟨by rw [hU11_eq, h14, neg_zero], by rw [hU12_eq, h13, neg_zero], h13, h14, h6⟩
          rw [h14] at eq2 eq4 eq10 eq_e2 eq_e14
          have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination eq2 : U 13 * c 1 = 0)).resolve_left h13_ne
          have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination eq4 : U 13 * c 2 = 0)).resolve_left h13_ne
          have ha2 : a 2 = 0 := (mul_eq_zero.mp (by linear_combination -eq10 : U 13 * a 2 = 0)).resolve_left h13_ne
          have ha05 : a 0 + a 5 = 0 :=
            (mul_eq_zero.mp (by linear_combination eq_e14 : U 13 * (a 0 + a 5) = 0)).resolve_left h13_ne
          have ha145 : a 1 - a 4 = a 5 :=
            sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination eq_e2 : U 13 * (a 1 - a 4 - a 5) = 0)).resolve_left h13_ne)
          exact ⟨hc1, hc2, ha2, ha05, ha145⟩
        · right
          have ha05 : a 0 = a 5 :=
            sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination eq10 - eq13 : U 14 * (a 0 - a 5) = 0)).resolve_left h14)
          have hc03 : c 0 + c 3 = 0 :=
            (mul_eq_zero.mp (by linear_combination eq_e0 : U 14 * (c 0 + c 3) = 0)).resolve_left h14
          have ha145 : a 1 + a 4 + 2 * a 5 = 0 :=
            (mul_eq_zero.mp (by linear_combination -eq11 - 2 * eq10 : U 14 * (a 1 + a 4 + 2 * a 5) = 0)).resolve_left h14
          let t : K := U 13 / U 14
          have h13_t : U 13 = t * U 14 := by dsimp only [t]; field_simp [h14]
          rw [h13_t] at eq2 eq3 eq4 eq10 eq_e14
          refine ⟨ha05, hc03, ha145, t, ?_, ?_, ?_, ?_, ?_⟩
          · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -eq2 : U 14 * (c 0 - t * c 1) = 0)).resolve_left h14)
          · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -eq4 : U 14 * (c 3 - t * c 2) = 0)).resolve_left h14)
          · exact (mul_eq_zero.mp (by linear_combination -eq3 : U 14 * (t * (c 1 + c 2)) = 0)).resolve_left h14
          · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -eq10 : U 14 * (a 5 - -(t * a 2)) = 0)).resolve_left h14)
          · rw [ha05] at eq_e14
            have h2 : (2 * U 14) * (a 3 - -(t * a 5)) = 0 := by linear_combination eq_e14
            exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) h14))
      · -- **`lam ≠ 1` (`lam ^ 2 + μ = 0`):** exact generic Branch 2!
        right; left
        have hU14_0 : U 14 = 0 :=
          (mul_eq_zero.mp (by linear_combination hlin2 - hlin1)).resolve_right (sub_ne_zero.mpr hlam1)
        have hU11_0 : U 11 = 0 :=
          (mul_eq_zero.mp (by rw [hU14_0, mul_zero] at hU11_14; exact hU11_14)).resolve_right hμ0
        have hU12_13 : U 12 + U 13 = 0 :=
          (mul_eq_zero.mp (by rw [hU14_0] at hlin1; linear_combination hlin1)).resolve_right hlam0
        have hU13_eq : U 13 = -U 12 := eq_neg_of_add_eq_zero_right hU12_13
        have hU12_ne : U 12 ≠ 0 := by
          intro h12
          have h13 : U 13 = 0 := by rw [hU13_eq, h12, neg_zero]
          have h6 : U 6 = 0 := by rw [h12, h13] at eq24; linear_combination eq24
          exact hnot_hi0 ⟨hU11_0, h12, h13, hU14_0, h6⟩
        simp only [hU11_0, hU14_0, hU13_eq] at eq2 eq4 eq13 eq_e14 eq_e2 eq_e3
        have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination -eq2)).resolve_left hU12_ne
        have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination -eq4)).resolve_left (mul_ne_zero hlam0 hU12_ne)
        have ha2 : a 2 = 0 := (mul_eq_zero.mp (by linear_combination eq13)).resolve_left hU12_ne
        have ha5_eq : a 5 = -(a 0 * lam ^ 3) := by
          have h : U 12 * (a 5 + a 0 * lam ^ 3) = 0 := by linear_combination -eq_e14
          exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hU12_ne)
        have ha41_eq : a 4 - a 1 = a 0 * lam := by
          have h : U 12 * lam * ((a 4 - a 1) - a 0 * lam) = 0 := by linear_combination -eq_e3
          exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hU12_ne hlam0))
        have ha0 : a 0 = 0 := by
          have h : U 12 * ((a 4 - a 1) * lam + a 5) = 0 := by linear_combination eq_e2
          have h' : (a 4 - a 1) * lam + a 5 = 0 := (mul_eq_zero.mp h).resolve_left hU12_ne
          rw [ha41_eq, ha5_eq] at h'
          have h'' : a 0 * lam ^ 2 * (1 - lam) = 0 := by linear_combination h'
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h'').resolve_right
            (sub_ne_zero.mpr (Ne.symm hlam1)))).resolve_right (pow_ne_zero 2 hlam0)
        have ha5 : a 5 = 0 := by rw [ha5_eq, ha0]; ring
        have ha14 : a 1 = a 4 := by rw [ha0, zero_mul] at ha41_eq; exact (sub_eq_zero.mp ha41_eq).symm
        exact ⟨hc1, hc2, ha0, ha2, ha5, ha14⟩
    · -- **CASE 1 & 3 (`lam ^ 2 + μ ≠ 0` ⇒ `U 6 = U 9 = 0`):**
      have hU6_0 : U 6 = 0 := (mul_eq_zero.mp hQ2_U6).resolve_left hQ2
      have hU13_eq : U 13 = lam * U 12 :=
        mul_right_cancel₀ hg0 (by rw [hU6_0] at eq24; linear_combination eq24)
      have hU7_eq : U 7 = (lam ^ 2 * U 12 - U 14) * g 0 := by
        rw [hU13_eq] at eq23; linear_combination eq23
      have hU5_eq : U 5 = ((lam - 1) * U 11 - U 12) * g 0 := by linear_combination eq25
      have hU12_rel : (lam ^ 3 - μ) * U 12 = lam * (1 - lam) * U 14 := by
        have h1 : U 12 * (μ * g 0) = lam * (U 7 + U 11 * (μ * g 0)) := eq19
        rw [hU7_eq] at h1
        have h2 : g 0 * ((lam ^ 3 - μ) * U 12 - lam * (1 - lam) * U 14) = 0 := by
          linear_combination -h1 - lam * g 0 * hU11_14
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hg0)
      by_cases hlam1 : lam = 1
      · -- **CASE 1 (`lam = 1`):**
        subst hlam1
        by_cases hμ1 : μ = 1
        · -- **`μ = 1` (`g 0 = g 3`):** exact codim-6 `(U 13, U 14)` locus!
          have hg03 : g 0 = g 3 := by rw [hg3_eq, hμ1, one_mul]
          have hU11_eq : U 11 = U 14 := by rw [hμ1] at hU11_14; linear_combination hU11_14
          have hU12_eq : U 12 = U 13 := by rw [one_mul] at hU13_eq; exact hU13_eq.symm
          have h1314_nz : U 13 ≠ 0 ∨ U 14 ≠ 0 := by
            by_contra hall; push Not at hall
            exact hnot_hi0 ⟨by rw [hU11_eq, hall.2], by rw [hU12_eq, hall.1], hall.1, hall.2, hU6_0⟩
          simp only [hU11_eq, hU12_eq, one_mul, one_pow] at eq2 eq3 eq4 eq10 eq11 eq13 eq_e0 eq_e2 eq_e14
          have ha05 : a 0 = a 5 := by
            rcases h1314_nz with h13 | h14
            · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination eq_e14 : U 13 * (a 0 - a 5) = 0)).resolve_left h13)
            · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -eq10 - eq13 : U 14 * (a 0 - a 5) = 0)).resolve_left h14)
          right; right; left
          refine ⟨hg03, ha05, U 13, U 14, h1314_nz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · linear_combination -eq2
          · linear_combination eq3
          · linear_combination eq4
          · linear_combination -eq_e0
          · linear_combination -eq10
          · linear_combination -eq11
          · linear_combination -eq_e2
        · -- **`μ ≠ 1, lam = 1`:** exact generic Branch 1!
          left
          have hD : (1 : K) ^ 3 - μ ≠ 0 := fun h ↦ hμ1 (by linear_combination -h)
          have hU12_0 : U 12 = 0 :=
            (mul_eq_zero.mp (by rw [sub_self, mul_zero, zero_mul] at hU12_rel; exact hU12_rel)).resolve_left hD
          have hU13_0 : U 13 = 0 := by rw [hU13_eq, hU12_0, mul_zero]
          have hU14_ne : U 14 ≠ 0 := fun h14 ↦
            hnot_hi0 ⟨(mul_eq_zero.mp (by rw [h14, mul_zero] at hU11_14; exact hU11_14)).resolve_right hμ0,
              hU12_0, hU13_0, h14, hU6_0⟩
          have hU11_ne : U 11 ≠ 0 := fun h11 ↦
            hU14_ne (by rw [h11, zero_mul, one_mul] at hU11_14; exact hU11_14.symm)
          have hU14_eq : U 14 = U 11 * μ := by linear_combination -hU11_14
          simp only [hU12_0, hU13_0, hU14_eq] at eq2 eq4 eq10 eq11 eq13 eq_e14 eq_e2
          have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination eq2)).resolve_left hU11_ne
          have hc3 : c 3 = 0 := (mul_eq_zero.mp (by linear_combination -eq4)).resolve_left (mul_ne_zero hU11_ne hμ0)
          have ha5 : a 5 = 0 := (mul_eq_zero.mp (by linear_combination eq10)).resolve_left hU11_ne
          have ha0 : a 0 = 0 := (mul_eq_zero.mp (by linear_combination -eq13)).resolve_left (mul_ne_zero hU11_ne hμ0)
          have ha3 : a 3 = 0 := by
            have h : U 11 * (μ - 1) * a 3 = 0 := by linear_combination eq_e14
            exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hU11_ne (sub_ne_zero.mpr hμ1))
          have ha1 : a 1 = 0 := by
            rw [ha3, ha5] at eq_e2
            have h : U 11 * μ * a 1 = 0 := by linear_combination eq_e2
            exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hU11_ne hμ0)
          have ha4 : a 4 = 0 := by
            rw [ha1] at eq11
            exact (mul_eq_zero.mp (by linear_combination eq11)).resolve_left hU11_ne
          exact ⟨hc0, hc3, ha0, ha1, ha3, ha4, ha5⟩
      · -- **CASE 3 (`lam ≠ 1` and `lam ^ 2 + μ ≠ 0`):** ALWAYS forces `c = 0 ∧ a = 0` (generic Branch 1)!
        left
        have hlam1_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
        have hU14_ne : U 14 ≠ 0 := by
          intro h14
          have h11 : U 11 = 0 := (mul_eq_zero.mp (by rw [h14, mul_zero] at hU11_14; exact hU11_14)).resolve_right hμ0
          by_cases hD0 : lam ^ 3 - μ = 0
          · have h12_eq : -(U 12 * g 0 * lam ^ 2 * (lam - μ)) = 0 := by
              have h1 : lam ^ 3 * U 5 + lam * (U 13 * (μ * g 0)) = 0 := by
                rw [h14] at eq16; linear_combination -eq16 - lam * eq18 - lam ^ 2 * eq21
              rw [hU5_eq, hU13_eq, h11] at h1; linear_combination h1
            have hlm : lam - μ ≠ 0 := fun hl ↦ by
              have hl' : lam = μ := sub_eq_zero.mp hl
              rw [hl'] at hD0
              have h : μ * ((μ - 1) * (μ + 1)) = 0 := by linear_combination hD0
              rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hμ0) with h1' | hm1'
              · exact hlam1 (hl'.trans (sub_eq_zero.mp h1'))
              · exact hQ2 (by rw [hl']; linear_combination μ * hm1')
            have h12 : U 12 = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h12_eq)).resolve_right hlm)).resolve_right
                (pow_ne_zero 2 hlam0))).resolve_right hg0
            have h13 : U 13 = 0 := by rw [hU13_eq, h12, mul_zero]
            exact hnot_hi0 ⟨h11, h12, h13, h14, hU6_0⟩
          · have h12 : U 12 = 0 :=
              (mul_eq_zero.mp (by rw [h14, mul_zero] at hU12_rel; exact hU12_rel)).resolve_left hD0
            have h13 : U 13 = 0 := by rw [hU13_eq, h12, mul_zero]
            exact hnot_hi0 ⟨h11, h12, h13, h14, hU6_0⟩
        have hlam7_eq : lam ^ 7 - μ ^ 3 = 0 := by
          have h1 : lam ^ 3 * U 5 + lam * (U 13 * (μ * g 0)) + (lam - 1) * (U 14 * (μ * g 0)) = 0 := by
            linear_combination -eq16 - lam * eq18 - lam ^ 2 * eq21
          rw [hU5_eq, hU13_eq] at h1
          have h1'' : lam ^ 3 * ((lam - 1) * U 11 - U 12) + lam ^ 2 * μ * U 12 +
              (lam - 1) * μ * U 14 = 0 :=
            (mul_eq_zero.mp (by linear_combination h1 :
              g 0 * (lam ^ 3 * ((lam - 1) * U 11 - U 12) + lam ^ 2 * μ * U 12 +
                (lam - 1) * μ * U 14) = 0)).resolve_left hg0
          have h4 : ((lam - 1) * (lam ^ 7 - μ ^ 3)) * U 14 = 0 := by
            linear_combination (lam ^ 3 - μ) * μ * h1'' -
              lam ^ 3 * (lam - 1) * (lam ^ 3 - μ) * hU11_14 +
              (lam ^ 3 - lam ^ 2 * μ) * μ * hU12_rel
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h4).resolve_right hU14_ne)).resolve_left hlam1_sub
        have hD_ne : lam ^ 3 - μ ≠ 0 := by
          intro hD
          have hD' : μ = lam ^ 3 := (sub_eq_zero.mp hD).symm
          have h2 : lam ^ 7 * (1 - lam ^ 2) = 0 := by
            have : lam ^ 7 - (lam ^ 3) ^ 3 = 0 := hD' ▸ hlam7_eq
            linear_combination this
          have h12 : (1 - lam) * (1 + lam) = 0 := by
            linear_combination (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 7 hlam0)
          rcases mul_eq_zero.mp h12 with h | h
          · exact hlam1_sub (by linear_combination -h)
          · have hlm1 : lam = -1 := by linear_combination h
            exact hQ2 (by rw [hD', hlm1]; ring)
        let t : K := U 14 / (μ * (lam ^ 3 - μ))
        have ht_ne : t ≠ 0 := div_ne_zero hU14_ne (mul_ne_zero hμ0 hD_ne)
        have hU14_t : U 14 = t * (μ * (lam ^ 3 - μ)) := by dsimp only [t]; field_simp [hμ0, hD_ne]
        have hU11_t : U 11 = t * (lam * (lam ^ 3 - μ)) := by
          apply mul_right_cancel₀ hμ0; rw [hU11_14, hU14_t]; ring
        have hU12_t : U 12 = t * (lam * μ * (1 - lam)) := by
          apply mul_left_cancel₀ hD_ne; rw [hU12_rel, hU14_t]; ring
        have hU13_t : U 13 = t * (lam ^ 2 * μ * (1 - lam)) := by rw [hU13_eq, hU12_t]; ring
        have hc_r0 : lam * (lam ^ 3 - μ) * c 0 + μ ^ 2 * (lam - 1) * c 1 = 0 := by
          rw [hU11_t, hU12_t, hU13_t, hU14_t] at eq2
          exact (mul_eq_zero.mp (by linear_combination eq2 :
            t * (lam * (lam ^ 3 - μ) * c 0 + μ ^ 2 * (lam - 1) * c 1) = 0)).resolve_left ht_ne
        have hc_r1 : -lam ^ 4 * c 1 + μ ^ 2 * c 2 = 0 := by
          rw [hU11_t, hU12_t, hU13_t, hU14_t] at eq3
          exact (mul_eq_zero.mp (by linear_combination eq3 :
            t * (lam - 1) * (-lam ^ 4 * c 1 + μ ^ 2 * c 2) = 0)).resolve_left (mul_ne_zero ht_ne hlam1_sub)
        have hc_r2 : -lam ^ 4 * (lam - 1) * c 2 - lam * μ * (lam ^ 3 - μ) * c 3 = 0 := by
          rw [hU11_t, hU12_t, hU13_t, hU14_t] at eq4
          exact (mul_eq_zero.mp (by linear_combination eq4 :
            t * (-lam ^ 4 * (lam - 1) * c 2 - lam * μ * (lam ^ 3 - μ) * c 3) = 0)).resolve_left ht_ne
        have hc_r3 : (-lam ^ 5 + lam * μ ^ 2 + lam * μ - μ ^ 2) * c 0 -
            lam * (lam ^ 5 - lam ^ 4 * μ - lam ^ 4 + μ ^ 2) * c 3 = 0 := by
          rw [hU11_t, hU12_t, hU13_t, hU14_t] at eq_e0
          exact (mul_eq_zero.mp (by linear_combination eq_e0 :
            t * ((-lam ^ 5 + lam * μ ^ 2 + lam * μ - μ ^ 2) * c 0 -
              lam * (lam ^ 5 - lam ^ 4 * μ - lam ^ 4 + μ ^ 2) * c 3) = 0)).resolve_left ht_ne
        have ha_r0 : μ ^ 2 * (lam - 1) * a 2 + lam * (lam ^ 3 - μ) * a 5 = 0 := by
          simp only [hU11_t, hU13_t, hU14_t] at eq10
          exact (mul_eq_zero.mp (by linear_combination eq10 :
            t * (μ ^ 2 * (lam - 1) * a 2 + lam * (lam ^ 3 - μ) * a 5) = 0)).resolve_left ht_ne
        have ha_r1 : -lam * μ * (lam ^ 3 - μ) * a 1 + lam * (lam ^ 3 - μ) * a 4 = 0 := by
          simp only [hU11_t, hU12_t, hU13_t, hU14_t] at eq11
          exact (mul_eq_zero.mp (by linear_combination eq11 :
            t * (-lam * μ * (lam ^ 3 - μ) * a 1 + lam * (lam ^ 3 - μ) * a 4) = 0)).resolve_left ht_ne
        have ha_r2 : -lam * μ * (lam ^ 3 - μ) * a 0 - lam ^ 4 * (lam - 1) * a 2 = 0 := by
          simp only [hU11_t, hU12_t, hU14_t] at eq13
          exact (mul_eq_zero.mp (by linear_combination eq13 :
            t * (-lam * μ * (lam ^ 3 - μ) * a 0 - lam ^ 4 * (lam - 1) * a 2) = 0)).resolve_left ht_ne
        have ha_r3 : lam * μ * (lam ^ 4 - μ) * a 1 + lam ^ 2 * (lam ^ 3 - μ) * a 3 +
            μ ^ 2 * (lam - 1) * a 4 - lam * (lam ^ 4 - μ) * a 5 = 0 := by
          simp only [hU11_t, hU12_t, hU13_t, hU14_t] at eq_e2
          exact (mul_eq_zero.mp (by linear_combination eq_e2 :
            t * (lam * μ * (lam ^ 4 - μ) * a 1 + lam ^ 2 * (lam ^ 3 - μ) * a 3 +
              μ ^ 2 * (lam - 1) * a 4 - lam * (lam ^ 4 - μ) * a 5) = 0)).resolve_left ht_ne
        have ha_r4 : lam * μ * (lam ^ 4 - μ) * a 0 - lam ^ 5 * (lam - 1) * a 1 -
            lam * μ * (lam ^ 3 - μ) * a 3 - lam * (lam ^ 4 - μ) * a 4 = 0 := by
          simp only [hU11_t, hU12_t, hU13_t, hU14_t] at eq_e3
          exact (mul_eq_zero.mp (by linear_combination eq_e3 :
            t * (lam * μ * (lam ^ 4 - μ) * a 0 - lam ^ 5 * (lam - 1) * a 1 -
              lam * μ * (lam ^ 3 - μ) * a 3 - lam * (lam ^ 4 - μ) * a 4) = 0)).resolve_left ht_ne
        have ha_r5 : -lam ^ 6 * (lam - 1) * a 0 - lam * (lam - μ) * (lam ^ 4 - μ) * a 3 +
            μ ^ 2 * (lam - 1) * a 5 = 0 := by
          simp only [hU11_t, hU12_t, hU13_t, hU14_t] at eq_e14
          exact (mul_eq_zero.mp (by linear_combination eq_e14 :
            t * (-lam ^ 6 * (lam - 1) * a 0 - lam * (lam - μ) * (lam ^ 4 - μ) * a 3 +
              μ ^ 2 * (lam - 1) * a 5) = 0)).resolve_left ht_ne
        have ha4_eq : a 4 = μ * a 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination ha_r1 :
            (lam * (lam ^ 3 - μ)) * (a 4 - μ * a 1) = 0)).resolve_left (mul_ne_zero hlam0 hD_ne))
        by_cases hμ1 : μ = 1
        · -- **`μ = 1, lam^7 = 1, lam ≠ 1`:** two 3-line integer Bézouts (`= 7 ≠ 0`)!
          have hf6 : lam ^ 6 + lam ^ 5 + lam ^ 4 + lam ^ 3 + lam ^ 2 + lam + 1 = 0 := by
            rw [hμ1] at hlam7_eq
            exact (mul_eq_zero.mp (by linear_combination hlam7_eq :
              (lam - 1) * (lam ^ 6 + lam ^ 5 + lam ^ 4 + lam ^ 3 + lam ^ 2 + lam + 1) = 0)).resolve_left hlam1_sub
          have hpc : μ ^ 3 * ((μ ^ 4 + μ ^ 3) + (-μ ^ 4 - μ ^ 3) * lam + μ ^ 2 * lam ^ 2 +
              μ ^ 2 * lam ^ 5 + (-μ - 1) * lam ^ 6) * (lam - 1) * c 2 = 0 := by
            linear_combination
              (lam ^ 5 * μ * (lam ^ 3 - μ)) * hc_r3
              - (-lam ^ 5 + lam * μ ^ 2 + lam * μ - μ ^ 2) * (lam ^ 4 * μ) * hc_r0
              - (-lam ^ 5 + lam * μ ^ 2 + lam * μ - μ ^ 2) * (μ ^ 3 * (lam - 1)) * hc_r1
              - lam ^ 5 * (lam ^ 5 - lam ^ 4 * μ - lam ^ 4 + μ ^ 2) * hc_r2
              - (lam ^ 7 + lam ^ 6 * (-μ - 1) + lam ^ 2 * μ ^ 2 + μ ^ 3) * (lam - 1) * c 2 * hlam7_eq
          have hpc1_ne : -2 * lam ^ 5 - lam ^ 4 - lam ^ 3 - lam ^ 2 - 2 ≠ 0 := fun hp ↦ by
            have h7 : (7 : K) = 0 := by
              linear_combination (3 * lam ^ 5 - lam ^ 4 - 5 * lam ^ 3 - 2 * lam ^ 2 + lam - 3) * hp +
                (6 * lam ^ 4 - 5 * lam ^ 3 - 9 * lam ^ 2 + lam + 1) * hf6
            norm_num at h7
          have hc2 : c 2 = 0 := by
            rw [hμ1] at hpc
            have h : (lam - 1) ^ 2 * (-2 * lam ^ 5 - lam ^ 4 - lam ^ 3 - lam ^ 2 - 2) * c 2 = 0 := by
              linear_combination hpc
            exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (pow_ne_zero 2 hlam1_sub) hpc1_ne)
          have hc1 : c 1 = 0 := by
            rw [hc2, mul_zero, add_zero] at hc_r1
            exact (mul_eq_zero.mp hc_r1).resolve_left (neg_ne_zero.mpr (pow_ne_zero 4 hlam0))
          have hc0 : c 0 = 0 := by
            rw [hc1, mul_zero, add_zero] at hc_r0
            exact (mul_eq_zero.mp hc_r0).resolve_left (mul_ne_zero hlam0 hD_ne)
          have hc3 : c 3 = 0 := by
            rw [hc2, mul_zero, zero_sub] at hc_r2
            exact (mul_eq_zero.mp (neg_eq_zero.mp hc_r2)).resolve_left (mul_ne_zero (mul_ne_zero hlam0 hμ0) hD_ne)
          have he3 : lam * μ * (lam ^ 3 - μ) * (lam ^ 5 + lam * μ ^ 2 - lam * μ - μ ^ 2) * a 1 +
              lam * μ ^ 2 * (lam - 1) * (lam ^ 4 - μ) * a 2 + lam ^ 3 * (lam ^ 3 - μ) ^ 2 * a 3 = 0 := by
            linear_combination lam * (lam ^ 3 - μ) * ha_r3 + lam * (lam ^ 4 - μ) * ha_r0 - μ ^ 2 * (lam - 1) * ha_r1
          have he4 : -lam ^ 2 * μ * (lam ^ 3 - μ) * (lam ^ 5 + lam ^ 4 * μ - lam ^ 4 - μ ^ 2) * a 1 -
              lam ^ 5 * μ * (lam - 1) * (lam ^ 4 - μ) * a 2 - lam ^ 2 * μ ^ 2 * (lam ^ 3 - μ) ^ 2 * a 3 = 0 := by
            linear_combination lam * μ * (lam ^ 3 - μ) * ha_r4 + lam * μ * (lam ^ 4 - μ) * ha_r2 + lam * μ * (lam ^ 4 - μ) * ha_r1
          have he5 : (lam - 1) ^ 2 * (lam ^ 10 - μ ^ 5) * a 2 -
              lam ^ 2 * μ * (lam - μ) * (lam ^ 3 - μ) * (lam ^ 4 - μ) * a 3 = 0 := by
            linear_combination lam * μ * (lam ^ 3 - μ) * ha_r5 - lam ^ 6 * (lam - 1) * ha_r2 - μ ^ 3 * (lam - 1) * ha_r0
          have he34 : (-lam ^ 2 * μ * (lam - 1) * (lam ^ 3 - μ) * (lam ^ 4 - μ) * (lam ^ 5 - μ ^ 2)) * a 2 +
              (lam ^ 2 * (lam ^ 3 - μ) ^ 2 * (lam ^ 7 + lam ^ 6 * μ - lam ^ 6 - lam ^ 5 * μ ^ 2 -
                lam ^ 2 * μ ^ 2 - lam * μ ^ 4 + lam * μ ^ 3 + μ ^ 4)) * a 3 = 0 := by
            linear_combination lam * (lam ^ 5 + lam ^ 4 * μ - lam ^ 4 - μ ^ 2) * he3 +
              (lam ^ 5 + lam * μ ^ 2 - lam * μ - μ ^ 2) * he4
          have hpa_full : (-lam ^ 2 * (lam - 1) * (lam ^ 3 - μ) ^ 2) *
              (μ ^ 5 * (μ ^ 3 + (-μ ^ 4 + μ ^ 3 - μ ^ 2) * lam +
                (μ ^ 4 - 3 * μ ^ 3 - 3 * μ ^ 2 + μ) * lam ^ 2 +
                (-μ ^ 3 + μ ^ 2 - μ) * lam ^ 3 + μ ^ 2 * lam ^ 4 +
                (-2 * μ ^ 2 + 3 * μ + 1) * lam ^ 5 + (μ ^ 2 + 3 * μ - 2) * lam ^ 6)) * a 2 = 0 := by
            linear_combination
              (-lam ^ 2 * μ * (lam - μ) * (lam ^ 3 - μ) * (lam ^ 4 - μ)) * he34
              - (lam ^ 2 * (lam ^ 3 - μ) ^ 2 * (lam ^ 7 + lam ^ 6 * μ - lam ^ 6 - lam ^ 5 * μ ^ 2 -
                  lam ^ 2 * μ ^ 2 - lam * μ ^ 4 + lam * μ ^ 3 + μ ^ 4)) * he5
              - (-lam ^ 2 * (lam - 1) * (lam ^ 3 - μ) ^ 2) *
                (lam ^ 11 + lam ^ 10 * (μ - 2) + lam ^ 9 * (-2 * μ ^ 2 - μ + 1) +
                  lam ^ 8 * (μ ^ 3 + μ ^ 2) - lam ^ 6 * μ ^ 2 +
                  lam ^ 5 * (-μ ^ 4 + 3 * μ ^ 3 + μ ^ 2) + lam ^ 4 * μ ^ 4 +
                  lam ^ 3 * (-μ ^ 5 - 2 * μ ^ 3) + lam ^ 2 * (-2 * μ ^ 5 - μ ^ 4 + μ ^ 3) +
                  lam * (μ ^ 6 - μ ^ 4) - μ ^ 6 + μ ^ 5) * a 2 * hlam7_eq
          have hpa1_ne : 2 * lam ^ 5 + 4 * lam ^ 4 + 5 * lam ^ 3 + 4 * lam ^ 2 - 1 ≠ 0 := fun hp ↦ by
            have h7 : (7 : K) = 0 := by
              linear_combination (6 * lam ^ 5 + 2 * lam ^ 4 + 3 * lam ^ 3 + 3 * lam ^ 2 + 3 * lam + 4) * hp +
                (-12 * lam ^ 4 - 16 * lam ^ 3 - 16 * lam ^ 2 - 8 * lam + 11) * hf6
            norm_num at h7
          have ha2 : a 2 = 0 := by
            rw [hμ1] at hpa_full
            have h : (-lam ^ 2 * (lam - 1) ^ 2 * (lam ^ 3 - 1) ^ 2 *
                (2 * lam ^ 5 + 4 * lam ^ 4 + 5 * lam ^ 3 + 4 * lam ^ 2 - 1)) * a 2 = 0 := by
              linear_combination hpa_full
            exact (mul_eq_zero.mp h).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hlam0))
                (pow_ne_zero 2 hlam1_sub)) (pow_ne_zero 2 (hμ1 ▸ hD_ne))) hpa1_ne)
          have ha5 : a 5 = 0 := by
            rw [ha2, mul_zero, zero_add] at ha_r0
            exact (mul_eq_zero.mp ha_r0).resolve_left (mul_ne_zero hlam0 hD_ne)
          have ha0 : a 0 = 0 := by
            rw [ha2, mul_zero, sub_zero] at ha_r2
            exact (mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination ha_r2 :
              -(lam * μ * (lam ^ 3 - μ) * a 0) = 0))).resolve_left (mul_ne_zero (mul_ne_zero hlam0 hμ0) hD_ne)
          have hE4_ne : lam ^ 4 - 1 ≠ 0 := fun h4 ↦ by
            have h3 : lam ^ 3 - 1 = 0 := by
              rw [hμ1] at hlam7_eq
              have h : lam ^ 4 * (lam ^ 3 - 1) + (lam ^ 4 - 1) = 0 := by linear_combination hlam7_eq
              rw [h4, add_zero] at h
              exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 hlam0)
            exact (hμ1 ▸ hD_ne) h3
          have ha3 : a 3 = 0 := by
            rw [ha2, hμ1, mul_zero, zero_sub] at he5
            exact (mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination he5 :
              -(lam ^ 2 * (lam - 1) * (lam ^ 3 - 1) * (lam ^ 4 - 1) * a 3) = 0))).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam0) hlam1_sub) (hμ1 ▸ hD_ne)) hE4_ne)
          have ha1 : a 1 = 0 := by
            rw [ha2, ha3, hμ1, mul_zero, mul_zero, add_zero, add_zero] at he3
            have h5_ne : lam ^ 5 - 1 ≠ 0 := fun h5 ↦ by
              rw [hμ1] at hlam7_eq
              have h2 : lam ^ 2 - 1 = 0 := by
                have h : lam ^ 5 * (lam ^ 2 - 1) + (lam ^ 5 - 1) = 0 := by linear_combination hlam7_eq
                rw [h5, add_zero] at h
                exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 5 hlam0)
              have hlp1 : lam = -1 := by
                have h : (lam - 1) * (lam + 1) = 0 := by linear_combination h2
                exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hlam1_sub)
              rw [hlp1] at hlam7_eq; norm_num at hlam7_eq
            have h : (lam * (lam ^ 3 - 1) * (lam ^ 5 - 1)) * a 1 = 0 := by linear_combination he3
            exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero hlam0 (hμ1 ▸ hD_ne)) h5_ne)
          have ha4 : a 4 = 0 := by rw [ha4_eq, ha1, mul_zero]
          exact ⟨hc0, hc3, ha0, ha1, ha3, ha4, ha5⟩
        · by_cases hμm1 : μ = -1
          · -- **`μ = -1, lam^7 = -1, lam ≠ -1`:** two 3-line integer Bézouts (`= 1` and `= 13 ≠ 0`)!
            have hlp1_ne : lam + 1 ≠ 0 := fun h ↦ hQ2 (by rw [hμm1]; linear_combination (lam - 1) * h)
            have hf6 : lam ^ 6 - lam ^ 5 + lam ^ 4 - lam ^ 3 + lam ^ 2 - lam + 1 = 0 := by
              rw [hμm1] at hlam7_eq
              exact (mul_eq_zero.mp (by linear_combination hlam7_eq :
                (lam + 1) * (lam ^ 6 - lam ^ 5 + lam ^ 4 - lam ^ 3 + lam ^ 2 - lam + 1) = 0)).resolve_left hlp1_ne
            have hpc : μ ^ 3 * ((μ ^ 4 + μ ^ 3) + (-μ ^ 4 - μ ^ 3) * lam + μ ^ 2 * lam ^ 2 +
                μ ^ 2 * lam ^ 5 + (-μ - 1) * lam ^ 6) * (lam - 1) * c 2 = 0 := by
              linear_combination
                (lam ^ 5 * μ * (lam ^ 3 - μ)) * hc_r3
                - (-lam ^ 5 + lam * μ ^ 2 + lam * μ - μ ^ 2) * (lam ^ 4 * μ) * hc_r0
                - (-lam ^ 5 + lam * μ ^ 2 + lam * μ - μ ^ 2) * (μ ^ 3 * (lam - 1)) * hc_r1
                - lam ^ 5 * (lam ^ 5 - lam ^ 4 * μ - lam ^ 4 + μ ^ 2) * hc_r2
                - (lam ^ 7 + lam ^ 6 * (-μ - 1) + lam ^ 2 * μ ^ 2 + μ ^ 3) * (lam - 1) * c 2 * hlam7_eq
            have hpcm1_ne : lam ^ 2 - lam + 1 ≠ 0 := fun hp ↦ by
              have h1 : (1 : K) = 0 := by linear_combination (-lam ^ 4 + lam) * hp + hf6
              exact one_ne_zero h1
            have hc2 : c 2 = 0 := by
              rw [hμm1] at hpc
              have h : -(lam ^ 2 * (lam + 1) * (lam - 1) * (lam ^ 2 - lam + 1)) * c 2 = 0 := by
                linear_combination hpc
              exact (mul_eq_zero.mp h).resolve_left
                (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam0) hlp1_ne) hlam1_sub) hpcm1_ne))
            have hc1 : c 1 = 0 := by
              rw [hc2, mul_zero, add_zero] at hc_r1
              exact (mul_eq_zero.mp hc_r1).resolve_left (neg_ne_zero.mpr (pow_ne_zero 4 hlam0))
            have hc0 : c 0 = 0 := by
              rw [hc1, mul_zero, add_zero] at hc_r0
              exact (mul_eq_zero.mp hc_r0).resolve_left (mul_ne_zero hlam0 hD_ne)
            have hc3 : c 3 = 0 := by
              rw [hc2, mul_zero, zero_sub] at hc_r2
              exact (mul_eq_zero.mp (neg_eq_zero.mp hc_r2)).resolve_left (mul_ne_zero (mul_ne_zero hlam0 hμ0) hD_ne)
            have he3 : lam * μ * (lam ^ 3 - μ) * (lam ^ 5 + lam * μ ^ 2 - lam * μ - μ ^ 2) * a 1 +
                lam * μ ^ 2 * (lam - 1) * (lam ^ 4 - μ) * a 2 + lam ^ 3 * (lam ^ 3 - μ) ^ 2 * a 3 = 0 := by
              linear_combination lam * (lam ^ 3 - μ) * ha_r3 + lam * (lam ^ 4 - μ) * ha_r0 - μ ^ 2 * (lam - 1) * ha_r1
            have he4 : -lam ^ 2 * μ * (lam ^ 3 - μ) * (lam ^ 5 + lam ^ 4 * μ - lam ^ 4 - μ ^ 2) * a 1 -
                lam ^ 5 * μ * (lam - 1) * (lam ^ 4 - μ) * a 2 - lam ^ 2 * μ ^ 2 * (lam ^ 3 - μ) ^ 2 * a 3 = 0 := by
              linear_combination lam * μ * (lam ^ 3 - μ) * ha_r4 + lam * μ * (lam ^ 4 - μ) * ha_r2 + lam * μ * (lam ^ 4 - μ) * ha_r1
            have he5 : (lam - 1) ^ 2 * (lam ^ 10 - μ ^ 5) * a 2 -
                lam ^ 2 * μ * (lam - μ) * (lam ^ 3 - μ) * (lam ^ 4 - μ) * a 3 = 0 := by
              linear_combination lam * μ * (lam ^ 3 - μ) * ha_r5 - lam ^ 6 * (lam - 1) * ha_r2 - μ ^ 3 * (lam - 1) * ha_r0
            have he34 : (-lam ^ 2 * μ * (lam - 1) * (lam ^ 3 - μ) * (lam ^ 4 - μ) * (lam ^ 5 - μ ^ 2)) * a 2 +
                (lam ^ 2 * (lam ^ 3 - μ) ^ 2 * (lam ^ 7 + lam ^ 6 * μ - lam ^ 6 - lam ^ 5 * μ ^ 2 -
                  lam ^ 2 * μ ^ 2 - lam * μ ^ 4 + lam * μ ^ 3 + μ ^ 4)) * a 3 = 0 := by
              linear_combination lam * (lam ^ 5 + lam ^ 4 * μ - lam ^ 4 - μ ^ 2) * he3 +
                (lam ^ 5 + lam * μ ^ 2 - lam * μ - μ ^ 2) * he4
            have hpa_full : (-lam ^ 2 * (lam - 1) * (lam ^ 3 - μ) ^ 2) *
                (μ ^ 5 * (μ ^ 3 + (-μ ^ 4 + μ ^ 3 - μ ^ 2) * lam +
                  (μ ^ 4 - 3 * μ ^ 3 - 3 * μ ^ 2 + μ) * lam ^ 2 +
                  (-μ ^ 3 + μ ^ 2 - μ) * lam ^ 3 + μ ^ 2 * lam ^ 4 +
                  (-2 * μ ^ 2 + 3 * μ + 1) * lam ^ 5 + (μ ^ 2 + 3 * μ - 2) * lam ^ 6)) * a 2 = 0 := by
              linear_combination
                (-lam ^ 2 * μ * (lam - μ) * (lam ^ 3 - μ) * (lam ^ 4 - μ)) * he34
                - (lam ^ 2 * (lam ^ 3 - μ) ^ 2 * (lam ^ 7 + lam ^ 6 * μ - lam ^ 6 - lam ^ 5 * μ ^ 2 -
                    lam ^ 2 * μ ^ 2 - lam * μ ^ 4 + lam * μ ^ 3 + μ ^ 4)) * he5
                - (-lam ^ 2 * (lam - 1) * (lam ^ 3 - μ) ^ 2) *
                  (lam ^ 11 + lam ^ 10 * (μ - 2) + lam ^ 9 * (-2 * μ ^ 2 - μ + 1) +
                    lam ^ 8 * (μ ^ 3 + μ ^ 2) - lam ^ 6 * μ ^ 2 +
                    lam ^ 5 * (-μ ^ 4 + 3 * μ ^ 3 + μ ^ 2) + lam ^ 4 * μ ^ 4 +
                    lam ^ 3 * (-μ ^ 5 - 2 * μ ^ 3) + lam ^ 2 * (-2 * μ ^ 5 - μ ^ 4 + μ ^ 3) +
                    lam * (μ ^ 6 - μ ^ 4) - μ ^ 6 + μ ^ 5) * a 2 * hlam7_eq
            have hpam1_ne : -4 * lam ^ 5 + lam ^ 3 + 2 * lam ^ 2 - 2 * lam - 1 ≠ 0 := fun hp ↦ by
              have h13 : (13 : K) = 0 := by
                linear_combination (4 * lam ^ 4 - 5 * lam ^ 3 + 11 * lam ^ 2 - 5 * lam + 4) * hp +
                  (16 * lam ^ 3 - 4 * lam ^ 2 + 20 * lam + 17) * hf6
              norm_num at h13
            have ha2 : a 2 = 0 := by
              rw [hμm1] at hpa_full
              have h : (lam ^ 2 * (lam - 1) * (lam ^ 3 + 1) ^ 2 * (lam + 1) *
                  (-4 * lam ^ 5 + lam ^ 3 + 2 * lam ^ 2 - 2 * lam - 1)) * a 2 = 0 := by
                linear_combination hpa_full
              have hD' : lam ^ 3 + 1 ≠ 0 := fun h ↦ (hμm1 ▸ hD_ne) (by linear_combination h)
              exact (mul_eq_zero.mp h).resolve_left
                (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam0)
                  hlam1_sub) (pow_ne_zero 2 hD')) hlp1_ne) hpam1_ne)
            have ha5 : a 5 = 0 := by
              rw [ha2, mul_zero, zero_add] at ha_r0
              exact (mul_eq_zero.mp ha_r0).resolve_left (mul_ne_zero hlam0 hD_ne)
            have ha0 : a 0 = 0 := by
              rw [ha2, mul_zero, sub_zero] at ha_r2
              exact (mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination ha_r2 :
                -(lam * μ * (lam ^ 3 - μ) * a 0) = 0))).resolve_left (mul_ne_zero (mul_ne_zero hlam0 hμ0) hD_ne)
            have hE4_ne : lam ^ 4 + 1 ≠ 0 := fun h4 ↦ by
              rw [hμm1] at hlam7_eq
              have h3 : lam ^ 3 - 1 = 0 := by
                have h : lam ^ 4 * (lam ^ 3 - 1) + (lam ^ 4 + 1) = 0 := by linear_combination hlam7_eq
                rw [h4, add_zero] at h
                exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 4 hlam0)
              have h1 : lam + 1 = 0 := by linear_combination h4 - lam * h3
              exact hlp1_ne h1
            have ha3 : a 3 = 0 := by
              rw [ha2, hμm1, mul_zero, zero_sub] at he5
              have hD' : lam ^ 3 + 1 ≠ 0 := fun h ↦ (hμm1 ▸ hD_ne) (by linear_combination h)
              exact (mul_eq_zero.mp (by linear_combination he5 :
                (lam ^ 2 * (lam + 1) * (lam ^ 3 + 1) * (lam ^ 4 + 1)) * a 3 = 0)).resolve_left
                (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam0) hlp1_ne) hD') hE4_ne)
            have ha1 : a 1 = 0 := by
              rw [ha2, ha3, mul_zero, mul_zero, add_zero, add_zero] at he3
              rw [ha2, ha3, mul_zero, mul_zero, sub_zero, sub_zero] at he4
              have h3' : (lam ^ 5 + lam * μ ^ 2 - lam * μ - μ ^ 2) * a 1 = 0 :=
                (mul_eq_zero.mp (by linear_combination he3 :
                  (lam * μ * (lam ^ 3 - μ)) * ((lam ^ 5 + lam * μ ^ 2 - lam * μ - μ ^ 2) * a 1) = 0)).resolve_left
                  (mul_ne_zero (mul_ne_zero hlam0 hμ0) hD_ne)
              have h4' : (lam ^ 5 + lam ^ 4 * μ - lam ^ 4 - μ ^ 2) * a 1 = 0 :=
                (mul_eq_zero.mp (by linear_combination -he4 :
                  (lam ^ 2 * μ * (lam ^ 3 - μ)) * ((lam ^ 5 + lam ^ 4 * μ - lam ^ 4 - μ ^ 2) * a 1) = 0)).resolve_left
                  (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam0) hμ0) hD_ne)
              have hdiff : (lam * (μ - 1) * (lam ^ 3 - μ)) * a 1 = 0 := by linear_combination h4' - h3'
              exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero hlam0 (sub_ne_zero.mpr hμ1)) hD_ne)
            have ha4 : a 4 = 0 := by rw [ha4_eq, ha1, mul_zero]
            exact ⟨hc0, hc3, ha0, ha1, ha3, ha4, ha5⟩
          · -- **`μ ≠ 1 ∧ μ ≠ -1` (ALL 4 non-`±1` `two03BadG` factors!):** killed by `two03_S03_dichotomy`!
            have hg03_add : g 0 + g 3 ≠ 0 := fun h ↦ hμm1 (eq_neg_of_add_eq_zero_right
              ((mul_eq_zero.mp (by rw [hg3_eq] at h; linear_combination h : g 0 * (1 + μ) = 0)).resolve_left hg0))
            have hc2 : c 2 = 0 := by
              by_contra hc2_ne
              have hc1_ne : c 1 ≠ 0 := fun h1 ↦
                mul_ne_zero (pow_ne_zero 2 hμ0) hc2_ne (by rw [h1, mul_zero, zero_add] at hc_r1; exact hc_r1)
              have hc0_ne : c 0 ≠ 0 := fun h0 ↦
                mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hμ0) hlam1_sub) hc1_ne
                  (by rw [h0, mul_zero, zero_add] at hc_r0; exact hc_r0)
              have hc3_ne : c 3 ≠ 0 := fun h3 ↦
                mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hlam0) hlam1_sub)) hc2_ne
                  (by rw [h3, mul_zero, sub_zero] at hc_r2; linear_combination hc_r2)
              have hsurj3 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
                  ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 3 v = w v := by
                refine surj_of_surjBlock4_det_ne_zero hG ![1, 2, 4, 14] ?_
                have htab : ∀ q k, surjCode4BG 3 ![1, 2, 4, 14] q k =
                    ![![none, some 1, some 4, none], ![some 1, none, some 4, none],
                      ![some 1, some 2, some 4, none], ![some 1, some 2, none, some 14]] q k := by decide
                have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![1, 2, 4, 14]).det =
                    c 0 * c 1 * c 3 * g 3 := by
                  rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
                    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
                rw [hd]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc0_ne hc1_ne) hc3_ne) hg3
              rcases two03_S03_dichotomy hP hα hN hG hg0 hg1 hg2 hg3 hg03_add hsurj3 with
                ⟨hc0', _, _, _⟩ | ⟨_, hc2', _, _⟩
              · exact hc0_ne hc0'
              · exact hc2_ne hc2'
            have hc1 : c 1 = 0 := by
              rw [hc2, mul_zero, add_zero] at hc_r1
              exact (mul_eq_zero.mp hc_r1).resolve_left (neg_ne_zero.mpr (pow_ne_zero 4 hlam0))
            have hc0 : c 0 = 0 := by
              rw [hc1, mul_zero, add_zero] at hc_r0
              exact (mul_eq_zero.mp hc_r0).resolve_left (mul_ne_zero hlam0 hD_ne)
            have hc3 : c 3 = 0 := by
              rw [hc2, mul_zero, zero_sub] at hc_r2
              exact (mul_eq_zero.mp (neg_eq_zero.mp hc_r2)).resolve_left (mul_ne_zero (mul_ne_zero hlam0 hμ0) hD_ne)
            have ha2 : a 2 = 0 := by
              by_contra ha2_ne
              have ha5_ne : a 5 ≠ 0 := fun h5 ↦
                mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hμ0) hlam1_sub) ha2_ne
                  (by rw [h5, mul_zero, add_zero] at ha_r0; exact ha_r0)
              have hsurj3 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
                  ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 3 v = w v := by
                refine surj_of_surjBlock4_det_ne_zero hG ![7, 9, 10, 14] ?_
                have htab : ∀ q k, surjCode4BG 3 ![7, 9, 10, 14] q k =
                    ![![some 10, none, none, none], ![none, some 10, none, none],
                      ![none, none, some 10, none], ![some 7, some 9, some 10, some 14]] q k := by decide
                have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![7, 9, 10, 14]).det = a 5 ^ 3 * g 3 := by
                  rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
                    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
                rw [hd]; exact mul_ne_zero (pow_ne_zero 3 ha5_ne) hg3
              rcases two03_S03_dichotomy hP hα hN hG hg0 hg1 hg2 hg3 hg03_add hsurj3 with
                ⟨_, _, _, ha5'⟩ | ⟨_, _, ha2', _⟩
              · exact ha5_ne ha5'
              · exact ha2_ne ha2'
            have ha5 : a 5 = 0 := by
              rw [ha2, mul_zero, zero_add] at ha_r0
              exact (mul_eq_zero.mp ha_r0).resolve_left (mul_ne_zero hlam0 hD_ne)
            have ha0 : a 0 = 0 := by
              rw [ha2, mul_zero, sub_zero] at ha_r2
              exact (mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination ha_r2 :
                -(lam * μ * (lam ^ 3 - μ) * a 0) = 0))).resolve_left (mul_ne_zero (mul_ne_zero hlam0 hμ0) hD_ne)
            have ha1 : a 1 = 0 := by
              by_contra ha1_ne
              have ha4_ne : a 4 ≠ 0 := by rw [ha4_eq]; exact mul_ne_zero hμ0 ha1_ne
              rw [ha5, ha4_eq] at ha_r3
              rw [ha0, ha4_eq] at ha_r4
              have ha3_ne : a 3 ≠ 0 := fun ha3_0 ↦ by
                rw [ha3_0] at ha_r3 ha_r4
                have hsum : a 1 * lam ^ 5 * (lam - 1) ^ 2 * (lam + 1) = 0 := by
                  linear_combination ha_r3 + ha_r4 + a 1 * (lam - 1) * hlam7_eq
                have hlp1 : lam + 1 = 0 :=
                  (mul_eq_zero.mp hsum).resolve_left
                    (mul_ne_zero (mul_ne_zero ha1_ne (pow_ne_zero 5 hlam0)) (pow_ne_zero 2 hlam1_sub))
                have hlm1 : lam = -1 := eq_neg_of_add_eq_zero_left hlp1
                have hμ2 : μ ^ 2 - μ + 1 = 0 := by
                  rw [hlm1] at hlam7_eq
                  have h : -(μ + 1) * (μ ^ 2 - μ + 1) = 0 := by linear_combination hlam7_eq
                  exact (mul_eq_zero.mp h).resolve_left
                    (neg_ne_zero.mpr (fun h' ↦ hμm1 (eq_neg_of_add_eq_zero_left h')))
                rw [hlm1] at ha_r4
                have h1 : -a 1 = 0 := by linear_combination ha_r4 + a 1 * hμ2
                exact ha1_ne (neg_eq_zero.mp h1)
              have ha13_ne : a 1 + a 3 ≠ 0 := fun h13 ↦ by
                have ha3_eq : a 3 = -a 1 := eq_neg_of_add_eq_zero_right h13
                rw [ha3_eq] at ha_r3 ha_r4
                have h4 : -a 1 * lam ^ 4 * (lam - 1) * (lam + μ) = 0 := by linear_combination ha_r4
                have hlpm : lam + μ = 0 :=
                  (mul_eq_zero.mp h4).resolve_left
                    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha1_ne) (pow_ne_zero 4 hlam0)) hlam1_sub)
                have hlm : lam = -μ := eq_neg_of_add_eq_zero_left hlpm
                rw [hlm] at ha_r3 hlam7_eq
                have h3 : -a 1 * μ ^ 3 * (μ - 1) * (μ ^ 2 + 1) = 0 := by linear_combination ha_r3
                have hμ2p1 : μ ^ 2 + 1 = 0 :=
                  (mul_eq_zero.mp h3).resolve_left
                    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha1_ne) (pow_ne_zero 3 hμ0)) (sub_ne_zero.mpr hμ1))
                have hμ4p1 : μ ^ 4 + 1 = 0 :=
                  (mul_eq_zero.mp (by linear_combination -hlam7_eq : μ ^ 3 * (μ ^ 4 + 1) = 0)).resolve_left
                    (pow_ne_zero 3 hμ0)
                have h2 : (2 : K) = 0 := by linear_combination hμ4p1 - (μ ^ 2 - 1) * hμ2p1
                norm_num at h2
              have hsurj3 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
                  ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 3 v = w v := by
                refine surj_of_surjBlock4_det_ne_zero hG ![5, 6, 8, 14] ?_
                have htab : ∀ q k, surjCode4BG 3 ![5, 6, 8, 14] q k =
                    ![![some 6, some 8, none, none], ![some 6, none, some 8, none],
                      ![none, some 6, some 8, none], ![none, none, none, some 14]] q k := by decide
                have hd : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![5, 6, 8, 14]).det =
                    -(a 1 * a 3 * g 3 * (a 1 + a 3)) := by
                  rw [det_fin_four_ce]; simp [surjBlock4_const_applyBG _ _ _ _ htab, cagVec,
                    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
                rw [hd]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1_ne ha3_ne) hg3) ha13_ne)
              rcases two03_S03_dichotomy hP hα hN hG hg0 hg1 hg2 hg3 hg03_add hsurj3 with
                ⟨_, _, ha4', _⟩ | ⟨_, _, _, lam₃, hcub₃, ha14₃⟩
              · exact ha4_ne ha4'
              · rw [ha4_eq] at ha14₃
                have hlam₃ : lam₃ = -μ := eq_neg_of_add_eq_zero_left
                  ((mul_eq_zero.mp (by linear_combination ha14₃ : a 1 * (lam₃ + μ) = 0)).resolve_left ha1_ne)
                rw [hlam₃, hg3_eq] at hcub₃
                have h1 : -(g 0 * μ * (μ - 1) * (μ + 1)) = 0 := by linear_combination hcub₃
                exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hg0 hμ0) (sub_ne_zero.mpr hμ1))
                  (fun h' ↦ hμm1 (eq_neg_of_add_eq_zero_left h'))) (neg_eq_zero.mp h1)
            have ha4 : a 4 = 0 := by rw [ha4_eq, ha1, mul_zero]
            have ha3 : a 3 = 0 := by
              rw [ha1, ha4, ha5] at ha_r3
              exact (mul_eq_zero.mp (by linear_combination ha_r3 : lam ^ 2 * (lam ^ 3 - μ) * a 3 = 0)).resolve_left
                (mul_ne_zero (pow_ne_zero 2 hlam0) hD_ne)
            exact ⟨hc0, hc3, ha0, ha1, ha3, ha4, ha5⟩
  · -- **`¬ two03BadG (g 0) (g 3)`:** delegate directly to `World2S2ZCertTwo03`!
    rcases two03_on_special_locus_of_s2ZClosureBlockedPerturbed hP hα hN hg0 hg1 hg2 hg3 hW123 with
      hbad' | h1 | h2
    · exact absurd hbad' hbad
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
