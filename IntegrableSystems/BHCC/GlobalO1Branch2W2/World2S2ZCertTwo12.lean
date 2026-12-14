/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertTwo02

/-!
# World II, Subcase S2, `Sing`: Dual-Pencil Certificate Closure of `{1, 2}` (`World2S2ZCertTwo12`)

Discharges ALL 754 generic non-survivor supports of the self-dual `|W₃| = 2` canonical orbit
`{1, 2}` (where `g 0 = 0, g 3 = 0, g 1 ≠ 0, g 2 ≠ 0`) directly from `S2ZClosureBlockedPerturbed Q`
via three Quotient Dual Pencils (`exists_left_eigenvector_mod_same_t02`) with **zero Bézout
identities** and only the single linear degeneracy `two12BadG (g 1) (g 2) := g 1 + g 2 = 0`:

1. **Pencil 1 (`S = {1, 3}`, `U_same = {7, 11, 14}`):**
   Applies whenever Face `1` (`c 1 ∨ c 2 ∨ c 3 ∨ a 0 ∨ a 1 ∨ a 2`) and Face `3`
   (`c 0 ∨ c 1 ∨ c 2 ∨ a 2 ∨ a 4 ∨ a 5`) are both surjective (each certified by six single-monomial
   `4 × 4` determinants `± v * g 1 ^ 3` / `v * g 2 ^ 3`):
   - `lam = 0` forces `c 0 = c 1 = c 2 = a 2 = a 4 = a 5 = 0` (contradicting Face `3` surjectivity).
   - `lam ≠ 0 ∧ lam * g 1 + g 2 ≠ 0` forces `c 1 * g 1 = c 2 * g 2 ∧ a 5 * g 1 = a 4 * g 2 ∧
     a 1 * g 1 = a 0 * g 2` directly from columns `3, 7, 14` (uniformly covering BOTH `lam = 1`
     and `lam ^ 2 * g 1 ^ 2 + lam * g 1 * g 2 + g 2 ^ 2 = 0` with zero cubic factorization!).
   - `lam * g 1 + g 2 = 0` forces the explicit codimension-`≥ 5` `(t₀, t₁)` linear/bilinear locus.
2. **Pencil 2A (`S = {0, 2}`, `U_same = {10, 13, 14}`):**
   Face `2` is unconditionally surjective (`det = g 1 ^ 2 * g 2 ^ 2 ≠ 0`). Under
   `c 1 = c 2 = a 4 = a 5 = 0`, Face `0` is surjective on BOTH:
   - `(a 2 ≠ 0 ∧ c 3 ≠ 0 ∧ a 0 = 0 ∧ a 1 = 0)` (`det = a 2 ^ 2 * c 3 ^ 2 ≠ 0`), closing the
     `c 1 = c 2 = a 0 = a 1 = a 4 = a 5 = 0` residual from Pencil 1 when `a 2 ≠ 0 ∧ c 3 ≠ 0`;
   - `(a 2 = 0 ∧ a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ a 0 + a 1 ≠ 0)` (`det = -(a 0 * a 1 ^ 2 * (a 0 + a 1)) ≠ 0`),
     closing the Face-`3`-failure branch.
   In both cases, all three eigenvalue branches (`lam = 0`, `lam = 1`, `lam ≠ 0 ∧ lam ≠ 1`) yield
   an immediate contradiction off `g 1 + g 2 = 0`.
3. **Pencil 2B (`S = {2, 4}`, `U_same = {5, 11, 12}`):**
   Exact `revDirPoly` mirror of Pencil 2A under `c 1 = c 2 = a 0 = a 1 = 0`, closing both
   `(a 2 ≠ 0 ∧ c 0 ≠ 0 ∧ a 4 = 0 ∧ a 5 = 0)` (`det = a 2 ^ 2 * c 0 ^ 2 ≠ 0`) and
   `(a 2 = 0 ∧ a 4 ≠ 0 ∧ a 5 ≠ 0 ∧ a 4 + a 5 ≠ 0)` (`det = -(a 4 ^ 2 * a 5 * (a 4 + a 5)) ≠ 0`).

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

/-! ### Section 1: Surjectivity Certificates & Column Extraction Helpers -/

private def surjCode4T12 (i : Fin 5) (cols : Fin 4 → Fin 15) (q k : Fin 4) : Option (Fin 15) :=
  tauW3Src (i.succAbove q) (tauW3Col i (cols k))

private theorem surjBlock4_const_applyT12 (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tab : Fin 4 → Fin 4 → Option (Fin 15)) (htab : ∀ q k, surjCode4T12 i cols q k = tab q k)
    (q k : Fin 4) :
    surjBlock4 (fun _ ↦ v) i cols q k = (tab q k).elim 0 v := by
  have h1 := htab q k
  unfold surjCode4T12 at h1
  unfold surjBlock4
  simp only [Matrix.of_apply, h1]

private theorem surj_face2_t12 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![14, 13, 12, 11] ?_
  have htab : ∀ q k, surjCode4T12 2 ![14, 13, 12, 11] q k =
      ![![none, none, none, some 12], ![none, none, some 12, none],
        ![none, some 13, none, none], ![some 13, none, none, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![14, 13, 12, 11]).det =
      g 1 ^ 2 * g 2 ^ 2 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hg1) (pow_ne_zero 2 hg2)

private theorem surj_face1_of_nz_t12 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v := by
  by_cases hc1 : c 1 ≠ 0
  · refine surj_of_surjBlock4_det_ne_zero hG ![2, 14, 13, 12] ?_
    have htab : ∀ q k, surjCode4T12 1 ![2, 14, 13, 12] q k =
        ![![some 2, none, none, none], ![none, none, none, some 12],
          ![some 3, none, some 12, none], ![some 3, some 12, none, none]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![2, 14, 13, 12]).det = -(c 1 * g 1 ^ 3) := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hc1 (pow_ne_zero 3 hg1))
  · by_cases hc2 : c 2 ≠ 0
    · refine surj_of_surjBlock4_det_ne_zero hG ![3, 14, 13, 12] ?_
      have htab : ∀ q k, surjCode4T12 1 ![3, 14, 13, 12] q k =
          ![![some 3, none, none, none], ![some 3, none, none, some 12],
            ![none, none, some 12, none], ![some 4, some 12, none, none]] q k := by decide
      have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![3, 14, 13, 12]).det = -(c 2 * g 1 ^ 3) := by
        rw [det_fin_four_ce]
        simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]; ring
      rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hc2 (pow_ne_zero 3 hg1))
    · by_cases hc3 : c 3 ≠ 0
      · refine surj_of_surjBlock4_det_ne_zero hG ![4, 14, 13, 12] ?_
        have htab : ∀ q k, surjCode4T12 1 ![4, 14, 13, 12] q k =
            ![![some 4, none, none, none], ![some 4, none, none, some 12],
              ![some 4, none, some 12, none], ![none, some 12, none, none]] q k := by decide
        have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![4, 14, 13, 12]).det = -(c 3 * g 1 ^ 3) := by
          rw [det_fin_four_ce]
          simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
            -mul_eq_mul_right_iff]; ring
        rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hc3 (pow_ne_zero 3 hg1))
      · by_cases ha2 : a 2 ≠ 0
        · refine surj_of_surjBlock4_det_ne_zero hG ![7, 14, 13, 12] ?_
          have htab : ∀ q k, surjCode4T12 1 ![7, 14, 13, 12] q k =
              ![![some 7, none, none, none], ![none, none, none, some 12],
                ![none, none, some 12, none], ![some 5, some 12, none, none]] q k := by decide
          have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![7, 14, 13, 12]).det = -(a 2 * g 1 ^ 3) := by
            rw [det_fin_four_ce]
            simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
              -mul_eq_mul_right_iff]; ring
          rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero ha2 (pow_ne_zero 3 hg1))
        · by_cases ha1 : a 1 ≠ 0
          · refine surj_of_surjBlock4_det_ne_zero hG ![6, 14, 13, 12] ?_
            have htab : ∀ q k, surjCode4T12 1 ![6, 14, 13, 12] q k =
                ![![some 6, none, none, none], ![none, none, none, some 12],
                  ![some 5, none, some 12, none], ![none, some 12, none, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![6, 14, 13, 12]).det = -(a 1 * g 1 ^ 3) := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
                -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero ha1 (pow_ne_zero 3 hg1))
          · have ha0 : a 0 ≠ 0 := by rcases hnz with h | h | h | h | h | h <;> tauto
            refine surj_of_surjBlock4_det_ne_zero hG ![5, 14, 13, 12] ?_
            have htab : ∀ q k, surjCode4T12 1 ![5, 14, 13, 12] q k =
                ![![some 5, none, none, none], ![some 5, none, none, some 12],
                  ![none, none, some 12, none], ![none, some 12, none, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![5, 14, 13, 12]).det = -(a 0 * g 1 ^ 3) := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
                -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero ha0 (pow_ne_zero 3 hg1))

private theorem surj_face3_of_nz_t12 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg2 : g 2 ≠ 0)
    (hnz : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 3 v = w v := by
  by_cases hc0 : c 0 ≠ 0
  · refine surj_of_surjBlock4_det_ne_zero hG ![1, 13, 12, 11] ?_
    have htab : ∀ q k, surjCode4T12 3 ![1, 13, 12, 11] q k =
        ![![none, none, none, some 13], ![some 1, none, some 13, none],
          ![some 1, some 13, none, none], ![some 1, none, none, none]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![1, 13, 12, 11]).det = c 0 * g 2 ^ 3 := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero hc0 (pow_ne_zero 3 hg2)
  · by_cases hc1 : c 1 ≠ 0
    · refine surj_of_surjBlock4_det_ne_zero hG ![2, 13, 12, 11] ?_
      have htab : ∀ q k, surjCode4T12 3 ![2, 13, 12, 11] q k =
          ![![some 1, none, none, some 13], ![none, none, some 13, none],
            ![some 2, some 13, none, none], ![some 2, none, none, none]] q k := by decide
      have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![2, 13, 12, 11]).det = c 1 * g 2 ^ 3 := by
        rw [det_fin_four_ce]
        simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]; ring
      rw [hdet]; exact mul_ne_zero hc1 (pow_ne_zero 3 hg2)
    · by_cases hc2 : c 2 ≠ 0
      · refine surj_of_surjBlock4_det_ne_zero hG ![3, 13, 12, 11] ?_
        have htab : ∀ q k, surjCode4T12 3 ![3, 13, 12, 11] q k =
            ![![some 2, none, none, some 13], ![some 2, none, some 13, none],
              ![none, some 13, none, none], ![some 3, none, none, none]] q k := by decide
        have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![3, 13, 12, 11]).det = c 2 * g 2 ^ 3 := by
          rw [det_fin_four_ce]
          simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
            -mul_eq_mul_right_iff]; ring
        rw [hdet]; exact mul_ne_zero hc2 (pow_ne_zero 3 hg2)
      · by_cases ha2 : a 2 ≠ 0
        · refine surj_of_surjBlock4_det_ne_zero hG ![7, 13, 12, 11] ?_
          have htab : ∀ q k, surjCode4T12 3 ![7, 13, 12, 11] q k =
              ![![some 10, none, none, some 13], ![none, none, some 13, none],
                ![none, some 13, none, none], ![some 7, none, none, none]] q k := by decide
          have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![7, 13, 12, 11]).det = a 2 * g 2 ^ 3 := by
            rw [det_fin_four_ce]
            simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
              -mul_eq_mul_right_iff]; ring
          rw [hdet]; exact mul_ne_zero ha2 (pow_ne_zero 3 hg2)
        · by_cases ha4 : a 4 ≠ 0
          · refine surj_of_surjBlock4_det_ne_zero hG ![9, 13, 12, 11] ?_
            have htab : ∀ q k, surjCode4T12 3 ![9, 13, 12, 11] q k =
                ![![none, none, none, some 13], ![some 10, none, some 13, none],
                  ![none, some 13, none, none], ![some 9, none, none, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![9, 13, 12, 11]).det = a 4 * g 2 ^ 3 := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
                -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact mul_ne_zero ha4 (pow_ne_zero 3 hg2)
          · have ha5 : a 5 ≠ 0 := by rcases hnz with h | h | h | h | h | h <;> tauto
            refine surj_of_surjBlock4_det_ne_zero hG ![10, 13, 12, 11] ?_
            have htab : ∀ q k, surjCode4T12 3 ![10, 13, 12, 11] q k =
                ![![none, none, none, some 13], ![none, none, some 13, none],
                  ![some 10, some 13, none, none], ![some 10, none, none, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![10, 13, 12, 11]).det = a 5 * g 2 ^ 3 := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
                -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact mul_ne_zero ha5 (pow_ne_zero 3 hg2)

private theorem surj_face0_a2c3_t12 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hc2 : c 2 = 0) (ha2 : a 2 ≠ 0) (hc3 : c 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![3, 4, 10, 9] ?_
  have htab : ∀ q k, surjCode4T12 0 ![3, 4, 10, 9] q k =
      ![![some 3, some 4, none, none], ![some 3, some 4, none, some 7],
        ![none, some 4, some 7, none], ![some 4, none, some 7, some 6]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![3, 4, 10, 9]).det = a 2 ^ 2 * c 3 ^ 2 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, hc2, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 ha2) (pow_ne_zero 2 hc3)

private theorem surj_face0_a0a1_t12 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (ha2 : a 2 = 0) (ha0 : a 0 ≠ 0) (ha1 : a 1 ≠ 0) (ha01 : a 0 + a 1 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![9, 8, 6, 5] ?_
  have htab : ∀ q k, surjCode4T12 0 ![9, 8, 6, 5] q k =
      ![![none, none, some 6, some 5], ![some 7, some 6, none, some 5],
        ![none, some 6, some 5, none], ![some 6, none, none, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![9, 8, 6, 5]).det =
      -(a 0 * a 1 ^ 2 * (a 0 + a 1)) := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, ha2, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha0 (pow_ne_zero 2 ha1)) ha01)

private theorem surj_face4_a2c0_t12 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hc1 : c 1 = 0) (ha2 : a 2 ≠ 0) (hc0 : c 0 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![1, 2, 7, 6] ?_
  have htab : ∀ q k, surjCode4T12 4 ![1, 2, 7, 6] q k =
      ![![none, some 1, some 10, some 9], ![some 1, none, none, none],
        ![some 1, some 2, none, some 7], ![some 1, some 2, some 7, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![1, 2, 7, 6]).det = a 2 ^ 2 * c 0 ^ 2 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, hc1, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 ha2) (pow_ne_zero 2 hc0)

private theorem surj_face4_a4a5_t12 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (ha2 : a 2 = 0) (ha4 : a 4 ≠ 0) (ha5 : a 5 ≠ 0) (ha45 : a 4 + a 5 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![10, 9, 8, 6] ?_
  have htab : ∀ q k, surjCode4T12 4 ![10, 9, 8, 6] q k =
      ![![none, none, none, some 9], ![none, some 10, some 9, none],
        ![some 10, none, some 9, some 7], ![some 10, some 9, none, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![10, 9, 8, 6]).det =
      -(a 4 ^ 2 * a 5 * (a 4 + a 5)) := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyT12 _ _ _ _ htab, cagVec, ha2, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha4) ha5) ha45)

private def tauEntryCodeT12 (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

private def evalCodeT12 (v : Fin 15 → K) : Option (Option (Fin 15)) → K
  | none => 0
  | some none => 1
  | some (some s) => v s

private theorem tauMat_const_eq_codeT12 (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ v) i r col = evalCodeT12 v (tauEntryCodeT12 i r col) := by
  unfold tauMat tauEntryCodeT12
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

private def colSpecAuxT12 (i : Fin 5) (col : Fin 26) :
    List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCodeT12 i r col with
    | none => colSpecAuxT12 i col rs
    | some code => (r, code) :: colSpecAuxT12 i col rs

private def colSpecT12 (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  colSpecAuxT12 i col (List.finRange 15)

private def evalColT12 (U v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: ts => U r + evalColT12 U v ts
  | (r, some s) :: ts => U r * v s + evalColT12 U v ts

private theorem list_sum_col_eq_evalColT12 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    ∀ rs : List (Fin 15),
      (rs.map fun r ↦ U r * tauMat (fun _ ↦ v) i r col).sum =
        evalColT12 U v (colSpecAuxT12 i col rs)
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, colSpecAuxT12,
      list_sum_col_eq_evalColT12 U v i col rs]
    rw [tauMat_const_eq_codeT12]
    cases tauEntryCodeT12 i r col with
    | none => simp [evalCodeT12]
    | some code =>
      cases code with
      | none => simp [evalColT12, evalCodeT12]
      | some s => simp [evalColT12, evalCodeT12]

private theorem sum_col_eq_evalColT12 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : colSpecT12 i col = spec) :
    ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = evalColT12 U v spec := by
  rw [← hspec, colSpecT12, ← list_sum_col_eq_evalColT12 U v i col (List.finRange 15)]
  rw [← Fin.sum_univ_def]

/-! ### Section 2: Degeneracy Locus & Pencils 2A (`S = {0, 2}`) and 2B (`S = {2, 4}`) -/

/-- Exact finite homogeneous degeneracy locus in `(g₁, g₂)` for `{1, 2}`: just `g₁ + g₂ = 0`. -/
def two12BadG (g₁ g₂ : K) : Prop := g₁ + g₂ = 0

set_option maxHeartbeats 600000 in
/-- **Pencil 2A (`S = {0, 2}`, `U_same = {10, 13, 14}`):**
discharges both `(a 2 ≠ 0 ∧ c 3 ≠ 0 ∧ a 0 = 0 ∧ a 1 = 0)` and
`(a 2 = 0 ∧ a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ a 0 + a 1 ≠ 0)` under `c 1 = c 2 = a 4 = a 5 = 0` off `g 1 + g 2 = 0`. -/
private theorem false_of_S02_t12 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 = 0)
    (hg12 : g 1 + g 2 ≠ 0)
    (hc2 : c 2 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hcase : (a 2 ≠ 0 ∧ c 3 ≠ 0 ∧ a 0 = 0 ∧ a 1 = 0) ∨
             (a 2 = 0 ∧ a 0 ≠ 0 ∧ a 1 ≠ 0 ∧ a 0 + a 1 ≠ 0)) :
    False := by
  let S02 : Finset (Fin 5) := {0, 2}
  let U3 : Finset (Fin 15) := {10, 13, 14}
  have hsurj2 := surj_face2_t12 hG hg1 hg2
  have hsurj0 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 0 v = w v := by
    rcases hcase with ⟨ha2, hc3, _, _⟩ | ⟨ha2, ha0, ha1, ha01⟩
    · exact surj_face0_a2c3_t12 hG hc2 ha2 hc3
    · exact surj_face0_a0a1_t12 hG ha2 ha0 ha1 ha01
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
      tauMat (fun _ ↦ cagVec c a g) 0 r col = tauMat (fun _ ↦ cagVec c a g) 2 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U3, ∀ col' : Fin 26,
        tauEntryCodeT12 0 r' col' = tauEntryCodeT12 2 r' col' := by decide
    rw [tauMat_const_eq_codeT12, tauMat_const_eq_codeT12, hcode r hr col]
  obtain ⟨U, M, lam, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_t02 hG (by decide : (2 : Fin 5) ∈ S02)
      (by decide : (0 : Fin 5) ∈ S02) hsurj2 U3 hsame_row hnot_sub
  let m10 : K := M 10; let m13 : K := M 13; let m14 : K := M 14
  let m13' : K := m13 + (lam - 1) * U 13
  let m14' : K := m14 + (lam - 1) * U 14
  have unpack (col : Fin 26) (s0 s2 : List (Fin 15 × Option (Fin 15)))
      (c10 c13 c14 : Option (Option (Fin 15)))
      (h0 : colSpecT12 0 col = s0) (h2 : colSpecT12 2 col = s2)
      (h10 : tauEntryCodeT12 2 10 col = c10)
      (h13 : tauEntryCodeT12 2 13 col = c13)
      (h14 : tauEntryCodeT12 2 14 col = c14) :
      evalColT12 U (cagVec c a g) s0 =
        lam * evalColT12 U (cagVec c a g) s2 +
          (m10 * evalCodeT12 (cagVec c a g) c10 +
           m13 * evalCodeT12 (cagVec c a g) c13 +
           m14 * evalCodeT12 (cagVec c a g) c14) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 2 r col =
        m10 * tauMat (fun _ ↦ cagVec c a g) 2 10 col +
        m13 * tauMat (fun _ ↦ cagVec c a g) 2 13 col +
        m14 * tauMat (fun _ ↦ cagVec c a g) 2 14 col := by
      simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (10 : Fin 15) ≠ 13 by decide, show (10 : Fin 15) ≠ 14 by decide,
        show (13 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m10, m13, m14]
      ring
    rw [hsumU, sum_col_eq_evalColT12 U (cagVec c a g) 0 col s0 h0,
      sum_col_eq_evalColT12 U (cagVec c a g) 2 col s2 h2,
      tauMat_const_eq_codeT12, tauMat_const_eq_codeT12, tauMat_const_eq_codeT12,
      h10, h13, h14] at h
    exact h
  have eq1 : U 0 + U 11 * c 0 + U 12 * c 0 = U 12 * c 0 * lam + c 0 * m13' + c 0 * m14' := by
    have h := unpack 1 [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)]
      [(12, some 1), (13, some 1), (14, some 1)] none (some (some 1)) (some (some 1))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m13', m14']; linear_combination h
  have eq4 : 0 = c 3 * m14' := by
    have h := unpack 4 [(11, some 3), (12, some 3), (14, some 4)]
      [(11, some 3), (12, some 3), (14, some 4)] none none (some (some 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hc2, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq5 : U 11 * c 3 + U 12 * c 3 = U 11 * c 3 * lam + U 12 * c 3 * lam + c 3 * m13' := by
    have h := unpack 5 [(11, some 4), (12, some 4), (13, some 4)]
      [(11, some 4), (12, some 4), (13, some 4)] none (some (some 4)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq6 : U 1 = 0 := by
    have h := unpack 6 [(1, none), (12, some 10), (13, some 10), (14, some 10)]
      [(13, some 10), (14, some 10)] none (some (some 10)) (some (some 10))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha5, mul_zero, add_zero] at h; linear_combination h
  have eq7 : U 2 = U 1 * lam := by
    have h := unpack 7 [(2, none), (11, some 10), (13, some 9), (14, some 9)]
      [(1, none), (12, some 10), (13, some 9), (14, some 9)] none (some (some 9)) (some (some 9))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha4, ha5, mul_zero, add_zero] at h; linear_combination h
  have hU2 : U 2 = 0 := by rw [eq7, eq6, zero_mul]
  have eq8 : U 3 = a 3 * m14' := by
    have h := unpack 8 [(3, none), (11, some 9), (12, some 9), (14, some 8)]
      [(12, some 9), (14, some 8)] none none (some (some 8))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha4, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq9 : U 11 * a 3 + U 12 * a 3 + U 4 = U 12 * a 3 * lam + a 3 * m13' := by
    have h := unpack 9 [(4, none), (11, some 8), (12, some 8), (13, some 8)]
      [(12, some 8), (13, some 8)] none (some (some 8)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq10 : 0 = a 2 * (m13' + m14') := by
    have h := unpack 10 [(13, some 7), (14, some 7)]
      [(2, none), (11, some 10), (13, some 7), (14, some 7)] none (some (some 7)) (some (some 7))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha5, hU2, mul_zero, add_zero] at h
    dsimp only [m13', m14']; linear_combination h
  have eq11 : U 12 * a 2 = a 1 * m14' := by
    have h := unpack 11 [(12, some 7), (14, some 6)] [(11, some 9), (14, some 6)]
      none none (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha4, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq12 : U 12 * a 1 = U 11 * a 3 * lam + a 1 * m13' := by
    have h := unpack 12 [(12, some 6), (13, some 6)] [(11, some 8), (13, some 6)]
      none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq13 : U 11 * a 2 = U 11 * a 2 * lam + U 12 * a 2 * lam + U 3 * lam + a 0 * m14' := by
    have h := unpack 13 [(11, some 7), (14, some 5)]
      [(3, none), (11, some 7), (12, some 7), (14, some 5)] none none (some (some 5))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq14 : U 11 * a 1 = U 11 * a 1 * lam + U 12 * a 1 * lam + U 4 * lam + a 0 * m13' := by
    have h := unpack 14 [(11, some 6), (13, some 5)]
      [(4, none), (11, some 6), (12, some 6), (13, some 5)] none (some (some 5)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq15 : U 11 * a 0 + U 12 * a 0 = U 11 * a 0 * lam + U 12 * a 0 * lam := by
    have h := unpack 15 [(11, some 5), (12, some 5)] [(11, some 5), (12, some 5)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h; linear_combination h
  have eq17 : U 9 = g 2 * m14' := by
    have h := unpack 17 [(9, none), (12, some 14), (14, some 13)] [(14, some 13)]
      none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg3, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq18 : U 12 * g 2 + U 8 = g 2 * m13' := by
    have h := unpack 18 [(8, none), (12, some 13), (13, some 13)] [(13, some 13)]
      none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq19 : U 7 = U 9 * lam + g 1 * m14' := by
    have h := unpack 19 [(7, none), (11, some 14), (14, some 12)]
      [(9, none), (12, some 14), (14, some 12)] none none (some (some 12))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg3, mul_zero, add_zero] at h
    dsimp only [m14']; linear_combination h
  have eq20 : U 11 * g 2 + U 6 = U 12 * g 2 * lam + U 8 * lam + g 1 * m13' := by
    have h := unpack 20 [(6, none), (11, some 13), (13, some 12)]
      [(8, none), (12, some 13), (13, some 12)] none (some (some 12)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m13']; linear_combination h
  have eq21 : U 11 * g 1 + U 12 * g 1 + U 5 = U 12 * g 1 * lam := by
    have h := unpack 21 [(5, none), (11, some 12), (12, some 12)] [(12, some 12)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h; linear_combination h
  have eq22 : 0 = U 7 * lam := by
    have h := unpack 22 [(14, some 11)] [(7, none), (11, some 14), (14, some 11)]
      none none (some (some 11)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg0, hg3, mul_zero, add_zero] at h; linear_combination h
  have eq23 : 0 = U 11 * g 2 * lam + U 6 * lam := by
    have h := unpack 23 [(13, some 11)] [(6, none), (11, some 13), (13, some 11)]
      none (some (some 11)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg0, mul_zero, add_zero] at h; linear_combination h
  have eq24 : 0 = U 11 * g 1 * lam := by
    have h := unpack 24 [(12, some 11)] [(11, some 12)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg0, mul_zero, add_zero] at h; linear_combination h
  have eq25 : 0 = U 5 * lam := by
    have h := unpack 25 [(11, some 11)] [(5, none), (11, some 11), (12, some 11)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg0, mul_zero, add_zero] at h; linear_combination h
  have hnot_hi0 : ¬ (U 11 = 0 ∧ U 12 = 0 ∧ m13' = 0 ∧ m14' = 0) := by
    rintro ⟨h11, h12, h13, h14⟩
    have h0 : U 0 = 0 := by rw [h11, h12, h13, h14] at eq1; linear_combination eq1
    have h3 : U 3 = 0 := by rw [h14] at eq8; linear_combination eq8
    have h4 : U 4 = 0 := by rw [h11, h12, h13] at eq9; linear_combination eq9
    have h5 : U 5 = 0 := by rw [h11, h12] at eq21; linear_combination eq21
    have h9 : U 9 = 0 := by rw [h14] at eq17; linear_combination eq17
    have h7 : U 7 = 0 := by rw [h9, h14] at eq19; linear_combination eq19
    have h8 : U 8 = 0 := by rw [h12, h13] at eq18; linear_combination eq18
    have h6 : U 6 = 0 := by rw [h11, h12, h8, h13] at eq20; linear_combination eq20
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  by_cases hlam0 : lam = 0
  · subst hlam0
    rcases hcase with ⟨ha2, hc3, ha0, ha1⟩ | ⟨ha2, ha0, ha1, ha01⟩
    · have hm14 : m14' = 0 := (mul_eq_zero.mp eq4.symm).resolve_left hc3
      have hm13 : m13' = 0 := by
        rw [hm14, add_zero] at eq10
        exact (mul_eq_zero.mp eq10.symm).resolve_left ha2
      have h12 : U 12 = 0 := by rw [ha1, zero_mul] at eq11; exact (mul_eq_zero.mp eq11).resolve_right ha2
      have h11 : U 11 = 0 := by
        rw [ha0] at eq13
        exact (mul_eq_zero.mp (by linear_combination eq13 : U 11 * a 2 = 0)).resolve_right ha2
      exact hnot_hi0 ⟨h11, h12, hm13, hm14⟩
    · have hm14 : m14' = 0 := by
        rw [ha2] at eq13
        exact (mul_eq_zero.mp (by linear_combination -eq13 : a 0 * m14' = 0)).resolve_left ha0
      have h12_eq : U 12 = m13' := by
        have h : (U 12 - m13') * a 1 = 0 := by linear_combination eq12
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ha1)
      have h11_eq : U 11 = -m13' := by
        have h : (U 11 + U 12) * a 0 = 0 := by linear_combination eq15
        have h' : U 11 + U 12 = 0 := (mul_eq_zero.mp h).resolve_right ha0
        linear_combination h' - h12_eq
      have hm13 : m13' = 0 := by
        have h : m13' * (a 0 + a 1) = 0 := by
          rw [h11_eq] at eq14; linear_combination -eq14
        exact (mul_eq_zero.mp h).resolve_right ha01
      exact hnot_hi0 ⟨by rw [h11_eq, hm13, neg_zero], by rw [h12_eq, hm13], hm13, hm14⟩
  · have hU7 : U 7 = 0 := (mul_eq_zero.mp eq22.symm).resolve_right hlam0
    have hU11 : U 11 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp eq24.symm).resolve_right hlam0)).resolve_right hg1
    have hU6 : U 6 = 0 := by
      rw [hU11, zero_mul, zero_mul, zero_add] at eq23
      exact (mul_eq_zero.mp eq23.symm).resolve_right hlam0
    have hU5 : U 5 = 0 := (mul_eq_zero.mp eq25.symm).resolve_right hlam0
    by_cases hlam1 : lam = 1
    · subst hlam1
      have hm14 : m14' = 0 := by
        have h : (g 1 + g 2) * m14' = 0 := by rw [hU7] at eq19; linear_combination -eq19 - eq17
        exact (mul_eq_zero.mp h).resolve_left hg12
      have hm13 : m13' = 0 := by
        have h : (g 1 + g 2) * m13' = 0 := by
          rw [hU11, hU6] at eq20; linear_combination -eq20 - eq18
        exact (mul_eq_zero.mp h).resolve_left hg12
      have hU12_ne : U 12 ≠ 0 := fun h12 ↦ hnot_hi0 ⟨hU11, h12, hm13, hm14⟩
      have ha2_0 : a 2 = 0 := by
        rw [hm14, mul_zero] at eq11
        exact (mul_eq_zero.mp eq11).resolve_left hU12_ne
      have ha1_0 : a 1 = 0 := by
        rw [hU11, hm13] at eq12
        exact (mul_eq_zero.mp (by linear_combination eq12 : U 12 * a 1 = 0)).resolve_left hU12_ne
      rcases hcase with ⟨ha2, _, _, _⟩ | ⟨_, _, ha1, _⟩
      · exact ha2 ha2_0
      · exact ha1 ha1_0
    · have hU12 : U 12 = 0 := by
        rw [hU11, hU5] at eq21
        have h : U 12 * g 1 * (1 - lam) = 0 := by linear_combination eq21
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
          (sub_ne_zero.mpr (Ne.symm hlam1)))).resolve_right hg1
      have hm_nz : m13' ≠ 0 ∨ m14' ≠ 0 := by
        by_contra hall; push Not at hall
        exact hnot_hi0 ⟨hU11, hU12, hall.1, hall.2⟩
      have hc3_0 : c 3 = 0 := by
        rcases hm_nz with hm13 | hm14
        · rw [hU11, hU12] at eq5
          exact (mul_eq_zero.mp (by linear_combination -eq5 : c 3 * m13' = 0)).resolve_right hm13
        · exact (mul_eq_zero.mp eq4.symm).resolve_right hm14
      have ha1_0 : a 1 = 0 := by
        rcases hm_nz with hm13 | hm14
        · rw [hU11, hU12] at eq12
          exact (mul_eq_zero.mp (by linear_combination -eq12 : a 1 * m13' = 0)).resolve_right hm13
        · rw [hU12, zero_mul] at eq11
          exact (mul_eq_zero.mp eq11.symm).resolve_right hm14
      rcases hcase with ⟨_, hc3, _, _⟩ | ⟨_, _, ha1, _⟩
      · exact hc3 hc3_0
      · exact ha1 ha1_0

set_option maxHeartbeats 600000 in
/-- **Pencil 2B (`S = {2, 4}`, `U_same = {5, 11, 12}`):**
exact `revDirPoly` mirror of Pencil 2A under `c 1 = c 2 = a 0 = a 1 = 0` off `g 1 + g 2 = 0`. -/
private theorem false_of_S24_t12 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 = 0)
    (hg12 : g 1 + g 2 ≠ 0)
    (hc1 : c 1 = 0) (ha0 : a 0 = 0) (ha1 : a 1 = 0)
    (hcase : (a 2 ≠ 0 ∧ c 0 ≠ 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
             (a 2 = 0 ∧ a 4 ≠ 0 ∧ a 5 ≠ 0 ∧ a 4 + a 5 ≠ 0)) :
    False := by
  let S24 : Finset (Fin 5) := {2, 4}
  let U3 : Finset (Fin 15) := {5, 11, 12}
  have hsurj2 := surj_face2_t12 hG hg1 hg2
  have hsurj4 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 4 v = w v := by
    rcases hcase with ⟨ha2, hc0, _, _⟩ | ⟨ha2, ha4, ha5, ha45⟩
    · exact surj_face4_a2c0_t12 hG hc1 ha2 hc0
    · exact surj_face4_a4a5_t12 hG ha2 ha4 ha5 ha45
  have hSURJ : ∀ i ∈ S24, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi
    fin_cases i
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
        tauEntryCodeT12 4 r' col' = tauEntryCodeT12 2 r' col' := by decide
    rw [tauMat_const_eq_codeT12, tauMat_const_eq_codeT12, hcode r hr col]
  obtain ⟨U, M, lam, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_t02 hG (by decide : (2 : Fin 5) ∈ S24)
      (by decide : (4 : Fin 5) ∈ S24) hsurj2 U3 hsame_row hnot_sub
  let m5 : K := M 5; let m11 : K := M 11; let m12 : K := M 12
  let m11' : K := m11 + (lam - 1) * U 11
  let m12' : K := m12 + (lam - 1) * U 12
  have unpack (col : Fin 26) (s4 s2 : List (Fin 15 × Option (Fin 15)))
      (c5 c11 c12 : Option (Option (Fin 15)))
      (h4 : colSpecT12 4 col = s4) (h2 : colSpecT12 2 col = s2)
      (h5 : tauEntryCodeT12 2 5 col = c5)
      (h11 : tauEntryCodeT12 2 11 col = c11)
      (h12 : tauEntryCodeT12 2 12 col = c12) :
      evalColT12 U (cagVec c a g) s4 =
        lam * evalColT12 U (cagVec c a g) s2 +
          (m5 * evalCodeT12 (cagVec c a g) c5 +
           m11 * evalCodeT12 (cagVec c a g) c11 +
           m12 * evalCodeT12 (cagVec c a g) c12) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 2 r col =
        m5 * tauMat (fun _ ↦ cagVec c a g) 2 5 col +
        m11 * tauMat (fun _ ↦ cagVec c a g) 2 11 col +
        m12 * tauMat (fun _ ↦ cagVec c a g) 2 12 col := by
      simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (5 : Fin 15) ≠ 11 by decide, show (5 : Fin 15) ≠ 12 by decide,
        show (11 : Fin 15) ≠ 12 by decide, or_self, not_false_eq_true, m5, m11, m12]
      ring
    rw [hsumU, sum_col_eq_evalColT12 U (cagVec c a g) 4 col s4 h4,
      sum_col_eq_evalColT12 U (cagVec c a g) 2 col s2 h2,
      tauMat_const_eq_codeT12, tauMat_const_eq_codeT12, tauMat_const_eq_codeT12,
      h5, h11, h12] at h
    exact h
  have eq1 : U 13 * c 0 + U 14 * c 0 = U 13 * c 0 * lam + U 14 * c 0 * lam + c 0 * m12' := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)]
      [(12, some 1), (13, some 1), (14, some 1)] none none (some (some 1))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq2 : 0 = c 0 * m11' := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)]
      [(11, some 1), (13, some 2), (14, some 2)] none (some (some 1)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hc1, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq5 : U 0 + U 13 * c 3 + U 14 * c 3 = U 13 * c 3 * lam + c 3 * m11' + c 3 * m12' := by
    have h := unpack 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)]
      [(11, some 4), (12, some 4), (13, some 4)] none (some (some 4)) (some (some 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m11', m12']; linear_combination h
  have eq6 : U 13 * a 5 + U 14 * a 5 = U 13 * a 5 * lam + U 14 * a 5 * lam := by
    have h := unpack 6 [(13, some 10), (14, some 10)] [(13, some 10), (14, some 10)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h; linear_combination h
  have eq7 : U 14 * a 4 = U 1 * lam + U 13 * a 4 * lam + U 14 * a 4 * lam + a 5 * m12' := by
    have h := unpack 7 [(12, some 10), (14, some 9)]
      [(1, none), (12, some 10), (13, some 9), (14, some 9)] none none (some (some 10))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq8 : U 13 * a 4 = U 14 * a 3 * lam + a 4 * m12' := by
    have h := unpack 8 [(12, some 9), (13, some 9)] [(12, some 9), (14, some 8)]
      none none (some (some 9)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq9 : U 1 + U 13 * a 3 + U 14 * a 3 = U 13 * a 3 * lam + a 3 * m12' := by
    have h := unpack 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)]
      [(12, some 8), (13, some 8)] none none (some (some 8))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq10 : U 14 * a 2 = U 13 * a 2 * lam + U 14 * a 2 * lam + U 2 * lam + a 5 * m11' := by
    have h := unpack 10 [(11, some 10), (14, some 7)]
      [(2, none), (11, some 10), (13, some 7), (14, some 7)] none (some (some 10)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq11 : U 13 * a 2 = a 4 * m11' := by
    have h := unpack 11 [(11, some 9), (13, some 7)] [(11, some 9), (14, some 6)]
      none (some (some 9)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha1, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq12 : U 2 = a 3 * m11' := by
    have h := unpack 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)]
      [(11, some 8), (13, some 6)] none (some (some 8)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha1, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq15 : U 4 = 0 := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)]
      [(11, some 5), (12, some 5)] none (some (some 5)) (some (some 5))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha0, mul_zero, add_zero] at h; linear_combination h
  have eq14 : U 3 = U 4 * lam := by
    have h := unpack 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)]
      [(4, none), (11, some 6), (12, some 6), (13, some 5)] none (some (some 6)) (some (some 6))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha0, ha1, mul_zero, add_zero] at h; linear_combination h
  have hU3 : U 3 = 0 := by rw [eq14, eq15, zero_mul]
  have eq13 : 0 = a 2 * (m11' + m12') := by
    have h := unpack 13 [(11, some 7), (12, some 7)]
      [(3, none), (11, some 7), (12, some 7), (14, some 5)] none (some (some 7)) (some (some 7))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, ha0, hU3, mul_zero, add_zero] at h
    dsimp only [m11', m12']; linear_combination h
  have eq16 : 0 = U 10 * lam := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg3, mul_zero, add_zero] at h; linear_combination h
  have eq17 : 0 = U 14 * g 2 * lam := by
    have h := unpack 17 [(13, some 14)] [(14, some 13)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg3, mul_zero, add_zero] at h; linear_combination h
  have eq18 : U 10 + U 13 * g 2 + U 14 * g 2 = U 13 * g 2 * lam := by
    have h := unpack 18 [(10, none), (13, some 13), (14, some 13)] [(13, some 13)]
      none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h; linear_combination h
  have eq19 : 0 = U 14 * g 1 * lam + U 9 * lam := by
    have h := unpack 19 [(12, some 14)] [(9, none), (12, some 14), (14, some 12)]
      none none (some (some 14)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg3, mul_zero, add_zero] at h; linear_combination h
  have eq20 : U 14 * g 1 + U 9 = U 13 * g 1 * lam + U 8 * lam + g 2 * m12' := by
    have h := unpack 20 [(9, none), (12, some 13), (14, some 12)]
      [(8, none), (12, some 13), (13, some 12)] none none (some (some 13))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq21 : U 13 * g 1 + U 8 = g 1 * m12' := by
    have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(12, some 12)]
      none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
    dsimp only [m12']; linear_combination h
  have eq22 : 0 = U 7 * lam := by
    have h := unpack 22 [(11, some 14)] [(7, none), (11, some 14), (14, some 11)]
      none (some (some 14)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg0, hg3, mul_zero, add_zero] at h; linear_combination h
  have eq23 : U 7 = U 6 * lam + g 2 * m11' := by
    have h := unpack 23 [(7, none), (11, some 13), (14, some 11)]
      [(6, none), (11, some 13), (13, some 11)] none (some (some 13)) none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg0, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have eq24 : U 6 = g 1 * m11' := by
    have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(11, some 12)]
      none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColT12, evalCodeT12, cagVec, hg0, mul_zero, add_zero] at h
    dsimp only [m11']; linear_combination h
  have hnot_hi0 : ¬ (U 13 = 0 ∧ U 14 = 0 ∧ m11' = 0 ∧ m12' = 0) := by
    rintro ⟨h13, h14, h11, h12⟩
    have h0 : U 0 = 0 := by rw [h13, h14, h11, h12] at eq5; linear_combination eq5
    have h1 : U 1 = 0 := by rw [h13, h14, h12] at eq9; linear_combination eq9
    have h2 : U 2 = 0 := by rw [h11] at eq12; linear_combination eq12
    have h6 : U 6 = 0 := by rw [h11] at eq24; linear_combination eq24
    have h7 : U 7 = 0 := by rw [h6, h11] at eq23; linear_combination eq23
    have h8 : U 8 = 0 := by rw [h13, h12] at eq21; linear_combination eq21
    have h9 : U 9 = 0 := by rw [h13, h14, h8, h12] at eq20; linear_combination eq20
    have h10 : U 10 = 0 := by rw [h13, h14] at eq18; linear_combination eq18
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  by_cases hlam0 : lam = 0
  · subst hlam0
    rcases hcase with ⟨ha2, hc0, ha4, ha5⟩ | ⟨ha2, ha4, ha5, ha45⟩
    · have hm11 : m11' = 0 := (mul_eq_zero.mp eq2.symm).resolve_left hc0
      have hm12 : m12' = 0 := by
        rw [hm11, zero_add] at eq13
        exact (mul_eq_zero.mp eq13.symm).resolve_left ha2
      have h13 : U 13 = 0 := by rw [ha4, zero_mul] at eq11; exact (mul_eq_zero.mp eq11).resolve_right ha2
      have h14 : U 14 = 0 := by
        rw [ha5] at eq10
        exact (mul_eq_zero.mp (by linear_combination eq10 : U 14 * a 2 = 0)).resolve_right ha2
      exact hnot_hi0 ⟨h13, h14, hm11, hm12⟩
    · have hm11 : m11' = 0 := by
        rw [ha2] at eq10
        exact (mul_eq_zero.mp (by linear_combination -eq10 : a 5 * m11' = 0)).resolve_left ha5
      have h13_eq : U 13 = m12' := by
        have h : (U 13 - m12') * a 4 = 0 := by linear_combination eq8
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right ha4)
      have h14_eq : U 14 = -m12' := by
        have h : (U 13 + U 14) * a 5 = 0 := by linear_combination eq6
        have h' : U 13 + U 14 = 0 := (mul_eq_zero.mp h).resolve_right ha5
        linear_combination h' - h13_eq
      have hm12 : m12' = 0 := by
        have h : m12' * (a 4 + a 5) = 0 := by
          rw [h14_eq] at eq7; linear_combination -eq7
        exact (mul_eq_zero.mp h).resolve_right ha45
      exact hnot_hi0 ⟨by rw [h13_eq, hm12], by rw [h14_eq, hm12, neg_zero], hm11, hm12⟩
  · have hU10 : U 10 = 0 := (mul_eq_zero.mp eq16.symm).resolve_right hlam0
    have hU14 : U 14 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp eq17.symm).resolve_right hlam0)).resolve_right hg2
    have hU9 : U 9 = 0 := by
      rw [hU14, zero_mul, zero_mul, zero_add] at eq19
      exact (mul_eq_zero.mp eq19.symm).resolve_right hlam0
    have hU7 : U 7 = 0 := (mul_eq_zero.mp eq22.symm).resolve_right hlam0
    by_cases hlam1 : lam = 1
    · subst hlam1
      have hm11 : m11' = 0 := by
        have h : (g 1 + g 2) * m11' = 0 := by rw [hU7] at eq23; linear_combination -eq23 - eq24
        exact (mul_eq_zero.mp h).resolve_left hg12
      have hm12 : m12' = 0 := by
        have h : (g 1 + g 2) * m12' = 0 := by
          rw [hU14, hU9] at eq20; linear_combination -eq20 - eq21
        exact (mul_eq_zero.mp h).resolve_left hg12
      have hU13_ne : U 13 ≠ 0 := fun h13 ↦ hnot_hi0 ⟨h13, hU14, hm11, hm12⟩
      have ha2_0 : a 2 = 0 := by
        rw [hm11, mul_zero] at eq11
        exact (mul_eq_zero.mp eq11).resolve_left hU13_ne
      have ha4_0 : a 4 = 0 := by
        rw [hU14, hm12] at eq8
        exact (mul_eq_zero.mp (by linear_combination eq8 : U 13 * a 4 = 0)).resolve_left hU13_ne
      rcases hcase with ⟨ha2, _, _, _⟩ | ⟨_, ha4, _, _⟩
      · exact ha2 ha2_0
      · exact ha4 ha4_0
    · have hU13 : U 13 = 0 := by
        rw [hU10, hU14] at eq18
        have h : U 13 * g 2 * (1 - lam) = 0 := by linear_combination eq18
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right
          (sub_ne_zero.mpr (Ne.symm hlam1)))).resolve_right hg2
      have hm_nz : m11' ≠ 0 ∨ m12' ≠ 0 := by
        by_contra hall; push Not at hall
        exact hnot_hi0 ⟨hU13, hU14, hall.1, hall.2⟩
      have hc0_0 : c 0 = 0 := by
        rcases hm_nz with hm11 | hm12
        · exact (mul_eq_zero.mp eq2.symm).resolve_right hm11
        · rw [hU13, hU14] at eq1
          exact (mul_eq_zero.mp (by linear_combination -eq1 : c 0 * m12' = 0)).resolve_right hm12
      have ha4_0 : a 4 = 0 := by
        rcases hm_nz with hm11 | hm12
        · rw [hU13, zero_mul] at eq11
          exact (mul_eq_zero.mp eq11.symm).resolve_right hm11
        · rw [hU13, hU14] at eq8
          exact (mul_eq_zero.mp (by linear_combination -eq8 : a 4 * m12' = 0)).resolve_right hm12
      rcases hcase with ⟨_, hc0, _, _⟩ | ⟨_, ha4, _, _⟩
      · exact hc0 hc0_0
      · exact ha4 ha4_0

/-! ### Section 3: Master Certificate Theorem for `{1, 2}` -/

set_option maxHeartbeats 800000 in
/-- **Dual-Pencil Closure of `{1, 2}` (`g 0 = 0, g 3 = 0, g 1 ≠ 0, g 2 ≠ 0`) off `g 1 + g 2 = 0`:**
discharges ALL 754 generic non-survivor supports of `{1, 2}` directly from
`S2ZClosureBlockedPerturbed Q` using Pencils `S = {1, 3}`, `S = {0, 2}`, and `S = {2, 4}`
with zero Bézout identities. -/
theorem two12_on_special_locus_of_s2ZClosureBlockedPerturbed [IsAlgClosed K]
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
    two12BadG (g 1) (g 2) ∨
    (c 1 * g 1 = c 2 * g 2 ∧ a 5 * g 1 = a 4 * g 2 ∧ a 1 * g 1 = a 0 * g 2 ∧
      (c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0)) ∨
    (c 1 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
    (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
    (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧
      (a 0 = 0 ∨ a 1 = 0 ∨ a 0 + a 1 = 0)) ∨
    (c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧
      (a 4 = 0 ∨ a 5 = 0 ∨ a 4 + a 5 = 0)) ∨
    (∃ t₀ t₁ : K, (t₀ ≠ 0 ∨ t₁ ≠ 0) ∧
      c 0 * t₁ = 0 ∧ c 3 * t₀ = 0 ∧
      c 1 * t₀ + c 2 * t₁ = 0 ∧
      (c 0 * g 1 - c 2 * g 2) * t₀ + (c 1 * g 1 - c 3 * g 2) * t₁ = 0 ∧
      a 4 * t₁ = 0 ∧ a 1 * t₀ = 0 ∧
      (a 3 * g 2 - a 5 * g 1) * t₁ = 0 ∧
      (a 0 * g 2 - a 3 * g 1) * t₀ = 0 ∧
      (a 0 * g 2 ^ 2 - a 1 * g 1 * g 2 + a 2 * g 1 ^ 2) * t₁ +
        (a 2 * g 2 ^ 2 - a 4 * g 1 * g 2 + a 5 * g 1 ^ 2) * t₀ = 0) := by
  by_cases hbad : two12BadG (g 1) (g 2)
  · exact Or.inl hbad
  · right
    have hg12 : g 1 + g 2 ≠ 0 := hbad
    have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
        tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 hW123
    by_cases hnz1 : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0
    · by_cases hnz3 : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0
      · -- **PENCIL 1: Both Face `1` and Face `3` are surjective (`S = {1, 3}`, `U_same = {7, 11, 14}`).**
        let S13 : Finset (Fin 5) := {1, 3}
        let U3 : Finset (Fin 15) := {7, 11, 14}
        have hsurj1 := surj_face1_of_nz_t12 hG hg1 hnz1
        have hsurj3 := surj_face3_of_nz_t12 hG hg2 hnz3
        have hSURJ : ∀ i ∈ S13, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
            ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
          intro i hi
          fin_cases i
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
              tauEntryCodeT12 3 r' col' = tauEntryCodeT12 1 r' col' := by decide
          rw [tauMat_const_eq_codeT12, tauMat_const_eq_codeT12, hcode r hr col]
        obtain ⟨U, M, lam, hU_nz, _, _, hrel⟩ :=
          exists_left_eigenvector_mod_same_t02 hG (by decide : (1 : Fin 5) ∈ S13)
            (by decide : (3 : Fin 5) ∈ S13) hsurj1 U3 hsame_row hnot_sub
        let m7 : K := M 7; let m11 : K := M 11; let m14 : K := M 14
        let m11' : K := m11 + (lam - 1) * U 11
        let m14' : K := m14 + (lam - 1) * U 14
        have unpack (col : Fin 26) (s3 s1 : List (Fin 15 × Option (Fin 15)))
            (c7 c11 c14 : Option (Option (Fin 15)))
            (h3 : colSpecT12 3 col = s3) (h1 : colSpecT12 1 col = s1)
            (h7 : tauEntryCodeT12 1 7 col = c7)
            (h11 : tauEntryCodeT12 1 11 col = c11)
            (h14 : tauEntryCodeT12 1 14 col = c14) :
            evalColT12 U (cagVec c a g) s3 =
              lam * evalColT12 U (cagVec c a g) s1 +
                (m7 * evalCodeT12 (cagVec c a g) c7 +
                 m11 * evalCodeT12 (cagVec c a g) c11 +
                 m14 * evalCodeT12 (cagVec c a g) c14) := by
          have h := hrel col
          have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 1 r col =
              m7 * tauMat (fun _ ↦ cagVec c a g) 1 7 col +
              m11 * tauMat (fun _ ↦ cagVec c a g) 1 11 col +
              m14 * tauMat (fun _ ↦ cagVec c a g) 1 14 col := by
            simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              show (7 : Fin 15) ≠ 11 by decide, show (7 : Fin 15) ≠ 14 by decide,
              show (11 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m7, m11, m14]
            ring
          rw [hsumU, sum_col_eq_evalColT12 U (cagVec c a g) 3 col s3 h3,
            sum_col_eq_evalColT12 U (cagVec c a g) 1 col s1 h1,
            tauMat_const_eq_codeT12, tauMat_const_eq_codeT12, tauMat_const_eq_codeT12,
            h7, h11, h14] at h
          exact h
        -- Pure-`g` equations (`cols 16..25`):
        have eq16 : 0 = U 10 * lam := by
          have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)]
            none none (some (some 14)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, hg3, mul_zero, add_zero] at h; linear_combination h
        have eq17 : U 10 = U 9 * lam + g 2 * m14' := by
          have h := unpack 17 [(10, none), (13, some 14), (14, some 13)]
            [(9, none), (12, some 14), (14, some 13)] none none (some (some 13))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, hg3, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq18 : U 13 * g 2 = U 12 * g 2 * lam + U 13 * g 2 * lam + U 8 * lam := by
          have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)]
            none none none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h; linear_combination h
        have eq19 : U 9 = g 1 * m14' := by
          have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(14, some 12)]
            none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, hg3, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq20 : U 12 * g 2 = U 13 * g 1 * lam := by
          have h := unpack 20 [(12, some 13)] [(13, some 12)]
            none none none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h; linear_combination h
        have eq21 : U 12 * g 1 + U 13 * g 1 + U 8 = U 12 * g 1 * lam := by
          have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(12, some 12)]
            none none none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h; linear_combination h
        have eq23 : 0 = U 6 * lam + g 2 * m11' := by
          have h := unpack 23 [(11, some 13)] [(6, none), (11, some 13), (13, some 11)]
            none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, hg0, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq24 : U 6 = U 5 * lam + g 1 * m11' := by
          have h := unpack 24 [(6, none), (11, some 12), (13, some 11)]
            [(5, none), (11, some 12), (12, some 11)] none (some (some 12)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, hg0, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq25 : U 5 = 0 := by
          have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)]
            none (some (some 11)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, hg0, mul_zero, add_zero] at h; linear_combination h
        -- `(c, a)` equations (`cols 1..15`, omitting unused `col 9`):
        have eq1 : U 12 * c 0 + U 13 * c 0 = U 12 * c 0 * lam + U 13 * c 0 * lam + c 0 * m14' := by
          have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)]
            [(12, some 1), (13, some 1), (14, some 1)] none none (some (some 1))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq2 : U 13 * c 1 = U 0 * lam + U 12 * c 1 * lam + U 13 * c 1 * lam + c 0 * m11' + c 1 * m14' := by
          have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)]
            [(0, none), (11, some 1), (12, some 2), (13, some 2), (14, some 2)]
            none (some (some 1)) (some (some 2)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq3 : U 12 * c 1 = U 13 * c 2 * lam + c 1 * m11' + c 2 * m14' := by
          have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)]
            [(11, some 2), (13, some 3), (14, some 3)] none (some (some 2)) (some (some 3))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq4 : U 0 + U 12 * c 2 + U 13 * c 2 = U 12 * c 2 * lam + c 2 * m11' + c 3 * m14' := by
          have h := unpack 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)]
            [(11, some 3), (12, some 3), (14, some 4)] none (some (some 3)) (some (some 4))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq5 : U 12 * c 3 + U 13 * c 3 = U 12 * c 3 * lam + U 13 * c 3 * lam + c 3 * m11' := by
          have h := unpack 5 [(11, some 4), (12, some 4), (13, some 4)]
            [(11, some 4), (12, some 4), (13, some 4)] none (some (some 4)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq6 : U 13 * a 5 = U 1 * lam + U 12 * a 5 * lam + U 13 * a 5 * lam + a 5 * m14' := by
          have h := unpack 6 [(13, some 10), (14, some 10)]
            [(1, none), (12, some 10), (13, some 10), (14, some 10)] none none (some (some 10))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq7 : U 12 * a 5 = U 13 * a 4 * lam + a 4 * m14' := by
          have h := unpack 7 [(12, some 10), (14, some 9)] [(13, some 9), (14, some 9)]
            none none (some (some 9)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq8 : U 1 + U 12 * a 4 + U 13 * a 4 = U 12 * a 4 * lam + a 3 * m14' := by
          have h := unpack 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)]
            [(12, some 9), (14, some 8)] none none (some (some 8))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq10 : 0 = U 13 * a 2 * lam + U 2 * lam + a 2 * m14' + a 5 * m11' := by
          have h := unpack 10 [(11, some 10), (14, some 7)]
            [(2, none), (11, some 10), (13, some 7), (14, some 7)] none (some (some 10)) (some (some 7))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq11 : U 13 * a 2 + U 2 = U 12 * a 2 * lam + U 3 * lam + a 1 * m14' + a 4 * m11' := by
          have h := unpack 11 [(2, none), (11, some 9), (13, some 7), (14, some 6)]
            [(3, none), (11, some 9), (12, some 7), (14, some 6)] none (some (some 9)) (some (some 6))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq12 : U 13 * a 1 = U 12 * a 1 * lam + U 13 * a 1 * lam + U 4 * lam + a 3 * m11' := by
          have h := unpack 12 [(11, some 8), (13, some 6)]
            [(4, none), (11, some 8), (12, some 6), (13, some 6)] none (some (some 8)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq13 : U 12 * a 2 + U 3 = a 0 * m14' + a 2 * m11' := by
          have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)]
            [(11, some 7), (14, some 5)] none (some (some 7)) (some (some 5))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11', m14']; linear_combination h
        have eq14 : U 12 * a 1 = U 13 * a 0 * lam + a 1 * m11' := by
          have h := unpack 14 [(11, some 6), (12, some 6)] [(11, some 6), (13, some 5)]
            none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have eq15 : U 12 * a 0 + U 13 * a 0 + U 4 = U 12 * a 0 * lam + a 0 * m11' := by
          have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)]
            [(11, some 5), (12, some 5)] none (some (some 5)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT12, evalCodeT12, cagVec, mul_zero, add_zero] at h
          dsimp only [m11']; linear_combination h
        have hnot_hi0 : ¬ (U 12 = 0 ∧ U 13 = 0 ∧ m11' = 0 ∧ m14' = 0) := by
          rintro ⟨h12, h13, h11, h14⟩
          have h6 : U 6 = 0 := by rw [eq25, h11] at eq24; linear_combination eq24
          have h8 : U 8 = 0 := by rw [h12, h13] at eq21; linear_combination eq21
          have h9 : U 9 = 0 := by rw [h14] at eq19; linear_combination eq19
          have h10 : U 10 = 0 := by rw [h9, h14] at eq17; linear_combination eq17
          have h0 : U 0 = 0 := by rw [h12, h13, h11, h14] at eq4; linear_combination eq4
          have h1 : U 1 = 0 := by rw [h12, h13, h14] at eq8; linear_combination eq8
          have h3 : U 3 = 0 := by rw [h12, h11, h14] at eq13; linear_combination eq13
          have h2 : U 2 = 0 := by rw [h12, h13, h3, h11, h14] at eq11; linear_combination eq11
          have h4 : U 4 = 0 := by rw [h12, h13, h11] at eq15; linear_combination eq15
          obtain ⟨r, hr, hne⟩ := hU_nz
          fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
        by_cases hlam0 : lam = 0
        · -- `lam = 0` contradicts Face `3` surjectivity (`hnz3`)!
          exfalso
          subst hlam0
          have hm11 : m11' = 0 :=
            (mul_eq_zero.mp (by linear_combination -eq23 : g 2 * m11' = 0)).resolve_left hg2
          have h12 : U 12 = 0 :=
            (mul_eq_zero.mp (by linear_combination eq20 : U 12 * g 2 = 0)).resolve_right hg2
          have h13 : U 13 = 0 :=
            (mul_eq_zero.mp (by linear_combination eq18 : U 13 * g 2 = 0)).resolve_right hg2
          have hm14 : m14' ≠ 0 := fun h14 ↦ hnot_hi0 ⟨h12, h13, hm11, h14⟩
          simp only [h12, h13, hm11] at eq1 eq2 eq3 eq6 eq7 eq10
          have hc0 : c 0 = 0 :=
            (mul_eq_zero.mp (by linear_combination -eq1 : c 0 * m14' = 0)).resolve_right hm14
          have hc1 : c 1 = 0 :=
            (mul_eq_zero.mp (by linear_combination -eq2 : c 1 * m14' = 0)).resolve_right hm14
          have hc2 : c 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination -eq3 : c 2 * m14' = 0)).resolve_right hm14
          have ha5 : a 5 = 0 :=
            (mul_eq_zero.mp (by linear_combination -eq6 : a 5 * m14' = 0)).resolve_right hm14
          have ha4 : a 4 = 0 :=
            (mul_eq_zero.mp (by linear_combination -eq7 : a 4 * m14' = 0)).resolve_right hm14
          have ha2 : a 2 = 0 :=
            (mul_eq_zero.mp (by linear_combination -eq10 : a 2 * m14' = 0)).resolve_right hm14
          rcases hnz3 with h | h | h | h | h | h <;> tauto
        · have hU10 : U 10 = 0 := (mul_eq_zero.mp eq16.symm).resolve_right hlam0
          by_cases hlg : lam * g 1 + g 2 = 0
          · -- **BRANCH `lam * g 1 + g 2 = 0`:** forces the codimension-`≥ 5` `(t₀, t₁)` locus!
            right; right; right; right; right
            have hlam1 : lam ≠ 1 := fun h1 ↦ hg12 (by rw [h1, one_mul] at hlg; exact hlg)
            have hU13 : U 13 = 0 := by
              have hcub : -(U 13 * (lam - 1) * (g 1 ^ 2 * lam ^ 2 + g 1 * g 2 * lam + g 2 ^ 2)) = 0 := by
                linear_combination g 2 * (eq18 + lam * eq21) + lam * (g 2 - g 1 + lam * g 1) * eq20
              have hquad : g 1 ^ 2 * lam ^ 2 + g 1 * g 2 * lam + g 2 ^ 2 = g 2 ^ 2 := by
                linear_combination g 1 * lam * hlg
              rw [hquad] at hcub
              exact (mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp hcub)).resolve_right
                (pow_ne_zero 2 hg2))).resolve_right (sub_ne_zero.mpr hlam1)
            have hU12 : U 12 = 0 := by
              rw [hU13, zero_mul, zero_mul] at eq20
              exact (mul_eq_zero.mp eq20).resolve_right hg2
            have hm_nz : m11' ≠ 0 ∨ m14' ≠ 0 := by
              by_contra hall; push Not at hall
              exact hnot_hi0 ⟨hU12, hU13, hall.1, hall.2⟩
            simp only [hU12, hU13] at eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq10 eq11 eq12 eq13 eq14 eq15
            refine ⟨m11', m14', hm_nz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · linear_combination -eq1
            · linear_combination -eq5
            · linear_combination -eq3
            · linear_combination -g 1 * (eq2 + lam * eq4) - (c 2 * m11' + c 3 * m14') * hlg
            · linear_combination -eq7
            · linear_combination -eq14
            · linear_combination g 1 * (eq6 + lam * eq8) + a 3 * m14' * hlg
            · linear_combination g 1 * (eq12 + lam * eq15) + a 0 * m11' * hlg
            · linear_combination -g 1 ^ 2 * (eq10 + lam * eq11 + lam ^ 2 * eq13) -
                g 1 * (a 1 * m14' + a 4 * m11') * hlg -
                (lam * g 1 - g 2) * (a 0 * m14' + a 2 * m11') * hlg
          · -- **BRANCH `lam ≠ 0 ∧ lam * g 1 + g 2 ≠ 0`:**
            -- Uniformly covers BOTH `lam = 1` and `lam^2*g1^2 + lam*g1*g2 + g2^2 = 0`!
            have hm14 : m14' = 0 := by
              have h : (lam * g 1 + g 2) * m14' = 0 := by
                rw [hU10] at eq17; linear_combination -eq17 - lam * eq19
              exact (mul_eq_zero.mp h).resolve_left hlg
            have hm11 : m11' = 0 := by
              have h : (lam * g 1 + g 2) * m11' = 0 := by
                rw [eq25] at eq24; linear_combination -eq23 - lam * eq24
              exact (mul_eq_zero.mp h).resolve_left hlg
            have hU13_ne : U 13 ≠ 0 := fun h13 ↦ by
              have h12 : U 12 = 0 := by
                rw [h13, zero_mul, zero_mul] at eq20
                exact (mul_eq_zero.mp eq20).resolve_right hg2
              exact hnot_hi0 ⟨h12, h13, hm11, hm14⟩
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
                  · exact Or.inr (Or.inr (Or.inl ⟨hc0, hc1, hc2, hc3, ha0, ha1, ha4, ha5⟩))
                  · exfalso
                    exact false_of_S24_t12 hP hα hN hG hg0 hg1 hg2 hg3 hg12 hc1 ha0 ha1
                      (Or.inl ⟨ha2, hc0, ha4, ha5⟩)
                · exfalso
                  exact false_of_S02_t12 hP hα hN hG hg0 hg1 hg2 hg3 hg12 hc2 ha4 ha5
                    (Or.inl ⟨ha2, hc3, ha0, ha1⟩)
      · -- **Face `3` fails (`c 0 = c 1 = c 2 = a 2 = a 4 = a 5 = 0`):** apply Pencil 2A (`S = {0, 2}`)!
        push Not at hnz3
        obtain ⟨hc0, hc1, hc2, ha2, ha4, ha5⟩ := hnz3
        by_cases hspec : a 0 = 0 ∨ a 1 = 0 ∨ a 0 + a 1 = 0
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha4, ha5, hspec⟩)))
        · exfalso
          push Not at hspec
          exact false_of_S02_t12 hP hα hN hG hg0 hg1 hg2 hg3 hg12 hc2 ha4 ha5
            (Or.inr ⟨ha2, hspec.1, hspec.2.1, hspec.2.2⟩)
    · -- **Face `1` fails (`c 1 = c 2 = c 3 = a 0 = a 1 = a 2 = 0`):** apply Pencil 2B (`S = {2, 4}`)!
      push Not at hnz1
      obtain ⟨hc1, hc2, hc3, ha0, ha1, ha2⟩ := hnz1
      by_cases hspec : a 4 = 0 ∨ a 5 = 0 ∨ a 4 + a 5 = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc1, hc2, hc3, ha0, ha1, ha2, hspec⟩))))
      · exfalso
        push Not at hspec
        exact false_of_S24_t12 hP hα hN hG hg0 hg1 hg2 hg3 hg12 hc1 ha0 ha1
          (Or.inr ⟨ha2, hspec.1, hspec.2.1, hspec.2.2⟩)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
