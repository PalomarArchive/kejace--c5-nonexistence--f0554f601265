/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# World II, Subcase S2, `Sing`: Dual-Pencil Certificate Closure of `{0, 2}` (`World2S2ZCertTwo02`)

Discharges ALL 762 generic non-survivor supports of the `|W₃| = 2` canonical orbit `{0, 2}`
(1,524 in the `revDirPoly` orbit `{0, 2} ∪ {1, 3}`, where `g 1 = 0, g 3 = 0, g 0 ≠ 0, g 2 ≠ 0`)
directly from `S2ZClosureBlockedPerturbed Q` via the **Quotient Dual Pencils Lemma**
(`exists_left_eigenvector_mod_same_t02`):

1. **Half 1 (`c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0`):**
   Work on `S = {0, 3}` with `U_same = {14}` (`hP.2.1` `CODIM1_SINGLE`).
   The `(T_3, T_0)` pure-`g` pencil has characteristic polynomial
   `-lam * (lam - 1) * (g 0 * lam ^ 2 + g 2) * (g 0 ^ 3 * lam ^ 5 - g 2 ^ 3)`:
   - `lam = 0` forces `c 0 = c 1 = c 2 = a 2 = a 4 = a 5 = 0` (contradicting the case!).
   - `lam = 1` forces `c 0 = c 2 = a 0 = a 3 = a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2`.
   - `lam ^ 2 * g 0 + g 2 = 0` forces the codimension-`≥ 2` `√(-g 2 / g 0)` locus.
   - `lam ^ 5 * g 0 ^ 3 = g 2 ^ 3` forces `c = 0 ∧ a 0 = a 1 = a 3 = a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2`
     (via a tiny 17-term Bézout identity!) outside `two02BadG (g 0) (g 2)`.
2. **Half 2 (`c 0 = c 1 = c 2 = a 2 = a 4 = a 5 = 0`):**
   If `a 3 ≠ 0`, work on `S = {0, 2}` with `U_same = {10, 13, 14}` (`det = -a 3 ^ 3 * g 2 ≠ 0`),
   which immediately forces the same `√(-g 2 / g 0)` locus (or `a 3 = 0`!).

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

/-! ### Section 1: Surjectivity on `S = {0, 3}` and `S = {0, 2}` & Column Extraction -/

private def surjCode4T02 (i : Fin 5) (cols : Fin 4 → Fin 15) (q k : Fin 4) : Option (Fin 15) :=
  tauW3Src (i.succAbove q) (tauW3Col i (cols k))

private theorem surjBlock4_const_applyT02 (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tab : Fin 4 → Fin 4 → Option (Fin 15)) (htab : ∀ q k, surjCode4T02 i cols q k = tab q k)
    (q k : Fin 4) :
    surjBlock4 (fun _ ↦ v) i cols q k = (tab q k).elim 0 v := by
  have h1 := htab q k
  unfold surjCode4T02 at h1
  unfold surjBlock4
  simp only [Matrix.of_apply, h1]

private theorem surj_face0_t02 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4T02 0 ![11, 12, 13, 14] q k =
      ![![some 11, none, none, none], ![none, some 11, none, none],
        ![none, none, some 11, none], ![none, none, none, some 11]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![11, 12, 13, 14]).det = g 0 ^ 4 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyT02 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact pow_ne_zero 4 hg0

private theorem surj_face3_of_nz_t02 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg2 : g 2 ≠ 0)
    (hnz : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 3 v = w v := by
  by_cases hc0 : c 0 ≠ 0
  · refine surj_of_surjBlock4_det_ne_zero hG ![1, 11, 12, 13] ?_
    have htab : ∀ q k, surjCode4T02 3 ![1, 11, 12, 13] q k =
        ![![none, some 13, none, none], ![some 1, none, some 13, none],
          ![some 1, none, none, some 13], ![some 1, none, none, none]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![1, 11, 12, 13]).det = -(c 0 * g 2 ^ 3) := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_applyT02 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hc0 (pow_ne_zero 3 hg2))
  · by_cases hc1 : c 1 ≠ 0
    · refine surj_of_surjBlock4_det_ne_zero hG ![2, 11, 12, 13] ?_
      have htab : ∀ q k, surjCode4T02 3 ![2, 11, 12, 13] q k =
          ![![some 1, some 13, none, none], ![none, none, some 13, none],
            ![some 2, none, none, some 13], ![some 2, none, none, none]] q k := by decide
      have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![2, 11, 12, 13]).det = -(c 1 * g 2 ^ 3) := by
        rw [det_fin_four_ce]
        simp [surjBlock4_const_applyT02 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]; ring
      rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hc1 (pow_ne_zero 3 hg2))
    · by_cases hc2 : c 2 ≠ 0
      · refine surj_of_surjBlock4_det_ne_zero hG ![3, 11, 12, 13] ?_
        have htab : ∀ q k, surjCode4T02 3 ![3, 11, 12, 13] q k =
            ![![some 2, some 13, none, none], ![some 2, none, some 13, none],
              ![none, none, none, some 13], ![some 3, none, none, none]] q k := by decide
        have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![3, 11, 12, 13]).det = -(c 2 * g 2 ^ 3) := by
          rw [det_fin_four_ce]
          simp [surjBlock4_const_applyT02 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
            -mul_eq_mul_right_iff]; ring
        rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero hc2 (pow_ne_zero 3 hg2))
      · by_cases ha2 : a 2 ≠ 0
        · refine surj_of_surjBlock4_det_ne_zero hG ![7, 11, 12, 13] ?_
          have htab : ∀ q k, surjCode4T02 3 ![7, 11, 12, 13] q k =
              ![![some 10, some 13, none, none], ![none, none, some 13, none],
                ![none, none, none, some 13], ![some 7, none, none, none]] q k := by decide
          have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![7, 11, 12, 13]).det = -(a 2 * g 2 ^ 3) := by
            rw [det_fin_four_ce]
            simp [surjBlock4_const_applyT02 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
              -mul_eq_mul_right_iff]; ring
          rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero ha2 (pow_ne_zero 3 hg2))
        · by_cases ha4 : a 4 ≠ 0
          · refine surj_of_surjBlock4_det_ne_zero hG ![9, 11, 12, 13] ?_
            have htab : ∀ q k, surjCode4T02 3 ![9, 11, 12, 13] q k =
                ![![none, some 13, none, none], ![some 10, none, some 13, none],
                  ![none, none, none, some 13], ![some 9, none, none, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![9, 11, 12, 13]).det = -(a 4 * g 2 ^ 3) := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyT02 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
                -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero ha4 (pow_ne_zero 3 hg2))
          · push Not at hc0 hc1 hc2 ha2 ha4
            have ha5 : a 5 ≠ 0 := by rcases hnz with h | h | h | h | h | h <;> tauto
            refine surj_of_surjBlock4_det_ne_zero hG ![7, 9, 10, 13] ?_
            have htab : ∀ q k, surjCode4T02 3 ![7, 9, 10, 13] q k =
                ![![some 10, none, none, none], ![none, some 10, none, none],
                  ![none, none, some 10, some 13], ![some 7, some 9, some 10, none]] q k := by decide
            have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![7, 9, 10, 13]).det = -(a 5 ^ 3 * g 2) := by
              rw [det_fin_four_ce]
              simp [surjBlock4_const_applyT02 _ _ _ _ htab, cagVec, ha2, ha4,
                -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]; ring
            rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 ha5) hg2)

private theorem surj_face2_of_a3_t02 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg2 : g 2 ≠ 0) (ha4 : a 4 = 0) (ha3 : a 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![6, 8, 9, 13] ?_
  have htab : ∀ q k, surjCode4T02 2 ![6, 8, 9, 13] q k =
      ![![some 8, none, none, none], ![none, some 8, some 9, none],
        ![some 6, some 8, none, some 13], ![none, none, some 8, none]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![6, 8, 9, 13]).det = -(a 3 ^ 3 * g 2) := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyT02 _ _ _ _ htab, cagVec, ha4, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 ha3) hg2)

private def tauEntryCodeT02 (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

private def evalCodeT02 (v : Fin 15 → K) : Option (Option (Fin 15)) → K
  | none => 0
  | some none => 1
  | some (some s) => v s

private theorem tauMat_const_eq_codeT02 (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ v) i r col = evalCodeT02 v (tauEntryCodeT02 i r col) := by
  unfold tauMat tauEntryCodeT02
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

private def colSpecAuxT02 (i : Fin 5) (col : Fin 26) :
    List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCodeT02 i r col with
    | none => colSpecAuxT02 i col rs
    | some code => (r, code) :: colSpecAuxT02 i col rs

private def colSpecT02 (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  colSpecAuxT02 i col (List.finRange 15)

private def evalColT02 (U v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: ts => U r + evalColT02 U v ts
  | (r, some s) :: ts => U r * v s + evalColT02 U v ts

private theorem list_sum_col_eq_evalColT02 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    ∀ rs : List (Fin 15),
      (rs.map fun r ↦ U r * tauMat (fun _ ↦ v) i r col).sum =
        evalColT02 U v (colSpecAuxT02 i col rs)
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, colSpecAuxT02,
      list_sum_col_eq_evalColT02 U v i col rs]
    rw [tauMat_const_eq_codeT02]
    cases tauEntryCodeT02 i r col with
    | none => simp [evalCodeT02]
    | some code =>
      cases code with
      | none => simp [evalColT02, evalCodeT02]
      | some s => simp [evalColT02, evalCodeT02]

private theorem sum_col_eq_evalColT02 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : colSpecT02 i col = spec) :
    ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = evalColT02 U v spec := by
  rw [← hspec, colSpecT02, ← list_sum_col_eq_evalColT02 U v i col (List.finRange 15)]
  rw [← Fin.sum_univ_def]

/-! ### Section 2: Quotient Dual Pencils Lemma (`exists_left_eigenvector_mod_same_t02`) -/

/-- **Quotient Dual Pencils Lemma:** Over `[IsAlgClosed K]`, if `U_same` is a set of rows on
which `tauMat G j` and `tauMat G i` coincide identically, face `i ∈ S` is surjective, `j ∈ S`,
and `kerImgClosure S Q b` does NOT contain `{w | w top4V = 0 ∧ ∀ r ∈ U_same, w (v4Low r) = 0}`,
then there exist `U, M : Fin 15 → K` and `lam : K` with `∃ r ∉ U_same, U r ≠ 0`, `M` supported
on `U_same`, `((lam = 1 ∧ ∀ r ∈ U_same, U r = 0) ∨ (lam ≠ 1 ∧ ∀ r, M r = 0))`, and
`U^T · T_j = lam • (U^T · T_i) + M^T · T_i` on all 26 columns. -/
theorem exists_left_eigenvector_mod_same_t02 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat G m *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (U_same : Finset (Fin 15))
    (hsame_row : ∀ r ∈ U_same, ∀ col : Fin 26, tauMat G j r col = tauMat G i r col)
    (hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ U_same, w (v4Low r) = 0) → w ∈ kerImgClosure S Q b) :
    ∃ (U M : Fin 15 → K) (lam : K),
      (∃ r : Fin 15, r ∉ U_same ∧ U r ≠ 0) ∧
      (∀ r : Fin 15, r ∉ U_same → M r = 0) ∧
      ((lam = 1 ∧ ∀ r ∈ U_same, U r = 0) ∨ (lam ≠ 1 ∧ ∀ r : Fin 15, M r = 0)) ∧
      ∀ col : Fin 26,
        ∑ r : Fin 15, U r * tauMat G j r col =
          lam * ∑ r : Fin 15, U r * tauMat G i r col + ∑ r ∈ U_same, M r * tauMat G i r col := by
  classical
  set E := kerImgClosure S Q b
  have hlift {η : Vertex 5 → K} (hη : tauUp Q b η i ∈ E) : tauUp Q b η j ∈ E := by
    obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
    exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
      rw [kerImgStep]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj
        (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨η, hn, rfl⟩))))⟩
  let E15 : Submodule K (Fin 15 → K) :=
    { carrier := {w | embedV4 w ∈ E}
      zero_mem' := by change embedV4 0 ∈ E; rw [embedV4_zero]; exact E.zero_mem
      add_mem' := fun {u w} hu hw ↦ by change embedV4 (u + w) ∈ E; rw [embedV4_add]; exact E.add_mem hu hw
      smul_mem' := fun α {w} hw ↦ by change embedV4 (α • w) ∈ E; rw [embedV4_smul]; exact E.smul_mem α hw }
  let Vsub : Submodule K (Fin 15 → K) :=
    { carrier := {U | ∀ w ∈ E15, ∑ r : Fin 15, U r * w r = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun {U₁ U₂} h₁ h₂ w hw ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁ w hw, h₂ w hw, add_zero]
      smul_mem' := fun α {U} hU w hw ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hU w hw, mul_zero] }
  let Psub : Submodule K Vsub :=
    { carrier := {U | ∀ r : Fin 15, r ∉ U_same → U.1 r = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {U₁ U₂} h₁ h₂ r hr ↦ by simp [h₁ r hr, h₂ r hr]
      smul_mem' := fun α {U} hU r hr ↦ by simp [hU r hr] }
  -- `Vsub ⧸ Psub` is nontrivial because `hnot_sub` gives `w₀ ∉ E` vanishing on `U_same`:
  have hQ_nontriv : Nontrivial (Vsub ⧸ Psub) := by
    push Not at hnot_sub
    obtain ⟨w₀, hw₀_top, hw₀_U, hw₀_not⟩ := hnot_sub
    let w₀15 : Fin 15 → K := restrictV4 w₀
    have hw₀15_not : w₀15 ∉ E15 := fun hmem ↦ hw₀_not (by rwa [← embedV4_restrictV4 hw₀_top])
    let q₀ : (Fin 15 → K) ⧸ E15 := E15.mkQ w₀15
    have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hw₀15_not ((Submodule.Quotient.mk_eq_zero E15).mp h0)
    let L : Submodule K ((Fin 15 → K) ⧸ E15) := K ∙ q₀
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
    let proj : ((Fin 15 → K) ⧸ E15) →ₗ[K] L := L.projectionOnto C hC
    let fL : L →ₗ[K] K := (LinearEquiv.toSpanNonzeroSingleton K ((Fin 15 → K) ⧸ E15) q₀ hq₀_ne).symm.toLinearMap
    let ψ : (Fin 15 → K) →ₗ[K] K := (fL.comp proj).comp E15.mkQ
    let U₀ : Fin 15 → K := fun r ↦ ψ (Pi.single r 1)
    have hψ_eq (w : Fin 15 → K) : ∑ r : Fin 15, U₀ r * w r = ψ w := by
      have hw : w = ∑ r : Fin 15, w r • Pi.single r (1 : K) := by
        funext s; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hU₀_mem : U₀ ∈ Vsub := fun w hw ↦ by
      rw [hψ_eq w]; simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero E15).mpr hw, map_zero, map_zero]
    have hU₀_not_P : (⟨U₀, hU₀_mem⟩ : Vsub) ∉ Psub := by
      intro hP_mem
      have h1 : ψ w₀15 = 1 := by
        simp only [ψ, LinearMap.comp_apply]
        have hproj : proj q₀ = ⟨q₀, Submodule.mem_span_singleton_self q₀⟩ :=
          Submodule.projectionOnto_apply_left hC ⟨q₀, Submodule.mem_span_singleton_self q₀⟩
        change fL (proj q₀) = 1
        rw [hproj]
        have hto : (LinearEquiv.toSpanNonzeroSingleton K ((Fin 15 → K) ⧸ E15) q₀ hq₀_ne) (1 : K) =
            ⟨q₀, Submodule.mem_span_singleton_self q₀⟩ := by
          ext; simp [LinearEquiv.toSpanNonzeroSingleton]
        rw [← hto]; exact (LinearEquiv.toSpanNonzeroSingleton K ((Fin 15 → K) ⧸ E15) q₀ hq₀_ne).symm_apply_apply 1
      have h2 : ∑ r : Fin 15, U₀ r * w₀15 r = 0 := Finset.sum_eq_zero fun r _ ↦ by
        by_cases hr : r ∈ U_same
        · rw [show w₀15 r = 0 from hw₀_U r hr, mul_zero]
        · have h0 : U₀ r = 0 := hP_mem r hr
          rw [h0, zero_mul]
      rw [hψ_eq w₀15, h1] at h2
      exact one_ne_zero h2
    exact ⟨⟨Submodule.Quotient.mk ⟨U₀, hU₀_mem⟩, 0,
      fun h ↦ hU₀_not_P ((Submodule.Quotient.mk_eq_zero Psub).mp h)⟩⟩
  -- Right-inverse basis preimages `ηB r` for face `i`:
  have hexB (r₀ : Fin 15) : ∃ η : Vertex 5 → K, tauMat G i *ᵥ restrictV5 η = Pi.single r₀ 1 := by
    obtain ⟨η, hη⟩ := hsurj_i (Pi.single (v4Low r₀) 1)
    refine ⟨η, funext fun r ↦ ?_⟩
    rw [← hG η i, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
    by_cases hrr : r = r₀
    · subst hrr; simp
    · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
  choose ηB hηB using hexB
  have hM_inj {U₁ U₂ : Fin 15 → K}
      (heq : ∀ col : Fin 26, ∑ r : Fin 15, U₁ r * tauMat G i r col = ∑ r : Fin 15, U₂ r * tauMat G i r col) :
      U₁ = U₂ := by
    funext r₀
    have hsum (f : Fin 15 → K) : ∑ r : Fin 15, f r * (tauMat G i *ᵥ restrictV5 (ηB r₀)) r = f r₀ := by
      simp [hηB r₀, Pi.single_apply]
    have hL : ∑ r : Fin 15, U₁ r * (tauMat G i *ᵥ restrictV5 (ηB r₀)) r =
        ∑ r : Fin 15, U₂ r * (tauMat G i *ᵥ restrictV5 (ηB r₀)) r := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      have h1 (f : Fin 15 → K) : ∑ r : Fin 15, f r * (tauMat G i r col * restrictV5 (ηB r₀) col) =
          (∑ r : Fin 15, f r * tauMat G i r col) * restrictV5 (ηB r₀) col := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1 U₁, h1 U₂, heq col]
    rwa [hsum U₁, hsum U₂] at hL
  let pushFun (U : Fin 15 → K) : Fin 15 → K :=
    fun r₀ ↦ ∑ s : Fin 15, U s * (tauMat G j *ᵥ restrictV5 (ηB r₀)) s
  have hpush_mem {U : Fin 15 → K} (hU : U ∈ Vsub) : pushFun U ∈ Vsub := by
    intro w hw
    let x : Fin 26 → K := ∑ r : Fin 15, w r • restrictV5 (ηB r)
    have hTi : tauMat G i *ᵥ x = w := by
      funext s
      simp only [x, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hηB, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hτi : tauUp Q b (embedV5 x) i ∈ E := by
      rw [← embedV4_restrictV4 (tauUp_top Q b _ i), hG, restrictV5_embedV5, hTi]; exact hw
    have hTj_mem : tauMat G j *ᵥ x ∈ E15 := by
      change embedV4 (tauMat G j *ᵥ x) ∈ E
      rw [← restrictV5_embedV5 x, ← hG, embedV4_restrictV4 (tauUp_top Q b _ j)]
      exact hlift hτi
    have h0 := hU (tauMat G j *ᵥ x) hTj_mem
    have hre : ∑ r : Fin 15, pushFun U r * w r = ∑ s : Fin 15, U s * (tauMat G j *ᵥ x) s := by
      simp only [pushFun, x, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hre, h0]
  have hpush_spec {U : Fin 15 → K} (hU : U ∈ Vsub) (col : Fin 26) :
      ∑ r : Fin 15, pushFun U r * tauMat G i r col = ∑ s : Fin 15, U s * tauMat G j s col := by
    let x : Fin 26 → K := Pi.single col 1 - ∑ r : Fin 15, tauMat G i r col • restrictV5 (ηB r)
    have hTi : tauMat G i *ᵥ x = 0 := by
      funext s
      simp only [x, Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_sum, Matrix.mulVec_smul,
        Pi.sub_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul,
        mul_one, Matrix.col_apply, hηB, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sub_self]
    have hτi : tauUp Q b (embedV5 x) i ∈ E := by
      rw [← embedV4_restrictV4 (tauUp_top Q b _ i), hG, restrictV5_embedV5, hTi, embedV4_zero]
      exact E.zero_mem
    have hTj_mem : tauMat G j *ᵥ x ∈ E15 := by
      change embedV4 (tauMat G j *ᵥ x) ∈ E
      rw [← restrictV5_embedV5 x, ← hG, embedV4_restrictV4 (tauUp_top Q b _ j)]
      exact hlift hτi
    have h0 := hU (tauMat G j *ᵥ x) hTj_mem
    have hre : ∑ s : Fin 15, U s * (tauMat G j *ᵥ x) s =
        (∑ s : Fin 15, U s * tauMat G j s col) - ∑ r : Fin 15, pushFun U r * tauMat G i r col := by
      simp only [pushFun, x, Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_sum,
        Matrix.mulVec_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        op_smul_eq_mul, mul_one, Matrix.col_apply, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hre] at h0
    exact (sub_eq_zero.mp h0).symm
  let Φ : Module.End K Vsub :=
    { toFun := fun U ↦ ⟨pushFun U.1, hpush_mem U.2⟩
      map_add' := fun U₁ U₂ ↦ Subtype.ext (hM_inj fun col ↦ by
        have h1 := hpush_spec (U₁ + U₂).2 col
        have h2 := hpush_spec U₁.2 col
        have h3 := hpush_spec U₂.2 col
        simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h1 ⊢
        linear_combination h1 - h2 - h3)
      map_smul' := fun α U ↦ Subtype.ext (hM_inj fun col ↦ by
        have h1 := hpush_spec (α • U).2 col
        have h2 := hpush_spec U.2 col
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum] at h1 ⊢
        linear_combination h1 - α * h2) }
  have hΦ_Psub : ∀ U ∈ Psub, Φ U = U := fun U hU ↦ Subtype.ext (hM_inj fun col ↦ by
    change ∑ r : Fin 15, pushFun U.1 r * tauMat G i r col = _
    rw [hpush_spec U.2 col]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r ∈ U_same
    · rw [hsame_row r hr col]
    · rw [hU r hr, zero_mul, zero_mul])
  let ΦQ : Module.End K (Vsub ⧸ Psub) :=
    Submodule.mapQ Psub Psub Φ fun U hU ↦ by rw [Submodule.mem_comap, hΦ_Psub U hU]; exact hU
  have : Nontrivial (Vsub ⧸ Psub) := hQ_nontriv
  obtain ⟨lam, hlam_ev⟩ := Module.End.exists_eigenvalue ΦQ
  obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam_ev
  obtain ⟨U, rfl⟩ := Submodule.Quotient.mk_surjective Psub q
  have hU_notP : U ∉ Psub := fun h' ↦ hq_ne ((Submodule.Quotient.mk_eq_zero Psub).mpr h')
  have hU_nz : ∃ r : Fin 15, r ∉ U_same ∧ U.1 r ≠ 0 := by
    by_contra hall; push Not at hall; exact hU_notP hall
  have hdiff_mem : Φ U - lam • U ∈ Psub := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change Psub.mkQ (Φ U - lam • U) = 0
    rw [map_sub, map_smul]
    exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hq_mem)
  let M : Fin 15 → K := (Φ U - lam • U).1
  have hM_supp : ∀ r : Fin 15, r ∉ U_same → M r = 0 := hdiff_mem
  have hrel0 (col : Fin 26) :
      ∑ r : Fin 15, U.1 r * tauMat G j r col =
        lam * ∑ r : Fin 15, U.1 r * tauMat G i r col + ∑ r ∈ U_same, M r * tauMat G i r col := by
    have h1 := (hpush_spec U.2 col).symm
    have h2 (r : Fin 15) : pushFun U.1 r = lam * U.1 r + M r := by
      have hr : M r = pushFun U.1 r - lam * U.1 r := rfl
      linear_combination -hr
    have hMsum : ∑ r : Fin 15, M r * tauMat G i r col = ∑ r ∈ U_same, M r * tauMat G i r col := by
      rw [← Finset.sum_subset (Finset.subset_univ U_same)]
      intro r _ hr; rw [hM_supp r hr, zero_mul]
    rw [h1]; simp_rw [h2, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hMsum]
  by_cases hlam1 : lam = 1
  · let U' : Fin 15 → K := fun r ↦ if r ∈ U_same then 0 else U.1 r
    refine ⟨U', M, lam, ?_, hM_supp, Or.inl ⟨hlam1, fun r hr ↦ by simp [U', hr]⟩, fun col ↦ ?_⟩
    · obtain ⟨r, hr, hne⟩ := hU_nz
      exact ⟨r, hr, by simp [U', hr, hne]⟩
    · have hrel := hrel0 col
      rw [hlam1, one_mul] at hrel ⊢
      have hsub : ∑ r : Fin 15, U' r * tauMat G j r col - ∑ r : Fin 15, U' r * tauMat G i r col =
          ∑ r : Fin 15, U.1 r * tauMat G j r col - ∑ r : Fin 15, U.1 r * tauMat G i r col := by
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r ∈ U_same
        · simp [U', hr, hsame_row r hr col]
        · simp [U', hr]
      linear_combination hsub + hrel
  · let α : K := (lam - 1)⁻¹
    let U' : Fin 15 → K := fun r ↦ U.1 r + α * M r
    refine ⟨U', 0, lam, ?_, fun _ _ ↦ rfl, Or.inr ⟨hlam1, fun _ ↦ rfl⟩, fun col ↦ ?_⟩
    · obtain ⟨r, hr, hne⟩ := hU_nz
      exact ⟨r, hr, by simp [U', hM_supp r hr, hne]⟩
    · have hrel := hrel0 col
      have hα : α * (lam - 1) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hlam1)
      have hM_j : ∑ r : Fin 15, M r * tauMat G j r col = ∑ r ∈ U_same, M r * tauMat G i r col := by
        rw [← Finset.sum_subset (Finset.subset_univ U_same)]
        · exact Finset.sum_congr rfl fun r hr ↦ by rw [hsame_row r hr col]
        · intro r _ hr; rw [hM_supp r hr, zero_mul]
      have hM_i : ∑ r : Fin 15, M r * tauMat G i r col = ∑ r ∈ U_same, M r * tauMat G i r col := by
        rw [← Finset.sum_subset (Finset.subset_univ U_same)]
        intro r _ hr; rw [hM_supp r hr, zero_mul]
      have hL : ∑ r : Fin 15, U' r * tauMat G j r col =
          (∑ r : Fin 15, U.1 r * tauMat G j r col) + α * ∑ r ∈ U_same, M r * tauMat G i r col := by
        simp only [U', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hM_j]
      have hR : ∑ r : Fin 15, U' r * tauMat G i r col =
          (∑ r : Fin 15, U.1 r * tauMat G i r col) + α * ∑ r ∈ U_same, M r * tauMat G i r col := by
        simp only [U', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hM_i]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hL, hR, hrel]
      linear_combination -(∑ r ∈ U_same, M r * tauMat G i r col) * hα

/-! ### Section 3: Tiny 17-Term Bézout Identity for `{0, 2}` Branch 3 (`lam ^ 5 = μ ^ 3`) -/

/-- Exact finite homogeneous degeneracy locus in `(g₀, g₂)` for `{0, 2}` on `S = {0, 3}` / `S = {0, 2}`. -/
def two02BadG (g₀ g₂ : K) : Prop :=
  g₀ = g₂ ∨ g₀ + g₂ = 0 ∨ g₀ ^ 2 + g₂ ^ 2 = 0 ∨ g₀ ^ 2 + g₀ * g₂ + g₂ ^ 2 = 0

private theorem p3_ne_zero_of_lam5_eq_mu3 {lam μ : K}
    (hF : lam ^ 5 - μ ^ 3 = 0)
    (hμ0 : μ ≠ 0) (hμ1 : μ - 1 ≠ 0) (hμm1 : μ + 1 ≠ 0) (hμ2p1 : μ ^ 2 + 1 ≠ 0) :
    lam ^ 3 * (μ + 1) - μ ^ 2 * (lam + 1) ≠ 0 := by
  intro hP
  have hbez :
      (lam ^ 4 * (2 * μ ^ 3 + μ ^ 2 + μ + 1) + lam ^ 3 * (μ ^ 4 + μ ^ 3 + 2 * μ ^ 2 + μ) +
        lam ^ 2 * (μ ^ 5 + μ ^ 4 + μ ^ 3 + μ ^ 2 + μ) + lam * (μ ^ 5 + 2 * μ ^ 4 + μ ^ 3 + μ ^ 2) +
        μ ^ 6 + μ ^ 5 + μ ^ 4 + 2 * μ ^ 3) * (lam ^ 3 * (μ + 1) - μ ^ 2 * (lam + 1)) +
      (lam ^ 2 * (-2 * μ ^ 4 - 3 * μ ^ 3 - 2 * μ ^ 2 - 2 * μ - 1) +
        lam * (-μ ^ 5 - 2 * μ ^ 4 - 3 * μ ^ 3 - 3 * μ ^ 2 - μ) -
        μ ^ 6 - μ ^ 4 - μ ^ 3 - μ ^ 2 - μ) * (lam ^ 5 - μ ^ 3) =
      μ ^ 4 * (μ - 1) ^ 2 * (μ + 1) * (μ ^ 2 + 1) := by ring
  rw [hP, hF, mul_zero, mul_zero, add_zero] at hbez
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hμ0) (pow_ne_zero 2 hμ1)) hμm1)
    hμ2p1 hbez.symm

/-! ### Section 4: Master Certificate Theorem for `{0, 2}` -/

set_option maxHeartbeats 800000 in
/-- **Dual-Pencil Closure of `{0, 2}` (`g 1 = 0, g 3 = 0, g 0 ≠ 0, g 2 ≠ 0`) off `two02BadG`:**
discharges ALL 762 generic non-survivor supports of `{0, 2}` (1,524 in the `revDirPoly` orbit
`{0, 2} ∪ {1, 3}`) directly from `S2ZClosureBlockedPerturbed Q`. -/
theorem two02_on_special_locus_of_s2ZClosureBlockedPerturbed [IsAlgClosed K]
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
    two02BadG (g 0) (g 2) ∨
    (c 0 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2) ∨
    (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
    (c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ ∃ lam : K,
      lam ^ 2 * g 0 + g 2 = 0 ∧ c 0 + lam * c 3 = 0 ∧ a 4 + lam * a 1 = 0 ∧
      a 5 * g 0 + lam * a 3 * g 0 - a 0 * g 2 = 0) := by
  by_cases hbad : two02BadG (g 0) (g 2)
  · exact Or.inl hbad
  · right
    let μ : K := g 2 / g 0
    have hg2_eq : g 2 = μ * g 0 := (div_mul_cancel₀ (g 2) hg0).symm
    have hμ0 : μ ≠ 0 := div_ne_zero hg2 hg0
    have hμ1 : μ - 1 ≠ 0 := by
      intro h; apply hbad; left
      have : g 2 = g 0 := by rw [hg2_eq, sub_eq_zero.mp h, one_mul]
      exact this.symm
    have hμm1 : μ + 1 ≠ 0 := by
      intro h; apply hbad; right; left
      have : g 0 + g 2 = g 0 * (μ + 1) := by rw [hg2_eq]; ring
      rw [this, h, mul_zero]
    have hμ2p1 : μ ^ 2 + 1 ≠ 0 := by
      intro h; apply hbad; right; right; left
      have : g 0 ^ 2 + g 2 ^ 2 = g 0 ^ 2 * (μ ^ 2 + 1) := by rw [hg2_eq]; ring
      rw [this, h, mul_zero]
    have hμ3 : μ ^ 2 + μ + 1 ≠ 0 := by
      intro h; apply hbad; right; right; right
      have : g 0 ^ 2 + g 0 * g 2 + g 2 ^ 2 = g 0 ^ 2 * (μ ^ 2 + μ + 1) := by rw [hg2_eq]; ring
      rw [this, h, mul_zero]
    have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
        tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 hW123
    have hsurj0 := surj_face0_t02 hG hg0
    by_cases hnz : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 2 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0
    · -- **HALF 1: Face 3 is surjective (`S = {0, 3}`, `U_same = {14}`).**
      let S03 : Finset (Fin 5) := {0, 3}
      let U14 : Finset (Fin 15) := {14}
      have hsurj3 := surj_face3_of_nz_t02 hG hg2 hnz
      have hSURJ : ∀ i ∈ S03, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
          ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
        intro i hi
        fin_cases i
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
        rw [tauMat_const_eq_codeT02, tauMat_const_eq_codeT02]
        have hcode : ∀ col' : Fin 26, tauEntryCodeT02 3 14 col' = tauEntryCodeT02 0 14 col' := by decide
        rw [hcode col]
      obtain ⟨U, M, lam, hU_nz, hM_supp, hcase_lam, hrel⟩ :=
        exists_left_eigenvector_mod_same_t02 hG (by decide : (0 : Fin 5) ∈ S03)
          (by decide : (3 : Fin 5) ∈ S03) hsurj0 U14 hsame_row hnot_sub
      let ms : K := M 14
      have hrel' (col : Fin 26) :
          ∑ r : Fin 15, U r * tauMat (fun _ ↦ cagVec c a g) 3 r col =
            lam * ∑ r : Fin 15, U r * tauMat (fun _ ↦ cagVec c a g) 0 r col +
              ms * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
        simpa [U14, ms] using hrel col
      have unpack (col : Fin 26) (s3 s0 : List (Fin 15 × Option (Fin 15)))
          (c14 : Option (Option (Fin 15)))
          (h3 : colSpecT02 3 col = s3) (h0 : colSpecT02 0 col = s0)
          (h14 : tauEntryCodeT02 0 14 col = c14) :
          evalColT02 U (cagVec c a g) s3 =
            lam * evalColT02 U (cagVec c a g) s0 + ms * evalCodeT02 (cagVec c a g) c14 := by
        have h := hrel' col
        rw [sum_col_eq_evalColT02 U (cagVec c a g) 3 col s3 h3,
          sum_col_eq_evalColT02 U (cagVec c a g) 0 col s0 h0,
          tauMat_const_eq_codeT02, h14] at h
        exact h
      -- Extract all 10 pure-`g` equations (`cols 16..25`):
      have eq16 : lam * U 10 = 0 := by
        have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (some (some 14))
          (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, hg3, mul_zero, add_zero] at h; linear_combination -h
      have eq17 : U 10 + U 14 * (μ * g 0) = lam * (U 9 + U 14 * (μ * g 0)) + ms * (μ * g 0) := by
        have h := unpack 17 [(10, none), (13, some 14), (14, some 13)] [(9, none), (12, some 14), (14, some 13)]
          (some (some 13)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, hg3, hg2_eq, mul_zero, add_zero] at h; linear_combination h
      have eq18 : U 13 * (μ * g 0) = lam * (U 8 + U 12 * (μ * g 0) + U 13 * (μ * g 0)) := by
        have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none
          (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, hg2_eq, mul_zero, add_zero] at h; linear_combination h
      have eq19 : U 9 = lam * U 7 := by
        have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
          (some (some 12)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, hg1, hg3, mul_zero, add_zero] at h; linear_combination h
      have eq20 : U 12 * (μ * g 0) = lam * (U 6 + U 11 * (μ * g 0)) := by
        have h := unpack 20 [(12, some 13)] [(6, none), (11, some 13), (13, some 12)] none
          (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, hg1, hg2_eq, mul_zero, add_zero] at h; linear_combination h
      have eq21 : U 8 = lam * U 5 := by
        have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] none
          (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
      have eq22 : U 7 + U 14 * g 0 = lam * (U 14 * g 0) + ms * g 0 := by
        have h := unpack 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)] (some (some 11))
          (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, hg3, mul_zero, add_zero] at h; linear_combination h
      have eq23 : U 11 * (μ * g 0) = lam * (U 13 * g 0) := by
        have h := unpack 23 [(11, some 13)] [(13, some 11)] none (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, hg2_eq, mul_zero, add_zero] at h; linear_combination h
      have eq24 : U 6 + U 13 * g 0 = lam * (U 12 * g 0) := by
        have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] none
          (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
      have eq25 : U 5 + U 11 * g 0 + U 12 * g 0 = lam * (U 11 * g 0) := by
        have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] none
          (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h; linear_combination h
      -- Extract all 15 `(c, a)` equations (`cols 1..15`):
      have eq1 : (U 12 + U 13 + U 14) * c 0 = lam * (U 0 + (U 11 + U 12 + U 13 + U 14) * c 0) + ms * c 0 := by
        have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (some (some 1)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq2 : U 11 * c 0 + (U 13 + U 14) * c 1 = lam * ((U 12 + U 13 + U 14) * c 1) + ms * c 1 := by
        have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)] (some (some 2)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq3 : (U 11 + U 12) * c 1 + U 14 * c 2 = lam * (U 11 * c 1 + (U 13 + U 14) * c 2) + ms * c 2 := by
        have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] (some (some 3)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq4 : U 0 + (U 11 + U 12 + U 13) * c 2 + U 14 * c 3 = lam * ((U 11 + U 12) * c 2 + U 14 * c 3) + ms * c 3 := by
        have h := unpack 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)] [(11, some 3), (12, some 3), (14, some 4)] (some (some 4)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq5 : (U 11 + U 12 + U 13) * c 3 = lam * ((U 11 + U 12 + U 13) * c 3) := by
        have h := unpack 5 [(11, some 4), (12, some 4), (13, some 4)] [(11, some 4), (12, some 4), (13, some 4)] none (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h; linear_combination h
      have eq6 : (U 13 + U 14) * a 5 = lam * (U 1 + (U 12 + U 13 + U 14) * a 5) + ms * a 5 := by
        have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] (some (some 10)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq7 : U 12 * a 5 + U 14 * a 4 = lam * (U 2 + U 11 * a 5 + (U 13 + U 14) * a 4) + ms * a 4 := by
        have h := unpack 7 [(12, some 10), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (some (some 9)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq8 : U 1 + (U 12 + U 13) * a 4 + U 14 * a 3 = lam * (U 3 + (U 11 + U 12) * a 4 + U 14 * a 3) + ms * a 3 := by
        have h := unpack 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (some (some 8)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq9 : (U 12 + U 13) * a 3 = lam * (U 4 + (U 11 + U 12 + U 13) * a 3) := by
        have h := unpack 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] none (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h; linear_combination h
      have eq10 : U 11 * a 5 + U 14 * a 2 = lam * ((U 13 + U 14) * a 2) + ms * a 2 := by
        have h := unpack 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (some (some 7)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq11 : U 2 + U 11 * a 4 + U 13 * a 2 + U 14 * a 1 = lam * (U 12 * a 2 + U 14 * a 1) + ms * a 1 := by
        have h := unpack 11 [(2, none), (11, some 9), (13, some 7), (14, some 6)] [(12, some 7), (14, some 6)] (some (some 6)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq12 : U 11 * a 3 + U 13 * a 1 = lam * ((U 12 + U 13) * a 1) := by
        have h := unpack 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)] none (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h; linear_combination h
      have eq13 : U 3 + (U 11 + U 12) * a 2 + U 14 * a 0 = lam * (U 11 * a 2 + U 14 * a 0) + ms * a 0 := by
        have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)] (some (some 5)) (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, add_zero] at h; linear_combination h
      have eq14 : (U 11 + U 12) * a 1 = lam * (U 11 * a 1 + U 13 * a 0) := by
        have h := unpack 14 [(11, some 6), (12, some 6)] [(11, some 6), (13, some 5)] none (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h; linear_combination h
      have eq15 : U 4 + (U 11 + U 12 + U 13) * a 0 = lam * ((U 11 + U 12) * a 0) := by
        have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] none (by decide) (by decide) (by decide)
        simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h; linear_combination h
      -- Eliminate `U 0..U 4`:
      have eq_e0 : (U 12 + U 13 + U 14) * c 0 - lam * (U 11 + U 12 + U 13 + U 14) * c 0 - ms * c 0 +
          lam * ((U 11 + U 12 + U 13) * c 2 + U 14 * c 3 - lam * ((U 11 + U 12) * c 2 + U 14 * c 3) - ms * c 3) = 0 := by
        linear_combination eq1 + lam * eq4
      have eq_e2 : U 12 * a 5 + U 14 * a 4 - lam * (U 11 * a 5 + (U 13 + U 14) * a 4) - ms * a 4 +
          lam * (U 11 * a 4 + U 13 * a 2 + U 14 * a 1 - lam * (U 12 * a 2 + U 14 * a 1) - ms * a 1) = 0 := by
        linear_combination eq7 + lam * eq11
      have eq_e4 : (U 12 + U 13) * a 3 - lam * (U 11 + U 12 + U 13) * a 3 +
          lam * ((U 11 + U 12 + U 13) * a 0 - lam * (U 11 + U 12) * a 0) = 0 := by
        linear_combination eq9 + lam * eq15
      have eq_e13 : (U 13 + U 14) * a 5 - lam * (U 12 + U 13 + U 14) * a 5 - ms * a 5 +
          lam * ((U 12 + U 13) * a 4 + U 14 * a 3 - lam * ((U 11 + U 12) * a 4 + U 14 * a 3) - ms * a 3) +
          lam ^ 2 * ((U 11 + U 12) * a 2 + U 14 * a 0 - lam * (U 11 * a 2 + U 14 * a 0) - ms * a 0) = 0 := by
        linear_combination eq6 + lam * eq8 + lam ^ 2 * eq13
      -- Helper: if `U 11 = U 12 = U 13 = 0 ∧ U 14 = 0 ∧ ms = 0`, then `U r = 0` for all `r ≠ 14` (contradicting `hU_nz`)!
      have hnot_hi0 : ¬ (U 11 = 0 ∧ U 12 = 0 ∧ U 13 = 0 ∧ U 14 = 0 ∧ ms = 0 ∧ U 10 = 0) := by
        rintro ⟨h11, h12, h13, h14, hms, h10⟩
        have h5 : U 5 = 0 := by rw [h11, h12] at eq25; linear_combination eq25
        have h6 : U 6 = 0 := by rw [h12, h13] at eq24; linear_combination eq24
        have h7 : U 7 = 0 := by rw [h14, hms] at eq22; linear_combination eq22
        have h8 : U 8 = 0 := by rw [h5] at eq21; linear_combination eq21
        have h9 : U 9 = 0 := by rw [h7] at eq19; linear_combination eq19
        have h0 : U 0 = 0 := by rw [h11, h12, h13, h14, hms] at eq4; linear_combination eq4
        have h2 : U 2 = 0 := by rw [h11, h12, h13, h14, hms] at eq11; linear_combination eq11
        have h3 : U 3 = 0 := by rw [h11, h12, h14, hms] at eq13; linear_combination eq13
        have h1 : U 1 = 0 := by rw [h3, h11, h12, h13, h14, hms] at eq8; linear_combination eq8
        have h4 : U 4 = 0 := by rw [h11, h12, h13] at eq15; linear_combination eq15
        obtain ⟨r, hr, hne⟩ := hU_nz
        fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
      -- Split on `lam = 1` vs `lam ≠ 1` (`ms = 0`)!
      rcases hcase_lam with ⟨hlam1, hU14_0⟩ | ⟨hlam1, hM0⟩
      · -- **BRANCH 1 (`lam = 1`, `U 14 = 0`):**
        left
        have hU14 : U 14 = 0 := hU14_0 14 (by decide)
        subst hlam1
        have hU10 : U 10 = 0 := by simpa using eq16
        have hU7_ms : U 7 = ms * g 0 := by rw [hU14] at eq22; linear_combination eq22
        have hU9_ms : U 9 = ms * g 0 := by rw [eq19, one_mul, hU7_ms]
        have hms0 : ms = 0 := by
          rw [hU10, hU14, hU9_ms] at eq17
          have h : ms * g 0 * (μ + 1) = 0 := by linear_combination -eq17
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hμm1)).resolve_right hg0
        have hU11_13 : U 11 * μ = U 13 := mul_right_cancel₀ hg0 (by linear_combination eq23)
        have hU12_0 : U 12 = 0 := by
          have h1 : U 6 = (U 12 - U 13) * g 0 := by linear_combination eq24
          have h2 : U 12 * (μ * g 0) = U 6 + U 11 * (μ * g 0) := by linear_combination eq20
          rw [h1] at h2
          have h3 : U 12 * g 0 * (μ - 1) = 0 := by linear_combination h2 + g 0 * hU11_13
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hμ1)).resolve_right hg0
        have hU11_ne : U 11 ≠ 0 := by
          intro h11
          have h13 : U 13 = 0 := by rw [← hU11_13, h11, zero_mul]
          exact hnot_hi0 ⟨h11, hU12_0, h13, hU14, hms0, hU10⟩
        simp only [hU12_0, hU14, hms0, ← hU11_13] at eq2 eq3 eq10 eq12 eq14 eq_e13
        have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination eq2)).resolve_left hU11_ne
        have hc2 : c 2 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq3)).resolve_left (mul_ne_zero hU11_ne hμ0)
        have ha3 : a 3 = 0 := (mul_eq_zero.mp (by linear_combination eq12)).resolve_left hU11_ne
        have ha0 : a 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq14)).resolve_left (mul_ne_zero hU11_ne hμ0)
        have ha4 : a 4 = 0 := by
          have h : U 11 * (μ - 1) * a 4 = 0 := by linear_combination eq_e13
          exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hU11_ne hμ1)
        have ha52 : a 5 * g 0 = a 2 * g 2 := by
          have h : U 11 * (a 5 - a 2 * μ) = 0 := by linear_combination eq10
          have h' : a 5 = a 2 * μ := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hU11_ne)
          rw [h', hg2_eq]; ring
        exact ⟨hc0, hc2, ha0, ha3, ha4, ha52⟩
      · -- **`lam ≠ 1` and `ms = 0`!**
        have hms0 : ms = 0 := hM0 14
        -- Check `lam = 0` (impossible because `hnz` holds!):
        by_cases hlam0 : lam = 0
        · exfalso
          subst hlam0
          simp only [hms0] at eq1 eq2 eq3 eq6 eq7 eq10 eq17 eq22
          have h11 : U 11 = 0 := (mul_eq_zero.mp (by linear_combination eq23)).resolve_right (mul_ne_zero hμ0 hg0)
          have h12 : U 12 = 0 := (mul_eq_zero.mp (by linear_combination eq20)).resolve_right (mul_ne_zero hμ0 hg0)
          have h13 : U 13 = 0 := (mul_eq_zero.mp (by linear_combination eq18)).resolve_right (mul_ne_zero hμ0 hg0)
          have h14_ne : U 14 ≠ 0 := by
            intro h14
            have h10 : U 10 = 0 := by rw [h14] at eq17; linear_combination eq17
            exact hnot_hi0 ⟨h11, h12, h13, h14, hms0, h10⟩
          simp only [h11, h12, h13] at eq1 eq2 eq3 eq6 eq7 eq10
          have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination eq1)).resolve_left h14_ne
          have hc1 : c 1 = 0 := (mul_eq_zero.mp (by linear_combination eq2)).resolve_left h14_ne
          have hc2 : c 2 = 0 := (mul_eq_zero.mp (by linear_combination eq3)).resolve_left h14_ne
          have ha5 : a 5 = 0 := (mul_eq_zero.mp (by linear_combination eq6)).resolve_left h14_ne
          have ha4 : a 4 = 0 := (mul_eq_zero.mp (by linear_combination eq7)).resolve_left h14_ne
          have ha2 : a 2 = 0 := (mul_eq_zero.mp (by linear_combination eq10)).resolve_left h14_ne
          rcases hnz with h | h | h | h | h | h <;> tauto
        · -- Now `lam ≠ 0`, `lam ≠ 1`, `ms = 0`!
          have hU10 : U 10 = 0 := (mul_eq_zero.mp eq16).resolve_left hlam0
          -- From `eq17, eq19, eq22`: `U 14 * (lam - 1) * (lam ^ 2 + μ) = 0`!
          have hQ2_U14 : (lam ^ 2 + μ) * U 14 = 0 := by
            have h7 : U 7 = (lam - 1) * U 14 * g 0 := by rw [hms0] at eq22; linear_combination eq22
            have h9 : U 9 = lam * (lam - 1) * U 14 * g 0 := by rw [eq19, h7]; ring
            rw [hU10, h9, hms0] at eq17
            have h : g 0 * (lam - 1) * ((lam ^ 2 + μ) * U 14) = 0 := by linear_combination -eq17
            exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg0 (sub_ne_zero.mpr hlam1))
          by_cases hQ2 : lam ^ 2 + μ = 0
          · -- **BRANCH 2 (`lam ^ 2 + μ = 0`):** forces the `√(-g 2 / g 0)` locus!
            right; right
            have hμ_eq : μ = -(lam ^ 2) := eq_neg_of_add_eq_zero_right hQ2
            -- First prove `U 11 = U 12 = U 13 = 0`!
            have hU11_13 : U 11 * μ = lam * U 13 := mul_right_cancel₀ hg0 (by linear_combination eq23)
            have hU6_eq : U 6 = (lam * U 12 - U 13) * g 0 := by linear_combination eq24
            have hU12_rel : (lam ^ 2 - μ) * U 12 = lam * (1 - lam) * U 13 := by
              rw [hU6_eq] at eq20
              have h : g 0 * ((lam ^ 2 - μ) * U 12 - lam * (1 - lam) * U 13) = 0 := by
                linear_combination -eq20 - lam * g 0 * hU11_13
              exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hg0)
            have hU5_eq : U 5 = ((lam - 1) * U 11 - U 12) * g 0 := by linear_combination eq25
            have hU13_0 : U 13 = 0 := by
              have h1 : g 0 * (lam ^ 2 * ((lam - 1) * U 11 - U 12) + lam * μ * U 12 +
                  (lam - 1) * μ * U 13) = 0 := by
                have h0 : lam ^ 2 * U 5 + lam * (U 12 * (μ * g 0)) + (lam - 1) * (U 13 * (μ * g 0)) = 0 := by
                  linear_combination -eq18 - lam * eq21
                rw [hU5_eq] at h0; linear_combination h0
              have h1' : lam ^ 2 * ((lam - 1) * U 11 - U 12) + lam * μ * U 12 +
                  (lam - 1) * μ * U 13 = 0 := (mul_eq_zero.mp h1).resolve_left hg0
              have hchar : ((lam - 1) * (lam ^ 5 - μ ^ 3)) * U 13 = 0 := by
                linear_combination (lam ^ 2 - μ) * μ * h1' -
                  lam ^ 2 * (lam - 1) * (lam ^ 2 - μ) * hU11_13 +
                  (lam ^ 2 - lam * μ) * μ * hU12_rel
              have hlam5_ne : lam ^ 5 - μ ^ 3 ≠ 0 := by
                rw [hμ_eq]
                intro h0
                have h' : lam ^ 5 * (1 + lam) = 0 := by linear_combination h0
                have hlm1 : lam = -1 := by
                  linear_combination (mul_eq_zero.mp h').resolve_left (pow_ne_zero 5 hlam0)
                exact hμm1 (by rw [hμ_eq, hlm1]; ring)
              exact (mul_eq_zero.mp hchar).resolve_left (mul_ne_zero (sub_ne_zero.mpr hlam1) hlam5_ne)
            have hU11_0 : U 11 = 0 :=
              (mul_eq_zero.mp (by rw [hU13_0, mul_zero] at hU11_13; exact hU11_13)).resolve_right hμ0
            have hU12_0 : U 12 = 0 := by
              have h0 : lam ^ 2 * U 5 + lam * (U 12 * (μ * g 0)) = 0 := by
                rw [hU13_0] at eq18; linear_combination -eq18 - lam * eq21
              rw [hU5_eq, hU11_0, hμ_eq] at h0
              have h1 : -(U 12 * g 0 * lam ^ 2 * (lam + 1)) = 0 := by linear_combination h0
              have hlp1 : lam + 1 ≠ 0 := fun h ↦ by
                have hlm1 : lam = -1 := by linear_combination h
                exact hμm1 (by rw [hμ_eq, hlm1]; ring)
              exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right hlp1)).resolve_right
                (pow_ne_zero 2 hlam0))).resolve_right hg0
            have hU14_ne : U 14 ≠ 0 := fun h14 ↦ hnot_hi0 ⟨hU11_0, hU12_0, hU13_0, h14, hms0, hU10⟩
            simp only [hU11_0, hU12_0, hU13_0, hms0] at eq2 eq3 eq10 eq_e0 eq_e2 eq_e13
            have hc1 : c 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination eq2 : U 14 * (1 - lam) * c 1 = 0)).resolve_left
                (mul_ne_zero hU14_ne (sub_ne_zero.mpr (Ne.symm hlam1)))
            have hc2 : c 2 = 0 :=
              (mul_eq_zero.mp (by linear_combination eq3 : U 14 * (1 - lam) * c 2 = 0)).resolve_left
                (mul_ne_zero hU14_ne (sub_ne_zero.mpr (Ne.symm hlam1)))
            have ha2 : a 2 = 0 :=
              (mul_eq_zero.mp (by linear_combination eq10 : U 14 * (1 - lam) * a 2 = 0)).resolve_left
                (mul_ne_zero hU14_ne (sub_ne_zero.mpr (Ne.symm hlam1)))
            have hc03 : c 0 + lam * c 3 = 0 :=
              (mul_eq_zero.mp (by linear_combination eq_e0 :
                U 14 * (1 - lam) * (c 0 + lam * c 3) = 0)).resolve_left
                (mul_ne_zero hU14_ne (sub_ne_zero.mpr (Ne.symm hlam1)))
            have ha41 : a 4 + lam * a 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination eq_e2 :
                U 14 * (1 - lam) * (a 4 + lam * a 1) = 0)).resolve_left
                (mul_ne_zero hU14_ne (sub_ne_zero.mpr (Ne.symm hlam1)))
            have ha530 : a 5 + lam * a 3 + lam ^ 2 * a 0 = 0 :=
              (mul_eq_zero.mp (by linear_combination eq_e13 :
                U 14 * (1 - lam) * (a 5 + lam * a 3 + lam ^ 2 * a 0) = 0)).resolve_left
                (mul_ne_zero hU14_ne (sub_ne_zero.mpr (Ne.symm hlam1)))
            refine ⟨hc1, hc2, ha2, lam, ?_, hc03, ha41, ?_⟩
            · rw [hg2_eq]; linear_combination g 0 * hQ2
            · rw [hg2_eq]; linear_combination g 0 * ha530 - a 0 * g 0 * hQ2
          · -- **BRANCH 3 (`U 14 = 0`, `lam ^ 5 = μ ^ 3`):** forces Branch 1!
            left
            have hU14_0 : U 14 = 0 := (mul_eq_zero.mp hQ2_U14).resolve_left hQ2
            have hU11_13 : U 11 * μ = lam * U 13 := mul_right_cancel₀ hg0 (by linear_combination eq23)
            have hU6_eq : U 6 = (lam * U 12 - U 13) * g 0 := by linear_combination eq24
            have hU12_rel : (lam ^ 2 - μ) * U 12 = lam * (1 - lam) * U 13 := by
              rw [hU6_eq] at eq20
              have h : g 0 * ((lam ^ 2 - μ) * U 12 - lam * (1 - lam) * U 13) = 0 := by
                linear_combination -eq20 - lam * g 0 * hU11_13
              exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hg0)
            have hU5_eq : U 5 = ((lam - 1) * U 11 - U 12) * g 0 := by linear_combination eq25
            have hU13_ne : U 13 ≠ 0 := by
              intro h13
              have h11 : U 11 = 0 := (mul_eq_zero.mp (by rw [h13, mul_zero] at hU11_13; exact hU11_13)).resolve_right hμ0
              by_cases hD2 : lam ^ 2 - μ = 0
              · have h12 : U 12 = 0 := by
                  have h0 : lam ^ 2 * U 5 + lam * (U 12 * (μ * g 0)) = 0 := by
                    rw [h13] at eq18; linear_combination -eq18 - lam * eq21
                  rw [hU5_eq, h11] at h0
                  have h1 : -(U 12 * g 0 * lam * (lam - μ)) = 0 := by linear_combination h0
                  have hlm : lam - μ ≠ 0 := fun hl ↦ by
                    have hl' : lam = μ := sub_eq_zero.mp hl
                    rw [hl'] at hD2
                    have h : μ * (μ - 1) = 0 := by linear_combination hD2
                    exact hμ1 ((mul_eq_zero.mp h).resolve_left hμ0)
                  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right hlm)).resolve_right
                    hlam0)).resolve_right hg0
                exact hnot_hi0 ⟨h11, h12, h13, hU14_0, hms0, hU10⟩
              · have h12 : U 12 = 0 := (mul_eq_zero.mp (by rw [h13, mul_zero] at hU12_rel; exact hU12_rel)).resolve_left hD2
                exact hnot_hi0 ⟨h11, h12, h13, hU14_0, hms0, hU10⟩
            have hlam5_eq : lam ^ 5 - μ ^ 3 = 0 := by
              have h0 : lam ^ 2 * U 5 + lam * (U 12 * (μ * g 0)) + (lam - 1) * (U 13 * (μ * g 0)) = 0 := by
                linear_combination -eq18 - lam * eq21
              rw [hU5_eq] at h0
              have h1' : lam ^ 2 * ((lam - 1) * U 11 - U 12) + lam * μ * U 12 +
                  (lam - 1) * μ * U 13 = 0 :=
                (mul_eq_zero.mp (by linear_combination h0 :
                  g 0 * (lam ^ 2 * ((lam - 1) * U 11 - U 12) + lam * μ * U 12 +
                    (lam - 1) * μ * U 13) = 0)).resolve_left hg0
              have hchar : ((lam - 1) * (lam ^ 5 - μ ^ 3)) * U 13 = 0 := by
                linear_combination (lam ^ 2 - μ) * μ * h1' -
                  lam ^ 2 * (lam - 1) * (lam ^ 2 - μ) * hU11_13 +
                  (lam ^ 2 - lam * μ) * μ * hU12_rel
              exact (mul_eq_zero.mp ((mul_eq_zero.mp hchar).resolve_right hU13_ne)).resolve_left
                (sub_ne_zero.mpr hlam1)
            -- Non-vanishing small factors mod `lam^5 = μ^3`:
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
              have h1 : μ ^ 3 * (μ - 1) * (μ + 1) = 0 := by linear_combination hlam5_eq
              exact hμm1 ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (pow_ne_zero 3 hμ0) hμ1))
            have hlpm_ne : lam + μ ≠ 0 := by
              intro hlpm
              have hl : lam = -μ := eq_neg_of_add_eq_zero_left hlpm
              rw [hl] at hlam5_eq
              have h1 : -(μ ^ 3 * (μ ^ 2 + 1)) = 0 := by linear_combination hlam5_eq
              exact hμ2p1 ((mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_left (pow_ne_zero 3 hμ0))
            -- Normalize `U 11, U 12, U 13` by `t := U 13 / (μ * (lam ^ 2 - μ)) ≠ 0`:
            let t : K := U 13 / (μ * (lam ^ 2 - μ))
            have ht_ne : t ≠ 0 := div_ne_zero hU13_ne (mul_ne_zero hμ0 hD2_ne)
            have hU13_t : U 13 = t * (μ * (lam ^ 2 - μ)) := by dsimp only [t]; field_simp [hμ0, hD2_ne]
            have hU11_t : U 11 = t * (lam * (lam ^ 2 - μ)) := by
              apply mul_right_cancel₀ hμ0; rw [hU11_13, hU13_t]; ring
            have hU12_t : U 12 = t * (lam * μ * (1 - lam)) := by
              apply mul_left_cancel₀ hD2_ne; rw [hU12_rel, hU13_t]; ring
            -- Extract the clean equations by dividing by `t ≠ 0`:
            have hc_r0 : lam * (lam ^ 2 - μ) * c 0 + μ ^ 2 * (lam - 1) * c 1 = 0 := by
              simp only [hU11_t, hU12_t, hU13_t, hU14_0, hms0] at eq2
              exact (mul_eq_zero.mp (by linear_combination eq2 :
                t * (lam * (lam ^ 2 - μ) * c 0 + μ ^ 2 * (lam - 1) * c 1) = 0)).resolve_left ht_ne
            have hc_r1 : lam ^ 2 * (lam - 1) * c 1 + μ * (lam ^ 2 - μ) * c 2 = 0 := by
              simp only [hU11_t, hU12_t, hU13_t, hU14_0, hms0] at eq3
              exact (mul_eq_zero.mp (by linear_combination -eq3 :
                t * lam * (lam ^ 2 * (lam - 1) * c 1 + μ * (lam ^ 2 - μ) * c 2) = 0)).resolve_left
                (mul_ne_zero ht_ne hlam0)
            have hc_e0 : (-lam ^ 4 + lam * μ ^ 2 + lam * μ - μ ^ 2) * c 0 +
                (-lam ^ 5 + lam ^ 4 * μ + lam ^ 4 - lam * μ ^ 2) * c 2 = 0 := by
              simp only [hU11_t, hU12_t, hU13_t, hU14_0, hms0] at eq_e0
              exact (mul_eq_zero.mp (by linear_combination eq_e0 :
                t * ((-lam ^ 4 + lam * μ ^ 2 + lam * μ - μ ^ 2) * c 0 +
                  (-lam ^ 5 + lam ^ 4 * μ + lam ^ 4 - lam * μ ^ 2) * c 2) = 0)).resolve_left ht_ne
            have hc0_eq : c 0 = lam ^ 2 * c 2 := by
              have h1 : lam ^ 3 * (lam ^ 2 - μ) * (c 0 - lam ^ 2 * c 2) = 0 := by
                linear_combination lam ^ 2 * hc_r0 - μ ^ 2 * hc_r1 - (lam ^ 2 - μ) * c 2 * hlam5_eq
              exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (pow_ne_zero 3 hlam0) hD2_ne))
            have hc2 : c 2 = 0 := by
              rw [hc0_eq] at hc_e0
              have h1 : (lam + μ) * (lam ^ 3 * (μ + 1) - μ ^ 2 * (lam + 1)) * c 2 = 0 := by
                linear_combination hc_e0 + (lam + 1) * c 2 * hlam5_eq
              exact (mul_eq_zero.mp h1).resolve_left
                (mul_ne_zero hlpm_ne (p3_ne_zero_of_lam5_eq_mu3 hlam5_eq hμ0 hμ1 hμm1 hμ2p1))
            have hc0 : c 0 = 0 := by rw [hc0_eq, hc2, mul_zero]
            -- Identical 3-line argument for `(a 0, a 1, a 3)` + `a 5 = a 2 * μ` + `a 4 = 0`:
            have ha5_eq : a 5 = a 2 * μ := by
              simp only [hU11_t, hU13_t, hU14_0, hms0] at eq10
              have h1 : t * lam * (lam ^ 2 - μ) * (a 5 - a 2 * μ) = 0 := by linear_combination eq10
              exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left
                (mul_ne_zero (mul_ne_zero ht_ne hlam0) hD2_ne))
            have ha4 : a 4 = 0 := by
              simp only [hU11_t, hU12_t, hU13_t, hU14_0, hms0, ha5_eq] at eq_e2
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
            have ha0 : a 0 = 0 := by
              rw [ha3_eq] at ha_e4
              have h1 : (lam + μ) * (lam ^ 3 * (μ + 1) - μ ^ 2 * (lam + 1)) * a 0 = 0 := by
                linear_combination ha_e4 + (lam + 1) * a 0 * hlam5_eq
              exact (mul_eq_zero.mp h1).resolve_left
                (mul_ne_zero hlpm_ne (p3_ne_zero_of_lam5_eq_mu3 hlam5_eq hμ0 hμ1 hμm1 hμ2p1))
            have ha3 : a 3 = 0 := by rw [ha3_eq, ha0, mul_zero]
            have ha52 : a 5 * g 0 = a 2 * g 2 := by rw [ha5_eq, hg2_eq]; ring
            exact ⟨hc0, hc2, ha0, ha3, ha4, ha52⟩
    · -- **HALF 2: `c 0 = c 1 = c 2 = a 2 = a 4 = a 5 = 0`!**
      push Not at hnz
      obtain ⟨hc0, hc1, hc2, ha2, ha4, ha5⟩ := hnz
      by_cases ha3 : a 3 = 0
      · exact Or.inr (Or.inl ⟨hc0, hc1, hc2, ha2, ha3, ha4, ha5⟩)
      · -- `a 3 ≠ 0`: Face 2 is surjective (`S = {0, 2}`, `U_same = {10, 13, 14}`)!
        right; right
        let S02 : Finset (Fin 5) := {0, 2}
        let U3 : Finset (Fin 15) := {10, 13, 14}
        have hsurj2 := surj_face2_of_a3_t02 hG hg2 ha4 ha3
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
              tauEntryCodeT02 2 r' col' = tauEntryCodeT02 0 r' col' := by decide
          rw [tauMat_const_eq_codeT02, tauMat_const_eq_codeT02, hcode r hr col]
        obtain ⟨U, M, lam, hU_nz, hM_supp, hcase_lam, hrel⟩ :=
          exists_left_eigenvector_mod_same_t02 hG (by decide : (0 : Fin 5) ∈ S02)
            (by decide : (2 : Fin 5) ∈ S02) hsurj0 U3 hsame_row hnot_sub
        let m10 : K := M 10; let m13 : K := M 13; let m14 : K := M 14
        have unpack2 (col : Fin 26) (s2 s0 : List (Fin 15 × Option (Fin 15)))
            (c10 c13 c14 : Option (Option (Fin 15)))
            (h2 : colSpecT02 2 col = s2) (h0 : colSpecT02 0 col = s0)
            (h10 : tauEntryCodeT02 0 10 col = c10)
            (h13 : tauEntryCodeT02 0 13 col = c13)
            (h14 : tauEntryCodeT02 0 14 col = c14) :
            evalColT02 U (cagVec c a g) s2 =
              lam * evalColT02 U (cagVec c a g) s0 +
                (m10 * evalCodeT02 (cagVec c a g) c10 +
                 m13 * evalCodeT02 (cagVec c a g) c13 +
                 m14 * evalCodeT02 (cagVec c a g) c14) := by
          have h := hrel col
          have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 0 r col =
              m10 * tauMat (fun _ ↦ cagVec c a g) 0 10 col +
              m13 * tauMat (fun _ ↦ cagVec c a g) 0 13 col +
              m14 * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
            simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
              show (10 : Fin 15) ≠ 13 by decide, show (10 : Fin 15) ≠ 14 by decide,
              show (13 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m10, m13, m14]
            ring
          rw [hsumU, sum_col_eq_evalColT02 U (cagVec c a g) 2 col s2 h2,
            sum_col_eq_evalColT02 U (cagVec c a g) 0 col s0 h0,
            tauMat_const_eq_codeT02, tauMat_const_eq_codeT02, tauMat_const_eq_codeT02,
            h10, h13, h14] at h
          exact h
        -- Helper: shift `m13' := m13 + (lam - 1) * U 13` and `m14' := m14 + (lam - 1) * U 14` so BOTH `lam = 1` and `lam ≠ 1` use the EXACT same equations!
        let m13' : K := m13 + (lam - 1) * U 13
        let m14' : K := m14 + (lam - 1) * U 14
        have eq3 : U 0 = 0 := by
          have h := unpack2 3 [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)]
            [(11, some 2), (13, some 3), (14, some 3)] none (some (some 3)) (some (some 3))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, hc1, hc2, mul_zero, add_zero] at h; linear_combination h
        have eq10 : U 2 = 0 := by
          have h := unpack2 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)]
            [(13, some 7), (14, some 7)] none (some (some 7)) (some (some 7))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, ha2, ha5, mul_zero, add_zero] at h; linear_combination h
        have eq7 : U 1 = lam * U 2 := by
          have h := unpack2 7 [(1, none), (12, some 10), (13, some 9), (14, some 9)]
            [(2, none), (11, some 10), (13, some 9), (14, some 9)] none (some (some 9)) (some (some 9))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, ha4, ha5, mul_zero, add_zero] at h; linear_combination h
        have hU1_0 : U 1 = 0 := by rw [eq7, eq10, mul_zero]
        have eq21 : lam * U 5 = 0 := by
          have h := unpack2 21 [(12, some 12)] [(5, none), (11, some 12), (12, some 12)] none none none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, hg1, mul_zero, add_zero] at h; linear_combination -h
        have eq24 : lam * (U 12 * g 0) = 0 := by
          have h := unpack2 24 [(11, some 12)] [(12, some 11)] none none none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, hg1, mul_zero, add_zero] at h; linear_combination -h
        have eq17 : 0 = lam * U 9 + m14' * g 2 := by
          have h := unpack2 17 [(14, some 13)] [(9, none), (12, some 14), (14, some 13)] none none (some (some 13))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, hg3, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq18 : 0 = lam * (U 8 + U 12 * g 2) + m13' * g 2 := by
          have h := unpack2 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none (some (some 13)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq19 : U 9 = lam * U 7 := by
          have h := unpack2 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
            none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, hg1, hg3, mul_zero, add_zero] at h; linear_combination h
        have eq20 : U 8 + U 12 * g 2 = lam * (U 6 + U 11 * g 2) := by
          have h := unpack2 20 [(8, none), (12, some 13), (13, some 12)] [(6, none), (11, some 13), (13, some 12)]
            none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
        have eq22 : U 7 = m14' * g 0 := by
          have h := unpack2 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)] none none (some (some 11))
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, hg3, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq23 : U 6 + U 11 * g 2 = m13' * g 0 := by
          have h := unpack2 23 [(6, none), (11, some 13), (13, some 11)] [(13, some 11)] none (some (some 11)) none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq25 : U 5 + U 11 * g 0 + U 12 * g 0 = lam * (U 11 * g 0) := by
          have h := unpack2 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] none none none
            (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h; linear_combination h
        have eq4 : 0 = m14' * c 3 := by
          have h := unpack2 4 [(11, some 3), (12, some 3), (14, some 4)] [(11, some 3), (12, some 3), (14, some 4)]
            none none (some (some 4)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, hc2, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq5 : (U 11 + U 12) * c 3 = lam * ((U 11 + U 12) * c 3) + m13' * c 3 := by
          have h := unpack2 5 [(11, some 4), (12, some 4), (13, some 4)] [(11, some 4), (12, some 4), (13, some 4)]
            none (some (some 4)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq8 : 0 = lam * U 3 + m14' * a 3 := by
          have h := unpack2 8 [(12, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)]
            none none (some (some 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, ha4, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq9 : U 12 * a 3 = lam * (U 4 + (U 11 + U 12) * a 3) + m13' * a 3 := by
          have h := unpack2 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)]
            none (some (some 8)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq11 : 0 = m14' * a 1 := by
          have h := unpack2 11 [(11, some 9), (14, some 6)] [(12, some 7), (14, some 6)]
            none none (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, ha2, ha4, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq12 : U 11 * a 3 = lam * (U 12 * a 1) + m13' * a 1 := by
          have h := unpack2 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)]
            none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        have eq13 : U 3 = m14' * a 0 := by
          have h := unpack2 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)]
            none none (some (some 5)) (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, ha2, mul_zero, add_zero] at h
          dsimp only [m14']; linear_combination h
        have eq14 : U 4 + (U 11 + U 12) * a 1 = lam * (U 11 * a 1) + m13' * a 0 := by
          have h := unpack2 14 [(4, none), (11, some 6), (12, some 6), (13, some 5)] [(11, some 6), (13, some 5)]
            none (some (some 5)) none (by decide) (by decide) (by decide) (by decide) (by decide)
          simp only [evalColT02, evalCodeT02, cagVec, mul_zero, add_zero] at h
          dsimp only [m13']; linear_combination h
        -- Helper: `lam ≠ 0`!
        have hlam0 : lam ≠ 0 := by
          intro h0; subst h0
          have hm14 : m14' = 0 := (mul_eq_zero.mp (by linear_combination -eq17)).resolve_right hg2
          have hm13 : m13' = 0 := (mul_eq_zero.mp (by linear_combination -eq18)).resolve_right hg2
          have hU11 : U 11 = 0 := (mul_eq_zero.mp (by rw [hm13] at eq12; linear_combination eq12)).resolve_right ha3
          have hU12 : U 12 = 0 := (mul_eq_zero.mp (by rw [hm13] at eq9; linear_combination eq9)).resolve_right ha3
          have hU5 : U 5 = 0 := by rw [hU11, hU12] at eq25; linear_combination eq25
          have hU6 : U 6 = 0 := by rw [hU11, hm13] at eq23; linear_combination eq23
          have hU7 : U 7 = 0 := by rw [hm14] at eq22; linear_combination eq22
          have hU8 : U 8 = 0 := by rw [hU12] at eq20; linear_combination eq20
          have hU9 : U 9 = 0 := by linear_combination eq19
          have hU3 : U 3 = 0 := by rw [hm14] at eq13; linear_combination eq13
          have hU4 : U 4 = 0 := by rw [hU11, hU12, hm13] at eq14; linear_combination eq14
          obtain ⟨r, hr, hne⟩ := hU_nz
          fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
        have hU5_0 : U 5 = 0 := (mul_eq_zero.mp eq21).resolve_left hlam0
        have hU12_0 : U 12 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp eq24).resolve_left hlam0)).resolve_right hg0
        have hm14_Q2 : (lam ^ 2 * g 0 + g 2) * m14' = 0 := by
          linear_combination -eq17 - lam * eq19 - lam ^ 2 * eq22
        have hm13_Q2 : (lam ^ 2 * g 0 + g 2) * m13' = 0 := by
          rw [hU12_0] at eq18 eq20
          linear_combination -eq18 - lam * eq20 - lam ^ 2 * eq23
        have hQ2_0 : lam ^ 2 * g 0 + g 2 = 0 := by
          by_contra hQ2_ne
          have hm14 : m14' = 0 := (mul_eq_zero.mp hm14_Q2).resolve_left hQ2_ne
          have hm13 : m13' = 0 := (mul_eq_zero.mp hm13_Q2).resolve_left hQ2_ne
          have hU11 : U 11 = 0 := (mul_eq_zero.mp (by rw [hU12_0, hm13] at eq12; linear_combination eq12)).resolve_right ha3
          have hU6 : U 6 = 0 := by rw [hU11, hm13] at eq23; linear_combination eq23
          have hU7 : U 7 = 0 := by rw [hm14] at eq22; linear_combination eq22
          have hU8 : U 8 = 0 := by rw [hU12_0, hU6, hU11] at eq20; linear_combination eq20
          have hU9 : U 9 = 0 := by rw [hU7] at eq19; linear_combination eq19
          have hU3 : U 3 = 0 := by rw [hm14] at eq13; linear_combination eq13
          have hU4 : U 4 = 0 := by rw [hU11, hU12_0, hm13] at eq14; linear_combination eq14
          obtain ⟨r, hr, hne⟩ := hU_nz
          fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
        -- Now `lam ^ 2 * g 0 + g 2 = 0` ⇒ `lam ≠ 1` ⇒ `U 11 = 0` ⇒ `m13' ≠ 0 ∨ m14' ≠ 0`!
        have hlam1 : lam ≠ 1 := fun h1 ↦ hμm1 (by
          rw [h1, one_pow, one_mul, hg2_eq] at hQ2_0
          exact (mul_eq_zero.mp (by linear_combination hQ2_0 : g 0 * (μ + 1) = 0)).resolve_left hg0)
        have hU11_0 : U 11 = 0 := by
          rw [hU5_0, hU12_0] at eq25
          have h : U 11 * g 0 * (1 - lam) = 0 := by linear_combination eq25
          exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr (Ne.symm hlam1)))).resolve_right hg0
        have hm_nz : m13' ≠ 0 ∨ m14' ≠ 0 := by
          by_contra hall; push Not at hall
          obtain ⟨hm13, hm14⟩ := hall
          have hU6 : U 6 = 0 := by rw [hU11_0, hm13] at eq23; linear_combination eq23
          have hU7 : U 7 = 0 := by rw [hm14] at eq22; linear_combination eq22
          have hU8 : U 8 = 0 := by rw [hU12_0, hU6, hU11_0] at eq20; linear_combination eq20
          have hU9 : U 9 = 0 := by rw [hU7] at eq19; linear_combination eq19
          have hU3 : U 3 = 0 := by rw [hm14] at eq13; linear_combination eq13
          have hU4 : U 4 = 0 := by rw [hU11_0, hU12_0, hm13] at eq14; linear_combination eq14
          obtain ⟨r, hr, hne⟩ := hU_nz
          fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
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
        refine ⟨hc1, hc2, ha2, lam, hQ2_0, by simp [hc0, hc3], by simp [ha4, ha1], ?_⟩
        rw [ha5, zero_mul, zero_add]
        linear_combination lam * g 0 * ha30 - a 0 * hQ2_0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
