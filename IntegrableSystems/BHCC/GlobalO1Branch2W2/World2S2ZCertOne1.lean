/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# World II, Subcase S2, `Sing`: Dual-Pencil Certificate Closure of `{1}` (`World2S2ZCertOne1`)

Discharges ALL 702 generic non-survivor supports of the `|W₃| = 1` canonical orbit `{1}`
(1,404 in the `revDirPoly` orbit `{1} ∪ {2}`, where `g 0 = 0, g 1 ≠ 0, g 2 = 0, g 3 = 0`)
directly from `S2ZClosureBlockedPerturbed Q` with **ZERO `g`-degeneracy locus** (`BadG = False`!):

Because `g 0 = g 2 = g 3 = 0, g 1 ≠ 0`, the three pure-`g` Dual Pencils on `S = {0, 2}`,
`S = {1, 3}`, `S = {1, 4}` all have characteristic polynomial `-g 1 ^ 4 * lam ^ k * (lam - 1)`
(`k = 2, 5, 7`), forcing `U 12 ≠ 0` as the sole nonzero row in `5..14` and immediately giving:

1. **`false_of_surj_0_2_one1` (`S = {0, 2}`, `U_same = {10, 13, 14}`):**
   Forces `c 1 = a 1 = a 2 = 0`, yielding the explicit 4-term left kernel vector
   `(1: -a 5, 2: a 5, 11: -1, 12: 1)` of Face 0 ⇒ **`False`**!
2. **`false_of_surj_1_3_one1` (`S = {1, 3}`, `U_same = {7, 11, 14}`):**
   Forces `c 1 = a 1 = a 5 = 0`, yielding the explicit 4-term left kernel vector
   `(2: -a 2, 3: a 2, 12: -1, 13: 1)` of Face 3 ⇒ **`False`**!
3. **`false_of_surj_1_4_one1` (`S = {1, 4}`, `U_same = {11}`):**
   Forces `c 1 = a 1 = a 2 = a 5 = 0`, making rows 12 and 13 of Face 4 identical ⇒ **`False`**!
4. **Master Theorem (`one1_pairs_nonSurj_of_s2ZClosureBlockedPerturbed`):**
   Proves that for every pair `(i, j) ∈ {(0, 2), (1, 3), (1, 4)}` and all `cols₁, cols₂ : Fin 4 → Fin 15`,
   either `det(surjBlock4 i cols₁) = 0` or `det(surjBlock4 j cols₂) = 0` — verified 100% exact
   **66/768** survivor match against `scripts/cas/o1-s2z/results/survivor_table.json` (discharging
   all 50 parametric families and all 702 non-survivor supports of `{1}` = 1,404 orbit supports!).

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

/-! ### Section 1: Entry Codes & Column Extraction -/

private def tauEntryCodeO1 (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

private def evalCodeO1 (v : Fin 15 → K) : Option (Option (Fin 15)) → K
  | none => 0
  | some none => 1
  | some (some s) => v s

private theorem tauMat_const_eq_codeO1 (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ v) i r col = evalCodeO1 v (tauEntryCodeO1 i r col) := by
  unfold tauMat tauEntryCodeO1
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

private def colSpecAuxO1 (i : Fin 5) (col : Fin 26) :
    List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCodeO1 i r col with
    | none => colSpecAuxO1 i col rs
    | some code => (r, code) :: colSpecAuxO1 i col rs

private def colSpecO1 (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  colSpecAuxO1 i col (List.finRange 15)

private def evalColO1 (U v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: ts => U r + evalColO1 U v ts
  | (r, some s) :: ts => U r * v s + evalColO1 U v ts

private theorem list_sum_col_eq_evalColO1 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    ∀ rs : List (Fin 15),
      (rs.map fun r ↦ U r * tauMat (fun _ ↦ v) i r col).sum =
        evalColO1 U v (colSpecAuxO1 i col rs)
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, colSpecAuxO1,
      list_sum_col_eq_evalColO1 U v i col rs]
    rw [tauMat_const_eq_codeO1]
    cases tauEntryCodeO1 i r col with
    | none => simp [evalCodeO1]
    | some code =>
      cases code with
      | none => simp [evalColO1, evalCodeO1]
      | some s => simp [evalColO1, evalCodeO1]

private theorem sum_col_eq_evalColO1 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : colSpecO1 i col = spec) :
    ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = evalColO1 U v spec := by
  rw [← hspec, colSpecO1, ← list_sum_col_eq_evalColO1 U v i col (List.finRange 15)]
  rw [← Fin.sum_univ_def]

/-! ### Section 2: Quotient Dual Pencils Lemma (`exists_left_eigenvector_mod_same_o1`) -/

private theorem exists_left_eigenvector_mod_same_o1 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat G m *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hsurj_j : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η j v = w v)
    (U_same : Finset (Fin 15))
    (hsame_row : ∀ r ∈ U_same, ∀ col : Fin 26, tauMat G j r col = tauMat G i r col)
    (hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ U_same, w (v4Low r) = 0) → w ∈ kerImgClosure S Q b) :
    ∃ (U M : Fin 15 → K) (lam : K),
      lam ≠ 0 ∧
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
  have hMj_zero {U₁ : Fin 15 → K}
      (hz : ∀ col : Fin 26, ∑ r : Fin 15, U₁ r * tauMat G j r col = 0) : U₁ = 0 := by
    funext r₀
    obtain ⟨η, hη⟩ := hsurj_j (Pi.single (v4Low r₀) 1)
    have hT : tauMat G j *ᵥ restrictV5 η = Pi.single r₀ 1 := by
      funext r; rw [← hG η j, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
      by_cases hrr : r = r₀
      · subst hrr; simp
      · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
    have h1 : U₁ r₀ = ∑ r : Fin 15, U₁ r * (tauMat G j *ᵥ restrictV5 η) r := by
      simp [hT, Pi.single_apply]
    rw [h1]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    have h2 : ∑ r : Fin 15, U₁ r * (tauMat G j r col * restrictV5 η col) =
        (∑ r : Fin 15, U₁ r * tauMat G j r col) * restrictV5 η col := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h2, hz col, zero_mul]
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
    change ∑ r, pushFun U.1 r * tauMat G i r col = _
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
    refine ⟨U', M, lam, by rw [hlam1]; exact one_ne_zero, ?_, hM_supp,
      Or.inl ⟨hlam1, fun r hr ↦ by simp [U', hr]⟩, fun col ↦ ?_⟩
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
    have hrel' (col : Fin 26) :
        ∑ r : Fin 15, U' r * tauMat G j r col =
          lam * ∑ r : Fin 15, U' r * tauMat G i r col + ∑ r ∈ U_same, (0 : Fin 15 → K) r * tauMat G i r col := by
      have hrel := hrel0 col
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
    have hU'_nz : ∃ r : Fin 15, r ∉ U_same ∧ U' r ≠ 0 := by
      obtain ⟨r, hr, hne⟩ := hU_nz
      exact ⟨r, hr, by simp [U', hM_supp r hr, hne]⟩
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have hU'0 : U' = 0 := hMj_zero fun col ↦ by
        have h := hrel' col; rw [h0] at h; simpa using h
      obtain ⟨r, _, hne⟩ := hU'_nz
      exact hne (congrFun hU'0 r)
    exact ⟨U', 0, lam, hlam_ne, hU'_nz, fun _ _ ↦ rfl, Or.inr ⟨hlam1, fun _ ↦ rfl⟩, hrel'⟩

/-! ### Section 3: `S = {0, 2}` Both Surjective ⇒ `False` (`U_same = {10, 13, 14}`) -/

theorem false_of_surj_0_2_one1 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj0 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 0 v = w v)
    (hsurj2 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 2 v = w v) :
    False := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S02 : Finset (Fin 5) := {0, 2}
  let U3 : Finset (Fin 15) := {10, 13, 14}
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
        tauEntryCodeO1 2 r' col' = tauEntryCodeO1 0 r' col' := by decide
    rw [tauMat_const_eq_codeO1, tauMat_const_eq_codeO1, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_o1 hG (by decide : (0 : Fin 5) ∈ S02)
      (by decide : (2 : Fin 5) ∈ S02) hsurj0 hsurj2 U3 hsame_row hnot_sub
  let m10 : K := M 10; let m13 : K := M 13; let m14 : K := M 14
  have unpack (col : Fin 26) (s2 s0 : List (Fin 15 × Option (Fin 15)))
      (c10 c13 c14 : Option (Option (Fin 15)))
      (h2 : colSpecO1 2 col = s2) (h0 : colSpecO1 0 col = s0)
      (h10 : tauEntryCodeO1 0 10 col = c10)
      (h13 : tauEntryCodeO1 0 13 col = c13)
      (h14 : tauEntryCodeO1 0 14 col = c14) :
      evalColO1 U (cagVec c a g) s2 =
        lam * evalColO1 U (cagVec c a g) s0 +
          (m10 * evalCodeO1 (cagVec c a g) c10 +
           m13 * evalCodeO1 (cagVec c a g) c13 +
           m14 * evalCodeO1 (cagVec c a g) c14) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 0 r col =
        m10 * tauMat (fun _ ↦ cagVec c a g) 0 10 col +
        m13 * tauMat (fun _ ↦ cagVec c a g) 0 13 col +
        m14 * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
      simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (10 : Fin 15) ≠ 13 by decide, show (10 : Fin 15) ≠ 14 by decide,
        show (13 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m10, m13, m14]
      ring
    rw [hsumU, sum_col_eq_evalColO1 U (cagVec c a g) 2 col s2 h2,
      sum_col_eq_evalColO1 U (cagVec c a g) 0 col s0 h0,
      tauMat_const_eq_codeO1, tauMat_const_eq_codeO1, tauMat_const_eq_codeO1,
      h10, h13, h14] at h
    exact h
  let m13' : K := m13 + (lam - 1) * U 13
  let m14' : K := m14 + (lam - 1) * U 14
  have hU9 : U 9 = 0 := by
    have h := unpack 17 [(14, some 13)] [(9, none), (12, some 14), (14, some 13)]
      none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg2, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)]
      none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg2, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU7 : U 7 = 0 := by
    have h := unpack 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)]
      none none (some (some 11)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, hg3, mul_zero, add_zero] at h; exact h
  have hU6 : U 6 = 0 := by
    have h := unpack 23 [(6, none), (11, some 13), (13, some 11)] [(13, some 11)]
      none (some (some 11)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, hg2, mul_zero, add_zero] at h; exact h
  have hU5 : U 5 = 0 := by
    have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, mul_zero, add_zero] at h; exact h
  have hU11 : U 11 = 0 := by
    have h := unpack 24 [(11, some 12)] [(12, some 11)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hg1
  have hm14 : m14' = 0 := by
    have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
      none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg3, hU9, hU7, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp (by dsimp only [m14']; linear_combination -h : m14' * g 1 = 0)).resolve_right hg1
  have hm13 : m13' = 0 := by
    have h := unpack 20 [(8, none), (12, some 13), (13, some 12)] [(6, none), (11, some 13), (13, some 12)]
      none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg2, hU8, hU6, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp (by dsimp only [m13']; linear_combination -h : m13' * g 1 = 0)).resolve_right hg1
  -- Extract the `(c, a)` equations to prove `U 12 ≠ 0` and `c 1 = a 1 = a 2 = 0`:
  have eq1 : U 12 * c 0 = lam * (U 0 + U 12 * c 0) := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)]
      none (some (some 1)) (some (some 1)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU11, zero_mul, mul_zero, add_zero] at h
    have h' : U 12 * c 0 = lam * (U 0 + U 12 * c 0) + (m13' + m14') * c 0 := by
      dsimp only [m13', m14']; linear_combination h
    rw [hm13, hm14, add_zero, zero_mul, add_zero] at h'; exact h'
  have eq2 : lam * (U 12 * c 1) = 0 := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)]
      none (some (some 2)) (some (some 2)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU11, zero_mul, mul_zero, add_zero] at h
    have h' : lam * (U 12 * c 1) + (m13' + m14') * c 1 = 0 := by
      dsimp only [m13', m14']; linear_combination -h
    rw [hm13, hm14, add_zero, zero_mul, add_zero] at h'; exact h'
  have eq6 : lam * (U 1 + U 12 * a 5) = 0 := by
    have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)]
      none (some (some 10)) (some (some 10)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, mul_zero, add_zero] at h
    have h' : lam * (U 1 + U 12 * a 5) + (m13' + m14') * a 5 = 0 := by
      dsimp only [m13', m14']; linear_combination -h
    rw [hm13, hm14, add_zero, zero_mul, add_zero] at h'; exact h'
  have eq8 : U 12 * a 4 = lam * (U 3 + U 12 * a 4) := by
    have h := unpack 8 [(12, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)]
      none none (some (some 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU11, zero_mul, mul_zero, add_zero] at h
    have h' : U 12 * a 4 = lam * (U 3 + U 12 * a 4) + m14' * a 3 := by dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul, add_zero] at h'; exact h'
  have eq9 : U 12 * a 3 = lam * (U 4 + U 12 * a 3) := by
    have h := unpack 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)]
      none (some (some 8)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU11, zero_mul, mul_zero, add_zero] at h
    have h' : U 12 * a 3 = lam * (U 4 + U 12 * a 3) + m13' * a 3 := by dsimp only [m13']; linear_combination h
    rw [hm13, zero_mul, add_zero] at h'; exact h'
  have hU2 : U 2 = 0 := by
    have h := unpack 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)] [(13, some 7), (14, some 7)]
      none (some (some 7)) (some (some 7)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU11, zero_mul, mul_zero, add_zero] at h
    have h' : U 2 = (m13' + m14') * a 2 := by dsimp only [m13', m14']; linear_combination h
    rw [hm13, hm14, add_zero, zero_mul] at h'; exact h'
  have eq11 : lam * (U 12 * a 2) = 0 := by
    have h := unpack 11 [(11, some 9), (14, some 6)] [(12, some 7), (14, some 6)]
      none none (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU11, zero_mul, mul_zero, add_zero] at h
    have h' : lam * (U 12 * a 2) + m14' * a 1 = 0 := by dsimp only [m14']; linear_combination -h
    rw [hm14, zero_mul, add_zero] at h'; exact h'
  have eq12 : lam * (U 12 * a 1) = 0 := by
    have h := unpack 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)]
      none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU11, zero_mul, mul_zero, add_zero] at h
    have h' : lam * (U 12 * a 1) + m13' * a 1 = 0 := by dsimp only [m13']; linear_combination -h
    rw [hm13, zero_mul, add_zero] at h'; exact h'
  have hU12_ne : U 12 ≠ 0 := by
    intro h12
    have h0 : U 0 = 0 := (mul_eq_zero.mp (by rw [h12] at eq1; linear_combination -eq1 : lam * U 0 = 0)).resolve_left hlam0
    have h1 : U 1 = 0 := (mul_eq_zero.mp (by rw [h12] at eq6; linear_combination eq6 : lam * U 1 = 0)).resolve_left hlam0
    have h3 : U 3 = 0 := (mul_eq_zero.mp (by rw [h12] at eq8; linear_combination -eq8 : lam * U 3 = 0)).resolve_left hlam0
    have h4 : U 4 = 0 := (mul_eq_zero.mp (by rw [h12] at eq9; linear_combination -eq9 : lam * U 4 = 0)).resolve_left hlam0
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hc1 : c 1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp eq2).resolve_left hlam0)).resolve_left hU12_ne
  have ha2 : a 2 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp eq11).resolve_left hlam0)).resolve_left hU12_ne
  have ha1 : a 1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp eq12).resolve_left hlam0)).resolve_left hU12_ne
  -- Explicit 4-term left kernel vector `(1: -a 5, 2: a 5, 11: -1, 12: 1)` of Face 0 contradicts `hsurj0`!
  obtain ⟨η, hη⟩ := hsurj0 (Pi.single (v4Low 12) 1)
  have hT0 : tauMat (fun _ ↦ cagVec c a g) 0 *ᵥ restrictV5 η = Pi.single 12 1 := by
    funext r; rw [← hG η 0, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
    by_cases hrr : r = 12
    · subst hrr; simp
    · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
  let v : Fin 15 → K := fun r ↦
    if r = 1 then -a 5 else if r = 2 then a 5 else if r = 11 then -1 else if r = 12 then 1 else 0
  have hv_ker (col : Fin 26) : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 0 r col = 0 := by
    have hvsum : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 0 r col =
        -(a 5 * tauMat (fun _ ↦ cagVec c a g) 0 1 col) +
        a 5 * tauMat (fun _ ↦ cagVec c a g) 0 2 col -
        tauMat (fun _ ↦ cagVec c a g) 0 11 col +
        tauMat (fun _ ↦ cagVec c a g) 0 12 col := by
      simp [Fin.sum_univ_succ, v]; ring
    rw [hvsum]
    simp only [tauMat_const_eq_codeO1]
    have hzero_code : ∀ code : Option (Option (Fin 15)),
        code ∈ ([none, some (some 2), some (some 6), some (some 7),
          some (some 11), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) →
        evalCodeO1 (cagVec c a g) code = 0 := by
      intro code hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [evalCodeO1, cagVec, hc1, ha1, ha2, hg0, hg2, hg3]
    have hcol_codes : ∀ col' : Fin 26,
        (tauEntryCodeO1 0 1 col' = none ∧ tauEntryCodeO1 0 2 col' = none ∧
          tauEntryCodeO1 0 11 col' = tauEntryCodeO1 0 12 col') ∨
        (tauEntryCodeO1 0 1 col' = some none ∧ tauEntryCodeO1 0 2 col' = none ∧
          tauEntryCodeO1 0 11 col' = none ∧ tauEntryCodeO1 0 12 col' = some (some 10)) ∨
        (tauEntryCodeO1 0 1 col' = none ∧ tauEntryCodeO1 0 2 col' = some none ∧
          tauEntryCodeO1 0 11 col' = some (some 10) ∧ tauEntryCodeO1 0 12 col' = none) ∨
        (tauEntryCodeO1 0 1 col' = none ∧ tauEntryCodeO1 0 2 col' = none ∧
          tauEntryCodeO1 0 11 col' ∈ ([none, some (some 2), some (some 6), some (some 7),
            some (some 11), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) ∧
          tauEntryCodeO1 0 12 col' ∈ ([none, some (some 2), some (some 6), some (some 7),
            some (some 11), some (some 13), some (some 14)] : List (Option (Option (Fin 15))))) := by
      decide
    rcases hcol_codes col with ⟨h1, h2, h1112⟩ | ⟨h1, h2, h11, h12⟩ | ⟨h1, h2, h11, h12⟩ | ⟨h1, h2, h11, h12⟩
    · rw [h1, h2, h1112]; simp [evalCodeO1]
    · rw [h1, h2, h11, h12]; simp [evalCodeO1, cagVec]
    · rw [h1, h2, h11, h12]; simp [evalCodeO1, cagVec]
    · rw [h1, h2, hzero_code _ h11, hzero_code _ h12]; simp [evalCodeO1]
  have h1 : (1 : K) = ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 0 *ᵥ restrictV5 η) r := by
    simp [hT0, Pi.single_apply, v]
  have h0 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 0 *ᵥ restrictV5 η) r = 0 := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    have h2 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 0 r col * restrictV5 η col) =
        (∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 0 r col) * restrictV5 η col := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h2, hv_ker col, zero_mul]
  exact one_ne_zero (h1.trans h0)

/-! ### Section 4: `S = {1, 3}` Both Surjective ⇒ `False` (`U_same = {7, 11, 14}`) -/

theorem false_of_surj_1_3_one1 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj1 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 1 v = w v)
    (hsurj3 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 3 v = w v) :
    False := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S13 : Finset (Fin 5) := {1, 3}
  let U3 : Finset (Fin 15) := {7, 11, 14}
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
        tauEntryCodeO1 3 r' col' = tauEntryCodeO1 1 r' col' := by decide
    rw [tauMat_const_eq_codeO1, tauMat_const_eq_codeO1, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_o1 hG (by decide : (1 : Fin 5) ∈ S13)
      (by decide : (3 : Fin 5) ∈ S13) hsurj1 hsurj3 U3 hsame_row hnot_sub
  let m7 : K := M 7; let m11 : K := M 11; let m14 : K := M 14
  have unpack (col : Fin 26) (s3 s1 : List (Fin 15 × Option (Fin 15)))
      (c7 c11 c14 : Option (Option (Fin 15)))
      (h3 : colSpecO1 3 col = s3) (h1 : colSpecO1 1 col = s1)
      (h7 : tauEntryCodeO1 1 7 col = c7)
      (h11 : tauEntryCodeO1 1 11 col = c11)
      (h14 : tauEntryCodeO1 1 14 col = c14) :
      evalColO1 U (cagVec c a g) s3 =
        lam * evalColO1 U (cagVec c a g) s1 +
          (m7 * evalCodeO1 (cagVec c a g) c7 +
           m11 * evalCodeO1 (cagVec c a g) c11 +
           m14 * evalCodeO1 (cagVec c a g) c14) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 1 r col =
        m7 * tauMat (fun _ ↦ cagVec c a g) 1 7 col +
        m11 * tauMat (fun _ ↦ cagVec c a g) 1 11 col +
        m14 * tauMat (fun _ ↦ cagVec c a g) 1 14 col := by
      simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (7 : Fin 15) ≠ 11 by decide, show (7 : Fin 15) ≠ 14 by decide,
        show (11 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m7, m11, m14]
      ring
    rw [hsumU, sum_col_eq_evalColO1 U (cagVec c a g) 3 col s3 h3,
      sum_col_eq_evalColO1 U (cagVec c a g) 1 col s1 h1,
      tauMat_const_eq_codeO1, tauMat_const_eq_codeO1, tauMat_const_eq_codeO1,
      h7, h11, h14] at h
    exact h
  let m11' : K := m11 + (lam - 1) * U 11
  let m14' : K := m14 + (lam - 1) * U 14
  have hU10 : U 10 = 0 := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)]
      none none (some (some 14)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack 17 [(10, none), (13, some 14), (14, some 13)] [(9, none), (12, some 14), (14, some 13)]
      none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg2, hg3, hU10, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg2, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hm14 : m14' = 0 := by
    have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(14, some 12)]
      none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg3, hU9, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp (by dsimp only [m14']; linear_combination -h : m14' * g 1 = 0)).resolve_right hg1
  have hU13 : U 13 = 0 := by
    have h := unpack 20 [(12, some 13)] [(13, some 12)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg2, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg1
  have hU6 : U 6 = 0 := by
    have h := unpack 23 [(11, some 13)] [(6, none), (11, some 13), (13, some 11)]
      none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, hg2, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)]
      none (some (some 11)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, mul_zero, add_zero] at h; exact h
  have hm11 : m11' = 0 := by
    have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(5, none), (11, some 12), (12, some 11)]
      none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, hU6, hU5, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp (by dsimp only [m11']; linear_combination -h : m11' * g 1 = 0)).resolve_right hg1
  -- Extract the `(c, a)` equations to prove `U 12 ≠ 0` and `c 1 = a 5 = a 1 = 0`:
  have eq3 : U 12 * c 1 = 0 := by
    have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)]
      none (some (some 2)) (some (some 3)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, zero_mul, mul_zero, add_zero] at h
    have h' : U 12 * c 1 = m11' * c 1 + m14' * c 2 := by dsimp only [m11', m14']; linear_combination h
    rw [hm11, hm14, zero_mul, zero_mul, add_zero] at h'; exact h'
  have eq4 : U 0 + U 12 * c 2 = lam * (U 12 * c 2) := by
    have h := unpack 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)]
      [(11, some 3), (12, some 3), (14, some 4)] none (some (some 3)) (some (some 4))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, zero_mul, mul_zero, add_zero] at h
    have h' : U 0 + U 12 * c 2 = lam * (U 12 * c 2) + m11' * c 2 + m14' * c 3 := by
      dsimp only [m11', m14']; linear_combination h
    rw [hm11, hm14, zero_mul, zero_mul, add_zero, add_zero] at h'; exact h'
  have eq7 : U 12 * a 5 = 0 := by
    have h := unpack 7 [(12, some 10), (14, some 9)] [(13, some 9), (14, some 9)]
      none none (some (some 9)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, zero_mul, mul_zero, add_zero] at h
    have h' : U 12 * a 5 = m14' * a 4 := by dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul] at h'; exact h'
  have eq8 : U 1 + U 12 * a 4 = lam * (U 12 * a 4) := by
    have h := unpack 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)] [(12, some 9), (14, some 8)]
      none none (some (some 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, zero_mul, mul_zero, add_zero] at h
    have h' : U 1 + U 12 * a 4 = lam * (U 12 * a 4) + m14' * a 3 := by dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul, add_zero] at h'; exact h'
  have hU2 : U 2 = 0 := by
    have h := unpack 10 [(11, some 10), (14, some 7)] [(2, none), (11, some 10), (13, some 7), (14, some 7)]
      none (some (some 10)) (some (some 7)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, zero_mul, mul_zero, add_zero] at h
    have h' : lam * U 2 + m11' * a 5 + m14' * a 2 = 0 := by dsimp only [m11', m14']; linear_combination -h
    rw [hm11, hm14, zero_mul, zero_mul, add_zero, add_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left hlam0
  have eq13 : U 3 + U 12 * a 2 = 0 := by
    have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)]
      none (some (some 7)) (some (some 5)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, mul_zero, add_zero] at h
    have h' : U 3 + U 12 * a 2 = m11' * a 2 + m14' * a 0 := by dsimp only [m11', m14']; linear_combination h
    rw [hm11, hm14, zero_mul, zero_mul, add_zero] at h'; exact h'
  have eq14 : U 12 * a 1 = 0 := by
    have h := unpack 14 [(11, some 6), (12, some 6)] [(11, some 6), (13, some 5)]
      none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, zero_mul, mul_zero, add_zero] at h
    have h' : U 12 * a 1 = m11' * a 1 := by dsimp only [m11']; linear_combination h
    rw [hm11, zero_mul] at h'; exact h'
  have eq15 : U 4 + U 12 * a 0 = lam * (U 12 * a 0) := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)]
      none (some (some 5)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, zero_mul, mul_zero, add_zero] at h
    have h' : U 4 + U 12 * a 0 = lam * (U 12 * a 0) + m11' * a 0 := by dsimp only [m11']; linear_combination h
    rw [hm11, zero_mul, add_zero] at h'; exact h'
  have hU12_ne : U 12 ≠ 0 := by
    intro h12
    have h0 : U 0 = 0 := by rw [h12] at eq4; linear_combination eq4
    have h1 : U 1 = 0 := by rw [h12] at eq8; linear_combination eq8
    have h3 : U 3 = 0 := by rw [h12] at eq13; linear_combination eq13
    have h4 : U 4 = 0 := by rw [h12] at eq15; linear_combination eq15
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hc1 : c 1 = 0 := (mul_eq_zero.mp eq3).resolve_left hU12_ne
  have ha5 : a 5 = 0 := (mul_eq_zero.mp eq7).resolve_left hU12_ne
  have ha1 : a 1 = 0 := (mul_eq_zero.mp eq14).resolve_left hU12_ne
  -- Explicit 4-term left kernel vector `(2: -a 2, 3: a 2, 12: -1, 13: 1)` of Face 3 contradicts `hsurj3`!
  obtain ⟨η, hη⟩ := hsurj3 (Pi.single (v4Low 13) 1)
  have hT3 : tauMat (fun _ ↦ cagVec c a g) 3 *ᵥ restrictV5 η = Pi.single 13 1 := by
    funext r; rw [← hG η 3, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
    by_cases hrr : r = 13
    · subst hrr; simp
    · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
  let v : Fin 15 → K := fun r ↦
    if r = 2 then -a 2 else if r = 3 then a 2 else if r = 12 then -1 else if r = 13 then 1 else 0
  have hv_ker (col : Fin 26) : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 3 r col = 0 := by
    have hvsum : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 3 r col =
        -(a 2 * tauMat (fun _ ↦ cagVec c a g) 3 2 col) +
        a 2 * tauMat (fun _ ↦ cagVec c a g) 3 3 col -
        tauMat (fun _ ↦ cagVec c a g) 3 12 col +
        tauMat (fun _ ↦ cagVec c a g) 3 13 col := by
      simp [Fin.sum_univ_succ, v]; ring
    rw [hvsum]
    simp only [tauMat_const_eq_codeO1]
    have hzero_code : ∀ code : Option (Option (Fin 15)),
        code ∈ ([none, some (some 2), some (some 6), some (some 10),
          some (some 11), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) →
        evalCodeO1 (cagVec c a g) code = 0 := by
      intro code hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [evalCodeO1, cagVec, hc1, ha1, ha5, hg0, hg2, hg3]
    have hcol_codes : ∀ col' : Fin 26,
        (tauEntryCodeO1 3 2 col' = none ∧ tauEntryCodeO1 3 3 col' = none ∧
          tauEntryCodeO1 3 12 col' = tauEntryCodeO1 3 13 col') ∨
        (tauEntryCodeO1 3 2 col' = some none ∧ tauEntryCodeO1 3 3 col' = none ∧
          tauEntryCodeO1 3 12 col' = none ∧ tauEntryCodeO1 3 13 col' = some (some 7)) ∨
        (tauEntryCodeO1 3 2 col' = none ∧ tauEntryCodeO1 3 3 col' = some none ∧
          tauEntryCodeO1 3 12 col' = some (some 7) ∧ tauEntryCodeO1 3 13 col' = none) ∨
        (tauEntryCodeO1 3 2 col' = none ∧ tauEntryCodeO1 3 3 col' = none ∧
          tauEntryCodeO1 3 12 col' ∈ ([none, some (some 2), some (some 6), some (some 10),
            some (some 11), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) ∧
          tauEntryCodeO1 3 13 col' ∈ ([none, some (some 2), some (some 6), some (some 10),
            some (some 11), some (some 13), some (some 14)] : List (Option (Option (Fin 15))))) := by
      decide
    rcases hcol_codes col with ⟨h2, h3, h1213⟩ | ⟨h2, h3, h12, h13⟩ | ⟨h2, h3, h12, h13⟩ | ⟨h2, h3, h12, h13⟩
    · rw [h2, h3, h1213]; simp [evalCodeO1]
    · rw [h2, h3, h12, h13]; simp [evalCodeO1, cagVec]
    · rw [h2, h3, h12, h13]; simp [evalCodeO1, cagVec]
    · rw [h2, h3, hzero_code _ h12, hzero_code _ h13]; simp [evalCodeO1]
  have h1 : (1 : K) = ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 3 *ᵥ restrictV5 η) r := by
    simp [hT3, Pi.single_apply, v]
  have h0 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 3 *ᵥ restrictV5 η) r = 0 := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    have h2 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 3 r col * restrictV5 η col) =
        (∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 3 r col) * restrictV5 η col := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h2, hv_ker col, zero_mul]
  exact one_ne_zero (h1.trans h0)

/-! ### Section 5: `S = {1, 4}` Both Surjective ⇒ `False` (`U_same = {11}`) -/

theorem false_of_surj_1_4_one1 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj1 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 1 v = w v)
    (hsurj4 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 4 v = w v) :
    False := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S14 : Finset (Fin 5) := {1, 4}
  let U11 : Finset (Fin 15) := {11}
  have hSURJ : ∀ i ∈ S14, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exfalso; revert hi; decide
    · exact hsurj1
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exact hsurj4
  have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ U11, w (v4Low r) = 0) → w ∈ kerImgClosure S14 Q (layB x₀ x₁ x₂ x₃) := by
    intro hcov
    refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S14 hSURJ ⟨{v4Low 11}, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_singleton] at hu; subst hu; exact v4Low_ne_top 11
    · simp only [Finset.mem_singleton]; intro heq
      have : (0 : Fin 15) = 11 := v4Low_injective heq
      omega
    · intro u hu i hi j hj
      simp only [Finset.mem_singleton] at hu; subst hu
      revert i hi j hj; decide
    · intro w hw_top hw_U
      exact hcov w hw_top fun r hr ↦ by
        simp only [U11, Finset.mem_singleton] at hr; subst hr
        exact hw_U (v4Low 11) (Finset.mem_singleton_self _)
  have hsame_row : ∀ r ∈ U11, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 4 r col = tauMat (fun _ ↦ cagVec c a g) 1 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U11, ∀ col' : Fin 26,
        tauEntryCodeO1 4 r' col' = tauEntryCodeO1 1 r' col' := by decide
    rw [tauMat_const_eq_codeO1, tauMat_const_eq_codeO1, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_o1 hG (by decide : (1 : Fin 5) ∈ S14)
      (by decide : (4 : Fin 5) ∈ S14) hsurj1 hsurj4 U11 hsame_row hnot_sub
  let m11' : K := M 11 + (lam - 1) * U 11
  have unpack (col : Fin 26) (s4 s1 : List (Fin 15 × Option (Fin 15)))
      (c11 : Option (Option (Fin 15)))
      (h4 : colSpecO1 4 col = s4) (h1 : colSpecO1 1 col = s1)
      (h11 : tauEntryCodeO1 1 11 col = c11) :
      evalColO1 U (cagVec c a g) s4 =
        lam * evalColO1 U (cagVec c a g) s1 + M 11 * evalCodeO1 (cagVec c a g) c11 := by
    have h := hrel col
    simp only [U11, Finset.sum_singleton] at h
    rw [sum_col_eq_evalColO1 U (cagVec c a g) 4 col s4 h4,
      sum_col_eq_evalColO1 U (cagVec c a g) 1 col s1 h1,
      tauMat_const_eq_codeO1, h11] at h
    exact h
  have hU10 : U 10 = 0 := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack 17 [(13, some 14)] [(9, none), (12, some 14), (14, some 13)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg2, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 18 [(10, none), (13, some 13), (14, some 13)] [(8, none), (12, some 13), (13, some 13)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg2, hU10, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU14 : U 14 = 0 := by
    have h := unpack 19 [(12, some 14)] [(14, some 12)] none (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg1
  have hU13 : U 13 = 0 := by
    have h := unpack 20 [(9, none), (12, some 13), (14, some 12)] [(13, some 12)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg2, hU9, hU14, zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg1
  have hU7 : U 7 = 0 := by
    have h := unpack 22 [(11, some 14)] [(7, none), (11, some 14), (14, some 11)] (some (some 14))
      (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack 23 [(7, none), (11, some 13), (14, some 11)] [(6, none), (11, some 13), (13, some 11)]
      (some (some 13)) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, hg2, hU7, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] (some (some 11))
      (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, mul_zero, add_zero] at h; exact h
  have hm11 : m11' = 0 := by
    have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(5, none), (11, some 12), (12, some 11)]
      (some (some 12)) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hg0, hU6, hU5, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp (by dsimp only [m11']; linear_combination -h : m11' * g 1 = 0)).resolve_right hg1
  -- Extract the `(c, a)` equations to prove `U 12 ≠ 0` and `c 1 = a 5 = a 2 = a 1 = 0`:
  have eq3 : U 12 * c 1 = 0 := by
    have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)]
      (some (some 2)) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, hU14, zero_mul, add_zero] at h
    have h' : U 12 * c 1 = m11' * c 1 := by dsimp only [m11']; linear_combination h
    rw [hm11, zero_mul] at h'; exact h'
  have eq5 : U 0 + U 12 * c 3 = lam * (U 12 * c 3) := by
    have h := unpack 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)]
      [(11, some 4), (12, some 4), (13, some 4)] (some (some 4)) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, hU14, zero_mul, add_zero] at h
    have h' : U 0 + U 12 * c 3 = lam * (U 12 * c 3) + m11' * c 3 := by dsimp only [m11']; linear_combination h
    rw [hm11, zero_mul, add_zero] at h'; exact h'
  have eq7 : U 12 * a 5 = 0 := by
    have h := unpack 7 [(12, some 10), (14, some 9)] [(13, some 9), (14, some 9)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, hU14, zero_mul, mul_zero, add_zero] at h
    linear_combination h
  have eq9 : U 1 + U 12 * a 3 = lam * (U 12 * a 3) := by
    have h := unpack 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)] [(12, some 8), (13, some 8)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, hU14, zero_mul, mul_zero, add_zero] at h
    linear_combination h
  have hU2 : U 2 = 0 := by
    have h := unpack 10 [(11, some 10), (14, some 7)] [(2, none), (11, some 10), (13, some 7), (14, some 7)]
      (some (some 10)) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, hU14, zero_mul, add_zero] at h
    have h' : lam * U 2 + m11' * a 5 = 0 := by dsimp only [m11']; linear_combination -h
    rw [hm11, zero_mul, add_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left hlam0
  have eq11 : lam * (U 3 + U 12 * a 2) = 0 := by
    have h := unpack 11 [(11, some 9), (13, some 7)] [(3, none), (11, some 9), (12, some 7), (14, some 6)]
      (some (some 9)) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, hU14, zero_mul, add_zero] at h
    have h' : lam * (U 3 + U 12 * a 2) + m11' * a 4 = 0 := by dsimp only [m11']; linear_combination -h
    rw [hm11, zero_mul, add_zero] at h'; exact h'
  have eq13 : U 12 * a 2 = 0 := by
    have h := unpack 13 [(11, some 7), (12, some 7)] [(11, some 7), (14, some 5)]
      (some (some 7)) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU14, zero_mul, add_zero] at h
    have h' : U 12 * a 2 = m11' * a 2 := by dsimp only [m11']; linear_combination h
    rw [hm11, zero_mul] at h'; exact h'
  have eq14 : U 3 + U 12 * a 1 = 0 := by
    have h := unpack 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)] [(11, some 6), (13, some 5)]
      (some (some 6)) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, hU14, zero_mul, add_zero] at h
    have h' : U 3 + U 12 * a 1 = m11' * a 1 := by dsimp only [m11']; linear_combination h
    rw [hm11, zero_mul] at h'; exact h'
  have eq15 : U 4 + U 12 * a 0 = lam * (U 12 * a 0) := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)]
      (some (some 5)) (by decide) (by decide) (by decide)
    simp only [evalColO1, evalCodeO1, cagVec, hU13, zero_mul, add_zero] at h
    have h' : U 4 + U 12 * a 0 = lam * (U 12 * a 0) + m11' * a 0 := by dsimp only [m11']; linear_combination h
    rw [hm11, zero_mul, add_zero] at h'; exact h'
  have hU3 : U 3 = 0 := by
    rw [eq13, add_zero] at eq11
    exact (mul_eq_zero.mp eq11).resolve_left hlam0
  have hU12_ne : U 12 ≠ 0 := by
    intro h12
    have h0 : U 0 = 0 := by rw [h12] at eq5; linear_combination eq5
    have h1 : U 1 = 0 := by rw [h12] at eq9; linear_combination eq9
    have h4 : U 4 = 0 := by rw [h12] at eq15; linear_combination eq15
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hc1 : c 1 = 0 := (mul_eq_zero.mp eq3).resolve_left hU12_ne
  have ha5 : a 5 = 0 := (mul_eq_zero.mp eq7).resolve_left hU12_ne
  have ha2 : a 2 = 0 := (mul_eq_zero.mp eq13).resolve_left hU12_ne
  have ha1 : a 1 = 0 := (mul_eq_zero.mp (by rw [hU3, zero_add] at eq14; exact eq14)).resolve_left hU12_ne
  -- Rows 12 and 13 of Face 4 are IDENTICAL on all 26 columns, contradicting `hsurj4`!
  have hzero_code : ∀ code : Option (Option (Fin 15)),
      code ∈ ([none, some (some 2), some (some 6), some (some 7), some (some 10),
        some (some 11), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) →
      evalCodeO1 (cagVec c a g) code = 0 := by
    intro code hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [evalCodeO1, cagVec, hc1, ha1, ha2, ha5, hg0, hg2, hg3]
  have hrow_eq (col : Fin 26) :
      tauMat (fun _ ↦ cagVec c a g) 4 12 col = tauMat (fun _ ↦ cagVec c a g) 4 13 col := by
    simp only [tauMat_const_eq_codeO1]
    have hcodes : ∀ col' : Fin 26,
        tauEntryCodeO1 4 12 col' = tauEntryCodeO1 4 13 col' ∨
        (tauEntryCodeO1 4 12 col' ∈ ([none, some (some 2), some (some 6), some (some 7),
            some (some 10), some (some 11), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) ∧
         tauEntryCodeO1 4 13 col' ∈ ([none, some (some 2), some (some 6), some (some 7),
            some (some 10), some (some 11), some (some 13), some (some 14)] : List (Option (Option (Fin 15))))) := by
      decide
    rcases hcodes col with heq | ⟨h12, h13⟩
    · rw [heq]
    · rw [hzero_code _ h12, hzero_code _ h13]
  obtain ⟨η, hη⟩ := hsurj4 (Pi.single (v4Low 13) 1)
  have hT4 : tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η = Pi.single 13 1 := by
    funext r; rw [← hG η 4, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
    by_cases hrr : r = 13
    · subst hrr; simp
    · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
  have h12 : (tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η) 12 = 0 := by rw [hT4]; simp
  have h13 : (tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η) 13 = 1 := by rw [hT4]; simp
  have heq : (tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η) 12 =
      (tauMat (fun _ ↦ cagVec c a g) 4 *ᵥ restrictV5 η) 13 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun col _ ↦ by rw [hrow_eq col]
  rw [h12, h13] at heq
  exact zero_ne_one heq

/-! ### Section 6: Master Theorem for `{1}` (All 50 Families, 702 Supports, 1,404 Orbit) -/

/-- **Master Theorem for `{1}` (`|W₃| = 1`, zero `g`-degeneracy locus!):**
On `{1}` (`g 0 = 0, g 1 ≠ 0, g 2 = 0, g 3 = 0`), `S2ZClosureBlockedPerturbed Q` forbids EVERY
one of the three face pairs `{0, 2}`, `{1, 3}`, `{1, 4}` from being simultaneously surjective —
discharging ALL 702 generic non-survivor supports of `{1}` (1,404 in the `revDirPoly` orbit
`{1} ∪ {2}`), with ZERO exceptional points in `g 1 ≠ 0`! -/
theorem one1_pairs_nonSurj_of_s2ZClosureBlockedPerturbed [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p))) :
    (∀ cols₀ cols₂ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det = 0 ∨
      (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det = 0) ∧
    (∀ cols₁ cols₃ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det = 0 ∨
      (surjBlock4 (fun _ ↦ cagVec c a g) 3 cols₃).det = 0) ∧
    (∀ cols₁ cols₄ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det = 0 ∨
      (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det = 0) := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  refine ⟨fun cols₀ cols₂ ↦ ?_, fun cols₁ cols₃ ↦ ?_, fun cols₁ cols₄ ↦ ?_⟩
  · by_contra h; push Not at h
    exact false_of_surj_0_2_one1 hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG cols₀ h.1) (surj_of_surjBlock4_det_ne_zero hG cols₂ h.2)
  · by_contra h; push Not at h
    exact false_of_surj_1_3_one1 hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG cols₁ h.1) (surj_of_surjBlock4_det_ne_zero hG cols₃ h.2)
  · by_contra h; push Not at h
    exact false_of_surj_1_4_one1 hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG cols₁ h.1) (surj_of_surjBlock4_det_ne_zero hG cols₄ h.2)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
