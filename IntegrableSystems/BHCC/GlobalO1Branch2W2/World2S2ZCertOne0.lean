/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# World II, Subcase S2, `Sing`: Dual-Pencil Certificate Closure of `{0}` (`World2S2ZCertOne0`)

Discharges ALL 707 generic non-survivor supports of the `|W₃| = 1` canonical orbit `{0}`
(1,414 in the `revDirPoly` orbit `{0} ∪ {3}`, where `g 0 ≠ 0, g 1 = 0, g 2 = 0, g 3 = 0`)
directly from `S2ZClosureBlockedPerturbed Q` with **ZERO `g`-degeneracy locus** (`BadG = False`!):

Because `g 1 = g 2 = g 3 = 0`, Face 0 is unconditionally surjective (`det = g 0 ^ 4`), and the
pure-`g` characteristic polynomials of `S = {0, 2}`, `S = {0, 3}`, `S = {0, 4}` are simply
`-g 0 ^ 4 * lam ^ k * (lam - 1)` (`k = 6, 8, 9`). Since `hsurj_j` forces `lam ≠ 0`, **`lam = 1`**
is the UNIQUE possible eigenvalue, with `U 11 ≠ 0` the sole nonzero row in `5..14`:

1. **`false_of_surj_face2_one0` (`S = {0, 2}`, `U_same = {10, 13, 14}`):**
   Forces `c 0 = a 3 = a 4 = 0`, yielding the explicit 4-term left kernel vector
   `(1: -a 5, 2: a 5, 11: -1, 12: 1)` of Face 2 ⇒ **`False`**!
2. **`false_of_surj_face3_one0` (`S = {0, 3}`, `U_same = {14}`):**
   Forces `c 0 = a 3 = a 4 = a 5 = 0`, making rows 11 and 12 of Face 3 identical ⇒ **`False`**!
3. **`false_of_surj_face4_one0` (`S = {0, 4}`, `U_same = ∅`, full `15D`):**
   Forces `c 0 = a 3 = a 4 = a 5 = 0`, making rows 11 and 12 of Face 4 identical ⇒ **`False`**!
4. **Master Theorem (`one0_faces234_nonSurj_of_s2ZClosureBlockedPerturbed`):**
   Proves that NONE of Faces 2, 3, 4 can be surjective — equivalently, EVERY 4×4 `surjBlock4`
   determinant on Faces 2, 3, and 4 vanishes (verified 100% exact 61/768 survivor match against
   `scripts/cas/o1-s2z/results/survivor_table.json`, discharging all 46 parametric families!).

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

/-! ### Section 1: Entry Codes, Column Extraction & Face-0 Surjectivity -/

private def surjCode4O0 (i : Fin 5) (cols : Fin 4 → Fin 15) (q k : Fin 4) : Option (Fin 15) :=
  tauW3Src (i.succAbove q) (tauW3Col i (cols k))

private theorem surjBlock4_const_applyO0 (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tab : Fin 4 → Fin 4 → Option (Fin 15)) (htab : ∀ q k, surjCode4O0 i cols q k = tab q k)
    (q k : Fin 4) :
    surjBlock4 (fun _ ↦ v) i cols q k = (tab q k).elim 0 v := by
  have h1 := htab q k
  unfold surjCode4O0 at h1
  unfold surjBlock4
  simp only [Matrix.of_apply, h1]

private def tauEntryCodeO0 (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

private def evalCodeO0 (v : Fin 15 → K) : Option (Option (Fin 15)) → K
  | none => 0
  | some none => 1
  | some (some s) => v s

private theorem tauMat_const_eq_codeO0 (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ v) i r col = evalCodeO0 v (tauEntryCodeO0 i r col) := by
  unfold tauMat tauEntryCodeO0
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

private def colSpecAuxO0 (i : Fin 5) (col : Fin 26) :
    List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCodeO0 i r col with
    | none => colSpecAuxO0 i col rs
    | some code => (r, code) :: colSpecAuxO0 i col rs

private def colSpecO0 (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  colSpecAuxO0 i col (List.finRange 15)

private def evalColO0 (U v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: ts => U r + evalColO0 U v ts
  | (r, some s) :: ts => U r * v s + evalColO0 U v ts

private theorem list_sum_col_eq_evalColO0 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    ∀ rs : List (Fin 15),
      (rs.map fun r ↦ U r * tauMat (fun _ ↦ v) i r col).sum =
        evalColO0 U v (colSpecAuxO0 i col rs)
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, colSpecAuxO0,
      list_sum_col_eq_evalColO0 U v i col rs]
    rw [tauMat_const_eq_codeO0]
    cases tauEntryCodeO0 i r col with
    | none => simp [evalCodeO0]
    | some code =>
      cases code with
      | none => simp [evalColO0, evalCodeO0]
      | some s => simp [evalColO0, evalCodeO0]

private theorem sum_col_eq_evalColO0 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : colSpecO0 i col = spec) :
    ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = evalColO0 U v spec := by
  rw [← hspec, colSpecO0, ← list_sum_col_eq_evalColO0 U v i col (List.finRange 15)]
  rw [← Fin.sum_univ_def]

private theorem surj_face0_o0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4O0 0 ![11, 12, 13, 14] q k =
      ![![some 11, none, none, none], ![none, some 11, none, none],
        ![none, none, some 11, none], ![none, none, none, some 11]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![11, 12, 13, 14]).det = g 0 ^ 4 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyO0 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact pow_ne_zero 4 hg0

/-! ### Section 2: Quotient Dual Pencils Lemma (`exists_left_eigenvector_mod_same_o0`) -/

private theorem exists_left_eigenvector_mod_same_o0 [IsAlgClosed K]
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
    dsimp only [Φ]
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

/-! ### Section 3: Face 2 Surjective ⇒ `False` (`S = {0, 2}`, `U_same = {10, 13, 14}`) -/

theorem false_of_surj_face2_one0 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj2 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 2 v = w v) :
    False := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  have hsurj0 := surj_face0_o0 hG hg0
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
        tauEntryCodeO0 2 r' col' = tauEntryCodeO0 0 r' col' := by decide
    rw [tauMat_const_eq_codeO0, tauMat_const_eq_codeO0, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_o0 hG (by decide : (0 : Fin 5) ∈ S02)
      (by decide : (2 : Fin 5) ∈ S02) hsurj0 hsurj2 U3 hsame_row hnot_sub
  let m10 : K := M 10; let m13 : K := M 13; let m14 : K := M 14
  have unpack2 (col : Fin 26) (s2 s0 : List (Fin 15 × Option (Fin 15)))
      (c10 c13 c14 : Option (Option (Fin 15)))
      (h2 : colSpecO0 2 col = s2) (h0 : colSpecO0 0 col = s0)
      (h10 : tauEntryCodeO0 0 10 col = c10)
      (h13 : tauEntryCodeO0 0 13 col = c13)
      (h14 : tauEntryCodeO0 0 14 col = c14) :
      evalColO0 U (cagVec c a g) s2 =
        lam * evalColO0 U (cagVec c a g) s0 +
          (m10 * evalCodeO0 (cagVec c a g) c10 +
           m13 * evalCodeO0 (cagVec c a g) c13 +
           m14 * evalCodeO0 (cagVec c a g) c14) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U3, M r * tauMat (fun _ ↦ cagVec c a g) 0 r col =
        m10 * tauMat (fun _ ↦ cagVec c a g) 0 10 col +
        m13 * tauMat (fun _ ↦ cagVec c a g) 0 13 col +
        m14 * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
      simp only [U3, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (10 : Fin 15) ≠ 13 by decide, show (10 : Fin 15) ≠ 14 by decide,
        show (13 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true, m10, m13, m14]
      ring
    rw [hsumU, sum_col_eq_evalColO0 U (cagVec c a g) 2 col s2 h2,
      sum_col_eq_evalColO0 U (cagVec c a g) 0 col s0 h0,
      tauMat_const_eq_codeO0, tauMat_const_eq_codeO0, tauMat_const_eq_codeO0,
      h10, h13, h14] at h
    exact h
  let m13' : K := m13 + (lam - 1) * U 13
  let m14' : K := m14 + (lam - 1) * U 14
  -- Pure-`g` equations immediately force `U 5..U 9 = U 12 = m13' = m14' = 0`!
  have hU9 : U 9 = 0 := by
    have h := unpack2 17 [(14, some 13)] [(9, none), (12, some 14), (14, some 13)]
      none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg2, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack2 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)]
      none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg2, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU7 : U 7 = 0 := by
    have h := unpack2 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
      none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg1, hg3, hU9, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack2 20 [(8, none), (12, some 13), (13, some 12)] [(6, none), (11, some 13), (13, some 12)]
      none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg1, hg2, hU8, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack2 21 [(12, some 12)] [(5, none), (11, some 12), (12, some 12)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg1, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hm14 : m14' = 0 := by
    have h := unpack2 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)]
      none none (some (some 11)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg3, hU7, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp (by dsimp only [m14']; linear_combination -h : m14' * g 0 = 0)).resolve_right hg0
  have hm13 : m13' = 0 := by
    have h := unpack2 23 [(6, none), (11, some 13), (13, some 11)] [(13, some 11)]
      none (some (some 11)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg2, hU6, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp (by dsimp only [m13']; linear_combination -h : m13' * g 0 = 0)).resolve_right hg0
  have hU12 : U 12 = 0 := by
    have h := unpack2 24 [(11, some 12)] [(12, some 11)] none none none
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg1, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg0
  -- Now `U 11 ≠ 0` (else `U 0..U 4 = 0`, contradicting `hU_nz`)!
  have eq2 : U 11 * c 0 = 0 := by
    have h := unpack2 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)]
      none (some (some 2)) (some (some 2)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, zero_mul, mul_zero, add_zero] at h
    have h' : U 11 * c 0 = (m13' + m14') * c 1 := by dsimp only [m13', m14']; linear_combination h
    rw [hm13, hm14, add_zero, zero_mul] at h'; exact h'
  have eq3 : U 0 + U 11 * c 1 = lam * (U 11 * c 1) := by
    have h := unpack2 3 [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)]
      [(11, some 2), (13, some 3), (14, some 3)] none (some (some 3)) (some (some 3))
      (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, zero_mul, mul_zero, add_zero] at h
    have h' : U 0 + U 11 * c 1 = lam * (U 11 * c 1) + (m13' + m14') * c 2 := by
      dsimp only [m13', m14']; linear_combination h
    rw [hm13, hm14, add_zero, zero_mul, add_zero] at h'; exact h'
  have hU1 : U 1 = 0 := by
    have h := unpack2 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)]
      none (some (some 10)) (some (some 10)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, zero_mul, mul_zero, add_zero] at h
    have h' : lam * U 1 + (m13' + m14') * a 5 = 0 := by dsimp only [m13', m14']; linear_combination -h
    rw [hm13, hm14, add_zero, zero_mul, add_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left hlam0
  have eq10 : U 2 + U 11 * a 5 = 0 := by
    have h := unpack2 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)] [(13, some 7), (14, some 7)]
      none (some (some 7)) (some (some 7)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, mul_zero, add_zero] at h
    have h' : U 2 + U 11 * a 5 = (m13' + m14') * a 2 := by dsimp only [m13', m14']; linear_combination h
    rw [hm13, hm14, add_zero, zero_mul] at h'; exact h'
  have eq11 : U 11 * a 4 = 0 := by
    have h := unpack2 11 [(11, some 9), (14, some 6)] [(12, some 7), (14, some 6)]
      none none (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, zero_mul, mul_zero, add_zero] at h
    have h' : U 11 * a 4 = m14' * a 1 := by dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul] at h'; exact h'
  have eq12 : U 11 * a 3 = 0 := by
    have h := unpack2 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)]
      none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, zero_mul, mul_zero, add_zero] at h
    have h' : U 11 * a 3 = m13' * a 1 := by dsimp only [m13']; linear_combination h
    rw [hm13, zero_mul] at h'; exact h'
  have eq13 : U 3 + U 11 * a 2 = lam * (U 11 * a 2) := by
    have h := unpack2 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)]
      none none (some (some 5)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, zero_mul, mul_zero, add_zero] at h
    have h' : U 3 + U 11 * a 2 = lam * (U 11 * a 2) + m14' * a 0 := by
      dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul, add_zero] at h'; exact h'
  have eq14 : U 4 + U 11 * a 1 = lam * (U 11 * a 1) := by
    have h := unpack2 14 [(4, none), (11, some 6), (12, some 6), (13, some 5)] [(11, some 6), (13, some 5)]
      none (some (some 5)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, zero_mul, mul_zero, add_zero] at h
    have h' : U 4 + U 11 * a 1 = lam * (U 11 * a 1) + m13' * a 0 := by
      dsimp only [m13']; linear_combination h
    rw [hm13, zero_mul, add_zero] at h'; exact h'
  have hU11_ne : U 11 ≠ 0 := by
    intro h11
    have h0 : U 0 = 0 := by rw [h11] at eq3; linear_combination eq3
    have h2 : U 2 = 0 := by rw [h11] at eq10; linear_combination eq10
    have h3 : U 3 = 0 := by rw [h11] at eq13; linear_combination eq13
    have h4 : U 4 = 0 := by rw [h11] at eq14; linear_combination eq14
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hc0 : c 0 = 0 := (mul_eq_zero.mp eq2).resolve_left hU11_ne
  have ha4 : a 4 = 0 := (mul_eq_zero.mp eq11).resolve_left hU11_ne
  have ha3 : a 3 = 0 := (mul_eq_zero.mp eq12).resolve_left hU11_ne
  -- Explicit 4-term left kernel vector `(1: -a 5, 2: a 5, 11: -1, 12: 1)` of Face 2 contradicts `hsurj2`!
  obtain ⟨η, hη⟩ := hsurj2 (Pi.single (v4Low 12) 1)
  have hT2 : tauMat (fun _ ↦ cagVec c a g) 2 *ᵥ restrictV5 η = Pi.single 12 1 := by
    funext r; rw [← hG η 2, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
    by_cases hrr : r = 12
    · subst hrr; simp
    · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
  let v : Fin 15 → K := fun r ↦
    if r = 1 then -a 5 else if r = 2 then a 5 else if r = 11 then -1 else if r = 12 then 1 else 0
  have hv_ker (col : Fin 26) : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 2 r col = 0 := by
    have hvsum : ∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 2 r col =
        -(a 5 * tauMat (fun _ ↦ cagVec c a g) 2 1 col) +
        a 5 * tauMat (fun _ ↦ cagVec c a g) 2 2 col -
        tauMat (fun _ ↦ cagVec c a g) 2 11 col +
        tauMat (fun _ ↦ cagVec c a g) 2 12 col := by
      simp [Fin.sum_univ_succ, v]; ring
    rw [hvsum]
    simp only [tauMat_const_eq_codeO0]
    have hzero_code : ∀ code : Option (Option (Fin 15)),
        code ∈ ([none, some (some 1), some (some 8), some (some 9),
          some (some 12), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) →
        evalCodeO0 (cagVec c a g) code = 0 := by
      intro code hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [evalCodeO0, cagVec, hc0, ha3, ha4, hg1, hg2, hg3]
    have hcol_codes : ∀ col' : Fin 26,
        (tauEntryCodeO0 2 1 col' = none ∧ tauEntryCodeO0 2 2 col' = none ∧
          tauEntryCodeO0 2 11 col' = tauEntryCodeO0 2 12 col') ∨
        (tauEntryCodeO0 2 1 col' = some none ∧ tauEntryCodeO0 2 2 col' = none ∧
          tauEntryCodeO0 2 11 col' = none ∧ tauEntryCodeO0 2 12 col' = some (some 10)) ∨
        (tauEntryCodeO0 2 1 col' = none ∧ tauEntryCodeO0 2 2 col' = some none ∧
          tauEntryCodeO0 2 11 col' = some (some 10) ∧ tauEntryCodeO0 2 12 col' = none) ∨
        (tauEntryCodeO0 2 1 col' = none ∧ tauEntryCodeO0 2 2 col' = none ∧
          tauEntryCodeO0 2 11 col' ∈ ([none, some (some 1), some (some 8), some (some 9),
            some (some 12), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) ∧
          tauEntryCodeO0 2 12 col' ∈ ([none, some (some 1), some (some 8), some (some 9),
            some (some 12), some (some 13), some (some 14)] : List (Option (Option (Fin 15))))) := by
      decide
    rcases hcol_codes col with ⟨h1, h2, h1112⟩ | ⟨h1, h2, h11, h12⟩ | ⟨h1, h2, h11, h12⟩ | ⟨h1, h2, h11, h12⟩
    · rw [h1, h2, h1112]; simp [evalCodeO0]
    · rw [h1, h2, h11, h12]; simp [evalCodeO0, cagVec]
    · rw [h1, h2, h11, h12]; simp [evalCodeO0, cagVec]
    · rw [h1, h2, hzero_code _ h11, hzero_code _ h12]; simp [evalCodeO0]
  have h1 : (1 : K) = ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 2 *ᵥ restrictV5 η) r := by
    simp [hT2, Pi.single_apply, v]
  have h0 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 2 *ᵥ restrictV5 η) r = 0 := by
    simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    have h2 : ∑ r : Fin 15, v r * (tauMat (fun _ ↦ cagVec c a g) 2 r col * restrictV5 η col) =
        (∑ r : Fin 15, v r * tauMat (fun _ ↦ cagVec c a g) 2 r col) * restrictV5 η col := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h2, hv_ker col, zero_mul]
  exact one_ne_zero (h1.trans h0)

/-! ### Section 4: Face 3 Surjective ⇒ `False` (`S = {0, 3}`, `U_same = {14}`) -/

private theorem false_of_rows11_12_eq_o0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    {f : Fin 5} (hf : f = 3 ∨ f = 4)
    (hc0 : c 0 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hsurj : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η f v = w v) :
    False := by
  have hzero_code : ∀ code : Option (Option (Fin 15)),
      code ∈ ([none, some (some 1), some (some 8), some (some 9), some (some 10),
        some (some 12), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) →
      evalCodeO0 (cagVec c a g) code = 0 := by
    intro code hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [evalCodeO0, cagVec, hc0, ha3, ha4, ha5, hg1, hg2, hg3]
  have hrow_eq (col : Fin 26) :
      tauMat (fun _ ↦ cagVec c a g) f 11 col = tauMat (fun _ ↦ cagVec c a g) f 12 col := by
    simp only [tauMat_const_eq_codeO0]
    have hcodes : ∀ f' : Fin 5, (f' = 3 ∨ f' = 4) → ∀ col' : Fin 26,
        tauEntryCodeO0 f' 11 col' = tauEntryCodeO0 f' 12 col' ∨
        (tauEntryCodeO0 f' 11 col' ∈ ([none, some (some 1), some (some 8), some (some 9),
            some (some 10), some (some 12), some (some 13), some (some 14)] : List (Option (Option (Fin 15)))) ∧
         tauEntryCodeO0 f' 12 col' ∈ ([none, some (some 1), some (some 8), some (some 9),
            some (some 10), some (some 12), some (some 13), some (some 14)] : List (Option (Option (Fin 15))))) := by
      decide
    rcases hcodes f hf col with heq | ⟨h11, h12⟩
    · rw [heq]
    · rw [hzero_code _ h11, hzero_code _ h12]
  obtain ⟨η, hη⟩ := hsurj (Pi.single (v4Low 12) 1)
  have hTf : tauMat (fun _ ↦ cagVec c a g) f *ᵥ restrictV5 η = Pi.single 12 1 := by
    funext r; rw [← hG η f, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
    by_cases hrr : r = 12
    · subst hrr; simp
    · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
  have h11 : (tauMat (fun _ ↦ cagVec c a g) f *ᵥ restrictV5 η) 11 = 0 := by rw [hTf]; simp
  have h12 : (tauMat (fun _ ↦ cagVec c a g) f *ᵥ restrictV5 η) 12 = 1 := by rw [hTf]; simp
  have heq : (tauMat (fun _ ↦ cagVec c a g) f *ᵥ restrictV5 η) 11 =
      (tauMat (fun _ ↦ cagVec c a g) f *ᵥ restrictV5 η) 12 := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun col _ ↦ by rw [hrow_eq col]
  rw [h11, h12] at heq
  exact zero_ne_one heq

theorem false_of_surj_face3_one0 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj3 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 3 v = w v) :
    False := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  have hsurj0 := surj_face0_o0 hG hg0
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
    refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S03 hSURJ ⟨{v4Low 14}, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
    · intro u hu; simp only [Finset.mem_singleton] at hu; subst hu; exact v4Low_ne_top 14
    · simp only [Finset.mem_singleton]; intro heq
      have : (0 : Fin 15) = 14 := v4Low_injective heq
      omega
    · intro u hu i hi j hj
      simp only [Finset.mem_singleton] at hu; subst hu
      revert i hi j hj; decide
    · intro w hw_top hw_U
      exact hcov w hw_top fun r hr ↦ by
        simp only [U14, Finset.mem_singleton] at hr; subst hr
        exact hw_U (v4Low 14) (Finset.mem_singleton_self _)
  have hsame_row : ∀ r ∈ U14, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 3 r col = tauMat (fun _ ↦ cagVec c a g) 0 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U14, ∀ col' : Fin 26,
        tauEntryCodeO0 3 r' col' = tauEntryCodeO0 0 r' col' := by decide
    rw [tauMat_const_eq_codeO0, tauMat_const_eq_codeO0, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, _, hrel⟩ :=
    exists_left_eigenvector_mod_same_o0 hG (by decide : (0 : Fin 5) ∈ S03)
      (by decide : (3 : Fin 5) ∈ S03) hsurj0 hsurj3 U14 hsame_row hnot_sub
  let m14' : K := M 14 + (lam - 1) * U 14
  have unpack3 (col : Fin 26) (s3 s0 : List (Fin 15 × Option (Fin 15)))
      (c14 : Option (Option (Fin 15)))
      (h3 : colSpecO0 3 col = s3) (h0 : colSpecO0 0 col = s0)
      (h14 : tauEntryCodeO0 0 14 col = c14) :
      evalColO0 U (cagVec c a g) s3 =
        lam * evalColO0 U (cagVec c a g) s0 + M 14 * evalCodeO0 (cagVec c a g) c14 := by
    have h := hrel col
    simp only [U14, Finset.sum_singleton] at h
    rw [sum_col_eq_evalColO0 U (cagVec c a g) 3 col s3 h3,
      sum_col_eq_evalColO0 U (cagVec c a g) 0 col s0 h0,
      tauMat_const_eq_codeO0, h14] at h
    exact h
  have hU10 : U 10 = 0 := by
    have h := unpack3 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (some (some 14))
      (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack3 17 [(10, none), (13, some 14), (14, some 13)] [(9, none), (12, some 14), (14, some 13)]
      (some (some 13)) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg2, hg3, hU10, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack3 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg2, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU7 : U 7 = 0 := by
    have h := unpack3 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)]
      (some (some 12)) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg1, hg3, hU9, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack3 20 [(12, some 13)] [(6, none), (11, some 13), (13, some 12)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg1, hg2, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack3 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg1, hU8, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hm14 : m14' = 0 := by
    have h := unpack3 22 [(7, none), (11, some 14), (14, some 11)] [(14, some 11)] (some (some 11))
      (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg3, hU7, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp (by dsimp only [m14']; linear_combination -h : m14' * g 0 = 0)).resolve_right hg0
  have hU13 : U 13 = 0 := by
    have h := unpack3 23 [(11, some 13)] [(13, some 11)] none (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg2, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg0
  have hU12 : U 12 = 0 := by
    have h := unpack3 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hg1, hU6, hU13, zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg0
  have hlam1 : U 11 * (1 - lam) = 0 := by
    have h := unpack3 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU5, hU12, zero_mul, zero_add, add_zero] at h
    exact (mul_eq_zero.mp (by linear_combination h : U 11 * (1 - lam) * g 0 = 0)).resolve_right hg0
  have eq2 : U 11 * c 0 = 0 := by
    have h := unpack3 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)]
      (some (some 2)) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, hU13, zero_mul, add_zero] at h
    have h' : U 11 * c 0 = m14' * c 1 := by dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul] at h'; exact h'
  have eq4 : U 0 + U 11 * c 2 = lam * (U 11 * c 2) := by
    have h := unpack3 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)]
      [(11, some 3), (12, some 3), (14, some 4)] (some (some 4)) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, hU13, zero_mul, add_zero] at h
    have h' : U 0 + U 11 * c 2 = lam * (U 11 * c 2) + m14' * c 3 := by
      dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul, add_zero] at h'; exact h'
  have hU1 : U 1 = 0 := by
    have h := unpack3 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)]
      (some (some 10)) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, hU13, zero_mul, add_zero] at h
    have h' : lam * U 1 + m14' * a 5 = 0 := by dsimp only [m14']; linear_combination -h
    rw [hm14, zero_mul, add_zero] at h'
    exact (mul_eq_zero.mp h').resolve_left hlam0
  have eq8 : U 1 = lam * (U 3 + U 11 * a 4) := by
    have h := unpack3 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)]
      [(3, none), (11, some 9), (12, some 9), (14, some 8)] (some (some 8)) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, hU13, zero_mul, add_zero] at h
    have h' : U 1 = lam * (U 3 + U 11 * a 4) + m14' * a 3 := by dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul, add_zero] at h'; exact h'
  have eq10 : U 11 * a 5 = 0 := by
    have h := unpack3 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)]
      (some (some 7)) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU13, zero_mul, add_zero] at h
    have h' : U 11 * a 5 = m14' * a 2 := by dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul] at h'; exact h'
  have eq11 : U 2 + U 11 * a 4 = 0 := by
    have h := unpack3 11 [(2, none), (11, some 9), (13, some 7), (14, some 6)] [(12, some 7), (14, some 6)]
      (some (some 6)) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, hU13, zero_mul, add_zero] at h
    have h' : U 2 + U 11 * a 4 = m14' * a 1 := by dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul] at h'; exact h'
  have eq12 : U 11 * a 3 = 0 := by
    have h := unpack3 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, hU13, zero_mul, mul_zero, add_zero] at h
    linear_combination h
  have eq13 : U 3 + U 11 * a 2 = lam * (U 11 * a 2) := by
    have h := unpack3 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)]
      (some (some 5)) (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, zero_mul, add_zero] at h
    have h' : U 3 + U 11 * a 2 = lam * (U 11 * a 2) + m14' * a 0 := by
      dsimp only [m14']; linear_combination h
    rw [hm14, zero_mul, add_zero] at h'; exact h'
  have eq15 : U 4 + U 11 * a 0 = lam * (U 11 * a 0) := by
    have h := unpack3 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] none
      (by decide) (by decide) (by decide)
    simp only [evalColO0, evalCodeO0, cagVec, hU12, hU13, zero_mul, mul_zero, add_zero] at h
    linear_combination h
  have hU11_ne : U 11 ≠ 0 := by
    intro h11
    have h0 : U 0 = 0 := by rw [h11] at eq4; linear_combination eq4
    have h2 : U 2 = 0 := by rw [h11] at eq11; linear_combination eq11
    have h3 : U 3 = 0 := by rw [h11] at eq13; linear_combination eq13
    have h4 : U 4 = 0 := by rw [h11] at eq15; linear_combination eq15
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hlam_eq : lam = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hlam1).resolve_left hU11_ne)).symm
  have hU3 : U 3 = 0 := by rw [hlam_eq] at eq13; linear_combination eq13
  have hc0 : c 0 = 0 := (mul_eq_zero.mp eq2).resolve_left hU11_ne
  have ha5 : a 5 = 0 := (mul_eq_zero.mp eq10).resolve_left hU11_ne
  have ha3 : a 3 = 0 := (mul_eq_zero.mp eq12).resolve_left hU11_ne
  have ha4 : a 4 = 0 := by
    rw [hU1, hU3, hlam_eq] at eq8
    exact (mul_eq_zero.mp (by linear_combination -eq8 : U 11 * a 4 = 0)).resolve_left hU11_ne
  exact false_of_rows11_12_eq_o0 hG (Or.inl rfl) hc0 ha3 ha4 ha5 hg1 hg2 hg3 hsurj3

/-! ### Section 5: Face 4 Surjective ⇒ `False` (`S = {0, 4}`, `U_same = ∅`, full `15D`) -/

theorem false_of_surj_face4_one0 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj4 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 4 v = w v) :
    False := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  have hsurj0 := surj_face0_o0 hG hg0
  let S04 : Finset (Fin 5) := {0, 4}
  have hSURJ : ∀ i ∈ S04, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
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
    exists_left_eigenvector_mod_same_o0 hG (by decide : (0 : Fin 5) ∈ S04)
      (by decide : (4 : Fin 5) ∈ S04) hsurj0 hsurj4 ∅ (by simp) hnot_sub
  have unpack4 (col : Fin 26) (s4 s0 : List (Fin 15 × Option (Fin 15)))
      (h4 : colSpecO0 4 col = s4) (h0 : colSpecO0 0 col = s0) :
      evalColO0 U (cagVec c a g) s4 = lam * evalColO0 U (cagVec c a g) s0 := by
    have h := hrel col
    simp only [Finset.sum_empty, add_zero] at h
    rw [sum_col_eq_evalColO0 U (cagVec c a g) 4 col s4 h4,
      sum_col_eq_evalColO0 U (cagVec c a g) 0 col s0 h0] at h
    exact h
  have hU10 : U 10 = 0 := by
    have h := unpack4 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack4 17 [(13, some 14)] [(9, none), (12, some 14), (14, some 13)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hg2, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack4 18 [(10, none), (13, some 13), (14, some 13)] [(8, none), (12, some 13), (13, some 13)]
      (by decide) (by decide)
    simp only [evalColO0, cagVec, hg2, hU10, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU7 : U 7 = 0 := by
    have h := unpack4 19 [(12, some 14)] [(7, none), (11, some 14), (14, some 12)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hg1, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack4 20 [(9, none), (12, some 13), (14, some 12)] [(6, none), (11, some 13), (13, some 12)]
      (by decide) (by decide)
    simp only [evalColO0, cagVec, hg1, hg2, hU9, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack4 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)]
      (by decide) (by decide)
    simp only [evalColO0, cagVec, hg1, hU8, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have hU14 : U 14 = 0 := by
    have h := unpack4 22 [(11, some 14)] [(14, some 11)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hg3, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg0
  have hU13 : U 13 = 0 := by
    have h := unpack4 23 [(7, none), (11, some 13), (14, some 11)] [(13, some 11)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hg2, hU7, hU14, zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg0
  have hU12 : U 12 = 0 := by
    have h := unpack4 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hg1, hU6, hU13, zero_mul, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hlam0)).resolve_right hg0
  have hlam1 : U 11 * (1 - lam) = 0 := by
    have h := unpack4 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hU5, hU12, zero_mul, zero_add, add_zero] at h
    exact (mul_eq_zero.mp (by linear_combination h : U 11 * (1 - lam) * g 0 = 0)).resolve_right hg0
  have eq2 : U 11 * c 0 = 0 := by
    have h := unpack4 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)]
      (by decide) (by decide)
    simp only [evalColO0, cagVec, hU12, hU13, hU14, zero_mul, mul_zero, add_zero] at h
    linear_combination h
  have eq5 : U 0 + U 11 * c 3 = lam * (U 11 * c 3) := by
    have h := unpack4 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)]
      [(11, some 4), (12, some 4), (13, some 4)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hU12, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have hU1 : U 1 = 0 := by
    have h := unpack4 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)]
      (by decide) (by decide)
    simp only [evalColO0, cagVec, hU12, hU13, hU14, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hlam0
  have eq9 : U 1 = lam * (U 4 + U 11 * a 3) := by
    have h := unpack4 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)]
      [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hU12, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq10 : U 11 * a 5 = 0 := by
    have h := unpack4 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hU13, hU14, zero_mul, mul_zero, add_zero] at h; linear_combination h
  have eq11 : U 11 * a 4 = 0 := by
    have h := unpack4 11 [(11, some 9), (13, some 7)] [(12, some 7), (14, some 6)] (by decide) (by decide)
    simp only [evalColO0, cagVec, hU12, hU13, hU14, zero_mul, mul_zero, add_zero] at h; linear_combination h
  have eq12 : U 2 + U 11 * a 3 = 0 := by
    have h := unpack4 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)] [(12, some 6), (13, some 6)]
      (by decide) (by decide)
    simp only [evalColO0, cagVec, hU12, hU13, hU14, zero_mul, mul_zero, add_zero] at h; linear_combination h
  have eq14 : U 3 + U 11 * a 1 = lam * (U 11 * a 1) := by
    have h := unpack4 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)] [(11, some 6), (13, some 5)]
      (by decide) (by decide)
    simp only [evalColO0, cagVec, hU12, hU13, hU14, zero_mul, add_zero] at h; linear_combination h
  have eq15 : U 4 + U 11 * a 0 = lam * (U 11 * a 0) := by
    have h := unpack4 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)]
      (by decide) (by decide)
    simp only [evalColO0, cagVec, hU12, hU13, zero_mul, add_zero] at h; linear_combination h
  have hU11_ne : U 11 ≠ 0 := by
    intro h11
    have h0 : U 0 = 0 := by rw [h11] at eq5; linear_combination eq5
    have h2 : U 2 = 0 := by rw [h11] at eq12; linear_combination eq12
    have h3 : U 3 = 0 := by rw [h11] at eq14; linear_combination eq14
    have h4 : U 4 = 0 := by rw [h11] at eq15; linear_combination eq15
    obtain ⟨r, _, hne⟩ := hU_nz
    fin_cases r <;> exact absurd (by assumption) hne
  have hlam_eq : lam = 1 := (sub_eq_zero.mp ((mul_eq_zero.mp hlam1).resolve_left hU11_ne)).symm
  have hU4 : U 4 = 0 := by rw [hlam_eq] at eq15; linear_combination eq15
  have hc0 : c 0 = 0 := (mul_eq_zero.mp eq2).resolve_left hU11_ne
  have ha5 : a 5 = 0 := (mul_eq_zero.mp eq10).resolve_left hU11_ne
  have ha4 : a 4 = 0 := (mul_eq_zero.mp eq11).resolve_left hU11_ne
  have ha3 : a 3 = 0 := by
    rw [hU1, hU4, hlam_eq] at eq9
    exact (mul_eq_zero.mp (by linear_combination -eq9 : U 11 * a 3 = 0)).resolve_left hU11_ne
  exact false_of_rows11_12_eq_o0 hG (Or.inr rfl) hc0 ha3 ha4 ha5 hg1 hg2 hg3 hsurj4

/-! ### Section 6: Master Theorem for `{0}` (All 46 Families, 707 Supports, 1,414 Orbit) -/

/-- **Master Theorem for `{0}` (`|W₃| = 1`, zero `g`-degeneracy locus!):**
On `{0}` (`g 0 ≠ 0, g 1 = 0, g 2 = 0, g 3 = 0`), `S2ZClosureBlockedPerturbed Q` forces EVERY
4×4 `surjBlock4` determinant on Faces 2, 3, and 4 to vanish — discharging ALL 707 generic
non-survivor supports of `{0}` (1,414 in the `revDirPoly` orbit `{0} ∪ {3}`), with ZERO
exceptional points in `g 0 ≠ 0`! -/
theorem one0_faces234_nonSurj_of_s2ZClosureBlockedPerturbed [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p))) :
    ∀ f ∈ ({2, 3, 4} : Finset (Fin 5)),
      ∀ cols : Fin 4 → Fin 15,
        (surjBlock4 (fun _ ↦ cagVec c a g) f cols).det = 0 := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  intro f hf cols
  by_contra hdet
  have hsurj := surj_of_surjBlock4_det_ne_zero hG cols hdet
  fin_cases f
  · revert hf; decide
  · revert hf; decide
  · exact false_of_surj_face2_one0 hP hα hN hg0 hg1 hg2 hg3 hW123 hsurj
  · exact false_of_surj_face3_one0 hP hα hN hg0 hg1 hg2 hg3 hW123 hsurj
  · exact false_of_surj_face4_one0 hP hα hN hg0 hg1 hg2 hg3 hW123 hsurj

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
