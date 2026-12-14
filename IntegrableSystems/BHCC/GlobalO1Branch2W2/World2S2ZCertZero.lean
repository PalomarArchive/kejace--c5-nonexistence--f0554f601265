/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# World II, Subcase S2, `Sing`: Dual-Pencil Certificate Closure of `∅` (`World2S2ZCertZero`)

Discharges ALL 611 generic non-survivor supports of the `|W₃| = 0` canonical orbit `∅`
(where `g 0 = 0, g 1 = 0, g 2 = 0, g 3 = 0`) directly from `S2ZClosureBlockedPerturbed Q` with
**ZERO `g`-degeneracy locus** (`BadG = False`!):

Because `g = 0`, for every non-adjacent face pair `(i, j) ∈ {(0,2), (0,3), (0,4), (1,3), (1,4), (2,4)}`,
the `cols 16..25` equations immediately kill all of `U 5..U 10` (outside `U_same`), and eliminating
`U 0..U 4` from `cols 1..15` yields an explicit `10 × 4` homogeneous polynomial pencil
`zeroPencil{ij} c a lam X` admitting a solution `(lam ≠ 0, X ≠ 0)`:

- **6 non-adjacent pair theorems** (`zero_pencil_02`, `03`, `04`, `13`, `14`, `24`):
  discharge 607 of the 611 non-survivor supports of `zeroW3`.
- **2 triple-face extensions** (`zero_pencil_012` on `S = {0, 1, 2}` when `a 1 = 0`, adding
  `X 2 * a 0 + X 0 * a 3 = 0`; and `zero_pencil_234` on `S = {2, 3, 4}` when `a 4 = 0`, adding
  `X 1 * a 5 - lam * X 3 * a 3 = 0`): discharge the remaining 4 non-survivor supports
  (`[] [0,2,3]`, `[1,2] [0,3]`, `[] [2,3,5]`, `[1,2] [3,5]`) via one-step face push.
- **Master Theorem (`zero_pencils_of_s2ZClosureBlockedPerturbed`):**
  packages all 8 pencil obligations into a single theorem discharging all 611/611 generic
  non-survivor supports of `∅` (verified 100% exact 156/768 non-trivial survivor match against
  `scripts/cas/o1-s2z/results/survivor_table.json`).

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

private def tauEntryCodeZ0 (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

private def evalCodeZ0 (v : Fin 15 → K) : Option (Option (Fin 15)) → K
  | none => 0
  | some none => 1
  | some (some s) => v s

private theorem tauMat_const_eq_codeZ0 (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ v) i r col = evalCodeZ0 v (tauEntryCodeZ0 i r col) := by
  unfold tauMat tauEntryCodeZ0
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

private def colSpecAuxZ0 (i : Fin 5) (col : Fin 26) :
    List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCodeZ0 i r col with
    | none => colSpecAuxZ0 i col rs
    | some code => (r, code) :: colSpecAuxZ0 i col rs

private def colSpecZ0 (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  colSpecAuxZ0 i col (List.finRange 15)

private def evalColZ0 (U v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: ts => U r + evalColZ0 U v ts
  | (r, some s) :: ts => U r * v s + evalColZ0 U v ts

private theorem list_sum_col_eq_evalColZ0 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    ∀ rs : List (Fin 15),
      (rs.map fun r ↦ U r * tauMat (fun _ ↦ v) i r col).sum =
        evalColZ0 U v (colSpecAuxZ0 i col rs)
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, colSpecAuxZ0,
      list_sum_col_eq_evalColZ0 U v i col rs]
    rw [tauMat_const_eq_codeZ0]
    cases tauEntryCodeZ0 i r col with
    | none => simp [evalCodeZ0]
    | some code =>
      cases code with
      | none => simp [evalColZ0, evalCodeZ0]
      | some s => simp [evalColZ0, evalCodeZ0]

private theorem sum_col_eq_evalColZ0 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : colSpecZ0 i col = spec) :
    ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = evalColZ0 U v spec := by
  rw [← hspec, colSpecZ0, ← list_sum_col_eq_evalColZ0 U v i col (List.finRange 15)]
  rw [← Fin.sum_univ_def]

/-! ### Section 2: Quotient Dual Pencils Lemma with Multi-Face Push (`exists_left_eigenvector_mod_same_z0`) -/

private theorem exists_left_eigenvector_mod_same_z0 [IsAlgClosed K]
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
      (∀ col : Fin 26,
        ∑ r : Fin 15, U r * tauMat G j r col =
          lam * ∑ r : Fin 15, U r * tauMat G i r col + ∑ r ∈ U_same, M r * tauMat G i r col) ∧
      (∀ k ∈ S, ∃ W : Fin 15 → K, ∀ col : Fin 26,
        ∑ r : Fin 15, W r * tauMat G i r col = ∑ s : Fin 15, U s * tauMat G k s col) ∧
      (∀ k ∈ S, ∃ W : Fin 15 → K, ∀ col : Fin 26,
        ∑ r : Fin 15, W r * tauMat G j r col = ∑ s : Fin 15, U s * tauMat G k s col) := by
  classical
  set E := kerImgClosure S Q b
  have hlift {m k : Fin 5} (hm : m ∈ S) (hk : k ∈ S) {η : Vertex 5 → K}
      (hη : tauUp Q b η m ∈ E) : tauUp Q b η k ∈ E := by
    obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
    exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
      rw [kerImgStep]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk
        (Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm ⟨η, hn, rfl⟩))))⟩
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
  have hexB (m : Fin 5) (hsurj_m : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η m v = w v)
      (r₀ : Fin 15) : ∃ η : Vertex 5 → K, tauMat G m *ᵥ restrictV5 η = Pi.single r₀ 1 := by
    obtain ⟨η, hη⟩ := hsurj_m (Pi.single (v4Low r₀) 1)
    refine ⟨η, funext fun r ↦ ?_⟩
    rw [← hG η m, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
    by_cases hrr : r = r₀
    · subst hrr; simp
    · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
  choose ηBi hηBi using hexB i hsurj_i
  choose ηBj hηBj using hexB j hsurj_j
  have hM_inj {U₁ U₂ : Fin 15 → K}
      (heq : ∀ col : Fin 26, ∑ r : Fin 15, U₁ r * tauMat G i r col = ∑ r : Fin 15, U₂ r * tauMat G i r col) :
      U₁ = U₂ := by
    funext r₀
    have hsum (f : Fin 15 → K) : ∑ r : Fin 15, f r * (tauMat G i *ᵥ restrictV5 (ηBi r₀)) r = f r₀ := by
      simp [hηBi r₀, Pi.single_apply]
    have hL : ∑ r : Fin 15, U₁ r * (tauMat G i *ᵥ restrictV5 (ηBi r₀)) r =
        ∑ r : Fin 15, U₂ r * (tauMat G i *ᵥ restrictV5 (ηBi r₀)) r := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      have h1 (f : Fin 15 → K) : ∑ r : Fin 15, f r * (tauMat G i r col * restrictV5 (ηBi r₀) col) =
          (∑ r : Fin 15, f r * tauMat G i r col) * restrictV5 (ηBi r₀) col := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1 U₁, h1 U₂, heq col]
    rwa [hsum U₁, hsum U₂] at hL
  have hMj_zero {U₁ : Fin 15 → K}
      (hz : ∀ col : Fin 26, ∑ r : Fin 15, U₁ r * tauMat G j r col = 0) : U₁ = 0 := by
    funext r₀
    have h1 : U₁ r₀ = ∑ r : Fin 15, U₁ r * (tauMat G j *ᵥ restrictV5 (ηBj r₀)) r := by
      simp [hηBj r₀, Pi.single_apply]
    rw [h1]; simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    have h2 : ∑ r : Fin 15, U₁ r * (tauMat G j r col * restrictV5 (ηBj r₀) col) =
        (∑ r : Fin 15, U₁ r * tauMat G j r col) * restrictV5 (ηBj r₀) col := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h2, hz col, zero_mul]
  let pushFunGen (ηB : Fin 15 → Vertex 5 → K) (k : Fin 5) (U : Fin 15 → K) : Fin 15 → K :=
    fun r₀ ↦ ∑ s : Fin 15, U s * (tauMat G k *ᵥ restrictV5 (ηB r₀)) s
  have hpush_spec_gen {m k : Fin 5} (hm : m ∈ S) (hk : k ∈ S)
      (ηB : Fin 15 → Vertex 5 → K) (hηB : ∀ r₀, tauMat G m *ᵥ restrictV5 (ηB r₀) = Pi.single r₀ 1)
      {U : Fin 15 → K} (hU : U ∈ Vsub) (col : Fin 26) :
      ∑ r : Fin 15, pushFunGen ηB k U r * tauMat G m r col = ∑ s : Fin 15, U s * tauMat G k s col := by
    let x : Fin 26 → K := Pi.single col 1 - ∑ r : Fin 15, tauMat G m r col • restrictV5 (ηB r)
    have hTm : tauMat G m *ᵥ x = 0 := by
      funext s
      simp only [x, Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_sum, Matrix.mulVec_smul,
        Pi.sub_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul,
        mul_one, Matrix.col_apply, hηB, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sub_self]
    have hτm : tauUp Q b (embedV5 x) m ∈ E := by
      rw [← embedV4_restrictV4 (tauUp_top Q b _ m), hG, restrictV5_embedV5, hTm, embedV4_zero]
      exact E.zero_mem
    have hTk_mem : tauMat G k *ᵥ x ∈ E15 := by
      change embedV4 (tauMat G k *ᵥ x) ∈ E
      rw [← restrictV5_embedV5 x, ← hG, embedV4_restrictV4 (tauUp_top Q b _ k)]
      exact hlift hm hk hτm
    have h0 := hU (tauMat G k *ᵥ x) hTk_mem
    have hre : ∑ s : Fin 15, U s * (tauMat G k *ᵥ x) s =
        (∑ s : Fin 15, U s * tauMat G k s col) - ∑ r : Fin 15, pushFunGen ηB k U r * tauMat G m r col := by
      simp only [pushFunGen, x, Matrix.mulVec_sub, Matrix.mulVec_single, Matrix.mulVec_sum,
        Matrix.mulVec_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        op_smul_eq_mul, mul_one, Matrix.col_apply, mul_sub, Finset.sum_sub_distrib,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hre] at h0
    exact (sub_eq_zero.mp h0).symm
  let pushFun (U : Fin 15 → K) : Fin 15 → K := pushFunGen ηBi j U
  have hpush_mem {U : Fin 15 → K} (hU : U ∈ Vsub) : pushFun U ∈ Vsub := by
    intro w hw
    let x : Fin 26 → K := ∑ r : Fin 15, w r • restrictV5 (ηBi r)
    have hTi : tauMat G i *ᵥ x = w := by
      funext s
      simp only [x, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hηBi, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have hτi : tauUp Q b (embedV5 x) i ∈ E := by
      rw [← embedV4_restrictV4 (tauUp_top Q b _ i), hG, restrictV5_embedV5, hTi]; exact hw
    have hTj_mem : tauMat G j *ᵥ x ∈ E15 := by
      change embedV4 (tauMat G j *ᵥ x) ∈ E
      rw [← restrictV5_embedV5 x, ← hG, embedV4_restrictV4 (tauUp_top Q b _ j)]
      exact hlift hi hj hτi
    have h0 := hU (tauMat G j *ᵥ x) hTj_mem
    have hre : ∑ r : Fin 15, pushFun U r * w r = ∑ s : Fin 15, U s * (tauMat G j *ᵥ x) s := by
      simp only [pushFun, pushFunGen, x, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hre, h0]
  have hpush_spec {U : Fin 15 → K} (hU : U ∈ Vsub) (col : Fin 26) :
      ∑ r : Fin 15, pushFun U r * tauMat G i r col = ∑ s : Fin 15, U s * tauMat G j s col :=
    hpush_spec_gen hi hj ηBi hηBi hU col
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
  have hlam_ne : lam ≠ 0 := by
    intro h0
    have hUM : (fun r ↦ U.1 r - M r) = 0 := hMj_zero fun col ↦ by
      have hrel := hrel0 col
      rw [h0, zero_mul, zero_add] at hrel
      have hMsum : ∑ r : Fin 15, M r * tauMat G j r col = ∑ r ∈ U_same, M r * tauMat G i r col := by
        rw [← Finset.sum_subset (Finset.subset_univ U_same)]
        · exact Finset.sum_congr rfl fun r hr ↦ by rw [hsame_row r hr col]
        · intro r _ hr; rw [hM_supp r hr, zero_mul]
      simp only [sub_mul, Finset.sum_sub_distrib, hrel, hMsum, sub_self]
    obtain ⟨r, hr, hne⟩ := hU_nz
    have h1 : U.1 r - M r = 0 := congrFun hUM r
    rw [hM_supp r hr, sub_zero] at h1
    exact hne h1
  exact ⟨U.1, M, lam, hlam_ne, hU_nz, hM_supp, hrel0,
    fun k hk ↦ ⟨pushFunGen ηBi k U.1, hpush_spec_gen hi hk ηBi hηBi U.2⟩,
    fun k hk ↦ ⟨pushFunGen ηBj k U.1, hpush_spec_gen hj hk ηBj hηBj U.2⟩⟩

/-! ### Section 3: The Six Explicit `10 × 4` Polynomial Pencils -/

def zeroPencil02 (c : Fin 4 → K) (a : Fin 6 → K) (lam : K) (X : Fin 4 → K) : Prop :=
  ((-c 0*lam - c 1*lam ^ 2 + c 1*lam) * X 0 + (-c 0*lam + c 0 + c 1*lam) * X 1 + (-c 0 - c 2*lam) * X 2 + (-c 0 - c 2*lam) * X 3 = 0) ∧
  ((c 0) * X 0 + (-c 1*lam) * X 1 + (-c 1) * X 2 + (-c 1) * X 3 = 0) ∧
  ((-c 2*lam + c 2) * X 0 + (-c 2*lam + c 2) * X 1 + (-c 3) * X 3 = 0) ∧
  ((-c 3*lam + c 3) * X 0 + (-c 3*lam + c 3) * X 1 + (-c 3) * X 2 = 0) ∧
  ((-a 2*lam ^ 2 - a 4*lam - a 5) * X 2 + (-a 2*lam ^ 2 - a 4*lam - a 5) * X 3 = 0) ∧
  ((-a 2*lam ^ 2 + a 2*lam - a 4*lam) * X 0 + (a 2*lam - a 4*lam + a 4) * X 1 + (-a 0*lam - a 3) * X 3 = 0) ∧
  ((-a 1*lam ^ 2 + a 1*lam - a 3*lam) * X 0 + (a 1*lam - a 3*lam + a 3) * X 1 + (-a 0*lam - a 3) * X 2 = 0) ∧
  ((a 4) * X 0 + (-a 2*lam) * X 1 + (-a 1) * X 3 = 0) ∧
  ((a 3) * X 0 + (-a 1*lam) * X 1 + (-a 1) * X 2 = 0) ∧
  ((-a 0*lam + a 0) * X 0 + (-a 0*lam + a 0) * X 1 = 0)

def zeroPencil03 (c : Fin 4 → K) (a : Fin 6 → K) (lam : K) (X : Fin 4 → K) : Prop :=
  ((-c 0*lam - c 2*lam ^ 2 + c 2*lam) * X 0 + (-c 0*lam + c 0 - c 2*lam ^ 2 + c 2*lam) * X 1 + (-c 0*lam + c 0 + c 2*lam) * X 2 + (-c 0 - c 3*lam) * X 3 = 0) ∧
  ((c 0) * X 0 + (-c 1*lam) * X 1 + (-c 1*lam + c 1) * X 2 + (-c 1) * X 3 = 0) ∧
  ((-c 1*lam + c 1) * X 0 + (c 1) * X 1 + (-c 2*lam) * X 2 + (-c 2) * X 3 = 0) ∧
  ((-c 3*lam + c 3) * X 0 + (-c 3*lam + c 3) * X 1 + (-c 3*lam + c 3) * X 2 = 0) ∧
  ((a 4*lam - a 5*lam) * X 0 + (-a 2*lam ^ 2 + a 5) * X 1 + (a 2*lam - a 4*lam) * X 2 + (-a 1*lam - a 4) * X 3 = 0) ∧
  ((-a 2*lam ^ 3 + a 2*lam ^ 2 - a 4*lam ^ 2) * X 0 + (a 2*lam ^ 2 - a 4*lam ^ 2 + a 4*lam - a 5*lam) * X 1 + (a 4*lam - a 5*lam + a 5) * X 2 + (-a 0*lam ^ 2 - a 3*lam - a 5) * X 3 = 0) ∧
  ((-a 0*lam ^ 2 + a 0*lam - a 3*lam) * X 0 + (-a 0*lam ^ 2 + a 0*lam - a 3*lam + a 3) * X 1 + (a 0*lam - a 3*lam + a 3) * X 2 = 0) ∧
  ((a 5) * X 0 + (-a 2*lam) * X 2 + (-a 2) * X 3 = 0) ∧
  ((a 3) * X 0 + (-a 1*lam) * X 1 + (-a 1*lam + a 1) * X 2 = 0) ∧
  ((-a 1*lam + a 1) * X 0 + (a 1) * X 1 + (-a 0*lam) * X 2 = 0)

def zeroPencil04 (c : Fin 4 → K) (a : Fin 6 → K) (lam : K) (X : Fin 4 → K) : Prop :=
  ((-c 0*lam - c 3*lam ^ 2 + c 3*lam) * X 0 + (-c 0*lam + c 0 - c 3*lam ^ 2 + c 3*lam) * X 1 + (-c 0*lam + c 0 - c 3*lam ^ 2 + c 3*lam) * X 2 + (-c 0*lam + c 0 + c 3*lam) * X 3 = 0) ∧
  ((c 0) * X 0 + (-c 1*lam) * X 1 + (-c 1*lam + c 1) * X 2 + (-c 1*lam + c 1) * X 3 = 0) ∧
  ((-c 1*lam + c 1) * X 0 + (c 1) * X 1 + (-c 2*lam) * X 2 + (-c 2*lam + c 2) * X 3 = 0) ∧
  ((-c 2*lam + c 2) * X 0 + (-c 2*lam + c 2) * X 1 + (c 2) * X 2 + (-c 3*lam) * X 3 = 0) ∧
  ((a 3*lam - a 5*lam) * X 0 + (-a 1*lam ^ 2 + a 5) * X 1 + (-a 1*lam ^ 2 + a 1*lam - a 4*lam) * X 2 + (a 1*lam - a 4*lam + a 4) * X 3 = 0) ∧
  ((-a 1*lam ^ 2 + a 1*lam - a 4*lam) * X 0 + (a 1*lam - a 4*lam + a 4) * X 1 + (-a 0*lam ^ 2 + a 4) * X 2 + (a 0*lam - a 3*lam) * X 3 = 0) ∧
  ((-a 0*lam ^ 3 + a 0*lam ^ 2 - a 3*lam ^ 2) * X 0 + (-a 0*lam ^ 3 + a 0*lam ^ 2 - a 3*lam ^ 2 + a 3*lam - a 5*lam) * X 1 + (a 0*lam ^ 2 - a 3*lam ^ 2 + a 3*lam - a 5*lam + a 5) * X 2 + (a 3*lam - a 5*lam + a 5) * X 3 = 0) ∧
  ((a 5) * X 0 + (-a 2*lam) * X 2 + (-a 2*lam + a 2) * X 3 = 0) ∧
  ((a 4) * X 0 + (-a 2*lam) * X 1 + (a 2) * X 2 + (-a 1*lam) * X 3 = 0) ∧
  ((-a 2*lam + a 2) * X 0 + (a 2) * X 1 + (-a 0*lam) * X 3 = 0)

def zeroPencil13 (c : Fin 4 → K) (a : Fin 6 → K) (lam : K) (X : Fin 4 → K) : Prop :=
  ((-c 0*lam + c 0) * X 1 + (-c 0*lam + c 0) * X 2 + (-c 0) * X 3 = 0) ∧
  ((-c 0 - c 2*lam) * X 0 + (-c 1*lam - c 2*lam ^ 2 + c 2*lam) * X 1 + (-c 1*lam + c 1 + c 2*lam) * X 2 + (-c 1 - c 3*lam) * X 3 = 0) ∧
  ((-c 1) * X 0 + (c 1) * X 1 + (-c 2*lam) * X 2 + (-c 2) * X 3 = 0) ∧
  ((-c 3) * X 0 + (-c 3*lam + c 3) * X 1 + (-c 3*lam + c 3) * X 2 = 0) ∧
  ((-a 4*lam ^ 2 + a 4*lam - a 5*lam) * X 1 + (a 4*lam - a 5*lam + a 5) * X 2 + (-a 3*lam - a 5) * X 3 = 0) ∧
  ((a 5) * X 1 + (-a 4*lam) * X 2 + (-a 4) * X 3 = 0) ∧
  ((-a 3*lam + a 3) * X 1 + (-a 3*lam + a 3) * X 2 = 0) ∧
  ((-a 2*lam ^ 2 - a 4*lam - a 5) * X 0 + (-a 0*lam ^ 2 - a 1*lam - a 2) * X 3 = 0) ∧
  ((-a 0*lam - a 3) * X 0 + (-a 0*lam ^ 2 + a 0*lam - a 1*lam) * X 1 + (a 0*lam - a 1*lam + a 1) * X 2 = 0) ∧
  ((-a 1) * X 0 + (a 1) * X 1 + (-a 0*lam) * X 2 = 0)

def zeroPencil14 (c : Fin 4 → K) (a : Fin 6 → K) (lam : K) (X : Fin 4 → K) : Prop :=
  ((-c 0*lam + c 0) * X 1 + (-c 0*lam + c 0) * X 2 + (-c 0*lam + c 0) * X 3 = 0) ∧
  ((-c 0 - c 3*lam) * X 0 + (-c 1*lam - c 3*lam ^ 2 + c 3*lam) * X 1 + (-c 1*lam + c 1 - c 3*lam ^ 2 + c 3*lam) * X 2 + (-c 1*lam + c 1 + c 3*lam) * X 3 = 0) ∧
  ((-c 1) * X 0 + (c 1) * X 1 + (-c 2*lam) * X 2 + (-c 2*lam + c 2) * X 3 = 0) ∧
  ((-c 2) * X 0 + (-c 2*lam + c 2) * X 1 + (c 2) * X 2 + (-c 3*lam) * X 3 = 0) ∧
  ((-a 3*lam ^ 2 + a 3*lam - a 5*lam) * X 1 + (-a 3*lam ^ 2 + a 3*lam - a 5*lam + a 5) * X 2 + (a 3*lam - a 5*lam + a 5) * X 3 = 0) ∧
  ((a 5) * X 1 + (-a 4*lam) * X 2 + (-a 4*lam + a 4) * X 3 = 0) ∧
  ((-a 4*lam + a 4) * X 1 + (a 4) * X 2 + (-a 3*lam) * X 3 = 0) ∧
  ((-a 1*lam - a 4) * X 0 + (a 1*lam - a 2*lam) * X 1 + (-a 0*lam ^ 2 + a 2) * X 2 + (a 0*lam - a 1*lam) * X 3 = 0) ∧
  ((-a 0*lam ^ 2 - a 3*lam - a 5) * X 0 + (-a 0*lam ^ 3 + a 0*lam ^ 2 - a 1*lam ^ 2) * X 1 + (a 0*lam ^ 2 - a 1*lam ^ 2 + a 1*lam - a 2*lam) * X 2 + (a 1*lam - a 2*lam + a 2) * X 3 = 0) ∧
  ((-a 2) * X 0 + (a 2) * X 1 + (-a 0*lam) * X 3 = 0)

def zeroPencil24 (c : Fin 4 → K) (a : Fin 6 → K) (lam : K) (X : Fin 4 → K) : Prop :=
  ((-c 0) * X 1 + (-c 0*lam + c 0) * X 2 + (-c 0*lam + c 0) * X 3 = 0) ∧
  ((-c 0) * X 0 + (-c 1*lam + c 1) * X 2 + (-c 1*lam + c 1) * X 3 = 0) ∧
  ((-c 1 - c 3*lam) * X 0 + (-c 1 - c 3*lam) * X 1 + (-c 2*lam - c 3*lam ^ 2 + c 3*lam) * X 2 + (-c 2*lam + c 2 + c 3*lam) * X 3 = 0) ∧
  ((-c 2) * X 0 + (-c 2) * X 1 + (c 2) * X 2 + (-c 3*lam) * X 3 = 0) ∧
  ((-a 5*lam + a 5) * X 2 + (-a 5*lam + a 5) * X 3 = 0) ∧
  ((-a 3*lam - a 5) * X 1 + (-a 3*lam ^ 2 + a 3*lam - a 4*lam) * X 2 + (a 3*lam - a 4*lam + a 4) * X 3 = 0) ∧
  ((-a 4) * X 1 + (a 4) * X 2 + (-a 3*lam) * X 3 = 0) ∧
  ((-a 3*lam - a 5) * X 0 + (-a 1*lam ^ 2 + a 1*lam - a 2*lam) * X 2 + (a 1*lam - a 2*lam + a 2) * X 3 = 0) ∧
  ((-a 4) * X 0 + (a 2) * X 2 + (-a 1*lam) * X 3 = 0) ∧
  ((-a 0*lam ^ 2 - a 1*lam - a 2) * X 0 + (-a 0*lam ^ 2 - a 1*lam - a 2) * X 1 = 0)



/-! ### Section 4: Core Extraction Lemmas for Each Non-Adjacent Pair -/

private theorem zero_pencil_02_core [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (_hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat (fun _ ↦ cagVec c a g) m *ᵥ restrictV5 η)
    (hi : (0 : Fin 5) ∈ S) (hj : (2 : Fin 5) ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v)
    (hsurj_j : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v)
    (hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({10, 13, 14} : Finset (Fin 15)), w (v4Low r) = 0) → w ∈ kerImgClosure S Q b) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil02 c a lam X ∧ (1 ∈ S → a 1 = 0 → X 2 * a 0 + X 0 * a 3 = 0) := by
  let U_s : Finset (Fin 15) := {10, 13, 14}
  have hsame_row : ∀ r ∈ U_s, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 2 r col = tauMat (fun _ ↦ cagVec c a g) 0 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U_s, ∀ col' : Fin 26, tauEntryCodeZ0 2 r' col' = tauEntryCodeZ0 0 r' col' := by decide
    rw [tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, hrel, hpush_i, _⟩ :=
    exists_left_eigenvector_mod_same_z0 hG hi hj hsurj_i hsurj_j U_s hsame_row hnot_sub
  let X : Fin 4 → K := fun k ↦ match k with | 0 => U 11 | 1 => U 12 | 2 => M 13 + (lam - 1) * U 13 | 3 => M 14 + (lam - 1) * U 14
  have unpack (col : Fin 26) (sj si : List (Fin 15 × Option (Fin 15)))
      (c0 c1 c2 : Option (Option (Fin 15)))
      (hj' : colSpecZ0 2 col = sj) (hi' : colSpecZ0 0 col = si)
      (hc0 : tauEntryCodeZ0 0 10 col = c0)
      (hc1 : tauEntryCodeZ0 0 13 col = c1)
      (hc2 : tauEntryCodeZ0 0 14 col = c2) :
      evalColZ0 U (cagVec c a g) sj = lam * evalColZ0 U (cagVec c a g) si +
        (M 10 * evalCodeZ0 (cagVec c a g) c0 + M 13 * evalCodeZ0 (cagVec c a g) c1 +
         M 14 * evalCodeZ0 (cagVec c a g) c2) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U_s, M r * tauMat (fun _ ↦ cagVec c a g) 0 r col =
        M 10 * tauMat (fun _ ↦ cagVec c a g) 0 10 col +
        M 13 * tauMat (fun _ ↦ cagVec c a g) 0 13 col +
        M 14 * tauMat (fun _ ↦ cagVec c a g) 0 14 col := by
      simp only [U_s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (10 : Fin 15) ≠ 13 by decide, show (10 : Fin 15) ≠ 14 by decide,
        show (13 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true]; ring
    rw [hsumU, sum_col_eq_evalColZ0 U (cagVec c a g) 2 col sj hj',
      sum_col_eq_evalColZ0 U (cagVec c a g) 0 col si hi',
      tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0,
      hc0, hc1, hc2] at h; exact h
  have hU9 : U 9 = 0 := by
    have h := unpack 17 [(14, some 13)] [(9, none), (12, some 14), (14, some 13)] none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg2, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 9 = 0)).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg2] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 8 = 0)).resolve_left hlam0
  have hU7 : U 7 = 0 := by
    have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)] none none (some (some 12)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg1, hg3, hU9] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 7 = 0)).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack 20 [(8, none), (12, some 13), (13, some 12)] [(6, none), (11, some 13), (13, some 12)] none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg1, hg2, hU8] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 6 = 0)).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack 21 [(12, some 12)] [(5, none), (11, some 12), (12, some 12)] none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg1] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 5 = 0)).resolve_left hlam0
  have eq1 : X 1*c 0 = U 0*lam + X 0*c 0*lam + X 1*c 0*lam + X 2*c 0 + X 3*c 0 := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] none (some (some 1)) (some (some 1)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq2 : X 0*c 0 = X 1*c 1*lam + X 2*c 1 + X 3*c 1 := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)] none (some (some 2)) (some (some 2)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq3 : U 0 + X 0*c 1 + X 1*c 1 = X 0*c 1*lam + X 2*c 2 + X 3*c 2 := by
    have h := unpack 3 [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] none (some (some 3)) (some (some 3)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq4 : X 0*c 2 + X 1*c 2 = X 0*c 2*lam + X 1*c 2*lam + X 3*c 3 := by
    have h := unpack 4 [(11, some 3), (12, some 3), (14, some 4)] [(11, some 3), (12, some 3), (14, some 4)] none none (some (some 4)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq5 : X 0*c 3 + X 1*c 3 = X 0*c 3*lam + X 1*c 3*lam + X 2*c 3 := by
    have h := unpack 5 [(11, some 4), (12, some 4), (13, some 4)] [(11, some 4), (12, some 4), (13, some 4)] none (some (some 4)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq6 : 0 = U 1*lam + X 1*a 5*lam + X 2*a 5 + X 3*a 5 := by
    have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] none (some (some 10)) (some (some 10)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq7 : U 1 + X 1*a 5 = U 2*lam + X 0*a 5*lam + X 2*a 4 + X 3*a 4 := by
    have h := unpack 7 [(1, none), (12, some 10), (13, some 9), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] none (some (some 9)) (some (some 9)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq8 : X 1*a 4 = U 3*lam + X 0*a 4*lam + X 1*a 4*lam + X 3*a 3 := by
    have h := unpack 8 [(12, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] none none (some (some 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq9 : X 1*a 3 = U 4*lam + X 0*a 3*lam + X 1*a 3*lam + X 2*a 3 := by
    have h := unpack 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] none (some (some 8)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq10 : U 2 + X 0*a 5 = X 2*a 2 + X 3*a 2 := by
    have h := unpack 10 [(2, none), (11, some 10), (13, some 7), (14, some 7)] [(13, some 7), (14, some 7)] none (some (some 7)) (some (some 7)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq11 : X 0*a 4 = X 1*a 2*lam + X 3*a 1 := by
    have h := unpack 11 [(11, some 9), (14, some 6)] [(12, some 7), (14, some 6)] none none (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq12 : X 0*a 3 = X 1*a 1*lam + X 2*a 1 := by
    have h := unpack 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)] none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq13 : U 3 + X 0*a 2 + X 1*a 2 = X 0*a 2*lam + X 3*a 0 := by
    have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)] none none (some (some 5)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq14 : U 4 + X 0*a 1 + X 1*a 1 = X 0*a 1*lam + X 2*a 0 := by
    have h := unpack 14 [(4, none), (11, some 6), (12, some 6), (13, some 5)] [(11, some 6), (13, some 5)] none (some (some 5)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq15 : X 0*a 0 + X 1*a 0 = X 0*a 0*lam + X 1*a 0*lam := by
    have h := unpack 15 [(11, some 5), (12, some 5)] [(11, some 5), (12, some 5)] none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have hX_nz : X ≠ 0 := by
    intro hX0
    have hX0' : X 0 = 0 := congrFun hX0 0; have hX1' : X 1 = 0 := congrFun hX0 1
    have hX2' : X 2 = 0 := congrFun hX0 2; have hX3' : X 3 = 0 := congrFun hX0 3
    have hU11 : U 11 = 0 := hX0'
    have hU12 : U 12 = 0 := hX1'
    have hU0 : U 0 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq3; linear_combination eq3
    have hU1 : U 1 = 0 := (mul_eq_zero.mp (by rw [hX1', hX2', hX3'] at eq6; linear_combination -eq6 : lam * U 1 = 0)).resolve_left hlam0
    have hU2 : U 2 = 0 := by rw [hX0', hX2', hX3'] at eq10; linear_combination eq10
    have hU3 : U 3 = 0 := by rw [hX0', hX1', hX3'] at eq13; linear_combination eq13
    have hU4 : U 4 = 0 := by rw [hX0', hX1', hX2'] at eq14; linear_combination eq14
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hpen : zeroPencil02 c a lam X := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination eq1 + (lam) * eq3
    · linear_combination eq2
    · linear_combination eq4
    · linear_combination eq5
    · linear_combination lam * eq7 + eq6 + (lam ^ 2) * eq10
    · linear_combination eq8 + (lam) * eq13
    · linear_combination eq9 + (lam) * eq14
    · linear_combination eq11
    · linear_combination eq12
    · linear_combination eq15
  refine ⟨lam, X, hlam0, hX_nz, hpen, fun h1S ha1 ↦ ?_⟩
  obtain ⟨W, hW⟩ := hpush_i 1 h1S
  have hW12 := hW 12
  rw [sum_col_eq_evalColZ0 W (cagVec c a g) 0 12 [(12, some 6), (13, some 6)] (by decide),
    sum_col_eq_evalColZ0 U (cagVec c a g) 1 12 [(4, none), (11, some 8), (12, some 6), (13, some 6)] (by decide)] at hW12
  simp only [evalColZ0, cagVec, ha1] at hW12
  have hU4_push : U 4 + X 0 * a 3 = 0 := by dsimp only [X]; linear_combination -hW12
  rw [ha1] at eq14; linear_combination hU4_push - eq14

private theorem zero_pencil_03_core [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (_hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat (fun _ ↦ cagVec c a g) m *ᵥ restrictV5 η)
    (hi : (0 : Fin 5) ∈ S) (hj : (3 : Fin 5) ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v)
    (hsurj_j : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 3 v = w v)
    (hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({14} : Finset (Fin 15)), w (v4Low r) = 0) → w ∈ kerImgClosure S Q b) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil03 c a lam X := by
  let U_s : Finset (Fin 15) := {14}
  have hsame_row : ∀ r ∈ U_s, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 3 r col = tauMat (fun _ ↦ cagVec c a g) 0 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U_s, ∀ col' : Fin 26, tauEntryCodeZ0 3 r' col' = tauEntryCodeZ0 0 r' col' := by decide
    rw [tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, hrel, _, _⟩ :=
    exists_left_eigenvector_mod_same_z0 hG hi hj hsurj_i hsurj_j U_s hsame_row hnot_sub
  let X : Fin 4 → K := fun k ↦ match k with | 0 => U 11 | 1 => U 12 | 2 => U 13 | 3 => M 14 + (lam - 1) * U 14
  have unpack (col : Fin 26) (sj si : List (Fin 15 × Option (Fin 15)))
      (c0 : Option (Option (Fin 15)))
      (hj' : colSpecZ0 3 col = sj) (hi' : colSpecZ0 0 col = si)
      (hc0 : tauEntryCodeZ0 0 14 col = c0) :
      evalColZ0 U (cagVec c a g) sj = lam * evalColZ0 U (cagVec c a g) si +
        M 14 * evalCodeZ0 (cagVec c a g) c0 := by
    have h := hrel col; simp only [U_s, Finset.sum_singleton] at h
    rw [sum_col_eq_evalColZ0 U (cagVec c a g) 3 col sj hj',
      sum_col_eq_evalColZ0 U (cagVec c a g) 0 col si hi',
      tauMat_const_eq_codeZ0, hc0] at h; exact h
  have hU10 : U 10 = 0 := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (some (some 14)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 10 = 0)).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack 17 [(10, none), (13, some 14), (14, some 13)] [(9, none), (12, some 14), (14, some 13)] (some (some 13)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg2, hg3, hU10] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 9 = 0)).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg2] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 8 = 0)).resolve_left hlam0
  have hU7 : U 7 = 0 := by
    have h := unpack 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)] (some (some 12)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg1, hg3, hU9] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 7 = 0)).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack 20 [(12, some 13)] [(6, none), (11, some 13), (13, some 12)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg1, hg2] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 6 = 0)).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg1, hU8] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 5 = 0)).resolve_left hlam0
  have eq1 : X 1*c 0 + X 2*c 0 = U 0*lam + X 0*c 0*lam + X 1*c 0*lam + X 2*c 0*lam + X 3*c 0 := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (some (some 1)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq2 : X 0*c 0 + X 2*c 1 = X 1*c 1*lam + X 2*c 1*lam + X 3*c 1 := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)] (some (some 2)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq3 : X 0*c 1 + X 1*c 1 = X 0*c 1*lam + X 2*c 2*lam + X 3*c 2 := by
    have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] (some (some 3)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq4 : U 0 + X 0*c 2 + X 1*c 2 + X 2*c 2 = X 0*c 2*lam + X 1*c 2*lam + X 3*c 3 := by
    have h := unpack 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)] [(11, some 3), (12, some 3), (14, some 4)] (some (some 4)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq5 : X 0*c 3 + X 1*c 3 + X 2*c 3 = X 0*c 3*lam + X 1*c 3*lam + X 2*c 3*lam := by
    have h := unpack 5 [(11, some 4), (12, some 4), (13, some 4)] [(11, some 4), (12, some 4), (13, some 4)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq6 : X 2*a 5 = U 1*lam + X 1*a 5*lam + X 2*a 5*lam + X 3*a 5 := by
    have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] (some (some 10)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq7 : X 1*a 5 = U 2*lam + X 0*a 5*lam + X 2*a 4*lam + X 3*a 4 := by
    have h := unpack 7 [(12, some 10), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (some (some 9)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq8 : U 1 + X 1*a 4 + X 2*a 4 = U 3*lam + X 0*a 4*lam + X 1*a 4*lam + X 3*a 3 := by
    have h := unpack 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (some (some 8)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq9 : X 1*a 3 + X 2*a 3 = U 4*lam + X 0*a 3*lam + X 1*a 3*lam + X 2*a 3*lam := by
    have h := unpack 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq10 : X 0*a 5 = X 2*a 2*lam + X 3*a 2 := by
    have h := unpack 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (some (some 7)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq11 : U 2 + X 0*a 4 + X 2*a 2 = X 1*a 2*lam + X 3*a 1 := by
    have h := unpack 11 [(2, none), (11, some 9), (13, some 7), (14, some 6)] [(12, some 7), (14, some 6)] (some (some 6)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq12 : X 0*a 3 + X 2*a 1 = X 1*a 1*lam + X 2*a 1*lam := by
    have h := unpack 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq13 : U 3 + X 0*a 2 + X 1*a 2 = X 0*a 2*lam + X 3*a 0 := by
    have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)] (some (some 5)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq14 : X 0*a 1 + X 1*a 1 = X 0*a 1*lam + X 2*a 0*lam := by
    have h := unpack 14 [(11, some 6), (12, some 6)] [(11, some 6), (13, some 5)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq15 : U 4 + X 0*a 0 + X 1*a 0 + X 2*a 0 = X 0*a 0*lam + X 1*a 0*lam := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have hX_nz : X ≠ 0 := by
    intro hX0
    have hX0' : X 0 = 0 := congrFun hX0 0; have hX1' : X 1 = 0 := congrFun hX0 1
    have hX2' : X 2 = 0 := congrFun hX0 2; have hX3' : X 3 = 0 := congrFun hX0 3
    have hU11 : U 11 = 0 := hX0'
    have hU12 : U 12 = 0 := hX1'
    have hU13 : U 13 = 0 := hX2'
    have hU0 : U 0 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq4; linear_combination eq4
    have hU1 : U 1 = 0 := (mul_eq_zero.mp (by rw [hX1', hX2', hX3'] at eq6; linear_combination -eq6 : lam * U 1 = 0)).resolve_left hlam0
    have hU2 : U 2 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq11; linear_combination eq11
    have hU3 : U 3 = 0 := by rw [hX0', hX1', hX3'] at eq13; linear_combination eq13
    have hU4 : U 4 = 0 := by rw [hX0', hX1', hX2'] at eq15; linear_combination eq15
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hpen : zeroPencil03 c a lam X := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination eq1 + (lam) * eq4
    · linear_combination eq2
    · linear_combination eq3
    · linear_combination eq5
    · linear_combination eq7 + (lam) * eq11
    · linear_combination lam * eq8 + eq6 + (lam ^ 2) * eq13
    · linear_combination eq9 + (lam) * eq15
    · linear_combination eq10
    · linear_combination eq12
    · linear_combination eq14
  exact ⟨lam, X, hlam0, hX_nz, hpen⟩

private theorem zero_pencil_04_core [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (_hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat (fun _ ↦ cagVec c a g) m *ᵥ restrictV5 η)
    (hi : (0 : Fin 5) ∈ S) (hj : (4 : Fin 5) ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v)
    (hsurj_j : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v)
    (hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ (∅ : Finset (Fin 15)), w (v4Low r) = 0) → w ∈ kerImgClosure S Q b) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil04 c a lam X := by
  let U_s : Finset (Fin 15) := ∅
  have hsame_row : ∀ r ∈ U_s, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 4 r col = tauMat (fun _ ↦ cagVec c a g) 0 r col := by simp [U_s]
  obtain ⟨U, _, lam, hlam0, hU_nz, _, hrel, _, _⟩ :=
    exists_left_eigenvector_mod_same_z0 hG hi hj hsurj_i hsurj_j U_s hsame_row hnot_sub
  let X : Fin 4 → K := fun k ↦ match k with | 0 => U 11 | 1 => U 12 | 2 => U 13 | 3 => U 14
  have unpack (col : Fin 26) (sj si : List (Fin 15 × Option (Fin 15)))
      (hj' : colSpecZ0 4 col = sj) (hi' : colSpecZ0 0 col = si) :
      evalColZ0 U (cagVec c a g) sj = lam * evalColZ0 U (cagVec c a g) si := by
    have h := hrel col; simp only [U_s, Finset.sum_empty, add_zero] at h
    rw [sum_col_eq_evalColZ0 U (cagVec c a g) 4 col sj hj',
      sum_col_eq_evalColZ0 U (cagVec c a g) 0 col si hi'] at h; exact h
  have hU10 : U 10 = 0 := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (by decide) (by decide)
    simp only [evalColZ0, cagVec, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 10 = 0)).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack 17 [(13, some 14)] [(9, none), (12, some 14), (14, some 13)] (by decide) (by decide)
    simp only [evalColZ0, cagVec, hg2, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 9 = 0)).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 18 [(10, none), (13, some 13), (14, some 13)] [(8, none), (12, some 13), (13, some 13)] (by decide) (by decide)
    simp only [evalColZ0, cagVec, hg2, hU10] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 8 = 0)).resolve_left hlam0
  have hU7 : U 7 = 0 := by
    have h := unpack 19 [(12, some 14)] [(7, none), (11, some 14), (14, some 12)] (by decide) (by decide)
    simp only [evalColZ0, cagVec, hg1, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 7 = 0)).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack 20 [(9, none), (12, some 13), (14, some 12)] [(6, none), (11, some 13), (13, some 12)] (by decide) (by decide)
    simp only [evalColZ0, cagVec, hg1, hg2, hU9] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 6 = 0)).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] (by decide) (by decide)
    simp only [evalColZ0, cagVec, hg1, hU8] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 5 = 0)).resolve_left hlam0
  have eq1 : X 1*c 0 + X 2*c 0 + X 3*c 0 = U 0*lam + X 0*c 0*lam + X 1*c 0*lam + X 2*c 0*lam + X 3*c 0*lam := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq2 : X 0*c 0 + X 2*c 1 + X 3*c 1 = X 1*c 1*lam + X 2*c 1*lam + X 3*c 1*lam := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq3 : X 0*c 1 + X 1*c 1 + X 3*c 2 = X 0*c 1*lam + X 2*c 2*lam + X 3*c 2*lam := by
    have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq4 : X 0*c 2 + X 1*c 2 + X 2*c 2 = X 0*c 2*lam + X 1*c 2*lam + X 3*c 3*lam := by
    have h := unpack 4 [(11, some 3), (12, some 3), (13, some 3)] [(11, some 3), (12, some 3), (14, some 4)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq5 : U 0 + X 0*c 3 + X 1*c 3 + X 2*c 3 + X 3*c 3 = X 0*c 3*lam + X 1*c 3*lam + X 2*c 3*lam := by
    have h := unpack 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)] [(11, some 4), (12, some 4), (13, some 4)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq6 : X 2*a 5 + X 3*a 5 = U 1*lam + X 1*a 5*lam + X 2*a 5*lam + X 3*a 5*lam := by
    have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq7 : X 1*a 5 + X 3*a 4 = U 2*lam + X 0*a 5*lam + X 2*a 4*lam + X 3*a 4*lam := by
    have h := unpack 7 [(12, some 10), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq8 : X 1*a 4 + X 2*a 4 = U 3*lam + X 0*a 4*lam + X 1*a 4*lam + X 3*a 3*lam := by
    have h := unpack 8 [(12, some 9), (13, some 9)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq9 : U 1 + X 1*a 3 + X 2*a 3 + X 3*a 3 = U 4*lam + X 0*a 3*lam + X 1*a 3*lam + X 2*a 3*lam := by
    have h := unpack 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq10 : X 0*a 5 + X 3*a 2 = X 2*a 2*lam + X 3*a 2*lam := by
    have h := unpack 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq11 : X 0*a 4 + X 2*a 2 = X 1*a 2*lam + X 3*a 1*lam := by
    have h := unpack 11 [(11, some 9), (13, some 7)] [(12, some 7), (14, some 6)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq12 : U 2 + X 0*a 3 + X 2*a 1 + X 3*a 1 = X 1*a 1*lam + X 2*a 1*lam := by
    have h := unpack 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)] [(12, some 6), (13, some 6)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq13 : X 0*a 2 + X 1*a 2 = X 0*a 2*lam + X 3*a 0*lam := by
    have h := unpack 13 [(11, some 7), (12, some 7)] [(11, some 7), (14, some 5)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq14 : U 3 + X 0*a 1 + X 1*a 1 + X 3*a 0 = X 0*a 1*lam + X 2*a 0*lam := by
    have h := unpack 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)] [(11, some 6), (13, some 5)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq15 : U 4 + X 0*a 0 + X 1*a 0 + X 2*a 0 = X 0*a 0*lam + X 1*a 0*lam := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] (by decide) (by decide)
    simp only [evalColZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have hX_nz : X ≠ 0 := by
    intro hX0
    have hX0' : X 0 = 0 := congrFun hX0 0; have hX1' : X 1 = 0 := congrFun hX0 1
    have hX2' : X 2 = 0 := congrFun hX0 2; have hX3' : X 3 = 0 := congrFun hX0 3
    have hU11 : U 11 = 0 := hX0'
    have hU12 : U 12 = 0 := hX1'
    have hU13 : U 13 = 0 := hX2'
    have hU14 : U 14 = 0 := hX3'
    have hU0 : U 0 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq5; linear_combination eq5
    have hU1 : U 1 = 0 := (mul_eq_zero.mp (by rw [hX1', hX2', hX3'] at eq6; linear_combination -eq6 : lam * U 1 = 0)).resolve_left hlam0
    have hU2 : U 2 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq12; linear_combination eq12
    have hU3 : U 3 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq14; linear_combination eq14
    have hU4 : U 4 = 0 := by rw [hX0', hX1', hX2'] at eq15; linear_combination eq15
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> exact absurd (by assumption) hne
  have hpen : zeroPencil04 c a lam X := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination eq1 + (lam) * eq5
    · linear_combination eq2
    · linear_combination eq3
    · linear_combination eq4
    · linear_combination eq7 + (lam) * eq12
    · linear_combination eq8 + (lam) * eq14
    · linear_combination lam * eq9 + eq6 + (lam ^ 2) * eq15
    · linear_combination eq10
    · linear_combination eq11
    · linear_combination eq13
  exact ⟨lam, X, hlam0, hX_nz, hpen⟩

private theorem zero_pencil_13_core [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat (fun _ ↦ cagVec c a g) m *ᵥ restrictV5 η)
    (hi : (1 : Fin 5) ∈ S) (hj : (3 : Fin 5) ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v)
    (hsurj_j : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 3 v = w v)
    (hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({7, 11, 14} : Finset (Fin 15)), w (v4Low r) = 0) → w ∈ kerImgClosure S Q b) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil13 c a lam X := by
  let U_s : Finset (Fin 15) := {7, 11, 14}
  have hsame_row : ∀ r ∈ U_s, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 3 r col = tauMat (fun _ ↦ cagVec c a g) 1 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U_s, ∀ col' : Fin 26, tauEntryCodeZ0 3 r' col' = tauEntryCodeZ0 1 r' col' := by decide
    rw [tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, hrel, _, _⟩ :=
    exists_left_eigenvector_mod_same_z0 hG hi hj hsurj_i hsurj_j U_s hsame_row hnot_sub
  let X : Fin 4 → K := fun k ↦ match k with | 0 => M 11 + (lam - 1) * U 11 | 1 => U 12 | 2 => U 13 | 3 => M 14 + (lam - 1) * U 14
  have unpack (col : Fin 26) (sj si : List (Fin 15 × Option (Fin 15)))
      (c0 c1 c2 : Option (Option (Fin 15)))
      (hj' : colSpecZ0 3 col = sj) (hi' : colSpecZ0 1 col = si)
      (hc0 : tauEntryCodeZ0 1 7 col = c0)
      (hc1 : tauEntryCodeZ0 1 11 col = c1)
      (hc2 : tauEntryCodeZ0 1 14 col = c2) :
      evalColZ0 U (cagVec c a g) sj = lam * evalColZ0 U (cagVec c a g) si +
        (M 7 * evalCodeZ0 (cagVec c a g) c0 + M 11 * evalCodeZ0 (cagVec c a g) c1 +
         M 14 * evalCodeZ0 (cagVec c a g) c2) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U_s, M r * tauMat (fun _ ↦ cagVec c a g) 1 r col =
        M 7 * tauMat (fun _ ↦ cagVec c a g) 1 7 col +
        M 11 * tauMat (fun _ ↦ cagVec c a g) 1 11 col +
        M 14 * tauMat (fun _ ↦ cagVec c a g) 1 14 col := by
      simp only [U_s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (7 : Fin 15) ≠ 11 by decide, show (7 : Fin 15) ≠ 14 by decide,
        show (11 : Fin 15) ≠ 14 by decide, or_self, not_false_eq_true]; ring
    rw [hsumU, sum_col_eq_evalColZ0 U (cagVec c a g) 3 col sj hj',
      sum_col_eq_evalColZ0 U (cagVec c a g) 1 col si hi',
      tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0,
      hc0, hc1, hc2] at h; exact h
  have hU10 : U 10 = 0 := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] none none (some (some 14)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 10 = 0)).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack 17 [(10, none), (13, some 14), (14, some 13)] [(9, none), (12, some 14), (14, some 13)] none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg2, hg3, hU10] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 9 = 0)).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg2] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 8 = 0)).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack 23 [(11, some 13)] [(6, none), (11, some 13), (13, some 11)] none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg0, hg2] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 6 = 0)).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(5, none), (11, some 12), (12, some 11)] none (some (some 12)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg0, hg1, hU6] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 5 = 0)).resolve_left hlam0
  have eq1 : X 1*c 0 + X 2*c 0 = X 1*c 0*lam + X 2*c 0*lam + X 3*c 0 := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(12, some 1), (13, some 1), (14, some 1)] none none (some (some 1)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq2 : X 2*c 1 = U 0*lam + X 0*c 0 + X 1*c 1*lam + X 2*c 1*lam + X 3*c 1 := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(0, none), (11, some 1), (12, some 2), (13, some 2), (14, some 2)] none (some (some 1)) (some (some 2)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq3 : X 1*c 1 = X 0*c 1 + X 2*c 2*lam + X 3*c 2 := by
    have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] none (some (some 2)) (some (some 3)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq4 : U 0 + X 1*c 2 + X 2*c 2 = X 0*c 2 + X 1*c 2*lam + X 3*c 3 := by
    have h := unpack 4 [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)] [(11, some 3), (12, some 3), (14, some 4)] none (some (some 3)) (some (some 4)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq5 : X 1*c 3 + X 2*c 3 = X 0*c 3 + X 1*c 3*lam + X 2*c 3*lam := by
    have h := unpack 5 [(11, some 4), (12, some 4), (13, some 4)] [(11, some 4), (12, some 4), (13, some 4)] none (some (some 4)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq6 : X 2*a 5 = U 1*lam + X 1*a 5*lam + X 2*a 5*lam + X 3*a 5 := by
    have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] none none (some (some 10)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq7 : X 1*a 5 = X 2*a 4*lam + X 3*a 4 := by
    have h := unpack 7 [(12, some 10), (14, some 9)] [(13, some 9), (14, some 9)] none none (some (some 9)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq8 : U 1 + X 1*a 4 + X 2*a 4 = X 1*a 4*lam + X 3*a 3 := by
    have h := unpack 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)] [(12, some 9), (14, some 8)] none none (some (some 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq9 : X 1*a 3 + X 2*a 3 = X 1*a 3*lam + X 2*a 3*lam := by
    have h := unpack 9 [(12, some 8), (13, some 8)] [(12, some 8), (13, some 8)] none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq10 : 0 = U 2*lam + X 0*a 5 + X 2*a 2*lam + X 3*a 2 := by
    have h := unpack 10 [(11, some 10), (14, some 7)] [(2, none), (11, some 10), (13, some 7), (14, some 7)] none (some (some 10)) (some (some 7)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq11 : U 2 + X 2*a 2 = U 3*lam + X 0*a 4 + X 1*a 2*lam + X 3*a 1 := by
    have h := unpack 11 [(2, none), (11, some 9), (13, some 7), (14, some 6)] [(3, none), (11, some 9), (12, some 7), (14, some 6)] none (some (some 9)) (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq12 : X 2*a 1 = U 4*lam + X 0*a 3 + X 1*a 1*lam + X 2*a 1*lam := by
    have h := unpack 12 [(11, some 8), (13, some 6)] [(4, none), (11, some 8), (12, some 6), (13, some 6)] none (some (some 8)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq13 : U 3 + X 1*a 2 = X 0*a 2 + X 3*a 0 := by
    have h := unpack 13 [(3, none), (11, some 7), (12, some 7), (14, some 5)] [(11, some 7), (14, some 5)] none (some (some 7)) (some (some 5)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq14 : X 1*a 1 = X 0*a 1 + X 2*a 0*lam := by
    have h := unpack 14 [(11, some 6), (12, some 6)] [(11, some 6), (13, some 5)] none (some (some 6)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq15 : U 4 + X 1*a 0 + X 2*a 0 = X 0*a 0 + X 1*a 0*lam := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] none (some (some 5)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have hX_nz : X ≠ 0 := by
    intro hX0
    have hX0' : X 0 = 0 := congrFun hX0 0; have hX1' : X 1 = 0 := congrFun hX0 1
    have hX2' : X 2 = 0 := congrFun hX0 2; have hX3' : X 3 = 0 := congrFun hX0 3
    have hU12 : U 12 = 0 := hX1'
    have hU13 : U 13 = 0 := hX2'
    have hU0 : U 0 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq4; linear_combination eq4
    have hU1 : U 1 = 0 := by rw [hX1', hX2', hX3'] at eq8; linear_combination eq8
    have hU2 : U 2 = 0 := (mul_eq_zero.mp (by rw [hX0', hX2', hX3'] at eq10; linear_combination -eq10 : lam * U 2 = 0)).resolve_left hlam0
    have hU3 : U 3 = 0 := by rw [hX0', hX1', hX3'] at eq13; linear_combination eq13
    have hU4 : U 4 = 0 := by rw [hX0', hX1', hX2'] at eq15; linear_combination eq15
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hpen : zeroPencil13 c a lam X := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination eq1
    · linear_combination eq2 + (lam) * eq4
    · linear_combination eq3
    · linear_combination eq5
    · linear_combination eq6 + (lam) * eq8
    · linear_combination eq7
    · linear_combination eq9
    · linear_combination lam * eq11 + eq10 + (lam ^ 2) * eq13
    · linear_combination eq12 + (lam) * eq15
    · linear_combination eq14
  exact ⟨lam, X, hlam0, hX_nz, hpen⟩

private theorem zero_pencil_14_core [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat (fun _ ↦ cagVec c a g) m *ᵥ restrictV5 η)
    (hi : (1 : Fin 5) ∈ S) (hj : (4 : Fin 5) ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v)
    (hsurj_j : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v)
    (hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({11} : Finset (Fin 15)), w (v4Low r) = 0) → w ∈ kerImgClosure S Q b) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil14 c a lam X := by
  let U_s : Finset (Fin 15) := {11}
  have hsame_row : ∀ r ∈ U_s, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 4 r col = tauMat (fun _ ↦ cagVec c a g) 1 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U_s, ∀ col' : Fin 26, tauEntryCodeZ0 4 r' col' = tauEntryCodeZ0 1 r' col' := by decide
    rw [tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, hrel, _, _⟩ :=
    exists_left_eigenvector_mod_same_z0 hG hi hj hsurj_i hsurj_j U_s hsame_row hnot_sub
  let X : Fin 4 → K := fun k ↦ match k with | 0 => M 11 + (lam - 1) * U 11 | 1 => U 12 | 2 => U 13 | 3 => U 14
  have unpack (col : Fin 26) (sj si : List (Fin 15 × Option (Fin 15)))
      (c0 : Option (Option (Fin 15)))
      (hj' : colSpecZ0 4 col = sj) (hi' : colSpecZ0 1 col = si)
      (hc0 : tauEntryCodeZ0 1 11 col = c0) :
      evalColZ0 U (cagVec c a g) sj = lam * evalColZ0 U (cagVec c a g) si +
        M 11 * evalCodeZ0 (cagVec c a g) c0 := by
    have h := hrel col; simp only [U_s, Finset.sum_singleton] at h
    rw [sum_col_eq_evalColZ0 U (cagVec c a g) 4 col sj hj',
      sum_col_eq_evalColZ0 U (cagVec c a g) 1 col si hi',
      tauMat_const_eq_codeZ0, hc0] at h; exact h
  have hU10 : U 10 = 0 := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 10 = 0)).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack 17 [(13, some 14)] [(9, none), (12, some 14), (14, some 13)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg2, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 9 = 0)).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 18 [(10, none), (13, some 13), (14, some 13)] [(8, none), (12, some 13), (13, some 13)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg2, hU10] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 8 = 0)).resolve_left hlam0
  have hU7 : U 7 = 0 := by
    have h := unpack 22 [(11, some 14)] [(7, none), (11, some 14), (14, some 11)] (some (some 14)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg0, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 7 = 0)).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack 23 [(7, none), (11, some 13), (14, some 11)] [(6, none), (11, some 13), (13, some 11)] (some (some 13)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg0, hg2, hU7] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 6 = 0)).resolve_left hlam0
  have hU5 : U 5 = 0 := by
    have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(5, none), (11, some 12), (12, some 11)] (some (some 12)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg0, hg1, hU6] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 5 = 0)).resolve_left hlam0
  have eq1 : X 1*c 0 + X 2*c 0 + X 3*c 0 = X 1*c 0*lam + X 2*c 0*lam + X 3*c 0*lam := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(12, some 1), (13, some 1), (14, some 1)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq2 : X 2*c 1 + X 3*c 1 = U 0*lam + X 0*c 0 + X 1*c 1*lam + X 2*c 1*lam + X 3*c 1*lam := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(0, none), (11, some 1), (12, some 2), (13, some 2), (14, some 2)] (some (some 1)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq3 : X 1*c 1 + X 3*c 2 = X 0*c 1 + X 2*c 2*lam + X 3*c 2*lam := by
    have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] (some (some 2)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq4 : X 1*c 2 + X 2*c 2 = X 0*c 2 + X 1*c 2*lam + X 3*c 3*lam := by
    have h := unpack 4 [(11, some 3), (12, some 3), (13, some 3)] [(11, some 3), (12, some 3), (14, some 4)] (some (some 3)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq5 : U 0 + X 1*c 3 + X 2*c 3 + X 3*c 3 = X 0*c 3 + X 1*c 3*lam + X 2*c 3*lam := by
    have h := unpack 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)] [(11, some 4), (12, some 4), (13, some 4)] (some (some 4)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq6 : X 2*a 5 + X 3*a 5 = U 1*lam + X 1*a 5*lam + X 2*a 5*lam + X 3*a 5*lam := by
    have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq7 : X 1*a 5 + X 3*a 4 = X 2*a 4*lam + X 3*a 4*lam := by
    have h := unpack 7 [(12, some 10), (14, some 9)] [(13, some 9), (14, some 9)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq8 : X 1*a 4 + X 2*a 4 = X 1*a 4*lam + X 3*a 3*lam := by
    have h := unpack 8 [(12, some 9), (13, some 9)] [(12, some 9), (14, some 8)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq9 : U 1 + X 1*a 3 + X 2*a 3 + X 3*a 3 = X 1*a 3*lam + X 2*a 3*lam := by
    have h := unpack 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)] [(12, some 8), (13, some 8)] none (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq10 : X 3*a 2 = U 2*lam + X 0*a 5 + X 2*a 2*lam + X 3*a 2*lam := by
    have h := unpack 10 [(11, some 10), (14, some 7)] [(2, none), (11, some 10), (13, some 7), (14, some 7)] (some (some 10)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq11 : X 2*a 2 = U 3*lam + X 0*a 4 + X 1*a 2*lam + X 3*a 1*lam := by
    have h := unpack 11 [(11, some 9), (13, some 7)] [(3, none), (11, some 9), (12, some 7), (14, some 6)] (some (some 9)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq12 : U 2 + X 2*a 1 + X 3*a 1 = U 4*lam + X 0*a 3 + X 1*a 1*lam + X 2*a 1*lam := by
    have h := unpack 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)] [(4, none), (11, some 8), (12, some 6), (13, some 6)] (some (some 8)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq13 : X 1*a 2 = X 0*a 2 + X 3*a 0*lam := by
    have h := unpack 13 [(11, some 7), (12, some 7)] [(11, some 7), (14, some 5)] (some (some 7)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq14 : U 3 + X 1*a 1 + X 3*a 0 = X 0*a 1 + X 2*a 0*lam := by
    have h := unpack 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)] [(11, some 6), (13, some 5)] (some (some 6)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq15 : U 4 + X 1*a 0 + X 2*a 0 = X 0*a 0 + X 1*a 0*lam := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] (some (some 5)) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have hX_nz : X ≠ 0 := by
    intro hX0
    have hX0' : X 0 = 0 := congrFun hX0 0; have hX1' : X 1 = 0 := congrFun hX0 1
    have hX2' : X 2 = 0 := congrFun hX0 2; have hX3' : X 3 = 0 := congrFun hX0 3
    have hU12 : U 12 = 0 := hX1'
    have hU13 : U 13 = 0 := hX2'
    have hU14 : U 14 = 0 := hX3'
    have hU0 : U 0 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq5; linear_combination eq5
    have hU1 : U 1 = 0 := by rw [hX1', hX2', hX3'] at eq9; linear_combination eq9
    have hU2 : U 2 = 0 := (mul_eq_zero.mp (by rw [hX0', hX2', hX3'] at eq10; linear_combination -eq10 : lam * U 2 = 0)).resolve_left hlam0
    have hU3 : U 3 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq14; linear_combination eq14
    have hU4 : U 4 = 0 := by rw [hX0', hX1', hX2'] at eq15; linear_combination eq15
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hpen : zeroPencil14 c a lam X := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination eq1
    · linear_combination eq2 + (lam) * eq5
    · linear_combination eq3
    · linear_combination eq4
    · linear_combination eq6 + (lam) * eq9
    · linear_combination eq7
    · linear_combination eq8
    · linear_combination eq11 + (lam) * eq14
    · linear_combination lam * eq12 + eq10 + (lam ^ 2) * eq15
    · linear_combination eq13
  exact ⟨lam, X, hlam0, hX_nz, hpen⟩

private theorem zero_pencil_24_core [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat (fun _ ↦ cagVec c a g) m *ᵥ restrictV5 η)
    (hi : (2 : Fin 5) ∈ S) (hj : (4 : Fin 5) ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v)
    (hsurj_j : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v)
    (hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({5, 11, 12} : Finset (Fin 15)), w (v4Low r) = 0) → w ∈ kerImgClosure S Q b) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil24 c a lam X ∧ (3 ∈ S → a 4 = 0 → X 1 * a 5 - lam * X 3 * a 3 = 0) := by
  let U_s : Finset (Fin 15) := {5, 11, 12}
  have hsame_row : ∀ r ∈ U_s, ∀ col : Fin 26,
      tauMat (fun _ ↦ cagVec c a g) 4 r col = tauMat (fun _ ↦ cagVec c a g) 2 r col := by
    intro r hr col
    have hcode : ∀ r' ∈ U_s, ∀ col' : Fin 26, tauEntryCodeZ0 4 r' col' = tauEntryCodeZ0 2 r' col' := by decide
    rw [tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0, hcode r hr col]
  obtain ⟨U, M, lam, hlam0, hU_nz, _, hrel, _, hpush_j⟩ :=
    exists_left_eigenvector_mod_same_z0 hG hi hj hsurj_i hsurj_j U_s hsame_row hnot_sub
  let X : Fin 4 → K := fun k ↦ match k with | 0 => M 11 + (lam - 1) * U 11 | 1 => M 12 + (lam - 1) * U 12 | 2 => U 13 | 3 => U 14
  have unpack (col : Fin 26) (sj si : List (Fin 15 × Option (Fin 15)))
      (c0 c1 c2 : Option (Option (Fin 15)))
      (hj' : colSpecZ0 4 col = sj) (hi' : colSpecZ0 2 col = si)
      (hc0 : tauEntryCodeZ0 2 5 col = c0)
      (hc1 : tauEntryCodeZ0 2 11 col = c1)
      (hc2 : tauEntryCodeZ0 2 12 col = c2) :
      evalColZ0 U (cagVec c a g) sj = lam * evalColZ0 U (cagVec c a g) si +
        (M 5 * evalCodeZ0 (cagVec c a g) c0 + M 11 * evalCodeZ0 (cagVec c a g) c1 +
         M 12 * evalCodeZ0 (cagVec c a g) c2) := by
    have h := hrel col
    have hsumU : ∑ r ∈ U_s, M r * tauMat (fun _ ↦ cagVec c a g) 2 r col =
        M 5 * tauMat (fun _ ↦ cagVec c a g) 2 5 col +
        M 11 * tauMat (fun _ ↦ cagVec c a g) 2 11 col +
        M 12 * tauMat (fun _ ↦ cagVec c a g) 2 12 col := by
      simp only [U_s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (5 : Fin 15) ≠ 11 by decide, show (5 : Fin 15) ≠ 12 by decide,
        show (11 : Fin 15) ≠ 12 by decide, or_self, not_false_eq_true]; ring
    rw [hsumU, sum_col_eq_evalColZ0 U (cagVec c a g) 4 col sj hj',
      sum_col_eq_evalColZ0 U (cagVec c a g) 2 col si hi',
      tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0, tauMat_const_eq_codeZ0,
      hc0, hc1, hc2] at h; exact h
  have hU10 : U 10 = 0 := by
    have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 10 = 0)).resolve_left hlam0
  have hU9 : U 9 = 0 := by
    have h := unpack 19 [(12, some 14)] [(9, none), (12, some 14), (14, some 12)] none none (some (some 14)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg1, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 9 = 0)).resolve_left hlam0
  have hU8 : U 8 = 0 := by
    have h := unpack 20 [(9, none), (12, some 13), (14, some 12)] [(8, none), (12, some 13), (13, some 12)] none none (some (some 13)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg1, hg2, hU9] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 8 = 0)).resolve_left hlam0
  have hU7 : U 7 = 0 := by
    have h := unpack 22 [(11, some 14)] [(7, none), (11, some 14), (14, some 11)] none (some (some 14)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg0, hg3] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 7 = 0)).resolve_left hlam0
  have hU6 : U 6 = 0 := by
    have h := unpack 23 [(7, none), (11, some 13), (14, some 11)] [(6, none), (11, some 13), (13, some 11)] none (some (some 13)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec, hg0, hg2, hU7] at h
    exact (mul_eq_zero.mp (by linear_combination -h : lam * U 6 = 0)).resolve_left hlam0
  have eq1 : X 2*c 0 + X 3*c 0 = X 1*c 0 + X 2*c 0*lam + X 3*c 0*lam := by
    have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(12, some 1), (13, some 1), (14, some 1)] none none (some (some 1)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq2 : X 2*c 1 + X 3*c 1 = X 0*c 0 + X 2*c 1*lam + X 3*c 1*lam := by
    have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(11, some 1), (13, some 2), (14, some 2)] none (some (some 1)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq3 : X 3*c 2 = U 0*lam + X 0*c 1 + X 1*c 1 + X 2*c 2*lam + X 3*c 2*lam := by
    have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)] none (some (some 2)) (some (some 2)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq4 : X 2*c 2 = X 0*c 2 + X 1*c 2 + X 3*c 3*lam := by
    have h := unpack 4 [(11, some 3), (12, some 3), (13, some 3)] [(11, some 3), (12, some 3), (14, some 4)] none (some (some 3)) (some (some 3)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq5 : U 0 + X 2*c 3 + X 3*c 3 = X 0*c 3 + X 1*c 3 + X 2*c 3*lam := by
    have h := unpack 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)] [(11, some 4), (12, some 4), (13, some 4)] none (some (some 4)) (some (some 4)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq6 : X 2*a 5 + X 3*a 5 = X 2*a 5*lam + X 3*a 5*lam := by
    have h := unpack 6 [(13, some 10), (14, some 10)] [(13, some 10), (14, some 10)] none none none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq7 : X 3*a 4 = U 1*lam + X 1*a 5 + X 2*a 4*lam + X 3*a 4*lam := by
    have h := unpack 7 [(12, some 10), (14, some 9)] [(1, none), (12, some 10), (13, some 9), (14, some 9)] none none (some (some 10)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq8 : X 2*a 4 = X 1*a 4 + X 3*a 3*lam := by
    have h := unpack 8 [(12, some 9), (13, some 9)] [(12, some 9), (14, some 8)] none none (some (some 9)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq9 : U 1 + X 2*a 3 + X 3*a 3 = X 1*a 3 + X 2*a 3*lam := by
    have h := unpack 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)] [(12, some 8), (13, some 8)] none none (some (some 8)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq10 : X 3*a 2 = U 2*lam + X 0*a 5 + X 2*a 2*lam + X 3*a 2*lam := by
    have h := unpack 10 [(11, some 10), (14, some 7)] [(2, none), (11, some 10), (13, some 7), (14, some 7)] none (some (some 10)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq11 : X 2*a 2 = X 0*a 4 + X 3*a 1*lam := by
    have h := unpack 11 [(11, some 9), (13, some 7)] [(11, some 9), (14, some 6)] none (some (some 9)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq12 : U 2 + X 2*a 1 + X 3*a 1 = X 0*a 3 + X 2*a 1*lam := by
    have h := unpack 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)] [(11, some 8), (13, some 6)] none (some (some 8)) none (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq13 : 0 = U 3*lam + X 0*a 2 + X 1*a 2 + X 3*a 0*lam := by
    have h := unpack 13 [(11, some 7), (12, some 7)] [(3, none), (11, some 7), (12, some 7), (14, some 5)] none (some (some 7)) (some (some 7)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq14 : U 3 + X 3*a 0 = U 4*lam + X 0*a 1 + X 1*a 1 + X 2*a 0*lam := by
    have h := unpack 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)] [(4, none), (11, some 6), (12, some 6), (13, some 5)] none (some (some 6)) (some (some 6)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have eq15 : U 4 + X 2*a 0 = X 0*a 0 + X 1*a 0 := by
    have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] none (some (some 5)) (some (some 5)) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [evalColZ0, evalCodeZ0, cagVec] at h
    dsimp only [X]; linear_combination h
  have hX_nz : X ≠ 0 := by
    intro hX0
    have hX0' : X 0 = 0 := congrFun hX0 0; have hX1' : X 1 = 0 := congrFun hX0 1
    have hX2' : X 2 = 0 := congrFun hX0 2; have hX3' : X 3 = 0 := congrFun hX0 3
    have hU13 : U 13 = 0 := hX2'
    have hU14 : U 14 = 0 := hX3'
    have hU0 : U 0 = 0 := by rw [hX0', hX1', hX2', hX3'] at eq5; linear_combination eq5
    have hU1 : U 1 = 0 := by rw [hX1', hX2', hX3'] at eq9; linear_combination eq9
    have hU2 : U 2 = 0 := by rw [hX0', hX2', hX3'] at eq12; linear_combination eq12
    have hU3 : U 3 = 0 := (mul_eq_zero.mp (by rw [hX0', hX1', hX3'] at eq13; linear_combination -eq13 : lam * U 3 = 0)).resolve_left hlam0
    have hU4 : U 4 = 0 := by rw [hX0', hX1', hX2'] at eq15; linear_combination eq15
    obtain ⟨r, hr, hne⟩ := hU_nz
    fin_cases r <;> first | exact absurd (by assumption) hne | (exfalso; apply hr; decide)
  have hpen : zeroPencil24 c a lam X := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination eq1
    · linear_combination eq2
    · linear_combination eq3 + (lam) * eq5
    · linear_combination eq4
    · linear_combination eq6
    · linear_combination eq7 + (lam) * eq9
    · linear_combination eq8
    · linear_combination eq10 + (lam) * eq12
    · linear_combination eq11
    · linear_combination lam * eq14 + eq13 + (lam ^ 2) * eq15
  refine ⟨lam, X, hlam0, hX_nz, hpen, fun h3S ha4 ↦ ?_⟩
  obtain ⟨W, hW⟩ := hpush_j 3 h3S
  have hW8 := hW 8
  rw [sum_col_eq_evalColZ0 W (cagVec c a g) 4 8 [(12, some 9), (13, some 9)] (by decide),
    sum_col_eq_evalColZ0 U (cagVec c a g) 3 8 [(1, none), (12, some 9), (13, some 9), (14, some 8)] (by decide)] at hW8
  simp only [evalColZ0, cagVec, ha4] at hW8
  have hU1_push : U 1 + X 3 * a 3 = 0 := by dsimp only [X]; linear_combination -hW8
  rw [ha4] at eq7; linear_combination -eq7 - lam * hU1_push

/-! ### Section 5: Public Pair & Triple-Face Theorems and Master Closure Theorem -/

private theorem hnot_sub_of_pair_usame {K : Type*} [Field K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {S : Finset (Fin 5)}
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v)
    (U_s : Finset (Fin 15))
    (h0_not : (0 : Fin 15) ∉ U_s)
    (hsame : ∀ r ∈ U_s, ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true (v4Low r) : Vertex 5) = (Fin.insertNth j true (v4Low r) : Vertex 5)) :
    ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ U_s, w (v4Low r) = 0) → w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) := by
  intro hcov
  refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S hSURJ ⟨U_s.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
  · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
    exact h0_not (v4Low_injective heq ▸ hr)
  · intro u hu i hi j hj
    rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
    exact hsame r hr i hi j hj
  · intro w hw_top hw_U
    exact hcov w hw_top fun r hr ↦ hw_U (v4Low r) (Finset.mem_image_of_mem v4Low hr)

theorem zero_pencil_02 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj0 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 0 v = w v)
    (hsurj2 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 2 v = w v) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil02 c a lam X := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S : Finset (Fin 5) := {0, 2}
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exact hsurj0
    · exfalso; revert hi; decide
    · exact hsurj2
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
  have hnot : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({10, 13, 14} : Finset (Fin 15)), w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) :=
    hnot_sub_of_pair_usame hP hα hN hSURJ {10, 13, 14} (by decide) (by decide)
  obtain ⟨lam, X, hlam0, hX_nz, hpen, _⟩ :=
    zero_pencil_02_core hg0 hg1 hg2 hg3 hG (by decide : (0 : Fin 5) ∈ S) (by decide : (2 : Fin 5) ∈ S) hsurj0 hsurj2 hnot
  exact ⟨lam, X, hlam0, hX_nz, hpen⟩

theorem zero_pencil_012 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0) (ha1 : a 1 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj0 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 0 v = w v)
    (hsurj1 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 1 v = w v)
    (hsurj2 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 2 v = w v) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil02 c a lam X ∧ X 2 * a 0 + X 0 * a 3 = 0 := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S : Finset (Fin 5) := {0, 1, 2}
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exact hsurj0
    · exact hsurj1
    · exact hsurj2
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
  have hnot : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({10, 13, 14} : Finset (Fin 15)), w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) :=
    hnot_sub_of_pair_usame hP hα hN hSURJ {10, 13, 14} (by decide) (by decide)
  obtain ⟨lam, X, hlam0, hX_nz, hpen, hextra⟩ :=
    zero_pencil_02_core hg0 hg1 hg2 hg3 hG (by decide : (0 : Fin 5) ∈ S) (by decide : (2 : Fin 5) ∈ S) hsurj0 hsurj2 hnot
  exact ⟨lam, X, hlam0, hX_nz, hpen, hextra (by decide : (1 : Fin 5) ∈ S) ha1⟩

theorem zero_pencil_03 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj0 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 0 v = w v)
    (hsurj3 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 3 v = w v) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil03 c a lam X := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S : Finset (Fin 5) := {0, 3}
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exact hsurj0
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exact hsurj3
    · exfalso; revert hi; decide
  have hnot : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({14} : Finset (Fin 15)), w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) :=
    hnot_sub_of_pair_usame hP hα hN hSURJ {14} (by decide) (by decide)
  exact zero_pencil_03_core hg0 hg1 hg2 hg3 hG (by decide : (0 : Fin 5) ∈ S) (by decide : (3 : Fin 5) ∈ S) hsurj0 hsurj3 hnot

theorem zero_pencil_04 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj0 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 0 v = w v)
    (hsurj4 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 4 v = w v) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil04 c a lam X := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S : Finset (Fin 5) := {0, 4}
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exact hsurj0
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exact hsurj4
  have hnot : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ (∅ : Finset (Fin 15)), w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) := fun hcov ↦
    (hP.1.1 x₀ x₁ x₂ x₃ hα hN S hSURJ).1 fun w hw ↦ hcov w hw (by simp)
  exact zero_pencil_04_core hg0 hg1 hg2 hg3 hG (by decide : (0 : Fin 5) ∈ S) (by decide : (4 : Fin 5) ∈ S) hsurj0 hsurj4 hnot

theorem zero_pencil_13 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj1 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 1 v = w v)
    (hsurj3 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 3 v = w v) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil13 c a lam X := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S : Finset (Fin 5) := {1, 3}
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exfalso; revert hi; decide
    · exact hsurj1
    · exfalso; revert hi; decide
    · exact hsurj3
    · exfalso; revert hi; decide
  have hnot : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({7, 11, 14} : Finset (Fin 15)), w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) :=
    hnot_sub_of_pair_usame hP hα hN hSURJ {7, 11, 14} (by decide) (by decide)
  exact zero_pencil_13_core hg0 hg1 hg2 hg3 hG (by decide : (1 : Fin 5) ∈ S) (by decide : (3 : Fin 5) ∈ S) hsurj1 hsurj3 hnot

theorem zero_pencil_14 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj1 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 1 v = w v)
    (hsurj4 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 4 v = w v) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil14 c a lam X := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S : Finset (Fin 5) := {1, 4}
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exfalso; revert hi; decide
    · exact hsurj1
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exact hsurj4
  have hnot : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({11} : Finset (Fin 15)), w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) :=
    hnot_sub_of_pair_usame hP hα hN hSURJ {11} (by decide) (by decide)
  exact zero_pencil_14_core hg0 hg1 hg2 hg3 hG (by decide : (1 : Fin 5) ∈ S) (by decide : (4 : Fin 5) ∈ S) hsurj1 hsurj4 hnot

theorem zero_pencil_24 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj2 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 2 v = w v)
    (hsurj4 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 4 v = w v) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil24 c a lam X := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S : Finset (Fin 5) := {2, 4}
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exact hsurj2
    · exfalso; revert hi; decide
    · exact hsurj4
  have hnot : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({5, 11, 12} : Finset (Fin 15)), w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) :=
    hnot_sub_of_pair_usame hP hα hN hSURJ {5, 11, 12} (by decide) (by decide)
  obtain ⟨lam, X, hlam0, hX_nz, hpen, _⟩ :=
    zero_pencil_24_core hg0 hg1 hg2 hg3 hG (by decide : (2 : Fin 5) ∈ S) (by decide : (4 : Fin 5) ∈ S) hsurj2 hsurj4 hnot
  exact ⟨lam, X, hlam0, hX_nz, hpen⟩

theorem zero_pencil_234 [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0) (ha4 : a 4 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p)))
    (hsurj2 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 2 v = w v)
    (hsurj3 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 3 v = w v)
    (hsurj4 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 4 v = w v) :
    ∃ (lam : K) (X : Fin 4 → K), lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil24 c a lam X ∧ X 1 * a 5 - lam * X 3 * a 3 = 0 := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  let S : Finset (Fin 5) := {2, 3, 4}
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi; fin_cases i
    · exfalso; revert hi; decide
    · exfalso; revert hi; decide
    · exact hsurj2
    · exact hsurj3
    · exact hsurj4
  have hnot : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ r ∈ ({5, 11, 12} : Finset (Fin 15)), w (v4Low r) = 0) →
      w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) :=
    hnot_sub_of_pair_usame hP hα hN hSURJ {5, 11, 12} (by decide) (by decide)
  obtain ⟨lam, X, hlam0, hX_nz, hpen, hextra⟩ :=
    zero_pencil_24_core hg0 hg1 hg2 hg3 hG (by decide : (2 : Fin 5) ∈ S) (by decide : (4 : Fin 5) ∈ S) hsurj2 hsurj4 hnot
  exact ⟨lam, X, hlam0, hX_nz, hpen, hextra (by decide : (3 : Fin 5) ∈ S) ha4⟩

/-- **Master Theorem for `∅` (`|W₃| = 0`, all 611 non-survivor supports, zero `g`-degeneracy locus!):**
On `∅` (`g = 0`), `S2ZClosureBlockedPerturbed Q` enforces all 6 non-adjacent pair pencils
(`zeroPencil02, 03, 04, 13, 14, 24`) plus the 2 triple-face push extensions (`zeroPencil012` when
`a 1 = 0`, `zeroPencil234` when `a 4 = 0`) whenever the corresponding faces have a nonzero 4×4
`surjBlock4` determinant. -/
theorem zero_pencils_of_s2ZClosureBlockedPerturbed [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : MvPolynomial.eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : MvPolynomial.eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 = 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η ((i.succAbove q).insertNth false (singV p)) +
        ∑ r : Fin 6, a r * η ((i.succAbove q).insertNth false (w2V r)) +
        ∑ p : Fin 4, g p * η ((i.succAbove q).insertNth false (lagW3 p))) :
    ((∃ cols₀ cols₂ : Fin 4 → Fin 15,
        (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det ≠ 0) →
      ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil02 c a lam X) ∧
    ((∃ cols₀ cols₃ : Fin 4 → Fin 15,
        (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 3 cols₃).det ≠ 0) →
      ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil03 c a lam X) ∧
    ((∃ cols₀ cols₄ : Fin 4 → Fin 15,
        (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det ≠ 0) →
      ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil04 c a lam X) ∧
    ((∃ cols₁ cols₃ : Fin 4 → Fin 15,
        (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 3 cols₃).det ≠ 0) →
      ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil13 c a lam X) ∧
    ((∃ cols₁ cols₄ : Fin 4 → Fin 15,
        (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det ≠ 0) →
      ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil14 c a lam X) ∧
    ((∃ cols₂ cols₄ : Fin 4 → Fin 15,
        (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det ≠ 0) →
      ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil24 c a lam X) ∧
    (a 1 = 0 →
      (∃ cols₀ cols₁ cols₂ : Fin 4 → Fin 15,
        (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det ≠ 0) →
      ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil02 c a lam X ∧ X 2 * a 0 + X 0 * a 3 = 0) ∧
    (a 4 = 0 →
      (∃ cols₂ cols₃ cols₄ : Fin 4 → Fin 15,
        (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 3 cols₃).det ≠ 0 ∧
        (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det ≠ 0) →
      ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil24 c a lam X ∧ X 1 * a 5 - lam * X 3 * a 3 = 0) := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    fun η i ↦ tauUp_eq_tauMat_of_hW123 hW123 η i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c0, c2, h0, h2⟩
    exact zero_pencil_02 hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG c0 h0) (surj_of_surjBlock4_det_ne_zero hG c2 h2)
  · rintro ⟨c0, c3, h0, h3⟩
    exact zero_pencil_03 hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG c0 h0) (surj_of_surjBlock4_det_ne_zero hG c3 h3)
  · rintro ⟨c0, c4, h0, h4⟩
    exact zero_pencil_04 hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG c0 h0) (surj_of_surjBlock4_det_ne_zero hG c4 h4)
  · rintro ⟨c1, c3, h1, h3⟩
    exact zero_pencil_13 hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG c1 h1) (surj_of_surjBlock4_det_ne_zero hG c3 h3)
  · rintro ⟨c1, c4, h1, h4⟩
    exact zero_pencil_14 hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG c1 h1) (surj_of_surjBlock4_det_ne_zero hG c4 h4)
  · rintro ⟨c2, c4, h2, h4⟩
    exact zero_pencil_24 hP hα hN hg0 hg1 hg2 hg3 hW123
      (surj_of_surjBlock4_det_ne_zero hG c2 h2) (surj_of_surjBlock4_det_ne_zero hG c4 h4)
  · rintro ha1 ⟨c0, c1, c2, h0, h1, h2⟩
    exact zero_pencil_012 hP hα hN hg0 hg1 hg2 hg3 ha1 hW123
      (surj_of_surjBlock4_det_ne_zero hG c0 h0) (surj_of_surjBlock4_det_ne_zero hG c1 h1)
      (surj_of_surjBlock4_det_ne_zero hG c2 h2)
  · rintro ha4 ⟨c2, c3, c4, h2, h3, h4⟩
    exact zero_pencil_234 hP hα hN hg0 hg1 hg2 hg3 ha4 hW123
      (surj_of_surjBlock4_det_ne_zero hG c2 h2) (surj_of_surjBlock4_det_ne_zero hG c3 h3)
      (surj_of_surjBlock4_det_ne_zero hG c4 h4)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
