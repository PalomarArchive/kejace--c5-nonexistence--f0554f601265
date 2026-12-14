/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# World II, Subcase S2, `Sing`: Dual-Pencil Certificate Closure of `{0, 3}` (`World2S2ZCertTwo03`)

Discharges ALL 761 generic non-survivor supports of the `|W₃| = 2` canonical orbit `{0, 3}`
(`g 1 = 0`, `g 2 = 0`, `g 0 ≠ 0`, `g 3 ≠ 0`) directly from `S2ZClosureBlockedPerturbed Q` on
`S = {0, 4}` via the **Dual Pencils Lemma** (`exists_left_eigenvector_of_proper_kerImgClosure`):

1. Face `0` (`det = g 0 ^ 4`) and Face `4` (`det = g 3 ^ 4`) are unconditionally surjective.
2. Any proper `kerImgClosure {0, 4} Q (layB x₀ x₁ x₂ x₃)` admits a nonzero left eigenvector
   `(U, lam)` with `U^T · T_4 = lam • (U^T · T_0)` on all 26 columns.
3. The 10 pure-`g` columns (`16..25`) force `(lam - 1) * (lam ^ 2 + μ) * (lam ^ 7 - μ ^ 3) = 0`
   where `μ := g 3 / g 0`:
   - `lam = 1` forces Survivor Branch 1:
     `c 0 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0`.
   - `lam ^ 2 + μ = 0` forces Survivor Branch 2:
     `c 1 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 2 = 0 ∧ a 5 = 0 ∧ a 1 = a 4`.
   - `lam ^ 7 = μ ^ 3` forces `c = 0 ∧ a = 0` outside the finite homogeneous degeneracy locus
     `two03BadG (g 0) (g 3)` (all factors verified by exact minimal Bézout identities).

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

/-! ### Section 1: Surjectivity on `S = {0, 4}` & `decide`-Checked Column Extraction -/

private def surjCode4T03 (i : Fin 5) (cols : Fin 4 → Fin 15) (q k : Fin 4) : Option (Fin 15) :=
  tauW3Src (i.succAbove q) (tauW3Col i (cols k))

private theorem surjBlock4_const_applyT03 (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tab : Fin 4 → Fin 4 → Option (Fin 15)) (htab : ∀ q k, surjCode4T03 i cols q k = tab q k)
    (q k : Fin 4) :
    surjBlock4 (fun _ ↦ v) i cols q k = (tab q k).elim 0 v := by
  have h1 := htab q k
  unfold surjCode4T03 at h1
  unfold surjBlock4
  simp only [Matrix.of_apply, h1]

private theorem surj_face0_t03 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4T03 0 ![11, 12, 13, 14] q k =
      ![![some 11, none, none, none], ![none, some 11, none, none],
        ![none, none, some 11, none], ![none, none, none, some 11]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![11, 12, 13, 14]).det = g 0 ^ 4 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyT03 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact pow_ne_zero 4 hg0

private theorem surj_face4_t03 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg3 : g 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4T03 4 ![11, 12, 13, 14] q k =
      ![![some 14, none, none, none], ![none, some 14, none, none],
        ![none, none, some 14, none], ![none, none, none, some 14]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![11, 12, 13, 14]).det = g 3 ^ 4 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_applyT03 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  rw [hdet]; exact pow_ne_zero 4 hg3

private def tauEntryCodeT03 (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

private theorem tauMat_const_eq_codeT03 (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ v) i r col =
      match tauEntryCodeT03 i r col with
      | none => 0
      | some none => 1
      | some (some s) => v s := by
  unfold tauMat tauEntryCodeT03
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

private def colSpecAuxT03 (i : Fin 5) (col : Fin 26) :
    List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCodeT03 i r col with
    | none => colSpecAuxT03 i col rs
    | some code => (r, code) :: colSpecAuxT03 i col rs

private def colSpecT03 (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  colSpecAuxT03 i col (List.finRange 15)

private def evalColT03 (U v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: ts => U r + evalColT03 U v ts
  | (r, some s) :: ts => U r * v s + evalColT03 U v ts

private theorem list_sum_col_eq_evalColT03 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    ∀ rs : List (Fin 15),
      (rs.map fun r ↦ U r * tauMat (fun _ ↦ v) i r col).sum =
        evalColT03 U v (colSpecAuxT03 i col rs)
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, colSpecAuxT03,
      list_sum_col_eq_evalColT03 U v i col rs]
    rw [tauMat_const_eq_codeT03]
    cases tauEntryCodeT03 i r col with
    | none => simp
    | some code =>
      cases code with
      | none => simp [evalColT03]
      | some s => simp [evalColT03]

private theorem sum_col_eq_evalColT03 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : colSpecT03 i col = spec) :
    ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = evalColT03 U v spec := by
  rw [← hspec, colSpecT03, ← list_sum_col_eq_evalColT03 U v i col (List.finRange 15)]
  rw [← Fin.sum_univ_def]

/-! ### Section 2: General Dual Pencils Lemma (`exists_left_eigenvector_of_proper_kerImgClosure`) -/

/-- **Dual Pencils Lemma:** Over an algebraically closed field `K`, if `E := kerImgClosure S Q b`
is a proper subspace of `{w : Vertex 4 → K | w top4V = 0}`, and `i, j ∈ S` with face `i`
surjective, then there exist a nonzero covector `U : Fin 15 → K` and an eigenvalue `lam : K` such
that `U^T · T_j = lam • (U^T · T_i)` on every column `col : Fin 26`. -/
theorem exists_left_eigenvector_of_proper_kerImgClosure [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat G m *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hproper : ¬ ∀ w : Vertex 4 → K, w top4V = 0 → w ∈ kerImgClosure S Q b) :
    ∃ (U : Fin 15 → K) (lam : K), U ≠ 0 ∧
      ∀ col : Fin 26,
        ∑ r : Fin 15, U r * tauMat G j r col = lam * ∑ r : Fin 15, U r * tauMat G i r col := by
  classical
  set E := kerImgClosure S Q b
  have hlift {η : Vertex 5 → K} (hη : tauUp Q b η i ∈ E) : tauUp Q b η j ∈ E := by
    obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
    exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
      rw [kerImgStep]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj
        (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨η, hn, rfl⟩))))⟩
  -- Pull `E` back along `embedV4` to `E15 ≤ (Fin 15 → K)`:
  let E15 : Submodule K (Fin 15 → K) :=
    { carrier := {w | embedV4 w ∈ E}
      zero_mem' := by change embedV4 0 ∈ E; rw [embedV4_zero]; exact E.zero_mem
      add_mem' := fun {u w} hu hw ↦ by change embedV4 (u + w) ∈ E; rw [embedV4_add]; exact E.add_mem hu hw
      smul_mem' := fun α {w} hw ↦ by change embedV4 (α • w) ∈ E; rw [embedV4_smul]; exact E.smul_mem α hw }
  -- Dual annihilator `Vsub ≤ (Fin 15 → K)` of `E15`:
  let Vsub : Submodule K (Fin 15 → K) :=
    { carrier := {U | ∀ w ∈ E15, ∑ r : Fin 15, U r * w r = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun {U₁ U₂} h₁ h₂ w hw ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁ w hw, h₂ w hw, add_zero]
      smul_mem' := fun α {U} hU w hw ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hU w hw, mul_zero] }
  -- `Vsub` is nontrivial because `hproper` gives `w₀ ∉ E15`:
  have hVsub_nontriv : Nontrivial Vsub := by
    push Not at hproper
    obtain ⟨w₀, hw₀_top, hw₀_not⟩ := hproper
    let w₀15 : Fin 15 → K := restrictV4 w₀
    have hw₀15_not : w₀15 ∉ E15 := fun hmem ↦ hw₀_not (by rwa [← embedV4_restrictV4 hw₀_top])
    let q₀ : (Fin 15 → K) ⧸ E15 := E15.mkQ w₀15
    have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hw₀15_not ((Submodule.Quotient.mk_eq_zero E15).mp h0)
    let L : Submodule K ((Fin 15 → K) ⧸ E15) := K ∙ q₀
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl L
    let proj : ((Fin 15 → K) ⧸ E15) →ₗ[K] L := L.linearProjOfIsCompl C hC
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
    have hU₀_ne : U₀ ≠ 0 := by
      intro h0
      have h1 : ψ w₀15 = 1 := by
        simp only [ψ, LinearMap.comp_apply]
        have hproj : proj q₀ = ⟨q₀, Submodule.mem_span_singleton_self q₀⟩ := by
          exact Submodule.linearProjOfIsCompl_apply_left hC ⟨q₀, Submodule.mem_span_singleton_self q₀⟩
        change fL (proj q₀) = 1
        rw [hproj]
        have hto : (LinearEquiv.toSpanNonzeroSingleton K ((Fin 15 → K) ⧸ E15) q₀ hq₀_ne) (1 : K) =
            ⟨q₀, Submodule.mem_span_singleton_self q₀⟩ := by
          ext; simp [LinearEquiv.toSpanNonzeroSingleton]
        rw [← hto]; exact (LinearEquiv.toSpanNonzeroSingleton K ((Fin 15 → K) ⧸ E15) q₀ hq₀_ne).symm_apply_apply 1
      have h2 := hψ_eq w₀15
      rw [h0, h1] at h2
      simp at h2
    exact ⟨⟨⟨U₀, hU₀_mem⟩, 0, fun h ↦ hU₀_ne (congrArg Subtype.val h)⟩⟩
  -- Pick right-inverse basis preimages `ηB r` with `tauMat G i *ᵥ restrictV5 (ηB r) = Pi.single r 1`:
  have hexB (r₀ : Fin 15) : ∃ η : Vertex 5 → K, tauMat G i *ᵥ restrictV5 η = Pi.single r₀ 1 := by
    obtain ⟨η, hη⟩ := hsurj_i (Pi.single (v4Low r₀) 1)
    refine ⟨η, funext fun r ↦ ?_⟩
    rw [← hG η i, restrictV4, hη (v4Low r) (v4Low_ne_top r)]
    by_cases hrr : r = r₀
    · subst hrr; simp
    · simp [Pi.single_eq_of_ne hrr, Pi.single_eq_of_ne (fun h ↦ hrr (v4Low_injective h))]
  choose ηB hηB using hexB
  -- Left-multiplication by `tauMat G i` is injective:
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
  -- Dual push map `Φ : Vsub →ₗ[K] Vsub` satisfying `Φ(U)^T · T_i = U^T · T_j`:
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
  haveI : Nontrivial Vsub := hVsub_nontriv
  obtain ⟨lam, hlam_ev⟩ := Module.End.exists_eigenvalue Φ
  obtain ⟨U, hU_mem, hU_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam_ev
  have hΦU : Φ U = lam • U := Module.End.mem_eigenspace_iff.mp hU_mem
  refine ⟨U.1, lam, fun h0 ↦ hU_ne (Subtype.ext h0), fun col ↦ ?_⟩
  have h1 := hpush_spec U.2 col
  have h2 (r : Fin 15) : pushFun U.1 r = lam * U.1 r := congrFun (congrArg Subtype.val hΦU) r
  simp_rw [h2, mul_assoc, ← Finset.mul_sum] at h1
  exact h1.symm

/-! ### Section 3: Exact Minimal Bézout Certificates for `Pc` and `Pa` Mod `lam ^ 7 - μ ^ 3` -/

/-- Exact finite homogeneous degeneracy locus in `(g₀, g₃)` for `{0, 3}` on `S = {0, 4}`:
every factor corresponds to an actual `dim(kerImgClosure {0, 4}) ≤ 14` ratio `g₃ / g₀`. -/
def two03BadG (g₀ g₃ : K) : Prop :=
  g₀ = g₃ ∨ g₀ + g₃ = 0 ∨ g₀ ^ 2 + g₀ * g₃ + g₃ ^ 2 = 0 ∨
  g₀ ^ 6 - g₀ ^ 3 * g₃ ^ 3 + g₃ ^ 6 = 0 ∨
  g₀ ^ 4 + g₀ ^ 3 * g₃ + g₀ ^ 2 * g₃ ^ 2 + g₀ * g₃ ^ 3 + g₃ ^ 4 = 0 ∨
  g₃ ^ 8 - 20 * g₀ * g₃ ^ 7 + 136 * g₀ ^ 2 * g₃ ^ 6 - 187 * g₀ ^ 3 * g₃ ^ 5 +
    157 * g₀ ^ 4 * g₃ ^ 4 - 187 * g₀ ^ 5 * g₃ ^ 3 + 136 * g₀ ^ 6 * g₃ ^ 2 -
    20 * g₀ ^ 7 * g₃ + g₀ ^ 8 = 0

private theorem bezout_deg6_deg7 (lam μ A₀ A₁ A₂ A₃ A₄ A₅ A₆ B₀ B₁ B₂ B₃ B₄ B₅
    P₀ P₁ P₂ P₃ P₄ P₅ P₆ R : K)
    (h0 : A₀ * P₀ - B₀ * μ ^ 3 = R)
    (h1 : A₀ * P₁ + A₁ * P₀ - B₁ * μ ^ 3 = 0)
    (h2 : A₀ * P₂ + A₁ * P₁ + A₂ * P₀ - B₂ * μ ^ 3 = 0)
    (h3 : A₀ * P₃ + A₁ * P₂ + A₂ * P₁ + A₃ * P₀ - B₃ * μ ^ 3 = 0)
    (h4 : A₀ * P₄ + A₁ * P₃ + A₂ * P₂ + A₃ * P₁ + A₄ * P₀ - B₄ * μ ^ 3 = 0)
    (h5 : A₀ * P₅ + A₁ * P₄ + A₂ * P₃ + A₃ * P₂ + A₄ * P₁ + A₅ * P₀ - B₅ * μ ^ 3 = 0)
    (h6 : A₀ * P₆ + A₁ * P₅ + A₂ * P₄ + A₃ * P₃ + A₄ * P₂ + A₅ * P₁ + A₆ * P₀ = 0)
    (h7 : A₁ * P₆ + A₂ * P₅ + A₃ * P₄ + A₄ * P₃ + A₅ * P₂ + A₆ * P₁ + B₀ = 0)
    (h8 : A₂ * P₆ + A₃ * P₅ + A₄ * P₄ + A₅ * P₃ + A₆ * P₂ + B₁ = 0)
    (h9 : A₃ * P₆ + A₄ * P₅ + A₅ * P₄ + A₆ * P₃ + B₂ = 0)
    (h10 : A₄ * P₆ + A₅ * P₅ + A₆ * P₄ + B₃ = 0)
    (h11 : A₅ * P₆ + A₆ * P₅ + B₄ = 0)
    (h12 : A₆ * P₆ + B₅ = 0) :
    (A₀ + A₁ * lam + A₂ * lam ^ 2 + A₃ * lam ^ 3 + A₄ * lam ^ 4 + A₅ * lam ^ 5 + A₆ * lam ^ 6) *
      (P₀ + P₁ * lam + P₂ * lam ^ 2 + P₃ * lam ^ 3 + P₄ * lam ^ 4 + P₅ * lam ^ 5 + P₆ * lam ^ 6) +
    (B₀ + B₁ * lam + B₂ * lam ^ 2 + B₃ * lam ^ 3 + B₄ * lam ^ 4 + B₅ * lam ^ 5) *
      (lam ^ 7 - μ ^ 3) = R := by
  linear_combination h0 + lam * h1 + lam ^ 2 * h2 + lam ^ 3 * h3 + lam ^ 4 * h4 + lam ^ 5 * h5 +
    lam ^ 6 * h6 + lam ^ 7 * h7 + lam ^ 8 * h8 + lam ^ 9 * h9 + lam ^ 10 * h10 + lam ^ 11 * h11 +
    lam ^ 12 * h12

private theorem pc_ne_zero_of_lam7_eq_mu3 {lam μ : K}
    (hF : lam ^ 7 - μ ^ 3 = 0)
    (hμ0 : μ ≠ 0) (hμ1 : μ - 1 ≠ 0) (hμm1 : μ + 1 ≠ 0)
    (hμ6 : μ ^ 6 - μ ^ 3 + 1 ≠ 0) (hμ5 : μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1 ≠ 0) :
    (μ ^ 4 + μ ^ 3) + (-μ ^ 4 - μ ^ 3) * lam + μ ^ 2 * lam ^ 2 + μ ^ 2 * lam ^ 5 +
      (-μ - 1) * lam ^ 6 ≠ 0 := by
  intro hP
  let A₀ : K := -μ ^ 12 - μ ^ 11 - 2 * μ ^ 10 - 3 * μ ^ 9 + μ ^ 8 + 5 * μ ^ 7 + μ ^ 6 - 3 * μ ^ 5 - 2 * μ ^ 4 - μ ^ 3 - μ ^ 2
  let A₁ : K := -2 * μ ^ 11 - 3 * μ ^ 10 - μ ^ 9 + 3 * μ ^ 8 + 2 * μ ^ 7 - 2 * μ ^ 6 - 2 * μ ^ 5 + μ ^ 4 - 2 * μ ^ 2 - μ
  let A₂ : K := -2 * μ ^ 11 - 2 * μ ^ 10 + μ ^ 9 + μ ^ 8 - 2 * μ ^ 7 - 2 * μ ^ 6 + 2 * μ ^ 5 + 2 * μ ^ 4 - μ ^ 3 - 3 * μ ^ 2 - μ
  let A₃ : K := -μ ^ 11 - μ ^ 10 - 2 * μ ^ 8 - 3 * μ ^ 7 + 2 * μ ^ 6 + 4 * μ ^ 5 - 3 * μ ^ 3 - 2 * μ ^ 2 - μ
  let A₄ : K := -μ ^ 10 - 2 * μ ^ 9 - 3 * μ ^ 8 + 4 * μ ^ 6 + 2 * μ ^ 5 - 3 * μ ^ 4 - 2 * μ ^ 3 - μ - 1
  let A₅ : K := -μ ^ 10 - 3 * μ ^ 9 - μ ^ 8 + 2 * μ ^ 7 + 2 * μ ^ 6 - 2 * μ ^ 5 - 2 * μ ^ 4 + μ ^ 3 + μ ^ 2 - 2 * μ - 2
  let A₆ : K := -μ ^ 10 - 2 * μ ^ 9 + μ ^ 7 - 2 * μ ^ 6 - 2 * μ ^ 5 + 2 * μ ^ 4 + 3 * μ ^ 3 - μ ^ 2 - 3 * μ - 2
  let B₀ : K := -μ ^ 14 - μ ^ 13 - μ ^ 12 - 2 * μ ^ 11 - 5 * μ ^ 10 - 2 * μ ^ 9 + 5 * μ ^ 8 + 5 * μ ^ 7 - 2 * μ ^ 6 - 5 * μ ^ 5 - 2 * μ ^ 4 - μ ^ 3 - μ ^ 2 - μ
  let B₁ : K := μ ^ 13 - 2 * μ ^ 11 + μ ^ 10 + 4 * μ ^ 9 - μ ^ 8 - 6 * μ ^ 7 - 2 * μ ^ 6 + 4 * μ ^ 5 + 4 * μ ^ 4 - 2 * μ ^ 2 - μ
  let B₂ : K := 2 * μ ^ 10 - 2 * μ ^ 9 - 9 * μ ^ 8 - 3 * μ ^ 7 + 9 * μ ^ 6 + 6 * μ ^ 5 - 3 * μ ^ 4 - 4 * μ ^ 3 - 2 * μ ^ 2 - μ
  let B₃ : K := μ ^ 12 + 2 * μ ^ 11 - 2 * μ ^ 10 - 7 * μ ^ 9 - 5 * μ ^ 8 + 6 * μ ^ 7 + 8 * μ ^ 6 - 2 * μ ^ 5 - 6 * μ ^ 4 + μ ^ 2 - 2 * μ - 1
  let B₄ : K := μ ^ 12 + μ ^ 11 - 4 * μ ^ 10 - 5 * μ ^ 9 + 3 * μ ^ 8 + 6 * μ ^ 7 - 2 * μ ^ 6 - 7 * μ ^ 5 + 5 * μ ^ 3 + μ ^ 2 - 4 * μ - 2
  let B₅ : K := -μ ^ 11 - 3 * μ ^ 10 - 2 * μ ^ 9 + μ ^ 8 - μ ^ 7 - 4 * μ ^ 6 + 5 * μ ^ 4 + 2 * μ ^ 3 - 4 * μ ^ 2 - 5 * μ - 2
  let R : K := μ ^ 4 * (μ - 1) ^ 2 * (μ + 1) * (μ ^ 6 - μ ^ 3 + 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1)
  have hbez := bezout_deg6_deg7 lam μ A₀ A₁ A₂ A₃ A₄ A₅ A₆ B₀ B₁ B₂ B₃ B₄ B₅
    (μ ^ 4 + μ ^ 3) (-μ ^ 4 - μ ^ 3) (μ ^ 2) 0 0 (μ ^ 2) (-μ - 1) R
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  have hP' : (μ ^ 4 + μ ^ 3) + (-μ ^ 4 - μ ^ 3) * lam + μ ^ 2 * lam ^ 2 + 0 * lam ^ 3 +
      0 * lam ^ 4 + μ ^ 2 * lam ^ 5 + (-μ - 1) * lam ^ 6 = 0 := by linear_combination hP
  rw [hP', hF, mul_zero, mul_zero, add_zero] at hbez
  have hR_ne : R ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hμ0) (pow_ne_zero 2 hμ1)) hμm1) hμ6) hμ5
  exact hR_ne hbez.symm

private theorem pa_ne_zero_of_lam7_eq_mu3 {lam μ : K}
    (hF : lam ^ 7 - μ ^ 3 = 0)
    (hμ0 : μ ≠ 0) (hμ1 : μ - 1 ≠ 0) (hμm1 : μ + 1 ≠ 0)
    (hμ5 : μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1 ≠ 0)
    (hμ8 : μ ^ 8 - 20 * μ ^ 7 + 136 * μ ^ 6 - 187 * μ ^ 5 + 157 * μ ^ 4 -
      187 * μ ^ 3 + 136 * μ ^ 2 - 20 * μ + 1 ≠ 0) :
    μ ^ 3 + (-μ ^ 4 + μ ^ 3 - μ ^ 2) * lam + (μ ^ 4 - 3 * μ ^ 3 - 3 * μ ^ 2 + μ) * lam ^ 2 +
      (-μ ^ 3 + μ ^ 2 - μ) * lam ^ 3 + μ ^ 2 * lam ^ 4 + (-2 * μ ^ 2 + 3 * μ + 1) * lam ^ 5 +
      (μ ^ 2 + 3 * μ - 2) * lam ^ 6 ≠ 0 := by
  intro hP
  let A₀ : K := 5 * μ ^ 19 - 43 * μ ^ 18 + 190 * μ ^ 17 + 67 * μ ^ 16 - 515 * μ ^ 15 + 706 * μ ^ 14 + 182 * μ ^ 13 - 356 * μ ^ 12 - 496 * μ ^ 11 + 61 * μ ^ 10 + 923 * μ ^ 9 - 606 * μ ^ 8 - 16 * μ ^ 7 + 247 * μ ^ 6 - 15 * μ ^ 5 + 11 * μ ^ 4 - 2 * μ ^ 3
  let A₁ : K := -2 * μ ^ 18 + 135 * μ ^ 17 - 283 * μ ^ 16 + 343 * μ ^ 15 + 182 * μ ^ 14 + 93 * μ ^ 13 - 581 * μ ^ 12 - 269 * μ ^ 11 + 1194 * μ ^ 10 - 601 * μ ^ 9 - 286 * μ ^ 8 + 265 * μ ^ 7 + 83 * μ ^ 6 + 108 * μ ^ 5 - 50 * μ ^ 4 + 13 * μ ^ 3 - μ ^ 2
  let A₂ : K := -μ ^ 19 + 13 * μ ^ 18 - 50 * μ ^ 17 + 108 * μ ^ 16 + 83 * μ ^ 15 + 265 * μ ^ 14 - 286 * μ ^ 13 - 601 * μ ^ 12 + 1194 * μ ^ 11 - 269 * μ ^ 10 - 581 * μ ^ 9 + 93 * μ ^ 8 + 182 * μ ^ 7 + 343 * μ ^ 6 - 283 * μ ^ 5 + 135 * μ ^ 4 - 2 * μ ^ 3
  let A₃ : K := -2 * μ ^ 18 + 11 * μ ^ 17 - 15 * μ ^ 16 + 247 * μ ^ 15 - 16 * μ ^ 14 - 606 * μ ^ 13 + 923 * μ ^ 12 + 61 * μ ^ 11 - 496 * μ ^ 10 - 356 * μ ^ 9 + 182 * μ ^ 8 + 706 * μ ^ 7 - 515 * μ ^ 6 + 67 * μ ^ 5 + 190 * μ ^ 4 - 43 * μ ^ 3 + 5 * μ ^ 2
  let A₄ : K := μ ^ 18 - 21 * μ ^ 17 + 74 * μ ^ 16 + 143 * μ ^ 15 - 426 * μ ^ 14 + 530 * μ ^ 13 + 185 * μ ^ 12 - 96 * μ ^ 11 - 622 * μ ^ 10 - 50 * μ ^ 9 + 1052 * μ ^ 8 - 611 * μ ^ 7 - 162 * μ ^ 6 + 297 * μ ^ 5 + 7 * μ ^ 4 + 62 * μ ^ 3 - 22 * μ ^ 2 + 2 * μ
  let A₅ : K := μ ^ 18 - 17 * μ ^ 17 + 94 * μ ^ 16 - 173 * μ ^ 15 + 224 * μ ^ 14 + 124 * μ ^ 13 + 230 * μ ^ 12 - 489 * μ ^ 11 - 421 * μ ^ 10 + 1197 * μ ^ 9 - 421 * μ ^ 8 - 489 * μ ^ 7 + 230 * μ ^ 6 + 124 * μ ^ 5 + 224 * μ ^ 4 - 173 * μ ^ 3 + 94 * μ ^ 2 - 17 * μ + 1
  let A₆ : K := 2 * μ ^ 17 - 22 * μ ^ 16 + 62 * μ ^ 15 + 7 * μ ^ 14 + 297 * μ ^ 13 - 162 * μ ^ 12 - 611 * μ ^ 11 + 1052 * μ ^ 10 - 50 * μ ^ 9 - 622 * μ ^ 8 - 96 * μ ^ 7 + 185 * μ ^ 6 + 530 * μ ^ 5 - 426 * μ ^ 4 + 143 * μ ^ 3 + 74 * μ ^ 2 - 21 * μ + 1
  let B₀ : K := -μ ^ 22 + 21 * μ ^ 21 - 155 * μ ^ 20 + 307 * μ ^ 19 - 231 * μ ^ 18 + 213 * μ ^ 17 + 46 * μ ^ 16 - 393 * μ ^ 15 + 404 * μ ^ 14 + 403 * μ ^ 13 - 378 * μ ^ 12 - 518 * μ ^ 11 + 282 * μ ^ 10 + 621 * μ ^ 9 - 484 * μ ^ 8 - 37 * μ ^ 7 + 270 * μ ^ 6 - 203 * μ ^ 5 + 313 * μ ^ 4 - 157 * μ ^ 3 + 21 * μ ^ 2 - μ
  let B₁ : K := -5 * μ ^ 20 + 48 * μ ^ 19 - 240 * μ ^ 18 + 301 * μ ^ 17 + 109 * μ ^ 16 - 945 * μ ^ 15 + 1221 * μ ^ 14 - 75 * μ ^ 13 - 623 * μ ^ 12 - 470 * μ ^ 11 + 828 * μ ^ 10 + 867 * μ ^ 9 - 1799 * μ ^ 8 + 608 * μ ^ 7 + 361 * μ ^ 6 - 165 * μ ^ 5 - 22 * μ ^ 4 + μ ^ 2
  let B₂ : K := 5 * μ ^ 20 - 57 * μ ^ 19 + 180 * μ ^ 18 + μ ^ 17 - 1982 * μ ^ 16 + 2767 * μ ^ 15 - 313 * μ ^ 14 - 3329 * μ ^ 13 - 274 * μ ^ 12 + 3111 * μ ^ 11 + 3667 * μ ^ 10 - 6144 * μ ^ 9 - 763 * μ ^ 8 + 3686 * μ ^ 7 - 1261 * μ ^ 6 - 909 * μ ^ 5 + 221 * μ ^ 4 + 20 * μ ^ 3 + 3 * μ ^ 2 - μ
  let B₃ : K := μ ^ 20 - 21 * μ ^ 19 + 251 * μ ^ 18 - 1080 * μ ^ 17 + 1011 * μ ^ 16 + 486 * μ ^ 15 - 2601 * μ ^ 14 - 580 * μ ^ 13 + 623 * μ ^ 12 + 5920 * μ ^ 11 - 5536 * μ ^ 10 - 3461 * μ ^ 9 + 6262 * μ ^ 8 - 1516 * μ ^ 7 - 950 * μ ^ 6 - 774 * μ ^ 5 + 259 * μ ^ 4 + 66 * μ ^ 3 - 92 * μ ^ 2 + 18 * μ - 1
  let B₄ : K := -μ ^ 20 + 18 * μ ^ 19 - 91 * μ ^ 18 + 45 * μ ^ 17 + 333 * μ ^ 16 - 631 * μ ^ 15 - 1376 * μ ^ 14 - 986 * μ ^ 13 + 6447 * μ ^ 12 - 3557 * μ ^ 11 - 6158 * μ ^ 10 + 5870 * μ ^ 9 + 1675 * μ ^ 8 - 1191 * μ ^ 7 - 2763 * μ ^ 6 + 783 * μ ^ 5 + 1018 * μ ^ 4 - 1018 * μ ^ 3 + 229 * μ ^ 2 - 19 * μ + 1
  let B₅ : K := -2 * μ ^ 19 + 16 * μ ^ 18 + 8 * μ ^ 17 - 237 * μ ^ 16 - 194 * μ ^ 15 - 715 * μ ^ 14 + 1691 * μ ^ 13 + 457 * μ ^ 12 - 4328 * μ ^ 11 + 2876 * μ ^ 10 + 1862 * μ ^ 9 - 1141 * μ ^ 8 - 1277 * μ ^ 7 - 794 * μ ^ 6 + 2195 * μ ^ 5 - 1355 * μ ^ 4 + 85 * μ ^ 3 + 210 * μ ^ 2 - 45 * μ + 2
  let R : K := μ ^ 4 * (μ - 1) ^ 4 * (μ + 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) ^ 2 *
    (μ ^ 8 - 20 * μ ^ 7 + 136 * μ ^ 6 - 187 * μ ^ 5 + 157 * μ ^ 4 - 187 * μ ^ 3 + 136 * μ ^ 2 - 20 * μ + 1)
  have hbez := bezout_deg6_deg7 lam μ A₀ A₁ A₂ A₃ A₄ A₅ A₆ B₀ B₁ B₂ B₃ B₄ B₅
    (μ ^ 3) (-μ ^ 4 + μ ^ 3 - μ ^ 2) (μ ^ 4 - 3 * μ ^ 3 - 3 * μ ^ 2 + μ)
    (-μ ^ 3 + μ ^ 2 - μ) (μ ^ 2) (-2 * μ ^ 2 + 3 * μ + 1) (μ ^ 2 + 3 * μ - 2) R
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
    (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
  rw [hP, hF, mul_zero, mul_zero, add_zero] at hbez
  have hR_ne : R ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hμ0) (pow_ne_zero 4 hμ1)) hμm1) (pow_ne_zero 2 hμ5)) hμ8
  exact hR_ne hbez.symm

/-! ### Section 4: Master Certificate Theorem for `{0, 3}` -/

set_option maxHeartbeats 800000 in
/-- **Dual-Pencil Closure of `{0, 3}` (`g 1 = 0, g 2 = 0, g 0 ≠ 0, g 3 ≠ 0`) off `two03BadG`:**
discharges ALL 761 generic non-survivor supports of `{0, 3}` directly from
`S2ZClosureBlockedPerturbed Q` on `S = {0, 4}`, leaving ONLY the two survivor branches
`(c 0 = c 3 = a 0 = a 1 = a 3 = a 4 = a 5 = 0)` and
`(c 1 = c 2 = a 0 = a 2 = a 5 = 0 ∧ a 1 = a 4)`. -/
theorem two03_on_special_locus_of_s2ZClosureBlockedPerturbed [IsAlgClosed K]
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
    two03BadG (g 0) (g 3) ∨
    (c 0 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
    (c 1 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 2 = 0 ∧ a 5 = 0 ∧ a 1 = a 4) := by
  by_cases hbad : two03BadG (g 0) (g 3)
  · exact Or.inl hbad
  · right
    -- Unpack all 6 non-degeneracy conditions in `μ := g 3 / g 0`:
    let μ : K := g 3 / g 0
    have hg3_eq : g 3 = μ * g 0 := (div_mul_cancel₀ (g 3) hg0).symm
    have hμ0 : μ ≠ 0 := div_ne_zero hg3 hg0
    have hμ1 : μ - 1 ≠ 0 := by
      intro h; apply hbad; left
      have : g 3 = g 0 := by rw [hg3_eq, sub_eq_zero.mp h, one_mul]
      exact this.symm
    have hμm1 : μ + 1 ≠ 0 := by
      intro h; apply hbad; right; left
      have : g 0 + g 3 = g 0 * (μ + 1) := by rw [hg3_eq]; ring
      rw [this, h, mul_zero]
    have hμ3 : μ ^ 2 + μ + 1 ≠ 0 := by
      intro h; apply hbad; right; right; left
      have : g 0 ^ 2 + g 0 * g 3 + g 3 ^ 2 = g 0 ^ 2 * (μ ^ 2 + μ + 1) := by rw [hg3_eq]; ring
      rw [this, h, mul_zero]
    have hμ6 : μ ^ 6 - μ ^ 3 + 1 ≠ 0 := by
      intro h; apply hbad; right; right; right; left
      have : g 0 ^ 6 - g 0 ^ 3 * g 3 ^ 3 + g 3 ^ 6 = g 0 ^ 6 * (μ ^ 6 - μ ^ 3 + 1) := by
        rw [hg3_eq]; ring
      rw [this, h, mul_zero]
    have hμ5 : μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1 ≠ 0 := by
      intro h; apply hbad; right; right; right; right; left
      have : g 0 ^ 4 + g 0 ^ 3 * g 3 + g 0 ^ 2 * g 3 ^ 2 + g 0 * g 3 ^ 3 + g 3 ^ 4 =
          g 0 ^ 4 * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) := by rw [hg3_eq]; ring
      rw [this, h, mul_zero]
    have hμ8 : μ ^ 8 - 20 * μ ^ 7 + 136 * μ ^ 6 - 187 * μ ^ 5 + 157 * μ ^ 4 -
        187 * μ ^ 3 + 136 * μ ^ 2 - 20 * μ + 1 ≠ 0 := by
      intro h; apply hbad; right; right; right; right; right
      have : g 3 ^ 8 - 20 * g 0 * g 3 ^ 7 + 136 * g 0 ^ 2 * g 3 ^ 6 - 187 * g 0 ^ 3 * g 3 ^ 5 +
          157 * g 0 ^ 4 * g 3 ^ 4 - 187 * g 0 ^ 5 * g 3 ^ 3 + 136 * g 0 ^ 6 * g 3 ^ 2 -
          20 * g 0 ^ 7 * g 3 + g 0 ^ 8 =
          g 0 ^ 8 * (μ ^ 8 - 20 * μ ^ 7 + 136 * μ ^ 6 - 187 * μ ^ 5 + 157 * μ ^ 4 -
            187 * μ ^ 3 + 136 * μ ^ 2 - 20 * μ + 1) := by rw [hg3_eq]; ring
      rw [this, h, mul_zero]
    -- Apply Dual Pencils Lemma on `S = {0, 4}`:
    have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
        tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 hW123
    let S04 : Finset (Fin 5) := {0, 4}
    have hsurj0 := surj_face0_t03 hG hg0
    have hsurj4 := surj_face4_t03 hG hg3
    have hSURJ : ∀ i ∈ S04, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
      intro i hi
      fin_cases i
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
    -- Helper to unpack `hrel col` via `decide`:
    have unpack (col : Fin 26) (s4 s0 : List (Fin 15 × Option (Fin 15)))
        (h4 : colSpecT03 4 col = s4) (h0 : colSpecT03 0 col = s0) :
        evalColT03 U (cagVec c a g) s4 = lam * evalColT03 U (cagVec c a g) s0 := by
      have h := hrel col
      rw [sum_col_eq_evalColT03 U (cagVec c a g) 4 col s4 h4,
        sum_col_eq_evalColT03 U (cagVec c a g) 0 col s0 h0] at h
      exact h
    -- Extract all 10 pure-`g` equations (`cols 16..25`):
    have eq16 : U 14 * (μ * g 0) = lam * (U 10 + U 13 * (μ * g 0) + U 14 * (μ * g 0)) := by
      have h := unpack 16 [(14, some 14)] [(10, none), (13, some 14), (14, some 14)] (by decide) (by decide)
      simp only [evalColT03, cagVec, hg3_eq, add_zero] at h; linear_combination h
    have eq17 : U 13 * (μ * g 0) = lam * (U 9 + U 12 * (μ * g 0)) := by
      have h := unpack 17 [(13, some 14)] [(9, none), (12, some 14), (14, some 13)] (by decide) (by decide)
      simp only [evalColT03, cagVec, hg2, hg3_eq, mul_zero, add_zero] at h; linear_combination h
    have eq18 : U 10 = lam * U 8 := by
      have h := unpack 18 [(10, none), (13, some 13), (14, some 13)] [(8, none), (12, some 13), (13, some 13)] (by decide) (by decide)
      simp only [evalColT03, cagVec, hg2, mul_zero, add_zero] at h; linear_combination h
    have eq19 : U 12 * (μ * g 0) = lam * (U 7 + U 11 * (μ * g 0)) := by
      have h := unpack 19 [(12, some 14)] [(7, none), (11, some 14), (14, some 12)] (by decide) (by decide)
      simp only [evalColT03, cagVec, hg1, hg3_eq, mul_zero, add_zero] at h; linear_combination h
    have eq20 : U 9 = lam * U 6 := by
      have h := unpack 20 [(9, none), (12, some 13), (14, some 12)] [(6, none), (11, some 13), (13, some 12)] (by decide) (by decide)
      simp only [evalColT03, cagVec, hg1, hg2, mul_zero, add_zero] at h; linear_combination h
    have eq21 : U 8 = lam * U 5 := by
      have h := unpack 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] (by decide) (by decide)
      simp only [evalColT03, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
    have eq22 : U 11 * (μ * g 0) = lam * (U 14 * g 0) := by
      have h := unpack 22 [(11, some 14)] [(14, some 11)] (by decide) (by decide)
      simp only [evalColT03, cagVec, hg3_eq, add_zero] at h; linear_combination h
    have eq23 : U 7 + U 14 * g 0 = lam * (U 13 * g 0) := by
      have h := unpack 23 [(7, none), (11, some 13), (14, some 11)] [(13, some 11)] (by decide) (by decide)
      simp only [evalColT03, cagVec, hg2, mul_zero, add_zero] at h; linear_combination h
    have eq24 : U 6 + U 13 * g 0 = lam * (U 12 * g 0) := by
      have h := unpack 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] (by decide) (by decide)
      simp only [evalColT03, cagVec, hg1, mul_zero, add_zero] at h; linear_combination h
    have eq25 : U 5 + U 11 * g 0 + U 12 * g 0 = lam * (U 11 * g 0) := by
      have h := unpack 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    -- Extract all 15 `(c, a)` column equations (`cols 1..15`):
    have eq1 : (U 12 + U 13 + U 14) * c 0 = lam * (U 0 + (U 11 + U 12 + U 13 + U 14) * c 0) := by
      have h := unpack 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq2 : U 11 * c 0 + (U 13 + U 14) * c 1 = lam * ((U 12 + U 13 + U 14) * c 1) := by
      have h := unpack 2 [(11, some 1), (13, some 2), (14, some 2)] [(12, some 2), (13, some 2), (14, some 2)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq3 : (U 11 + U 12) * c 1 + U 14 * c 2 = lam * (U 11 * c 1 + (U 13 + U 14) * c 2) := by
      have h := unpack 3 [(11, some 2), (12, some 2), (14, some 3)] [(11, some 2), (13, some 3), (14, some 3)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq4 : (U 11 + U 12 + U 13) * c 2 = lam * ((U 11 + U 12) * c 2 + U 14 * c 3) := by
      have h := unpack 4 [(11, some 3), (12, some 3), (13, some 3)] [(11, some 3), (12, some 3), (14, some 4)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq5 : U 0 + (U 11 + U 12 + U 13 + U 14) * c 3 = lam * ((U 11 + U 12 + U 13) * c 3) := by
      have h := unpack 5 [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)] [(11, some 4), (12, some 4), (13, some 4)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq6 : (U 13 + U 14) * a 5 = lam * (U 1 + (U 12 + U 13 + U 14) * a 5) := by
      have h := unpack 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq7 : U 12 * a 5 + U 14 * a 4 = lam * (U 2 + U 11 * a 5 + (U 13 + U 14) * a 4) := by
      have h := unpack 7 [(12, some 10), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq8 : (U 12 + U 13) * a 4 = lam * (U 3 + (U 11 + U 12) * a 4 + U 14 * a 3) := by
      have h := unpack 8 [(12, some 9), (13, some 9)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq9 : U 1 + (U 12 + U 13 + U 14) * a 3 = lam * (U 4 + (U 11 + U 12 + U 13) * a 3) := by
      have h := unpack 9 [(1, none), (12, some 8), (13, some 8), (14, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq10 : U 11 * a 5 + U 14 * a 2 = lam * ((U 13 + U 14) * a 2) := by
      have h := unpack 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq11 : U 11 * a 4 + U 13 * a 2 = lam * (U 12 * a 2 + U 14 * a 1) := by
      have h := unpack 11 [(11, some 9), (13, some 7)] [(12, some 7), (14, some 6)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq12 : U 2 + U 11 * a 3 + (U 13 + U 14) * a 1 = lam * ((U 12 + U 13) * a 1) := by
      have h := unpack 12 [(2, none), (11, some 8), (13, some 6), (14, some 6)] [(12, some 6), (13, some 6)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq13 : (U 11 + U 12) * a 2 = lam * (U 11 * a 2 + U 14 * a 0) := by
      have h := unpack 13 [(11, some 7), (12, some 7)] [(11, some 7), (14, some 5)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq14 : U 3 + (U 11 + U 12) * a 1 + U 14 * a 0 = lam * (U 11 * a 1 + U 13 * a 0) := by
      have h := unpack 14 [(3, none), (11, some 6), (12, some 6), (14, some 5)] [(11, some 6), (13, some 5)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    have eq15 : U 4 + (U 11 + U 12 + U 13) * a 0 = lam * ((U 11 + U 12) * a 0) := by
      have h := unpack 15 [(4, none), (11, some 5), (12, some 5), (13, some 5)] [(11, some 5), (12, some 5)] (by decide) (by decide)
      simp only [evalColT03, cagVec, add_zero] at h; linear_combination h
    -- Eliminate `U 0..U 4` from the 4 paired low equations:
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
    -- Helper: if `U 11 = U 12 = U 13 = U 14 = 0` and `U 6 = 0`, then `U = 0` (contradiction!):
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
    -- Step A: `lam ≠ 0`!
    have hlam0 : lam ≠ 0 := by
      intro h0; subst h0
      have h14 : U 14 = 0 := (mul_eq_zero.mp (by linear_combination eq16)).resolve_right (mul_ne_zero hμ0 hg0)
      have h13 : U 13 = 0 := (mul_eq_zero.mp (by linear_combination eq17)).resolve_right (mul_ne_zero hμ0 hg0)
      have h12 : U 12 = 0 := (mul_eq_zero.mp (by linear_combination eq19)).resolve_right (mul_ne_zero hμ0 hg0)
      have h11 : U 11 = 0 := (mul_eq_zero.mp (by linear_combination eq22)).resolve_right (mul_ne_zero hμ0 hg0)
      have h6 : U 6 = 0 := by rw [h13] at eq24; linear_combination eq24
      exact hnot_hi0 ⟨h11, h12, h13, h14, h6⟩
    -- Step B: From `eq17, eq20, eq24`: `(lam ^ 2 + μ) * U 6 = 0`!
    have hQ2_U6 : (lam ^ 2 + μ) * U 6 = 0 := by
      have h1 : g 0 * (U 13 * μ - lam * (U 12 * μ)) = lam * U 9 := by linear_combination eq17
      have h2 : U 13 * g 0 - lam * (U 12 * g 0) = -U 6 := by linear_combination eq24
      linear_combination -h1 + μ * h2 - lam * eq20
    -- Case split on `lam ^ 2 + μ = 0` vs `U 6 = 0`!
    by_cases hQ2 : lam ^ 2 + μ = 0
    · -- **CASE 2 (`lam ^ 2 + μ = 0`):** forces Branch 2!
      right
      have hμ_eq : μ = -(lam ^ 2) := eq_neg_of_add_eq_zero_right hQ2
      have hlam1 : lam ≠ 1 := fun h1 ↦ hμm1 (by rw [hμ_eq, h1]; ring)
      -- Express `U 11..U 14` cleanly: first `U 11 = 0, U 14 = 0`!
      have hU11_14 : U 11 * μ = lam * U 14 :=
        mul_right_cancel₀ hg0 (by linear_combination eq22)
      -- Combine `eq19, eq23` and `eq16, eq18, eq21, eq25` with `μ = -lam^2` to get `U 11 = 0` and `U 12 + U 13 = 0`:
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
      -- Substitute `U 11 = 0, U 14 = 0, U 13 = -U 12` into `eq2, eq4, eq13, eq_e14, eq_e2, eq_e3`!
      simp only [hU11_0, hU14_0, hU13_eq] at eq2 eq4 eq13 eq_e14 eq_e2 eq_e3
      have hc1 : c 1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -eq2)).resolve_left hU12_ne
      have hc2 : c 2 = 0 :=
        (mul_eq_zero.mp (by linear_combination -eq4)).resolve_left (mul_ne_zero hlam0 hU12_ne)
      have ha2 : a 2 = 0 :=
        (mul_eq_zero.mp (by linear_combination eq13)).resolve_left hU12_ne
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
      have ha14 : a 1 = a 4 := by
        rw [ha0, zero_mul] at ha41_eq; exact (sub_eq_zero.mp ha41_eq).symm
      exact ⟨hc1, hc2, ha0, ha2, ha5, ha14⟩
    · -- **`U 6 = 0` (and `U 9 = 0`)**:
      have hU6_0 : U 6 = 0 := (mul_eq_zero.mp hQ2_U6).resolve_left hQ2
      have hU9_0 : U 9 = 0 := by rw [hU6_0, mul_zero] at eq20; exact eq20
      -- Express all high `U`'s cleanly via `U 14, U 12`:
      have hU11_eq : U 11 * μ = lam * U 14 := mul_right_cancel₀ hg0 (by linear_combination eq22)
      have hU13_eq : U 13 = lam * U 12 :=
        mul_right_cancel₀ hg0 (by rw [hU6_0] at eq24; linear_combination eq24)
      have hU7_eq : U 7 = (lam ^ 2 * U 12 - U 14) * g 0 := by
        rw [hU13_eq] at eq23; linear_combination eq23
      have hU5_eq : U 5 = ((lam - 1) * U 11 - U 12) * g 0 := by linear_combination eq25
      have hU12_rel : (lam ^ 3 - μ) * U 12 = lam * (1 - lam) * U 14 := by
        have h1 : U 12 * (μ * g 0) = lam * (U 7 + U 11 * (μ * g 0)) := eq19
        rw [hU7_eq] at h1
        have h2 : g 0 * ((lam ^ 3 - μ) * U 12 - lam * (1 - lam) * U 14) = 0 := by
          linear_combination -h1 - lam * g 0 * hU11_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hg0)
      have hU14_ne : U 14 ≠ 0 := by
        intro h14
        have h11 : U 11 = 0 := (mul_eq_zero.mp (by rw [h14, mul_zero] at hU11_eq; exact hU11_eq)).resolve_right hμ0
        by_cases hD0 : lam ^ 3 - μ = 0
        · -- `lam^3 = μ` and `U 14 = 0, U 11 = 0` ⇒ check `eq16`:
          have h12_eq : -(U 12 * g 0 * lam ^ 2 * (lam - μ)) = 0 := by
            have h1 : lam ^ 3 * U 5 + lam * (U 13 * (μ * g 0)) = 0 := by
              rw [h14] at eq16; linear_combination -eq16 - lam * eq18 - lam ^ 2 * eq21
            rw [hU5_eq, hU13_eq, h11] at h1
            linear_combination h1
          have hlm : lam - μ ≠ 0 := by
            intro hl
            have hl' : lam = μ := sub_eq_zero.mp hl
            rw [hl'] at hD0
            have h : μ * (μ - 1) * (μ + 1) = 0 := by linear_combination hD0
            exact hμm1 ((mul_eq_zero.mp h).resolve_left (mul_ne_zero hμ0 hμ1))
          have h12 : U 12 = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp h12_eq)).resolve_right hlm)).resolve_right
              (pow_ne_zero 2 hlam0))).resolve_right hg0
          have h13 : U 13 = 0 := by rw [hU13_eq, h12, mul_zero]
          exact hnot_hi0 ⟨h11, h12, h13, h14, hU6_0⟩
        · have h12 : U 12 = 0 :=
            (mul_eq_zero.mp (by rw [h14, mul_zero] at hU12_rel; exact hU12_rel)).resolve_left hD0
          have h13 : U 13 = 0 := by rw [hU13_eq, h12, mul_zero]
          exact hnot_hi0 ⟨h11, h12, h13, h14, hU6_0⟩
      -- Now derive the exact characteristic equation `(lam - 1) * (lam ^ 7 - μ ^ 3) = 0` from `eq16`!
      have hchar : (lam - 1) * (lam ^ 7 - μ ^ 3) = 0 := by
        have h1 : lam ^ 3 * U 5 + lam * (U 13 * (μ * g 0)) + (lam - 1) * (U 14 * (μ * g 0)) = 0 := by
          linear_combination -eq16 - lam * eq18 - lam ^ 2 * eq21
        rw [hU5_eq, hU13_eq] at h1
        have h1' : g 0 * (lam ^ 3 * ((lam - 1) * U 11 - U 12) + lam ^ 2 * μ * U 12 +
            (lam - 1) * μ * U 14) = 0 := by linear_combination h1
        have h1'' : lam ^ 3 * ((lam - 1) * U 11 - U 12) + lam ^ 2 * μ * U 12 +
            (lam - 1) * μ * U 14 = 0 := (mul_eq_zero.mp h1').resolve_left hg0
        have h4 : ((lam - 1) * (lam ^ 7 - μ ^ 3)) * U 14 = 0 := by
          linear_combination (lam ^ 3 - μ) * μ * h1'' -
            lam ^ 3 * (lam - 1) * (lam ^ 3 - μ) * hU11_eq +
            (lam ^ 3 - lam ^ 2 * μ) * μ * hU12_rel
        exact (mul_eq_zero.mp h4).resolve_right hU14_ne
      rcases mul_eq_zero.mp hchar with hlam1_eq | hlam7_eq
      · -- **CASE 1 (`lam = 1`):** forces Branch 1!
        left
        have hlam1 : lam = 1 := sub_eq_zero.mp hlam1_eq
        subst hlam1
        have hU12_0 : U 12 = 0 := by
          have hD : (1 : K) ^ 3 - μ ≠ 0 := by intro h; exact hμ1 (by linear_combination -h)
          exact (mul_eq_zero.mp (by rw [sub_self, mul_zero, zero_mul] at hU12_rel; exact hU12_rel)).resolve_left hD
        have hU13_0 : U 13 = 0 := by rw [hU13_eq, hU12_0, mul_zero]
        have hU11_ne : U 11 ≠ 0 := fun h11 ↦ hU14_ne (by rw [h11, zero_mul, one_mul] at hU11_eq; exact hU11_eq.symm)
        have hU14_eq : U 14 = U 11 * μ := by linear_combination -hU11_eq
        simp only [hU12_0, hU13_0, hU14_eq] at eq2 eq4 eq10 eq11 eq13 eq_e14 eq_e2
        have hc0 : c 0 = 0 := (mul_eq_zero.mp (by linear_combination eq2)).resolve_left hU11_ne
        have hc3 : c 3 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq4)).resolve_left (mul_ne_zero hU11_ne hμ0)
        have ha5 : a 5 = 0 := (mul_eq_zero.mp (by linear_combination eq10)).resolve_left hU11_ne
        have ha0 : a 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination -eq13)).resolve_left (mul_ne_zero hU11_ne hμ0)
        have ha3 : a 3 = 0 := by
          have h : U 11 * (μ - 1) * a 3 = 0 := by linear_combination eq_e14
          exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hU11_ne hμ1)
        have ha1 : a 1 = 0 := by
          rw [ha3, ha5] at eq_e2
          have h : U 11 * μ * a 1 = 0 := by linear_combination eq_e2
          exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hU11_ne hμ0)
        have ha4 : a 4 = 0 := by
          rw [ha1] at eq11
          exact (mul_eq_zero.mp (by linear_combination eq11)).resolve_left hU11_ne
        exact ⟨hc0, hc3, ha0, ha1, ha3, ha4, ha5⟩
      · -- **CASE 3 (`lam ^ 7 = μ ^ 3`):** forces `c = 0 ∧ a = 0` (hence Branch 1)!
        left
        have hlam1 : lam - 1 ≠ 0 := by
          intro h1
          have h1' : lam = 1 := sub_eq_zero.mp h1
          rw [h1', one_pow] at hlam7_eq
          have hfac : (1 - μ) * (μ ^ 2 + μ + 1) = 0 := by linear_combination hlam7_eq
          rcases mul_eq_zero.mp hfac with h | h
          · exact hμ1 (by linear_combination -h)
          · exact hμ3 h
        have hD_ne : lam ^ 3 - μ ≠ 0 := by
          intro hD
          have hD' : μ = lam ^ 3 := (sub_eq_zero.mp hD).symm
          have h2 : lam ^ 7 * (1 - lam ^ 2) = 0 := by
            have : lam ^ 7 - (lam ^ 3) ^ 3 = 0 := hD' ▸ hlam7_eq
            linear_combination this
          have h12 : (1 - lam) * (1 + lam) = 0 := by
            linear_combination (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 7 hlam0)
          rcases mul_eq_zero.mp h12 with h | h
          · exact hlam1 (by linear_combination -h)
          · have hlm1 : lam = -1 := by linear_combination h
            exact hμm1 (by rw [hD', hlm1]; ring)
        have hE4_ne : lam ^ 4 - μ ≠ 0 := by
          intro hE4
          have hE4' : μ = lam ^ 4 := (sub_eq_zero.mp hE4).symm
          have h5 : lam ^ 7 * (1 - lam ^ 5) = 0 := by
            have : lam ^ 7 - (lam ^ 4) ^ 3 = 0 := hE4' ▸ hlam7_eq
            linear_combination this
          have hlam5 : lam ^ 5 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left (pow_ne_zero 7 hlam0)) |>.symm
          have hμ5_eq : μ ^ 5 - 1 = 0 := by
            rw [hE4']; linear_combination (lam ^ 15 + lam ^ 10 + lam ^ 5 + 1) * (sub_eq_zero.mpr hlam5)
          have hfac : (μ - 1) * (μ ^ 4 + μ ^ 3 + μ ^ 2 + μ + 1) = 0 := by linear_combination hμ5_eq
          rcases mul_eq_zero.mp hfac with h | h
          · exact hμ1 h
          · exact hμ5 h
        -- Normalize `U 11..U 14` by `t := U 14 / (μ * (lam ^ 3 - μ)) ≠ 0`:
        let t : K := U 14 / (μ * (lam ^ 3 - μ))
        have ht_ne : t ≠ 0 := div_ne_zero hU14_ne (mul_ne_zero hμ0 hD_ne)
        have hU14_t : U 14 = t * (μ * (lam ^ 3 - μ)) := by
          dsimp only [t]; field_simp [hμ0, hD_ne]
        have hU11_t : U 11 = t * (lam * (lam ^ 3 - μ)) := by
          apply mul_right_cancel₀ hμ0
          rw [hU11_eq, hU14_t]; ring
        have hU12_t : U 12 = t * (lam * μ * (1 - lam)) := by
          apply mul_left_cancel₀ hD_ne
          rw [hU12_rel, hU14_t]; ring
        have hU13_t : U 13 = t * (lam ^ 2 * μ * (1 - lam)) := by
          rw [hU13_eq, hU12_t]; ring
        -- Rewrite the 4 `c`-equations and divide by `t ≠ 0`:
        have hc_r0 : lam * (lam ^ 3 - μ) * c 0 + μ ^ 2 * (lam - 1) * c 1 = 0 := by
          rw [hU11_t, hU12_t, hU13_t, hU14_t] at eq2
          exact (mul_eq_zero.mp (by linear_combination eq2 :
            t * (lam * (lam ^ 3 - μ) * c 0 + μ ^ 2 * (lam - 1) * c 1) = 0)).resolve_left ht_ne
        have hc_r1 : -lam ^ 4 * c 1 + μ ^ 2 * c 2 = 0 := by
          rw [hU11_t, hU12_t, hU13_t, hU14_t] at eq3
          exact (mul_eq_zero.mp (by linear_combination eq3 :
            t * (lam - 1) * (-lam ^ 4 * c 1 + μ ^ 2 * c 2) = 0)).resolve_left (mul_ne_zero ht_ne hlam1)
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
        have hc2 : c 2 = 0 := by
          have hpc : μ ^ 3 * ((μ ^ 4 + μ ^ 3) + (-μ ^ 4 - μ ^ 3) * lam + μ ^ 2 * lam ^ 2 +
              μ ^ 2 * lam ^ 5 + (-μ - 1) * lam ^ 6) * (lam - 1) * c 2 = 0 := by
            linear_combination
              (lam ^ 5 * μ * (lam ^ 3 - μ)) * hc_r3
              - (-lam ^ 5 + lam * μ ^ 2 + lam * μ - μ ^ 2) * (lam ^ 4 * μ) * hc_r0
              - (-lam ^ 5 + lam * μ ^ 2 + lam * μ - μ ^ 2) * (μ ^ 3 * (lam - 1)) * hc_r1
              - lam ^ 5 * (lam ^ 5 - lam ^ 4 * μ - lam ^ 4 + μ ^ 2) * hc_r2
              - (lam ^ 7 + lam ^ 6 * (-μ - 1) + lam ^ 2 * μ ^ 2 + μ ^ 3) * (lam - 1) * c 2 * hlam7_eq
          exact (mul_eq_zero.mp hpc).resolve_left
            (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hμ0)
              (pc_ne_zero_of_lam7_eq_mu3 hlam7_eq hμ0 hμ1 hμm1 hμ6 hμ5)) hlam1)
        have hc1 : c 1 = 0 := by
          rw [hc2, mul_zero, add_zero] at hc_r1
          exact (mul_eq_zero.mp hc_r1).resolve_left (neg_ne_zero.mpr (pow_ne_zero 4 hlam0))
        have hc0 : c 0 = 0 := by
          rw [hc1, mul_zero, add_zero] at hc_r0
          exact (mul_eq_zero.mp hc_r0).resolve_left (mul_ne_zero hlam0 hD_ne)
        have hc3 : c 3 = 0 := by
          rw [hc2, mul_zero, zero_sub] at hc_r2
          exact (mul_eq_zero.mp (neg_eq_zero.mp hc_r2)).resolve_left
            (mul_ne_zero (mul_ne_zero hlam0 hμ0) hD_ne)
        -- Rewrite the 6 `a`-equations and divide by `t ≠ 0`:
        have ha_r0 : μ ^ 2 * (lam - 1) * a 2 + lam * (lam ^ 3 - μ) * a 5 = 0 := by
          simp only [hU11_t, hU12_t, hU13_t, hU14_t] at eq10
          exact (mul_eq_zero.mp (by linear_combination eq10 :
            t * (μ ^ 2 * (lam - 1) * a 2 + lam * (lam ^ 3 - μ) * a 5) = 0)).resolve_left ht_ne
        have ha_r1 : -lam * μ * (lam ^ 3 - μ) * a 1 + lam * (lam ^ 3 - μ) * a 4 = 0 := by
          simp only [hU11_t, hU12_t, hU13_t, hU14_t] at eq11
          exact (mul_eq_zero.mp (by linear_combination eq11 :
            t * (-lam * μ * (lam ^ 3 - μ) * a 1 + lam * (lam ^ 3 - μ) * a 4) = 0)).resolve_left ht_ne
        have ha_r2 : -lam * μ * (lam ^ 3 - μ) * a 0 - lam ^ 4 * (lam - 1) * a 2 = 0 := by
          simp only [hU11_t, hU12_t, hU13_t, hU14_t] at eq13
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
        -- Eliminate `a 0, a 4, a 5` to get the 3×3 system `he3, he4, he5` in `(a 1, a 2, a 3)`:
        have he3 : lam * μ * (lam ^ 3 - μ) * (lam ^ 5 + lam * μ ^ 2 - lam * μ - μ ^ 2) * a 1 +
            lam * μ ^ 2 * (lam - 1) * (lam ^ 4 - μ) * a 2 +
            lam ^ 3 * (lam ^ 3 - μ) ^ 2 * a 3 = 0 := by
          linear_combination lam * (lam ^ 3 - μ) * ha_r3 + lam * (lam ^ 4 - μ) * ha_r0 -
            μ ^ 2 * (lam - 1) * ha_r1
        have he4 : -lam ^ 2 * μ * (lam ^ 3 - μ) * (lam ^ 5 + lam ^ 4 * μ - lam ^ 4 - μ ^ 2) * a 1 -
            lam ^ 5 * μ * (lam - 1) * (lam ^ 4 - μ) * a 2 -
            lam ^ 2 * μ ^ 2 * (lam ^ 3 - μ) ^ 2 * a 3 = 0 := by
          linear_combination lam * μ * (lam ^ 3 - μ) * ha_r4 + lam * μ * (lam ^ 4 - μ) * ha_r2 +
            lam * μ * (lam ^ 4 - μ) * ha_r1
        have he5 : (lam - 1) ^ 2 * (lam ^ 10 - μ ^ 5) * a 2 -
            lam ^ 2 * μ * (lam - μ) * (lam ^ 3 - μ) * (lam ^ 4 - μ) * a 3 = 0 := by
          linear_combination lam * μ * (lam ^ 3 - μ) * ha_r5 - lam ^ 6 * (lam - 1) * ha_r2 -
            μ ^ 3 * (lam - 1) * ha_r0
        -- Eliminate `a 1` between `he3` and `he4`:
        have he34 : (-lam ^ 2 * μ * (lam - 1) * (lam ^ 3 - μ) * (lam ^ 4 - μ) * (lam ^ 5 - μ ^ 2)) * a 2 +
            (lam ^ 2 * (lam ^ 3 - μ) ^ 2 * (lam ^ 7 + lam ^ 6 * μ - lam ^ 6 - lam ^ 5 * μ ^ 2 -
              lam ^ 2 * μ ^ 2 - lam * μ ^ 4 + lam * μ ^ 3 + μ ^ 4)) * a 3 = 0 := by
          linear_combination lam * (lam ^ 5 + lam ^ 4 * μ - lam ^ 4 - μ ^ 2) * he3 +
            (lam ^ 5 + lam * μ ^ 2 - lam * μ - μ ^ 2) * he4
        -- Eliminate `a 3` between `he34` and `he5`, reduce mod `lam^7 - μ^3`, and apply `pa_ne_zero_of_lam7_eq_mu3`:
        have ha2 : a 2 = 0 := by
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
          have hcoef_ne : (-lam ^ 2 * (lam - 1) * (lam ^ 3 - μ) ^ 2) *
              (μ ^ 5 * (μ ^ 3 + (-μ ^ 4 + μ ^ 3 - μ ^ 2) * lam +
                (μ ^ 4 - 3 * μ ^ 3 - 3 * μ ^ 2 + μ) * lam ^ 2 +
                (-μ ^ 3 + μ ^ 2 - μ) * lam ^ 3 + μ ^ 2 * lam ^ 4 +
                (-2 * μ ^ 2 + 3 * μ + 1) * lam ^ 5 + (μ ^ 2 + 3 * μ - 2) * lam ^ 6)) ≠ 0 :=
            mul_ne_zero
              (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hlam0)) hlam1) (pow_ne_zero 2 hD_ne))
              (mul_ne_zero (pow_ne_zero 5 hμ0) (pa_ne_zero_of_lam7_eq_mu3 hlam7_eq hμ0 hμ1 hμm1 hμ5 hμ8))
          exact (mul_eq_zero.mp hpa_full).resolve_left hcoef_ne
        have ha5 : a 5 = 0 := by
          rw [ha2, mul_zero, zero_add] at ha_r0
          exact (mul_eq_zero.mp ha_r0).resolve_left (mul_ne_zero hlam0 hD_ne)
        have ha0 : a 0 = 0 := by
          rw [ha2, mul_zero, sub_zero] at ha_r2
          exact (mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination ha_r2 :
            -(lam * μ * (lam ^ 3 - μ) * a 0) = 0))).resolve_left (mul_ne_zero (mul_ne_zero hlam0 hμ0) hD_ne)
        have ha3 : a 3 = 0 := by
          by_cases hlm : lam - μ ≠ 0
          · rw [ha2, mul_zero, zero_sub] at he5
            exact (mul_eq_zero.mp (neg_eq_zero.mp he5)).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hlam0) hμ0) hlm) hD_ne) hE4_ne)
          · push Not at hlm
            have hlm_eq : lam = μ := sub_eq_zero.mp hlm
            have hμ4 : μ ^ 3 * (μ ^ 4 - 1) = 0 := by rw [hlm_eq] at hlam7_eq; linear_combination hlam7_eq
            have hμ2p1 : μ ^ 2 + 1 = 0 := by
              have h4 : (μ - 1) * (μ + 1) * (μ ^ 2 + 1) = 0 := by
                linear_combination (mul_eq_zero.mp hμ4).resolve_left (pow_ne_zero 3 hμ0)
              exact (mul_eq_zero.mp h4).resolve_left (mul_ne_zero hμ1 hμm1)
            have h2μ_ne : 2 * μ ≠ 0 := by
              have hsq : 2 * μ = (μ + 1) ^ 2 - (μ ^ 2 + 1) := by ring
              rw [hsq, hμ2p1, sub_zero]; exact pow_ne_zero 2 hμm1
            have h2_ne : (2 : K) ≠ 0 := fun h2 ↦ h2μ_ne (by rw [h2, zero_mul])
            rw [ha2, mul_zero, zero_add] at he34
            have h8 : (8 * (1 - μ)) * a 3 = 0 := by
              have hfac : (lam ^ 2 * (lam ^ 3 - μ) ^ 2 * (lam ^ 7 + lam ^ 6 * μ - lam ^ 6 - lam ^ 5 * μ ^ 2 -
                  lam ^ 2 * μ ^ 2 - lam * μ ^ 4 + lam * μ ^ 3 + μ ^ 4)) =
                  (8 * (1 - μ)) +
                    (μ ^ 13 - μ ^ 12 - 4 * μ ^ 11 + 4 * μ ^ 10 + 7 * μ ^ 9 - 7 * μ ^ 8 - 8 * μ ^ 7 +
                      8 * μ ^ 6 + 8 * μ ^ 5 - 8 * μ ^ 4 - 8 * μ ^ 3 + 8 * μ ^ 2 + 8 * μ - 8) *
                      (μ ^ 2 + 1) := by
                rw [hlm_eq]; ring
              rw [hfac, hμ2p1, mul_zero, add_zero] at he34
              exact he34
            have h8_ne : (8 : K) ≠ 0 := by
              have : (8 : K) = (2 : K) ^ 3 := by norm_num
              rw [this]; exact pow_ne_zero 3 h2_ne
            have h1μ_ne : 1 - μ ≠ 0 := fun h ↦ hμ1 (by linear_combination -h)
            exact (mul_eq_zero.mp h8).resolve_left (mul_ne_zero h8_ne h1μ_ne)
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
          have hdiff : (lam * (μ - 1) * (lam ^ 3 - μ)) * a 1 = 0 := by
            linear_combination h4' - h3'
          exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero (mul_ne_zero hlam0 hμ1) hD_ne)
        have ha4 : a 4 = 0 := by
          rw [ha1, mul_zero, zero_add] at ha_r1
          exact (mul_eq_zero.mp ha_r1).resolve_left (mul_ne_zero hlam0 hD_ne)
        exact ⟨hc0, hc3, ha0, ha1, ha3, ha4, ha5⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
