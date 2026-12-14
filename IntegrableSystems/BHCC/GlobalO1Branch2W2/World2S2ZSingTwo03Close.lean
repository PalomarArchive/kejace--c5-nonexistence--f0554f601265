/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertTwo03
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingCover
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingPolePath
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingPropB

/-!
# World II, Subcase S2, `Sing`: Closure of `{0, 3}` Special-Locus Survivors (`World2S2ZSingTwo03Close`)

Pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)
closure of the `{0, 3}` (`g 1 = 0, g 2 = 0, g 0 ≠ 0, g 3 ≠ 0`) special-locus survivors on
`SingData Q` off `two03BadG (g 0) (g 3)`:

1. **Quotient Dual-Pencil Generalized Eigenvector Engine (`Section 1`):**
   - `exists_left_gen_eigenvector_of_not_le`: upgrades `World2S2ZCertTwo03`'s Dual Pencils Lemma
     to a quotient annihilator lemma — if `W_inv ≤ (Fin 15 → K)` is `T*`-invariant and
     `W_inv^⊥ ⊈ kerImgClosure {0, 4} Q b`, then there exist `U ∉ W_inv`, `W ∈ W_inv`, `lam : K`
     with `U^T · T_4 - lam • (U^T · T_0) = W^T · T_0` on all 26 columns.
2. **Complete Unconditional Closure of ALL 7 Nonzero Subcases of Survivor Branch 2 (`Section 2`):**
   - `branch2_13D_closure`: proves `u₁⊥ ∩ ℓ'⊥ ⊆ kerImgClosure {0, 4} Q b` unconditionally for
     every `(c 0, a 1, a 3, g 0, g 3)` with `c 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 3 ≠ 0` and
     `g 0 ≠ 0, g 3 ≠ 0, g 0 ≠ g 3, g 0 + g 3 ≠ 0`.
   - `false_of_two03_branch2_ne_zero`: proves `False` via `topAt c Q` order induction on `S = {0, 4}`
     using the exact `2 × 2` anti-diagonal pencil `g 0 • (u₁ · τ_4) = -(ℓ' · τ_0)`,
     `ℓ' · τ_4 = g 3 • (u₁ · τ_0)` and multiaffinity of `H', L'` (zero `c = 0`, zero `Dr`,
     zero `r = 2`, zero Lane `J_c`!).
3. **Complete Survivor Branch 1 Engine (`Section 3`):**
   - `branch1_14D_closure`: proves `uB1⊥ ⊆ kerImgClosure {0, 4} Q b` unconditionally for every
     `(c 1, a 2, g 0, g 3)` with `c 1 ≠ 0 ∨ a 2 ≠ 0` and
     `g 0 ≠ 0, g 3 ≠ 0, g 0 ≠ g 3, g 0 + g 3 ≠ 0, g 0^2 + g 0*g 3 + g 3^2 ≠ 0`.
   - `dr_kill_03_of_diff_eq`: all-degree (`r ≥ 1`) proof that
     `g 0 * (Dr(1) - Dr(0)) + g 3 * (Dr(4) - Dr(3)) = 0` with `g 0 ≠ 0, g 3 ≠ 0, g 0 ≠ g 3`
     forces `∀ v, (v 0 = true ∨ v 3 = true) → Dr.degreeOf v = 0`.
   - `false_of_two03_branch1_c_zero_a2_ne_zero`: unconditionally closes `c 1 = 0 ∧ a 2 ≠ 0`
     (`c = 0, a = {2}, g = {0, 3}`) at ALL `r ≥ 2`!
   - `two03_branch1_r2_pin_and_poleC`: unconditionally closes `c 1 ≠ 0` (`c = {1, 2}, a ⊆ {2}, g = {0, 3}`)
     at ALL `r ≥ 3`, and at `r = 2` pins `Dr = C α * (X (singV 1) - X (singV 2))^2` (`α ≠ 0`) AND
     `poleCSing Q x 0 = poleCSing Q x 1 ∧ poleCSing Q x 3 = poleCSing Q x 4`!
4. **Master `{0, 3}` Reduction Theorem (`Section 4`, `two03_sing_reduction_off_badG`):**
   combines `World2S2ZCertTwo03.two03_on_special_locus_of_s2ZClosureBlockedPerturbed` with
   Sections 2–3, unconditionally discharging **765 of 768** supports at `r = 2` and **767 of 768**
   supports at `r ≥ 3` off `two03BadG (g 0) (g 3)`!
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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T (upLimB offPath offQA offQB offLim offInd
  coeff_zero_offUpSer off_series_cross topAt)

variable {K : Type*} [Field K]

/-! ### Section 1: Surjectivity on `S = {0, 4}`, Fast Column Tables & Quotient Dual-Pencil Lemma -/

private def S04T : Finset (Fin 5) := {0, 4}

private def surjCode4T (i : Fin 5) (cols : Fin 4 → Fin 15) (q k : Fin 4) : Option (Fin 15) :=
  tauW3Src (i.succAbove q) (tauW3Col i (cols k))

private theorem surjBlock4_const_applyT (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tab : Fin 4 → Fin 4 → Option (Fin 15)) (htab : ∀ q k, surjCode4T i cols q k = tab q k)
    (q k : Fin 4) :
    surjBlock4 (fun _ ↦ v) i cols q k = (tab q k).elim 0 v := by
  unfold surjBlock4 surjCode4T at *
  rw [Matrix.of_apply, htab q k]

private theorem surj_face0_t {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4T 0 ![11, 12, 13, 14] q k =
      ![![some 11, none, none, none], ![none, some 11, none, none],
        ![none, none, some 11, none], ![none, none, none, some 11]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![11, 12, 13, 14]).det = g 0 ^ 4 := by
    rw [det_fin_four_ce]; simp [surjBlock4_const_applyT _ _ _ _ htab, cagVec]; ring
  rw [hdet]; exact pow_ne_zero 4 hg0

private theorem surj_face4_t {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg3 : g 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4T 4 ![11, 12, 13, 14] q k =
      ![![some 14, none, none, none], ![none, some 14, none, none],
        ![none, none, some 14, none], ![none, none, none, some 14]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![11, 12, 13, 14]).det = g 3 ^ 4 := by
    rw [det_fin_four_ce]; simp [surjBlock4_const_applyT _ _ _ _ htab, cagVec]; ring
  rw [hdet]; exact pow_ne_zero 4 hg3

private theorem surj_S04_t {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) (hg3 : g 3 ≠ 0) :
    ∀ i ∈ S04T, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v := by
  intro i hi
  have hi_cases : i = 0 ∨ i = 4 := by revert i hi; decide
  rcases hi_cases with rfl | rfl
  · exact surj_face0_t hG hg0
  · exact surj_face4_t hG hg3

private def tauEntryCodeT (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

private theorem tauMat_const_eq_codeT (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ v) i r col =
      match tauEntryCodeT i r col with
      | none => 0
      | some none => 1
      | some (some s) => v s := by
  unfold tauMat tauEntryCodeT
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

private def colSpecAuxT (i : Fin 5) (col : Fin 26) :
    List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCodeT i r col with
    | none => colSpecAuxT i col rs
    | some code => (r, code) :: colSpecAuxT i col rs

private def colSpecT (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  colSpecAuxT i col (List.finRange 15)

private def evalColT (U v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: rest => U r + evalColT U v rest
  | (r, some s) :: rest => U r * v s + evalColT U v rest

private theorem sum_col_list_eq_evalColT (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (rs : List (Fin 15)) :
    (rs.map fun r ↦ U r * tauMat (fun _ ↦ v) i r col).sum =
      evalColT U v (colSpecAuxT i col rs) := by
  induction rs with
  | nil => simp [colSpecAuxT, evalColT]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, tauMat_const_eq_codeT, colSpecAuxT]
    cases tauEntryCodeT i r col with
    | none => simp
    | some code =>
      cases code with
      | none => simp [evalColT]
      | some s => simp [evalColT]

private theorem sum_col_eq_evalColT (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : colSpecT i col = spec) :
    ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = evalColT U v spec := by
  rw [← hspec, colSpecT, ← sum_col_list_eq_evalColT]
  exact (Fin.sum_univ_def _).symm

/-- **Quotient Dual-Pencil Generalized Eigenvector Lemma:**
Let `W_inv ≤ (Fin 15 → K)` be invariant under the dual-pencil operator `T*` from face `i` to face `j`
(`∀ W ∈ W_inv, ∃ W' ∈ W_inv, ∀ col, W^T · T_j = W'^T · T_i`). If there exists `w` with
`w top4V = 0`, `∀ W ∈ W_inv, W · restrictV4 w = 0`, and `w ∉ kerImgClosure S Q b`, then there exist
`U ∉ W_inv`, `W ∈ W_inv`, and `lam : K` such that
`∀ col : Fin 26, (U^T · T_j) col - lam * (U^T · T_i) col = (W^T · T_i) col`! -/
private theorem exists_left_gen_eigenvector_of_not_le [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat G m *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (hsurj_i : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (W_inv : Submodule K (Fin 15 → K))
    (hW_inv : ∀ W ∈ W_inv, ∃ W' ∈ W_inv, ∀ col : Fin 26,
      ∑ r : Fin 15, W r * tauMat G j r col = ∑ r : Fin 15, W' r * tauMat G i r col)
    (hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ W ∈ W_inv, ∑ r : Fin 15, W r * w (v4Low r) = 0) → w ∈ kerImgClosure S Q b) :
    ∃ (U : Fin 15 → K) (W : Fin 15 → K) (lam : K),
      U ∉ W_inv ∧ W ∈ W_inv ∧
      ∀ col : Fin 26,
        (∑ r : Fin 15, U r * tauMat G j r col) - lam * (∑ r : Fin 15, U r * tauMat G i r col) =
          ∑ r : Fin 15, W r * tauMat G i r col := by
  classical
  set E := kerImgClosure S Q b
  have hlift {η : Vertex 5 → K} (hη : tauUp Q b η i ∈ E) : tauUp Q b η j ∈ E := by
    obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
    exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
      rw [kerImgStep]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj
        (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨η, hn, rfl⟩))))⟩
  -- Pull `E` back to `E15 ≤ (Fin 15 → K)` and take its annihilator `Vsub`:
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
  -- Pick right inverse `R_i : Fin 15 → Fin 26 → K` of `tauMat G i`:
  choose η_r hη_r using fun r : Fin 15 ↦ hsurj_i (Pi.single (v4Low r) 1)
  have hTi_right (s : Fin 15) :
      tauMat G i *ᵥ restrictV5 (η_r s) = Pi.single s (1 : K) := by
    rw [← hG (η_r s) i]
    funext r; dsimp only [restrictV4]
    rw [hη_r s (v4Low r) (v4Low_ne_top r)]
    by_cases hrs : r = s
    · subst hrs; simp
    · rw [Pi.single_eq_of_ne hrs, Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h))]
  -- Construct `T* : (Fin 15 → K) →ₗ[K] (Fin 15 → K)` via `(T* U) s = U^T · (T_j *ᵥ restrictV5 (η_r s))`:
  let Tstar : (Fin 15 → K) →ₗ[K] (Fin 15 → K) :=
    { toFun := fun U s ↦ ∑ r : Fin 15, U r * (tauMat G j *ᵥ restrictV5 (η_r s)) r
      map_add' := fun U₁ U₂ ↦ funext fun s ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun α U ↦ funext fun s ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  -- Key property: for ANY `U ∈ Vsub`, `(Tstar U)^T · T_i = U^T · T_j` on ALL 26 columns AND `Tstar U ∈ Vsub`!
  have hTstar_eq (U : Fin 15 → K) (hU : U ∈ Vsub) (col : Fin 26) :
      ∑ r : Fin 15, Tstar U r * tauMat G i r col = ∑ r : Fin 15, U r * tauMat G j r col := by
    let x : Fin 26 → K := Pi.single col 1 - ∑ s : Fin 15, tauMat G i s col • restrictV5 (η_r s)
    have hTx0 : tauMat G i *ᵥ x = 0 := by
      dsimp only [x]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sum]
      have hsum : ∑ s : Fin 15, tauMat G i *ᵥ (tauMat G i s col • restrictV5 (η_r s)) =
          tauMat G i *ᵥ Pi.single col 1 := by
        funext r
        rw [Finset.sum_apply, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply]
        rw [Finset.sum_eq_single r]
        · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hTi_right r, Pi.single_eq_same, mul_one]
        · intro s _ hsr
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hTi_right s, Pi.single_eq_of_ne hsr.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hsum, sub_self]
    have hη_mem : tauUp Q b (embedV5 x) i ∈ E := by
      rw [← embedV4_restrictV4 (tauUp_top Q b _ i), hG, restrictV5_embedV5, hTx0, embedV4_zero]
      exact E.zero_mem
    have hlift_x : (tauMat G j *ᵥ x) ∈ E15 := by
      change embedV4 (tauMat G j *ᵥ x) ∈ E
      have h := hlift hη_mem
      rwa [← embedV4_restrictV4 (tauUp_top Q b _ j), hG, restrictV5_embedV5] at h
    have hzero := hU (tauMat G j *ᵥ x) hlift_x
    have h1 : ∑ r : Fin 15, U r * (tauMat G j *ᵥ x) r =
        (∑ r : Fin 15, U r * tauMat G j r col) - ∑ r : Fin 15, Tstar U r * tauMat G i r col := by
      dsimp only [x, Tstar, LinearMap.coe_mk, AddHom.coe_mk]
      have hterm (r : Fin 15) :
          (tauMat G j *ᵥ (Pi.single col 1 - ∑ s : Fin 15, tauMat G i s col • restrictV5 (η_r s))) r =
            tauMat G j r col - ∑ s : Fin 15, tauMat G i s col * (tauMat G j *ᵥ restrictV5 (η_r s)) r := by
        rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one,
          Matrix.col_apply, Matrix.mulVec_sum, Finset.sum_apply]
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      simp_rw [hterm, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [h1, sub_eq_zero] at hzero
    exact hzero.symm
  have hTstar_Vsub (U : Fin 15 → K) (hU : U ∈ Vsub) : Tstar U ∈ Vsub := by
    intro w hw
    obtain ⟨η, hη⟩ := hsurj_i (embedV4 w)
    have hτi : tauUp Q b η i = embedV4 w := by
      funext v; by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, embedV4_top]
      · exact hη v hv
    have hw_eq : w = tauMat G i *ᵥ restrictV5 η := by
      have := congrArg restrictV4 hτi
      rw [restrictV4_embedV4, hG] at this; exact this.symm
    have hτj_mem : (tauMat G j *ᵥ restrictV5 η) ∈ E15 := by
      change embedV4 (tauMat G j *ᵥ restrictV5 η) ∈ E
      have h := hlift (show tauUp Q b η i ∈ E by rw [hτi]; exact hw)
      rwa [← embedV4_restrictV4 (tauUp_top Q b _ j), hG] at h
    have hdot (M : Matrix (Fin 15) (Fin 26) K) (A : Fin 15 → K) :
        ∑ r : Fin 15, A r * (M *ᵥ restrictV5 η) r =
          ∑ col : Fin 26, (∑ r : Fin 15, A r * M r col) * restrictV5 η col := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hw_eq, hdot]
    simp_rw [hTstar_eq U hU]
    rw [← hdot]
    exact hU _ hτj_mem
  -- Also `Tstar W = W'` for `W ∈ W_inv`!
  have hTstar_W (W : Fin 15 → K) (hW : W ∈ W_inv) : Tstar W ∈ W_inv := by
    obtain ⟨W', hW', hWeq⟩ := hW_inv W hW
    have heq : Tstar W = W' := by
      funext s; dsimp only [Tstar, LinearMap.coe_mk, AddHom.coe_mk]
      have hdot (M : Matrix (Fin 15) (Fin 26) K) (A : Fin 15 → K) :
          ∑ r : Fin 15, A r * (M *ᵥ restrictV5 (η_r s)) r =
            ∑ col : Fin 26, (∑ r : Fin 15, A r * M r col) * restrictV5 (η_r s) col := by
        simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun col _ ↦ by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hdot]; simp_rw [hWeq]; rw [← hdot, hTi_right s]
      rw [Finset.sum_eq_single s]
      · simp
      · intro r _ hrs; simp [Pi.single_eq_of_ne hrs]
      · intro h; exact absurd (Finset.mem_univ s) h
    rwa [heq]
  -- Build the induced operator on the nontrivial quotient `Qsub := Vsub ⧸ Ksub` where `Ksub = Vsub ∩ W_inv`!
  let TV : Vsub →ₗ[K] Vsub :=
    { toFun := fun u ↦ ⟨Tstar u.1, hTstar_Vsub u.1 u.2⟩
      map_add' := fun u v ↦ Subtype.ext (Tstar.map_add u.1 v.1)
      map_smul' := fun α u ↦ Subtype.ext (Tstar.map_smul α u.1) }
  let Ksub : Submodule K Vsub :=
    { carrier := {u | u.1 ∈ W_inv}
      zero_mem' := W_inv.zero_mem
      add_mem' := fun hu hv ↦ W_inv.add_mem hu hv
      smul_mem' := fun α _ hu ↦ W_inv.smul_mem α hu }
  have hKsub_inv : Ksub ≤ Ksub.comap TV := fun u hu ↦ hTstar_W u.1 hu
  -- Show `Nontrivial (Vsub ⧸ Ksub)` from `hnot_sub`!
  have hQ_nontriv : Nontrivial (Vsub ⧸ Ksub) := by
    push Not at hnot_sub
    obtain ⟨w₀, hw₀_top, hw₀_orth, hw₀_not⟩ := hnot_sub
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
      conv_rhs => rw [hw]; rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hU₀_mem : U₀ ∈ Vsub := fun w hw ↦ by
      rw [hψ_eq w]; simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero E15).mpr hw, map_zero, map_zero]
    have hU₀_val : ∑ r : Fin 15, U₀ r * w₀15 r = 1 := by
      rw [hψ_eq w₀15]; simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply]
      change fL (proj q₀) = 1
      have hproj : proj q₀ = ⟨q₀, Submodule.mem_span_singleton_self q₀⟩ := by
        exact Submodule.linearProjOfIsCompl_apply_left hC ⟨q₀, Submodule.mem_span_singleton_self q₀⟩
      rw [hproj]
      exact (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext (by simp [LinearEquiv.toSpanNonzeroSingleton]))
    have hU₀_notW : U₀ ∉ W_inv := fun hW ↦ by
      have h0 := hw₀_orth U₀ hW
      exact one_ne_zero (hU₀_val.symm.trans h0)
    refine ⟨⟨Ksub.mkQ ⟨U₀, hU₀_mem⟩, 0, fun h0 ↦ hU₀_notW ?_⟩⟩
    exact (Submodule.Quotient.mk_eq_zero Ksub).mp h0
  let TQ : (Vsub ⧸ Ksub) →ₗ[K] (Vsub ⧸ Ksub) := Submodule.mapQ Ksub Ksub TV hKsub_inv
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue TQ
  obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective Ksub q
  have hu_notW : u.1 ∉ W_inv := fun hW ↦ hq_ne ((Submodule.Quotient.mk_eq_zero Ksub).mpr hW)
  have heig : TQ (Submodule.Quotient.mk u) = lam • Submodule.Quotient.mk u :=
    Module.End.mem_eigenspace_iff.mp hq_mem
  have hdiff_mem : TV u - lam • u ∈ Ksub := by
    rw [← Submodule.Quotient.mk_eq_zero Ksub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, sub_eq_zero]
    exact heig
  refine ⟨u.1, (TV u - lam • u).1, lam, hu_notW, hdiff_mem, fun col ↦ ?_⟩
  have h1 := hTstar_eq u.1 u.2 col
  rw [← h1]
  simp only [Submodule.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rfl

/-! ### Section 2: Complete Unconditional Closure of ALL 7 Nonzero Subcases of Survivor Branch 2 -/

private def u1VecB2 : Fin 15 → K
  | 6  => 1
  | 7  => -1
  | 8  => -1
  | 9  => 1
  | _  => 0

private def ellVecB2 (a₁ g₀ g₃ : K) : Fin 15 → K
  | 2  => -a₁
  | 3  => a₁
  | 5  => g₀
  | 6  => -g₀
  | 9  => g₃
  | 10 => -g₃
  | 12 => -1
  | 13 => 1
  | _  => 0

private def colTab0T (c : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  match c.1 with
  | 0  => [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]
  | 1  => [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)]
  | 2  => [(12, some 2), (13, some 2), (14, some 2)]
  | 3  => [(11, some 2), (13, some 3), (14, some 3)]
  | 4  => [(11, some 3), (12, some 3), (14, some 4)]
  | 5  => [(11, some 4), (12, some 4), (13, some 4)]
  | 6  => [(1, none), (12, some 10), (13, some 10), (14, some 10)]
  | 7  => [(2, none), (11, some 10), (13, some 9), (14, some 9)]
  | 8  => [(3, none), (11, some 9), (12, some 9), (14, some 8)]
  | 9  => [(4, none), (11, some 8), (12, some 8), (13, some 8)]
  | 10 => [(13, some 7), (14, some 7)]
  | 11 => [(12, some 7), (14, some 6)]
  | 12 => [(12, some 6), (13, some 6)]
  | 13 => [(11, some 7), (14, some 5)]
  | 14 => [(11, some 6), (13, some 5)]
  | 15 => [(11, some 5), (12, some 5)]
  | 16 => [(10, none), (13, some 14), (14, some 14)]
  | 17 => [(9, none), (12, some 14), (14, some 13)]
  | 18 => [(8, none), (12, some 13), (13, some 13)]
  | 19 => [(7, none), (11, some 14), (14, some 12)]
  | 20 => [(6, none), (11, some 13), (13, some 12)]
  | 21 => [(5, none), (11, some 12), (12, some 12)]
  | 22 => [(14, some 11)]
  | 23 => [(13, some 11)]
  | 24 => [(12, some 11)]
  | 25 => [(11, some 11)]
  | _  => []

private def colTab4T (c : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  match c.1 with
  | 0  => [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]
  | 1  => [(12, some 1), (13, some 1), (14, some 1)]
  | 2  => [(11, some 1), (13, some 2), (14, some 2)]
  | 3  => [(11, some 2), (12, some 2), (14, some 3)]
  | 4  => [(11, some 3), (12, some 3), (13, some 3)]
  | 5  => [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)]
  | 6  => [(13, some 10), (14, some 10)]
  | 7  => [(12, some 10), (14, some 9)]
  | 8  => [(12, some 9), (13, some 9)]
  | 9  => [(1, none), (12, some 8), (13, some 8), (14, some 8)]
  | 10 => [(11, some 10), (14, some 7)]
  | 11 => [(11, some 9), (13, some 7)]
  | 12 => [(2, none), (11, some 8), (13, some 6), (14, some 6)]
  | 13 => [(11, some 7), (12, some 7)]
  | 14 => [(3, none), (11, some 6), (12, some 6), (14, some 5)]
  | 15 => [(4, none), (11, some 5), (12, some 5), (13, some 5)]
  | 16 => [(14, some 14)]
  | 17 => [(13, some 14)]
  | 18 => [(10, none), (13, some 13), (14, some 13)]
  | 19 => [(12, some 14)]
  | 20 => [(9, none), (12, some 13), (14, some 12)]
  | 21 => [(8, none), (12, some 12), (13, some 12)]
  | 22 => [(11, some 14)]
  | 23 => [(7, none), (11, some 13), (14, some 11)]
  | 24 => [(6, none), (11, some 12), (13, some 11)]
  | 25 => [(5, none), (11, some 11), (12, some 11)]
  | _  => []

private theorem colSpecT_0_eq : ∀ col : Fin 26, colSpecT 0 col = colTab0T col := by decide
private theorem colSpecT_4_eq : ∀ col : Fin 26, colSpecT 4 col = colTab4T col := by decide

private theorem u1VecB2_pencil {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc03 : c 0 + c 3 = 0)
    (ha0 : a 0 = 0) (ha2 : a 2 = 0) (ha5 : a 5 = 0) (ha14 : a 1 = a 4)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (col : Fin 26) :
    ∑ r : Fin 15, u1VecB2 r * tauMat (fun _ ↦ cagVec c a g) 4 r col =
      ∑ r : Fin 15, (-(g 0)⁻¹ • ellVecB2 (a 1) (g 0) (g 3)) r *
        tauMat (fun _ ↦ cagVec c a g) 0 r col := by
  rw [sum_col_eq_evalColT _ _ 4 col _ (colSpecT_4_eq col),
    sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col)]
  fin_cases col <;>
    simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hc1, hc2, ha0, ha2, ha5,
      ha14, hg1, hg2, mul_inv_cancel₀ hg0, inv_mul_cancel₀ hg0] <;>
    first | ring | (field_simp [hg0]; linear_combination hc03)

private theorem ellVecB2_pencil {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc03 : c 0 + c 3 = 0)
    (ha0 : a 0 = 0) (ha2 : a 2 = 0) (ha5 : a 5 = 0) (ha14 : a 1 = a 4)
    (hg1 : g 1 = 0) (hg2 : g 2 = 0) (col : Fin 26) :
    ∑ r : Fin 15, ellVecB2 (a 1) (g 0) (g 3) r * tauMat (fun _ ↦ cagVec c a g) 4 r col =
      ∑ r : Fin 15, (g 3 • u1VecB2) r * tauMat (fun _ ↦ cagVec c a g) 0 r col := by
  rw [sum_col_eq_evalColT _ _ 4 col _ (colSpecT_4_eq col),
    sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col)]
  fin_cases col <;>
    simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hc1, hc2, ha0, ha2, ha5,
      ha14, hg1, hg2] <;>
    first | ring | linear_combination hc03 | linear_combination -hc03

set_option maxHeartbeats 800000 in
/-- **Unified 13D Closure on `S = {0, 4}` for ALL 7 Nonzero Subcases of Survivor Branch 2:**
`u₁⊥ ∩ ℓ'⊥ ⊆ kerImgClosure {0, 4} Q b` unconditionally whenever `c 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 3 ≠ 0`
and `g 0 ≠ 0, g 3 ≠ 0, g 0 ≠ g 3, g 0 + g 3 ≠ 0`! -/
private theorem branch2_13D_closure [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc03 : c 0 + c 3 = 0)
    (ha0 : a 0 = 0) (ha2 : a 2 = 0) (ha5 : a 5 = 0) (ha14 : a 1 = a 4)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0)
    (hg_ne : g 0 ≠ g 3) (hg_sum : g 0 + g 3 ≠ 0)
    (hnz : c 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 3 ≠ 0) :
    ∀ w : Vertex 4 → K, w top4V = 0 →
      (∑ r : Fin 15, u1VecB2 r * w (v4Low r) = 0) →
      (∑ r : Fin 15, ellVecB2 (a 1) (g 0) (g 3) r * w (v4Low r) = 0) →
      w ∈ kerImgClosure S04T Q b := by
  let W_inv : Submodule K (Fin 15 → K) :=
    Submodule.span K ({u1VecB2, ellVecB2 (a 1) (g 0) (g 3)} : Set (Fin 15 → K))
  have hmem_W (U : Fin 15 → K) : U ∈ W_inv ↔ ∃ α β : K, U = α • u1VecB2 + β • ellVecB2 (a 1) (g 0) (g 3) := by
    rw [Submodule.mem_span_pair]; constructor
    · rintro ⟨α, β, h⟩; exact ⟨α, β, h.symm⟩
    · rintro ⟨α, β, h⟩; exact ⟨α, β, h.symm⟩
  have hW_inv : ∀ W ∈ W_inv, ∃ W' ∈ W_inv, ∀ col : Fin 26,
      ∑ r : Fin 15, W r * tauMat (fun _ ↦ cagVec c a g) 4 r col =
        ∑ r : Fin 15, W' r * tauMat (fun _ ↦ cagVec c a g) 0 r col := by
    intro W hW
    obtain ⟨α, β, rfl⟩ := (hmem_W W).mp hW
    refine ⟨(β * g 3) • u1VecB2 + (-(α * (g 0)⁻¹)) • ellVecB2 (a 1) (g 0) (g 3),
      (hmem_W _).mpr ⟨_, _, rfl⟩, fun col ↦ ?_⟩
    have h1 := u1VecB2_pencil hc1 hc2 hc03 ha0 ha2 ha5 ha14 hg0 hg1 hg2 col
    have h2 := ellVecB2_pencil hc1 hc2 hc03 ha0 ha2 ha5 ha14 hg1 hg2 col
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum] at h1 h2 ⊢
    rw [h1, h2]; ring
  by_contra hnot
  push Not at hnot
  obtain ⟨w₀, hw₀_top, hw₀_u1, hw₀_ell, hw₀_not⟩ := hnot
  have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ W ∈ W_inv, ∑ r : Fin 15, W r * w (v4Low r) = 0) → w ∈ kerImgClosure S04T Q b := by
    intro hall; apply hw₀_not; refine hall w₀ hw₀_top fun W hW ↦ ?_
    obtain ⟨α, β, rfl⟩ := (hmem_W W).mp hW
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw₀_u1, hw₀_ell, mul_zero, add_zero]
  obtain ⟨U, W, lam, hU_notW, hW_mem, hrel⟩ :=
    exists_left_gen_eigenvector_of_not_le hG (by decide : (0 : Fin 5) ∈ S04T)
      (by decide : (4 : Fin 5) ∈ S04T) (surj_face0_t hG hg0) W_inv hW_inv hnot_sub
  obtain ⟨α, β, rfl⟩ := (hmem_W W).mp hW_mem
  have hc3_eq : c 3 = -c 0 := eq_neg_of_add_eq_zero_right hc03
  by_cases hlam_sq : g 0 * lam ^ 2 + g 3 = 0
  · -- **Generalized eigenvector at `g 3 = -g 0 * lam ^ 2`:** subtract `(U 6 - g 0 * U 12) • u₁ + (-U 12) • ℓ'`!
    have hg3_eq : g 3 = -(g 0 * lam ^ 2) := eq_neg_of_add_eq_zero_right hlam_sq
    have hlam0 : lam ≠ 0 := fun h0 ↦ hg3 (by rw [hg3_eq, h0]; ring)
    have hlam_p1 : lam + 1 ≠ 0 := fun h0 ↦ by
      have hl : lam = -1 := eq_neg_of_add_eq_zero_left h0
      exact hg_sum (by rw [hg3_eq, hl]; ring)
    have hlam_m1 : lam - 1 ≠ 0 := fun h0 ↦ by
      have hl : lam = 1 := sub_eq_zero.mp h0
      exact hg_sum (by rw [hg3_eq, hl]; ring)
    let p₁ : K := U 6 - g 0 * U 12
    let p₂ : K := -U 12
    let V : Fin 15 → K := U - (p₁ • u1VecB2 + p₂ • ellVecB2 (a 1) (g 0) (g 3))
    let al' : K := α - (p₂ * g 3 - lam * p₁)
    let be' : K := β - (-(p₁ * (g 0)⁻¹) - lam * p₂)
    have hV6 : V 6 = 0 := by simp [V, p₁, p₂, u1VecB2, ellVecB2]; ring
    have hV12 : V 12 = 0 := by simp [V, p₁, p₂, u1VecB2, ellVecB2]
    have hVrel (col : Fin 26) :
        evalColT V (cagVec c a g) (colTab4T col) - lam * evalColT V (cagVec c a g) (colTab0T col) =
          al' * evalColT u1VecB2 (cagVec c a g) (colTab0T col) +
            be' * evalColT (ellVecB2 (a 1) (g 0) (g 3)) (cagVec c a g) (colTab0T col) := by
      have h0 := hrel col
      have h1 := u1VecB2_pencil hc1 hc2 hc03 ha0 ha2 ha5 ha14 hg0 hg1 hg2 col
      have h2 := ellVecB2_pencil hc1 hc2 hc03 ha0 ha2 ha5 ha14 hg1 hg2 col
      rw [← sum_col_eq_evalColT _ _ 4 col _ (colSpecT_4_eq col),
        ← sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col),
        ← sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col),
        ← sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col)]
      simp only [V, al', be', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h0 h1 h2 ⊢
      rw [h1, h2]; linear_combination h0
    have e22 : V 11 * g 3 - V 14 * g 0 * lam = 0 := by
      have := hVrel 22; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec] at this
      linear_combination this
    have e24 : V 13 * g 0 + be' * g 0 = 0 := by
      have := hVrel 24; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hV6, hV12, hg1] at this
      linear_combination this
    have e20 : V 9 - al' + be' * g 0 = 0 := by
      have := hVrel 20; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hV6, hV12, hg1, hg2] at this
      linear_combination this
    have e17 : V 13 * g 3 - V 9 * lam - al' = 0 := by
      have := hVrel 17; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hV6, hV12, hg2] at this
      linear_combination this
    have e25 : -V 11 * g 0 * lam + V 11 * g 0 + V 5 = 0 := by
      have := hVrel 25; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hV12] at this
      linear_combination this
    have e21 : -V 5 * lam + V 8 - be' * g 0 = 0 := by
      have := hVrel 21; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hV12, hg1] at this
      linear_combination this
    have e18 : V 10 - V 8 * lam + al' = 0 := by
      have := hVrel 18; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hV12, hg2] at this
      linear_combination this
    have e16 : -V 10 * lam - V 13 * g 3 * lam - V 14 * g 3 * lam + V 14 * g 3 = 0 := by
      have := hVrel 16; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec] at this
      linear_combination this
    have e23 : -V 13 * g 0 * lam + V 14 * g 0 + V 7 - be' * g 0 = 0 := by
      have := hVrel 23; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hg2] at this
      linear_combination this
    have e19 : -V 11 * g 3 * lam - V 7 * lam + al' = 0 := by
      have := hVrel 19; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hV12, hg1] at this
      linear_combination -this
    have hV14_eq : V 14 = -lam * V 11 := by
      have h : g 0 * lam * (V 14 + lam * V 11) = 0 := by rw [hg3_eq] at e22; linear_combination -e22
      have h' : V 14 + lam * V 11 = 0 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero hg0 hlam0)
      linear_combination h'
    have hbe_eq : be' = -V 13 := by
      have h : g 0 * (be' + V 13) = 0 := by linear_combination e24
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hg0)
    have hal_eq : al' = -(g 0 * lam * V 13) := by
      have h : (lam + 1) * (al' + g 0 * lam * V 13) = 0 := by
        rw [hg3_eq] at e17; rw [hbe_eq] at e20; linear_combination -e17 - lam * e20
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hlam_p1)
    have h16' : g 0 * lam ^ 3 * (2 * V 11 * (lam - 1) - V 13) = 0 := by
      rw [hg3_eq] at e16
      rw [hV14_eq] at e16; rw [hbe_eq] at e21; rw [hal_eq] at e18
      linear_combination -e16 - lam * e18 - lam ^ 2 * e21 - lam ^ 3 * e25
    have h19' : g 0 * lam ^ 2 * (V 11 * (lam - 1) - V 13) = 0 := by
      rw [hg3_eq, hal_eq] at e19; rw [hV14_eq, hbe_eq] at e23
      linear_combination e19 + lam * e23
    have hA : 2 * V 11 * (lam - 1) - V 13 = 0 :=
      (mul_eq_zero.mp h16').resolve_left (mul_ne_zero hg0 (pow_ne_zero 3 hlam0))
    have hB : V 11 * (lam - 1) - V 13 = 0 :=
      (mul_eq_zero.mp h19').resolve_left (mul_ne_zero hg0 (pow_ne_zero 2 hlam0))
    have hV11 : V 11 = 0 := (mul_eq_zero.mp (show V 11 * (lam - 1) = 0 by linear_combination hA - hB)).resolve_right hlam_m1
    have hV13 : V 13 = 0 := by rw [hV11] at hB; linear_combination -hB
    have hV14 : V 14 = 0 := by rw [hV14_eq, hV11, mul_zero]
    have hbe0 : be' = 0 := by rw [hbe_eq, hV13, neg_zero]
    have hal0 : al' = 0 := by rw [hal_eq, hV13, mul_zero, neg_zero]
    have hV5 : V 5 = 0 := by rw [hV11] at e25; linear_combination e25
    have hV7 : V 7 = 0 := by rw [hV13, hV14, hbe0] at e23; linear_combination e23
    have hV8 : V 8 = 0 := by rw [hV5, hbe0] at e21; linear_combination e21
    have hV9 : V 9 = 0 := by rw [hal0, hbe0] at e20; linear_combination e20
    have hV10 : V 10 = 0 := by rw [hV8, hal0] at e18; linear_combination e18
    have hV0 : V 0 = 0 := by
      have := hVrel 1; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hV11, hV12, hV13, hV14, hal0, hbe0] at this
      exact this.resolve_left hlam0
    have hV1 : V 1 = 0 := by
      have := hVrel 6; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, ha5, hV12, hV13, hV14, hal0, hbe0] at this
      exact this.resolve_left hlam0
    have hV2 : V 2 = 0 := by
      have := hVrel 7; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, ha5, hV11, hV12, hV13, hV14, hal0, hbe0] at this
      exact this.resolve_left hlam0
    have hV3 : V 3 = 0 := by
      have := hVrel 8; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, hV11, hV12, hV13, hV14, hal0, hbe0] at this
      exact this.resolve_left hlam0
    have hV4 : V 4 = 0 := by
      have := hVrel 15; simp [colTab0T, colTab4T, evalColT, u1VecB2, ellVecB2, cagVec, ha0] at this
      exact this
    have hV0_all : V = 0 := funext fun r ↦ by
      fin_cases r <;> first
        | exact hV0 | exact hV1 | exact hV2 | exact hV3 | exact hV4 | exact hV5 | exact hV6
        | exact hV7 | exact hV8 | exact hV9 | exact hV10 | exact hV11 | exact hV12 | exact hV13 | exact hV14
    apply hU_notW
    exact (hmem_W U).mpr ⟨p₁, p₂, sub_eq_zero.mp hV0_all⟩
  · -- **Pure eigenvector with `g 0 * lam ^ 2 + g 3 ≠ 0`:** invert `(T* - lam I)` on `span{u₁, ℓ'}`!
    let Δ : K := g 0 * lam ^ 2 + g 3
    let q₁ : K := (-(lam * g 0 * α) - g 0 * g 3 * β) / Δ
    let q₂ : K := (α - lam * g 0 * β) / Δ
    let U' : Fin 15 → K := U - (q₁ • u1VecB2 + q₂ • ellVecB2 (a 1) (g 0) (g 3))
    have hU'_ne : U' ≠ 0 := fun h0 ↦ hU_notW ((hmem_W U).mpr ⟨q₁, q₂, sub_eq_zero.mp h0⟩)
    have hU'rel (col : Fin 26) :
        evalColT U' (cagVec c a g) (colTab4T col) = lam * evalColT U' (cagVec c a g) (colTab0T col) := by
      have h0 := hrel col
      have h1 := u1VecB2_pencil hc1 hc2 hc03 ha0 ha2 ha5 ha14 hg0 hg1 hg2 col
      have h2 := ellVecB2_pencil hc1 hc2 hc03 ha0 ha2 ha5 ha14 hg1 hg2 col
      rw [← sum_col_eq_evalColT _ _ 4 col _ (colSpecT_4_eq col),
        ← sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col)]
      simp only [U', Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h0 h1 h2 ⊢
      rw [h1, h2]
      have hΔ_ne : Δ ≠ 0 := hlam_sq
      have hq1 : q₂ * g 3 - lam * q₁ = α := by dsimp only [q₁, q₂]; field_simp [hΔ_ne]; dsimp only [Δ]; ring
      have hq2 : -(q₁ * (g 0)⁻¹) - lam * q₂ = β := by dsimp only [q₁, q₂]; field_simp [hΔ_ne, hg0]; dsimp only [Δ]; ring
      have hsub := show (∑ r : Fin 15, U r * tauMat (fun _ ↦ cagVec c a g) 4 r col) -
          (q₁ * (-(g 0)⁻¹ * ∑ r : Fin 15, ellVecB2 (a 1) (g 0) (g 3) r * tauMat (fun _ ↦ cagVec c a g) 0 r col) +
           q₂ * (g 3 * ∑ r : Fin 15, u1VecB2 r * tauMat (fun _ ↦ cagVec c a g) 0 r col)) -
          lam * ((∑ r : Fin 15, U r * tauMat (fun _ ↦ cagVec c a g) 0 r col) -
            (q₁ * ∑ r : Fin 15, u1VecB2 r * tauMat (fun _ ↦ cagVec c a g) 0 r col +
             q₂ * ∑ r : Fin 15, ellVecB2 (a 1) (g 0) (g 3) r * tauMat (fun _ ↦ cagVec c a g) 0 r col)) = 0 by
        linear_combination h0 - hq1 * (∑ r : Fin 15, u1VecB2 r * tauMat (fun _ ↦ cagVec c a g) 0 r col) -
          hq2 * (∑ r : Fin 15, ellVecB2 (a 1) (g 0) (g 3) r * tauMat (fun _ ↦ cagVec c a g) 0 r col)
      exact sub_eq_zero.mp hsub
    -- Unpack cols 16..25 for pure eigenvector `U'`:
    have e16 : U' 14 * g 3 = lam * (U' 10 + U' 13 * g 3 + U' 14 * g 3) := by
      have := hU'rel 16; simp [colTab0T, colTab4T, evalColT, cagVec] at this; linear_combination this
    have e17 : U' 13 * g 3 = lam * (U' 9 + U' 12 * g 3) := by
      have := hU'rel 17; simp [colTab0T, colTab4T, evalColT, cagVec, hg2] at this; linear_combination this
    have e18 : U' 10 = lam * U' 8 := by
      have := hU'rel 18; simp [colTab0T, colTab4T, evalColT, cagVec, hg2] at this; linear_combination this
    have e19 : U' 12 * g 3 = lam * (U' 7 + U' 11 * g 3) := by
      have := hU'rel 19; simp [colTab0T, colTab4T, evalColT, cagVec, hg1] at this; linear_combination this
    have e20 : U' 9 = lam * U' 6 := by
      have := hU'rel 20; simp [colTab0T, colTab4T, evalColT, cagVec, hg1, hg2] at this; linear_combination this
    have e21 : U' 8 = lam * U' 5 := by
      have := hU'rel 21; simp [colTab0T, colTab4T, evalColT, cagVec, hg1] at this; linear_combination this
    have e22 : U' 11 * g 3 = lam * (U' 14 * g 0) := by
      have := hU'rel 22; simp [colTab0T, colTab4T, evalColT, cagVec] at this; linear_combination this
    have e23 : U' 7 + U' 14 * g 0 = lam * (U' 13 * g 0) := by
      have := hU'rel 23; simp [colTab0T, colTab4T, evalColT, cagVec, hg2] at this; linear_combination this
    have e24 : U' 6 + U' 13 * g 0 = lam * (U' 12 * g 0) := by
      have := hU'rel 24; simp [colTab0T, colTab4T, evalColT, cagVec, hg1] at this; linear_combination this
    have e25 : U' 5 + U' 11 * g 0 + U' 12 * g 0 = lam * (U' 11 * g 0) := by
      have := hU'rel 25; simp [colTab0T, colTab4T, evalColT, cagVec] at this; linear_combination this
    -- Show `lam ≠ 0` and `U' 14 ≠ 0` (hence `U' 11 ≠ 0`):
    have hlam0 : lam ≠ 0 := by
      intro h0
      have h14 : U' 14 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul] at e16; exact e16)).resolve_right hg3
      have h13 : U' 13 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul] at e17; exact e17)).resolve_right hg3
      have h12 : U' 12 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul] at e19; exact e19)).resolve_right hg3
      have h11 : U' 11 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul] at e22; exact e22)).resolve_right hg3
      have h10 : U' 10 = 0 := by rw [h0, zero_mul] at e18; exact e18
      have h9 : U' 9 = 0 := by rw [h0, zero_mul] at e20; exact e20
      have h8 : U' 8 = 0 := by rw [h0, zero_mul] at e21; exact e21
      have h7 : U' 7 = 0 := by rw [h0, h14] at e23; linear_combination e23
      have h6 : U' 6 = 0 := by rw [h0, h13] at e24; linear_combination e24
      have h5 : U' 5 = 0 := by rw [h0, h11, h12] at e25; linear_combination e25
      have h0' : U' 0 = 0 := by have := hU'rel 5; simp [colTab0T, colTab4T, evalColT, cagVec, h0, h11, h12, h13, h14] at this; exact this
      have h1' : U' 1 = 0 := by have := hU'rel 9; simp [colTab0T, colTab4T, evalColT, cagVec, h0, h12, h13, h14] at this; exact this
      have h2' : U' 2 = 0 := by have := hU'rel 12; simp [colTab0T, colTab4T, evalColT, cagVec, h0, h11, h13, h14] at this; exact this
      have h3' : U' 3 = 0 := by have := hU'rel 14; simp [colTab0T, colTab4T, evalColT, cagVec, h0, h11, h12, h14] at this; exact this
      have h4' : U' 4 = 0 := by have := hU'rel 15; simp [colTab0T, colTab4T, evalColT, cagVec, h0, ha0] at this; exact this
      exact hU'_ne (funext fun r ↦ by
        fin_cases r <;> first
          | exact h0' | exact h1' | exact h2' | exact h3' | exact h4'
          | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
          | exact h11 | exact h12 | exact h13 | exact h14)
    have hU14_ne : U' 14 ≠ 0 := by
      intro h14
      have h11 : U' 11 = 0 := (mul_eq_zero.mp (by rw [h14] at e22; linear_combination e22)).resolve_right hg3
      have h5_eq : U' 5 = -(g 0 * U' 12) := by rw [h11] at e25; linear_combination e25
      have h10_eq : U' 10 = -(lam ^ 2 * g 0 * U' 12) := by rw [e18, e21, h5_eq]; ring
      have h13_12 : g 3 * U' 13 = lam ^ 2 * g 0 * U' 12 := by
        have h : lam * (g 3 * U' 13 - lam ^ 2 * g 0 * U' 12) = 0 := by
          rw [h14, h10_eq] at e16; linear_combination -e16
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hlam0)
      have h12_13 : g 3 * U' 12 = lam ^ 2 * g 0 * U' 13 := by
        rw [h11] at e19; rw [h14] at e23; linear_combination e19 + lam * e23
      have h12_sq : (g 0 * lam ^ 2 - g 3) * (g 0 * lam ^ 2 + g 3) * U' 12 = 0 := by
        linear_combination -g 3 * h12_13 - lam ^ 2 * g 0 * h13_12
      have h12_lin : (g 0 * lam ^ 2 - g 3) * U' 12 = 0 := by
        have := mul_eq_zero.mp (show ((g 0 * lam ^ 2 - g 3) * U' 12) * (g 0 * lam ^ 2 + g 3) = 0 by linear_combination h12_sq)
        exact this.resolve_right hlam_sq
      have h12 : U' 12 = 0 := by
        by_contra h12_ne
        have hsq : g 3 = g 0 * lam ^ 2 := (sub_eq_zero.mp ((mul_eq_zero.mp h12_lin).resolve_right h12_ne)).symm
        have h13_eq : U' 13 = U' 12 := by
          have : g 3 * (U' 13 - U' 12) = 0 := by rw [hsq] at h13_12 ⊢; linear_combination h13_12
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hg3)
        have h2lam : 2 * g 3 * (lam - 1) * U' 12 = 0 := by
          rw [h13_eq] at e17 e24
          have := show g 3 * U' 12 - lam * (lam * (lam * (U' 12 * g 0) - U' 12 * g 0) + U' 12 * g 3) = 0 by
            rw [e20] at e17; linear_combination e17 + lam ^ 2 * e24
          rw [hsq] at this ⊢; linear_combination -this
        have hlam1 : lam = 1 := by
          have := (mul_eq_zero.mp h2lam).resolve_right h12_ne
          have h2g3 : (2 : K) * g 3 ≠ 0 := mul_ne_zero two_ne_zero hg3
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (2 * g 3) * (lam - 1) = 0 by linear_combination this)).resolve_left h2g3)
        rw [hlam1, one_pow, mul_one] at hsq
        exact hg_ne hsq.symm
      have h13 : U' 13 = 0 := (mul_eq_zero.mp (by rw [h12] at h13_12; linear_combination h13_12)).resolve_left hg3
      have h5 : U' 5 = 0 := by rw [h5_eq, h12, mul_zero, neg_zero]
      have h6 : U' 6 = 0 := by rw [h12, h13] at e24; linear_combination e24
      have h7 : U' 7 = 0 := by rw [h13, h14] at e23; linear_combination e23
      have h8 : U' 8 = 0 := by rw [e21, h5, mul_zero]
      have h9 : U' 9 = 0 := by rw [e20, h6, mul_zero]
      have h10 : U' 10 = 0 := by rw [e18, h8, mul_zero]
      have h0' : U' 0 = 0 := by
        have := hU'rel 1; simp [colTab0T, colTab4T, evalColT, cagVec, h11, h12, h13, h14] at this
        exact this.resolve_left hlam0
      have h1' : U' 1 = 0 := by
        have := hU'rel 6; simp [colTab0T, colTab4T, evalColT, cagVec, ha5] at this
        exact this.resolve_left hlam0
      have h2' : U' 2 = 0 := by
        have := hU'rel 7; simp [colTab0T, colTab4T, evalColT, cagVec, ha5, h13, h14] at this
        exact this.resolve_left hlam0
      have h3' : U' 3 = 0 := by
        have := hU'rel 8; simp [colTab0T, colTab4T, evalColT, cagVec, h11, h12, h13, h14] at this
        exact this.resolve_left hlam0
      have h4' : U' 4 = 0 := by
        have := hU'rel 15; simp [colTab0T, colTab4T, evalColT, cagVec, ha0] at this; exact this
      exact hU'_ne (funext fun r ↦ by
        fin_cases r <;> first
          | exact h0' | exact h1' | exact h2' | exact h3' | exact h4'
          | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
          | exact h11 | exact h12 | exact h13 | exact h14)
    have hU11_ne : U' 11 ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at e22
      exact mul_ne_zero (mul_ne_zero hlam0 hU14_ne) hg0 (by linear_combination -e22)
    -- Now 3 one-line column equations kill `c 0`, `a 1`, `a 3`!
    have hc0 : c 0 = 0 := by
      have := hU'rel 2; simp [colTab0T, colTab4T, evalColT, cagVec, hc1] at this
      exact this.resolve_left hU11_ne
    have ha1 : a 1 = 0 := by
      have := hU'rel 11; simp [colTab0T, colTab4T, evalColT, cagVec, ha2, ha14] at this
      have hfac : lam * U' 14 * (g 0 - g 3) * a 4 = 0 := by
        linear_combination g 3 * this - a 4 * e22
      have hne : lam * U' 14 * (g 0 - g 3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hlam0 hU14_ne) (sub_ne_zero.mpr hg_ne)
      rw [← ha14] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left hne
    have ha4 : a 4 = 0 := ha14 ▸ ha1
    have hU2 : U' 2 = 0 := by
      have := hU'rel 7; simp [colTab0T, colTab4T, evalColT, cagVec, ha5, ha4] at this
      exact this.resolve_left hlam0
    have ha3 : a 3 = 0 := by
      have := hU'rel 12; simp [colTab0T, colTab4T, evalColT, cagVec, ha1, hU2] at this
      exact this.resolve_left hU11_ne
    rcases hnz with h1 | h2 | h3
    · exact h1 hc0
    · exact h2 ha1
    · exact h3 ha3

private theorem eval_aeval_T {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (y : τ → K) (P : MvPolynomial σ K) :
    eval y (aeval f P) = eval (fun i ↦ eval y (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem isHomog_sum_eq_T {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa [Finsupp.weight_apply] using hP hs

private theorem wt_v4Low_ne4_T (r : Fin 15) : Cube.weight (v4Low r) ≠ 4 := by
  revert r; decide

private theorem v4Low_6_eq_T : v4Low 6 = w2V 1 := by decide
private theorem v4Low_8_eq_T : v4Low 8 = w2V 3 := by decide
private theorem v4Low_11_eq_T : v4Low 11 = lagW3 0 := by decide
private theorem v4Low_12_eq_T : v4Low 12 = lagW3 1 := by decide
private theorem v4Low_13_eq_T : v4Low 13 = lagW3 2 := by decide
private theorem v4Low_14_eq_T : v4Low 14 = lagW3 3 := by decide

private theorem weightFin5_eq_T (v : Vertex 4) :
    weightFin5 v = ⟨Cube.weight v, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)⟩ := by
  revert v; decide

private theorem eq_bot4V_of_weight_zero_T (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_weight_four_T (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem insertNth_bool_inj (m : Fin 5) (b : Bool) :
    Function.Injective (Fin.insertNth (α := fun _ ↦ Bool) m b) := fun x y h ↦ by
  have := congrArg (Fin.removeNth m) h
  simpa [Fin.removeNth_insertNth] using this

private theorem eval_smul_of_isHomogeneous_T {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (hP : P.IsHomogeneous d) (t : K) (w : σ → K) :
    eval (t • w) P = t ^ d * eval w P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsd : s.sum (fun _ e ↦ e) = d := isHomog_sum_eq_T hP (mem_support_iff.mp hs)
  have hprod : ∏ v ∈ s.support, (t • w) v ^ s v = t ^ d * ∏ v ∈ s.support, w v ^ s v := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ v ∈ s.support, s v = d := hsd
    rw [hsum]
  rw [hprod]; ring

private theorem aeval_aeval_poly_T {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (g : τ → Polynomial K) (P : MvPolynomial σ K) :
    aeval g (aeval f P) = aeval (fun i ↦ aeval g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, ih]

private theorem eval_poly_aeval_T {σ : Type*} (f : σ → Polynomial K) (s : K)
    (P : MvPolynomial σ K) :
    Polynomial.eval s (aeval f P) = eval (fun v ↦ Polynomial.eval s (f v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]

private theorem coeff_aeval_C_mul_X_T (w : Vertex 4 → K) (a : ℕ) (F : MvPolynomial (Vertex 4) K) :
    (aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X) F).coeff a =
      eval w (homogPartBT a F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [aeval_monomial, Finsupp.prod]
    have hprod : ∏ u ∈ s.support, (Polynomial.C (w u) * Polynomial.X) ^ s u =
        Polynomial.C (∏ u ∈ s.support, w u ^ s u) * Polynomial.X ^ (∑ u ∈ s.support, s u) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [Polynomial.algebraMap_eq, hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    have hhom : homogPartBT a (monomial s c) =
        if s.sum (fun _ e ↦ e) = a then monomial s c else 0 := by
      ext s'; rw [coeff_homogPartBT, coeff_monomial]
      by_cases hss : s = s'
      · subst hss; split_ifs <;> simp_all
      · split_ifs <;> simp [hss]
    rw [hhom, show (∑ u ∈ s.support, s u) = s.sum (fun _ e ↦ e) from rfl]
    by_cases h : s.sum (fun _ e ↦ e) = a
    · rw [if_pos h.symm, if_pos h, eval_monomial, Finsupp.prod]
    · rw [if_neg (Ne.symm h), if_neg h, map_zero]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq]
    have hadd : homogPartBT a (p + q) = homogPartBT a p + homogPartBT a q := by
      ext s; simp only [coeff_homogPartBT, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; split_ifs <;> simp
    rw [hadd, map_add]

private theorem eval_zero_eq_coeff_zero_T {σ : Type*} [DecidableEq σ]
    (P : MvPolynomial σ K) : eval (0 : σ → K) P = P.coeff 0 := by
  rw [MvPolynomial.eval_eq]
  by_cases h0 : (0 : σ →₀ ℕ) ∈ P.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs0
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs0
      have hp : (∏ i ∈ s.support, (0 : σ → K) i ^ s i) = 0 :=
        Finset.prod_eq_zero hv (zero_pow (Finsupp.mem_support_iff.mp hv))
      rw [hp, mul_zero]
    · intro hnot; exact absurd h0 hnot
  · rw [notMem_support_iff.mp h0]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs0 : s ≠ 0 := fun h ↦ h0 (h ▸ hs)
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs0
    have hp : (∏ i ∈ s.support, (0 : σ → K) i ^ s i) = 0 :=
      Finset.prod_eq_zero hv (zero_pow (Finsupp.mem_support_iff.mp hv))
    rw [hp, mul_zero]

private theorem shiftPolyBT_eq_aeval_T {σ : Type*} [DecidableEq σ] (base : σ → K)
    (P : MvPolynomial σ K) :
    shiftPolyBT base P = aeval (fun v ↦ X v + C (base v)) P := by
  unfold shiftPolyBT
  rw [MvPolynomial.aeval_def, MvPolynomial.algebraMap_eq]

private theorem degreeOf_shiftPolyBT_le_T {σ : Type*} [DecidableEq σ] (base : σ → K)
    (P : MvPolynomial σ K) (v : σ) :
    (shiftPolyBT base P).degreeOf v ≤ P.degreeOf v := by
  rw [shiftPolyBT_eq_aeval_T]
  conv_lhs => rw [P.as_sum, map_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add]
  refine (degreeOf_prod_le v _ _).trans ?_
  have hterm (u : σ) : ((X u + C (base u) : MvPolynomial σ K) ^ s u).degreeOf v ≤
      if u = v then s u else 0 := by
    refine (degreeOf_pow_le v _ _).trans ?_
    have hlin : (X u + C (base u) : MvPolynomial σ K).degreeOf v ≤ if u = v then 1 else 0 := by
      refine (degreeOf_add_le v _ _).trans (max_le ?_ (by rw [degreeOf_C]; exact Nat.zero_le _))
      rw [degreeOf_X]; by_cases huv : u = v
      · subst huv; simp
      · simp [huv, Ne.symm huv]
    by_cases huv : u = v
    · subst huv; simp only [ite_true] at hlin ⊢; nlinarith
    · simp only [huv, ite_false] at hlin ⊢
      have h0 : (X u + C (base u) : MvPolynomial σ K).degreeOf v = 0 := Nat.eq_zero_of_le_zero hlin
      rw [h0, mul_zero]
  refine (Finset.sum_le_sum fun u _ ↦ hterm u).trans ?_
  by_cases hm : v ∈ s.support
  · rw [Finset.sum_ite_eq' s.support v, ite_eq_left hm]; exact monomial_le_degreeOf v hs
  · rw [Finset.sum_ite_eq' s.support v, ite_eq_right hm]; exact Nat.zero_le _

private theorem homogPart_zero_shift_eq_zero_T {σ : Type*} [DecidableEq σ]
    (F : MvPolynomial σ K) (U : σ → K) (hU : eval U F = 0) :
    homogPartBT 0 (shiftPolyBT U F) = 0 := by
  ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hs : s.sum (fun _ e ↦ e) = 0
  · have hs0 : s = 0 := Finsupp.ext fun v ↦ by
      rw [Finsupp.zero_apply]; by_contra hne
      have hle := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      have hpos : 0 < s v := Nat.pos_of_ne_zero hne
      have : ∑ u ∈ s.support, s u = s.sum (fun _ e ↦ e) := rfl; omega
    subst hs0; simp only [Finsupp.sum_zero_index, ↓reduceIte]
    rw [← eval_zero_eq_coeff_zero_T, shiftPolyBT_eq_aeval_T, eval_aeval_T]
    have hfun : (fun v ↦ eval (0 : σ → K) (X v + C (U v))) = U := funext fun v ↦ by simp
    rw [hfun, hU]
  · rw [ite_eq_right hs]

private theorem exists_coeff_ne_zero_totalDegree_T {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ s : σ →₀ ℕ, P.coeff s ≠ 0 ∧ s.sum (fun _ e ↦ e) = P.totalDegree := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr hP)
    (fun s ↦ s.sum (fun _ e ↦ e))
  exact ⟨s, mem_support_iff.mp hs, hmax.symm⟩

private theorem homogPartBT_top_mul_T {σ : Type*} [DecidableEq σ]
    (P W : MvPolynomial σ K) :
    homogPartBT (P.totalDegree + W.totalDegree) (P * W) =
      homogPartBT P.totalDegree P * homogPartBT W.totalDegree W := by
  ext s; rw [coeff_homogPartBT, MvPolynomial.coeff_mul]
  split_ifs with hsm
  · rw [MvPolynomial.coeff_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx1 : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
    have hsum : x.1.sum (fun _ n ↦ n) + x.2.sum (fun _ n ↦ n) = P.totalDegree + W.totalDegree := by
      rw [← hsm, ← hx1]; simp [Finsupp.sum_add_index']
    rw [coeff_homogPartBT, coeff_homogPartBT]
    by_cases h1' : x.1.sum (fun _ n ↦ n) = P.totalDegree
    · have h2' : x.2.sum (fun _ n ↦ n) = W.totalDegree := by omega
      rw [if_pos h1', if_pos h2']
    · rw [if_neg h1', zero_mul]
      by_cases hc1 : P.coeff x.1 = 0
      · rw [hc1, zero_mul]
      · have := le_totalDegree (mem_support_iff.mpr hc1)
        have hc2 : W.coeff x.2 = 0 := by by_contra hne; have := le_totalDegree (mem_support_iff.mpr hne); omega
        rw [hc2, mul_zero]
  · symm; rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
    rw [coeff_homogPartBT, coeff_homogPartBT]
    by_cases h1' : x.1.sum (fun _ n ↦ n) = P.totalDegree
    · by_cases h2' : x.2.sum (fun _ n ↦ n) = W.totalDegree
      · exfalso; apply hsm; rw [← hx1]; simp [Finsupp.sum_add_index', h1', h2']
      · rw [if_neg h2', mul_zero]
    · rw [if_neg h1', zero_mul]

private theorem isHomogeneous_of_mul_isHomogeneous_T {σ : Type*} [DecidableEq σ]
    {P Q : MvPolynomial σ K} {d : ℕ}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : (P * Q).IsHomogeneous d) :
    ∃ dP dQ : ℕ, dP + dQ = d ∧ P.IsHomogeneous dP ∧ Q.IsHomogeneous dQ := by
  have hP_top_ne : homogPartBT P.totalDegree P ≠ 0 := by
    obtain ⟨s, hs, htd⟩ := exists_coeff_ne_zero_totalDegree_T hP
    intro h0; exact hs (by
      have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s) h0
      rwa [coeff_homogPartBT, if_pos htd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have hQ_top_ne : homogPartBT Q.totalDegree Q ≠ 0 := by
    obtain ⟨s, hs, htd⟩ := exists_coeff_ne_zero_totalDegree_T hQ
    intro h0; exact hs (by
      have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s) h0
      rwa [coeff_homogPartBT, if_pos htd, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have htop_ne : homogPartBT (P.totalDegree + Q.totalDegree) (P * Q) ≠ 0 := by
    rw [homogPartBT_top_mul_T]; exact mul_ne_zero hP_top_ne hQ_top_ne
  have hsum_top : P.totalDegree + Q.totalDegree = d := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr htop_ne
    have hsc := mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hsc
    split_ifs at hsc with hsm
    · exact hsm.symm.trans (isHomog_sum_eq_T hPQ hsc)
    · exact absurd rfl hsc
  have hex_min (F : MvPolynomial σ K) (hF : F ≠ 0) : ∃ m : ℕ, homogPartBT m F ≠ 0 := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hF
    refine ⟨s.sum (fun _ e ↦ e), fun h0 ↦ mem_support_iff.mp hs ?_⟩
    have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff s) h0
    rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  classical
  set mP := Nat.find (hex_min P hP)
  set mQ := Nat.find (hex_min Q hQ)
  have hmP_ne : homogPartBT mP P ≠ 0 := Nat.find_spec (hex_min P hP)
  have hmQ_ne : homogPartBT mQ Q ≠ 0 := Nat.find_spec (hex_min Q hQ)
  have hmP_lt : ∀ k < mP, homogPartBT k P = 0 := fun k hk ↦ by by_contra h0; exact Nat.find_min (hex_min P hP) hk h0
  have hmQ_lt : ∀ k < mQ, homogPartBT k Q = 0 := fun k hk ↦ by by_contra h0; exact Nat.find_min (hex_min Q hQ) hk h0
  have hbot_mul : homogPartBT (mP + mQ) (P * Q) = homogPartBT mP P * homogPartBT mQ Q := by
    ext s; rw [coeff_homogPartBT, MvPolynomial.coeff_mul]
    split_ifs with hsm
    · rw [MvPolynomial.coeff_mul]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx1 : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
      have hsum : x.1.sum (fun _ n ↦ n) + x.2.sum (fun _ n ↦ n) = mP + mQ := by
        rw [← hsm, ← hx1]; simp [Finsupp.sum_add_index']
      rw [coeff_homogPartBT, coeff_homogPartBT]
      by_cases h1' : x.1.sum (fun _ n ↦ n) = mP
      · have h2' : x.2.sum (fun _ n ↦ n) = mQ := by omega
        rw [if_pos h1', if_pos h2']
      · rw [if_neg h1', zero_mul]
        by_cases hlt : x.1.sum (fun _ n ↦ n) < mP
        · have hc0 : P.coeff x.1 = 0 := by
            have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff x.1) (hmP_lt _ hlt)
            rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
          rw [hc0, zero_mul]
        · have hlt2 : x.2.sum (fun _ n ↦ n) < mQ := by omega
          have hc0 : Q.coeff x.2 = 0 := by
            have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff x.2) (hmQ_lt _ hlt2)
            rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
          rw [hc0, mul_zero]
    · symm; rw [MvPolynomial.coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
      rw [coeff_homogPartBT, coeff_homogPartBT]
      by_cases h1' : x.1.sum (fun _ n ↦ n) = mP
      · by_cases h2' : x.2.sum (fun _ n ↦ n) = mQ
        · exfalso; apply hsm; rw [← hx1]; simp [Finsupp.sum_add_index', h1', h2']
        · rw [if_neg h2', mul_zero]
      · rw [if_neg h1', zero_mul]
  have hsum_bot : mP + mQ = d := by
    have hbot_ne : homogPartBT (mP + mQ) (P * Q) ≠ 0 := by rw [hbot_mul]; exact mul_ne_zero hmP_ne hmQ_ne
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hbot_ne
    have hsc := mem_support_iff.mp hs
    rw [coeff_homogPartBT] at hsc
    split_ifs at hsc with hsm
    · exact hsm.symm.trans (isHomog_sum_eq_T hPQ hsc)
    · exact absurd rfl hsc
  have hmP_le : mP ≤ P.totalDegree := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hmP_ne
    have hsc := mem_support_iff.mp hs; rw [coeff_homogPartBT] at hsc
    split_ifs at hsc with hsm
    · exact hsm ▸ le_totalDegree (mem_support_iff.mpr hsc)
    · exact absurd rfl hsc
  have hmQ_le : mQ ≤ Q.totalDegree := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hmQ_ne
    have hsc := mem_support_iff.mp hs; rw [coeff_homogPartBT] at hsc
    split_ifs at hsc with hsm
    · exact hsm ▸ le_totalDegree (mem_support_iff.mpr hsc)
    · exact absurd rfl hsc
  have hP_eq : mP = P.totalDegree := by omega
  have hQ_eq : mQ = Q.totalDegree := by omega
  refine ⟨P.totalDegree, Q.totalDegree, hsum_top, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have hle := le_totalDegree (mem_support_iff.mpr hs)
    have hge : mP ≤ s.sum (fun _ e ↦ e) := by
      by_contra hlt; push Not at hlt
      have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff s) (hmP_lt _ hlt)
      rw [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
      exact hs this
    simpa [Finsupp.weight_apply] using (show s.sum (fun _ e ↦ e) = P.totalDegree by omega)
  · have hle := le_totalDegree (mem_support_iff.mpr hs)
    have hge : mQ ≤ s.sum (fun _ e ↦ e) := by
      by_contra hlt; push Not at hlt
      have := congrArg (fun G : MvPolynomial σ K ↦ G.coeff s) (hmQ_lt _ hlt)
      rw [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
      exact hs this
    simpa [Finsupp.weight_apply] using (show s.sum (fun _ e ↦ e) = Q.totalDegree by omega)

private theorem isUnit_iff_eq_C_T {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} (hu : IsUnit P) :
    ∃ α : K, α ≠ 0 ∧ P = C α := by
  obtain ⟨W, hW⟩ := hu.exists_right_inv
  have hPne : P ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hW; exact zero_ne_one hW
  have hWne : W ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hW; exact zero_ne_one hW
  obtain ⟨s₁, hs₁, htd₁⟩ := exists_coeff_ne_zero_totalDegree_T hPne
  obtain ⟨s₂, hs₂, htd₂⟩ := exists_coeff_ne_zero_totalDegree_T hWne
  have htop := homogPartBT_top_mul_T P W
  have hne1 : homogPartBT P.totalDegree P ≠ 0 := fun h0 ↦ hs₁ (by
    have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s₁) h0
    rwa [coeff_homogPartBT, if_pos htd₁, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have hne2 : homogPartBT W.totalDegree W ≠ 0 := fun h0 ↦ hs₂ (by
    have := congrArg (fun F : MvPolynomial σ K ↦ F.coeff s₂) h0
    rwa [coeff_homogPartBT, if_pos htd₂, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this)
  have htd0 : P.totalDegree = 0 := by
    by_contra hpos
    have h0 : homogPartBT (P.totalDegree + W.totalDegree) (1 : MvPolynomial σ K) = 0 := by
      ext s; rw [coeff_homogPartBT, coeff_one, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs h0'
      · subst h0'; simp at hs; omega
      · rfl
      · rfl
    rw [hW] at htop; exact mul_ne_zero hne1 hne2 (htop.symm.trans h0)
  have hPC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htd0
  exact ⟨P.coeff 0, fun h0 ↦ hPne (by rw [hPC, h0, map_zero]), hPC⟩

private theorem isHomogeneous_aeval_tauUpPolyT {Q : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} {P : MvPolynomial (Vertex 4) K} {d : ℕ}
    (i : Fin 5) (hP : P.IsHomogeneous d) :
    (aeval (tauUpPoly Q b i) P).IsHomogeneous d := by
  have h1 : (aeval (tauUpPoly Q b i) P).IsHomogeneous (1 * d) :=
    MvPolynomial.IsHomogeneous.aeval (n := 1) hP (tauUpPoly Q b i) fun v ↦ by
      unfold tauUpPoly
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ ↦ ?_
      simpa using (MvPolynomial.isHomogeneous_C (Vertex 5) _).mul (MvPolynomial.isHomogeneous_X K u)
  simpa only [one_mul] using h1

set_option maxHeartbeats 600000 in
private theorem shift_prod_top_coeff_T (e : Vertex 4 → K) (t : Vertex 4 →₀ ℕ) :
    (∏ v ∈ t.support, (X v + C (e v) : MvPolynomial (Vertex 4) K) ^ t v).coeff t = 1 ∧
    ∀ u, t.sum (fun _ n ↦ n) ≤ u.sum (fun _ n ↦ n) → u ≠ t →
      (∏ v ∈ t.support, (X v + C (e v) : MvPolynomial (Vertex 4) K) ^ t v).coeff u = 0 := by
  classical
  induction t using Finsupp.induction with
  | zero =>
    refine ⟨by simp, fun u _ hne ↦ ?_⟩
    simp only [Finsupp.support_zero, Finset.prod_empty, coeff_one]
    exact if_neg hne.symm
  | single_add v n t' hv hn ih =>
    have htv0 : t' v = 0 := Finsupp.notMem_support_iff.mp hv
    have hsupp : (Finsupp.single v n + t').support = insert v t'.support := by
      ext w; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert]
      by_cases hw : w = v
      · subst hw; simp [Finsupp.single_eq_same, htv0, hn]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hw), hw]
    have hprod_split :
        ∏ w ∈ (Finsupp.single v n + t').support,
          (X w + C (e w) : MvPolynomial (Vertex 4) K) ^ (Finsupp.single v n + t') w =
        (X v + C (e v)) ^ n * ∏ w ∈ t'.support, (X w + C (e w)) ^ t' w := by
      rw [hsupp, Finset.prod_insert hv]
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, htv0, add_zero]
      congr 1; refine Finset.prod_congr rfl fun w hw ↦ ?_
      have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
      rw [Finsupp.single_eq_of_ne hwv, zero_add]
    have hpow_td : ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ n).totalDegree ≤ n := by
      refine (totalDegree_pow _ _).trans ?_
      have h1' : (X v + C (e v) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
      nlinarith
    have hpow_top (u : Vertex 4 →₀ ℕ) (hu : n ≤ u.sum (fun _ k ↦ k)) :
        ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ n).coeff u =
          if u = Finsupp.single v n then 1 else 0 := by
      rw [add_pow, coeff_sum]
      have hterm (k : ℕ) :
          ((X v : MvPolynomial (Vertex 4) K) ^ k * C (e v) ^ (n - k) * (n.choose k : MvPolynomial (Vertex 4) K)).coeff u =
            (e v ^ (n - k) * (n.choose k : K)) * ((X v : MvPolynomial (Vertex 4) K) ^ k).coeff u := by
        rw [← map_pow, show (n.choose k : MvPolynomial (Vertex 4) K) = C (n.choose k : K) by simp,
          mul_assoc, ← map_mul, mul_comm, coeff_C_mul]
      simp_rw [hterm]
      by_cases hu_s : u = Finsupp.single v n
      · subst hu_s; rw [if_pos rfl, Finset.sum_eq_single n]
        · simp [coeff_X_pow]
        · intro k hk hkn
          have hlt : k < n := by have := Finset.mem_range.mp hk; omega
          have h0 : ((X v : MvPolynomial (Vertex 4) K) ^ k).coeff (Finsupp.single v n) = 0 := by
            rw [coeff_X_pow]; refine if_neg fun heq ↦ ?_
            have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) heq; simp at this; omega
          rw [h0, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
      · rw [if_neg hu_s]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hle : k ≤ n := by have := Finset.mem_range.mp hk; omega
        have h0 : ((X v : MvPolynomial (Vertex 4) K) ^ k).coeff u = 0 := by
          rw [coeff_X_pow]; refine if_neg fun heq ↦ ?_
          have hsum : u.sum (fun _ m ↦ m) = k := by rw [← heq]; simp
          have hkn : k = n := by omega
          exact hu_s (hkn ▸ heq.symm)
        rw [h0, mul_zero]
    have hrem_td : (∏ w ∈ t'.support, (X w + C (e w) : MvPolynomial (Vertex 4) K) ^ t' w).totalDegree ≤
        t'.sum (fun _ k ↦ k) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine Finset.sum_le_sum fun w _ ↦ (totalDegree_pow _ _).trans ?_
      have h1' : (X w + C (e w) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
      nlinarith
    rw [hprod_split]
    have hsum_add : (Finsupp.single v n + t').sum (fun _ k ↦ k) = n + t'.sum (fun _ k ↦ k) := by
      simp [Finsupp.sum_add_index']
    constructor
    · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (Finsupp.single v n, t')]
      · rw [hpow_top _ (by simp), if_pos rfl, ih.1, mul_one]
      · intro x hx hne
        have hx1 : x.1 + x.2 = Finsupp.single v n + t' := Finset.mem_antidiagonal.mp hx
        have hxs : x.1.sum (fun _ k ↦ k) + x.2.sum (fun _ k ↦ k) = n + t'.sum (fun _ k ↦ k) := by
          rw [← hsum_add, ← hx1]; simp [Finsupp.sum_add_index']
        by_cases h1' : n < x.1.sum (fun _ k ↦ k)
        · have : ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ n).coeff x.1 = 0 := by
            by_contra hnz; have := (le_totalDegree (mem_support_iff.mpr hnz)).trans hpow_td; omega
          rw [this, zero_mul]
        · by_cases h2' : t'.sum (fun _ k ↦ k) < x.2.sum (fun _ k ↦ k)
          · have : (∏ w ∈ t'.support, (X w + C (e w) : MvPolynomial (Vertex 4) K) ^ t' w).coeff x.2 = 0 := by
              by_contra hnz; have := (le_totalDegree (mem_support_iff.mpr hnz)).trans hrem_td; omega
            rw [this, mul_zero]
          · have h1eq : x.1.sum (fun _ k ↦ k) = n := by omega
            have h2eq : x.2.sum (fun _ k ↦ k) = t'.sum (fun _ k ↦ k) := by omega
            by_cases hx1s : x.1 = Finsupp.single v n
            · have hx2s : x.2 = t' := by
                have := hx1; rw [hx1s] at this; exact add_left_cancel this
              exact absurd (Prod.ext hx1s hx2s) hne
            · rw [hpow_top x.1 (le_of_eq h1eq.symm), if_neg hx1s, zero_mul]
      · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : Finsupp.single v n + t' = Finsupp.single v n + t')) h
    · intro u hu hne
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hx1 : x.1 + x.2 = u := Finset.mem_antidiagonal.mp hx
      have hxs : n + t'.sum (fun _ k ↦ k) ≤ x.1.sum (fun _ k ↦ k) + x.2.sum (fun _ k ↦ k) := by
        rw [← hsum_add]; convert hu using 1; rw [← hx1]; simp [Finsupp.sum_add_index']
      by_cases h1' : n < x.1.sum (fun _ k ↦ k)
      · have : ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ n).coeff x.1 = 0 := by
          by_contra hnz; have := (le_totalDegree (mem_support_iff.mpr hnz)).trans hpow_td; omega
        rw [this, zero_mul]
      · by_cases h2' : t'.sum (fun _ k ↦ k) < x.2.sum (fun _ k ↦ k)
        · have : (∏ w ∈ t'.support, (X w + C (e w) : MvPolynomial (Vertex 4) K) ^ t' w).coeff x.2 = 0 := by
            by_contra hnz; have := (le_totalDegree (mem_support_iff.mpr hnz)).trans hrem_td; omega
          rw [this, mul_zero]
        · have h1eq : x.1.sum (fun _ k ↦ k) = n := by omega
          have h2eq : x.2.sum (fun _ k ↦ k) = t'.sum (fun _ k ↦ k) := by omega
          by_cases hx1s : x.1 = Finsupp.single v n
          · have hx2s : x.2 ≠ t' := fun h2 ↦ hne (by rw [← hx1, hx1s, h2])
            rw [ih.2 x.2 (le_of_eq h2eq.symm) hx2s, mul_zero]
          · rw [hpow_top x.1 (le_of_eq h1eq.symm), if_neg hx1s, zero_mul]

set_option maxHeartbeats 600000 in
private theorem transInv_of_ratio_inv_T [Infinite K]
    {H' L' : MvPolynomial (Vertex 4) K} {dH' : ℕ}
    (hH'_ne : H' ≠ 0) (hH'hom : H'.IsHomogeneous dH') (hrel : IsRelPrime H' L')
    {e : Vertex 4 → K}
    (hrat : ∀ w : Vertex 4 → K, eval (w + e) H' * eval w L' = eval w H' * eval (w + e) L') :
    ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' := by
  have hsh : shiftPolyBT e H' * L' = H' * shiftPolyBT e L' := by
    refine MvPolynomial.funext fun w ↦ ?_
    simp only [map_mul, shiftPolyBT_eq_aeval_T, eval_aeval_T, eval_add, eval_X, eval_C]
    have hfun : (fun v ↦ w v + e v) = w + e := rfl
    rw [hfun]; exact hrat w
  have hdvd : H' ∣ shiftPolyBT e H' := hrel.dvd_of_dvd_mul_right ⟨shiftPolyBT e L', hsh⟩
  obtain ⟨M, hM⟩ := hdvd
  have hM_deg0 : M.totalDegree = 0 := by
    have hle_sh : (shiftPolyBT e H').totalDegree ≤ dH' := by
      unfold MvPolynomial.totalDegree
      refine Finset.sup_le fun s hs ↦ ?_
      have hsc : (shiftPolyBT e H').coeff s ≠ 0 := mem_support_iff.mp hs
      rw [shiftPolyBT_eq_aeval_T, H'.as_sum, map_sum, coeff_sum] at hsc
      have hex : ∃ t ∈ H'.support, (aeval (fun v ↦ X v + C (e v)) (monomial t (H'.coeff t))).coeff s ≠ 0 := by
        by_contra hall; push Not at hall; exact hsc (Finset.sum_eq_zero hall)
      obtain ⟨t, ht, hts⟩ := hex
      have htd : (aeval (fun v ↦ X v + C (e v)) (monomial t (H'.coeff t))).totalDegree ≤ t.sum (fun _ n ↦ n) := by
        rw [aeval_monomial, Finsupp.prod]
        refine (totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
        refine (totalDegree_finsetProd _ _).trans ?_
        have hle_sum : ∑ v ∈ t.support, ((X v + C (e v) : MvPolynomial (Vertex 4) K) ^ t v).totalDegree ≤
            ∑ v ∈ t.support, t v := by
          refine Finset.sum_le_sum fun v _ ↦ (totalDegree_pow _ _).trans ?_
          have h1 : (X v + C (e v) : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 :=
            (totalDegree_add _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_C]))
          nlinarith
        exact hle_sum
      have ht_eq : t.sum (fun _ n ↦ n) = dH' := isHomog_sum_eq_T hH'hom (mem_support_iff.mp ht)
      exact (le_totalDegree (mem_support_iff.mpr hts)).trans (htd.trans_eq ht_eq)
    have hH'_td : H'.totalDegree = dH' := hH'hom.totalDegree hH'_ne
    have hM_ne : M ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hM; exact shiftPolyBT_ne_zero e hH'_ne hM
    have hmul_td : (H' * M).totalDegree = H'.totalDegree + M.totalDegree := by
      have h1 : (H' * M).totalDegree ≤ H'.totalDegree + M.totalDegree := totalDegree_mul _ _
      obtain ⟨t₁, ht₁, htd₁⟩ := exists_coeff_ne_zero_totalDegree_T hH'_ne
      obtain ⟨t₂, ht₂, htd₂⟩ := exists_coeff_ne_zero_totalDegree_T hM_ne
      have htopH_ne : homogPartBT H'.totalDegree H' ≠ 0 := fun h0 ↦ ht₁ (by
        have := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff t₁) h0
        rw [coeff_homogPartBT, if_pos htd₁, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this; exact this)
      have htopM_ne : homogPartBT M.totalDegree M ≠ 0 := fun h0 ↦ ht₂ (by
        have := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff t₂) h0
        rw [coeff_homogPartBT, if_pos htd₂, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this; exact this)
      have hne_top : homogPartBT (H'.totalDegree + M.totalDegree) (H' * M) ≠ 0 := by
        rw [homogPartBT_top_mul_T]; exact mul_ne_zero htopH_ne htopM_ne
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne_top
      have hsc := mem_support_iff.mp hs
      rw [coeff_homogPartBT] at hsc
      split_ifs at hsc with hsm
      · have h2 := le_totalDegree (mem_support_iff.mpr hsc); omega
      · exact absurd rfl hsc
    rw [← hM] at hmul_td; omega
  have hM_C : M = C (M.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hM_deg0
  -- Compare top-degree homogeneous parts: `homogPartBT dH' (shiftPolyBT e H') = H'`!
  have htop_sh : homogPartBT dH' (shiftPolyBT e H') = H' := by
    have hlin (F : MvPolynomial (Vertex 4) K) {d : ℕ} (hFd : F.IsHomogeneous d) :
        homogPartBT d (shiftPolyBT e F) = F := by
      have hgen := shift_prod_top_coeff_T e
      ext s; rw [coeff_homogPartBT]
      by_cases hsd : s.sum (fun _ n ↦ n) = d
      · rw [if_pos hsd, shiftPolyBT_eq_aeval_T]
        conv_lhs => rw [F.as_sum]
        rw [map_sum, coeff_sum]
        rw [Finset.sum_eq_single s]
        · rw [aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq, coeff_C_mul, (hgen s).1, mul_one]
        · intro t ht hts
          rw [aeval_monomial, Finsupp.prod, MvPolynomial.algebraMap_eq, coeff_C_mul]
          have htd : t.sum (fun _ n ↦ n) = d := isHomog_sum_eq_T hFd (mem_support_iff.mp ht)
          rw [(hgen t).2 s (by omega) (Ne.symm hts), mul_zero]
        · intro hnot
          have h0 : F.coeff s = 0 := notMem_support_iff.mp hnot
          rw [h0, map_zero, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [if_neg hsd]; symm; by_contra hne; exact hsd (isHomog_sum_eq_T hFd hne)
    exact hlin H' hH'hom
  have hM1 : M.coeff 0 = 1 := by
    have h1 := congrArg (homogPartBT dH') hM
    rw [htop_sh, hM_C, mul_comm] at h1
    have hhom_C : homogPartBT dH' (C (M.coeff 0) * H') = C (M.coeff 0) * H' := by
      ext s; rw [coeff_homogPartBT, coeff_C_mul]
      by_cases hsd : s.sum (fun _ n ↦ n) = dH'
      · rw [if_pos hsd]
      · rw [if_neg hsd]; symm
        have h0 : H'.coeff s = 0 := by by_contra hne; exact hsd (isHomog_sum_eq_T hH'hom hne)
        rw [h0, mul_zero]
    rw [hhom_C] at h1
    have h2 : C (M.coeff 0 - 1) * H' = 0 := by rw [map_sub, map_one]; linear_combination -h1
    exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hH'_ne))
  have hshH : shiftPolyBT e H' = H' := by rw [hM, hM_C, hM1, map_one, mul_one]
  have hshL : shiftPolyBT e L' = L' := by
    rw [hshH] at hsh; exact mul_left_cancel₀ hH'_ne hsh.symm
  intro w
  have hevH := congrArg (MvPolynomial.eval w) hshH
  have hevL := congrArg (MvPolynomial.eval w) hshL
  simp only [shiftPolyBT_eq_aeval_T, eval_aeval_T, eval_add, eval_X, eval_C] at hevH hevL
  exact ⟨hevH, hevL⟩

private theorem exists_coprime_homog_factorizationT
    {H L : MvPolynomial (Vertex 4) K} {dH dL : ℕ}
    (hH : H.IsHomogeneous dH) (hL : L.IsHomogeneous dL) (hH_ne : H ≠ 0) (hL_ne : L ≠ 0) :
    ∃ (G H' L' : MvPolynomial (Vertex 4) K),
      G ≠ 0 ∧ H' ≠ 0 ∧ L' ≠ 0 ∧
      H = G * H' ∧ L = G * L' ∧ IsRelPrime H' L' ∧
      ∃ dG dH' dL' : ℕ,
        G.IsHomogeneous dG ∧ H'.IsHomogeneous dH' ∧ L'.IsHomogeneous dL' ∧
        dG + dH' = dH ∧ dG + dL' = dL := by
  classical
  letI : GCDMonoid (MvPolynomial (Vertex 4) K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Vertex 4) K)
  set G := gcd H L
  obtain ⟨H', hH'⟩ := gcd_dvd_left H L
  obtain ⟨L', hL'⟩ := gcd_dvd_right H L
  have hG_ne : G ≠ 0 := fun h0 ↦ hH_ne (by dsimp only [G] at h0; rw [hH', h0, zero_mul])
  have hH'_ne : H' ≠ 0 := fun h0 ↦ hH_ne (by rw [hH', h0, mul_zero])
  have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL', h0, mul_zero])
  have hrel : IsRelPrime H' L' := by
    intro D hDH hDL
    have hGD : G * D ∣ G := dvd_gcd (by rw [hH']; exact mul_dvd_mul_left G hDH)
      (by rw [hL']; exact mul_dvd_mul_left G hDL)
    obtain ⟨U, hU⟩ := hGD
    exact isUnit_iff_exists_inv.mpr ⟨U, mul_left_cancel₀ hG_ne (by linear_combination hU.symm)⟩
  obtain ⟨dG, dH', hsumH, hG_hom, hH'_hom⟩ :=
    isHomogeneous_of_mul_isHomogeneous_T hG_ne hH'_ne (hH' ▸ hH)
  obtain ⟨dG2, dL', hsumL, hG_hom2, hL'_hom⟩ :=
    isHomogeneous_of_mul_isHomogeneous_T hG_ne hL'_ne (hL' ▸ hL)
  have hdG : dG = dG2 := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hG_ne
    have h1 : s.sum (fun _ n ↦ n) = dG := isHomog_sum_eq_T hG_hom (mem_support_iff.mp hs)
    have h2 : s.sum (fun _ n ↦ n) = dG2 := isHomog_sum_eq_T hG_hom2 (mem_support_iff.mp hs)
    omega
  exact ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH', hL', hrel, dG, dH', dL',
    hG_hom, hH'_hom, hL'_hom, hsumH, hdG ▸ hsumL⟩

set_option maxHeartbeats 2400000 in
/-- **Complete Unconditional Closure of ALL 7 Nonzero Subcases of Survivor Branch 2:**
uses the 13D `S = {0, 4}` closure (`branch2_13D_closure`) + `2 × 2` anti-diagonal pencil +
multiaffinity of `H', L'` to force `topAt c Q = 0`, contradicting `Irreducible Q`! -/
theorem false_of_two03_branch2_ne_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hc1 : c 1 = 0) (hc2 : c 2 = 0) (hc03 : c 0 + c 3 = 0)
    (ha0 : a 0 = 0) (ha2 : a 2 = 0) (ha5 : a 5 = 0) (ha14 : a 1 = a 4)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0)
    (hg_ne : g 0 ≠ g 3) (hg_sum : g 0 + g 3 ≠ 0)
    (hnz : c 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 3 ≠ 0) :
    False := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hCQ.consistent i l
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  have hSURJ := surj_S04_t hG hg0 hg3
  have h13D := branch2_13D_closure hG hc1 hc2 hc03 ha0 ha2 ha5 ha14 hg0 hg1 hg2 hg3 hg_ne hg_sum hnz
  -- Layered setup (`hreg`, `hU_all`, `hAU`, `hBU`):
  have hx' : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
  have hmid : ![x 1, x 2, x 3] = midTriple x := by funext i; fin_cases i <;> rfl
  have hreg : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V Q) ≠ 0 := by
    intro m
    have hlow : lower4 b m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, show Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 by revert m; decide,
          topProfile, show Cube.weight top4V = 4 by decide]
      · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        have hlt : Cube.weight (Fin.insertNth m false (v4Low r) : Vertex 5) < 4 := by
          rw [← v5Init_tauW3Col]; exact wt_v5Init_lt4 _
        have hwt : Cube.weight (Fin.insertNth m false (v4Low r) : Vertex 5) = Cube.weight (v4Low r) := by
          revert m r; decide
        simp only [lower4, ext0, b, layB, w3PerturbInit, dite_eq_left hlt, hwt]
        have hle := Cube.CountingCompletion.weight_le (v4Low r)
        have hne4 : Cube.weight (v4Low r) ≠ 4 := wt_v4Low_ne4_T r
        rcases (show Cube.weight (v4Low r) = 0 ∨ Cube.weight (v4Low r) = 1 ∨
            Cube.weight (v4Low r) = 2 ∨ Cube.weight (v4Low r) = 3 by omega) with hw | hw | hw | hw <;>
          simp [topProfile, hw]
    rw [hlow, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx']
    exact hAx
  have hU_all : ∀ i : Fin 5, upLimB b (lowVal Q b) i = U := by
    have hlow_eq : lowVal Q b = fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3] := by
      funext m; unfold lowVal
      have hlow : lower4 b m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [lower4, ext0, show Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 by revert m; decide,
            topProfile, show Cube.weight top4V = 4 by decide]
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          have hlt : Cube.weight (Fin.insertNth m false (v4Low r) : Vertex 5) < 4 := by
            rw [← v5Init_tauW3Col]; exact wt_v5Init_lt4 _
          have hwt : Cube.weight (Fin.insertNth m false (v4Low r) : Vertex 5) = Cube.weight (v4Low r) := by
            revert m r; decide
          simp only [lower4, ext0, b, layB, w3PerturbInit, dite_eq_left hlt, hwt]
          have hle := Cube.CountingCompletion.weight_le (v4Low r)
          have hne4 : Cube.weight (v4Low r) ≠ 4 := wt_v4Low_ne4_T r
          rcases (show Cube.weight (v4Low r) = 0 ∨ Cube.weight (v4Low r) = 1 ∨
              Cube.weight (v4Low r) = 2 ∨ Cube.weight (v4Low r) = 3 by omega) with hw | hw | hw | hw <;>
            simp [topProfile, hw]
      rw [hlow, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1]
      have hupd : update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) top4V 0 =
          topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
        · simp [hv]
      rw [eval_killVarBT, hupd, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).2]
      have hA_ev : eval ![x 0, x 1, x 2, x 3] (allDegA Q) =
          eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
        have hs : ((![x 0, x 1, x 2, x 3] : Fin 4 → K) ∘ Fin.succ) = midTriple x := by
          funext i; fin_cases i <;> rfl
        simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
      have hB_ev : eval ![x 0, x 1, x 2, x 3] (allDegB Q) =
          eval (midTriple x) (allDegBeta Q) * x 0 + eval (midTriple x) (allDegDelta Q) := by
        have hs : ((![x 0, x 1, x 2, x 3] : Fin 4 → K) ∘ Fin.succ) = midTriple x := by
          funext i; fin_cases i <;> rfl
        simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl
      have hd : eval (midTriple x) (allDegDisc Q) = 0 := by rw [h.hΔ, map_zero]
      simp only [allDegDisc, map_sub, map_mul] at hd
      have hAx' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by rw [hx']; exact hAx
      rw [hA_ev, hB_ev]; rw [hA_ev] at hAx'
      show _ = -eval ![x 1, x 2, x 3] (allDegBeta Q) / eval ![x 1, x 2, x 3] (allDegAlpha Q)
      rw [hmid, div_eq_div_iff hAx' hαx]; linear_combination (-1 : K) * hd
    intro i; rw [hlow_eq]; funext v
    unfold upLimB U layU
    have hw := Cube.CountingCompletion.weight_le v
    have hwi : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
        Cube.weight v = 4 by omega) with h0 | h0 | h0 | h0 | h0
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h0, topProfile]
    · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h0, topProfile]
  have hAU : eval U (pderiv top4V Q) = 0 := by
    have h1 := eval_clearedA1 Q x hαx
    rw [h.hA1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegA Q) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
      try (congr 1; funext j; fin_cases j <;> rfl)
    rw [hsh] at h0
    unfold U layU
    rw [← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).1]; exact h0
  have hBU : eval U (killVarBT top4V Q) = 0 := by
    have h1 := eval_clearedB1 Q x hαx
    rw [h.hB1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegB Q) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
      try (congr 1; funext j; fin_cases j <;> rfl)
    rw [hsh] at h0
    unfold U layU
    have hupd : update (topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0) top4V 0 =
        topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
      · simp [hv]
    rw [eval_killVarBT, hupd, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).2]
    exact h0
  -- Minimal order `a_ord ≥ 1` of `shiftPolyBT U (pderiv top4V Q)`:
  have hA_ne : shiftPolyBT U (pderiv top4V Q) ≠ 0 := by
    refine shiftPolyBT_ne_zero U ?_
    intro h0; have hmem : top4V ∈ Q.vars := hCQ.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem; obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    have hm1 : m top4V = 1 := by
      have hle := (monomial_le_degreeOf top4V hm_supp).trans (hMA top4V)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos); omega
    have hc := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff (m - Finsupp.single top4V 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : u = top4V; · subst hu; simp [hm1]
      · simp [Ne.symm hu]
    have h0' : (m - Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) top4V = 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm1]
    rw [hadd, h0', Nat.cast_zero, zero_add, mul_one] at hc; exact mem_support_iff.mp hm_supp hc
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero hA_ne
  set a_ord : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a_ord, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 :=
    fun m hm ↦ by by_contra hne; exact Nat.find_min hexA hm hne
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))
  have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a_ord v _).trans ((degreeOf_shiftPolyBT_le_T U _ v).trans
      ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans
      ((degreeOf_shiftPolyBT_le_T U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  -- Power-series cross identity on `layB`:
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
  have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) : PowerSeries.coeff 0 (f η i w) = U w := by
    have h1 := congrFun (coeff_zero_offUpSer Q b η i) w
    dsimp only [f]; rw [h1, hlim, hU_all i]
  have hf1 (η : Vertex 5 → K) (i : Fin 5) : (fun w ↦ PowerSeries.coeff 1 (f η i w)) = tauUp Q b η i :=
    funext fun w ↦ coeff_one_upSer Q b hreg η i w
  have hser (η : Vertex 5 → K) (i j : Fin 5) :
      eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) * eval₂ PowerSeries.C (f η j) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η j) (killVarBT top4V Q) * eval₂ PowerSeries.C (f η i) (pderiv top4V Q) :=
    off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η (fun m hm ↦ absurd hm (hreg m)) i j
  -- Linear forms `U₁, L₁` on `Vertex 4 → K`:
  let U1f : Vertex 4 → K := embedV4 u1VecB2
  let L1f : Vertex 4 → K := embedV4 (ellVecB2 (a 1) (g 0) (g 3))
  have hU1_tau4 (η : Vertex 5 → K) :
      eval (tauUp Q b η 4) (linFormV U1f) = -(g 0)⁻¹ * eval (tauUp Q b η 0) (linFormV L1f) := by
    have hsum_v4 (F : Vertex 4 → K) (hFt : F top4V = 0) (w : Vertex 4 → K) :
        eval w (linFormV F) = ∑ r : Fin 15, F (v4Low r) * w (v4Low r) := by
      unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
      have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
        by_cases hvt : v = top4V
        · rw [hvt, hFt, zero_mul]
        · exfalso; apply hv; obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hvt
          exact Finset.mem_image_of_mem v4Low (Finset.mem_univ r))]
      exact Finset.sum_image fun r₁ _ r₂ _ h ↦ v4Low_injective h
    rw [hsum_v4 U1f (embedV4_top _), hsum_v4 L1f (embedV4_top _)]
    have hdot (F : Fin 15 → K) (m : Fin 5) :
        ∑ r : Fin 15, embedV4 F (v4Low r) * tauUp Q b η m (v4Low r) =
          ∑ col : Fin 26, (∑ r : Fin 15, F r * tauMat (fun _ ↦ cagVec c a g) m r col) *
            restrictV5 η col := by
      have hr (r : Fin 15) :
          embedV4 F (v4Low r) * tauUp Q b η m (v4Low r) =
            ∑ col : Fin 26, F r * tauMat (fun _ ↦ cagVec c a g) m r col * restrictV5 η col := by
        have := congrFun (hG η m) r; dsimp only [restrictV4] at this
        rw [embedV4_v4Low, this, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ ↦ by ring
      simp_rw [hr]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ by rw [Finset.sum_mul]
    rw [hdot u1VecB2 4, hdot (ellVecB2 (a 1) (g 0) (g 3)) 0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [u1VecB2_pencil hc1 hc2 hc03 ha0 ha2 ha5 ha14 hg0 hg1 hg2 col]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hL1_tau4 (η : Vertex 5 → K) :
      eval (tauUp Q b η 4) (linFormV L1f) = g 3 * eval (tauUp Q b η 0) (linFormV U1f) := by
    have hsum_v4 (F : Vertex 4 → K) (hFt : F top4V = 0) (w : Vertex 4 → K) :
        eval w (linFormV F) = ∑ r : Fin 15, F (v4Low r) * w (v4Low r) := by
      unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
      have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
        by_cases hvt : v = top4V
        · rw [hvt, hFt, zero_mul]
        · exfalso; apply hv; obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hvt
          exact Finset.mem_image_of_mem v4Low (Finset.mem_univ r))]
      exact Finset.sum_image fun r₁ _ r₂ _ h ↦ v4Low_injective h
    rw [hsum_v4 L1f (embedV4_top _), hsum_v4 U1f (embedV4_top _)]
    have hdot (F : Fin 15 → K) (m : Fin 5) :
        ∑ r : Fin 15, embedV4 F (v4Low r) * tauUp Q b η m (v4Low r) =
          ∑ col : Fin 26, (∑ r : Fin 15, F r * tauMat (fun _ ↦ cagVec c a g) m r col) *
            restrictV5 η col := by
      have hr (r : Fin 15) :
          embedV4 F (v4Low r) * tauUp Q b η m (v4Low r) =
            ∑ col : Fin 26, F r * tauMat (fun _ ↦ cagVec c a g) m r col * restrictV5 η col := by
        have := congrFun (hG η m) r; dsimp only [restrictV4] at this
        rw [embedV4_v4Low, this, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ ↦ by ring
      simp_rw [hr]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ by rw [Finset.sum_mul]
    rw [hdot (ellVecB2 (a 1) (g 0) (g 3)) 4, hdot u1VecB2 0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [ellVecB2_pencil hc1 hc2 hc03 ha0 ha2 ha5 ha14 hg1 hg2 col]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  -- Core induction: for EVERY `n : ℕ`, `∃ c₀ : K, ∀ m < n, homogPartBT m (shiftPolyBT U (topAt c₀ Q)) = 0`!
  have hind : ∀ n : ℕ, ∃ c₀ : K, ∀ m < n, homogPartBT m (shiftPolyBT U (topAt c₀ Q)) = 0 := by
    intro n
    induction n with
    | zero => exact ⟨0, fun m hm ↦ by omega⟩
    | succ n ih =>
      obtain ⟨c₀, hc₀⟩ := ih
      set H := homogPartBT n (shiftPolyBT U (topAt c₀ Q))
      by_cases hH0 : H = 0
      · refine ⟨c₀, fun m hm ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
        · exact hc₀ m hlt
        · exact hH0
      · have hH_hom : H.IsHomogeneous n := homogPartBT_isHomogeneous n _
        have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 := by
          refine (degreeOf_homogPartBT_le n v _).trans ((degreeOf_shiftPolyBT_le_T U _ v).trans ?_)
          unfold topAt
          refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
          exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
        have hH_top : H.degreeOf top4V = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le n top4V _).trans
            ((degreeOf_shiftPolyBT_le_T U _ top4V).trans ?_))
          unfold topAt
          refine (degreeOf_add_le top4V _ _).trans (max_le (le_of_eq (degreeOf_killVarBT_self top4V Q)) ?_)
          exact (degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, zero_add]; exact le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
        -- Factor `H = G * H'`, `L = G * L'`, `IsRelPrime H' L'`:
        obtain ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH_eq, hL_eq, hrel, dG, dH', dL',
            hG_hom, hH'_hom, hL'_hom, hsumH, hsumL⟩ :=
          exists_coprime_homog_factorizationT hH_hom hL_hom hH0 hLa_ne
        have hG_top : G.degreeOf top4V = 0 := by
          have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hH'_top : H'.degreeOf top4V = 0 := by
          have := hH_top; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
        have hL'_top : L'.degreeOf top4V = 0 := by
          have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hH'_MA (v : Vertex 4) : H'.degreeOf v ≤ 1 := by
          have := hH_MA v; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
        have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
          have := hL_MA v; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hpoly_ne (i : Fin 5) (hi : i ∈ S04T) {P : MvPolynomial (Vertex 4) K}
            (hP_ne : P ≠ 0) (hP_top : P.degreeOf top4V = 0) : aeval (tauUpPoly Q b i) P ≠ 0 := by
          intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
          obtain ⟨η, hη⟩ := hSURJ i hi w
          have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_T] at hev
          have hτ : (fun v ↦ eval η (tauUpPoly Q b i v)) = tauUp Q b η i :=
            funext fun v ↦ eval_tauUpPoly Q b η i v
          rw [hτ] at hev
          have hag : eval (tauUp Q b η i) P = eval w P := by
            rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
            congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
            by_cases hvt : v = top4V
            · subst hvt; have hs0 : s top4V = 0 :=
                Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hP_top)
              rw [hs0, pow_zero, pow_zero]
            · rw [hη v hvt]
          rw [hag] at hev; exact hw hev
        have hW_poly (i j : Fin 5) (hi : i ∈ S04T) (hj : j ∈ S04T) :
            aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
            aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L' := by
          have hcr_full : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b j) G) *
              (aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' -
               aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L') = 0 := by
            refine MvPolynomial.funext fun η ↦ ?_
            simp only [map_mul, map_sub, map_zero, eval_aeval_T]
            have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
              funext fun v ↦ eval_tauUpPoly Q b η m' v
            simp only [hτ]
            have h1 := lowestPart_degSlope_order Q c₀ U n a_ord hc₀ hAmin (f η i) (f η j)
              (hf0 η i) (hf0 η j) (hser η i j)
            rw [hf1 η i, hf1 η j] at h1
            change eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
              eval (tauUp Q b η j) H * eval (tauUp Q b η i) L at h1
            rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1; linear_combination h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hcr_full).resolve_left
            (mul_ne_zero (hpoly_ne i hi hG_ne hG_top) (hpoly_ne j hj hG_ne hG_top)))
        have hpair_ev (i : Fin 5) (hi : i ∈ S04T) (j : Fin 5) (hj : j ∈ S04T) (η : Vertex 5 → K) :
            eval (tauUp Q b η i) H' * eval (tauUp Q b η j) L' =
              eval (tauUp Q b η j) H' * eval (tauUp Q b η i) L' := by
          have hev := congrArg (MvPolynomial.eval η) (hW_poly i j hi hj)
          simp only [map_mul, eval_aeval_T] at hev
          have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
            funext fun v ↦ eval_tauUpPoly Q b η m' v
          simpa only [hτ] using hev
        have htop_ev (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0) (w : Vertex 4 → K) :
            eval w P = eval (update w top4V 0) P := by
          have hk : killVarBT top4V P = P := by
            ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
            by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hPt; omega
          rw [← eval_killVarBT, hk]
        have htrans {e : Vertex 4 → K} (he : e ∈ kerImgClosure S04T Q b) :
            ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' :=
          transInv_of_ratio_inv_T hH'_ne hH'_hom hrel
            (invariant_of_mem_kerImgClosure b hL'_ne (htop_ev H' hH'_top) (htop_ev L' hL'_top)
              hSURJ hpair_ev he)
        -- Extract proportional eigenvalue `lam ≠ 0` on `(0, 4)`:
        have h0S : (0 : Fin 5) ∈ S04T := by decide
        have h4S : (4 : Fin 5) ∈ S04T := by decide
        have hex_lam : ∃ lam : K,
            aeval (tauUpPoly Q b 4) H' = C lam * aeval (tauUpPoly Q b 0) H' ∧
            aeval (tauUpPoly Q b 4) L' = C lam * aeval (tauUpPoly Q b 0) L' := by
          choose η_r hη_r using fun r' : Fin 15 ↦ hSURJ 0 h0S (Pi.single (v4Low r') 1)
          let ψ0 : MvPolynomial (Vertex 5) K →ₐ[K] MvPolynomial (Vertex 4) K :=
            aeval (fun u : Vertex 5 ↦ ∑ r' : Fin 15, C (η_r r' u) * X (v4Low r'))
          have hψ0 (F : MvPolynomial (Vertex 4) K) (hFtop : F.degreeOf top4V = 0) :
              ψ0 (aeval (tauUpPoly Q b 0) F) = F := by
            refine MvPolynomial.funext fun w ↦ ?_
            have hlin (l : Fin 15 → K) (v : Vertex 4) :
                tauUp Q b (fun u ↦ ∑ r' : Fin 15, l r' * η_r r' u) 0 v =
                  ∑ r' : Fin 15, l r' * tauUp Q b (η_r r') 0 v := by
              have hadd (η₁ η₂ : Vertex 5 → K) : tauUp Q b (η₁ + η₂) 0 v = tauUp Q b η₁ 0 v + tauUp Q b η₂ 0 v := by
                rw [← eval_tauUpPoly Q b (η₁ + η₂) 0 v, ← eval_tauUpPoly Q b η₁ 0 v, ← eval_tauUpPoly Q b η₂ 0 v]
                unfold tauUpPoly; simp [Finset.sum_add_distrib, mul_add]
              have hsm (α : K) (η₁ : Vertex 5 → K) : tauUp Q b (α • η₁) 0 v = α * tauUp Q b η₁ 0 v := by
                rw [← eval_tauUpPoly Q b (α • η₁) 0 v, ← eval_tauUpPoly Q b η₁ 0 v]
                unfold tauUpPoly; simp only [map_sum, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul,
                  Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
              have h0 : tauUp Q b 0 0 v = 0 := by rw [← eval_tauUpPoly Q b 0 0 v]; unfold tauUpPoly; simp
              have hfun : (fun u ↦ ∑ r' : Fin 15, l r' * η_r r' u) = ∑ r' : Fin 15, l r' • η_r r' := by
                funext u; simp [Finset.sum_apply]
              rw [hfun]
              induction (Finset.univ : Finset (Fin 15)) using Finset.induction_on with
              | empty => simp [h0]
              | insert a' s ha' ih' => rw [Finset.sum_insert ha', Finset.sum_insert ha', hadd, hsm, ih']
            have hev_lin (v : Vertex 4) (hvt : v ≠ top4V) : eval w (ψ0 (tauUpPoly Q b 0 v)) = w v := by
              obtain ⟨r₀, rfl⟩ := v4Low_of_ne_top v hvt
              rw [eval_aeval_T, show (fun u ↦ eval w (∑ r' : Fin 15, C (η_r r' u) * X (v4Low r'))) =
                  (fun u ↦ ∑ r' : Fin 15, w (v4Low r') * η_r r' u) by
                funext u; simp only [map_sum, map_mul, eval_C, eval_X]
                refine Finset.sum_congr rfl fun r' _ ↦ mul_comm _ _]
              rw [eval_tauUpPoly, hlin (fun r' ↦ w (v4Low r')), Finset.sum_eq_single r₀]
              · rw [hη_r r₀ (v4Low r₀) (v4Low_ne_top r₀), Pi.single_eq_same, mul_one]
              · intro r' _ hne; rw [hη_r r' (v4Low r₀) (v4Low_ne_top r₀),
                  Pi.single_eq_of_ne (fun h ↦ hne (v4Low_injective h).symm), mul_zero]
              · intro h'; exact absurd (Finset.mem_univ r₀) h'
            rw [show eval w (ψ0 (aeval (tauUpPoly Q b 0) F)) =
                eval w (aeval (fun v ↦ ψ0 (tauUpPoly Q b 0 v)) F) by
              have hc : ψ0.comp (aeval (tauUpPoly Q b 0)) = aeval (fun v ↦ ψ0 (tauUpPoly Q b 0 v)) := by
                ext v; simp
              exact congrArg (MvPolynomial.eval w) (AlgHom.congr_fun hc F)]
            rw [eval_aeval_T, MvPolynomial.eval_eq, MvPolynomial.eval_eq]
            refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            by_cases hvt : v = top4V
            · subst hvt; have hs0 : s top4V = 0 :=
                Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hFtop)
              rw [hs0, pow_zero, pow_zero]
            · rw [hev_lin v hvt]
          have hrel0 : IsRelPrime (aeval (tauUpPoly Q b 0) H') (aeval (tauUpPoly Q b 0) L') := by
            intro D hDH hDL
            have h1 : ψ0 D ∣ H' := by obtain ⟨M, hM⟩ := hDH; exact ⟨ψ0 M, by rw [← map_mul, ← hM, hψ0 H' hH'_top]⟩
            have h2 : ψ0 D ∣ L' := by obtain ⟨M, hM⟩ := hDL; exact ⟨ψ0 M, by rw [← map_mul, ← hM, hψ0 L' hL'_top]⟩
            obtain ⟨W, hW⟩ := (hrel h1 h2).exists_right_inv
            have hD_hom : ∃ dD, D.IsHomogeneous dD := by
              obtain ⟨M, hM⟩ := hDH
              by_cases hD0 : D = 0; · exact ⟨0, hD0 ▸ MvPolynomial.isHomogeneous_zero _ _ 0⟩
              by_cases hM0 : M = 0
              · exfalso; rw [hM0, mul_zero] at hM; exact hH'_ne (by rw [← hψ0 H' hH'_top, hM, map_zero])
              · obtain ⟨d1, _, _, h1', _⟩ := isHomogeneous_of_mul_isHomogeneous_T hD0 hM0
                  (hM ▸ isHomogeneous_aeval_tauUpPolyT 0 hH'_hom)
                exact ⟨d1, h1'⟩
            obtain ⟨dD, hDd⟩ := hD_hom
            have hdD0 : dD = 0 := by
              by_contra hpos
              have h0 : (ψ0 D).coeff 0 = 0 := by
                have hψ_hom : (ψ0 D).IsHomogeneous dD := by
                  have h1' : (ψ0 D).IsHomogeneous (1 * dD) :=
                    MvPolynomial.IsHomogeneous.aeval (n := 1) hDd _ fun u ↦ by
                      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r' _ ↦ ?_
                      simpa using (MvPolynomial.isHomogeneous_C (Vertex 4) _).mul (MvPolynomial.isHomogeneous_X K (v4Low r'))
                  simpa only [one_mul] using h1'
                by_contra hne; have := isHomog_sum_eq_T hψ_hom hne; simp at this; omega
              have hev := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hW
              rw [map_mul, map_one, eval_zero_eq_coeff_zero_T (ψ0 D), h0, zero_mul] at hev
              exact zero_ne_one hev
            set c0 : K := D.coeff 0
            have hD_C : D = C c0 := by
              ext s; rw [coeff_C]; by_cases hs : s = 0; · subst hs; simp [c0]
              rw [ite_eq_right (Ne.symm hs)]; by_contra hne
              have hsd : s.sum (fun _ e ↦ e) = 0 := isHomog_sum_eq_T (hdD0 ▸ hDd) hne
              obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
              have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
              have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
              have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
            have hc0_ne : c0 ≠ 0 := fun h0 ↦ by
              rw [hD_C, h0, map_zero, map_zero, zero_mul] at hW; exact zero_ne_one hW
            exact isUnit_iff_exists_inv.mpr ⟨C c0⁻¹, by
              rw [hD_C, ← map_mul, mul_inv_cancel₀ hc0_ne, map_one]⟩
          have hL0_ne : aeval (tauUpPoly Q b 0) L' ≠ 0 := hpoly_ne 0 h0S hL'_ne hL'_top
          have hdvd : aeval (tauUpPoly Q b 0) L' ∣ aeval (tauUpPoly Q b 4) L' :=
            hrel0.symm.dvd_of_dvd_mul_left
              ⟨aeval (tauUpPoly Q b 4) H', by linear_combination -(hW_poly 4 0 h4S h0S)⟩
          obtain ⟨M, hM⟩ := hdvd
          have hM_hom : M.IsHomogeneous 0 := by
            by_cases hM0 : M = 0; · rw [hM0]; exact MvPolynomial.isHomogeneous_zero _ _ 0
            obtain ⟨d1, d2, _, h1', h2'⟩ := isHomogeneous_of_mul_isHomogeneous_T hL0_ne hM0
              (hM ▸ isHomogeneous_aeval_tauUpPolyT 4 hL'_hom)
            obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hL0_ne
            have h1s : s.sum (fun _ e ↦ e) = d1 := isHomog_sum_eq_T h1' (mem_support_iff.mp hs)
            have h2s : s.sum (fun _ e ↦ e) = dL' := isHomog_sum_eq_T (isHomogeneous_aeval_tauUpPolyT 0 hL'_hom) (mem_support_iff.mp hs)
            have : d2 = 0 := by omega
            rwa [this] at h2'
          set lam : K := M.coeff 0
          have hM_C : M = C lam := by
            ext s; rw [coeff_C]; by_cases hs : s = 0; · subst hs; simp [lam]
            rw [ite_eq_right (Ne.symm hs)]; by_contra hne
            have hsd : s.sum (fun _ e ↦ e) = 0 := isHomog_sum_eq_T hM_hom hne
            obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
            have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
            have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
            have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
          refine ⟨lam, ?_, by rw [hM, hM_C, mul_comm]⟩
          have hcr := hW_poly 4 0 h4S h0S
          rw [hM, hM_C] at hcr; exact mul_right_cancel₀ hL0_ne (by linear_combination hcr)
        obtain ⟨lam, hlamH, hlamL⟩ := hex_lam
        -- Classify ANY nonzero homogeneous multiaffine `E`-invariant `P` with `P(τ_4) = C lam * P(τ_0)`!
        have hcls (P : MvPolynomial (Vertex 4) K) (dP : ℕ) (hP_ne : P ≠ 0) (hP_hom : P.IsHomogeneous dP)
            (hP_MA : ∀ v, P.degreeOf v ≤ 1) (hP_top : P.degreeOf top4V = 0)
            (hP_tr : ∀ {e}, e ∈ kerImgClosure S04T Q b → ∀ w, eval (w + e) P = eval w P)
            (hP_lam : aeval (tauUpPoly Q b 4) P = C lam * aeval (tauUpPoly Q b 0) P) :
            (dP = 0 ∧ lam = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
            (dP = 1 ∧ g 0 * lam ^ 2 + g 3 = 0 ∧ ∃ α : K, α ≠ 0 ∧
              P = C α * (linFormV U1f + C (lam / g 3) * linFormV L1f)) := by
          -- Projection onto `span{e_{w2V 3}, e_{lagW3 1}}`:
          have hproj (w : Vertex 4 → K) :
              MvPolynomial.eval w P = MvPolynomial.eval ((-MvPolynomial.eval w (linFormV U1f)) • Pi.single (w2V 3) 1 +
                (-MvPolynomial.eval w (linFormV L1f)) • Pi.single (lagW3 1) 1) P := by
            let w0 := update w top4V 0
            let φw : Vertex 4 → K := (-MvPolynomial.eval w0 (linFormV U1f)) • Pi.single (w2V 3) 1 +
              (-MvPolynomial.eval w0 (linFormV L1f)) • Pi.single (lagW3 1) 1
            have hlin_top (F : Vertex 4 → K) (hFt : F top4V = 0) :
                eval w0 (linFormV F) = eval w (linFormV F) := by
              unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases hv : v = top4V; · rw [hv, hFt, zero_mul, zero_mul]
              · simp [w0, hv]
            have hU1_eq : eval w0 (linFormV U1f) = eval w (linFormV U1f) := hlin_top U1f (embedV4_top _)
            have hL1_eq : eval w0 (linFormV L1f) = eval w (linFormV L1f) := hlin_top L1f (embedV4_top _)
            have he_mem : (w0 - φw) ∈ kerImgClosure S04T Q b := by
              refine h13D (w0 - φw) (by
                simp [w0, φw, Pi.single_eq_of_ne (by decide : top4V ≠ w2V 3),
                  Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 1)]) ?_ ?_
              · have h1 : ∑ r : Fin 15, u1VecB2 r * w0 (v4Low r) = eval w0 (linFormV U1f) := by
                  unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                  have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
                  rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
                    by_cases hvt : v = top4V; · rw [hvt, show U1f top4V = 0 from embedV4_top _, zero_mul]
                    · exfalso; apply hv; obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hvt
                      exact Finset.mem_image_of_mem v4Low (Finset.mem_univ r))]
                  rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ v4Low_injective h)]
                  refine Finset.sum_congr rfl fun r _ ↦ by simp [U1f, embedV4_v4Low]
                have h2 : ∑ r : Fin 15, u1VecB2 r * φw (v4Low r) = eval w0 (linFormV U1f) := by
                  have h15 (f : Fin 15 → K) : ∑ r : Fin 15, f r =
                      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
                    simp [Fin.sum_univ_succ]; ring
                  rw [h15]
                  simp [u1VecB2, φw, v4Low_8_eq_T, v4Low_12_eq_T,
                    Pi.single_eq_of_ne, show v4Low 6 ≠ w2V 3 by decide, show v4Low 7 ≠ w2V 3 by decide,
                    show v4Low 9 ≠ w2V 3 by decide, show v4Low 6 ≠ lagW3 1 by decide,
                    show v4Low 7 ≠ lagW3 1 by decide, show v4Low 8 ≠ lagW3 1 by decide,
                    show v4Low 9 ≠ lagW3 1 by decide, show w2V 3 ≠ lagW3 1 by decide,
                    show lagW3 1 ≠ w2V 3 by decide]
                simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
              · have h1 : ∑ r : Fin 15, ellVecB2 (a 1) (g 0) (g 3) r * w0 (v4Low r) = eval w0 (linFormV L1f) := by
                  unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                  have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
                  rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
                    by_cases hvt : v = top4V; · rw [hvt, show L1f top4V = 0 from embedV4_top _, zero_mul]
                    · exfalso; apply hv; obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hvt
                      exact Finset.mem_image_of_mem v4Low (Finset.mem_univ r))]
                  rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ v4Low_injective h)]
                  refine Finset.sum_congr rfl fun r _ ↦ by simp [L1f, embedV4_v4Low]
                have h2 : ∑ r : Fin 15, ellVecB2 (a 1) (g 0) (g 3) r * φw (v4Low r) = eval w0 (linFormV L1f) := by
                  have h15 (f : Fin 15 → K) : ∑ r : Fin 15, f r =
                      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
                    simp [Fin.sum_univ_succ]; ring
                  rw [h15]
                  simp [ellVecB2, φw, v4Low_8_eq_T, v4Low_12_eq_T, Pi.single_eq_of_ne,
                    show v4Low 2 ≠ w2V 3 by decide, show v4Low 3 ≠ w2V 3 by decide,
                    show v4Low 5 ≠ w2V 3 by decide, show v4Low 6 ≠ w2V 3 by decide,
                    show v4Low 9 ≠ w2V 3 by decide, show v4Low 10 ≠ w2V 3 by decide,
                    show v4Low 12 ≠ w2V 3 by decide, show v4Low 13 ≠ w2V 3 by decide,
                    show v4Low 2 ≠ lagW3 1 by decide, show v4Low 3 ≠ lagW3 1 by decide,
                    show v4Low 5 ≠ lagW3 1 by decide, show v4Low 6 ≠ lagW3 1 by decide,
                    show v4Low 9 ≠ lagW3 1 by decide, show v4Low 10 ≠ lagW3 1 by decide,
                    show v4Low 13 ≠ lagW3 1 by decide, show w2V 3 ≠ lagW3 1 by decide,
                    show lagW3 1 ≠ w2V 3 by decide]
                simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
            have htr := hP_tr he_mem φw
            have hadd : φw + (w0 - φw) = w0 := by ext v; simp
            rw [hadd, ← htop_ev P hP_top w] at htr
            rw [htr]; dsimp only [φw]; rw [hU1_eq, hL1_eq]
          -- Express `eval (x • e_{w2V 3} + y • e_{lagW3 1}) P` via the 4 multiaffine monomials `{1, w2V 3, lagW3 1, w2V 3 * lagW3 1}`!
          have hev_2d (x y : K) :
              eval (x • (Pi.single (w2V 3) (1 : K) : Vertex 4 → K) + y • (Pi.single (lagW3 1) (1 : K) : Vertex 4 → K)) P =
                (if dP = 0 then P.coeff 0 else 0) +
                (if dP = 1 then P.coeff (Finsupp.single (w2V 3) 1) * x + P.coeff (Finsupp.single (lagW3 1) 1) * y else 0) +
                (if dP = 2 then P.coeff (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1) * (x * y) else 0) := by
            let pt : Vertex 4 → K := x • Pi.single (w2V 3) 1 + y • Pi.single (lagW3 1) 1
            change eval pt P = _
            rw [MvPolynomial.eval_eq]
            have hterm (s : Vertex 4 →₀ ℕ) (hs : s ∈ P.support) :
                P.coeff s * (∏ v ∈ s.support, pt v ^ s v) =
                if s = 0 then P.coeff 0
                else if s = Finsupp.single (w2V 3) 1 then P.coeff (Finsupp.single (w2V 3) 1) * x
                else if s = Finsupp.single (lagW3 1) 1 then P.coeff (Finsupp.single (lagW3 1) 1) * y
                else if s = Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 then
                  P.coeff (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1) * (x * y)
                else 0 := by
              have hle1 : s (w2V 3) ≤ 1 := (monomial_le_degreeOf (w2V 3) hs).trans (hP_MA (w2V 3))
              have hle2 : s (lagW3 1) ≤ 1 := (monomial_le_degreeOf (lagW3 1) hs).trans (hP_MA (lagW3 1))
              by_cases hout : ∃ v ∈ s.support, v ≠ w2V 3 ∧ v ≠ lagW3 1
              · obtain ⟨v, hv, hv1, hv2⟩ := hout
                have hprod0 : ∏ u ∈ s.support, pt u ^ s u = 0 := by
                  refine Finset.prod_eq_zero hv ?_
                  simp [pt, Pi.single_eq_of_ne hv1, Pi.single_eq_of_ne hv2,
                    zero_pow (Finsupp.mem_support_iff.mp hv)]
                rw [hprod0, mul_zero]
                have hne0 : s ≠ 0 := fun h ↦ Finsupp.mem_support_iff.mp hv (by simp [h])
                have hne1 : s ≠ Finsupp.single (w2V 3) 1 := fun h ↦
                  Finsupp.mem_support_iff.mp hv (by rw [h, Finsupp.single_eq_of_ne hv1])
                have hne2 : s ≠ Finsupp.single (lagW3 1) 1 := fun h ↦
                  Finsupp.mem_support_iff.mp hv (by rw [h, Finsupp.single_eq_of_ne hv2])
                have hne3 : s ≠ Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 := fun h ↦
                  Finsupp.mem_support_iff.mp hv (by
                    rw [h, Finsupp.add_apply, Finsupp.single_eq_of_ne hv1, Finsupp.single_eq_of_ne hv2, add_zero])
                simp [hne0, hne1, hne2, hne3]
              · push Not at hout
                have hs_eq : s = Finsupp.single (w2V 3) (s (w2V 3)) + Finsupp.single (lagW3 1) (s (lagW3 1)) := by
                  ext v; simp only [Finsupp.add_apply, Finsupp.single_apply]
                  by_cases hv1 : v = w2V 3
                  · subst hv1; simp [show lagW3 1 ≠ w2V 3 by decide]
                  · by_cases hv2 : v = lagW3 1
                    · subst hv2; simp [show w2V 3 ≠ lagW3 1 by decide]
                    · simp [Ne.symm hv1, Ne.symm hv2]; by_contra hne
                      have := hout v (Finsupp.mem_support_iff.mpr hne) hv1; exact hv2 this
                rcases (show s (w2V 3) = 0 ∨ s (w2V 3) = 1 by omega) with h1 | h1 <;>
                rcases (show s (lagW3 1) = 0 ∨ s (lagW3 1) = 1 by omega) with h2 | h2
                · have h0 : s = 0 := by rw [hs_eq, h1, h2]; simp
                  subst h0; simp
                · have h0 : s = Finsupp.single (lagW3 1) 1 := by rw [hs_eq, h1, h2]; simp
                  subst h0
                  have hne0 : (Finsupp.single (lagW3 1) 1 : Vertex 4 →₀ ℕ) ≠ 0 := by simp
                  have hne1 : (Finsupp.single (lagW3 1) 1 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (w2V 3) 1 := fun h ↦ by
                    have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (lagW3 1)) h
                    simp [show w2V 3 ≠ lagW3 1 by decide] at this
                  simp [pt, hne0, hne1, Pi.single_eq_of_ne (show lagW3 1 ≠ w2V 3 by decide)]
                · have h0 : s = Finsupp.single (w2V 3) 1 := by rw [hs_eq, h1, h2]; simp
                  subst h0
                  have hne0 : (Finsupp.single (w2V 3) 1 : Vertex 4 →₀ ℕ) ≠ 0 := by simp
                  simp [pt, hne0, Pi.single_eq_of_ne (show w2V 3 ≠ lagW3 1 by decide)]
                · have h0 : s = Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 := by rw [hs_eq, h1, h2]
                  subst h0
                  have hsupp : (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 : Vertex 4 →₀ ℕ).support =
                      {w2V 3, lagW3 1} := by
                    ext v; simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
                      Finset.mem_insert, Finset.mem_singleton]
                    by_cases hv1 : v = w2V 3
                    · subst hv1; simp [show lagW3 1 ≠ w2V 3 by decide]
                    · by_cases hv2 : v = lagW3 1
                      · subst hv2; simp [show w2V 3 ≠ lagW3 1 by decide]
                      · simp [Ne.symm hv1, Ne.symm hv2, hv1, hv2]
                  have hne0 : (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 : Vertex 4 →₀ ℕ) ≠ 0 := fun h ↦ by
                    have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (w2V 3)) h
                    simp [show lagW3 1 ≠ w2V 3 by decide] at this
                  have hne1 : (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 : Vertex 4 →₀ ℕ) ≠
                      Finsupp.single (w2V 3) 1 := fun h ↦ by
                    have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (lagW3 1)) h
                    simp [show w2V 3 ≠ lagW3 1 by decide] at this
                  have hne2 : (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 : Vertex 4 →₀ ℕ) ≠
                      Finsupp.single (lagW3 1) 1 := fun h ↦ by
                    have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (w2V 3)) h
                    simp [show lagW3 1 ≠ w2V 3 by decide] at this
                  rw [if_neg hne0, if_neg hne1, if_neg hne2, if_pos rfl, hsupp,
                    Finset.prod_pair (show w2V 3 ≠ lagW3 1 by decide)]
                  simp [pt, show w2V 3 ≠ lagW3 1 by decide, show lagW3 1 ≠ w2V 3 by decide]
            rw [Finset.sum_congr rfl hterm]
            have hdeg_s (s : Vertex 4 →₀ ℕ) (hns : s.sum (fun _ n ↦ n) ≠ dP) : P.coeff s = 0 := by
              by_contra hne; exact hns (isHomog_sum_eq_T hP_hom hne)
            have hsum_4 :
                ∑ s ∈ P.support,
                  (if s = 0 then P.coeff 0
                   else if s = Finsupp.single (w2V 3) 1 then P.coeff (Finsupp.single (w2V 3) 1) * x
                   else if s = Finsupp.single (lagW3 1) 1 then P.coeff (Finsupp.single (lagW3 1) 1) * y
                   else if s = Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 then
                     P.coeff (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1) * (x * y)
                   else 0) =
                P.coeff 0 + P.coeff (Finsupp.single (w2V 3) 1) * x +
                  P.coeff (Finsupp.single (lagW3 1) 1) * y +
                  P.coeff (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1) * (x * y) := by
              let T4 : Finset (Vertex 4 →₀ ℕ) :=
                {0, Finsupp.single (w2V 3) 1, Finsupp.single (lagW3 1) 1,
                 Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1}
              rw [Finset.sum_subset (Finset.subset_union_left (s₂ := T4)) (fun s _ hnot ↦ by
                have hc : P.coeff s = 0 := notMem_support_iff.mp hnot
                split_ifs <;> simp_all [hc])]
              rw [← Finset.sum_subset (Finset.subset_union_right (s₁ := P.support)) (fun s _ hnot ↦ by
                simp only [T4, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
                simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2])]
              have h01 : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (w2V 3) 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
              have h02 : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (lagW3 1) 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
              have h03 : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 := fun h ↦ by
                have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (w2V 3)) h; simp [show lagW3 1 ≠ w2V 3 by decide] at this
              have h12 : (Finsupp.single (w2V 3) 1 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (lagW3 1) 1 := fun h ↦ by
                have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (w2V 3)) h; simp [show lagW3 1 ≠ w2V 3 by decide] at this
              have h13 : (Finsupp.single (w2V 3) 1 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 := fun h ↦ by
                have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (lagW3 1)) h; simp [show w2V 3 ≠ lagW3 1 by decide] at this
              have h23 : (Finsupp.single (lagW3 1) 1 : Vertex 4 →₀ ℕ) ≠ Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1 := fun h ↦ by
                have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (w2V 3)) h; simp [show lagW3 1 ≠ w2V 3 by decide] at this
              simp only [T4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
                h01, h02, h03, h12, h13, h23, h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm,
                or_self, not_false_eq_true, ↓reduceIte]; ring
            rw [hsum_4]
            rcases (show dP = 0 ∨ dP = 1 ∨ dP = 2 ∨ 3 ≤ dP by omega) with rfl | rfl | rfl | hge3
            · rw [hdeg_s (Finsupp.single (w2V 3) 1) (by simp), hdeg_s (Finsupp.single (lagW3 1) 1) (by simp),
                hdeg_s (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1) (by simp [Finsupp.sum_add_index'])]
              simp
            · rw [hdeg_s 0 (by simp),
                hdeg_s (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1) (by simp [Finsupp.sum_add_index'])]
              simp
            · rw [hdeg_s 0 (by simp), hdeg_s (Finsupp.single (w2V 3) 1) (by simp),
                hdeg_s (Finsupp.single (lagW3 1) 1) (by simp)]
              simp
            · rw [hdeg_s 0 (by simp; omega), hdeg_s (Finsupp.single (w2V 3) 1) (by simp; omega),
                hdeg_s (Finsupp.single (lagW3 1) 1) (by simp; omega),
                hdeg_s (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1) (by simp [Finsupp.sum_add_index']; omega)]
              have h0 : dP ≠ 0 := by omega
              have h1 : dP ≠ 1 := by omega
              have h2 : dP ≠ 2 := by omega
              simp [h0, h1, h2]
          rcases (show dP = 0 ∨ dP = 1 ∨ dP = 2 ∨ 3 ≤ dP by omega) with rfl | rfl | rfl | hge3
          · have hPC : P = C (P.coeff 0) := MvPolynomial.funext fun w ↦ by
              rw [hproj w, hev_2d]; simp
            have hα : P.coeff 0 ≠ 0 := fun h0 ↦ hP_ne (by rw [hPC, h0, map_zero])
            have hlam1 : lam = 1 := by
              rw [hPC, aeval_C, aeval_C, MvPolynomial.algebraMap_eq] at hP_lam
              have := congrArg (MvPolynomial.eval (0 : Vertex 5 → K)) hP_lam
              simp only [map_mul, eval_C] at this
              exact mul_right_cancel₀ hα (by linear_combination -this)
            exact Or.inl ⟨rfl, hlam1, P.coeff 0, hα, hPC⟩
          · set α₁ : K := -P.coeff (Finsupp.single (w2V 3) 1)
            set β₁ : K := -P.coeff (Finsupp.single (lagW3 1) 1)
            have hP_lin : P = C α₁ * linFormV U1f + C β₁ * linFormV L1f := MvPolynomial.funext fun w ↦ by
              rw [hproj w, hev_2d]; simp [α₁, β₁]
            have hev_lam (η : Vertex 5 → K) :
                (β₁ * g 3 - lam * α₁) * eval (tauUp Q b η 0) (linFormV U1f) +
                  (-(α₁ * (g 0)⁻¹) - lam * β₁) * eval (tauUp Q b η 0) (linFormV L1f) = 0 := by
              have h1 := congrArg (MvPolynomial.eval η) hP_lam
              simp only [map_mul, eval_C, eval_aeval_T] at h1
              have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
                funext fun v ↦ eval_tauUpPoly Q b η m' v
              rw [hτ 4, hτ 0, hP_lin] at h1
              simp only [map_add, map_mul, eval_C, hU1_tau4, hL1_tau4] at h1
              linear_combination h1
            -- Pick `η` making `U₁(τ_0) = 1, L₁(τ_0) = 0` and `U₁(τ_0) = 0, L₁(τ_0) = 1` via `hSURJ 0`!
            have hcoeff1 : β₁ * g 3 - lam * α₁ = 0 := by
              obtain ⟨η, hη⟩ := hSURJ 0 h0S (Pi.single (w2V 3) (-1))
              have hτ : tauUp Q b η 0 = Pi.single (w2V 3) (-1) := by
                funext v; by_cases hv : v = top4V
                · subst hv; rw [tauUp_top, Pi.single_eq_of_ne (by decide)]
                · exact hη v hv
              have hU1_v : eval (Pi.single (w2V 3) (-1 : K)) (linFormV U1f) = 1 := by
                unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                rw [Finset.sum_eq_single (w2V 3)]
                · rw [Pi.single_eq_same, ← v4Low_8_eq_T, show U1f (v4Low 8) = -1 by simp [U1f, embedV4_v4Low, u1VecB2]]; ring
                · intro v _ hv; simp [Pi.single_eq_of_ne hv]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              have hL1_v : eval (Pi.single (w2V 3) (-1 : K)) (linFormV L1f) = 0 := by
                unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                rw [Finset.sum_eq_single (w2V 3)]
                · rw [Pi.single_eq_same, ← v4Low_8_eq_T, show L1f (v4Low 8) = 0 by simp [L1f, embedV4_v4Low, ellVecB2]]; ring
                · intro v _ hv; simp [Pi.single_eq_of_ne hv]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              have h := hev_lam η; rw [hτ, hU1_v, hL1_v] at h; linear_combination h
            have hcoeff2 : -(α₁ * (g 0)⁻¹) - lam * β₁ = 0 := by
              obtain ⟨η, hη⟩ := hSURJ 0 h0S (Pi.single (lagW3 1) (-1))
              have hτ : tauUp Q b η 0 = Pi.single (lagW3 1) (-1) := by
                funext v; by_cases hv : v = top4V
                · subst hv; rw [tauUp_top, Pi.single_eq_of_ne (by decide)]
                · exact hη v hv
              have hU1_v : eval (Pi.single (lagW3 1) (-1 : K)) (linFormV U1f) = 0 := by
                unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                rw [Finset.sum_eq_single (lagW3 1)]
                · rw [Pi.single_eq_same, ← v4Low_12_eq_T, show U1f (v4Low 12) = 0 by simp [U1f, embedV4_v4Low, u1VecB2]]; ring
                · intro v _ hv; simp [Pi.single_eq_of_ne hv]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              have hL1_v : eval (Pi.single (lagW3 1) (-1 : K)) (linFormV L1f) = 1 := by
                unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                rw [Finset.sum_eq_single (lagW3 1)]
                · rw [Pi.single_eq_same, ← v4Low_12_eq_T, show L1f (v4Low 12) = -1 by simp [L1f, embedV4_v4Low, ellVecB2]]; ring
                · intro v _ hv; simp [Pi.single_eq_of_ne hv]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              have h := hev_lam η; rw [hτ, hU1_v, hL1_v] at h; linear_combination h
            have hα1_ne : α₁ ≠ 0 := by
              intro h0
              have hβ0 : β₁ = 0 := (mul_eq_zero.mp (by rw [h0] at hcoeff1; linear_combination hcoeff1)).resolve_right hg3
              exact hP_ne (by rw [hP_lin, h0, hβ0, map_zero, zero_mul, zero_mul, add_zero])
            have hβ1_eq : β₁ = α₁ * (lam / g 3) := by field_simp [hg3]; linear_combination hcoeff1
            have hsq : g 0 * lam ^ 2 + g 3 = 0 := by
              have h1 : α₁ * (g 0 * lam ^ 2 + g 3) = 0 := by
                have h2 : g 0 * g 3 * (-(α₁ * (g 0)⁻¹) - lam * β₁) = 0 := by rw [hcoeff2, mul_zero]
                rw [hβ1_eq] at h2; field_simp [hg0, hg3] at h2; linear_combination -h2
              exact (mul_eq_zero.mp h1).resolve_left hα1_ne
            refine Or.inr ⟨rfl, hsq, α₁, hα1_ne, ?_⟩
            rw [hP_lin, hβ1_eq, map_mul]; ring
          · -- `dP = 2`: `P = C γ * linFormV U1f * linFormV L1f`, contradicting `P.degreeOf (w2V 1) ≤ 1`!
            exfalso
            set γ : K := P.coeff (Finsupp.single (w2V 3) 1 + Finsupp.single (lagW3 1) 1)
            have hP_q : P = C γ * linFormV U1f * linFormV L1f := MvPolynomial.funext fun w ↦ by
              rw [hproj w, hev_2d]; simp [γ]; ring
            have hγ_ne : γ ≠ 0 := fun h0 ↦ hP_ne (by rw [hP_q, h0, map_zero, zero_mul, zero_mul])
            -- Evaluate at `t • Pi.single (w2V 1) 1`!
            have hev_t (t : K) : eval (t • (Pi.single (w2V 1) (1 : K) : Vertex 4 → K)) P = -(γ * g 0) * t ^ 2 := by
              rw [hP_q, map_mul, map_mul, eval_C]
              have hU1_t : eval (t • (Pi.single (w2V 1) (1 : K) : Vertex 4 → K)) (linFormV U1f) = t := by
                unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                rw [Finset.sum_eq_single (w2V 1)]
                · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ← v4Low_6_eq_T,
                    show U1f (v4Low 6) = 1 by simp [U1f, embedV4_v4Low, u1VecB2], one_mul]
                · intro v _ hv; simp [Pi.single_eq_of_ne hv]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              have hL1_t : eval (t • (Pi.single (w2V 1) (1 : K) : Vertex 4 → K)) (linFormV L1f) = -(g 0 * t) := by
                unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                rw [Finset.sum_eq_single (w2V 1)]
                · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ← v4Low_6_eq_T,
                    show L1f (v4Low 6) = -g 0 by simp [L1f, embedV4_v4Low, ellVecB2]]; ring
                · intro v _ hv; simp [Pi.single_eq_of_ne hv]
                · intro h'; exact absurd (Finset.mem_univ _) h'
              rw [hU1_t, hL1_t]; ring
            -- On the other hand, `P.degreeOf (w2V 1) ≤ 1` forces `eval (t • e_{w2V 1}) P = 0` since `P` is 2-homogeneous!
            have hev_0 : eval ((1 : K) • (Pi.single (w2V 1) (1 : K) : Vertex 4 → K)) P = 0 := by
              rw [MvPolynomial.eval_eq]
              refine Finset.sum_eq_zero fun s hs ↦ ?_
              have hsd : s.sum (fun _ m ↦ m) = 2 := isHomog_sum_eq_T hP_hom (mem_support_iff.mp hs)
              have hle1 : s (w2V 1) ≤ 1 := (monomial_le_degreeOf (w2V 1) hs).trans (hP_MA (w2V 1))
              have hex_other : ∃ v ∈ s.support, v ≠ w2V 1 := by
                by_contra hall; push Not at hall
                have hsum : s.sum (fun _ m ↦ m) = s (w2V 1) := by
                  rw [Finsupp.sum, Finset.sum_subset (Finset.subset_insert (w2V 1) s.support) (fun v hv hnot ↦ by
                    have hv' : v = w2V 1 := (Finset.mem_insert.mp hv).resolve_right hnot
                    subst hv'; exact Finsupp.notMem_support_iff.mp hnot)]
                  rw [Finset.sum_eq_single (w2V 1)]
                  · intro v hv hne; exact absurd (hall v (by
                      rcases Finset.mem_insert.mp hv with rfl | hmem
                      · exact absurd rfl hne
                      · exact hmem)) hne
                  · intro h'; exact absurd (Finset.mem_insert_self _ _) h'
                omega
              obtain ⟨v, hv, hne⟩ := hex_other
              have hprod0 : ∏ u ∈ s.support, ((1 : K) • (Pi.single (w2V 1) (1 : K) : Vertex 4 → K)) u ^ s u = 0 := by
                refine Finset.prod_eq_zero hv ?_
                simp [Pi.single_eq_of_ne hne, zero_pow (Finsupp.mem_support_iff.mp hv)]
              rw [hprod0, mul_zero]
            have h1 := hev_t 1; rw [hev_0, one_pow, mul_one] at h1
            exact mul_ne_zero hγ_ne hg0 (neg_eq_zero.mp h1.symm)
          · exfalso
            exact hP_ne (MvPolynomial.funext fun w ↦ by rw [hproj w, hev_2d]; simp [show dP ≠ 0 by omega, show dP ≠ 1 by omega, show dP ≠ 2 by omega])
        rcases hcls H' dH' hH'_ne hH'_hom hH'_MA hH'_top (fun he w ↦ (htrans he w).1) hlamH with
          ⟨hdH0, hlam1, αH, hαH, hH'C⟩ | ⟨hdH1, hsq, αH, hαH, hH'lin⟩
        · rcases hcls L' dL' hL'_ne hL'_hom hL'_MA hL'_top (fun he w ↦ (htrans he w).2) hlamL with
            ⟨hdL0, _, αL, hαL, hL'C⟩ | ⟨_, hsq, _, _, _⟩
          · -- BOTH `H'` and `L'` are nonzero constants! Shift `c₀ ↦ c₀ - αH / αL` to cancel `H`!
            have hna : n = a_ord := by omega
            have hHL_eq : H = C (αH / αL) * L := by
              rw [hH_eq, hL_eq, hH'C, hL'C]
              have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / αL) * C αL := by rw [← map_mul, div_mul_cancel₀ _ hαL]
              rw [this]; ring
            refine ⟨c₀ - αH / αL, fun m hm ↦ ?_⟩
            have htop_eq : topAt (c₀ - αH / αL) Q = topAt c₀ Q - C (αH / αL) * pderiv top4V Q := by
              unfold topAt; rw [map_sub]; ring
            have hsh_eq : shiftPolyBT U (topAt (c₀ - αH / αL) Q) =
                shiftPolyBT U (topAt c₀ Q) - C (αH / αL) * shiftPolyBT U (pderiv top4V Q) := by
              rw [htop_eq]; simp [shiftPolyBT]
            have hhom_sub (F₁ F₂ : MvPolynomial (Vertex 4) K) (m' : ℕ) :
                homogPartBT m' (F₁ - C (αH / αL) * F₂) = homogPartBT m' F₁ - C (αH / αL) * homogPartBT m' F₂ := by
              ext s; simp only [coeff_homogPartBT, coeff_sub, coeff_C_mul]; split_ifs <;> simp
            rw [hsh_eq, hhom_sub]
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
            · rw [hc₀ m hlt, hAmin m (hna ▸ hlt), mul_zero, sub_zero]
            · change H - C (αH / αL) * homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0
              rw [hna, hHL_eq]; change C (αH / αL) * L - C (αH / αL) * L = 0; rw [sub_self]
          · exfalso; rw [hlam1, one_pow, mul_one] at hsq; exact hg_sum hsq
        · rcases hcls L' dL' hL'_ne hL'_hom hL'_MA hL'_top (fun he w ↦ (htrans he w).2) hlamL with
            ⟨_, hlam1, _, _, _⟩ | ⟨_, _, αL, hαL, hL'lin⟩
          · exfalso; rw [hlam1, one_pow, mul_one] at hsq; exact hg_sum hsq
          · -- BOTH `H'` and `L'` are scalar multiples of `linFormV U1f + C (lam / g 3) * linFormV L1f`, contradicting `IsRelPrime H' L'`!
            exfalso
            set F := linFormV U1f + C (lam / g 3) * linFormV L1f
            have hF_unit : IsUnit F :=
              hrel ⟨C αH, by rw [hH'lin, mul_comm]⟩ ⟨C αL, by rw [hL'lin, mul_comm]⟩
            obtain ⟨W, hW⟩ := hF_unit.exists_right_inv
            have hev0 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hW
            have hF0 : eval (0 : Vertex 4 → K) F = 0 := by simp [F, linFormV]
            rw [map_mul, map_one, hF0, zero_mul] at hev0
            exact zero_ne_one hev0
  -- Choose `n = 17` (`> totalDegree (shiftPolyBT U (topAt c₀ Q))`): then `topAt c₀ Q = 0`, contradicting `Irreducible Q`!
  obtain ⟨c₀, hc₀⟩ := hind 17
  have hsh0 : shiftPolyBT U (topAt c₀ Q) = 0 := by
    ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have htd : (shiftPolyBT U (topAt c₀ Q)).totalDegree ≤ 16 := by
      unfold MvPolynomial.totalDegree
      refine Finset.sup_le fun t ht ↦ ?_
      have hdeg_le (v : Vertex 4) : t v ≤ 1 := by
        have hma_t : (shiftPolyBT U (topAt c₀ Q)).degreeOf v ≤ 1 := by
          refine (degreeOf_shiftPolyBT_le_T U _ v).trans ?_
          unfold topAt
          refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
          exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
        exact (monomial_le_degreeOf v ht).trans hma_t
      have hsum : t.sum (fun _ k ↦ k) ≤ ∑ _v : Vertex 4, (1 : ℕ) := by
        rw [Finsupp.sum]
        exact (Finset.sum_le_sum fun v _ ↦ hdeg_le v).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      have hcard : (∑ _v : Vertex 4, (1 : ℕ)) = 16 := by decide
      omega
    by_cases hlt : s.sum (fun _ k ↦ k) < 17
    · have h := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff s) (hc₀ _ hlt)
      rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    · by_contra hne; have := le_totalDegree (mem_support_iff.mpr hne); omega
  have htop0 : topAt c₀ Q = 0 := by
    by_contra hne; exact shiftPolyBT_ne_zero U hne hsh0
  -- `topAt c₀ Q = 0` means `Q = (X top4V - C c₀) * pderiv top4V Q`, contradicting `Irreducible Q`!
  have hQ_fac : Q = (X top4V - C c₀) * pderiv top4V Q := by
    have h1 := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
    have h2 : killVarBT top4V Q = -(C c₀ * pderiv top4V Q) := eq_neg_of_add_eq_zero_left htop0
    rw [h2] at h1; linear_combination h1
  rcases hCQ.irreducible.isUnit_or_isUnit hQ_fac with hu | hu
  · obtain ⟨W, hW⟩ := hu.exists_right_inv
    have hev := congrArg (MvPolynomial.eval (fun _ : Vertex 4 ↦ c₀)) hW
    simp at hev
  · -- `pderiv top4V Q` is a nonzero constant unit ⇒ `Q` depends only on `top4V`, contradicting `fullSupport bot4V`!
    obtain ⟨α, _, heq⟩ := isUnit_iff_eq_C_T hu
    have hdeg_bot : (pderiv top4V Q).degreeOf bot4V = 0 := by rw [heq]; simp
    have hQ_bot : Q.degreeOf bot4V = 0 := by
      rw [hQ_fac]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le bot4V _ _).trans ?_)
      rw [hdeg_bot, add_zero]
      exact (degreeOf_sub_le bot4V _ _).trans (max_le (by rw [degreeOf_X, if_neg (by decide)]) (by simp))
    have hmem : bot4V ∈ Q.vars := hCQ.fullSupport bot4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    obtain ⟨s, hs, hpos⟩ := hmem
    have := (monomial_le_degreeOf bot4V hs).trans_eq hQ_bot
    exact Finsupp.mem_support_iff.mp hpos (Nat.eq_zero_of_le_zero this)

/-! ### Section 3: Complete Survivor Branch 1 Engine (`uB1`, `dr_kill_03_of_diff_eq`, `c = 0` & `r ≥ 3` Kill, `r = 2` Pin) -/

private def uB1Vec (g₀ g₃ : K) : Fin 15 → K
  | 7  => -(g₀ * g₃)
  | 11 => g₀
  | 14 => g₃
  | _  => 0

private theorem uB1Vec_pencil {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hc0 : c 0 = 0) (hc3 : c 3 = 0) (hc12 : c 1 + c 2 = 0)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hg1 : g 1 = 0) (hg2 : g 2 = 0) (col : Fin 26) :
    ∑ r : Fin 15, uB1Vec (g 0) (g 3) r * tauMat (fun _ ↦ cagVec c a g) 4 r col =
      ∑ r : Fin 15, uB1Vec (g 0) (g 3) r * tauMat (fun _ ↦ cagVec c a g) 0 r col := by
  rw [sum_col_eq_evalColT _ _ 4 col _ (colSpecT_4_eq col),
    sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col)]
  fin_cases col <;>
    simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, hc0, hc3, ha0, ha1, ha3, ha4, ha5,
      hg1, hg2] <;>
    first | ring | linear_combination g 0 * hc12 | linear_combination -(g 0 * hc12)
          | linear_combination g 3 * hc12 | linear_combination -(g 3 * hc12)

set_option maxHeartbeats 800000 in
/-- **Unified 14D Closure on `S = {0, 4}` for ALL Nonzero Subcases of Survivor Branch 1:**
`uB1⊥ ⊆ kerImgClosure {0, 4} Q b` unconditionally whenever `c 1 ≠ 0 ∨ a 2 ≠ 0` and
`g 0 ≠ 0, g 3 ≠ 0, g 0 ≠ g 3, g 0 + g 3 ≠ 0, g 0^2 + g 0*g 3 + g 3^2 ≠ 0`! -/
private theorem branch1_14D_closure [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hc0 : c 0 = 0) (hc3 : c 3 = 0) (hc12 : c 1 + c 2 = 0)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0)
    (hg_ne : g 0 ≠ g 3) (hg_sum : g 0 + g 3 ≠ 0) (hg_cyc3 : g 0 ^ 2 + g 0 * g 3 + g 3 ^ 2 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ a 2 ≠ 0) :
    ∀ w : Vertex 4 → K, w top4V = 0 →
      (∑ r : Fin 15, uB1Vec (g 0) (g 3) r * w (v4Low r) = 0) →
      w ∈ kerImgClosure S04T Q b := by
  let W_inv : Submodule K (Fin 15 → K) := Submodule.span K ({uB1Vec (g 0) (g 3)} : Set (Fin 15 → K))
  have hmem_W (U : Fin 15 → K) : U ∈ W_inv ↔ ∃ α : K, U = α • uB1Vec (g 0) (g 3) := by
    rw [Submodule.mem_span_singleton]; constructor
    · rintro ⟨α, h⟩; exact ⟨α, h.symm⟩
    · rintro ⟨α, h⟩; exact ⟨α, h.symm⟩
  have hW_inv : ∀ W ∈ W_inv, ∃ W' ∈ W_inv, ∀ col : Fin 26,
      ∑ r : Fin 15, W r * tauMat (fun _ ↦ cagVec c a g) 4 r col =
        ∑ r : Fin 15, W' r * tauMat (fun _ ↦ cagVec c a g) 0 r col := by
    intro W hW; obtain ⟨α, rfl⟩ := (hmem_W W).mp hW
    refine ⟨α • uB1Vec (g 0) (g 3), (hmem_W _).mpr ⟨α, rfl⟩, fun col ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [uB1Vec_pencil hc0 hc3 hc12 ha0 ha1 ha3 ha4 ha5 hg1 hg2 col]
  by_contra hnot
  push Not at hnot
  obtain ⟨w₀, hw₀_top, hw₀_uB1, hw₀_not⟩ := hnot
  have hnot_sub : ¬ ∀ w : Vertex 4 → K, w top4V = 0 →
      (∀ W ∈ W_inv, ∑ r : Fin 15, W r * w (v4Low r) = 0) → w ∈ kerImgClosure S04T Q b := by
    intro hall; apply hw₀_not; refine hall w₀ hw₀_top fun W hW ↦ ?_
    obtain ⟨α, rfl⟩ := (hmem_W W).mp hW
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hw₀_uB1, mul_zero]
  obtain ⟨U, W, lam, hU_notW, hW_mem, hrel⟩ :=
    exists_left_gen_eigenvector_of_not_le hG (by decide : (0 : Fin 5) ∈ S04T)
      (by decide : (4 : Fin 5) ∈ S04T) (surj_face0_t hG hg0) W_inv hW_inv hnot_sub
  obtain ⟨al, rfl⟩ := (hmem_W W).mp hW_mem
  have hc2_eq : c 2 = -c 1 := eq_neg_of_add_eq_zero_right hc12
  by_cases hlam1 : lam = 1
  · -- **Generalized eigenvector at `lam = 1`:** 10 lines force `al = 0` and `U ∈ span{uB1}`!
    subst hlam1
    have hUrel (col : Fin 26) :
        evalColT U (cagVec c a g) (colTab4T col) - evalColT U (cagVec c a g) (colTab0T col) =
          al * evalColT (uB1Vec (g 0) (g 3)) (cagVec c a g) (colTab0T col) := by
      have h0 := hrel col
      rw [← sum_col_eq_evalColT _ _ 4 col _ (colSpecT_4_eq col),
        ← sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col),
        ← sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col)]
      simp only [one_mul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h0 ⊢
      exact h0
    have hU0 : U 0 = 0 := by
      have := hUrel 1; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, hc0] at this; exact this
    have hU1 : U 1 = 0 := by
      have := hUrel 6; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, ha5] at this; exact this
    have hU2 : U 2 = 0 := by
      have := hUrel 7; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, ha5, ha4] at this; exact this
    have hU3 : U 3 = 0 := by
      have := hUrel 8; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, ha4, ha3] at this; exact this
    have hU4 : U 4 = 0 := by
      have := hUrel 15; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, ha0] at this; exact this
    have e16 : -U 10 - U 13 * g 3 = al * g 3 ^ 2 := by
      have := hUrel 16; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec] at this; linear_combination this
    have e17 : -U 12 * g 3 + U 13 * g 3 - U 9 = 0 := by
      have := hUrel 17; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, hg2] at this; linear_combination this
    have e18 : U 10 = U 8 := by
      have := hUrel 18; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, hg2] at this; linear_combination this
    have e19 : -U 11 * g 3 + U 12 * g 3 - U 7 = 0 := by
      have := hUrel 19; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, hg1] at this; linear_combination this
    have e20 : U 9 = U 6 := by
      have := hUrel 20; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, hg1, hg2] at this; linear_combination this
    have e21 : U 8 = U 5 := by
      have := hUrel 21; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, hg1] at this; linear_combination this
    have e22 : U 11 * g 3 - U 14 * g 0 = al * g 0 * g 3 := by
      have := hUrel 22; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec] at this; linear_combination this
    have e23 : -U 13 * g 0 + U 14 * g 0 + U 7 = 0 := by
      have := hUrel 23; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, hg2] at this; linear_combination this
    have e24 : -U 12 * g 0 + U 13 * g 0 + U 6 = 0 := by
      have := hUrel 24; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec, hg1] at this; linear_combination this
    have e25 : U 12 * g 0 + U 5 = al * g 0 ^ 2 := by
      have := hUrel 25; simp [colTab0T, colTab4T, evalColT, uB1Vec, cagVec] at this; linear_combination this
    have h12_13 : U 12 = U 13 := by
      have h : (g 0 + g 3) * (U 12 - U 13) = 0 := by linear_combination -e17 - e20 - e24
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hg_sum)
    have hal0 : al = 0 := by
      have h : al * (g 0 ^ 2 + g 0 * g 3 + g 3 ^ 2) = 0 := by
        rw [h12_13] at e19 e25
        linear_combination -e16 - e18 - e21 - e25 - e19 - e23 - e22
      exact (mul_eq_zero.mp h).resolve_right hg_cyc3
    have hU13 : U 13 = 0 := by
      have h : (g 0 - g 3) * U 13 = 0 := by
        rw [hal0] at e16; rw [h12_13, hal0] at e25; linear_combination e16 + e18 + e21 + e25
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hg_ne)
    have hU12 : U 12 = 0 := h12_13.trans hU13
    have hU5 : U 5 = 0 := by rw [hU12, hal0] at e25; linear_combination e25
    have hU6 : U 6 = 0 := by rw [hU12, hU13] at e24; linear_combination e24
    have hU8 : U 8 = 0 := e21.trans hU5
    have hU9 : U 9 = 0 := e20.trans hU6
    have hU10 : U 10 = 0 := e18.trans hU8
    have hU7 : U 7 = -(U 14 * g 0) := by rw [hU13] at e23; linear_combination e23
    have hU7' : U 7 = U 14 / g 3 * (-g 0 * g 3) := by rw [hU7]; field_simp [hg3]
    have hU11 : U 11 = U 14 / g 3 * g 0 := by
      rw [hal0] at e22; field_simp [hg3]; linear_combination e22
    apply hU_notW
    refine (hmem_W U).mpr ⟨U 14 / g 3, funext fun r ↦ ?_⟩
    fin_cases r <;> simp [uB1Vec, Pi.smul_apply, smul_eq_mul, hU0, hU1, hU2, hU3, hU4, hU5, hU6, hU7', hU8, hU9, hU10, hU11, hU12, hU13,
      div_mul_cancel₀ _ hg3, mul_inv_cancel_right₀ hg3] <;>
      first | ring | (field_simp [hg3]; ring)
  · -- **Pure eigenvector with `lam ≠ 1`:** shift `U' := U + (lam - 1)⁻¹ * al • uB1`!
    have hlm1 : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
    let q : K := al / (1 - lam)
    let U' : Fin 15 → K := U - q • uB1Vec (g 0) (g 3)
    have hU'_ne : U' ≠ 0 := fun h0 ↦ hU_notW ((hmem_W U).mpr ⟨q, sub_eq_zero.mp h0⟩)
    have hU'rel (col : Fin 26) :
        evalColT U' (cagVec c a g) (colTab4T col) = lam * evalColT U' (cagVec c a g) (colTab0T col) := by
      have h0 := hrel col
      have h1 := uB1Vec_pencil hc0 hc3 hc12 ha0 ha1 ha3 ha4 ha5 hg1 hg2 col
      rw [← sum_col_eq_evalColT _ _ 4 col _ (colSpecT_4_eq col),
        ← sum_col_eq_evalColT _ _ 0 col _ (colSpecT_0_eq col)]
      simp only [U', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
        Finset.sum_sub_distrib, ← Finset.mul_sum] at h0 h1 ⊢
      rw [h1]
      have hq : q * (1 - lam) = al := div_mul_cancel₀ al (sub_ne_zero.mpr (Ne.symm hlam1))
      exact sub_eq_zero.mp (by
        linear_combination h0 - hq * (∑ r : Fin 15, uB1Vec (g 0) (g 3) r * tauMat (fun _ ↦ cagVec c a g) 0 r col))
    have e16 : U' 14 * g 3 = lam * (U' 10 + U' 13 * g 3 + U' 14 * g 3) := by
      have := hU'rel 16; simp [colTab0T, colTab4T, evalColT, cagVec] at this; linear_combination this
    have e17 : U' 13 * g 3 = lam * (U' 9 + U' 12 * g 3) := by
      have := hU'rel 17; simp [colTab0T, colTab4T, evalColT, cagVec, hg2] at this; linear_combination this
    have e18 : U' 10 = lam * U' 8 := by
      have := hU'rel 18; simp [colTab0T, colTab4T, evalColT, cagVec, hg2] at this; linear_combination this
    have e19 : U' 12 * g 3 = lam * (U' 7 + U' 11 * g 3) := by
      have := hU'rel 19; simp [colTab0T, colTab4T, evalColT, cagVec, hg1] at this; linear_combination this
    have e20 : U' 9 = lam * U' 6 := by
      have := hU'rel 20; simp [colTab0T, colTab4T, evalColT, cagVec, hg1, hg2] at this; linear_combination this
    have e21 : U' 8 = lam * U' 5 := by
      have := hU'rel 21; simp [colTab0T, colTab4T, evalColT, cagVec, hg1] at this; linear_combination this
    have e22 : U' 11 * g 3 = lam * (U' 14 * g 0) := by
      have := hU'rel 22; simp [colTab0T, colTab4T, evalColT, cagVec] at this; linear_combination this
    have e23 : U' 7 + U' 14 * g 0 = lam * (U' 13 * g 0) := by
      have := hU'rel 23; simp [colTab0T, colTab4T, evalColT, cagVec, hg2] at this; linear_combination this
    have e24 : U' 6 + U' 13 * g 0 = lam * (U' 12 * g 0) := by
      have := hU'rel 24; simp [colTab0T, colTab4T, evalColT, cagVec, hg1] at this; linear_combination this
    have e25 : U' 5 + U' 11 * g 0 + U' 12 * g 0 = lam * (U' 11 * g 0) := by
      have := hU'rel 25; simp [colTab0T, colTab4T, evalColT, cagVec] at this; linear_combination this
    have hcol2 : ((1 - lam) * (U' 13 + U' 14) - lam * U' 12) * c 1 = 0 := by
      have := hU'rel 2; simp [colTab0T, colTab4T, evalColT, cagVec, hc0] at this; linear_combination this
    have hcol10 : ((1 - lam) * (U' 13 + U' 14) - lam * U' 12) * a 2 = 0 := by
      have h10 := hU'rel 10; simp [colTab0T, colTab4T, evalColT, cagVec, ha5] at h10
      have h11 := hU'rel 11; simp [colTab0T, colTab4T, evalColT, cagVec, ha4, ha1] at h11
      linear_combination h10 + h11
    -- Show `(1 - lam) * (U' 13 + U' 14) - lam * U' 12 ≠ 0`!
    have hfac_ne : (1 - lam) * (U' 13 + U' 14) - lam * U' 12 ≠ 0 := by
      intro hfac0
      -- Also check `U' 12` and `U' 13` from `e17..e24`:
      have hlam0 : lam ≠ 0 := by
        intro h0
        have h14 : U' 14 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul] at e16; exact e16)).resolve_right hg3
        have h13 : U' 13 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul] at e17; exact e17)).resolve_right hg3
        have h12 : U' 12 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul] at e19; exact e19)).resolve_right hg3
        have h11 : U' 11 = 0 := (mul_eq_zero.mp (by rw [h0, zero_mul] at e22; exact e22)).resolve_right hg3
        have h10 : U' 10 = 0 := by rw [h0, zero_mul] at e18; exact e18
        have h9 : U' 9 = 0 := by rw [h0, zero_mul] at e20; exact e20
        have h8 : U' 8 = 0 := by rw [h0, zero_mul] at e21; exact e21
        have h7 : U' 7 = 0 := by rw [h0, h14] at e23; linear_combination e23
        have h6 : U' 6 = 0 := by rw [h0, h13] at e24; linear_combination e24
        have h5 : U' 5 = 0 := by rw [h0, h11, h12] at e25; linear_combination e25
        have h0' : U' 0 = 0 := by have := hU'rel 5; simp [colTab0T, colTab4T, evalColT, cagVec, h0, hc3] at this; exact this
        have h1' : U' 1 = 0 := by have := hU'rel 9; simp [colTab0T, colTab4T, evalColT, cagVec, h0, ha3] at this; exact this
        have h2' : U' 2 = 0 := by have := hU'rel 12; simp [colTab0T, colTab4T, evalColT, cagVec, h0, ha1, ha3] at this; exact this
        have h3' : U' 3 = 0 := by have := hU'rel 14; simp [colTab0T, colTab4T, evalColT, cagVec, h0, ha1, ha0] at this; exact this
        have h4' : U' 4 = 0 := by have := hU'rel 15; simp [colTab0T, colTab4T, evalColT, cagVec, h0, ha0] at this; exact this
        exact hU'_ne (funext fun r ↦ by
          fin_cases r <;> first
            | exact h0' | exact h1' | exact h2' | exact h3' | exact h4'
            | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
            | exact h11 | exact h12 | exact h13 | exact h14)
      -- Express `U' 12, U' 13` from `e17, e19, e20, e22, e23, e24`:
      -- `g 3 * U' 13 - lam * g 3 * U' 12 = lam ^ 2 * g 0 * (lam * U' 12 - U' 13)`
      -- ⇒ `(g 3 + lam ^ 2 * g 0) * U' 13 = lam * (g 3 + lam ^ 2 * g 0) * U' 12`!
      have hrel13 : (g 0 * lam ^ 2 + g 3) * (U' 13 - lam * U' 12) = 0 := by
        linear_combination e17 + lam * e20 + lam ^ 2 * e24
      by_cases hsq : g 0 * lam ^ 2 + g 3 = 0
      · -- At `g 3 = -g 0 * lam ^ 2`, combining `e16..e25` yields `U' 14 = 0`, `U' 13 = -U' 12`, and `U' 12 = 0`!
        have hg3_eq : g 3 = -(g 0 * lam ^ 2) := eq_neg_of_add_eq_zero_right hsq
        have he19 : g 0 * lam * (lam * (U' 12 + U' 13) + (lam - 1) * U' 14) = 0 := by
          rw [hg3_eq] at e19 e22; linear_combination -e19 - lam * e23 - lam * e22
        have he16 : g 0 * lam ^ 2 * (lam * (U' 12 + U' 13) + 2 * (lam - 1) * U' 14) = 0 := by
          rw [hg3_eq] at e16 e22; linear_combination e16 + lam * e18 + lam ^ 2 * e21 + lam ^ 3 * e25 - lam * (lam - 1) * e22
        have h14_0 : U' 14 = 0 := by
          have h1 : g 0 * lam ^ 2 * (lam - 1) * U' 14 = 0 := by linear_combination he16 - lam * he19
          exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hg0 (pow_ne_zero 2 hlam0)) hlm1)
        have h13_eq : U' 13 = -U' 12 := by
          rw [h14_0, mul_zero, add_zero] at he19
          have h1 : (g 0 * lam ^ 2) * (U' 12 + U' 13) = 0 := by linear_combination he19
          exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hg0 (pow_ne_zero 2 hlam0)))
        -- Plug `U' 13 = -U' 12, U' 14 = 0` into `hfac0`: `-U' 12 = 0`!
        have h12_0 : U' 12 = 0 := by rw [h13_eq, h14_0] at hfac0; linear_combination -hfac0
        have h13_0 : U' 13 = 0 := by rw [h13_eq, h12_0, neg_zero]
        have h11_0 : U' 11 = 0 := (mul_eq_zero.mp (by rw [h14_0] at e22; linear_combination e22)).resolve_right hg3
        have h5 : U' 5 = 0 := by rw [h11_0, h12_0] at e25; linear_combination e25
        have h6 : U' 6 = 0 := by rw [h12_0, h13_0] at e24; linear_combination e24
        have h7 : U' 7 = 0 := by rw [h13_0, h14_0] at e23; linear_combination e23
        have h8 : U' 8 = 0 := by rw [e21, h5, mul_zero]
        have h9 : U' 9 = 0 := by rw [e20, h6, mul_zero]
        have h10 : U' 10 = 0 := by rw [e18, h8, mul_zero]
        have h0' : U' 0 = 0 := by have := hU'rel 1; simp [colTab0T, colTab4T, evalColT, cagVec, hc0] at this; exact this.resolve_left hlam0
        have h1' : U' 1 = 0 := by have := hU'rel 6; simp [colTab0T, colTab4T, evalColT, cagVec, ha5] at this; exact this.resolve_left hlam0
        have h2' : U' 2 = 0 := by have := hU'rel 7; simp [colTab0T, colTab4T, evalColT, cagVec, ha5, ha4] at this; exact this.resolve_left hlam0
        have h3' : U' 3 = 0 := by have := hU'rel 8; simp [colTab0T, colTab4T, evalColT, cagVec, ha4, ha3] at this; exact this.resolve_left hlam0
        have h4' : U' 4 = 0 := by have := hU'rel 15; simp [colTab0T, colTab4T, evalColT, cagVec, ha0] at this; exact this
        exact hU'_ne (funext fun r ↦ by
          fin_cases r <;> first
            | exact h0' | exact h1' | exact h2' | exact h3' | exact h4'
            | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
            | exact h11_0 | exact h12_0 | exact h13_0 | exact h14_0)
      · -- `g 0 * lam ^ 2 + g 3 ≠ 0`: so `U' 13 = lam * U' 12`!
        have h13_eq : U' 13 = lam * U' 12 := sub_eq_zero.mp ((mul_eq_zero.mp hrel13).resolve_left hsq)
        -- Plug `U' 13 = lam * U' 12` into `e19 + lam * e23 + lam * e22`:
        -- `(g 3 - g 0 * lam ^ 3) * U' 12 = lam * (lam - 1) * g 0 * U' 14`!
        have h12_14 : (g 3 - g 0 * lam ^ 3) * U' 12 = lam * (lam - 1) * g 0 * U' 14 := by
          rw [h13_eq] at e23; linear_combination e19 + lam * e23 + lam * e22
        -- Meanwhile `hfac0` with `U' 13 = lam * U' 12` says `(1 - lam) * U' 14 = lam ^ 2 * U' 12`!
        have h14_12 : (1 - lam) * U' 14 = lam ^ 2 * U' 12 := by rw [h13_eq] at hfac0; linear_combination hfac0
        -- Combine `h12_14` and `h14_12`: `g 3 * U' 12 = 0`!
        have h12_0 : U' 12 = 0 := by
          have h : g 3 * U' 12 = 0 := by linear_combination h12_14 - lam * g 0 * h14_12
          exact (mul_eq_zero.mp h).resolve_left hg3
        have h14_0 : U' 14 = 0 := by
          rw [h12_0, mul_zero] at h14_12
          exact (mul_eq_zero.mp h14_12).resolve_left (sub_ne_zero.mpr (Ne.symm hlam1))
        have h13_0 : U' 13 = 0 := by rw [h13_eq, h12_0, mul_zero]
        have h11_0 : U' 11 = 0 := (mul_eq_zero.mp (by rw [h14_0] at e22; linear_combination e22)).resolve_right hg3
        have h5 : U' 5 = 0 := by rw [h11_0, h12_0] at e25; linear_combination e25
        have h6 : U' 6 = 0 := by rw [h12_0, h13_0] at e24; linear_combination e24
        have h7 : U' 7 = 0 := by rw [h13_0, h14_0] at e23; linear_combination e23
        have h8 : U' 8 = 0 := by rw [e21, h5, mul_zero]
        have h9 : U' 9 = 0 := by rw [e20, h6, mul_zero]
        have h10 : U' 10 = 0 := by rw [e18, h8, mul_zero]
        have h0' : U' 0 = 0 := by have := hU'rel 1; simp [colTab0T, colTab4T, evalColT, cagVec, hc0] at this; exact this.resolve_left hlam0
        have h1' : U' 1 = 0 := by have := hU'rel 6; simp [colTab0T, colTab4T, evalColT, cagVec, ha5] at this; exact this.resolve_left hlam0
        have h2' : U' 2 = 0 := by have := hU'rel 7; simp [colTab0T, colTab4T, evalColT, cagVec, ha5, ha4] at this; exact this.resolve_left hlam0
        have h3' : U' 3 = 0 := by have := hU'rel 8; simp [colTab0T, colTab4T, evalColT, cagVec, ha4, ha3] at this; exact this.resolve_left hlam0
        have h4' : U' 4 = 0 := by have := hU'rel 15; simp [colTab0T, colTab4T, evalColT, cagVec, ha0] at this; exact this
        exact hU'_ne (funext fun r ↦ by
          fin_cases r <;> first
            | exact h0' | exact h1' | exact h2' | exact h3' | exact h4'
            | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10
            | exact h11_0 | exact h12_0 | exact h13_0 | exact h14_0)
    have hc1_0 : c 1 = 0 := (mul_eq_zero.mp hcol2).resolve_left hfac_ne
    have ha2_0 : a 2 = 0 := (mul_eq_zero.mp hcol10).resolve_left hfac_ne
    rcases hnz with h1 | h2
    · exact h1 hc1_0
    · exact h2 ha2_0

/-- **All-Degree 3-Round `Dr` Kill (`dr_kill_03_of_diff_eq`):**
for ANY polynomial `Dr : MvPolynomial (Vertex 4) K` with `Dr.degreeOf top4V = 0` and ANY
`g 0, g 3 ∈ K` with `g 0 ≠ 0, g 3 ≠ 0, g 0 ≠ g 3`:
if `∀ η, g 0 * (eval (lowEta η 1) Dr - eval (lowEta η 0) Dr) + g 3 * (eval (lowEta η 4) Dr - eval (lowEta η 3) Dr) = 0`,
then `∀ v : Vertex 4, (v 0 = true ∨ v 3 = true) → Dr.degreeOf v = 0`! -/
theorem dr_kill_03_of_diff_eq [Infinite K]
    {Dr : MvPolynomial (Vertex 4) K} (hDr_top : Dr.degreeOf top4V = 0)
    {g₀ g₃ : K} (hg0 : g₀ ≠ 0) (hg3 : g₃ ≠ 0) (hg_ne : g₀ ≠ g₃)
    (hdiff : ∀ η : Vertex 5 → K,
      g₀ * (eval (lowEta η 1) Dr - eval (lowEta η 0) Dr) +
        g₃ * (eval (lowEta η 4) Dr - eval (lowEta η 3) Dr) = 0) :
    ∀ v : Vertex 4, (v 0 = true ∨ v 3 = true) → Dr.degreeOf v = 0 := by
  classical
  -- Lift `hdiff` to a polynomial identity in `MvPolynomial (Vertex 5) K` using `rename (Fin.insertNth m false)`:
  have hDr_top_zero (s : Vertex 4 →₀ ℕ) (hs : s ∈ Dr.support) : s top4V = 0 :=
    Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hDr_top)
  have hev_ren (m : Fin 5) (η : Vertex 5 → K) :
      eval η (rename (Fin.insertNth (α := fun _ ↦ Bool) m false) Dr) = eval (lowEta η m) Dr := by
    rw [eval_rename, MvPolynomial.eval_eq, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v = top4V
    · subst hv; rw [hDr_top_zero s hs, pow_zero, pow_zero]
    · simp [lowEta, hv]
  have hpoly : C g₀ * (rename (Fin.insertNth (α := fun _ ↦ Bool) 1 false) Dr - rename (Fin.insertNth (α := fun _ ↦ Bool) 0 false) Dr) +
      C g₃ * (rename (Fin.insertNth (α := fun _ ↦ Bool) 4 false) Dr - rename (Fin.insertNth (α := fun _ ↦ Bool) 3 false) Dr) = 0 :=
    MvPolynomial.funext fun η ↦ by
      simp only [map_add, map_sub, map_mul, eval_C, map_zero]
      rw [hev_ren 1, hev_ren 0, hev_ren 4, hev_ren 3]
      exact hdiff η
  -- Coefficient extraction on `rename (Fin.insertNth m false) Dr`:
  have hcoeff_ren (m : Fin 5) (t : Vertex 5 →₀ ℕ) :
      (rename (Fin.insertNth (α := fun _ ↦ Bool) m false) Dr).coeff t =
        if ∀ u ∈ t.support, u m = false then Dr.coeff (t.mapDomain (Fin.removeNth m)) else 0 := by
    split_ifs with hbit
    · -- `t = (t.mapDomain (Fin.removeNth m)).mapDomain (Fin.insertNth m false)`!
      have ht_eq : t = (t.mapDomain (Fin.removeNth m)).mapDomain (Fin.insertNth (α := fun _ ↦ Bool) m false) := by
        ext u
        by_cases hu : u m = false
        · have h1 : Fin.insertNth (α := fun _ ↦ Bool) m false (Fin.removeNth m u) = u := by
            funext k; by_cases hkm : k = m
            · subst hkm; simp [hu]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkm; simp [Fin.removeNth]
          have h2 : (t.mapDomain (Fin.removeNth m)) (Fin.removeNth m u) = t u := by
            rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single u]
            · simp
            · intro w hw hwu
              have hw0 : w m = false := hbit w hw
              have hne : Fin.removeNth m w ≠ Fin.removeNth m u := fun heq ↦ hwu (by
                funext k; by_cases hkm : k = m
                · subst hkm; rw [hw0, hu]
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkm
                  exact congrFun heq j)
              simp [Finsupp.single_eq_of_ne hne.symm]
            · intro hnot
              have htu : t u = 0 := Finsupp.notMem_support_iff.mp hnot
              rw [htu, Finsupp.single_zero, Finsupp.zero_apply]
          conv_rhs => rw [← h1]
          rw [Finsupp.mapDomain_apply_of_injective (insertNth_bool_inj m false), h2]
        · have htu : t u = 0 := by
            by_contra hne; exact hu (hbit u (Finsupp.mem_support_iff.mpr hne))
          rw [htu]
          symm
          rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          have hne : Fin.insertNth (α := fun _ ↦ Bool) m false v ≠ u := fun heq ↦ hu (by rw [← heq, Fin.insertNth_apply_same])
          simp [Finsupp.single_eq_of_ne hne.symm]
      conv_lhs => rw [ht_eq]
      rw [MvPolynomial.coeff_rename_mapDomain _ (insertNth_bool_inj m false)]
    · push Not at hbit
      obtain ⟨u, hu_supp, hu_bit⟩ := hbit
      refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun s hs ↦ ?_
      exfalso
      have hsu : s.mapDomain (Fin.insertNth (α := fun _ ↦ Bool) m false) u = 0 := by
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        have hne : Fin.insertNth (α := fun _ ↦ Bool) m false v ≠ u := fun heq ↦ hu_bit (by rw [← heq, Fin.insertNth_apply_same])
        simp [Finsupp.single_eq_of_ne hne.symm]
      rw [hs] at hsu
      exact Finsupp.mem_support_iff.mp hu_supp hsu
  have hcoeff_at (t : Vertex 5 →₀ ℕ) :
      g₀ * ((if ∀ u ∈ t.support, u 1 = false then Dr.coeff (t.mapDomain (Fin.removeNth 1)) else 0) -
            (if ∀ u ∈ t.support, u 0 = false then Dr.coeff (t.mapDomain (Fin.removeNth 0)) else 0)) +
      g₃ * ((if ∀ u ∈ t.support, u 4 = false then Dr.coeff (t.mapDomain (Fin.removeNth 4)) else 0) -
            (if ∀ u ∈ t.support, u 3 = false then Dr.coeff (t.mapDomain (Fin.removeNth 3)) else 0)) = 0 := by
    have h := congrArg (fun F : MvPolynomial (Vertex 5) K ↦ F.coeff t) hpoly
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_sub, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    simpa only [hcoeff_ren] using h
  -- Helper: `mapDomain (Fin.removeNth m) (s.mapDomain (Fin.insertNth m false)) = s`!
  have hrem_ins (m : Fin 5) (s : Vertex 4 →₀ ℕ) :
      (s.mapDomain (Fin.insertNth (α := fun _ ↦ Bool) m false)).mapDomain (Fin.removeNth m) = s := by
    rw [← Finsupp.mapDomain_comp]
    have hcomp : Fin.removeNth m ∘ Fin.insertNth (α := fun _ ↦ Bool) m false = id :=
      _root_.funext fun v ↦ Fin.removeNth_insertNth (α := fun _ ↦ Bool) m false v
    rw [hcomp, Finsupp.mapDomain_id]
  have hsupp_ins (m : Fin 5) (s : Vertex 4 →₀ ℕ) (u : Vertex 5) :
      u ∈ (s.mapDomain (Fin.insertNth (α := fun _ ↦ Bool) m false)).support ↔ ∃ v ∈ s.support, Fin.insertNth m false v = u := by
    constructor
    · intro hu
      have hne := Finsupp.mem_support_iff.mp hu
      by_contra hall; push Not at hall
      apply hne; rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      simp [Finsupp.single_eq_of_ne (Ne.symm (hall v hv))]
    · rintro ⟨v, hv, rfl⟩
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply_of_injective (insertNth_bool_inj m false)]
      exact Finsupp.mem_support_iff.mp hv
  -- Small closed `decide` lemmas for `Fin.insertNth` / `Fin.removeNth` on `Vertex 4`/`Vertex 5`:
  have hi1_0 : ∀ v : Vertex 4, v 0 = true → (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 0 = true := by decide
  have hi1_3 : ∀ v : Vertex 4, v 2 = true → (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 3 = true := by decide
  have hi1_4 : ∀ v : Vertex 4, v 3 = true → (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 4 = true := by decide
  have hi1_3f : ∀ v : Vertex 4, v 2 = false → (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 3 = false := by decide
  have hi1_4f : ∀ v : Vertex 4, v 3 = false → (Fin.insertNth (α := fun _ ↦ Bool) 1 false v) 4 = false := by decide
  have hi3_0 : ∀ v : Vertex 4, v 0 = true → (Fin.insertNth (α := fun _ ↦ Bool) 3 false v) 0 = true := by decide
  have hi3_1 : ∀ v : Vertex 4, v 1 = true → (Fin.insertNth (α := fun _ ↦ Bool) 3 false v) 1 = true := by decide
  have hi3_4 : ∀ v : Vertex 4, v 3 = true → (Fin.insertNth (α := fun _ ↦ Bool) 3 false v) 4 = true := by decide
  have hi3_0f : ∀ v : Vertex 4, v 0 = false → (Fin.insertNth (α := fun _ ↦ Bool) 3 false v) 0 = false := by decide
  have hi3_1f : ∀ v : Vertex 4, v 1 = false → (Fin.insertNth (α := fun _ ↦ Bool) 3 false v) 1 = false := by decide
  have hi13_eq : ∀ v : Vertex 4, v 1 = false → v 2 = false →
      Fin.insertNth (α := fun _ ↦ Bool) 1 false v = Fin.insertNth (α := fun _ ↦ Bool) 3 false v := by decide
  have hr4_i1_0 : ∀ v : Vertex 4, v 0 = true →
      (Fin.removeNth 4 (Fin.insertNth (α := fun _ ↦ Bool) 1 false v)) 0 = true := by decide
  have hr4_i1_2 : ∀ v : Vertex 4, v 2 = true →
      (Fin.removeNth 4 (Fin.insertNth (α := fun _ ↦ Bool) 1 false v)) 3 = true := by decide
  have hr34_eq : ∀ u : Vertex 5, u 3 = false → u 4 = false →
      Fin.removeNth (α := fun _ ↦ Bool) 4 u = Fin.removeNth (α := fun _ ↦ Bool) 3 u := by decide
  have hr0_i3_1 : ∀ v : Vertex 4, v 1 = true →
      (Fin.removeNth 0 (Fin.insertNth (α := fun _ ↦ Bool) 3 false v)) 0 = true := by decide
  have hr0_i3_3 : ∀ v : Vertex 4, v 3 = true →
      (Fin.removeNth 0 (Fin.insertNth (α := fun _ ↦ Bool) 3 false v)) 3 = true := by decide
  have hr01_eq : ∀ u : Vertex 5, u 0 = false → u 1 = false →
      Fin.removeNth (α := fun _ ↦ Bool) 1 u = Fin.removeNth (α := fun _ ↦ Bool) 0 u := by decide
  -- **Round 1 & 2:** Kill EVERY `s` with `(∃ v ∈ s.support, v 0 = true) ∧ (∃ v ∈ s.support, v 3 = true)`!
  have hkill_03 (s : Vertex 4 →₀ ℕ)
      (h0 : ∃ v ∈ s.support, v 0 = true) (h3 : ∃ v ∈ s.support, v 3 = true) :
      Dr.coeff s = 0 := by
    obtain ⟨v0, hv0, hb0⟩ := h0
    obtain ⟨v3, hv3, hb3⟩ := h3
    by_cases h2 : ∃ v ∈ s.support, v 2 = true
    · obtain ⟨v2, hv2, hb2⟩ := h2
      set t := s.mapDomain (Fin.insertNth (α := fun _ ↦ Bool) 1 false)
      have ht1 : ∀ u ∈ t.support, u 1 = false := by
        intro u hu; obtain ⟨v, _, rfl⟩ := (hsupp_ins 1 s u).mp hu; simp
      have ht0 : ¬ ∀ u ∈ t.support, u 0 = false := fun h ↦ by
        have := h (Fin.insertNth 1 false v0) ((hsupp_ins 1 s _).mpr ⟨v0, hv0, rfl⟩)
        rw [hi1_0 v0 hb0] at this; cases this
      have ht4 : ¬ ∀ u ∈ t.support, u 4 = false := fun h ↦ by
        have := h (Fin.insertNth 1 false v3) ((hsupp_ins 1 s _).mpr ⟨v3, hv3, rfl⟩)
        rw [hi1_4 v3 hb3] at this; cases this
      have ht3 : ¬ ∀ u ∈ t.support, u 3 = false := fun h ↦ by
        have := h (Fin.insertNth 1 false v2) ((hsupp_ins 1 s _).mpr ⟨v2, hv2, rfl⟩)
        rw [hi1_3 v2 hb2] at this; cases this
      have h := hcoeff_at t
      rw [if_pos ht1, if_neg ht0, if_neg ht4, if_neg ht3, hrem_ins] at h
      simp only [sub_zero, sub_self, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hg0
    · push Not at h2
      by_cases h1 : ∃ v ∈ s.support, v 1 = true
      · obtain ⟨v1, hv1, hb1⟩ := h1
        set t := s.mapDomain (Fin.insertNth (α := fun _ ↦ Bool) 3 false)
        have ht3 : ∀ u ∈ t.support, u 3 = false := by
          intro u hu; obtain ⟨v, _, rfl⟩ := (hsupp_ins 3 s u).mp hu; simp
        have ht0 : ¬ ∀ u ∈ t.support, u 0 = false := fun h ↦ by
          have := h (Fin.insertNth 3 false v0) ((hsupp_ins 3 s _).mpr ⟨v0, hv0, rfl⟩)
          rw [hi3_0 v0 hb0] at this; cases this
        have ht1 : ¬ ∀ u ∈ t.support, u 1 = false := fun h ↦ by
          have := h (Fin.insertNth 3 false v1) ((hsupp_ins 3 s _).mpr ⟨v1, hv1, rfl⟩)
          rw [hi3_1 v1 hb1] at this; cases this
        have ht4 : ¬ ∀ u ∈ t.support, u 4 = false := fun h ↦ by
          have := h (Fin.insertNth 3 false v3) ((hsupp_ins 3 s _).mpr ⟨v3, hv3, rfl⟩)
          rw [hi3_4 v3 hb3] at this; cases this
        have h := hcoeff_at t
        rw [if_neg ht1, if_neg ht0, if_neg ht4, if_pos ht3, hrem_ins] at h
        simp only [sub_self, mul_zero, zero_add, zero_sub, mul_neg, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hg3
      · push Not at h1
        -- Every `v ∈ s.support` has `v 1 = false ∧ v 2 = false`, so `insertNth 1 false v = insertNth 3 false v`!
        set t := s.mapDomain (Fin.insertNth (α := fun _ ↦ Bool) 1 false)
        have ht_eq3 : t = s.mapDomain (Fin.insertNth 3 false) := by
          dsimp only [t]; rw [Finsupp.mapDomain, Finsupp.mapDomain]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hv1 : v 1 = false := by cases h' : v 1; rfl; exact absurd h' (h1 v hv)
          have hv2 : v 2 = false := by cases h' : v 2; rfl; exact absurd h' (h2 v hv)
          dsimp only; rw [hi13_eq v hv1 hv2]
        have ht1 : ∀ u ∈ t.support, u 1 = false := by
          intro u hu; obtain ⟨v, _, rfl⟩ := (hsupp_ins 1 s u).mp hu; simp
        have ht3 : ∀ u ∈ t.support, u 3 = false := by
          intro u hu; rw [ht_eq3] at hu; obtain ⟨v, _, rfl⟩ := (hsupp_ins 3 s u).mp hu; simp
        have ht0 : ¬ ∀ u ∈ t.support, u 0 = false := fun h ↦ by
          have := h (Fin.insertNth 1 false v0) ((hsupp_ins 1 s _).mpr ⟨v0, hv0, rfl⟩)
          rw [hi1_0 v0 hb0] at this; cases this
        have ht4 : ¬ ∀ u ∈ t.support, u 4 = false := fun h ↦ by
          have := h (Fin.insertNth 1 false v3) ((hsupp_ins 1 s _).mpr ⟨v3, hv3, rfl⟩)
          rw [hi1_4 v3 hb3] at this; cases this
        have h := hcoeff_at t
        rw [if_pos ht1, if_neg ht0, if_neg ht4, if_pos ht3] at h
        have hr1 : t.mapDomain (Fin.removeNth 1) = s := hrem_ins 1 s
        have hr3 : t.mapDomain (Fin.removeNth 3) = s := by rw [ht_eq3]; exact hrem_ins 3 s
        rw [hr1, hr3] at h
        have hfac : (g₀ - g₃) * Dr.coeff s = 0 := by linear_combination h
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hg_ne)
  -- **Round 3:** Kill EVERY `s` with `∃ v ∈ s.support, v 0 = true` AND every `s` with `∃ v ∈ s.support, v 3 = true`!
  have hkill_0 (s : Vertex 4 →₀ ℕ) (h0 : ∃ v ∈ s.support, v 0 = true) : Dr.coeff s = 0 := by
    by_cases h3 : ∃ v ∈ s.support, v 3 = true
    · exact hkill_03 s h0 h3
    · push Not at h3
      obtain ⟨v0, hv0, hb0⟩ := h0
      set t := s.mapDomain (Fin.insertNth (α := fun _ ↦ Bool) 1 false)
      have ht1 : ∀ u ∈ t.support, u 1 = false := by
        intro u hu; obtain ⟨v, _, rfl⟩ := (hsupp_ins 1 s u).mp hu; simp
      have ht0 : ¬ ∀ u ∈ t.support, u 0 = false := fun h ↦ by
        have := h (Fin.insertNth 1 false v0) ((hsupp_ins 1 s _).mpr ⟨v0, hv0, rfl⟩)
        rw [hi1_0 v0 hb0] at this; cases this
      have ht4 : ∀ u ∈ t.support, u 4 = false := by
        intro u hu; obtain ⟨v, hv, rfl⟩ := (hsupp_ins 1 s u).mp hu
        have hv3 : v 3 = false := by cases h' : v 3; rfl; exact absurd h' (h3 v hv)
        exact hi1_4f v hv3
      by_cases h2 : ∃ v ∈ s.support, v 2 = true
      · obtain ⟨v2, hv2, hb2⟩ := h2
        have ht3 : ¬ ∀ u ∈ t.support, u 3 = false := fun h ↦ by
          have := h (Fin.insertNth 1 false v2) ((hsupp_ins 1 s _).mpr ⟨v2, hv2, rfl⟩)
          rw [hi1_3 v2 hb2] at this; cases this
        -- `s' := t.mapDomain (Fin.removeNth 4)` has BOTH `v 0 = true` (from `v0`) AND `v 3 = true` (from `v2`)!
        set s' := t.mapDomain (Fin.removeNth 4)
        have hs'_03 : Dr.coeff s' = 0 := by
          refine hkill_03 s' ?_ ?_
          · refine ⟨Fin.removeNth 4 (Fin.insertNth (α := fun _ ↦ Bool) 1 false v0), ?_, hr4_i1_0 v0 hb0⟩
            rw [Finsupp.mem_support_iff]
            have h1 : Fin.insertNth (α := fun _ ↦ Bool) 1 false v0 ∈ t.support := (hsupp_ins 1 s _).mpr ⟨v0, hv0, rfl⟩
            have h4_eq : ∀ u ∈ t.support, Fin.removeNth 4 u = Fin.removeNth 4 (Fin.insertNth (α := fun _ ↦ Bool) 1 false v0) →
                u = Fin.insertNth (α := fun _ ↦ Bool) 1 false v0 := fun u hu heq ↦ by
              have hu4 := ht4 u hu
              have hv4 := ht4 _ h1
              funext k; by_cases hkm : k = 4
              · subst hkm; rw [hu4, hv4]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkm; exact congrFun heq j
            dsimp only [s']
            rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (Fin.insertNth (α := fun _ ↦ Bool) 1 false v0)]
            · simp; exact Finsupp.mem_support_iff.mp h1
            · intro u hu hne; exact Finsupp.single_eq_of_ne (fun heq ↦ hne (h4_eq u hu heq.symm))
            · intro hnot; exact absurd h1 hnot
          · refine ⟨Fin.removeNth 4 (Fin.insertNth (α := fun _ ↦ Bool) 1 false v2), ?_, hr4_i1_2 v2 hb2⟩
            rw [Finsupp.mem_support_iff]
            have h1 : Fin.insertNth (α := fun _ ↦ Bool) 1 false v2 ∈ t.support := (hsupp_ins 1 s _).mpr ⟨v2, hv2, rfl⟩
            have h4_eq : ∀ u ∈ t.support, Fin.removeNth 4 u = Fin.removeNth 4 (Fin.insertNth (α := fun _ ↦ Bool) 1 false v2) →
                u = Fin.insertNth (α := fun _ ↦ Bool) 1 false v2 := fun u hu heq ↦ by
              have hu4 := ht4 u hu
              have hv4 := ht4 _ h1
              funext k; by_cases hkm : k = 4
              · subst hkm; rw [hu4, hv4]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkm; exact congrFun heq j
            dsimp only [s']
            rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (Fin.insertNth (α := fun _ ↦ Bool) 1 false v2)]
            · simp; exact Finsupp.mem_support_iff.mp h1
            · intro u hu hne; exact Finsupp.single_eq_of_ne (fun heq ↦ hne (h4_eq u hu heq.symm))
            · intro hnot; exact absurd h1 hnot
        have h := hcoeff_at t
        rw [if_pos ht1, if_neg ht0, if_pos ht4, if_neg ht3, hrem_ins] at h
        change g₀ * (Dr.coeff s - 0) + g₃ * (Dr.coeff s' - 0) = 0 at h
        rw [hs'_03] at h; simp only [sub_zero, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hg0
      · push Not at h2
        -- Every `u ∈ t.support` has `u 3 = false ∧ u 4 = false`, so `Fin.removeNth 4 u = Fin.removeNth 3 u`!
        have ht3 : ∀ u ∈ t.support, u 3 = false := by
          intro u hu; obtain ⟨v, hv, rfl⟩ := (hsupp_ins 1 s u).mp hu
          have hv2 : v 2 = false := by cases h' : v 2; rfl; exact absurd h' (h2 v hv)
          exact hi1_3f v hv2
        have hrem34 : t.mapDomain (Fin.removeNth 4) = t.mapDomain (Fin.removeNth 3) := by
          rw [Finsupp.mapDomain, Finsupp.mapDomain]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          dsimp only; rw [hr34_eq u (ht3 u hu) (ht4 u hu)]
        have h := hcoeff_at t
        rw [if_pos ht1, if_neg ht0, if_pos ht4, if_pos ht3, hrem_ins, hrem34, sub_self, mul_zero, add_zero, sub_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hg0
  have hkill_3 (s : Vertex 4 →₀ ℕ) (h3 : ∃ v ∈ s.support, v 3 = true) : Dr.coeff s = 0 := by
    by_cases h0 : ∃ v ∈ s.support, v 0 = true
    · exact hkill_03 s h0 h3
    · push Not at h0
      obtain ⟨v3, hv3, hb3⟩ := h3
      set t := s.mapDomain (Fin.insertNth (α := fun _ ↦ Bool) 3 false)
      have ht3 : ∀ u ∈ t.support, u 3 = false := by
        intro u hu; obtain ⟨v, _, rfl⟩ := (hsupp_ins 3 s u).mp hu; simp
      have ht4 : ¬ ∀ u ∈ t.support, u 4 = false := fun h ↦ by
        have := h (Fin.insertNth 3 false v3) ((hsupp_ins 3 s _).mpr ⟨v3, hv3, rfl⟩)
        rw [hi3_4 v3 hb3] at this; cases this
      have ht0 : ∀ u ∈ t.support, u 0 = false := by
        intro u hu; obtain ⟨v, hv, rfl⟩ := (hsupp_ins 3 s u).mp hu
        have hv0 : v 0 = false := by cases h' : v 0; rfl; exact absurd h' (h0 v hv)
        exact hi3_0f v hv0
      by_cases h1 : ∃ v ∈ s.support, v 1 = true
      · obtain ⟨v1, hv1, hb1⟩ := h1
        have ht1 : ¬ ∀ u ∈ t.support, u 1 = false := fun h ↦ by
          have := h (Fin.insertNth 3 false v1) ((hsupp_ins 3 s _).mpr ⟨v1, hv1, rfl⟩)
          rw [hi3_1 v1 hb1] at this; cases this
        set s' := t.mapDomain (Fin.removeNth 0)
        have hs'_03 : Dr.coeff s' = 0 := by
          refine hkill_03 s' ?_ ?_
          · refine ⟨Fin.removeNth 0 (Fin.insertNth (α := fun _ ↦ Bool) 3 false v1), ?_, hr0_i3_1 v1 hb1⟩
            rw [Finsupp.mem_support_iff]
            have h1' : Fin.insertNth (α := fun _ ↦ Bool) 3 false v1 ∈ t.support := (hsupp_ins 3 s _).mpr ⟨v1, hv1, rfl⟩
            have h0_eq : ∀ u ∈ t.support, Fin.removeNth 0 u = Fin.removeNth 0 (Fin.insertNth (α := fun _ ↦ Bool) 3 false v1) →
                u = Fin.insertNth (α := fun _ ↦ Bool) 3 false v1 := fun u hu heq ↦ by
              have hu0 := ht0 u hu; have hv0 := ht0 _ h1'
              funext k; by_cases hkm : k = 0
              · subst hkm; rw [hu0, hv0]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkm; exact congrFun heq j
            dsimp only [s']
            rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (Fin.insertNth (α := fun _ ↦ Bool) 3 false v1)]
            · simp; exact Finsupp.mem_support_iff.mp h1'
            · intro u hu hne; exact Finsupp.single_eq_of_ne (fun heq ↦ hne (h0_eq u hu heq.symm))
            · intro hnot; exact absurd h1' hnot
          · refine ⟨Fin.removeNth 0 (Fin.insertNth (α := fun _ ↦ Bool) 3 false v3), ?_, hr0_i3_3 v3 hb3⟩
            rw [Finsupp.mem_support_iff]
            have h1' : Fin.insertNth (α := fun _ ↦ Bool) 3 false v3 ∈ t.support := (hsupp_ins 3 s _).mpr ⟨v3, hv3, rfl⟩
            have h0_eq : ∀ u ∈ t.support, Fin.removeNth 0 u = Fin.removeNth 0 (Fin.insertNth (α := fun _ ↦ Bool) 3 false v3) →
                u = Fin.insertNth (α := fun _ ↦ Bool) 3 false v3 := fun u hu heq ↦ by
              have hu0 := ht0 u hu; have hv0 := ht0 _ h1'
              funext k; by_cases hkm : k = 0
              · subst hkm; rw [hu0, hv0]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkm; exact congrFun heq j
            dsimp only [s']
            rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single (Fin.insertNth (α := fun _ ↦ Bool) 3 false v3)]
            · simp; exact Finsupp.mem_support_iff.mp h1'
            · intro u hu hne; exact Finsupp.single_eq_of_ne (fun heq ↦ hne (h0_eq u hu heq.symm))
            · intro hnot; exact absurd h1' hnot
        have h := hcoeff_at t
        rw [if_neg ht1, if_pos ht0, if_neg ht4, if_pos ht3, hrem_ins] at h
        change g₀ * (0 - Dr.coeff s') + g₃ * (0 - Dr.coeff s) = 0 at h
        rw [hs'_03] at h; simp only [sub_self, mul_zero, zero_add, zero_sub, mul_neg, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hg3
      · push Not at h1
        have ht1 : ∀ u ∈ t.support, u 1 = false := by
          intro u hu; obtain ⟨v, hv, rfl⟩ := (hsupp_ins 3 s u).mp hu
          have hv1 : v 1 = false := by cases h' : v 1; rfl; exact absurd h' (h1 v hv)
          exact hi3_1f v hv1
        have hrem01 : t.mapDomain (Fin.removeNth 1) = t.mapDomain (Fin.removeNth 0) := by
          rw [Finsupp.mapDomain, Finsupp.mapDomain]
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          dsimp only; rw [hr01_eq u (ht0 u hu) (ht1 u hu)]
        have h := hcoeff_at t
        rw [if_pos ht1, if_pos ht0, if_neg ht4, if_pos ht3, hrem_ins, hrem01, sub_self, mul_zero,
          zero_add, zero_sub, mul_neg, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hg3
  intro v hv
  rw [MvPolynomial.degreeOf_eq_sup]
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
  by_contra hpos
  have hv_mem : v ∈ s.support := Finsupp.mem_support_iff.mpr (by omega)
  rcases hv with hb0 | hb3
  · exact mem_support_iff.mp hs (hkill_0 s ⟨v, hv_mem, hb0⟩)
  · exact mem_support_iff.mp hs (hkill_3 s ⟨v, hv_mem, hb3⟩)

/-- From `Dr` independent of `{v : v 0 = true ∨ v 3 = true}` plus `midProf` translation invariance,
`Dr = C α * (X (singV 1) - X (singV 2)) ^ r` with `α ≠ 0`! -/
private theorem dr_eq_sub_pow_of_kill_03 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    (hkill03 : ∀ v : Vertex 4, (v 0 = true ∨ v 3 = true) →
      (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).degreeOf v = 0) :
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1
    ∃ α : K, α ≠ 0 ∧
      homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) =
        C α * (X (singV 1) - X (singV 2)) ^ r := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set r := globalMinOrderBT hCQ
  set m := midTriple x
  set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
  have hDr_bot : Dr.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans
      ((degreeOf_shiftPolyBT_le_T _ _ bot4V).trans_eq (botTopDisc_deg_bot_top hMA).1))
  -- Only `{singV 1, singV 2, w2V 2}` can appear in `Dr`!
  have hsupp3 (v : Vertex 4) (h1 : v ≠ singV 1) (h2 : v ≠ singV 2) (hw : v ≠ w2V 2) :
      Dr.degreeOf v = 0 := by
    have hcases : v = bot4V ∨ v = singV 1 ∨ v = singV 2 ∨ v = w2V 2 ∨ v 0 = true ∨ v 3 = true := by
      revert v; decide
    rcases hcases with rfl | rfl | rfl | rfl | hb | hb
    · exact hDr_bot
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact absurd rfl hw
    · exact hkill03 v (Or.inl hb)
    · exact hkill03 v (Or.inr hb)
  -- `midProf` translation invariance of `Dr` along weight-1 (`singV 1 + singV 2`) and weight-2 (`w2V 2`)!
  have hDr_trans (δ : Fin 3 → K) (w : Vertex 4 → K) : eval (w + midProf δ) Dr = eval w Dr := by
    -- `shiftPolyBT (midProf m + midProf δ) (botTopDisc Q)` has vanishing parts `< r`, so its `r`-th part equals `Dr`!
    -- Even simpler: `t ↦ eval (t • w + midProf δ) (shiftPolyBT (midProf m) ...)`!
    -- For ANY `t : K`, `eval (t • (w + midProf δ)) (shiftPolyBT (midProf m) D)` vs `eval (t • w) (shiftPolyBT (midProf (m + t • δ)) D)`:
    have h1 : ∀ (m' : Fin 3 → K) (w' : Vertex 4 → K),
        eval w' (homogPartBT r (shiftPolyBT (midProf m') (botTopDisc Q))) =
          eval w' (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))) → True := fun _ _ _ ↦ trivial
    -- Direct polynomial identity: `shiftPolyBT (midProf δ) Dr = Dr`!
    -- Prove via `eval (w + midProf (t • δ)) (homogPartBT r ...)`?
    -- Wait: for fixed `w, δ`, consider `f(s, t) := eval (s • w + t • midProf δ) (shiftPolyBT (midProf m) (botTopDisc Q))`.
    -- Since `midProf m + t • midProf δ = midProf (m + t • δ)` and `homogPartBT k (shiftPolyBT (midProf (m + t • δ)) D) = 0`
    -- for all `k < r`, `s ↦ f(s, t)` vanishes to order `r` at `s = 0` for EVERY `t : K`!
    -- Therefore in the 2-variable polynomial `F(S, T) = f(S, T)`, EVERY term `S^a T^b` with `a < r` vanishes!
    -- Taking the total-degree-`r` homogeneous part `eval (S • w + T • midProf δ) Dr`:
    -- its terms `S^a T^{r-a}` with `a < r` MUST ALL VANISH — leaving ONLY `S^r * eval w Dr`!
    -- Setting `S = 1, T = 1` gives `eval (w + midProf δ) Dr = eval w Dr`!
    set P := shiftPolyBT (midProf m) (botTopDisc Q)
    let Q2 : MvPolynomial (Fin 2) K :=
      aeval (fun v : Vertex 4 ↦ C (w v) * X 0 + C (midProf δ v) * X 1) P
    have hQ2_eval (s t : K) : eval ![s, t] Q2 = eval (s • w + t • midProf δ) P := by
      dsimp only [Q2]
      rw [eval_aeval_T]
      refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
      simp; ring
    have hvan_s (t : K) : ∀ a < r,
        (aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (t * midProf δ v)) P).coeff a = 0 := by
      intro a ha
      set m' : Fin 3 → K := m + t • δ
      have hm_eq : midProf m + t • midProf δ = midProf m' := by
        funext v
        have hle := Cube.CountingCompletion.weight_le v
        have hwf := weightFin5_eq_T v
        rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
            Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with hw | hw | hw | hw | hw <;>
          simp [midProf, m', hwf, hw]
      have hsh_eq : aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (t * midProf δ v)) P =
          aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X) (shiftPolyBT (midProf m') (botTopDisc Q)) := by
        refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun s _ ↦ ?_)
        change Polynomial.eval s _ = Polynomial.eval s _
        rw [eval_poly_aeval_T, eval_poly_aeval_T]
        have hL_f : (fun v : Vertex 4 ↦ Polynomial.eval s (Polynomial.C (w v) * Polynomial.X + Polynomial.C (t * midProf δ v))) =
            s • w + t • midProf δ := funext fun v ↦ by simp; ring
        have hR_f : (fun v : Vertex 4 ↦ Polynomial.eval s (Polynomial.C (w v) * Polynomial.X)) =
            s • w := funext fun v ↦ by simp; ring
        rw [hL_f, hR_f]
        simp only [P, shiftPolyBT_eq_aeval_T, eval_aeval_T]
        have hf1 : (fun v ↦ eval (s • w + t • midProf δ) (X v + C (midProf m v))) = s • w + midProf m' := by
          funext v; simp [← hm_eq]; ring
        have hf2 : (fun v ↦ eval (s • w) (X v + C (midProf m' v))) = s • w + midProf m' := by
          funext v; simp
        rw [hf1, hf2]
      rw [hsh_eq, coeff_aeval_C_mul_X_T, homogPartBT_lt_globalMinOrderBT_eq_zero hCQ ha m', map_zero]
    -- Therefore EVERY monomial `X 0 ^ a * X 1 ^ b` in `Q2` with `a < r` has coefficient `0`!
    have hQ2_coeff_zero (a b : ℕ) (ha : a < r) : Q2.coeff (Finsupp.single 0 a + Finsupp.single 1 b) = 0 := by
      -- Specialize `X 1 ↦ C t` in `Q2`: its `X 0 ^ a` coeff is `∑_b Q2.coeff(a,b) * t^b = 0` for all `t`!
      let polyT : Polynomial K :=
        ∑ s ∈ Q2.support.filter (fun s ↦ s 0 = a), Polynomial.C (Q2.coeff s) * Polynomial.X ^ s 1
      have hpolyT_ev (t : K) : Polynomial.eval t polyT = 0 := by
        have h1 : (aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X + Polynomial.C (t * midProf δ v)) P) =
            aeval ![Polynomial.X, Polynomial.C t] Q2 := by
          dsimp only [Q2]; rw [aeval_aeval_poly_T]
          refine congrArg (fun f ↦ aeval f P) (_root_.funext fun v ↦ ?_)
          simp only [map_add, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; ring
        have h2 := hvan_s t a ha
        rw [h1] at h2
        have hcoeff_ev : (aeval ![Polynomial.X, Polynomial.C t] Q2).coeff a = Polynomial.eval t polyT := by
          dsimp only [polyT]; simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          conv_lhs => rw [Q2.as_sum]
          rw [map_sum, Polynomial.finsetSum_coeff, ← Finset.sum_filter_add_sum_filter_not Q2.support (fun s ↦ s 0 = a)]
          have hzero_not : ∑ s ∈ Q2.support.filter (fun s ↦ ¬ s 0 = a),
              (aeval ![Polynomial.X, Polynomial.C t] (monomial s (Q2.coeff s))).coeff a = 0 := by
            refine Finset.sum_eq_zero fun s hs ↦ ?_
            have hne : s 0 ≠ a := (Finset.mem_filter.mp hs).2
            rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
            have hpr : ∏ i ∈ s.support, (![Polynomial.X, Polynomial.C t] i) ^ s i =
                Polynomial.X ^ s 0 * Polynomial.C (t ^ s 1) := by
              rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hnot ↦ by
                rw [Finsupp.notMem_support_iff.mp hnot, pow_zero])]
              rw [Fin.prod_univ_two]; simp [map_pow]
            rw [hpr, mul_comm (Polynomial.X ^ s 0), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
            simp [Ne.symm hne]
          rw [hzero_not, add_zero]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have heq : s 0 = a := (Finset.mem_filter.mp hs).2
          rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
          have hpr : ∏ i ∈ s.support, (![Polynomial.X, Polynomial.C t] i) ^ s i =
              Polynomial.X ^ s 0 * Polynomial.C (t ^ s 1) := by
            rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hnot ↦ by
              rw [Finsupp.notMem_support_iff.mp hnot, pow_zero])]
            rw [Fin.prod_univ_two]; simp [map_pow]
          rw [hpr, mul_comm (Polynomial.X ^ s 0), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, if_pos heq.symm]
        rw [← hcoeff_ev]; exact h2
      have hpolyT_0 : polyT = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun t _ ↦ hpolyT_ev t)
      have hc_b := congrArg (fun f : Polynomial K ↦ f.coeff b) hpolyT_0
      rw [Polynomial.coeff_zero] at hc_b
      dsimp only [polyT] at hc_b
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc_b
      by_cases hmem : Finsupp.single 0 a + Finsupp.single 1 b ∈ Q2.support.filter (fun s ↦ s 0 = a)
      · rw [Finset.sum_eq_single (Finsupp.single 0 a + Finsupp.single 1 b)] at hc_b
        · simp [Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at hc_b; exact hc_b
        · intro s hs hne
          have hs0 : s 0 = a := (Finset.mem_filter.mp hs).2
          have hs1 : s 1 ≠ b := fun h1 ↦ hne (by
            ext i; fin_cases i
            · simp [hs0]
            · simp [h1])
          simp [Ne.symm hs1]
        · intro hnot; exact absurd hmem hnot
      · exact notMem_support_iff.mp fun h ↦ hmem (Finset.mem_filter.mpr ⟨h, by
          simp [Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]⟩)
    -- Now compare the `s^r` coefficient of `Q2(s, s)` (`= eval (w + midProf δ) Dr`) with `Q2.coeff (r, 0)` (`= eval w Dr`)!
    have hdiag_coeff :
        (aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)) Q2).coeff r =
          Q2.coeff (Finsupp.single 0 r) := by
      conv_lhs => rw [Q2.as_sum]
      rw [map_sum, Polynomial.finsetSum_coeff]
      have hterm (s : Fin 2 →₀ ℕ) (hs : s ∈ Q2.support) :
          (aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)) (monomial s (Q2.coeff s))).coeff r =
            if s = Finsupp.single 0 r then Q2.coeff (Finsupp.single 0 r) else 0 := by
        rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
        have hpr : ∏ i ∈ s.support, (Polynomial.X : Polynomial K) ^ s i = Polynomial.X ^ (s 0 + s 1) := by
          rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hnot ↦ by
            rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]), Fin.prod_univ_two, ← pow_add]
        rw [hpr, Polynomial.coeff_C_mul_X_pow]
        by_cases hsr : s = Finsupp.single 0 r
        · subst hsr; simp
        · rw [if_neg hsr]
          by_cases hsum : s 0 + s 1 = r
          · rw [if_pos hsum.symm]
            have hlt : s 0 < r := by
              by_contra hge
              have h0 : s 0 = r := by omega
              have h1 : s 1 = 0 := by omega
              exact hsr (by ext i; fin_cases i <;> simp [h0, h1])
            have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
              ext i; fin_cases i <;> simp
            rw [hs_eq]; exact hQ2_coeff_zero (s 0) (s 1) hlt
          · rw [if_neg (Ne.symm hsum)]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : Finsupp.single 0 r ∈ Q2.support
      · rw [Finset.sum_eq_single (Finsupp.single 0 r)]
        · simp
        · intro s _ hne; simp [hne]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero (fun s hs ↦ if_neg (fun (h : s = Finsupp.single 0 r) ↦ hmem (h ▸ hs))),
          notMem_support_iff.mp hmem]
    have hdiag_eval (y : Vertex 4 → K) :
        (aeval (fun v : Vertex 4 ↦ Polynomial.C (y v) * Polynomial.X) P).coeff r = eval y Dr :=
      coeff_aeval_C_mul_X_T y r P
    have hLHS : aeval (fun _ : Fin 2 ↦ (Polynomial.X : Polynomial K)) Q2 =
        aeval (fun v : Vertex 4 ↦ Polynomial.C ((w + midProf δ) v) * Polynomial.X) P := by
      dsimp only [Q2]; rw [aeval_aeval_poly_T]
      refine congrArg (fun f ↦ aeval f P) (funext fun v ↦ ?_)
      simp [Polynomial.algebraMap_eq, add_mul]
    have hRHS : Q2.coeff (Finsupp.single 0 r) = eval w Dr := by
      rw [← hdiag_eval w]
      have h1 : aeval ![Polynomial.X, (0 : Polynomial K)] Q2 =
          aeval (fun v : Vertex 4 ↦ Polynomial.C (w v) * Polynomial.X) P := by
        dsimp only [Q2]; rw [aeval_aeval_poly_T]
        refine congrArg (fun f ↦ aeval f P) (_root_.funext fun v ↦ ?_)
        simp only [map_add, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, add_zero]
      rw [← h1]
      conv_rhs => rw [Q2.as_sum]
      rw [map_sum, Polynomial.finsetSum_coeff]
      have hterm (s : Fin 2 →₀ ℕ) :
          (aeval ![Polynomial.X, (0 : Polynomial K)] (monomial s (Q2.coeff s))).coeff r =
            if s = Finsupp.single 0 r then Q2.coeff (Finsupp.single 0 r) else 0 := by
        rw [aeval_monomial, Finsupp.prod, Polynomial.algebraMap_eq]
        have hpr : ∏ i ∈ s.support, (![Polynomial.X, (0 : Polynomial K)] i) ^ s i =
            Polynomial.X ^ s 0 * (0 : Polynomial K) ^ s 1 := by
          rw [Finset.prod_subset (Finset.subset_univ s.support) (fun i _ hnot ↦ by
            rw [Finsupp.notMem_support_iff.mp hnot, pow_zero]), Fin.prod_univ_two]; simp
        rw [hpr]
        by_cases h1' : s 1 = 0
        · rw [h1', pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
          by_cases h0' : s 0 = r
          · have hs_eq : s = Finsupp.single 0 r := by ext i; fin_cases i <;> simp [h0', h1']
            subst hs_eq; simp
          · have hs_ne : s ≠ Finsupp.single 0 r := fun h ↦ h0' (by rw [h]; simp)
            simp [Ne.symm h0', hs_ne]
        · rw [zero_pow h1', mul_zero, mul_zero, Polynomial.coeff_zero]
          have hs_ne : s ≠ Finsupp.single 0 r := fun h ↦ h1' (by rw [h]; simp)
          simp [hs_ne]
      simp_rw [hterm]
      by_cases hmem : Finsupp.single 0 r ∈ Q2.support
      · rw [Finset.sum_eq_single (Finsupp.single 0 r)]
        · simp
        · intro s _ hne; simp [hne]
        · intro h; exact absurd hmem h
      · rw [Finset.sum_eq_zero (fun s hs ↦ if_neg (fun (h : s = Finsupp.single 0 r) ↦ hmem (h ▸ hs))),
          notMem_support_iff.mp hmem]
    rw [← hdiag_eval (w + midProf δ), ← hLHS, hdiag_coeff, hRHS]
  -- Now kill `w2V 2` (by shifting `δ = ![0, -w (w2V 2), 0]`) and reduce to `(X (singV 1) - X (singV 2)) ^ r`!
  have hDr_eval (w : Vertex 4 → K) :
      eval w Dr = eval ((w (singV 1) - w (singV 2)) • (Pi.single (singV 1) (1 : K) : Vertex 4 → K)) Dr := by
    have h1 := hDr_trans ![-w (singV 2), -w (w2V 2), 0] w
    rw [← h1]
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hne : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
    have hv_in : v = singV 1 ∨ v = singV 2 ∨ v = w2V 2 := by
      by_contra hall; push Not at hall
      have h0 := (monomial_le_degreeOf v hs).trans_eq (hsupp3 v hall.1 hall.2.1 hall.2.2)
      omega
    rcases hv_in with rfl | rfl | rfl
    · congr 1; simp [midProf, show weightFin5 (singV 1) = 1 by decide, sub_eq_add_neg]
    · congr 1; simp [midProf, show weightFin5 (singV 2) = 1 by decide,
        Pi.single_eq_of_ne (show singV 2 ≠ singV 1 by decide)]
    · congr 1; simp [midProf, show weightFin5 (w2V 2) = 2 by decide,
        Pi.single_eq_of_ne (show w2V 2 ≠ singV 1 by decide)]
  set α : K := eval (Pi.single (singV 1) (1 : K)) Dr
  have hDr_eq : Dr = C α * (X (singV 1) - X (singV 2)) ^ r := MvPolynomial.funext fun w ↦ by
    rw [hDr_eval w, eval_smul_of_isHomogeneous_T hDr_hom]
    simp [α, mul_comm]
  have hα_ne : α ≠ 0 := fun h0 ↦ hDr_ne (by rw [hDr_eq, h0, map_zero, zero_mul])
  exact ⟨α, hα_ne, hDr_eq⟩

set_option maxHeartbeats 600000 in
/-- **15-Line Vanishing of `[singV p ^ r] D_r` when `c p = 0` (Self-Contained, Zero `N1Close` Import!):**
along the ray `t • Pi.single (singV p) 1`, subtracting `eval_poleW0_pderiv_eq_zero_of_sing` from
`c p = 0` yields `b₁ + φ a₁ = 0` and `d₁ + φ g₁ = 0`, so `botTopDisc Q` vanishes identically along
that ray! -/
private theorem coeff_single_singV_eq_zero_of_singT [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (p : Fin 4) (hcp : eval (splitProfX Q x) (pderiv (singV p) Q) = 0) :
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1
    (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).coeff
      (Finsupp.single (singV p) r) = 0 := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set r := globalMinOrderBT hCQ
  set m := midTriple x
  set φ := x4Val Q x
  have hpole : eval (poleW0 Q x) (pderiv (singV p) Q) = 0 :=
    eval_poleW0_pderiv_eq_zero_of_sing h.hQ h.hΔ h.hW0 h.hW0R h.hSing hαx (singV p)
  -- Decompose `Q` in `(bot4V, top4V)`: `C11, C10, C01, C00` depend ONLY on middle vertices!
  let C11 := botTopC11 Q; let C10 := botTopC10 Q; let C01 := botTopC01 Q; let C00 := botTopC00 Q
  have hQ_dec : Q = C00 + X bot4V * C10 + X top4V * C01 + X bot4V * X top4V * C11 := by
    have h1 := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
    have h2 := eq_killVarBT_add_X_mul_pderiv (v := bot4V) ((degreeOf_killVarBT_le top4V bot4V Q).trans (hMA bot4V))
    have h3 := eq_killVarBT_add_X_mul_pderiv (v := bot4V) ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V))
    dsimp only [C00, C01, C10, C11, botTopC00, botTopC01, botTopC10, botTopC11]
    rw [h2, h3] at h1; linear_combination h1
  have hpd_Q : pderiv (singV p) Q =
      pderiv (singV p) C00 + X bot4V * pderiv (singV p) C10 +
        X top4V * pderiv (singV p) C01 + X bot4V * X top4V * pderiv (singV p) C11 := by
    have hnb : bot4V ≠ singV p := (by decide : ∀ q : Fin 4, bot4V ≠ singV q) p
    have hnt : top4V ≠ singV p := (by decide : ∀ q : Fin 4, top4V ≠ singV q) p
    conv_lhs => rw [hQ_dec]
    simp [map_add, pderiv_mul, pderiv_X, hnb, hnb.symm, hnt, hnt.symm]
  -- Evaluate `pderiv (singV p) C_{ij}` at `midProf m` (since `C_{ij}` do not depend on `bot4V, top4V`!):
  have hdeg11 := botTopC11_deg_bot_top hMA
  have hdeg10 := botTopC10_deg_bot_top hMA
  have hdeg01 := botTopC01_deg_bot_top hMA
  have hdeg00 := botTopC00_deg_bot_top Q
  have hev_mid (F : MvPolynomial (Vertex 4) K) (hb : F.degreeOf bot4V = 0) (ht : F.degreeOf top4V = 0)
      (y : Vertex 4 → K) (hmid_y : ∀ v, v ≠ bot4V → v ≠ top4V → y v = midProf m v) :
      eval y F = eval (midProf m) F := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hvb : v = bot4V
    · subst hvb; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hs).trans_eq hb), pow_zero, pow_zero]
    · by_cases hvt : v = top4V
      · subst hvt; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq ht), pow_zero, pow_zero]
      · rw [hmid_y v hvb hvt]
  have hsp_mid (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) : splitProfX Q x v = midProf m v := by
    unfold splitProfX layerProfileLower splitTuple midProf
    have hle := Cube.CountingCompletion.weight_le v
    have hwf := weightFin5_eq_T v
    have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hvb (eq_bot4V_of_weight_zero_T v h0)
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvt (eq_top4V_of_weight_four_T v h4)
    rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with hw | hw | hw <;>
      simp [hwf, hw, m, midTriple]
  have hpw_mid (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) : poleW0 Q x v = midProf m v := by
    unfold poleW0 splitProfX layerProfileLower splitTuple midProf
    have hle := Cube.CountingCompletion.weight_le v
    have hwf := weightFin5_eq_T v
    have hne0 : Cube.weight v ≠ 0 := fun h0 ↦ hvb (eq_bot4V_of_weight_zero_T v h0)
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hvt (eq_top4V_of_weight_four_T v h4)
    rcases (show Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 by omega) with hw | hw | hw <;>
      simp [hwf, hw, m, midTriple, xShift0]
  have hsp_bot : splitProfX Q x bot4V = x 0 := by
    simp [splitProfX, layerProfileLower, splitTuple, show Cube.weight bot4V = 0 by decide]
  have hsp_top : splitProfX Q x top4V = φ := by
    simp [splitProfX, layerProfileLower, splitTuple, φ, show Cube.weight top4V = 4 by decide]
  have hpw_bot : poleW0 Q x bot4V = -eval m (allDegGamma Q) / eval m (allDegAlpha Q) := by
    simp [poleW0, splitProfX, layerProfileLower, splitTuple, xShift0, m, show Cube.weight bot4V = 0 by decide]; ring
  have hpw_top : poleW0 Q x top4V = φ := by
    simp [poleW0, splitProfX, layerProfileLower, splitTuple, φ, x4Val, midTriple_xShift0,
      show Cube.weight top4V = 4 by decide]
  set α := eval (midProf m) C11; set β := eval (midProf m) C10
  set γ := eval (midProf m) C01; set δ := eval (midProf m) C00
  set a₁ := eval (midProf m) (pderiv (singV p) C11); set b₁ := eval (midProf m) (pderiv (singV p) C10)
  set g₁ := eval (midProf m) (pderiv (singV p) C01); set d₁ := eval (midProf m) (pderiv (singV p) C00)
  have hpd_deg (F : MvPolynomial (Vertex 4) K) (hb : F.degreeOf bot4V = 0) (ht : F.degreeOf top4V = 0) :
      (pderiv (singV p) F).degreeOf bot4V = 0 ∧ (pderiv (singV p) F).degreeOf top4V = 0 :=
    ⟨Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ bot4V F).trans_eq hb),
     Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ top4V F).trans_eq ht)⟩
  have heq_sp : d₁ + x 0 * b₁ + φ * g₁ + x 0 * φ * a₁ = 0 := by
    have h1 := hcp; rw [hpd_Q] at h1
    simp only [map_add, map_mul, eval_X, hsp_bot, hsp_top] at h1
    rw [hev_mid _ (hpd_deg C00 hdeg00.1 hdeg00.2).1 (hpd_deg C00 hdeg00.1 hdeg00.2).2 _ hsp_mid,
      hev_mid _ (hpd_deg C10 hdeg10.1 hdeg10.2).1 (hpd_deg C10 hdeg10.1 hdeg10.2).2 _ hsp_mid,
      hev_mid _ (hpd_deg C01 hdeg01.1 hdeg01.2).1 (hpd_deg C01 hdeg01.1 hdeg01.2).2 _ hsp_mid,
      hev_mid _ (hpd_deg C11 hdeg11.1 hdeg11.2).1 (hpd_deg C11 hdeg11.1 hdeg11.2).2 _ hsp_mid] at h1
    exact h1
  have heq_pw : d₁ + (-eval m (allDegGamma Q) / eval m (allDegAlpha Q)) * b₁ + φ * g₁ +
      (-eval m (allDegGamma Q) / eval m (allDegAlpha Q)) * φ * a₁ = 0 := by
    have h1 := hpole; rw [hpd_Q] at h1
    simp only [map_add, map_mul, eval_X, hpw_bot, hpw_top] at h1
    rw [hev_mid _ (hpd_deg C00 hdeg00.1 hdeg00.2).1 (hpd_deg C00 hdeg00.1 hdeg00.2).2 _ hpw_mid,
      hev_mid _ (hpd_deg C10 hdeg10.1 hdeg10.2).1 (hpd_deg C10 hdeg10.1 hdeg10.2).2 _ hpw_mid,
      hev_mid _ (hpd_deg C01 hdeg01.1 hdeg01.2).1 (hpd_deg C01 hdeg01.1 hdeg01.2).2 _ hpw_mid,
      hev_mid _ (hpd_deg C11 hdeg11.1 hdeg11.2).1 (hpd_deg C11 hdeg11.1 hdeg11.2).2 _ hpw_mid] at h1
    exact h1
  have hdx_ne : x 0 - (-eval m (allDegGamma Q) / eval m (allDegAlpha Q)) ≠ 0 := by
    have hA_ev : eval x (allDegA Q) = eval m (allDegAlpha Q) * x 0 + eval m (allDegGamma Q) := by
      have hs : (x ∘ Fin.succ) = m := _root_.funext fun i ↦ by fin_cases i <;> rfl
      simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
    intro h0; apply hAx; rw [hA_ev]
    have h1 : eval m (allDegAlpha Q) * (x 0 - (-eval m (allDegGamma Q) / eval m (allDegAlpha Q))) = 0 := by
      rw [h0, mul_zero]
    field_simp [hαx] at h1; linear_combination h1
  have hb1_eq : b₁ + φ * a₁ = 0 :=
    (mul_eq_zero.mp (show (x 0 - (-eval m (allDegGamma Q) / eval m (allDegAlpha Q))) * (b₁ + φ * a₁) = 0 by
      linear_combination heq_sp - heq_pw)).resolve_left hdx_ne
  have hd1_eq : d₁ + φ * g₁ = 0 := by linear_combination heq_sp - x 0 * hb1_eq
  -- Compute `(α, β, γ, δ) = (allDegAlpha, allDegBeta, allDegGamma, allDegDelta)` at `m` directly!
  have hY_eq (m₀ : K) : topProfile m₀ (m 0) (m 1) (fun _ ↦ m 2) 0 = update (midProf m) bot4V m₀ := by
    funext w
    by_cases hwb : w = bot4V
    · subst hwb; simp [topProfile, show Cube.weight (bot4V : Vertex 4) = 0 by decide]
    · rw [update_of_ne hwb]; unfold topProfile midProf
      have h0 : Cube.weight w ≠ 0 := fun h0 ↦ hwb (eq_bot4V_of_weight_zero_T w h0)
      have hle := Cube.CountingCompletion.weight_le w
      have hwf := weightFin5_eq_T w
      rcases (show Cube.weight w = 1 ∨ Cube.weight w = 2 ∨ Cube.weight w = 3 ∨
          Cube.weight w = 4 by omega) with hc | hc | hc | hc <;>
        simp [hwf, hc]
  have hA_m0 (m₀ : K) : eval (update (midProf m) bot4V m₀) (pderiv top4V Q) =
      eval m (allDegAlpha Q) * m₀ + eval m (allDegGamma Q) := by
    rw [← hY_eq, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA m₀ (m 0) (m 1) (m 2)).1]
    have hs' : ((![m₀, m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := _root_.funext fun i ↦ by fin_cases i <;> rfl
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs']; rfl
  have hB_m0 (m₀ : K) : eval (update (midProf m) bot4V m₀) (killVarBT top4V Q) =
      eval m (allDegBeta Q) * m₀ + eval m (allDegDelta Q) := by
    have htop0 : update (topProfile m₀ (m 0) (m 1) (fun _ ↦ m 2) 0) top4V 0 =
        topProfile m₀ (m 0) (m 1) (fun _ ↦ m 2) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, show Cube.weight (top4V : Vertex 4) = 4 by decide]
      · rw [update_of_ne hv]
    rw [← hY_eq, eval_killVarBT, htop0, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA m₀ (m 0) (m 1) (m 2)).2]
    have hs' : ((![m₀, m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := _root_.funext fun i ↦ by fin_cases i <;> rfl
    simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs']; rfl
  have hA_dec (m₀ : K) : eval (update (midProf m) bot4V m₀) (pderiv top4V Q) = γ + m₀ * α := by
    have hdec := eq_killVarBT_add_X_mul_pderiv (v := bot4V) ((pderiv_degreeOf_le_bt top4V bot4V Q).trans (hMA bot4V))
    conv_lhs => rw [hdec]
    simp only [map_add, map_mul, eval_X, update_self]
    rw [hev_mid (killVarBT bot4V (pderiv top4V Q)) hdeg01.1 hdeg01.2 _ (fun v hvb _ ↦ update_of_ne hvb _ _),
      hev_mid (pderiv bot4V (pderiv top4V Q)) hdeg11.1 hdeg11.2 _ (fun v hvb _ ↦ update_of_ne hvb _ _)]
    dsimp only [γ, α, C01, C11, botTopC01, botTopC11]
  have hB_dec (m₀ : K) : eval (update (midProf m) bot4V m₀) (killVarBT top4V Q) = δ + m₀ * β := by
    have hdec := eq_killVarBT_add_X_mul_pderiv (v := bot4V) ((degreeOf_killVarBT_le top4V bot4V Q).trans (hMA bot4V))
    conv_lhs => rw [hdec]
    simp only [map_add, map_mul, eval_X, update_self]
    rw [hev_mid (killVarBT bot4V (killVarBT top4V Q)) hdeg00.1 hdeg00.2 _ (fun v hvb _ ↦ update_of_ne hvb _ _),
      hev_mid (pderiv bot4V (killVarBT top4V Q)) hdeg10.1 hdeg10.2 _ (fun v hvb _ ↦ update_of_ne hvb _ _)]
    dsimp only [δ, β, C00, C10, botTopC00, botTopC10]
  have hγ_eq : γ = eval m (allDegGamma Q) := by
    have h0 := (hA_dec 0).symm.trans (hA_m0 0); linear_combination h0
  have hα_eq : α = eval m (allDegAlpha Q) := by
    have h1 := (hA_dec 1).symm.trans (hA_m0 1); linear_combination h1 - hγ_eq
  have hδ_eq : δ = eval m (allDegDelta Q) := by
    have h0 := (hB_dec 0).symm.trans (hB_m0 0); linear_combination h0
  have hβ_eq : β = eval m (allDegBeta Q) := by
    have h1 := (hB_dec 1).symm.trans (hB_m0 1); linear_combination h1 - hδ_eq
  have hβ_φ : β + φ * α = 0 := by
    rw [hβ_eq, hα_eq]
    change eval m (allDegBeta Q) + (-(eval m (allDegBeta Q)) / eval m (allDegAlpha Q)) * eval m (allDegAlpha Q) = 0
    field_simp [hαx]; ring
  have hδ_φ : δ + φ * γ = 0 := by
    have hd : eval m (allDegDisc Q) = 0 := by rw [h.hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    rw [← hα_eq, ← hβ_eq, ← hγ_eq, ← hδ_eq] at hd
    have h1 : α * (δ + φ * γ) = 0 := by linear_combination hd + γ * hβ_φ
    exact (mul_eq_zero.mp h1).resolve_left (hα_eq.symm ▸ hαx)
  -- Therefore `eval (midProf m + t • Pi.single (singV p) 1) (botTopDisc Q) = 0` for EVERY `t : K`!
  have hray_zero (t : K) : eval (t • (Pi.single (singV p) (1 : K) : Vertex 4 → K))
      (shiftPolyBT (midProf m) (botTopDisc Q)) = 0 := by
    have hshift (F : MvPolynomial (Vertex 4) K) (hF1 : F.degreeOf (singV p) ≤ 1) :
        eval (t • (Pi.single (singV p) (1 : K) : Vertex 4 → K)) (shiftPolyBT (midProf m) F) =
          eval (midProf m) F + t * eval (midProf m) (pderiv (singV p) F) := by
      rw [shiftPolyBT_eq_aeval_T, eval_aeval_T]
      have hupd : (fun v ↦ eval (t • (Pi.single (singV p) (1 : K) : Vertex 4 → K)) (X v + C (midProf m v))) =
          update (midProf m) (singV p) (midProf m (singV p) + t) := by
        funext v; by_cases hv : v = singV p
        · subst hv; simp [Pi.smul_apply, Pi.single_eq_same, update_self]; ring
        · simp [Pi.smul_apply, Pi.single_eq_of_ne hv, update_of_ne hv]
      rw [hupd]
      conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (v := singV p) hF1]
      conv_rhs => arg 1; rw [eq_killVarBT_add_X_mul_pderiv (v := singV p) hF1]
      have hk_eq (G : MvPolynomial (Vertex 4) K) (hG0 : G.degreeOf (singV p) = 0) :
          eval (update (midProf m) (singV p) (midProf m (singV p) + t)) G = eval (midProf m) G := by
        rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
        refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v = singV p
        · subst hv; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (singV p) hs).trans_eq hG0), pow_zero, pow_zero]
        · simp [hv]
      simp only [map_add, map_mul, eval_X, update_self]
      rw [hk_eq (killVarBT (singV p) F) (degreeOf_killVarBT_self _ _),
        hk_eq (pderiv (singV p) F) (degreeOf_pderiv_self_eq_zero_bt hF1)]
      ring
    have hsh_D : shiftPolyBT (midProf m) (botTopDisc Q) =
        shiftPolyBT (midProf m) C11 * shiftPolyBT (midProf m) C00 -
          shiftPolyBT (midProf m) C10 * shiftPolyBT (midProf m) C01 := by
      unfold botTopDisc shiftPolyBT; simp [C11, C00, C10, C01]
    rw [hsh_D, map_sub, map_mul, map_mul,
      hshift C11 (by exact (pderiv_degreeOf_le_bt _ _ _).trans ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))),
      hshift C00 (by exact (degreeOf_killVarBT_le _ _ _).trans ((degreeOf_killVarBT_le _ _ _).trans (hMA _))),
      hshift C10 (by exact (pderiv_degreeOf_le_bt _ _ _).trans ((degreeOf_killVarBT_le _ _ _).trans (hMA _))),
      hshift C01 (by exact (degreeOf_killVarBT_le _ _ _).trans ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _)))]
    change (α + t * a₁) * (δ + t * d₁) - (β + t * b₁) * (γ + t * g₁) = 0
    linear_combination (α + t * a₁) * (hδ_φ + t * hd1_eq) - (γ + t * g₁) * (hβ_φ + t * hb1_eq)
  -- Extract coefficient of `t ^ r`:
  set qP : Polynomial K :=
    aeval (fun v : Vertex 4 ↦ Polynomial.C ((Pi.single (singV p) (1 : K) : Vertex 4 → K) v) * Polynomial.X)
      (shiftPolyBT (midProf m) (botTopDisc Q))
  have hqP_0 : qP = 0 := Polynomial.eq_zero_of_infinite_isRoot _ (Set.infinite_univ.mono fun t _ ↦ by
    rw [Set.mem_setOf_eq, Polynomial.IsRoot.def, eval_poly_aeval_T]
    have hf : (fun v : Vertex 4 ↦ Polynomial.eval t (Polynomial.C ((Pi.single (singV p) (1 : K) : Vertex 4 → K) v) * Polynomial.X)) =
        t • (Pi.single (singV p) (1 : K) : Vertex 4 → K) := _root_.funext fun v ↦ by simp; ring
    rw [hf, hray_zero t])
  have hcoeff_r : qP.coeff r =
      (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))).coeff (Finsupp.single (singV p) r) := by
    have h1 : qP.coeff r = eval (Pi.single (singV p) (1 : K))
        (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))) :=
      coeff_aeval_C_mul_X_T (Pi.single (singV p) (1 : K)) r (shiftPolyBT (midProf m) (botTopDisc Q))
    rw [h1, MvPolynomial.eval_eq]
    set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))
    have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
    have hterm (s : Vertex 4 →₀ ℕ) (hs : s ∈ Dr.support) :
        Dr.coeff s * (∏ v ∈ s.support, (Pi.single (singV p) (1 : K) : Vertex 4 → K) v ^ s v) =
          if s = Finsupp.single (singV p) r then Dr.coeff (Finsupp.single (singV p) r) else 0 := by
      by_cases hsr : s = Finsupp.single (singV p) r
      · subst hsr; rw [if_pos rfl]
        have hr0 : r ≠ 0 := by have := two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing; omega
        simp [Finsupp.support_single_ne_zero _ hr0]
      · rw [if_neg hsr]
        have hex : ∃ v ∈ s.support, v ≠ singV p := by
          by_contra hall; push Not at hall
          have hdeg : s.sum (fun _ e ↦ e) = r := isHomog_sum_eq_T hDr_hom (mem_support_iff.mp hs)
          have hsum : s.sum (fun _ e ↦ e) = s (singV p) := by
            rw [Finsupp.sum, Finset.sum_subset (Finset.subset_insert (singV p) s.support) (fun v hv hnot ↦ by
              have hv' : v = singV p := (Finset.mem_insert.mp hv).resolve_right hnot
              subst hv'; exact Finsupp.notMem_support_iff.mp hnot)]
            rw [Finset.sum_eq_single (singV p)]
            · intro v hv hne; exact absurd (hall v (by rcases Finset.mem_insert.mp hv with rfl | h'; exact absurd rfl hne; exact h')) hne
            · intro h'; exact absurd (Finset.mem_insert_self _ _) h'
          exact hsr (by
            ext v; by_cases hv : v = singV p
            · subst hv; rw [Finsupp.single_eq_same, ← hsum, hdeg]
            · rw [Finsupp.single_eq_of_ne hv]; by_contra hne
              exact hv (hall v (Finsupp.mem_support_iff.mpr hne)))
        obtain ⟨v, hv, hne⟩ := hex
        have hpr0 : ∏ u ∈ s.support, (Pi.single (singV p) (1 : K) : Vertex 4 → K) u ^ s u = 0 :=
          Finset.prod_eq_zero hv (by simp [Pi.single_eq_of_ne hne, zero_pow (Finsupp.mem_support_iff.mp hv)])
        rw [hpr0, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : Finsupp.single (singV p) r ∈ Dr.support
    · rw [Finset.sum_eq_single (Finsupp.single (singV p) r)]
      · simp
      · intro s _ hne; simp [hne]
      · intro h'; exact absurd hmem h'
    · rw [Finset.sum_eq_zero (fun s hs ↦ if_neg (fun (h' : s = Finsupp.single (singV p) r) ↦ hmem (h' ▸ hs))),
        notMem_support_iff.mp hmem]
  dsimp only
  rw [← hcoeff_r, hqP_0, Polynomial.coeff_zero]

set_option maxHeartbeats 1200000 in
/-- **Complete Survivor Branch 1 Reduction (`uB1` 14D Closure + `dr_kill_03_of_diff_eq` + `polePath`):**
For ANY `SingData Q` on Survivor Branch 1 with `c 1 ≠ 0 ∨ a 2 ≠ 0` and
`g 0 ≠ 0, g 3 ≠ 0, g 0 ≠ g 3, g 0 + g 3 ≠ 0, g 0^2 + g 0*g 3 + g 3^2 ≠ 0`:
- proves `g 0 * (Dr(1) - Dr(0)) + g 3 * (Dr(4) - Dr(3)) = 0` AND
  `Dr = C α * (X (singV 1) - X (singV 2))^r` (`α ≠ 0`);
- unconditionally kills **`c 1 = 0 ∧ a 2 ≠ 0`** AND **ALL `r ≥ 3`**;
- at **`r = 2, c 1 ≠ 0`**, pins `r = 2`, `Dr = C α * (X (singV 1) - X (singV 2))^2`, AND
  `poleCSing Q x 0 = poleCSing Q x 1 ∧ poleCSing Q x 3 = poleCSing Q x 4`! -/
theorem two03_branch1_r2_pin_and_poleC [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hc_def : ∀ p : Fin 4, c p = -eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q))
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hc0 : c 0 = 0) (hc3 : c 3 = 0) (hc12 : c 1 + c 2 = 0)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha3 : a 3 = 0) (ha4 : a 4 = 0) (ha5 : a 5 = 0)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0)
    (hg_ne : g 0 ≠ g 3) (hg_sum : g 0 + g 3 ≠ 0) (hg_cyc3 : g 0 ^ 2 + g 0 * g 3 + g 3 ^ 2 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ a 2 ≠ 0) :
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    c 1 ≠ 0 ∧ r = 2 ∧ (∃ α : K, α ≠ 0 ∧ Dr = C α * (X (singV 1) - X (singV 2)) ^ 2) ∧
      (∀ η : Vertex 5 → K, poleCSing Q x 0 η = poleCSing Q x 1 η ∧
        poleCSing Q x 3 η = poleCSing Q x 4 η) := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hCQ.consistent i l
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set r := globalMinOrderBT hCQ
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  have hSURJ := surj_S04_t hG hg0 hg3
  have h14D := branch1_14D_closure hG hc0 hc3 hc12 ha0 ha1 ha3 ha4 ha5 hg0 hg1 hg2 hg3 hg_ne hg_sum hg_cyc3 hnz
  let uB1f : Vertex 4 → K := embedV4 (uB1Vec (g 0) (g 3))
  have huB1_tau (η : Vertex 5 → K) :
      ∑ v : Vertex 4, uB1f v * tauUp Q b η 4 v = ∑ v : Vertex 4, uB1f v * tauUp Q b η 0 v := by
    have hsum_v4 (m : Fin 5) :
        ∑ v : Vertex 4, uB1f v * tauUp Q b η m v =
          ∑ col : Fin 26, (∑ s : Fin 15, uB1Vec (g 0) (g 3) s *
            tauMat (fun _ ↦ cagVec c a g) m s col) * restrictV5 η col := by
      have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
        by_cases hvt : v = top4V; · rw [hvt, show uB1f top4V = 0 from embedV4_top _, zero_mul]
        · exfalso; apply hv; obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
          exact Finset.mem_image_of_mem v4Low (Finset.mem_univ s))]
      rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ v4Low_injective h)]
      have hr (s : Fin 15) :
          uB1f (v4Low s) * tauUp Q b η m (v4Low s) =
            ∑ col : Fin 26, uB1Vec (g 0) (g 3) s * tauMat (fun _ ↦ cagVec c a g) m s col * restrictV5 η col := by
        have := congrFun (hG η m) s; dsimp only [restrictV4, uB1f] at this ⊢
        rw [embedV4_v4Low, this, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ ↦ by ring
      simp_rw [hr]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ by rw [Finset.sum_mul]
    rw [hsum_v4 4, hsum_v4 0]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [uB1Vec_pencil hc0 hc3 hc12 ha0 ha1 ha3 ha4 ha5 hg1 hg2 col]
  -- Extract `H = C ρ * linFormV uB1f * L` (or `L = C ρ * linFormV uB1f * H`) via `topAt c₀ Q` order induction!
  have hreg : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V Q) ≠ 0 := by
    intro m
    have hlow : lower4 b m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, show Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 by revert m; decide,
          topProfile, show Cube.weight top4V = 4 by decide]
      · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
        have hlt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) < 4 := by
          rw [← v5Init_tauW3Col]; exact wt_v5Init_lt4 _
        have hwt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) = Cube.weight (v4Low s) := by
          revert m s; decide
        simp only [lower4, ext0, b, layB, w3PerturbInit, dite_eq_left hlt, hwt]
        have hle := Cube.CountingCompletion.weight_le (v4Low s)
        have hne4 : Cube.weight (v4Low s) ≠ 4 := wt_v4Low_ne4_T s
        rcases (show Cube.weight (v4Low s) = 0 ∨ Cube.weight (v4Low s) = 1 ∨
            Cube.weight (v4Low s) = 2 ∨ Cube.weight (v4Low s) = 3 by omega) with hw | hw | hw | hw <;>
          simp [topProfile, hw]
    have hx' : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
    rw [hlow, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1, hx']
    exact hAx
  have hU_all : ∀ i : Fin 5, upLimB b (lowVal Q b) i = U := by
    have hlow_eq : lowVal Q b = fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3] := by
      funext m; unfold lowVal
      have hlow : lower4 b m = topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [lower4, ext0, show Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 by revert m; decide,
            topProfile, show Cube.weight top4V = 4 by decide]
        · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
          have hlt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) < 4 := by
            rw [← v5Init_tauW3Col]; exact wt_v5Init_lt4 _
          have hwt : Cube.weight (Fin.insertNth m false (v4Low s) : Vertex 5) = Cube.weight (v4Low s) := by
            revert m s; decide
          simp only [lower4, ext0, b, layB, w3PerturbInit, dite_eq_left hlt, hwt]
          have hle := Cube.CountingCompletion.weight_le (v4Low s)
          have hne4 : Cube.weight (v4Low s) ≠ 4 := wt_v4Low_ne4_T s
          rcases (show Cube.weight (v4Low s) = 0 ∨ Cube.weight (v4Low s) = 1 ∨
              Cube.weight (v4Low s) = 2 ∨ Cube.weight (v4Low s) = 3 by omega) with hw | hw | hw | hw <;>
            simp [topProfile, hw]
      rw [hlow, ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).1]
      have hupd : update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) top4V 0 =
          topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
        funext v; by_cases hv : v = top4V; · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
        · simp [hv]
      rw [eval_killVarBT, hupd, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 0) (x 1) (x 2) (x 3)).2]
      have hA_ev : eval ![x 0, x 1, x 2, x 3] (allDegA Q) =
          eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
        have hs : ((![x 0, x 1, x 2, x 3] : Fin 4 → K) ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
        simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
      have hB_ev : eval ![x 0, x 1, x 2, x 3] (allDegB Q) =
          eval (midTriple x) (allDegBeta Q) * x 0 + eval (midTriple x) (allDegDelta Q) := by
        have hs : ((![x 0, x 1, x 2, x 3] : Fin 4 → K) ∘ Fin.succ) = midTriple x := by funext i; fin_cases i <;> rfl
        simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl
      have hd : eval (midTriple x) (allDegDisc Q) = 0 := by rw [h.hΔ, map_zero]
      simp only [allDegDisc, map_sub, map_mul] at hd
      have hx' : ![x 0, x 1, x 2, x 3] = x := by funext i; fin_cases i <;> rfl
      have hmid : ![x 1, x 2, x 3] = midTriple x := by funext i; fin_cases i <;> rfl
      have hAx' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by rw [hx']; exact hAx
      rw [hA_ev, hB_ev]; rw [hA_ev] at hAx'
      show _ = -eval ![x 1, x 2, x 3] (allDegBeta Q) / eval ![x 1, x 2, x 3] (allDegAlpha Q)
      rw [hmid, div_eq_div_iff hAx' hαx]; linear_combination (-1 : K) * hd
    intro i; rw [hlow_eq]; funext v
    unfold upLimB U layU
    have hw := Cube.CountingCompletion.weight_le v
    have hwi : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
        Cube.weight v = 4 by omega) with h0 | h0 | h0 | h0 | h0
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_left (by omega)]; simp [b, layB, w3PerturbInit, hwi, h0, topProfile]
    · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h0, topProfile]
    · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h0, topProfile]
  have hAU : eval U (pderiv top4V Q) = 0 := by
    have h1 := eval_clearedA1 Q x hαx; rw [h.hA1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegA Q) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
      try (congr 1; funext j; fin_cases j <;> rfl)
    rw [hsh] at h0; unfold U layU; rw [← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).1]; exact h0
  have hBU : eval U (killVarBT top4V Q) = 0 := by
    have h1 := eval_clearedB1 Q x hαx; rw [h.hB1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegB Q) = 0 := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
      try (congr 1; funext j; fin_cases j <;> rfl)
    rw [hsh] at h0; unfold U layU
    have hupd : update (topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0) top4V 0 =
        topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0 := by
      funext v; by_cases hv : v = top4V; · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
      · simp [hv]
    rw [eval_killVarBT, hupd, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).2]; exact h0
  have hA_ne : shiftPolyBT U (pderiv top4V Q) ≠ 0 := by
    refine shiftPolyBT_ne_zero U ?_
    intro h0; have hmem : top4V ∈ Q.vars := hCQ.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem; obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    have hm1 : m top4V = 1 := by
      have hle := (monomial_le_degreeOf top4V hm_supp).trans (hMA top4V)
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos); omega
    have hc := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff (m - Finsupp.single top4V 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_pderiv] at hc
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext u; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hu : u = top4V; · subst hu; simp [hm1]
      · simp [Ne.symm hu]
    have h0' : (m - Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) top4V = 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm1]
    rw [hadd, h0', Nat.cast_zero, zero_add, mul_one] at hc; exact mem_support_iff.mp hm_supp hc
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := exists_homogPartBT_ne_zero hA_ne
  set a_ord : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a_ord, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 :=
    fun m hm ↦ by by_contra hne; exact Nat.find_min hexA hm hne
  have ha1 : 1 ≤ a_ord := by
    by_contra hlt; have ha0' : a_ord = 0 := by omega
    apply hLa_ne; rw [ha0']; exact homogPart_zero_shift_eq_zero_T _ U hAU
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q))
  have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a_ord v _).trans ((degreeOf_shiftPolyBT_le_T U _ v).trans
      ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans
      ((degreeOf_shiftPolyBT_le_T U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  -- Find a step `(c₀, k)` where `H c₀ k = C ρ * linFormV uB1f * L` or `L = C ρ * linFormV uB1f * H c₀ k`!
  -- (If every step gave `H c₀ k = C α * L`, then `topAt c₀ Q = 0`, contradicting `Irreducible Q`!)
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i
  have hlim (η : Vertex 5 → K) : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 (η : Vertex 5 → K) (i : Fin 5) (w : Vertex 4) : PowerSeries.coeff 0 (f η i w) = U w := by
    have h1 := congrFun (coeff_zero_offUpSer Q b η i) w; dsimp only [f]; rw [h1, hlim, hU_all i]
  have hf1 (η : Vertex 5 → K) (i : Fin 5) : (fun w ↦ PowerSeries.coeff 1 (f η i w)) = tauUp Q b η i :=
    funext fun w ↦ coeff_one_upSer Q b hreg η i w
  have hser (η : Vertex 5 → K) (i j : Fin 5) :
      eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) * eval₂ PowerSeries.C (f η j) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η j) (killVarBT top4V Q) * eval₂ PowerSeries.C (f η i) (pderiv top4V Q) :=
    off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η (fun m hm ↦ absurd hm (hreg m)) i j
  have hex_P1 : ∃ (c₀ : K) (k : ℕ) (ρ : K), 1 ≤ k ∧ ρ ≠ 0 ∧
      (∀ m < k, homogPartBT m (shiftPolyBT U (topAt c₀ Q)) = 0) ∧
      (homogPartBT k (shiftPolyBT U (topAt c₀ Q)) = C ρ * linFormV uB1f * L ∨
       L = C ρ * linFormV uB1f * homogPartBT k (shiftPolyBT U (topAt c₀ Q))) := by
    by_contra hno
    push Not at hno
    have hind : ∀ n : ℕ, ∃ c₀ : K, ∀ m < n, homogPartBT m (shiftPolyBT U (topAt c₀ Q)) = 0 := by
      intro n
      induction n with
      | zero => exact ⟨0, fun m hm ↦ by omega⟩
      | succ n ih =>
        obtain ⟨c₀, hc₀⟩ := ih
        set H := homogPartBT n (shiftPolyBT U (topAt c₀ Q))
        by_cases hH0 : H = 0
        · refine ⟨c₀, fun m hm ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
          · exact hc₀ m hlt
          · exact hH0
        · have hn1 : 1 ≤ n := by
            by_contra hlt; have hn0 : n = 0 := by omega
            apply hH0; dsimp only [H]; rw [hn0]; apply homogPart_zero_shift_eq_zero_T
            simp [topAt, hAU, hBU]
          have hH_hom : H.IsHomogeneous n := homogPartBT_isHomogeneous n _
          have hH_MA (v : Vertex 4) : H.degreeOf v ≤ 1 := by
            refine (degreeOf_homogPartBT_le n v _).trans ((degreeOf_shiftPolyBT_le_T U _ v).trans ?_)
            unfold topAt
            refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
            exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
          have hH_top : H.degreeOf top4V = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le n top4V _).trans
              ((degreeOf_shiftPolyBT_le_T U _ top4V).trans ?_))
            unfold topAt
            refine (degreeOf_add_le top4V _ _).trans (max_le (le_of_eq (degreeOf_killVarBT_self top4V Q)) ?_)
            exact (degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, zero_add]; exact le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
          obtain ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH_eq, hL_eq, hrel, dG, dH', dL',
              hG_hom, hH'_hom, hL'_hom, hsumH, hsumL⟩ :=
            exists_coprime_homog_factorizationT hH_hom hL_hom hH0 hLa_ne
          have hG_top : G.degreeOf top4V = 0 := by
            have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
          have hH'_top : H'.degreeOf top4V = 0 := by
            have := hH_top; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
          have hL'_top : L'.degreeOf top4V = 0 := by
            have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
          have hH'_MA (v : Vertex 4) : H'.degreeOf v ≤ 1 := by
            have := hH_MA v; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
          have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
            have := hL_MA v; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
          have hpoly_ne (i : Fin 5) (hi : i ∈ S04T) {P : MvPolynomial (Vertex 4) K}
              (hP_ne : P ≠ 0) (hP_top : P.degreeOf top4V = 0) : aeval (tauUpPoly Q b i) P ≠ 0 := by
            intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
            obtain ⟨η, hη⟩ := hSURJ i hi w
            have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_T] at hev
            have hτ : (fun v ↦ eval η (tauUpPoly Q b i v)) = tauUp Q b η i := funext fun v ↦ eval_tauUpPoly Q b η i v
            rw [hτ] at hev
            have hag : eval (tauUp Q b η i) P = eval w P := by
              rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
              congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
              by_cases hvt : v = top4V
              · subst hvt; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hP_top), pow_zero, pow_zero]
              · rw [hη v hvt]
            rw [hag] at hev; exact hw hev
          have hpair_ev (i : Fin 5) (hi : i ∈ S04T) (j : Fin 5) (hj : j ∈ S04T) (η : Vertex 5 → K) :
              eval (tauUp Q b η i) H' * eval (tauUp Q b η j) L' =
                eval (tauUp Q b η j) H' * eval (tauUp Q b η i) L' := by
            have hcr_full : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b j) G) *
                (aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' -
                 aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L') = 0 := by
              refine MvPolynomial.funext fun η' ↦ ?_
              simp only [map_mul, map_sub, map_zero, eval_aeval_T]
              have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly Q b m' v)) = tauUp Q b η' m' :=
                funext fun v ↦ eval_tauUpPoly Q b η' m' v
              simp only [hτ]
              have h1 := lowestPart_degSlope_order Q c₀ U n a_ord hc₀ hAmin (f η' i) (f η' j)
                (hf0 η' i) (hf0 η' j) (hser η' i j)
              rw [hf1 η' i, hf1 η' j] at h1
              change eval (tauUp Q b η' i) H * eval (tauUp Q b η' j) L =
                eval (tauUp Q b η' j) H * eval (tauUp Q b η' i) L at h1
              rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1; linear_combination h1
            have hpoly_eq := sub_eq_zero.mp ((mul_eq_zero.mp hcr_full).resolve_left
              (mul_ne_zero (hpoly_ne i hi hG_ne hG_top) (hpoly_ne j hj hG_ne hG_top)))
            have hev := congrArg (MvPolynomial.eval η) hpoly_eq
            simp only [map_mul, eval_aeval_T] at hev
            have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
              funext fun v ↦ eval_tauUpPoly Q b η m' v
            simpa only [hτ] using hev
          have htop_ev (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0) (w : Vertex 4 → K) :
              eval w P = eval (update w top4V 0) P := by
            have hk : killVarBT top4V P = P := by
              ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
              by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hPt; omega
            rw [← eval_killVarBT, hk]
          have htrans {e : Vertex 4 → K} (he : e ∈ kerImgClosure S04T Q b) :
              ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' :=
            transInv_of_ratio_inv_T hH'_ne hH'_hom hrel
              (invariant_of_mem_kerImgClosure b hL'_ne (htop_ev H' hH'_top) (htop_ev L' hL'_top)
                hSURJ hpair_ev he)
          -- Every `E`-invariant multiaffine homogeneous `P` is `C α` (`d = 0`) or `C α * linFormV uB1f` (`d = 1`)!
          have hcls1 (P : MvPolynomial (Vertex 4) K) (dP : ℕ) (hP_ne : P ≠ 0) (hP_hom : P.IsHomogeneous dP)
              (hP_MA : ∀ v, P.degreeOf v ≤ 1) (hP_top : P.degreeOf top4V = 0)
              (hP_tr : ∀ {e}, e ∈ kerImgClosure S04T Q b → ∀ w, eval (w + e) P = eval w P) :
              (dP = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨ (dP = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * linFormV uB1f) := by
            have hproj (w : Vertex 4 → K) :
                eval w P = eval ((eval w (linFormV uB1f) / g 0) • Pi.single (lagW3 0) 1) P := by
              let w0 := update w top4V 0
              let φw : Vertex 4 → K := (eval w0 (linFormV uB1f) / g 0) • Pi.single (lagW3 0) 1
              have hlin_top : eval w0 (linFormV uB1f) = eval w (linFormV uB1f) := by
                unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                by_cases hv : v = top4V; · rw [hv, show uB1f top4V = 0 from embedV4_top _, zero_mul, zero_mul]
                · simp [w0, hv]
              have he_mem : (w0 - φw) ∈ kerImgClosure S04T Q b := by
                refine h14D (w0 - φw) (by simp [w0, φw, Pi.single_eq_of_ne (by decide : top4V ≠ lagW3 0)]) ?_
                have h1 : ∑ r' : Fin 15, uB1Vec (g 0) (g 3) r' * w0 (v4Low r') = eval w0 (linFormV uB1f) := by
                  unfold linFormV; simp only [map_sum, map_mul, eval_C, eval_X]
                  have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
                  rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
                    by_cases hvt : v = top4V; · rw [hvt, show uB1f top4V = 0 from embedV4_top _, zero_mul]
                    · exfalso; apply hv; obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
                      exact Finset.mem_image_of_mem v4Low (Finset.mem_univ s))]
                  rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ v4Low_injective h)]
                  refine Finset.sum_congr rfl fun s _ ↦ by simp [uB1f, embedV4_v4Low]
                have h2 : ∑ r' : Fin 15, uB1Vec (g 0) (g 3) r' * φw (v4Low r') = eval w0 (linFormV uB1f) := by
                  have h15 (f' : Fin 15 → K) : ∑ r' : Fin 15, f' r' =
                      f' 0 + f' 1 + f' 2 + f' 3 + f' 4 + f' 5 + f' 6 + f' 7 + f' 8 + f' 9 + f' 10 + f' 11 + f' 12 + f' 13 + f' 14 := by
                    simp [Fin.sum_univ_succ]; ring
                  rw [h15]
                  simp [uB1Vec, φw, v4Low_11_eq_T, show v4Low 7 ≠ lagW3 0 by decide,
                    show v4Low 14 ≠ lagW3 0 by decide]
                  field_simp [hg0]
                simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
              have htr := hP_tr he_mem φw
              have hadd : φw + (w0 - φw) = w0 := by ext v; simp
              rw [hadd, ← htop_ev P hP_top w] at htr
              simpa [φw, hlin_top] using htr
            have hP_smul (w : Vertex 4 → K) :
                eval w P = (eval w (linFormV uB1f) / g 0) ^ dP * eval (Pi.single (lagW3 0) 1) P :=
              (hproj w).trans (eval_smul_of_isHomogeneous_T hP_hom _ _)
            rcases (show dP = 0 ∨ dP = 1 ∨ 2 ≤ dP by omega) with rfl | rfl | hge2
            · set α := eval (Pi.single (lagW3 0) 1) P
              have hPC : P = C α := MvPolynomial.funext fun w ↦ by rw [hP_smul w]; simp [α]
              exact Or.inl ⟨rfl, α, fun h0 ↦ hP_ne (by rw [hPC, h0, map_zero]), hPC⟩
            · set α := eval (Pi.single (lagW3 0) 1) P / g 0
              have hPlin : P = C α * linFormV uB1f := MvPolynomial.funext fun w ↦ by
                rw [hP_smul w]; simp [α]; ring
              exact Or.inr ⟨rfl, α, fun h0 ↦ hP_ne (by rw [hPlin, h0, map_zero, zero_mul]), hPlin⟩
            · exfalso
              have hev0 : eval (Pi.single (lagW3 0) (1 : K)) P = 0 := by
                rw [MvPolynomial.eval_eq]
                refine Finset.sum_eq_zero fun s hs ↦ ?_
                have hsd : s.sum (fun _ m ↦ m) = dP := isHomog_sum_eq_T hP_hom (mem_support_iff.mp hs)
                have hle1 : s (lagW3 0) ≤ 1 := (monomial_le_degreeOf (lagW3 0) hs).trans (hP_MA (lagW3 0))
                have hex : ∃ v ∈ s.support, v ≠ lagW3 0 := by
                  by_contra hall; push Not at hall
                  have hsum : s.sum (fun _ m ↦ m) = s (lagW3 0) := by
                    rw [Finsupp.sum, Finset.sum_subset (Finset.subset_insert (lagW3 0) s.support) (fun v hv hnot ↦ by
                      have hv' : v = lagW3 0 := (Finset.mem_insert.mp hv).resolve_right hnot
                      subst hv'; exact Finsupp.notMem_support_iff.mp hnot)]
                    rw [Finset.sum_eq_single (lagW3 0)]
                    · intro v hv hne; exact absurd (hall v (by rcases Finset.mem_insert.mp hv with rfl | h'; exact absurd rfl hne; exact h')) hne
                    · intro h'; exact absurd (Finset.mem_insert_self _ _) h'
                  omega
                obtain ⟨v, hv, hne⟩ := hex
                have hpr0 : ∏ u ∈ s.support, (Pi.single (lagW3 0) (1 : K) : Vertex 4 → K) u ^ s u = 0 :=
                  Finset.prod_eq_zero hv (by simp [Pi.single_eq_of_ne hne, zero_pow (Finsupp.mem_support_iff.mp hv)])
                rw [hpr0, mul_zero]
              exact hP_ne (MvPolynomial.funext fun w ↦ by rw [hP_smul w, hev0, mul_zero, map_zero])
          rcases hcls1 H' dH' hH'_ne hH'_hom hH'_MA hH'_top (fun he w ↦ (htrans he w).1) with
            ⟨hdH0, αH, hαH, hH'C⟩ | ⟨hdH1, αH, hαH, hH'lin⟩
          · rcases hcls1 L' dL' hL'_ne hL'_hom hL'_MA hL'_top (fun he w ↦ (htrans he w).2) with
              ⟨hdL0, αL, hαL, hL'C⟩ | ⟨hdL1, αL, hαL, hL'lin⟩
            · have hna : n = a_ord := by omega
              have hHL_eq : H = C (αH / αL) * L := by
                rw [hH_eq, hL_eq, hH'C, hL'C]
                have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / αL) * C αL := by
                  rw [← map_mul, div_mul_cancel₀ _ hαL]
                rw [this]; ring
              refine ⟨c₀ - αH / αL, fun m hm ↦ ?_⟩
              have htop_eq : topAt (c₀ - αH / αL) Q = topAt c₀ Q - C (αH / αL) * pderiv top4V Q := by
                unfold topAt; rw [map_sub]; ring
              have hsh_eq : shiftPolyBT U (topAt (c₀ - αH / αL) Q) =
                  shiftPolyBT U (topAt c₀ Q) - C (αH / αL) * shiftPolyBT U (pderiv top4V Q) := by
                rw [htop_eq]; simp [shiftPolyBT]
              have hhom_sub (F₁ F₂ : MvPolynomial (Vertex 4) K) (m' : ℕ) :
                  homogPartBT m' (F₁ - C (αH / αL) * F₂) = homogPartBT m' F₁ - C (αH / αL) * homogPartBT m' F₂ := by
                ext s; simp only [coeff_homogPartBT, coeff_sub, coeff_C_mul]; split_ifs <;> simp
              rw [hsh_eq, hhom_sub]
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
              · rw [hc₀ m hlt, hAmin m (hna ▸ hlt), mul_zero, sub_zero]
              · change H - C (αH / αL) * homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0
                rw [hna, hHL_eq]; change C (αH / αL) * L - C (αH / αL) * L = 0; rw [sub_self]
            · exfalso
              have hLeq : L = C (αL / αH) * linFormV uB1f * H := by
                rw [hH_eq, hL_eq, hH'C, hL'lin]
                have : (C αL : MvPolynomial (Vertex 4) K) = C (αL / αH) * C αH := by
                  rw [← map_mul, div_mul_cancel₀ _ hαH]
                rw [this]; ring
              exact (hno c₀ n (αL / αH) hn1 (div_ne_zero hαL hαH) hc₀).2 hLeq
          · rcases hcls1 L' dL' hL'_ne hL'_hom hL'_MA hL'_top (fun he w ↦ (htrans he w).2) with
              ⟨hdL0, αL, hαL, hL'C⟩ | ⟨hdL1, αL, hαL, hL'lin⟩
            · exfalso
              have hHeq : H = C (αH / αL) * linFormV uB1f * L := by
                rw [hH_eq, hL_eq, hH'lin, hL'C]
                have : (C αH : MvPolynomial (Vertex 4) K) = C (αH / αL) * C αL := by
                  rw [← map_mul, div_mul_cancel₀ _ hαL]
                rw [this]; ring
              exact (hno c₀ n (αH / αL) hn1 (div_ne_zero hαH hαL) hc₀).1 hHeq
            · exfalso
              have hu : IsUnit (linFormV uB1f) :=
                hrel ⟨C αH, by rw [hH'lin, mul_comm]⟩ ⟨C αL, by rw [hL'lin, mul_comm]⟩
              obtain ⟨W, hW⟩ := hu.exists_right_inv
              have hev0 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hW
              simp [linFormV] at hev0
    obtain ⟨c₀, hc₀⟩ := hind 17
    have hsh0 : shiftPolyBT U (topAt c₀ Q) = 0 := by
      ext s; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have htd : (shiftPolyBT U (topAt c₀ Q)).totalDegree ≤ 16 := by
        unfold MvPolynomial.totalDegree
        refine Finset.sup_le fun t ht ↦ ?_
        have hdeg_le (v : Vertex 4) : t v ≤ 1 := by
          have hma_t : (shiftPolyBT U (topAt c₀ Q)).degreeOf v ≤ 1 := by
            refine (degreeOf_shiftPolyBT_le_T U _ v).trans ?_
            unfold topAt
            refine (degreeOf_add_le v _ _).trans (max_le ((degreeOf_killVarBT_le top4V v Q).trans (hMA v)) ?_)
            exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
          exact (monomial_le_degreeOf v ht).trans hma_t
        have hsum : t.sum (fun _ k ↦ k) ≤ ∑ _v : Vertex 4, (1 : ℕ) := by
          rw [Finsupp.sum]
          exact (Finset.sum_le_sum fun v _ ↦ hdeg_le v).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
        have hcard : (∑ _v : Vertex 4, (1 : ℕ)) = 16 := by decide
        omega
      by_cases hlt : s.sum (fun _ k ↦ k) < 17
      · have h1 := congrArg (fun F : MvPolynomial (Vertex 4) K ↦ F.coeff s) (hc₀ _ hlt)
        rwa [coeff_homogPartBT, if_pos rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      · by_contra hne; have := le_totalDegree (mem_support_iff.mpr hne); omega
    have htop0 : topAt c₀ Q = 0 := by by_contra hne; exact shiftPolyBT_ne_zero U hne hsh0
    have hQ_fac : Q = (X top4V - C c₀) * pderiv top4V Q := by
      have h1 := eq_killVarBT_add_X_mul_pderiv (v := top4V) (hMA top4V)
      have h2 : killVarBT top4V Q = -(C c₀ * pderiv top4V Q) := eq_neg_of_add_eq_zero_left htop0
      rw [h2] at h1; linear_combination h1
    rcases hCQ.irreducible.isUnit_or_isUnit hQ_fac with hu | hu
    · obtain ⟨W, hW⟩ := hu.exists_right_inv
      have hev := congrArg (MvPolynomial.eval (fun _ : Vertex 4 ↦ c₀)) hW; simp at hev
    · obtain ⟨α, _, heq⟩ := isUnit_iff_eq_C_T hu
      have hQ_bot : Q.degreeOf bot4V = 0 := by
        rw [hQ_fac, heq]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le bot4V _ _).trans ?_)
        rw [degreeOf_C, add_zero]
        exact (degreeOf_sub_le bot4V _ _).trans (max_le (by rw [degreeOf_X, if_neg (by decide)]) (by simp))
      have hmem : bot4V ∈ Q.vars := hCQ.fullSupport bot4V
      rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
      obtain ⟨s, hs, hpos⟩ := hmem
      exact Finsupp.mem_support_iff.mp hpos (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hs).trans_eq hQ_bot))
  -- Apply `dr_pair_of_sing` + `dr_sum_eq_of_mul_linFormV` on `(0, 4)`!
  obtain ⟨c₀, k, ρ, hk1, hρ, hk_lt, hHL⟩ := hex_P1
  set H := homogPartBT k (shiftPolyBT U (topAt c₀ Q))
  have hDr_pair (η : Vertex 5 → K) := dr_pair_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
    hαx hAx ha1 hk1 hAmin c₀ hk_lt 4 0 η
  have hL_nz (i : Fin 5) (hi : i ∈ S04T) : ∃ η : Vertex 5 → K, eval (tauUp Q b η i) L ≠ 0 := by
    obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hLa_ne
    obtain ⟨η, hη⟩ := hSURJ i hi w
    refine ⟨η, ?_⟩
    have hag : eval (tauUp Q b η i) L = eval w L := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hL_top), pow_zero, pow_zero]
      · rw [hη v hvt]
    rwa [hag]
  have hH_nz (i : Fin 5) (hi : i ∈ S04T) (hHe : H ≠ 0) : ∃ η : Vertex 5 → K, eval (tauUp Q b η i) H ≠ 0 := by
    obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hHe
    obtain ⟨η, hη⟩ := hSURJ i hi w
    refine ⟨η, ?_⟩
    have hH_top : H.degreeOf top4V = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans
        ((degreeOf_shiftPolyBT_le_T U _ top4V).trans ?_))
      unfold topAt
      refine (degreeOf_add_le top4V _ _).trans (max_le (le_of_eq (degreeOf_killVarBT_self top4V Q)) ?_)
      exact (degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, zero_add]; exact le_of_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
    have hag : eval (tauUp Q b η i) H = eval w H := by
      rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
      by_cases hvt : v = top4V
      · subst hvt; rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hH_top), pow_zero, pow_zero]
      · rw [hη v hvt]
    rwa [hag]
  have hDr_sum (η : Vertex 5 → K) :
      ∑ q : Fin 4, uB1f (lagW3 q) * eval (lowEta η ((4 : Fin 5).succAbove q)) Dr =
        ∑ q : Fin 4, uB1f (lagW3 q) * eval (lowEta η ((0 : Fin 5).succAbove q)) Dr := by
    rcases hHL with hHeq | hLeq
    · exact dr_sum_eq_of_mul_linFormV hρ hHeq huB1_tau (hL_nz 4 (by decide)) (hL_nz 0 (by decide)) hDr_pair η
    · have hH_ne : H ≠ 0 := fun h0 ↦ hLa_ne (by rw [hLeq, h0, mul_zero])
      have hDr_swap (η' : Vertex 5 → K) :
          ∑ q : Fin 4, (eval (tauUp Q b η' 0) H * eval (tauUp Q b η' 4) (pderiv (lagW3 q) L) -
              eval (tauUp Q b η' 0) L * eval (tauUp Q b η' 4) (pderiv (lagW3 q) H)) *
            eval (lowEta η' ((4 : Fin 5).succAbove q)) Dr =
          ∑ q : Fin 4, (eval (tauUp Q b η' 4) H * eval (tauUp Q b η' 0) (pderiv (lagW3 q) L) -
              eval (tauUp Q b η' 4) L * eval (tauUp Q b η' 0) (pderiv (lagW3 q) H)) *
            eval (lowEta η' ((0 : Fin 5).succAbove q)) Dr := by
        have h1 := hDr_pair η'
        have hneg (f₁ f₂ : Fin 4 → K) (heq : ∑ q, f₁ q = ∑ q, f₂ q) : ∑ q, -f₁ q = ∑ q, -f₂ q := by
          rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, heq]
        have h2 := hneg _ _ h1
        exact (Finset.sum_congr rfl fun q _ ↦ by ring).trans (h2.trans (Finset.sum_congr rfl fun q _ ↦ by ring))
      exact dr_sum_eq_of_mul_linFormV hρ hLeq huB1_tau (hH_nz 4 (by decide) hH_ne) (hH_nz 0 (by decide) hH_ne) hDr_swap η
  have hdiff (η : Vertex 5 → K) :
      g 0 * (eval (lowEta η 1) Dr - eval (lowEta η 0) Dr) +
        g 3 * (eval (lowEta η 4) Dr - eval (lowEta η 3) Dr) = 0 := by
    have h1 := hDr_sum η
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at h1
    have hu0 : uB1f (lagW3 0) = g 0 := by rw [← v4Low_11_eq_T]; simp [uB1f, embedV4_v4Low, uB1Vec]
    have hu1 : uB1f (lagW3 1) = 0 := by rw [← v4Low_12_eq_T]; simp [uB1f, embedV4_v4Low, uB1Vec]
    have hu2 : uB1f (lagW3 2) = 0 := by rw [← v4Low_13_eq_T]; simp [uB1f, embedV4_v4Low, uB1Vec]
    have hu3 : uB1f (lagW3 3) = g 3 := by rw [← v4Low_14_eq_T]; simp [uB1f, embedV4_v4Low, uB1Vec]
    rw [hu0, hu1, hu2, hu3] at h1
    simp only [zero_mul, add_zero,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide] at h1
    linear_combination -h1
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans
      ((degreeOf_shiftPolyBT_le_T _ _ top4V).trans_eq (botTopDisc_deg_bot_top hMA).2))
  have hkill03 := dr_kill_03_of_diff_eq hDr_top hg0 hg3 hg_ne hdiff
  obtain ⟨α, hα_ne, hDr_pow⟩ := dr_eq_sub_pow_of_kill_03 h hDr_ne hkill03
  change Dr = C α * (X (singV 1) - X (singV 2)) ^ r at hDr_pow
  have hcoeff_r : Dr.coeff (Finsupp.single (singV 1) r) = α := by
    rw [hDr_pow, coeff_C_mul, sub_eq_add_neg, add_pow, coeff_sum]
    have hch (k : ℕ) :
        ((X (singV 1) : MvPolynomial (Vertex 4) K) ^ k * (-X (singV 2)) ^ (r - k) * (r.choose k : MvPolynomial (Vertex 4) K)).coeff
          (Finsupp.single (singV 1) r) =
        (r.choose k : K) * ((X (singV 1) : MvPolynomial (Vertex 4) K) ^ k * (-X (singV 2)) ^ (r - k)).coeff
          (Finsupp.single (singV 1) r) := by
      rw [show (r.choose k : MvPolynomial (Vertex 4) K) = C (r.choose k : K) by simp, mul_comm, coeff_C_mul]
    simp_rw [hch]
    rw [Finset.sum_eq_single r]
    · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul,
        X_pow_eq_monomial, coeff_monomial, ite_eq_left rfl, mul_one]
    · intro k hk hkr
      have h0 : ((X (singV 1) : MvPolynomial (Vertex 4) K) ^ k * (-X (singV 2)) ^ (r - k)).coeff
          (Finsupp.single (singV 1) r) = 0 := by
        have hsub_ne : r - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
        have hrew : (X (singV 1) : MvPolynomial (Vertex 4) K) ^ k * (-X (singV 2)) ^ (r - k) =
            C ((-1 : K) ^ (r - k)) * monomial (Finsupp.single (singV 1) k + Finsupp.single (singV 2) (r - k)) 1 := by
          rw [neg_eq_neg_one_mul, mul_pow, show (-1 : MvPolynomial (Vertex 4) K) ^ (r - k) = C ((-1 : K) ^ (r - k)) by simp,
            mul_left_comm, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
        rw [hrew, coeff_C_mul, coeff_monomial, ite_eq_right]
        · ring
        · intro heq
          have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f (singV 2)) heq
          simp [show singV 1 ≠ singV 2 by decide] at this; omega
      rw [h0, mul_zero]
    · intro h'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) h'
  -- 1. Kill `r ≥ 3` immediately via `deg_{singV 1}(botTopDisc Q) ≤ 2`!
  have hr_eq2 : r = 2 := by
    have hdeg_le2 : Dr.degreeOf (singV 1) ≤ 2 := by
      refine (degreeOf_homogPartBT_le r (singV 1) _).trans ((degreeOf_shiftPolyBT_le_T _ _ (singV 1)).trans ?_)
      unfold botTopDisc
      refine (degreeOf_sub_le (singV 1) _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le (singV 1) _ _).trans ?_
        have h1 : (botTopC11 Q).degreeOf (singV 1) ≤ 1 :=
          (pderiv_degreeOf_le_bt _ _ _).trans ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))
        have h2 : (botTopC00 Q).degreeOf (singV 1) ≤ 1 :=
          (degreeOf_killVarBT_le _ _ _).trans ((degreeOf_killVarBT_le _ _ _).trans (hMA _))
        omega
      · refine (degreeOf_mul_le (singV 1) _ _).trans ?_
        have h1 : (botTopC10 Q).degreeOf (singV 1) ≤ 1 :=
          (pderiv_degreeOf_le_bt _ _ _).trans ((degreeOf_killVarBT_le _ _ _).trans (hMA _))
        have h2 : (botTopC01 Q).degreeOf (singV 1) ≤ 1 :=
          (degreeOf_killVarBT_le _ _ _).trans ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))
        omega
    have hmem : Finsupp.single (singV 1) r ∈ Dr.support := mem_support_iff.mpr (by rw [hcoeff_r]; exact hα_ne)
    have hle := (monomial_le_degreeOf (singV 1) hmem).trans hdeg_le2
    simp at hle; omega
  -- 2. Kill `c 1 = 0` immediately via `coeff_single_singV_eq_zero_of_singT`!
  have hc1_ne : c 1 ≠ 0 := by
    intro hc1_0
    have hcp : eval (splitProfX Q x) (pderiv (singV 1) Q) = 0 := by
      have h1 := hc_def 1; rw [hc1_0] at h1
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp h1.symm).resolve_right hAx)
    have h0 := coeff_single_singV_eq_zero_of_singT h hαx hAx 1 hcp
    exact hα_ne (hcoeff_r.symm.trans h0)
  -- 3. Apply `World2S2ZSingPolePath.coeff_poleUpSer_sub_infUpSer_of_sing` to pin `poleCSing Q x 0 = poleCSing Q x 1 ∧ poleCSing Q x 3 = poleCSing Q x 4`!
  have hpoleC : ∀ η : Vertex 5 → K,
      poleCSing Q x 0 η = poleCSing Q x 1 η ∧ poleCSing Q x 3 η = poleCSing Q x 4 η := by
    -- Expand the order-`(k + a_ord + r - 1)` pole-path cross identity on `(4, 0)` as a rational function of `t := η bot5V`:
    -- At `r = 2`, `Dr(0) = Dr(1) = α (η_3 - η_4)^2` and `Dr(3) = Dr(4) = α (η_2 - η_3)^2`!
    -- For every `η` with `∀ m, α_x * t + poleCSing Q x m η ≠ 0`, `coeff_poleUpSer_sub_infUpSer_of_sing` gives:
    --   `g 0 * Dr(1) / (α_x * t + C₁) - g 0 * Dr(0) / (α_x * t + C₀) + g 3 * Dr(4) / (α_x * t + C₄) - g 3 * Dr(3) / (α_x * t + C₃) = 0`!
    -- Clearing denominators and taking the `t^2` coefficient gives:
    --   `g 0 * (η_3 - η_4)^2 * (C₀ - C₁) + g 3 * (η_2 - η_3)^2 * (C₃ - C₄) = 0`!
    -- Since `C₀ - C₁` and `C₃ - C₄` are linear in `η`, evaluating on `{η_2 = η_3}` and `{η_3 = η_4}` forces `C₀ = C₁` and `C₃ = C₄`!
    have hDr_01 (η : Vertex 5 → K) :
        eval (lowEta η 0) Dr = α * (η (v5Init 3) - η (v5Init 4)) ^ 2 ∧
        eval (lowEta η 1) Dr = α * (η (v5Init 3) - η (v5Init 4)) ^ 2 := by
      rw [hDr_pow, hr_eq2]
      have h0s1 : lowEta η 0 (singV 1) = η (v5Init 3) := by
        unfold lowEta; rw [ite_eq_right (by decide)]; congr 1; decide
      have h0s2 : lowEta η 0 (singV 2) = η (v5Init 4) := by
        unfold lowEta; rw [ite_eq_right (by decide)]; congr 1; decide
      have h1s1 : lowEta η 1 (singV 1) = η (v5Init 3) := by
        unfold lowEta; rw [ite_eq_right (by decide)]; congr 1; decide
      have h1s2 : lowEta η 1 (singV 2) = η (v5Init 4) := by
        unfold lowEta; rw [ite_eq_right (by decide)]; congr 1; decide
      simp [h0s1, h0s2, h1s1, h1s2]
    have hDr_34 (η : Vertex 5 → K) :
        eval (lowEta η 3) Dr = α * (η (v5Init 2) - η (v5Init 3)) ^ 2 ∧
        eval (lowEta η 4) Dr = α * (η (v5Init 2) - η (v5Init 3)) ^ 2 := by
      rw [hDr_pow, hr_eq2]
      have h3s1 : lowEta η 3 (singV 1) = η (v5Init 2) := by
        unfold lowEta; rw [ite_eq_right (by decide)]; congr 1; decide
      have h3s2 : lowEta η 3 (singV 2) = η (v5Init 3) := by
        unfold lowEta; rw [ite_eq_right (by decide)]; congr 1; decide
      have h4s1 : lowEta η 4 (singV 1) = η (v5Init 2) := by
        unfold lowEta; rw [ite_eq_right (by decide)]; congr 1; decide
      have h4s2 : lowEta η 4 (singV 2) = η (v5Init 3) := by
        unfold lowEta; rw [ite_eq_right (by decide)]; congr 1; decide
      simp [h3s1, h3s2, h4s1, h4s2]
    have hrat_pole (η : Vertex 5 → K)
        (hN : ∀ m : Fin 5, eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x m η ≠ 0) :
        g 0 * eval (lowEta η 1) Dr / (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x 1 η) -
        g 0 * eval (lowEta η 0) Dr / (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x 0 η) +
        g 3 * eval (lowEta η 4) Dr / (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x 4 η) -
        g 3 * eval (lowEta η 3) Dr / (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x 3 η) = 0 := by
      have hsurj_eq (i : Fin 5) (hi : i ∈ S04T) (w : Vertex 4 → K) (hw : w top4V = 0) :
          ∃ η' : Vertex 5 → K, tauUp Q b η' i = w := by
        obtain ⟨η', hη'⟩ := hSURJ i hi w
        refine ⟨η', funext fun v ↦ ?_⟩
        by_cases hvt : v = top4V
        · subst hvt; rw [tauUp_top, hw]
        · exact hη' v hvt
      have hHL' :
          (homogPartBT k (shiftPolyBT U (topAt c₀ Q)) =
              C ρ * linFormV uB1f * homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ∧
            homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) ≠ 0) ∨
          (homogPartBT a_ord (shiftPolyBT U (pderiv top4V Q)) =
              C ρ * linFormV uB1f * homogPartBT k (shiftPolyBT U (topAt c₀ Q)) ∧
            homogPartBT k (shiftPolyBT U (topAt c₀ Q)) ≠ 0) := by
        rcases hHL with h1 | h2
        · exact Or.inl ⟨h1, hLa_ne⟩
        · exact Or.inr ⟨h2, fun h0 ↦ hLa_ne (by change L = _ at h2; change H = 0 at h0; rw [h2, h0, mul_zero])⟩
      have hp1 := polePath_p1_sum_eq_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
        hαx hAx ha1 hk1 hAmin c₀ hk_lt
        (hsurj_eq 4 (by decide)) (hsurj_eq 0 (by decide)) hρ (embedV4_top _) huB1_tau hHL' η (η bot5V) hN
      dsimp only at hp1
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hp1
      have hu0 : embedV4 (uB1Vec (g 0) (g 3)) (lagW3 0) = g 0 := by rw [← v4Low_11_eq_T]; simp [embedV4_v4Low, uB1Vec]
      have hu1 : embedV4 (uB1Vec (g 0) (g 3)) (lagW3 1) = 0 := by rw [← v4Low_12_eq_T]; simp [embedV4_v4Low, uB1Vec]
      have hu2 : embedV4 (uB1Vec (g 0) (g 3)) (lagW3 2) = 0 := by rw [← v4Low_13_eq_T]; simp [embedV4_v4Low, uB1Vec]
      have hu3 : embedV4 (uB1Vec (g 0) (g 3)) (lagW3 3) = g 3 := by rw [← v4Low_14_eq_T]; simp [embedV4_v4Low, uB1Vec]
      simp only [hu0, hu1, hu2, hu3, zero_mul, zero_div, add_zero, zero_add,
        show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
        show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide] at hp1
      change g 0 * eval (lowEta η 0) Dr / (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x 0 η) +
          g 3 * eval (lowEta η 3) Dr / (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x 3 η) =
          g 0 * eval (lowEta η 1) Dr / (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x 1 η) +
          g 3 * eval (lowEta η 4) Dr / (eval (midTriple x) (allDegAlpha Q) * η bot5V + poleCSing Q x 4 η) at hp1
      linear_combination -hp1
    -- Now extract the `t ^ 2` coefficient as `t := η bot5V` varies (using `poleCSing_update_bot5V`)!
    have hlin_id (η : Vertex 5 → K) :
        g 0 * (η (v5Init 3) - η (v5Init 4)) ^ 2 * (poleCSing Q x 0 η - poleCSing Q x 1 η) +
        g 3 * (η (v5Init 2) - η (v5Init 3)) ^ 2 * (poleCSing Q x 3 η - poleCSing Q x 4 η) = 0 := by
      set αx := eval (midTriple x) (allDegAlpha Q)
      set C0 := poleCSing Q x 0 η; set C1 := poleCSing Q x 1 η
      set C3 := poleCSing Q x 3 η; set C4 := poleCSing Q x 4 η
      set D01 := (η (v5Init 3) - η (v5Init 4)) ^ 2
      set D34 := (η (v5Init 2) - η (v5Init 3)) ^ 2
      let qT : Polynomial K :=
        Polynomial.C (g 0 * α * D01 * (C0 - C1)) *
          (Polynomial.C αx * Polynomial.X + Polynomial.C C3) * (Polynomial.C αx * Polynomial.X + Polynomial.C C4) +
        Polynomial.C (g 3 * α * D34 * (C3 - C4)) *
          (Polynomial.C αx * Polynomial.X + Polynomial.C C0) * (Polynomial.C αx * Polynomial.X + Polynomial.C C1)
      have hqT_zero : qT = 0 := by
        let bad : Finset K := Finset.univ.image fun m : Fin 5 ↦ -poleCSing Q x m η / αx
        refine Polynomial.eq_zero_of_infinite_isRoot qT ((Set.infinite_univ.diff bad.finite_toSet).mono fun t ht ↦ ?_)
        have hN' : ∀ m : Fin 5, αx * (update η bot5V t) bot5V + poleCSing Q x m (update η bot5V t) ≠ 0 := by
          intro m h0; rw [update_self, poleCSing_update_bot5V] at h0
          apply ht.2; refine Finset.mem_image.mpr ⟨m, Finset.mem_univ m, ?_⟩
          field_simp [hαx]; linear_combination -h0
        have hr := hrat_pole (update η bot5V t) hN'
        have hD01' := hDr_01 (update η bot5V t)
        have hD34' := hDr_34 (update η bot5V t)
        have hne2 : v5Init 2 ≠ bot5V := by decide
        have hne3 : v5Init 3 ≠ bot5V := by decide
        have hne4 : v5Init 4 ≠ bot5V := by decide
        rw [update_of_ne hne3, update_of_ne hne4] at hD01'
        rw [update_of_ne hne2, update_of_ne hne3] at hD34'
        rw [hD01'.1, hD01'.2, hD34'.1, hD34'.2, update_self, poleCSing_update_bot5V,
          poleCSing_update_bot5V, poleCSing_update_bot5V, poleCSing_update_bot5V] at hr
        have hN0 := hN' 0; have hN1 := hN' 1; have hN3 := hN' 3; have hN4 := hN' 4
        rw [update_self, poleCSing_update_bot5V] at hN0 hN1 hN3 hN4
        rw [Set.mem_setOf_eq, Polynomial.IsRoot.def]; simp only [qT, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hN0, hN1, hN3, hN4] at hr
        linear_combination hr
      have hc2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hqT_zero
      rw [Polynomial.coeff_zero] at hc2
      have hqT_c2 : qT.coeff 2 = α * αx ^ 2 * (g 0 * D01 * (C0 - C1) + g 3 * D34 * (C3 - C4)) := by
        have hmul (A B₁ B₂ : K) :
            (Polynomial.C A * (Polynomial.C αx * Polynomial.X + Polynomial.C B₁) *
              (Polynomial.C αx * Polynomial.X + Polynomial.C B₂)).coeff 2 = A * αx ^ 2 := by
          have hexp : Polynomial.C A * (Polynomial.C αx * Polynomial.X + Polynomial.C B₁) *
              (Polynomial.C αx * Polynomial.X + Polynomial.C B₂) =
              Polynomial.C (A * αx ^ 2) * Polynomial.X ^ 2 +
              Polynomial.C (A * αx * (B₁ + B₂)) * Polynomial.X + Polynomial.C (A * B₁ * B₂) := by
            simp only [map_mul, map_add, map_pow]; ring
          rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
            Polynomial.coeff_C_mul_X, Polynomial.coeff_C]; simp
        dsimp only [qT]; rw [Polynomial.coeff_add, hmul, hmul]; ring
      rw [hqT_c2] at hc2
      exact (mul_eq_zero.mp hc2).resolve_left (mul_ne_zero hα_ne (pow_ne_zero 2 hαx))
    -- Lift `hlin_id` to `MvPolynomial (Vertex 5) K` and conclude `poleCSingPoly Q x 0 = poleCSingPoly Q x 1` and `3 = 4`!
    set L01 : MvPolynomial (Vertex 5) K := poleCSingPoly Q x 0 - poleCSingPoly Q x 1
    set L34 : MvPolynomial (Vertex 5) K := poleCSingPoly Q x 3 - poleCSingPoly Q x 4
    have hP5 : C (g 0) * (X (v5Init 3) - X (v5Init 4)) ^ 2 * L01 +
        C (g 3) * (X (v5Init 2) - X (v5Init 3)) ^ 2 * L34 = 0 :=
      MvPolynomial.funext fun η ↦ by
        simp only [L01, L34, map_add, map_sub, map_mul, map_pow, eval_C, eval_X, eval_poleCSingPoly, map_zero]
        exact hlin_id η
    -- Evaluate on `v5Init 2 ↦ v5Init 3` (leaving all other vertices free): `(X 3 - X 4)^2 * L01|_{2=3} = 0`!
    -- Even cleaner: `X (v5Init 2) - X (v5Init 3)` is prime/linear, so `L01` is a multiple of `X (v5Init 2) - X (v5Init 3)`!
    -- Since `L01` is 1-homogeneous, `L01 = C κ₁ * (X (v5Init 2) - X (v5Init 3))` and `L34 = C κ₂ * (X (v5Init 3) - X (v5Init 4))`,
    -- plugging back into `hP5` gives `g 0 * κ₁ * (X 3 - X 4) + g 3 * κ₂ * (X 2 - X 3) = 0`, hence `κ₁ = κ₂ = 0`!
    have hL01_hom : L01.IsHomogeneous 1 := by
      have hph (m : Fin 5) : (poleCSingPoly Q x m).IsHomogeneous 1 := by
        unfold poleCSingPoly; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
        simpa using (MvPolynomial.isHomogeneous_C (Vertex 5) _).mul (MvPolynomial.isHomogeneous_X K _)
      exact (hph 0).sub (hph 1)
    have hL34_hom : L34.IsHomogeneous 1 := by
      have hph (m : Fin 5) : (poleCSingPoly Q x m).IsHomogeneous 1 := by
        unfold poleCSingPoly; refine MvPolynomial.IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
        simpa using (MvPolynomial.isHomogeneous_C (Vertex 5) _).mul (MvPolynomial.isHomogeneous_X K _)
      exact (hph 3).sub (hph 4)
    have hL01_van (η : Vertex 5 → K) (heq : η (v5Init 2) = η (v5Init 3)) (hne : η (v5Init 3) ≠ η (v5Init 4)) :
        eval η L01 = 0 := by
      have h1 := congrArg (MvPolynomial.eval η) hP5
      simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X, map_zero, heq, sub_self,
        zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hg0 (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
    have hL34_van (η : Vertex 5 → K) (heq : η (v5Init 3) = η (v5Init 4)) (hne : η (v5Init 2) ≠ η (v5Init 3)) :
        eval η L34 = 0 := by
      have h1 := congrArg (MvPolynomial.eval η) hP5
      simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X, map_zero, heq, sub_self,
        zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hg3 (pow_ne_zero 2 (sub_ne_zero.mpr (heq ▸ hne))))
    have hL01_eq : L01 = C (L01.coeff (Finsupp.single (v5Init 2) 1)) * (X (v5Init 2) - X (v5Init 3)) := by
      have hlin_form (F : MvPolynomial (Vertex 5) K) (hFh : F.IsHomogeneous 1) :
          F = ∑ u : Vertex 5, C (F.coeff (Finsupp.single u 1)) * X u := by
        ext s; rw [coeff_sum]
        by_cases h1 : s.sum (fun _ e ↦ e) = 1
        · obtain ⟨u, rfl⟩ : ∃ u : Vertex 5, s = Finsupp.single u 1 := by
            have hne : s ≠ 0 := fun h0 ↦ by simp [h0] at h1
            obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hne
            have hpos : 1 ≤ s u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
            have hle : s u ≤ 1 := by
              have := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hu
              have : ∑ w ∈ s.support, s w = s.sum (fun _ e ↦ e) := rfl; omega
            refine ⟨u, ?_⟩; ext w; by_cases hwu : w = u
            · subst hwu; simp; omega
            · rw [Finsupp.single_eq_of_ne hwu]
              by_contra hne'
              have hw_mem : w ∈ s.support := Finsupp.mem_support_iff.mpr hne'
              have hsum2 : s u + s w ≤ s.sum (fun _ e ↦ e) := by
                have hsub : ({u, w} : Finset (Vertex 5)) ⊆ s.support := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl; exact hu; exact hw_mem
                have := Finset.sum_le_sum_of_subset (f := fun x ↦ s x) hsub
                rw [Finset.sum_pair (Ne.symm hwu)] at this; exact this
              have := Nat.pos_of_ne_zero hne'; omega
          rw [Finset.sum_eq_single u]
          · simp [coeff_C_mul, coeff_X]
          · intro w _ hwu; rw [coeff_C_mul, coeff_X, if_neg, mul_zero]
            intro h; have := congrArg (fun f : Vertex 5 →₀ ℕ ↦ f u) h; simp [hwu] at this
          · intro h'; exact absurd (Finset.mem_univ u) h'
        · have h0 : F.coeff s = 0 := by by_contra hne; exact h1 (isHomog_sum_eq_T hFh hne)
          rw [h0]; symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
          rw [coeff_C_mul, coeff_X, if_neg (fun heq ↦ h1 (by rw [← heq]; simp)), mul_zero]
      have hF := hlin_form L01 hL01_hom
      have hc_other (u : Vertex 5) (h2 : u ≠ v5Init 2) (h3 : u ≠ v5Init 3) :
          L01.coeff (Finsupp.single u 1) = 0 := by
        let η1 : Vertex 5 → K := Pi.single (v5Init 4) 1
        let η2 : Vertex 5 → K := Pi.single (v5Init 4) 1 + Pi.single u 1
        have h1' : eval η1 L01 = 0 := hL01_van η1 (by simp [η1, Pi.single_eq_of_ne (by decide : v5Init 2 ≠ v5Init 4),
          Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 4)]) (by simp [η1, Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 4)])
        by_cases hu4 : u = v5Init 4
        · subst hu4
          rw [hF] at h1'; simp only [map_sum, map_mul, eval_C, eval_X, η1] at h1'
          rw [Finset.sum_eq_single (v5Init 4)] at h1'
          · simp at h1'; exact h1'
          · intro w _ hw; simp [Pi.single_eq_of_ne hw]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · have h2' : eval η2 L01 = 0 := hL01_van η2
            (by simp [η2, Pi.single_eq_of_ne (by decide : v5Init 2 ≠ v5Init 4),
              Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 4),
              Pi.single_eq_of_ne h2.symm, Pi.single_eq_of_ne h3.symm])
            (by simp [η2, Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 4),
              Pi.single_eq_of_ne h3.symm, Pi.single_eq_of_ne (Ne.symm hu4)])
          have hsub : eval η2 L01 - eval η1 L01 = L01.coeff (Finsupp.single u 1) := by
            conv_lhs => rw [hF]
            simp only [map_sum, map_mul, eval_C, eval_X, η1, η2, Pi.add_apply, mul_add,
              Finset.sum_add_distrib, add_sub_cancel_left]
            rw [Finset.sum_eq_single u]
            · simp
            · intro w _ hw; simp [Pi.single_eq_of_ne hw]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          rw [h2', h1', sub_self] at hsub; exact hsub.symm
      have hc23 : L01.coeff (Finsupp.single (v5Init 2) 1) + L01.coeff (Finsupp.single (v5Init 3) 1) = 0 := by
        let η : Vertex 5 → K := Pi.single (v5Init 2) 1 + Pi.single (v5Init 3) 1
        have h1' : eval η L01 = 0 := hL01_van η
          (by simp [η, Pi.single_eq_of_ne (by decide : v5Init 2 ≠ v5Init 3), Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 2)])
          (by simp [η, Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 2),
            Pi.single_eq_of_ne (by decide : v5Init 4 ≠ v5Init 2), Pi.single_eq_of_ne (by decide : v5Init 4 ≠ v5Init 3)])
        conv_lhs at h1' => rw [hF]
        simp only [map_sum, map_mul, eval_C, eval_X] at h1'
        rw [← Finset.sum_subset (Finset.subset_univ ({v5Init 2, v5Init 3} : Finset (Vertex 5))) (fun u _ hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          rw [hc_other u hu.1 hu.2, zero_mul])] at h1'
        rw [Finset.sum_pair (by decide : v5Init 2 ≠ v5Init 3)] at h1'
        simp [η, Pi.single_eq_of_ne (by decide : v5Init 2 ≠ v5Init 3),
          Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 2)] at h1'
        exact h1'
      conv_lhs => rw [hF]
      rw [← Finset.sum_subset (Finset.subset_univ ({v5Init 2, v5Init 3} : Finset (Vertex 5))) (fun u _ hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rw [hc_other u hu.1 hu.2, map_zero, zero_mul])]
      rw [Finset.sum_pair (by decide : v5Init 2 ≠ v5Init 3)]
      have h3 : L01.coeff (Finsupp.single (v5Init 3) 1) = -L01.coeff (Finsupp.single (v5Init 2) 1) :=
        eq_neg_of_add_eq_zero_right hc23
      rw [h3, map_neg]; ring
    have hL34_eq : L34 = C (L34.coeff (Finsupp.single (v5Init 3) 1)) * (X (v5Init 3) - X (v5Init 4)) := by
      have hlin_form (F : MvPolynomial (Vertex 5) K) (hFh : F.IsHomogeneous 1) :
          F = ∑ u : Vertex 5, C (F.coeff (Finsupp.single u 1)) * X u := by
        ext s; rw [coeff_sum]
        by_cases h1 : s.sum (fun _ e ↦ e) = 1
        · obtain ⟨u, rfl⟩ : ∃ u : Vertex 5, s = Finsupp.single u 1 := by
            have hne : s ≠ 0 := fun h0 ↦ by simp [h0] at h1
            obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hne
            have hpos : 1 ≤ s u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
            have hle : s u ≤ 1 := by
              have := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hu
              have : ∑ w ∈ s.support, s w = s.sum (fun _ e ↦ e) := rfl; omega
            refine ⟨u, ?_⟩; ext w; by_cases hwu : w = u
            · subst hwu; simp; omega
            · rw [Finsupp.single_eq_of_ne hwu]
              by_contra hne'
              have hw_mem : w ∈ s.support := Finsupp.mem_support_iff.mpr hne'
              have hsum2 : s u + s w ≤ s.sum (fun _ e ↦ e) := by
                have hsub : ({u, w} : Finset (Vertex 5)) ⊆ s.support := by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl; exact hu; exact hw_mem
                have := Finset.sum_le_sum_of_subset (f := fun x ↦ s x) hsub
                rw [Finset.sum_pair (Ne.symm hwu)] at this; exact this
              have := Nat.pos_of_ne_zero hne'; omega
          rw [Finset.sum_eq_single u]
          · simp [coeff_C_mul, coeff_X]
          · intro w _ hwu; rw [coeff_C_mul, coeff_X, if_neg, mul_zero]
            intro h; have := congrArg (fun f : Vertex 5 →₀ ℕ ↦ f u) h; simp [hwu] at this
          · intro h'; exact absurd (Finset.mem_univ u) h'
        · have h0 : F.coeff s = 0 := by by_contra hne; exact h1 (isHomog_sum_eq_T hFh hne)
          rw [h0]; symm; refine Finset.sum_eq_zero fun u _ ↦ ?_
          rw [coeff_C_mul, coeff_X, if_neg (fun heq ↦ h1 (by rw [← heq]; simp)), mul_zero]
      have hF := hlin_form L34 hL34_hom
      have hc_other (u : Vertex 5) (h3 : u ≠ v5Init 3) (h4 : u ≠ v5Init 4) :
          L34.coeff (Finsupp.single u 1) = 0 := by
        let η1 : Vertex 5 → K := Pi.single (v5Init 2) 1
        let η2 : Vertex 5 → K := Pi.single (v5Init 2) 1 + Pi.single u 1
        have h1' : eval η1 L34 = 0 := hL34_van η1 (by simp [η1, Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 2),
          Pi.single_eq_of_ne (by decide : v5Init 4 ≠ v5Init 2)]) (by simp [η1, Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 2)])
        by_cases hu2 : u = v5Init 2
        · subst hu2
          rw [hF] at h1'; simp only [map_sum, map_mul, eval_C, eval_X, η1] at h1'
          rw [Finset.sum_eq_single (v5Init 2)] at h1'
          · simp at h1'; exact h1'
          · intro w _ hw; simp [Pi.single_eq_of_ne hw]
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · have h2' : eval η2 L34 = 0 := hL34_van η2
            (by simp [η2, Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 2),
              Pi.single_eq_of_ne (by decide : v5Init 4 ≠ v5Init 2),
              Pi.single_eq_of_ne h3.symm, Pi.single_eq_of_ne h4.symm])
            (by simp [η2, Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 2),
              Pi.single_eq_of_ne h3.symm, Pi.single_eq_of_ne (Ne.symm hu2)])
          have hsub : eval η2 L34 - eval η1 L34 = L34.coeff (Finsupp.single u 1) := by
            conv_lhs => rw [hF]
            simp only [map_sum, map_mul, eval_C, eval_X, η1, η2, Pi.add_apply, mul_add,
              Finset.sum_add_distrib, add_sub_cancel_left]
            rw [Finset.sum_eq_single u]
            · simp
            · intro w _ hw; simp [Pi.single_eq_of_ne hw]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          rw [h2', h1', sub_self] at hsub; exact hsub.symm
      have hc34 : L34.coeff (Finsupp.single (v5Init 3) 1) + L34.coeff (Finsupp.single (v5Init 4) 1) = 0 := by
        let η : Vertex 5 → K := Pi.single (v5Init 3) 1 + Pi.single (v5Init 4) 1
        have h1' : eval η L34 = 0 := hL34_van η
          (by simp [η, Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 4), Pi.single_eq_of_ne (by decide : v5Init 4 ≠ v5Init 3)])
          (by simp [η, Pi.single_eq_of_ne (by decide : v5Init 2 ≠ v5Init 3),
            Pi.single_eq_of_ne (by decide : v5Init 2 ≠ v5Init 4), Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 4)])
        conv_lhs at h1' => rw [hF]
        simp only [map_sum, map_mul, eval_C, eval_X] at h1'
        rw [← Finset.sum_subset (Finset.subset_univ ({v5Init 3, v5Init 4} : Finset (Vertex 5))) (fun u _ hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
          rw [hc_other u hu.1 hu.2, zero_mul])] at h1'
        rw [Finset.sum_pair (by decide : v5Init 3 ≠ v5Init 4)] at h1'
        simp [η, Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 4),
          Pi.single_eq_of_ne (by decide : v5Init 4 ≠ v5Init 3)] at h1'
        exact h1'
      conv_lhs => rw [hF]
      rw [← Finset.sum_subset (Finset.subset_univ ({v5Init 3, v5Init 4} : Finset (Vertex 5))) (fun u _ hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
        rw [hc_other u hu.1 hu.2, map_zero, zero_mul])]
      rw [Finset.sum_pair (by decide : v5Init 3 ≠ v5Init 4)]
      have h4 : L34.coeff (Finsupp.single (v5Init 4) 1) = -L34.coeff (Finsupp.single (v5Init 3) 1) :=
        eq_neg_of_add_eq_zero_right hc34
      rw [h4, map_neg]; ring
    set κ₁ := L01.coeff (Finsupp.single (v5Init 2) 1)
    set κ₂ := L34.coeff (Finsupp.single (v5Init 3) 1)
    rw [hL01_eq, hL34_eq] at hP5
    -- Evaluate `hP5` at `η_A := Pi.single (v5Init 2) 1 + Pi.single (v5Init 4) 2` and `η_B := Pi.single (v5Init 2) 2 + Pi.single (v5Init 4) 1`:
    have hκ1 : κ₁ = 0 := by
      have h1 := congrArg (MvPolynomial.eval (Pi.single (v5Init 2) (1 : K) + Pi.single (v5Init 4) 2)) hP5
      have h2 := congrArg (MvPolynomial.eval (Pi.single (v5Init 2) (2 : K) + Pi.single (v5Init 4) 1)) hP5
      simp only [map_add, map_sub, map_mul, map_pow, eval_C, eval_X, map_zero, Pi.add_apply,
        Pi.single_eq_same, Pi.single_eq_of_ne (by decide : v5Init 2 ≠ v5Init 4),
        Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 2),
        Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 4),
        Pi.single_eq_of_ne (by decide : v5Init 4 ≠ v5Init 2)] at h1 h2
      have h3 : (6 : K) * g 0 * κ₁ = 0 := by linear_combination 2 * h1 - h2
      exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) hg0)
    have hκ2 : κ₂ = 0 := by
      have h1 := congrArg (MvPolynomial.eval (Pi.single (v5Init 2) (1 : K) + Pi.single (v5Init 4) 2)) hP5
      simp only [hκ1, map_zero, zero_mul, mul_zero, zero_add, map_sub, map_mul, map_pow, eval_C,
        eval_X, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne (by decide : v5Init 2 ≠ v5Init 4),
        Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 2),
        Pi.single_eq_of_ne (by decide : v5Init 3 ≠ v5Init 4),
        Pi.single_eq_of_ne (by decide : v5Init 4 ≠ v5Init 2)] at h1
      have h3 : (-2 : K) * g 3 * κ₂ = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) hg3)
    intro η
    have h01 : eval η L01 = 0 := by rw [hL01_eq, hκ1, map_zero, zero_mul, map_zero]
    have h34 : eval η L34 = 0 := by rw [hL34_eq, hκ2, map_zero, zero_mul, map_zero]
    simp only [L01, L34, map_sub, eval_poleCSingPoly, sub_eq_zero] at h01 h34
    exact ⟨h01, h34⟩
  refine ⟨hc1_ne, hr_eq2, ⟨α, hα_ne, ?_⟩, hpoleC⟩
  rw [← hr_eq2]; exact hDr_pow

/-! ### Section 4: Master `{0, 3}` Reduction Theorem off `two03BadG` -/

set_option maxHeartbeats 800000 in
/-- **Master `{0, 3}` Closure & Reduction on `SingData Q` (off `two03BadG (g 0) (g 3)`):**
Combines `World2S2ZCertTwo03.two03_on_special_locus_of_s2ZClosureBlockedPerturbed` with
`false_of_two03_branch2_ne_zero` (ALL 7 nonzero Branch 2 subcases) and
`two03_branch1_r2_pin_and_poleC` (ALL Branch 1 subcases: closes `c 1 = 0 ∧ a 2 ≠ 0` and ALL `r ≥ 3`,
and pins `r = 2, c 1 ≠ 0` to `Dr = C α * (X (singV 1) - X (singV 2))^2` +
`poleCSing 0 = poleCSing 1 ∧ poleCSing 3 = poleCSing 4`)!

Discharges **765 of 768** `{0, 3}` supports at `r = 2` and **767 of 768** at `r ≥ 3` off
`two03BadG (g 0) (g 3)` unconditionally (zero `sorry`, zero `native_decide`, zero Lane `J_c`). -/
theorem two03_sing_reduction_off_badG [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    (hg0_ev : eval (splitProfX Q x) (pderiv (lagW3 0) Q) ≠ 0)
    (hg1_ev : eval (splitProfX Q x) (pderiv (lagW3 1) Q) = 0)
    (hg2_ev : eval (splitProfX Q x) (pderiv (lagW3 2) Q) = 0)
    (hg3_ev : eval (splitProfX Q x) (pderiv (lagW3 3) Q) ≠ 0)
    (hnotBad : ¬ two03BadG
      (-eval (splitProfX Q x) (pderiv (lagW3 0) Q) / eval x (allDegA Q))
      (-eval (splitProfX Q x) (pderiv (lagW3 3) Q) / eval x (allDegA Q))) :
    let c : Fin 4 → K := fun p ↦ -eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)
    let a : Fin 6 → K := fun r ↦ -eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    ((∀ p : Fin 4, c p = 0) ∧ (∀ k : Fin 6, a k = 0)) ∨
    (c 0 = 0 ∧ c 3 = 0 ∧ c 1 ≠ 0 ∧ c 1 + c 2 = 0 ∧
     a 0 = 0 ∧ a 1 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧
     r = 2 ∧ (∃ α : K, α ≠ 0 ∧ Dr = C α * (X (singV 1) - X (singV 2)) ^ 2) ∧
     (∀ η : Vertex 5 → K, poleCSing Q x 0 η = poleCSing Q x 1 η ∧
       poleCSing Q x 3 η = poleCSing Q x 4 η)) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  set c : Fin 4 → K := fun p ↦ -eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)
  set a : Fin 6 → K := fun r ↦ -eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)
  set g : Fin 4 → K := fun q ↦ -eval (splitProfX Q x) (pderiv (lagW3 q) Q) / eval x (allDegA Q)
  have hg0 : g 0 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg0_ev) hAx
  have hg1 : g 1 = 0 := by dsimp only [g]; rw [hg1_ev, neg_zero, zero_div]
  have hg2 : g 2 = 0 := by dsimp only [g]; rw [hg2_ev, neg_zero, zero_div]
  have hg3 : g 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg3_ev) hAx
  have hg_ne : g 0 ≠ g 3 := fun heq ↦ hnotBad (Or.inl heq)
  have hg_sum : g 0 + g 3 ≠ 0 := fun h0 ↦ hnotBad (Or.inr (Or.inl h0))
  have hg_cyc3 : g 0 ^ 2 + g 0 * g 3 + g 3 ^ 2 ≠ 0 := fun h0 ↦ hnotBad (Or.inr (Or.inr (Or.inl h0)))
  have hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx
  have hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 hW123
  have hcsum : c 0 + c 1 + c 2 + c 3 = 0 := sum_norm_w1_eq_zero_of_wronskian0 hMA h.hΔ h.hW0 hαx
  have hα' : eval ![x 1, x 2, x 3] (allDegAlpha Q) ≠ 0 := by
    have h : (![x 1, x 2, x 3] : Fin 3 → K) = midTriple x := _root_.funext fun i ↦ by fin_cases i <;> rfl
    rwa [h]
  have hN' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by
    have h : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := _root_.funext fun i ↦ by fin_cases i <;> rfl
    rwa [h]
  rcases two03_on_special_locus_of_s2ZClosureBlockedPerturbed h.hS2Z hα' hN' hg0 hg1 hg2 hg3 hW123 with
    hbad | ⟨hc0, hc3, ha0, ha1, ha3, ha4, ha5⟩ | ⟨hc1, hc2, ha0, ha2, ha5, ha14⟩
  · exact absurd hbad hnotBad
  · -- **Survivor Branch 1:**
    have hc12 : c 1 + c 2 = 0 := by linear_combination hcsum - hc0 - hc3
    by_cases hnz : c 1 ≠ 0 ∨ a 2 ≠ 0
    · obtain ⟨hc1_ne, hr2, hDr_ex, hpoleC⟩ := two03_branch1_r2_pin_and_poleC h hαx hAx hDr_ne
        (fun _ ↦ rfl) hG hc0 hc3 hc12 ha0 ha1 ha3 ha4 ha5 hg0 hg1 hg2 hg3 hg_ne hg_sum hg_cyc3 hnz
      exact Or.inr ⟨hc0, hc3, hc1_ne, hc12, ha0, ha1, ha3, ha4, ha5, hr2, hDr_ex, hpoleC⟩
    · push Not at hnz
      obtain ⟨hc1, ha2⟩ := hnz
      have hc2 : c 2 = 0 := by linear_combination hc12 - hc1
      refine Or.inl ⟨fun p ↦ ?_, fun k ↦ ?_⟩
      · fin_cases p
        · exact hc0
        · exact hc1
        · exact hc2
        · exact hc3
      · fin_cases k
        · exact ha0
        · exact ha1
        · exact ha2
        · exact ha3
        · exact ha4
        · exact ha5
  · -- **Survivor Branch 2:**
    have hc03 : c 0 + c 3 = 0 := by linear_combination hcsum - hc1 - hc2
    by_cases hnz : c 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 3 ≠ 0
    · exact absurd (false_of_two03_branch2_ne_zero h hαx hAx hG hc1 hc2 hc03 ha0 ha2 ha5 ha14
        hg0 hg1 hg2 hg3 hg_ne hg_sum hnz) (by exact id)
    · push Not at hnz
      obtain ⟨hc0, ha1, ha3⟩ := hnz
      have hc3 : c 3 = 0 := by linear_combination hc03 - hc0
      have ha4 : a 4 = 0 := ha14.symm.trans ha1
      refine Or.inl ⟨fun p ↦ ?_, fun k ↦ ?_⟩
      · fin_cases p
        · exact hc0
        · exact hc1
        · exact hc2
        · exact hc3
      · fin_cases k
        · exact ha0
        · exact ha1
        · exact ha2
        · exact ha3
        · exact ha4
        · exact ha5

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
