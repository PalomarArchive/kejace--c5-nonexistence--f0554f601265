/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine

/-!
# World II, Subcase S2, `Sing`: Certificate-Driven Closure of `{0, 2, 3}` (`World2S2ZCertHole1`)

Uses the unified pure-kernel certificate engine (`World2S2ZCertEngine`) to discharge EVERY
`(c, a, g)` gradient on the `|W₃| = 3` canonical orbit `{0, 2, 3}` (`g 1 = 0`, `g 0, g 2, g 3 ≠ 0`)
outside the exact 1-parameter algebraic locus
`c = 0 ∧ a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2`
directly from `S2ZClosureBlockedPerturbed Q` (`layB` `15D`).

In particular, this discharges ALL 767 generic non-`(0, 0)` supports of `{0, 2, 3}` (1,534 in the
`revDirPoly` orbit `{0, 2, 3} ∪ {0, 1, 3}`) in a single compact certificate-driven Lean module
(pure kernel `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`).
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

/-! ### Section 1: Fast `decide`-Checked Sparse Matrix-Vector & `surjBlock4` Helpers -/

/-- Purely combinatorial entry code of `tauMat (fun _ ↦ v) i r c`:
`none` = `0`, `some none` = `1`, `some (some s)` = `v s`. -/
private def tauEntryCode (i : Fin 5) (r : Fin 15) (c : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if c = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) c).map some

private theorem tauMat_const_eq_code (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (c : Fin 26) :
    tauMat (fun _ ↦ v) i r c =
      match tauEntryCode i r c with
      | none => 0
      | some none => 1
      | some (some s) => v s := by
  unfold tauMat tauEntryCode
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) c <;> rfl

/-- Sparse non-zero term template `(code, index_in_xs)` for row `r` of `tauMat · i` on `cols`. -/
private def tauTermListAux (i : Fin 5) (r : Fin 15) :
    Nat → List (Fin 26) → List (Option (Fin 15) × Nat)
  | _, [] => []
  | k, c :: cs =>
    match tauEntryCode i r c with
    | none => tauTermListAux i r (k + 1) cs
    | some code => (code, k) :: tauTermListAux i r (k + 1) cs

private def tauTermList (i : Fin 5) (r : Fin 15) (cols : List (Fin 26)) :
    List (Option (Fin 15) × Nat) :=
  tauTermListAux i r 0 cols

/-- Row lookup in an explicit sparse row-template table. -/
private def lookupSpec :
    List (Fin 15 × List (Option (Fin 15) × Nat)) → Fin 15 → List (Option (Fin 15) × Nat)
  | [], _ => []
  | (r₀, ts) :: rest, r => if r = r₀ then ts else lookupSpec rest r

/-- Zero-default list indexing in `K` (reduces definitionally on concrete indices). -/
private def getK : List K → Nat → K
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getK xs k

/-- Evaluate a sparse row template against gradient `v` and coefficient list `xs`. -/
private def evalTerms (v : Fin 15 → K) (xs : List K) : List (Option (Fin 15) × Nat) → K
  | [] => 0
  | (none, k) :: rest => getK xs k + evalTerms v xs rest
  | (some s, k) :: rest => v s * getK xs k + evalTerms v xs rest

private theorem tauMat_mulVec_sparseVec_terms_aux (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) :
    ∀ (k : Nat) (cols : List (Fin 26)) (xs ys : List K),
      cols.length = ys.length →
      (∀ m, getK xs (k + m) = getK ys m) →
      (tauMat (fun _ ↦ v) i *ᵥ sparseVec (cols.zip ys)) r =
        evalTerms v xs (tauTermListAux i r k cols)
  | _, [], _, [], _, _ => by
      simp [sparseVec_nil, tauTermListAux, evalTerms]
  | _, [], _, _ :: _, hlen, _ => nomatch hlen
  | _, _ :: _, _, [], hlen, _ => nomatch hlen
  | k, c :: cs, xs, y :: ys', hlen, hget => by
      have hlen' : cs.length = ys'.length := Nat.succ.inj hlen
      have hget' : ∀ m, getK xs ((k + 1) + m) = getK ys' m := fun m ↦ by
        have h := hget (m + 1)
        have hkm : k + (m + 1) = (k + 1) + m := by omega
        rw [← hkm, h]; rfl
      have h0 : getK xs k = y := by simpa [getK] using hget 0
      rw [List.zip_cons_cons, sparseVec_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one,
        Matrix.col_apply, tauMat_mulVec_sparseVec_terms_aux v i r (k + 1) cs xs ys' hlen' hget']
      rw [tauMat_const_eq_code, tauTermListAux]
      cases tauEntryCode i r c with
      | none => simp
      | some code =>
        cases code with
        | none => simp [evalTerms, h0]
        | some s => simp [evalTerms, h0, mul_comm]

private theorem tauMat_mulVec_sparseVec_eq_evalTerms (v : Fin 15 → K) (i : Fin 5)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (spec : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspec : ∀ r : Fin 15, tauTermList i r cols = lookupSpec spec r) (r : Fin 15) :
    (tauMat (fun _ ↦ v) i *ᵥ sparseVec (cols.zip xs)) r = evalTerms v xs (lookupSpec spec r) := by
  rw [← hspec r]
  exact tauMat_mulVec_sparseVec_terms_aux v i r 0 cols xs xs hlen (fun m ↦ by simp)

/-- Monotonicity of `kerImgClosure` in the surjective face set `S`. -/
theorem kerImgClosure_mono {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S₁ S₂ : Finset (Fin 5)} (hS : S₁ ⊆ S₂) :
    kerImgClosure S₁ Q b ≤ kerImgClosure S₂ Q b := by
  have hstep : ∀ n : ℕ, kerImgStep S₁ Q b n ≤ kerImgStep S₂ Q b n := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      simp only [kerImgStep]
      refine sup_le (ih.trans le_sup_left) ?_
      refine iSup_le fun i ↦ iSup_le fun hi ↦ iSup_le fun j ↦ iSup_le fun hj ↦ ?_
      refine le_trans ?_ (le_sup_right)
      refine le_trans ?_ (le_iSup_of_le i (le_iSup_of_le (hS hi)
        (le_iSup_of_le j (le_iSup_of_le (hS hj) le_rfl))))
      exact Submodule.map_mono (Submodule.comap_mono ih)
  intro w hw
  obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hw
  exact mem_kerImgClosure_iff.mpr ⟨n, hstep n hn⟩

/-- Single sparse lift step using `decide`-verified row templates `specJ` and `specI`. -/
private theorem lift_mem_of_spec {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {v : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ v) i *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (specJ specI : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspecJ : ∀ r : Fin 15, tauTermList j r cols = lookupSpec specJ r)
    (hspecI : ∀ r : Fin 15, tauTermList i r cols = lookupSpec specI r)
    {vj vi : Fin 15 → K}
    (hvj : embedV4 vj ∈ kerImgClosure S Q b)
    (heqj : ∀ r : Fin 15, evalTerms v xs (lookupSpec specJ r) = vj r)
    (heqi : ∀ r : Fin 15, evalTerms v xs (lookupSpec specI r) = vi r) :
    embedV4 vi ∈ kerImgClosure S Q b := by
  have hτj : tauUp Q b (embedV5 (sparseVec (cols.zip xs))) j = embedV4 vj := by
    rw [← embedV4_restrictV4 (tauUp_top Q b _ j), hG, restrictV5_embedV5]
    congr 1; funext r
    rw [tauMat_mulVec_sparseVec_eq_evalTerms v j cols xs hlen specJ hspecJ r, heqj r]
  have hτi : tauUp Q b (embedV5 (sparseVec (cols.zip xs))) i = embedV4 vi := by
    rw [← embedV4_restrictV4 (tauUp_top Q b _ i), hG, restrictV5_embedV5]
    congr 1; funext r
    rw [tauMat_mulVec_sparseVec_eq_evalTerms v i cols xs hlen specI hspecI r, heqi r]
  rw [← hτi]
  obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp (hτj.symm ▸ hvj)
  exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
    rw [kerImgStep]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨_, hn, rfl⟩))))⟩

/-- Pure kernel lift (`vj = 0`) using `decide`-verified row templates. -/
private theorem ker_lift_mem_of_spec {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {v : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ v) i *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (specJ specI : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspecJ : ∀ r : Fin 15, tauTermList j r cols = lookupSpec specJ r)
    (hspecI : ∀ r : Fin 15, tauTermList i r cols = lookupSpec specI r)
    {vi : Fin 15 → K}
    (heqj : ∀ r : Fin 15, evalTerms v xs (lookupSpec specJ r) = 0)
    (heqi : ∀ r : Fin 15, evalTerms v xs (lookupSpec specI r) = vi r) :
    embedV4 vi ∈ kerImgClosure S Q b :=
  lift_mem_of_spec hG hi hj cols xs hlen specJ specI hspecJ hspecI
    (by change embedV4 0 ∈ _; rw [embedV4_zero]; exact (kerImgClosure S Q b).zero_mem) heqj heqi

/-- Difference of two lifts `(τ_{i₁} - τ_{i₂}) η` from a common preimage `τ_j η = vj`. -/
private theorem lift_diff_mem_of_spec {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {v : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ v) i *ᵥ restrictV5 η)
    {i₁ i₂ j : Fin 5} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hj : j ∈ S)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (specJ spec₁ spec₂ : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspecJ : ∀ r : Fin 15, tauTermList j r cols = lookupSpec specJ r)
    (hspec₁ : ∀ r : Fin 15, tauTermList i₁ r cols = lookupSpec spec₁ r)
    (hspec₂ : ∀ r : Fin 15, tauTermList i₂ r cols = lookupSpec spec₂ r)
    {vj vd : Fin 15 → K}
    (hvj : embedV4 vj ∈ kerImgClosure S Q b)
    (heqj : ∀ r : Fin 15, evalTerms v xs (lookupSpec specJ r) = vj r)
    (heqd : ∀ r : Fin 15,
      evalTerms v xs (lookupSpec spec₁ r) - evalTerms v xs (lookupSpec spec₂ r) = vd r) :
    embedV4 vd ∈ kerImgClosure S Q b := by
  have h1 := lift_mem_of_spec hG hi₁ hj cols xs hlen specJ spec₁ hspecJ hspec₁ hvj heqj (fun _ ↦ rfl)
  have h2 := lift_mem_of_spec hG hi₂ hj cols xs hlen specJ spec₂ hspecJ hspec₂ hvj heqj (fun _ ↦ rfl)
  have hsub := (kerImgClosure S Q b).sub_mem h1 h2
  have heq : embedV4 vd =
      embedV4 (fun r ↦ evalTerms v xs (lookupSpec spec₁ r)) -
        embedV4 (fun r ↦ evalTerms v xs (lookupSpec spec₂ r)) := by
    have hneg : ∀ w : Fin 15 → K, embedV4 (-w) = -embedV4 w := fun w ↦ by
      rw [← neg_one_smul K w, embedV4_smul, neg_one_smul]
    rw [sub_eq_add_neg, ← hneg, ← embedV4_add]
    congr 1; funext r; simp only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, heqd r]
  rwa [heq]

private theorem embedV4_sub (u w : Fin 15 → K) : embedV4 (u - w) = embedV4 u - embedV4 w := by
  have hneg : embedV4 (-w) = -embedV4 w := by rw [← neg_one_smul K w, embedV4_smul, neg_one_smul]
  rw [sub_eq_add_neg, embedV4_add, hneg, sub_eq_add_neg]

private theorem single_mem_of_scale {E : Submodule K (Vertex 4 → K)} {r : Fin 15} {α : K}
    (hα : α ≠ 0) (hmem : embedV4 (sparseVec [(r, α)]) ∈ E) :
    (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ E := by
  have heq : α⁻¹ • embedV4 (sparseVec [(r, α)]) = Pi.single (v4Low r) 1 := by
    rw [← embedV4_smul, ← embedV4_single]
    congr 1; funext s
    simp only [Pi.smul_apply, smul_eq_mul, sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    by_cases hs : r = s
    · subst hs; simp [inv_mul_cancel₀ hα]
    · simp [hs]
  rw [← heq]
  exact E.smul_mem α⁻¹ hmem

private theorem embedV4_single_mem {E : Submodule K (Vertex 4 → K)} {r : Fin 15}
    (hmem : (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ E) (α : K) :
    embedV4 (sparseVec [(r, α)]) ∈ E := by
  have heq : embedV4 (sparseVec [(r, α)]) = α • Pi.single (v4Low r) (1 : K) := by
    rw [← embedV4_single, ← embedV4_smul]
    congr 1; funext s
    simp only [Pi.smul_apply, smul_eq_mul, sparseVec, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    by_cases hs : r = s
    · subst hs; simp
    · simp [hs]
  rw [heq]
  exact E.smul_mem α hmem

/-- Combinatorial `4 × 4` index table for `surjBlock4`. -/
private def surjCode4 (i : Fin 5) (cols : Fin 4 → Fin 15) (q k : Fin 4) : Option (Fin 15) :=
  tauW3Src (i.succAbove q) (tauW3Col i (cols k))

private theorem surjBlock4_const_apply (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tab : Fin 4 → Fin 4 → Option (Fin 15)) (htab : ∀ q k, surjCode4 i cols q k = tab q k)
    (q k : Fin 4) :
    surjBlock4 (fun _ ↦ v) i cols q k = (tab q k).elim 0 v := by
  unfold surjBlock4 surjCode4 at *
  rw [Matrix.of_apply, htab q k]

/-! ### Section 2: Surjectivity Certificates & Universal Pure-`g` Closures on `{0, 2, 3}` -/

private theorem surj_face0_n1 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 0 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4 0 ![11, 12, 13, 14] q k =
      ![![some 11, none, none, none], ![none, some 11, none, none],
        ![none, none, some 11, none], ![none, none, none, some 11]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 0 ![11, 12, 13, 14]).det = g 0 ^ 4 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_apply _ _ _ _ htab, cagVec]; ring
  rw [hdet]
  exact pow_ne_zero 4 hg0

private theorem surj_face3_n1 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 3 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4 3 ![11, 12, 13, 14] q k =
      ![![some 13, none, none, none], ![none, some 13, none, none],
        ![none, none, some 13, none], ![none, none, none, some 14]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![11, 12, 13, 14]).det = g 2 ^ 3 * g 3 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_apply _ _ _ _ htab, cagVec]; ring
  rw [hdet]
  exact mul_ne_zero (pow_ne_zero 3 hg2) hg3

private theorem surj_face4_n1 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg3 : g 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode4 4 ![11, 12, 13, 14] q k =
      ![![some 14, none, none, none], ![none, some 14, none, none],
        ![none, none, some 14, none], ![none, none, none, some 14]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![11, 12, 13, 14]).det = g 3 ^ 4 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_apply _ _ _ _ htab, cagVec]; ring
  rw [hdet]
  exact pow_ne_zero 4 hg3

private theorem surj_face2_of_a4 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (ha4 : a 4 ≠ 0) (hg2 : g 2 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![7, 9, 13, 14] ?_
  have htab : ∀ q k, surjCode4 2 ![7, 9, 13, 14] q k =
      ![![some 9, none, none, none], ![none, some 9, none, none],
        ![none, none, some 13, none], ![some 6, some 8, none, some 13]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![7, 9, 13, 14]).det = a 4 ^ 2 * g 2 ^ 2 := by
    rw [det_fin_four_ce]
    simp [surjBlock4_const_apply _ _ _ _ htab, cagVec]; ring
  rw [hdet]
  exact mul_ne_zero (pow_ne_zero 2 ha4) (pow_ne_zero 2 hg2)

set_option maxHeartbeats 800000 in
/-- Once all 10 `W₂ ∪ W₃` basis vectors (`r = 5..14`) lie in `kerImgClosure S Q b` (for `S ⊇ {0,3,4}`),
5 low-coordinate kernel lifts add `r = 0..4` and immediately contradict `S2ZClosureBlockedPerturbed Q`. -/
private theorem false_of_w23_subset_h1 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h0S : (0 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v)
    (hw23 : ∀ r : Fin 15, 5 ≤ r.1 →
      (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  set b := layB x₀ x₁ x₂ x₃
  set E := kerImgClosure S Q b
  have hmem_of_w23 (w : Fin 15 → K) (hw : ∀ r : Fin 15, r.1 < 5 → w r = 0) : embedV4 w ∈ E := by
    have heq : embedV4 w = ∑ r ∈ Finset.univ.filter (fun r : Fin 15 ↦ 5 ≤ r.1),
        w r • Pi.single (v4Low r) (1 : K) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [embedV4_top, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne (v4Low_ne_top r).symm]).symm
      · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
        rw [embedV4_v4Low, Finset.sum_apply]
        by_cases hs : 5 ≤ s.1
        · rw [Finset.sum_eq_single s]
          · simp
          · intro r _ hrs; simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩) h
        · rw [hw s (by omega)]
          exact (Finset.sum_eq_zero fun r hr ↦ by
            have hrs : r ≠ s := fun h ↦ hs (h ▸ (Finset.mem_filter.mp hr).2)
            simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]).symm
    rw [heq]
    exact Submodule.sum_mem _ fun r hr ↦ E.smul_mem _ (hw23 r (Finset.mem_filter.mp hr).2)
  have hlow_extract (r₀ : Fin 15) (hr₀ : r₀.1 < 5) (α : K) (hα0 : α ≠ 0) (w : Fin 15 → K)
      (hwE : embedV4 w ∈ E) (hw0 : w r₀ = α)
      (hw_other : ∀ r : Fin 15, r.1 < 5 → r ≠ r₀ → w r = 0) :
      (Pi.single (v4Low r₀) (1 : K) : Vertex 4 → K) ∈ E := by
    let rem : Fin 15 → K := fun r ↦ w r - sparseVec [(r₀, α)] r
    have hrem : embedV4 rem ∈ E := hmem_of_w23 rem fun r hr ↦ by
      dsimp only [rem, sparseVec]
      by_cases heq : r = r₀
      · subst heq; simp [hw0]
      · simp [hw_other r hr heq, Ne.symm heq]
    have hsp : embedV4 (sparseVec [(r₀, α)]) ∈ E := by
      have hdiff : embedV4 (sparseVec [(r₀, α)]) = embedV4 w - embedV4 rem := by
        rw [← embedV4_sub]; congr 1; funext r; dsimp only [Pi.sub_apply, rem]; ring
      rw [hdiff]; exact E.sub_mem hwE hrem
    exact single_mem_of_scale hα0 hsp
  -- r = 0: 0 ← 4, cols = [1, 16, 17, 19], xs = [g 3, -c 0, -c 0, -c 0]
  have he0 : (Pi.single (v4Low 0) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec hG h0S h4S [1, 16, 17, 19] [g 3, -c 0, -c 0, -c 0] rfl
      [(12, [(some 1, 0), (some 14, 3)]), (13, [(some 1, 0), (some 14, 2)]),
       (14, [(some 1, 0), (some 14, 1)])]
      [(0, [(none, 0)]), (7, [(none, 3)]), (9, [(none, 2)]), (10, [(none, 1)]),
       (11, [(some 1, 0), (some 14, 3)]), (12, [(some 1, 0), (some 14, 2)]),
       (13, [(some 1, 0), (some 14, 1)]),
       (14, [(some 1, 0), (some 14, 1), (some 13, 2), (some 12, 3)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_extract 0 (by omega) (g 3) hg3 _ hv (by simp [lookupSpec, evalTerms, getK])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (dsimp only at hr; omega)
          | (dsimp only at hne; exact absurd rfl hne)
          | simp [lookupSpec, evalTerms])
  -- r = 1: 4 ← 3, cols = [9, 18, 20], xs = [g 2, -a 3, -a 3]
  have he1 : (Pi.single (v4Low 1) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec hG h4S h3S [9, 18, 20] [g 2, -a 3, -a 3] rfl
      [(12, [(some 8, 0), (some 13, 2)]), (13, [(some 8, 0), (some 13, 1)])]
      [(1, [(none, 0)]), (9, [(none, 2)]), (10, [(none, 1)]),
       (12, [(some 8, 0), (some 13, 2)]), (13, [(some 8, 0), (some 13, 1)]),
       (14, [(some 8, 0), (some 13, 1), (some 12, 2)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_extract 1 (by omega) (g 2) hg2 _ hv (by simp [lookupSpec, evalTerms, getK])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (dsimp only at hr; omega)
          | (dsimp only at hne; exact absurd rfl hne)
          | simp [lookupSpec, evalTerms])
  -- r = 2: 4 ← 0, cols = [12, 23, 24], xs = [g 0, -a 1, -a 1]
  have he2 : (Pi.single (v4Low 2) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec hG h4S h0S [12, 23, 24] [g 0, -a 1, -a 1] rfl
      [(12, [(some 6, 0), (some 11, 2)]), (13, [(some 6, 0), (some 11, 1)])]
      [(2, [(none, 0)]), (6, [(none, 2)]), (7, [(none, 1)]),
       (11, [(some 8, 0), (some 13, 1), (some 12, 2)]),
       (13, [(some 6, 0), (some 11, 2)]), (14, [(some 6, 0), (some 11, 1)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_extract 2 (by omega) (g 0) hg0 _ hv (by simp [lookupSpec, evalTerms, getK])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (dsimp only at hr; omega)
          | (dsimp only at hne; exact absurd rfl hne)
          | simp [lookupSpec, evalTerms])
  -- r = 3: 3 ← 0, cols = [13, 22, 25], xs = [g 0, -a 0, -a 2]
  have he3 : (Pi.single (v4Low 3) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec hG h3S h0S [13, 22, 25] [g 0, -a 0, -a 2] rfl
      [(11, [(some 7, 0), (some 11, 2)]), (14, [(some 5, 0), (some 11, 1)])]
      [(3, [(none, 0)]), (5, [(none, 2)]), (7, [(none, 1)]),
       (11, [(some 7, 0), (some 14, 1), (some 11, 2)]),
       (12, [(some 7, 0), (some 11, 2)]), (14, [(some 5, 0), (some 11, 1)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_extract 3 (by omega) (g 0) hg0 _ hv (by simp [lookupSpec, evalTerms, getK])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (dsimp only at hr; omega)
          | (dsimp only at hne; exact absurd rfl hne)
          | simp [lookupSpec, evalTerms])
  -- r = 4: 3 ← 0, cols = [15, 24, 25], xs = [g 0, -a 0, -a 0]
  have he4 : (Pi.single (v4Low 4) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec hG h3S h0S [15, 24, 25] [g 0, -a 0, -a 0] rfl
      [(11, [(some 5, 0), (some 11, 2)]), (12, [(some 5, 0), (some 11, 1)])]
      [(4, [(none, 0)]), (5, [(none, 2)]), (6, [(none, 1)]),
       (11, [(some 5, 0), (some 12, 1), (some 11, 2)]),
       (12, [(some 5, 0), (some 11, 2)]), (13, [(some 5, 0), (some 11, 1)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_extract 4 (by omega) (g 0) hg0 _ hv (by simp [lookupSpec, evalTerms, getK])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (dsimp only at hr; omega)
          | (dsimp only at hne; exact absurd rfl hne)
          | simp [lookupSpec, evalTerms])
  have hall (r : Fin 15) : (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ E := by
    by_cases hr : 5 ≤ r.1
    · exact hw23 r hr
    · fin_cases r <;> first
        | exact he0 | exact he1 | exact he2 | exact he3 | exact he4
        | (dsimp only at hr; omega)
  refine (hP.1.1 x₀ x₁ x₂ x₃ hα hN S hSURJ).1 fun w hw_top ↦ ?_
  have hw_eq : w = ∑ r : Fin 15, w (v4Low r) • Pi.single (v4Low r) (1 : K) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [hw_top, Finset.sum_apply]
      exact (Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne (v4Low_ne_top r).symm]).symm
    · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
      rw [Finset.sum_apply, Finset.sum_eq_single s]
      · simp
      · intro r _ hrs; simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]
      · intro h; exact absurd (Finset.mem_univ s) h
  rw [hw_eq]
  exact Submodule.sum_mem _ fun r _ ↦ E.smul_mem _ (hall r)

/-- Having `e_{11}` (`lagW3 0`) in `kerImgClosure S Q b` generates all 10 `W₂ ∪ W₃` basis vectors
via 9 pure-`g` lifts, yielding `False`. -/
private theorem false_of_e11_mem_h1 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 = 0) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h0S : (0 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v)
    (he11 : (Pi.single (v4Low 11) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  set E := kerImgClosure S Q (layB x₀ x₁ x₂ x₃)
  have he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈ E := by
    refine single_mem_of_scale hg0 (lift_mem_of_spec hG h0S h3S [23] [1] rfl
      [(11, [(some 13, 0)])] [(13, [(some 11, 0)])] (by decide) (by decide)
      (embedV4_single_mem he11 (g 2))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec]))
  have he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ E := by
    refine single_mem_of_scale hg0 (lift_mem_of_spec hG h0S h4S [22] [1] rfl
      [(11, [(some 14, 0)])] [(14, [(some 11, 0)])] (by decide) (by decide)
      (embedV4_single_mem he11 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec]))
  have he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_spec hG h3S h4S [22] [1] rfl
      [(11, [(some 14, 0)])] [(7, [(none, 0)]), (11, [(some 14, 0)]), (14, [(some 11, 0)])]
      (by decide) (by decide) (embedV4_single_mem he11 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec] <;> ring)
      (vi := sparseVec [(7, 1), (11, g 3), (14, g 0)])
    have hsp : embedV4 (sparseVec [(7, (1 : K))]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(7, (1 : K))]) =
          embedV4 (sparseVec [(7, 1), (11, g 3), (14, g 0)]) -
            g 3 • Pi.single (v4Low 11) 1 - g 0 • Pi.single (v4Low 14) 1 := by
        rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
          ← embedV4_sub, ← embedV4_sub]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem (E.sub_mem hv (E.smul_mem _ he11)) (E.smul_mem _ he14)
    exact single_mem_of_scale one_ne_zero hsp
  have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E := by
    refine single_mem_of_scale hg0 (lift_diff_mem_of_spec hG h3S h4S h0S [19, 25] [g 0, -g 3] rfl
      [(7, [(none, 0)]), (11, [(some 14, 0), (some 11, 1)]), (14, [(some 12, 0)])]
      [(5, [(none, 1)]), (9, [(none, 0)]), (11, [(some 11, 1)]),
       (12, [(some 14, 0), (some 11, 1)]), (14, [(some 12, 0)])]
      [(5, [(none, 1)]), (11, [(some 11, 1)]), (12, [(some 14, 0), (some 11, 1)])]
      (by decide) (by decide) (by decide) (embedV4_single_mem he7 (g 0))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring))
  have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_spec hG h4S h0S [17, 22, 24] [g 0, -g 2, -g 3] rfl
      [(9, [(none, 0)]), (12, [(some 14, 0), (some 11, 2)]), (14, [(some 13, 0), (some 11, 1)])]
      [(6, [(none, 2)]), (11, [(some 14, 1), (some 12, 2)]), (13, [(some 14, 0), (some 11, 2)])]
      (by decide) (by decide) (embedV4_single_mem he9 (g 0))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (vi := sparseVec [(6, -g 3), (11, -g 2 * g 3)])
    have hsp : embedV4 (sparseVec [(6, -g 3)]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(6, -g 3)]) =
          embedV4 (sparseVec [(6, -g 3), (11, -g 2 * g 3)]) +
            (g 2 * g 3) • Pi.single (v4Low 11) 1 := by
        rw [← embedV4_single, ← embedV4_smul, ← embedV4_add]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.add_mem hv (E.smul_mem _ he11)
    exact single_mem_of_scale (neg_ne_zero.mpr hg3) hsp
  have he10 : (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_spec hG h3S h4S [17] [1] rfl
      [(13, [(some 14, 0)])] [(10, [(none, 0)]), (13, [(some 14, 0)]), (14, [(some 13, 0)])]
      (by decide) (by decide) (embedV4_single_mem he13 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec] <;> ring)
      (vi := sparseVec [(10, 1), (13, g 3), (14, g 2)])
    have hsp : embedV4 (sparseVec [(10, (1 : K))]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(10, (1 : K))]) =
          embedV4 (sparseVec [(10, 1), (13, g 3), (14, g 2)]) -
            g 3 • Pi.single (v4Low 13) 1 - g 2 • Pi.single (v4Low 14) 1 := by
        rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
          ← embedV4_sub, ← embedV4_sub]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem (E.sub_mem hv (E.smul_mem _ he13)) (E.smul_mem _ he14)
    exact single_mem_of_scale one_ne_zero hsp
  have he12 : (Pi.single (v4Low 12) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_spec hG h0S h4S [17] [1] rfl
      [(13, [(some 14, 0)])] [(9, [(none, 0)]), (12, [(some 14, 0)]), (14, [(some 13, 0)])]
      (by decide) (by decide) (embedV4_single_mem he13 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec] <;> ring)
      (vi := sparseVec [(9, 1), (12, g 3), (14, g 2)])
    have hsp : embedV4 (sparseVec [(12, g 3)]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(12, g 3)]) =
          embedV4 (sparseVec [(9, 1), (12, g 3), (14, g 2)]) -
            Pi.single (v4Low 9) 1 - g 2 • Pi.single (v4Low 14) 1 := by
        rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_sub, ← embedV4_sub]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem (E.sub_mem hv he9) (E.smul_mem _ he14)
    exact single_mem_of_scale hg3 hsp
  have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_spec hG h0S h3S [18] [1] rfl
      [(13, [(some 13, 0)])] [(8, [(none, 0)]), (12, [(some 13, 0)]), (13, [(some 13, 0)])]
      (by decide) (by decide) (embedV4_single_mem he13 (g 2))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec] <;> ring)
      (vi := sparseVec [(8, 1), (12, g 2), (13, g 2)])
    have hsp : embedV4 (sparseVec [(8, (1 : K))]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(8, (1 : K))]) =
          embedV4 (sparseVec [(8, 1), (12, g 2), (13, g 2)]) -
            g 2 • Pi.single (v4Low 12) 1 - g 2 • Pi.single (v4Low 13) 1 := by
        rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
          ← embedV4_sub, ← embedV4_sub]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem (E.sub_mem hv (E.smul_mem _ he12)) (E.smul_mem _ he13)
    exact single_mem_of_scale one_ne_zero hsp
  have he5 : (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_spec hG h3S h0S [25] [1] rfl
      [(11, [(some 11, 0)])] [(5, [(none, 0)]), (11, [(some 11, 0)]), (12, [(some 11, 0)])]
      (by decide) (by decide) (embedV4_single_mem he11 (g 0))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec] <;> ring)
      (vi := sparseVec [(5, 1), (11, g 0), (12, g 0)])
    have hsp : embedV4 (sparseVec [(5, (1 : K))]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(5, (1 : K))]) =
          embedV4 (sparseVec [(5, 1), (11, g 0), (12, g 0)]) -
            g 0 • Pi.single (v4Low 11) 1 - g 0 • Pi.single (v4Low 12) 1 := by
        rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
          ← embedV4_sub, ← embedV4_sub]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem (E.sub_mem hv (E.smul_mem _ he11)) (E.smul_mem _ he12)
    exact single_mem_of_scale one_ne_zero hsp
  refine false_of_w23_subset_h1 hP hα hN hG hg0 hg2 hg3 h0S h3S h4S hSURJ fun r hr ↦ ?_
  fin_cases r <;> first
    | (dsimp only at hr; omega) | exact he5 | exact he6 | exact he7 | exact he8 | exact he9
    | exact he10 | exact he11 | exact he12 | exact he13 | exact he14

/-- Having `e_{14}` (`lagW3 3`) in `kerImgClosure S Q b` gives `e_{11} ∈ E`, hence `False`. -/
private theorem false_of_e14_mem_h1 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 = 0) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h0S : (0 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v)
    (he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  have he11 : (Pi.single (v4Low 11) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) :=
    single_mem_of_scale hg3 (lift_mem_of_spec hG h4S h0S [22] [1] rfl
      [(14, [(some 11, 0)])] [(11, [(some 14, 0)])] (by decide) (by decide)
      (embedV4_single_mem he14 (g 0))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec]))
  exact false_of_e11_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ he11

/-- The canonical 10-coordinate hyperplane covector on `W₂ ∪ W₃` for `{0, 2, 3}`. -/
private def uCov10H1 (g : Fin 4 → K) (w : Fin 15 → K) : K :=
  -g 0 * g 2 * w 6 - g 0 * g 3 * w 7 - g 2 * g 3 * w 10 + g 0 * w 11 + g 2 * w 13 + g 3 * w 14

set_option maxHeartbeats 800000 in
/-- Having `e_5` (`w2V 0`) in `kerImgClosure S Q b` generates the entire 9-dimensional hyperplane
`ker(uCov10H1 g) ∩ (W₂ ∪ W₃)` via 8 pure-`g` lifts. -/
private theorem ker_uCov_mem_of_e5_mem_h1 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 = 0) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h0S : (0 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (he5 : (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b) :
    ∀ w : Fin 15 → K, (∀ r : Fin 15, r.1 < 5 → w r = 0) → uCov10H1 g w = 0 →
      embedV4 w ∈ kerImgClosure S Q b := by
  set E := kerImgClosure S Q b
  have hb0 : embedV4 (sparseVec [(5, (1 : K))]) ∈ E := embedV4_single_mem he5 1
  -- b1 = e_8: 3 ← 0, [21], [1]
  have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scale one_ne_zero (lift_mem_of_spec hG h3S h0S [21] [1] rfl
      [(5, [(none, 0)]), (11, [(some 12, 0)]), (12, [(some 12, 0)])]
      [(8, [(none, 0)]), (12, [(some 12, 0)]), (13, [(some 12, 0)])] (by decide) (by decide)
      hb0
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1]))
  -- b2 = e_6 + g 2 • e_{11}: 3 ← 0, [18, 23, 24], [g 0, -g 2, -g 2]
  have hb2_sc : embedV4 (sparseVec [(6, -g 2), (11, -(g 2 ^ 2))]) ∈ E :=
    lift_mem_of_spec hG h3S h0S [18, 23, 24] [g 0, -g 2, -g 2] rfl
      [(8, [(none, 0)]), (12, [(some 13, 0), (some 11, 2)]), (13, [(some 13, 0), (some 11, 1)])]
      [(6, [(none, 2)]), (11, [(some 13, 1), (some 12, 2)]), (13, [(some 13, 0), (some 11, 2)])]
      (by decide) (by decide) (embedV4_single_mem he8 (g 0))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
  have hb2 : embedV4 (sparseVec [(6, 1), (11, g 2)]) ∈ E := by
    have heq : embedV4 (sparseVec [(6, 1), (11, g 2)]) =
        (-g 2)⁻¹ • embedV4 (sparseVec [(6, -g 2), (11, -(g 2 ^ 2))]) := by
      rw [← embedV4_smul]; congr 1; funext r
      fin_cases r <;> simp [sparseVec] <;> field_simp [hg2] <;> ring
    rw [heq]; exact E.smul_mem _ hb2_sc
  -- b3_raw = -g 0 • e_6 - g 0^2 • e_{13}: 0 ← 3, [20, 23, 25], [-g 0, -g 0, g 2]
  have hb3_raw : embedV4 (sparseVec [(6, -g 0), (13, -(g 0 ^ 2))]) ∈ E :=
    lift_mem_of_spec hG h0S h3S [20, 23, 25] [-g 0, -g 0, g 2] rfl
      [(5, [(none, 2)]), (11, [(some 13, 1), (some 11, 2)]), (12, [(some 13, 0), (some 11, 2)])]
      [(6, [(none, 0)]), (11, [(some 13, 0), (some 11, 2)]), (13, [(some 12, 0), (some 11, 1)])]
      (by decide) (by decide) (embedV4_single_mem he5 (g 2))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
  have hb3 : embedV4 (sparseVec [(11, g 2), (13, -g 0)]) ∈ E := by
    have heq : embedV4 (sparseVec [(11, g 2), (13, -g 0)]) =
        embedV4 (sparseVec [(6, 1), (11, g 2)]) +
          (g 0)⁻¹ • embedV4 (sparseVec [(6, -g 0), (13, -(g 0 ^ 2))]) := by
      rw [← embedV4_smul, ← embedV4_add]; congr 1; funext r
      fin_cases r <;> simp [sparseVec] <;> field_simp [hg0] <;> ring
    rw [heq]; exact E.add_mem hb2 (E.smul_mem _ hb3_raw)
  -- b4 = e_{12}: 0 ← 3, [24], [-g 0]
  have he12 : (Pi.single (v4Low 12) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scale (neg_ne_zero.mpr (pow_ne_zero 2 hg0))
      (lift_mem_of_spec hG h0S h3S [24] [-g 0] rfl
        [(6, [(none, 0)]), (11, [(some 12, 0)]), (13, [(some 11, 0)])]
        [(12, [(some 11, 0)])] (by decide) (by decide) hb3_raw
        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring))
  -- b5a = -g 0 • e_7 - g 0^2 • e_{14}: 0 ← 4, [19, 22, 25], [-g 0, -g 0, g 3]
  have hb5a : embedV4 (sparseVec [(7, -g 0), (14, -(g 0 ^ 2))]) ∈ E :=
    lift_mem_of_spec hG h0S h4S [19, 22, 25] [-g 0, -g 0, g 3] rfl
      [(5, [(none, 2)]), (11, [(some 14, 1), (some 11, 2)]), (12, [(some 14, 0), (some 11, 2)])]
      [(7, [(none, 0)]), (11, [(some 14, 0), (some 11, 2)]), (14, [(some 12, 0), (some 11, 1)])]
      (by decide) (by decide) (embedV4_single_mem he5 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
  -- b5b = g 3 • e_5 - g 0 • e_7 - g 0 • e_9 - g 0^2 • e_{14}: 3 ← 4, [19, 22, 25], [-g 0, -g 0, g 3]
  have hb5b : embedV4 (sparseVec [(5, g 3), (7, -g 0), (9, -g 0), (14, -(g 0 ^ 2))]) ∈ E :=
    lift_mem_of_spec hG h3S h4S [19, 22, 25] [-g 0, -g 0, g 3] rfl
      [(5, [(none, 2)]), (11, [(some 14, 1), (some 11, 2)]), (12, [(some 14, 0), (some 11, 2)])]
      [(5, [(none, 2)]), (7, [(none, 1)]), (9, [(none, 0)]),
       (11, [(some 14, 1), (some 11, 2)]), (12, [(some 14, 0), (some 11, 2)]),
       (14, [(some 12, 0), (some 11, 1)])]
      (by decide) (by decide) (embedV4_single_mem he5 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
  have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E := by
    have hsp : embedV4 (sparseVec [(9, -g 0)]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(9, -g 0)]) =
          embedV4 (sparseVec [(5, g 3), (7, -g 0), (9, -g 0), (14, -(g 0 ^ 2))]) -
            embedV4 (sparseVec [(7, -g 0), (14, -(g 0 ^ 2))]) -
            g 3 • Pi.single (v4Low 5) 1 := by
        rw [← embedV4_single, ← embedV4_smul, ← embedV4_sub, ← embedV4_sub]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem (E.sub_mem hb5b hb5a) (E.smul_mem _ he5)
    exact single_mem_of_scale (neg_ne_zero.mpr hg0) hsp
  -- b6_raw = g 0^2 * g 3 • e_{13} - g 0^2 * g 2 • e_{14}: 0 ← 3, [22, 23], [-g 0 * g 2, g 0 * g 3]
  have hb6_in : embedV4 (sparseVec [(7, -g 0 * g 2), (14, -(g 0 ^ 2) * g 2)]) ∈ E := by
    have heq : embedV4 (sparseVec [(7, -g 0 * g 2), (14, -(g 0 ^ 2) * g 2)]) =
        g 2 • embedV4 (sparseVec [(7, -g 0), (14, -(g 0 ^ 2))]) := by
      rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [heq]; exact E.smul_mem _ hb5a
  have hb6_raw : embedV4 (sparseVec [(13, g 0 ^ 2 * g 3), (14, -(g 0 ^ 2) * g 2)]) ∈ E :=
    lift_mem_of_spec hG h0S h3S [22, 23] [-g 0 * g 2, g 0 * g 3] rfl
      [(7, [(none, 0)]), (11, [(some 14, 0), (some 13, 1)]), (14, [(some 11, 0)])]
      [(13, [(some 11, 1)]), (14, [(some 11, 0)])] (by decide) (by decide) hb6_in
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
  have hb6 : embedV4 (sparseVec [(11, g 3), (14, -g 0)]) ∈ E := by
    have heq : embedV4 (sparseVec [(11, g 3), (14, -g 0)]) =
        (g 3 / g 2) • embedV4 (sparseVec [(11, g 2), (13, -g 0)]) +
          (g 0 * g 2)⁻¹ • embedV4 (sparseVec [(13, g 0 ^ 2 * g 3), (14, -(g 0 ^ 2) * g 2)]) := by
      rw [← embedV4_smul, ← embedV4_smul, ← embedV4_add]; congr 1; funext r
      fin_cases r <;> simp [sparseVec] <;> field_simp [hg0, hg2] <;> ring
    rw [heq]; exact E.add_mem (E.smul_mem _ hb3) (E.smul_mem _ hb6_raw)
  have hb7 : embedV4 (sparseVec [(7, 1), (11, g 3)]) ∈ E := by
    have heq : embedV4 (sparseVec [(7, 1), (11, g 3)]) =
        embedV4 (sparseVec [(11, g 3), (14, -g 0)]) -
          (g 0)⁻¹ • embedV4 (sparseVec [(7, -g 0), (14, -(g 0 ^ 2))]) := by
      rw [← embedV4_smul, ← embedV4_sub]; congr 1; funext r
      fin_cases r <;> simp [sparseVec] <;> field_simp [hg0] <;> ring
    rw [heq]; exact E.sub_mem hb6 (E.smul_mem _ hb5a)
  -- b8_raw = -g 2 • e_6 - g 2 • e_7 + g 0 • e_{10} - g 2^2 • e_{11}: 4 ← 0, [18, 23, 24], [g 0, -g 2, -g 2]
  have hb8_raw : embedV4 (sparseVec [(6, -g 2), (7, -g 2), (10, g 0), (11, -(g 2 ^ 2))]) ∈ E :=
    lift_mem_of_spec hG h4S h0S [18, 23, 24] [g 0, -g 2, -g 2] rfl
      [(8, [(none, 0)]), (12, [(some 13, 0), (some 11, 2)]), (13, [(some 13, 0), (some 11, 1)])]
      [(6, [(none, 2)]), (7, [(none, 1)]), (10, [(none, 0)]),
       (11, [(some 13, 1), (some 12, 2)]), (13, [(some 13, 0), (some 11, 2)]),
       (14, [(some 13, 0), (some 11, 1)])] (by decide) (by decide) (embedV4_single_mem he8 (g 0))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
  have hb8 : embedV4 (sparseVec [(10, g 0), (11, g 2 * g 3)]) ∈ E := by
    have heq : embedV4 (sparseVec [(10, g 0), (11, g 2 * g 3)]) =
        embedV4 (sparseVec [(6, -g 2), (7, -g 2), (10, g 0), (11, -(g 2 ^ 2))]) +
          g 2 • embedV4 (sparseVec [(6, 1), (11, g 2)]) +
          g 2 • embedV4 (sparseVec [(7, 1), (11, g 3)]) := by
      rw [← embedV4_smul, ← embedV4_smul, ← embedV4_add, ← embedV4_add]
      congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [heq]; exact E.add_mem (E.add_mem hb8_raw (E.smul_mem _ hb2)) (E.smul_mem _ hb7)
  -- Express any `w` supported on `5..14` with `uCov10H1 g w = 0` as a linear combination of the 9 basis vectors!
  intro w hw_low huc
  have hcomb : embedV4 w =
      w 5 • Pi.single (v4Low 5) 1 +
      w 8 • Pi.single (v4Low 8) 1 +
      w 9 • Pi.single (v4Low 9) 1 +
      w 12 • Pi.single (v4Low 12) 1 +
      w 6 • embedV4 (sparseVec [(6, 1), (11, g 2)]) +
      w 7 • embedV4 (sparseVec [(7, 1), (11, g 3)]) +
      (w 10 / g 0) • embedV4 (sparseVec [(10, g 0), (11, g 2 * g 3)]) +
      (-w 13 / g 0) • embedV4 (sparseVec [(11, g 2), (13, -g 0)]) +
      (-w 14 / g 0) • embedV4 (sparseVec [(11, g 3), (14, -g 0)]) := by
    rw [← embedV4_single, ← embedV4_single, ← embedV4_single, ← embedV4_single]
    simp only [← embedV4_smul, ← embedV4_add]
    congr 1; funext r
    unfold uCov10H1 at huc
    fin_cases r <;> first
      | (simp [sparseVec, hw_low 0 (by decide), hw_low 1 (by decide), hw_low 2 (by decide),
          hw_low 3 (by decide), hw_low 4 (by decide)]; done)
      | (simp [sparseVec]; field_simp [hg0]; done)
      | (simp [sparseVec]; field_simp [hg0]; ring; done)
      | (simp [sparseVec]; field_simp [hg0];
          change w 11 * g 0 = _; linear_combination huc)
  rw [hcomb]
  exact E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem
    (E.smul_mem _ he5) (E.smul_mem _ he8)) (E.smul_mem _ he9)) (E.smul_mem _ he12))
    (E.smul_mem _ hb2)) (E.smul_mem _ hb7)) (E.smul_mem _ hb8)) (E.smul_mem _ hb3))
    (E.smul_mem _ hb6)

/-- Having `e_9` (`w2V 4`) in `kerImgClosure S Q b` gives `e_5 ∈ E`, hence `ker(uCov10H1 g) ⊆ E`. -/
private theorem ker_uCov_mem_of_e9_mem_h1 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 = 0) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h0S : (0 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b) :
    ∀ w : Fin 15 → K, (∀ r : Fin 15, r.1 < 5 → w r = 0) → uCov10H1 g w = 0 →
      embedV4 w ∈ kerImgClosure S Q b := by
  set E := kerImgClosure S Q b
  have hv1 : embedV4 (sparseVec [(6, -g 3), (11, -g 2 * g 3)]) ∈ E :=
    lift_mem_of_spec hG h4S h0S [17, 22, 24] [g 0, -g 2, -g 3] rfl
      [(9, [(none, 0)]), (12, [(some 14, 0), (some 11, 2)]), (14, [(some 13, 0), (some 11, 1)])]
      [(6, [(none, 2)]), (11, [(some 14, 1), (some 12, 2)]), (13, [(some 14, 0), (some 11, 2)])]
      (by decide) (by decide) (embedV4_single_mem he9 (g 0))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
  have hv1' : embedV4 (sparseVec [(6, -g 2), (11, -(g 2 ^ 2))]) ∈ E := by
    have heq : embedV4 (sparseVec [(6, -g 2), (11, -(g 2 ^ 2))]) =
        (g 2 / g 3) • embedV4 (sparseVec [(6, -g 3), (11, -g 2 * g 3)]) := by
      rw [← embedV4_smul]; congr 1; funext r
      fin_cases r <;> simp [sparseVec] <;> field_simp [hg3] <;> ring
    rw [heq]; exact E.smul_mem _ hv1
  have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scale hg0 (lift_mem_of_spec hG h0S h3S [18, 23, 24] [g 0, -g 2, -g 2] rfl
      [(6, [(none, 2)]), (11, [(some 13, 1), (some 12, 2)]), (13, [(some 13, 0), (some 11, 2)])]
      [(8, [(none, 0)]), (12, [(some 13, 0), (some 11, 2)]), (13, [(some 13, 0), (some 11, 1)])]
      (by decide) (by decide) hv1'
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring))
  have he5 : (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scale one_ne_zero (lift_mem_of_spec hG h0S h3S [21] [1] rfl
      [(8, [(none, 0)]), (12, [(some 12, 0)]), (13, [(some 12, 0)])]
      [(5, [(none, 0)]), (11, [(some 12, 0)]), (12, [(some 12, 0)])] (by decide) (by decide)
      (embedV4_single_mem he8 1)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1]))
  exact ker_uCov_mem_of_e5_mem_h1 hG hg1 hg0 hg2 hg3 h0S h3S h4S he5

/-- Once `ker(uCov10H1 g) ∩ (W₂ ∪ W₃) ⊆ E`, ANY vector `w` supported on `5..14` in `E` with
`uCov10H1 g w ≠ 0` yields `e_{11} ∈ E`, hence `False`. -/
private theorem false_of_ker_uCov_and_out_h1 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 = 0) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h0S : (0 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v)
    (hker : ∀ w : Fin 15 → K, (∀ r : Fin 15, r.1 < 5 → w r = 0) → uCov10H1 g w = 0 →
      embedV4 w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃))
    {w : Fin 15 → K} (hwE : embedV4 w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃))
    (hw_low : ∀ r : Fin 15, r.1 < 5 → w r = 0) (huc : uCov10H1 g w ≠ 0) :
    False := by
  set E := kerImgClosure S Q (layB x₀ x₁ x₂ x₃)
  let α : K := uCov10H1 g w / g 0
  have hα_ne : α ≠ 0 := div_ne_zero huc hg0
  let w0 : Fin 15 → K := fun r ↦ w r - sparseVec [(11, α)] r
  have hw0_mem : embedV4 w0 ∈ E := hker w0 (fun r hr ↦ by
    dsimp only [w0]; rw [hw_low r hr]
    fin_cases r <;> first | (dsimp only at hr; omega) | simp [sparseVec]) (by
    dsimp only [w0, α]; unfold uCov10H1; simp [sparseVec]; field_simp [hg0]; ring)
  have he11 : (Pi.single (v4Low 11) (1 : K) : Vertex 4 → K) ∈ E := by
    have hsp : embedV4 (sparseVec [(11, α)]) ∈ E := by
      have hdiff : embedV4 (sparseVec [(11, α)]) = embedV4 w - embedV4 w0 := by
        rw [← embedV4_sub]; congr 1; funext r; dsimp only [Pi.sub_apply, w0]; ring
      rw [hdiff]; exact E.sub_mem hwE hw0_mem
    exact single_mem_of_scale hα_ne hsp
  exact false_of_e11_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ he11

/-- Having `e_7` (`w2V 2`) in `E` gives `e_9 ∈ E` and `uCov10H1 g e_7 = -g 0 * g 3 ≠ 0`, hence `False`. -/
private theorem false_of_e7_mem_h1 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 = 0) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h0S : (0 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v)
    (he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃) :=
    single_mem_of_scale hg0 (lift_diff_mem_of_spec hG h3S h4S h0S [19, 25] [g 0, -g 3] rfl
      [(7, [(none, 0)]), (11, [(some 14, 0), (some 11, 1)]), (14, [(some 12, 0)])]
      [(5, [(none, 1)]), (9, [(none, 0)]), (11, [(some 11, 1)]),
       (12, [(some 14, 0), (some 11, 1)]), (14, [(some 12, 0)])]
      [(5, [(none, 1)]), (11, [(some 11, 1)]), (12, [(some 14, 0), (some 11, 1)])]
      (by decide) (by decide) (by decide) (embedV4_single_mem he7 (g 0))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring))
  exact false_of_ker_uCov_and_out_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ
    (ker_uCov_mem_of_e9_mem_h1 hG hg1 hg0 hg2 hg3 h0S h3S h4S he9)
    (embedV4_single_mem he7 1)
    (fun r hr ↦ by fin_cases r <;> first | (dsimp only at hr; omega) | simp [sparseVec])
    (by
      have hv : uCov10H1 g (sparseVec [(7, (1 : K))]) = -(g 0 * g 3) := by
        unfold uCov10H1; simp [sparseVec] <;> ring
      rw [hv]; exact neg_ne_zero.mpr (mul_ne_zero hg0 hg3))

/-- Having `e_{10}` (`w2V 5`) in `E` gives `e_7 ∈ E` in 2 lifts, hence `False`. -/
private theorem false_of_e10_mem_h1 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 = 0) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h0S : (0 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v)
    (he10 : (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  set E := kerImgClosure S Q (layB x₀ x₁ x₂ x₃)
  have hv1 : embedV4 (sparseVec [(10, -g 2), (14, -g 2 * (g 2 + g 3))]) ∈ E :=
    lift_mem_of_spec hG h3S h4S [16, 17, 18] [-g 2, -g 2, g 3] rfl
      [(10, [(none, 2)]), (13, [(some 14, 1), (some 13, 2)]), (14, [(some 14, 0), (some 13, 2)])]
      [(10, [(none, 1)]), (13, [(some 14, 1), (some 13, 2)]), (14, [(some 14, 0), (some 13, 1)])]
      (by decide) (by decide) (embedV4_single_mem he10 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
  have hv1' : embedV4 (sparseVec [(10, -g 0 * g 2), (14, -g 0 * g 2 * (g 2 + g 3))]) ∈ E := by
    have heq : embedV4 (sparseVec [(10, -g 0 * g 2), (14, -g 0 * g 2 * (g 2 + g 3))]) =
        g 0 • embedV4 (sparseVec [(10, -g 2), (14, -g 2 * (g 2 + g 3))]) := by
      rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [heq]; exact E.smul_mem _ hv1
  have he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scale (mul_ne_zero hg2 hg3)
      (lift_mem_of_spec hG h4S h0S [16, 22, 23] [-g 0 * g 2, -(g 2 ^ 2), g 2 * g 3] rfl
        [(10, [(none, 0)]), (13, [(some 14, 0), (some 11, 2)]), (14, [(some 14, 0), (some 11, 1)])]
        [(7, [(none, 2)]), (11, [(some 14, 1), (some 13, 2)]), (14, [(some 14, 0), (some 11, 2)])]
        (by decide) (by decide) hv1'
        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring))
  exact false_of_e7_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ he7

/-! ### Section 3: Master Deductions from `ker(uCov10H1 g) ⊆ E` -/

set_option maxHeartbeats 800000 in
/-- Whenever `ker(uCov10H1 g) ∩ (W₂ ∪ W₃) ⊆ kerImgClosure {0,3,4} Q (layB ...)`,
ALL `c p = 0`, `a 0 = a 3 = a 4 = 0`, `a 5 * g 0 = a 2 * g 2`, and `a 1 * g 3 = a 2 * g 2`! -/
private theorem eq_special_of_ker_uCov_h1 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hsum : c 0 + c 1 + c 2 + c 3 = 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 = 0) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hker : ∀ w : Fin 15 → K, (∀ r : Fin 15, r.1 < 5 → w r = 0) → uCov10H1 g w = 0 →
      embedV4 w ∈ kerImgClosure ({0, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)) :
    (∀ p : Fin 4, c p = 0) ∧
    a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧
    a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2 := by
  let S034 : Finset (Fin 5) := {0, 3, 4}
  have h0S : (0 : Fin 5) ∈ S034 := by decide
  have h3S : (3 : Fin 5) ∈ S034 := by decide
  have h4S : (4 : Fin 5) ∈ S034 := by decide
  have hSURJ034 : ∀ i ∈ S034, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi
    have hcases : i = 0 ∨ i = 3 ∨ i = 4 := by
      simpa [S034] using hi
    rcases hcases with rfl | rfl | rfl
    · exact surj_face0_n1 hG hg0
    · exact surj_face3_n1 hG hg2 hg3
    · exact surj_face4_n1 hG hg3
  have kill_out {w : Fin 15 → K} :=
    @false_of_ker_uCov_and_out_h1 K _ Q hP x₀ x₁ x₂ x₃ hα hN c a g hG hg1 hg0 hg2 hg3
      S034 h0S h3S h4S hSURJ034 hker w
  -- 1. c 0 = 0 via 3 ← 0, [2, 24, 23, 22], [g 0, -c 1, -c 1, -c 1]
  have hc0 : c 0 = 0 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec hG h3S h0S [2, 24, 23, 22] [g 0, -c 1, -c 1, -c 1] rfl
      [(12, [(some 2, 0), (some 11, 1)]), (13, [(some 2, 0), (some 11, 2)]),
       (14, [(some 2, 0), (some 11, 3)])]
      [(6, [(none, 1)]), (7, [(none, 3)]),
       (11, [(some 1, 0), (some 12, 1), (some 13, 2), (some 14, 3)]),
       (13, [(some 2, 0), (some 11, 1)]), (14, [(some 2, 0), (some 11, 3)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (dsimp only at hr; omega) | simp [lookupSpec, evalTerms]) ?_
    convert mul_ne_zero hne (pow_ne_zero 2 hg0) using 1
    unfold uCov10H1; simp [lookupSpec, evalTerms, getK, cagVec, hg1] <;> ring
  -- 2. c 2 = 0 via 3 ← 0, [3, 25, 23, 22], [g 0, -c 1, -c 2, -c 2]
  have hc2 : c 2 = 0 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec hG h3S h0S [3, 25, 23, 22] [g 0, -c 1, -c 2, -c 2] rfl
      [(11, [(some 2, 0), (some 11, 1)]), (13, [(some 3, 0), (some 11, 2)]),
       (14, [(some 3, 0), (some 11, 3)])]
      [(5, [(none, 1)]), (7, [(none, 3)]),
       (11, [(some 2, 0), (some 11, 1), (some 13, 2), (some 14, 3)]),
       (12, [(some 2, 0), (some 11, 1)]), (14, [(some 3, 0), (some 11, 3)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (dsimp only at hr; omega) | simp [lookupSpec, evalTerms]) ?_
    convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hne hg0) hg2) using 1
    unfold uCov10H1; simp [lookupSpec, evalTerms, getK, cagVec] <;> ring
  -- 3. c 3 = 0 via 4 ← 0, [4, 25, 24, 22], [g 0, -c 2, -c 2, -c 3]
  have hc3 : c 3 = 0 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec hG h4S h0S [4, 25, 24, 22] [g 0, -c 2, -c 2, -c 3] rfl
      [(11, [(some 3, 0), (some 11, 1)]), (12, [(some 3, 0), (some 11, 2)]),
       (14, [(some 4, 0), (some 11, 3)])]
      [(5, [(none, 1)]), (6, [(none, 2)]),
       (11, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]),
       (12, [(some 3, 0), (some 11, 1)]), (13, [(some 3, 0), (some 11, 2)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (dsimp only at hr; omega) | simp [lookupSpec, evalTerms]) ?_
    convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hne hg0) hg3) using 1
    unfold uCov10H1; simp [lookupSpec, evalTerms, getK, cagVec, hg1, hc2] <;> ring
  have hc1 : c 1 = 0 := by linear_combination hsum - hc0 - hc2 - hc3
  have hc_all : ∀ p : Fin 4, c p = 0 := fun p ↦ by fin_cases p <;> assumption
  -- 4. a 0 = 0 via 3 ← 0, [14, 23, 25], [g 0, -a 0, -a 1]
  have ha0 : a 0 = 0 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec hG h3S h0S [14, 23, 25] [g 0, -a 0, -a 1] rfl
      [(11, [(some 6, 0), (some 11, 2)]), (13, [(some 5, 0), (some 11, 1)])]
      [(5, [(none, 2)]), (11, [(some 6, 0), (some 13, 1), (some 11, 2)]),
       (12, [(some 6, 0), (some 11, 2)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (dsimp only at hr; omega) | simp [lookupSpec, evalTerms]) ?_
    convert neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hne hg0) hg2) using 1
    unfold uCov10H1; simp [lookupSpec, evalTerms, getK, cagVec] <;> ring
  -- 5. a 3 = 0 via 3 ← 0, [12, 23, 24], [g 0, -a 1, -a 1]
  have ha3 : a 3 = 0 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec hG h3S h0S [12, 23, 24] [g 0, -a 1, -a 1] rfl
      [(12, [(some 6, 0), (some 11, 2)]), (13, [(some 6, 0), (some 11, 1)])]
      [(6, [(none, 2)]), (11, [(some 8, 0), (some 13, 1), (some 12, 2)]),
       (13, [(some 6, 0), (some 11, 2)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (dsimp only at hr; omega) | simp [lookupSpec, evalTerms]) ?_
    convert mul_ne_zero hne (pow_ne_zero 2 hg0) using 1
    unfold uCov10H1; simp [lookupSpec, evalTerms, getK, cagVec, hg1] <;> ring
  -- 6. a 5 * g 0 = a 2 * g 2 via 3 ← 0, [10, 22, 23], [g 0, -a 2, -a 2]
  have ha52 : a 5 * g 0 = a 2 * g 2 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec hG h3S h0S [10, 22, 23] [g 0, -a 2, -a 2] rfl
      [(13, [(some 7, 0), (some 11, 2)]), (14, [(some 7, 0), (some 11, 1)])]
      [(7, [(none, 1)]), (11, [(some 10, 0), (some 14, 1), (some 13, 2)]),
       (14, [(some 7, 0), (some 11, 1)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (dsimp only at hr; omega) | simp [lookupSpec, evalTerms]) ?_
    convert mul_ne_zero hg0 (sub_ne_zero.mpr hne) using 1
    unfold uCov10H1; simp [lookupSpec, evalTerms, getK, cagVec] <;> ring
  -- 7. a 4 = 0 via S = {0, 2, 3, 4} (face 2 det = a 4^2 * g 2^2) + 2 ← 0, [11, 22, 24], [g 0, -a 1, -a 2]
  have ha4 : a 4 = 0 := by
    by_contra hne
    let S0234 : Finset (Fin 5) := {0, 2, 3, 4}
    have hsub : S034 ⊆ S0234 := by decide
    have h0' : (0 : Fin 5) ∈ S0234 := by decide
    have h2' : (2 : Fin 5) ∈ S0234 := by decide
    have h3' : (3 : Fin 5) ∈ S0234 := by decide
    have h4' : (4 : Fin 5) ∈ S0234 := by decide
    have hSURJ0234 : ∀ i ∈ S0234, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
      intro i hi
      have hcases : i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
        simpa [S0234] using hi
      rcases hcases with rfl | rfl | rfl | rfl
      · exact surj_face0_n1 hG hg0
      · exact surj_face2_of_a4 hG hne hg2
      · exact surj_face3_n1 hG hg2 hg3
      · exact surj_face4_n1 hG hg3
    have hker' : ∀ w : Fin 15 → K, (∀ r : Fin 15, r.1 < 5 → w r = 0) → uCov10H1 g w = 0 →
        embedV4 w ∈ kerImgClosure S0234 Q (layB x₀ x₁ x₂ x₃) :=
      fun w h1 h2 ↦ kerImgClosure_mono hsub (hker w h1 h2)
    have hv := ker_lift_mem_of_spec hG h2' h0' [11, 22, 24] [g 0, -a 1, -a 2] rfl
      [(12, [(some 7, 0), (some 11, 2)]), (14, [(some 6, 0), (some 11, 1)])]
      [(7, [(none, 1)]), (11, [(some 9, 0), (some 14, 1), (some 12, 2)]),
       (14, [(some 6, 0), (some 11, 1)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine false_of_ker_uCov_and_out_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0' h3' h4' hSURJ0234 hker'
      hv (fun r hr ↦ by fin_cases r <;> first | (dsimp only at hr; omega) | simp [lookupSpec, evalTerms]) ?_
    convert mul_ne_zero hne (pow_ne_zero 2 hg0) using 1
    unfold uCov10H1; simp [lookupSpec, evalTerms, getK, cagVec, hg1] <;> ring
  -- 8. a 1 * g 3 = a 2 * g 2 via 0 ← 4, [11, 17, 22], [g 3, -a 2, -a 4]
  have ha12 : a 1 * g 3 = a 2 * g 2 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec hG h0S h4S [11, 17, 22] [g 3, -a 2, -a 4] rfl
      [(11, [(some 9, 0), (some 14, 2)]), (13, [(some 7, 0), (some 14, 1)])]
      [(9, [(none, 1)]), (12, [(some 7, 0), (some 14, 1)]),
       (14, [(some 6, 0), (some 13, 1), (some 11, 2)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (dsimp only at hr; omega) | simp [lookupSpec, evalTerms]) ?_
    refine ne_of_eq_of_ne ?_ (mul_ne_zero hg3 (sub_ne_zero.mpr hne))
    unfold uCov10H1; dsimp [lookupSpec, evalTerms, getK, cagVec]; rw [ha4]; ring
  exact ⟨hc_all, ha0, ha3, ha4, ha52, ha12⟩

/-! ### Section 4: Master Certificate Theorem for `{0, 2, 3}` -/

set_option maxHeartbeats 800000 in
/-- **Certificate-Driven Closure of `{0, 2, 3}` (`g 1 = 0, g 0 ≠ 0, g 2 ≠ 0, g 3 ≠ 0`) off the
1-parameter locus `c = 0 ∧ a 0 = a 3 = a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2`:**
discharges ALL 767 generic non-`(0, 0)` supports of `{0, 2, 3}` (1,534 in the `revDirPoly` orbit)
directly from `S2ZClosureBlockedPerturbed Q` via `World2S2ZCertEngine`. -/
theorem n1_on_special_locus_of_s2ZClosureBlockedPerturbed
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hsum : c 0 + c 1 + c 2 + c 3 = 0)
    (hg1 : g 1 = 0) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (∀ p : Fin 4, c p = 0) ∧
    a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧
    a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2 := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 hW123
  let S034 : Finset (Fin 5) := {0, 3, 4}
  have h0S : (0 : Fin 5) ∈ S034 := by decide
  have h3S : (3 : Fin 5) ∈ S034 := by decide
  have h4S : (4 : Fin 5) ∈ S034 := by decide
  have hSURJ034 : ∀ i ∈ S034, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi
    have hcases : i = 0 ∨ i = 3 ∨ i = 4 := by simpa [S034] using hi
    rcases hcases with rfl | rfl | rfl
    · exact surj_face0_n1 hG hg0
    · exact surj_face3_n1 hG hg2 hg3
    · exact surj_face4_n1 hG hg3
  set E := kerImgClosure S034 Q (layB x₀ x₁ x₂ x₃)
  -- Branch 1: `a 5 ≠ 0` gives `e_9 ∈ E` directly via 3 ← 4, [7, 16, 19], [g 3, -a 4, -a 5]
  by_cases ha5 : a 5 ≠ 0
  · have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E :=
      single_mem_of_scale (neg_ne_zero.mpr ha5)
        (ker_lift_mem_of_spec hG h3S h4S [7, 16, 19] [g 3, -a 4, -a 5] rfl
          [(12, [(some 10, 0), (some 14, 2)]), (14, [(some 9, 0), (some 14, 1)])]
          [(9, [(none, 2)]), (12, [(some 10, 0), (some 14, 2)]),
           (14, [(some 9, 0), (some 14, 1), (some 12, 2)])] (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec, hg1] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring))
    exact eq_special_of_ker_uCov_h1 hP hα hN hsum hG hg1 hg0 hg2 hg3
      (ker_uCov_mem_of_e9_mem_h1 hG hg1 hg0 hg2 hg3 h0S h3S h4S he9)
  · push Not at ha5
    -- Branch 2: `a 5 = 0`
    -- Subcase `a 2 ≠ 0`: 0 ← 4, [10, 16, 22], [g 3, -a 2, -a 5] gives `-a 2 • e_{10} ∈ E`!
    by_cases ha2 : a 2 ≠ 0
    · exfalso
      have he10 : (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ E :=
        single_mem_of_scale (neg_ne_zero.mpr ha2)
          (ker_lift_mem_of_spec hG h0S h4S [10, 16, 22] [g 3, -a 2, -a 5] rfl
            [(11, [(some 10, 0), (some 14, 2)]), (14, [(some 7, 0), (some 14, 1)])]
            [(10, [(none, 1)]), (13, [(some 7, 0), (some 14, 1)]),
             (14, [(some 7, 0), (some 14, 1), (some 11, 2)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, ha5] <;> ring))
      exact false_of_e10_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ034 he10
    · push Not at ha2
      -- Subcase `a 0 ≠ 0`: 0 ← 4, [13, 22, 19], [g 3, -a 2, -a 2] gives `a 0 * g 3 • e_{14} ∈ E`!
      by_cases ha0 : a 0 ≠ 0
      · exfalso
        have he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ E :=
          single_mem_of_scale (mul_ne_zero ha0 hg3)
            (ker_lift_mem_of_spec hG h0S h4S [13, 22, 19] [g 3, -a 2, -a 2] rfl
              [(11, [(some 7, 0), (some 14, 1)]), (12, [(some 7, 0), (some 14, 2)])]
              [(7, [(none, 2)]), (11, [(some 7, 0), (some 14, 2)]),
               (14, [(some 5, 0), (some 11, 1), (some 12, 2)])] (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1, ha2] <;> ring))
        exact false_of_e14_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ034 he14
      · push Not at ha0
        -- Subcase `a 1 ≠ 0`: 3 ← 0, [14, 23, 25], [g 0, -a 0, -a 1] gives `-a 1 • e_5 ∈ E`!
        by_cases ha1 : a 1 ≠ 0
        · exfalso
          have he5 : (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈ E :=
            single_mem_of_scale (neg_ne_zero.mpr ha1)
              (ker_lift_mem_of_spec hG h3S h0S [14, 23, 25] [g 0, -a 0, -a 1] rfl
                [(11, [(some 6, 0), (some 11, 2)]), (13, [(some 5, 0), (some 11, 1)])]
                [(5, [(none, 2)]), (11, [(some 6, 0), (some 13, 1), (some 11, 2)]),
                 (12, [(some 6, 0), (some 11, 2)])] (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, ha0] <;> ring))
          have hsp := eq_special_of_ker_uCov_h1 hP hα hN hsum hG hg1 hg0 hg2 hg3
            (ker_uCov_mem_of_e5_mem_h1 hG hg1 hg0 hg2 hg3 h0S h3S h4S he5)
          have h0 : a 1 * g 3 = 0 := by rw [hsp.2.2.2.2.2, ha2, zero_mul]
          exact mul_ne_zero ha1 hg3 h0
        · push Not at ha1
          -- Subcase `a 4 ≠ 0`: 4 ← 0, [11, 22, 24], [g 0, -a 1, -a 2] gives `a 4 * g 0 • e_{11} ∈ E`!
          by_cases ha4 : a 4 ≠ 0
          · exfalso
            have he11 : (Pi.single (v4Low 11) (1 : K) : Vertex 4 → K) ∈ E :=
              single_mem_of_scale (mul_ne_zero ha4 hg0)
                (ker_lift_mem_of_spec hG h4S h0S [11, 22, 24] [g 0, -a 1, -a 2] rfl
                  [(12, [(some 7, 0), (some 11, 2)]), (14, [(some 6, 0), (some 11, 1)])]
                  [(6, [(none, 2)]), (11, [(some 9, 0), (some 14, 1), (some 12, 2)]),
                   (13, [(some 7, 0), (some 11, 2)])] (by decide) (by decide)
                  (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
                  (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1, ha1, ha2] <;> ring))
            exact false_of_e11_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ034 he11
          · push Not at ha4
            -- Subcase `a 3 ≠ 0`: 3 ← 0, [12, 23, 24], [g 0, -a 1, -a 1] gives `a 3 * g 0 • e_{11} ∈ E`!
            by_cases ha3 : a 3 ≠ 0
            · exfalso
              have he11 : (Pi.single (v4Low 11) (1 : K) : Vertex 4 → K) ∈ E :=
                single_mem_of_scale (mul_ne_zero ha3 hg0)
                  (ker_lift_mem_of_spec hG h3S h0S [12, 23, 24] [g 0, -a 1, -a 1] rfl
                    [(12, [(some 6, 0), (some 11, 2)]), (13, [(some 6, 0), (some 11, 1)])]
                    [(6, [(none, 2)]), (11, [(some 8, 0), (some 13, 1), (some 12, 2)]),
                     (13, [(some 6, 0), (some 11, 2)])] (by decide) (by decide)
                    (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
                    (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1, ha1] <;> ring))
              exact false_of_e11_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ034 he11
            · push Not at ha3
              -- Branch 3: `a = 0`, arbitrary `c` with `c 0 + c 1 + c 2 + c 3 = 0`!
              suffices hc_all : ∀ p : Fin 4, c p = 0 by
                exact ⟨hc_all, ha0, ha3, ha4, by simp [ha5, ha2], by simp [ha1, ha2]⟩
              by_cases hc1 : c 1 = 0
              · -- `c 1 = 0`: `b3c3 (0 ← 4)` gives `-c 2 • e_{10} ∈ E`, then `b3c2 (0 ← 4)` gives `-c 0 * g 0 • e_{14} ∈ E`!
                have hc2 : c 2 = 0 := by
                  by_contra hne
                  have he10 : (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ E :=
                    single_mem_of_scale (neg_ne_zero.mpr hne)
                      (ker_lift_mem_of_spec hG h0S h4S [3, 22, 19, 16] [g 3, -c 1, -c 1, -c 2] rfl
                        [(11, [(some 2, 0), (some 14, 1)]), (12, [(some 2, 0), (some 14, 2)]),
                         (14, [(some 3, 0), (some 14, 3)])]
                        [(7, [(none, 2)]), (10, [(none, 3)]), (11, [(some 2, 0), (some 14, 2)]),
                         (13, [(some 3, 0), (some 14, 3)]),
                         (14, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
                        (by decide) (by decide)
                        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
                        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1, hc1] <;> ring))
                  exact false_of_e10_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ034 he10
                have hc0 : c 0 = 0 := by
                  by_contra hne
                  have he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ E :=
                    single_mem_of_scale (neg_ne_zero.mpr (mul_ne_zero hne hg0))
                      (ker_lift_mem_of_spec hG h0S h4S [2, 22, 17, 16] [g 3, -c 0, -c 1, -c 1] rfl
                        [(11, [(some 1, 0), (some 14, 1)]), (13, [(some 2, 0), (some 14, 2)]),
                         (14, [(some 2, 0), (some 14, 3)])]
                        [(9, [(none, 2)]), (10, [(none, 3)]), (12, [(some 2, 0), (some 14, 2)]),
                         (13, [(some 2, 0), (some 14, 3)]),
                         (14, [(some 2, 0), (some 11, 1), (some 13, 2), (some 14, 3)])]
                        (by decide) (by decide)
                        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
                        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1, hc1] <;> ring))
                  exact false_of_e14_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ034 he14
                have hc3 : c 3 = 0 := by linear_combination hsum - hc0 - hc1 - hc2
                intro p; fin_cases p <;> assumption
              · -- `c 1 ≠ 0`: `(3 ← 4) - (0 ← 4)` on `[2, 22, 17, 16]` gives `v = -c 0 • e_7 + c 1 • e_9 ∈ E`!
                exfalso
                have hv_mem : embedV4 (sparseVec [(7, -c 0), (9, c 1)]) ∈ E :=
                  lift_diff_mem_of_spec hG h3S h0S h4S [2, 22, 17, 16] [g 3, -c 0, -c 1, -c 1] rfl
                    [(11, [(some 1, 0), (some 14, 1)]), (13, [(some 2, 0), (some 14, 2)]),
                     (14, [(some 2, 0), (some 14, 3)])]
                    [(7, [(none, 1)]), (10, [(none, 2)]), (11, [(some 1, 0), (some 14, 1)]),
                     (13, [(some 2, 0), (some 14, 2)]),
                     (14, [(some 2, 0), (some 11, 1), (some 13, 2), (some 14, 3)])]
                    [(9, [(none, 2)]), (10, [(none, 3)]), (12, [(some 2, 0), (some 14, 2)]),
                     (13, [(some 2, 0), (some 14, 3)]),
                     (14, [(some 2, 0), (some 11, 1), (some 13, 2), (some 14, 3)])]
                    (by decide) (by decide) (by decide)
                    (by rw [embedV4_zero]; exact E.zero_mem)
                    (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
                    (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec] <;> ring)
                by_cases hc0 : c 0 = 0
                · have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E := by
                    have heq : embedV4 (sparseVec [(9, c 1)]) = embedV4 (sparseVec [(7, -c 0), (9, c 1)]) := by
                      congr 1; funext r; fin_cases r <;> simp [sparseVec, hc0]
                    exact single_mem_of_scale hc1 (heq ▸ hv_mem)
                  have hsp := eq_special_of_ker_uCov_h1 hP hα hN hsum hG hg1 hg0 hg2 hg3
                    (ker_uCov_mem_of_e9_mem_h1 hG hg1 hg0 hg2 hg3 h0S h3S h4S he9)
                  exact hc1 (hsp.1 1)
                · by_cases hg23 : g 2 + g 3 ≠ 0
                  · -- Lift `g 3 • v` via `3 ← 4` on `[23, 20, 22, 19, 16]` → `c 0 * g 0 * (g 2 + g 3) • e_{14} ∈ E`!
                    have hvg3 : embedV4 (sparseVec [(7, -c 0 * g 3), (9, c 1 * g 3)]) ∈ E := by
                      have heq : embedV4 (sparseVec [(7, -c 0 * g 3), (9, c 1 * g 3)]) =
                          g 3 • embedV4 (sparseVec [(7, -c 0), (9, c 1)]) := by
                        rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
                      rw [heq]; exact E.smul_mem _ hv_mem
                    have hv3 : embedV4 (sparseVec [(7, c 0 * g 2), (9, -c 1 * g 2),
                        (14, c 0 * g 0 * (g 2 + g 3))]) ∈ E :=
                      lift_mem_of_spec hG h3S h4S [23, 20, 22, 19, 16]
                        [-c 0 * g 3, c 1 * g 3, c 0 * g 2, -c 1 * g 2, c 0 * g 0] rfl
                        [(7, [(none, 0)]), (9, [(none, 1)]),
                         (11, [(some 13, 0), (some 14, 2)]), (12, [(some 13, 1), (some 14, 3)]),
                         (14, [(some 11, 0), (some 12, 1), (some 14, 4)])]
                        [(7, [(none, 2)]), (9, [(none, 3)]),
                         (11, [(some 13, 0), (some 14, 2)]), (12, [(some 13, 1), (some 14, 3)]),
                         (14, [(some 11, 2), (some 12, 3), (some 14, 4)])]
                        (by decide) (by decide) hvg3
                        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
                        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
                    have he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ E := by
                      have hsp : embedV4 (sparseVec [(14, c 0 * g 0 * (g 2 + g 3))]) ∈ E := by
                        have hcomb : embedV4 (sparseVec [(14, c 0 * g 0 * (g 2 + g 3))]) =
                            embedV4 (sparseVec [(7, c 0 * g 2), (9, -c 1 * g 2),
                              (14, c 0 * g 0 * (g 2 + g 3))]) +
                              g 2 • embedV4 (sparseVec [(7, -c 0), (9, c 1)]) := by
                          rw [← embedV4_smul, ← embedV4_add]; congr 1; funext r
                          fin_cases r <;> simp [sparseVec] <;> ring
                        rw [hcomb]; exact E.add_mem hv3 (E.smul_mem _ hv_mem)
                      exact single_mem_of_scale (mul_ne_zero (mul_ne_zero hc0 hg0) hg23) hsp
                    exact false_of_e14_mem_h1 hP hα hN hG hg1 hg0 hg2 hg3 h0S h3S h4S hSURJ034 he14
                  · push Not at hg23
                    have hg3_eq : g 3 = -g 2 := by linear_combination hg23
                    -- `3 ← 0` on `[3, 25, 23, 22]` gives `-c 1 • e_5 - c 2 • e_7 ∈ E`!
                    have hw_mem : embedV4 (sparseVec [(5, -c 1), (7, -c 2)]) ∈ E :=
                      ker_lift_mem_of_spec hG h3S h0S [3, 25, 23, 22] [g 0, -c 1, -c 2, -c 2] rfl
                        [(11, [(some 2, 0), (some 11, 1)]), (13, [(some 3, 0), (some 11, 2)]),
                         (14, [(some 3, 0), (some 11, 3)])]
                        [(5, [(none, 1)]), (7, [(none, 3)]),
                         (11, [(some 2, 0), (some 11, 1), (some 13, 2), (some 14, 3)]),
                         (12, [(some 2, 0), (some 11, 1)]), (14, [(some 3, 0), (some 11, 3)])]
                        (by decide) (by decide)
                        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, cagVec] <;> ring)
                        (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg3_eq] <;> ring)
                    by_cases hc2 : c 2 = 0
                    · have he5 : (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈ E := by
                        have heq : embedV4 (sparseVec [(5, -c 1)]) = embedV4 (sparseVec [(5, -c 1), (7, -c 2)]) := by
                          congr 1; funext r; fin_cases r <;> simp [sparseVec, hc2]
                        exact single_mem_of_scale (neg_ne_zero.mpr hc1) (heq ▸ hw_mem)
                      have hsp := eq_special_of_ker_uCov_h1 hP hα hN hsum hG hg1 hg0 hg2 hg3
                        (ker_uCov_mem_of_e5_mem_h1 hG hg1 hg0 hg2 hg3 h0S h3S h4S he5)
                      exact hc1 (hsp.1 1)
                    · -- `(3 ← 0) - (4 ← 0)` on `[21, 19, 25]` lifting `g 0 • w` gives `-c 2 * g 0 • e_9 ∈ E`!
                      have hwg0 : embedV4 (sparseVec [(5, -c 1 * g 0), (7, -c 2 * g 0)]) ∈ E := by
                        have heq : embedV4 (sparseVec [(5, -c 1 * g 0), (7, -c 2 * g 0)]) =
                            g 0 • embedV4 (sparseVec [(5, -c 1), (7, -c 2)]) := by
                          rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
                        rw [heq]; exact E.smul_mem _ hw_mem
                      have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E :=
                        single_mem_of_scale (neg_ne_zero.mpr (mul_ne_zero hc2 hg0))
                          (lift_diff_mem_of_spec hG h3S h4S h0S [21, 19, 25]
                            [-c 1 * g 0, -c 2 * g 0, c 2 * g 3] rfl
                            [(5, [(none, 0)]), (7, [(none, 1)]),
                             (11, [(some 12, 0), (some 14, 1), (some 11, 2)]),
                             (12, [(some 12, 0)]), (14, [(some 12, 1)])]
                            [(5, [(none, 2)]), (8, [(none, 0)]), (9, [(none, 1)]),
                             (11, [(some 11, 2)]), (12, [(some 12, 0), (some 14, 1), (some 11, 2)]),
                             (13, [(some 12, 0)]), (14, [(some 12, 1)])]
                            [(5, [(none, 2)]), (8, [(none, 0)]), (11, [(some 11, 2)]),
                             (12, [(some 12, 0), (some 14, 1), (some 11, 2)]), (13, [(some 12, 0)])]
                            (by decide) (by decide) (by decide) hwg0
                            (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring)
                            (fun r ↦ by fin_cases r <;> simp [lookupSpec, evalTerms, getK, sparseVec, cagVec, hg1] <;> ring))
                      have hsp := eq_special_of_ker_uCov_h1 hP hα hN hsum hG hg1 hg0 hg2 hg3
                        (ker_uCov_mem_of_e9_mem_h1 hG hg1 hg0 hg2 hg3 h0S h3S h4S he9)
                      exact hc1 (hsp.1 1)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
