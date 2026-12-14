/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertEngine

/-!
# World II, Subcase S2, `Sing`: Certificate-Driven Closure of `{1, 2, 3}` (`World2S2ZCertHole0`)

Uses the unified pure-kernel certificate engine (`World2S2ZCertEngine`) to discharge EVERY
`(c, a, g)` gradient on the `|W₃| = 3` canonical orbit `{1, 2, 3}` (`g 0 = 0`, `g 1, g 2, g 3 ≠ 0`)
outside the codimension-`≥ 2` special locus
`(g 1 + g 2 = 0 ∧ g 2 + g 3 = 0) ∨ (c 1 * g 1 = c 2 * g 2 ∧ c 2 * g 2 = c 3 * g 3 ∧ a 0 * g 2 = a 1 * g 1 ∧ a 0 * g 3 = a 2 * g 1 ∧ a 3 * g 3 = a 4 * g 2)`
directly from `S2ZClosureBlockedPerturbed Q` (`layB` `sameLift` on `S = {2, 3, 4}` with
`U_same = {5, 11, 12}` and `CODIM1_SINGLE` on `S = {1, 2, 3, 4}` with `U_same = {11}`).

In particular, this discharges ALL 766 generic non-survivor supports of `{1, 2, 3}` (1,532 in the
`revDirPoly` orbit `{1, 2, 3} ∪ {0, 1, 2}`), leaving ONLY the 2 survivors `(c = 0, a = ∅)` and
`(c = 0, a = {5})` (pure kernel `[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `native_decide`).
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

private def tauEntryCode0 (i : Fin 5) (r : Fin 15) (c : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if c = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) c).map some

private theorem tauMat_const_eq_code0 (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (c : Fin 26) :
    tauMat (fun _ ↦ v) i r c =
      match tauEntryCode0 i r c with
      | none => 0
      | some none => 1
      | some (some s) => v s := by
  unfold tauMat tauEntryCode0
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) c <;> rfl

private def tauTermListAux0 (i : Fin 5) (r : Fin 15) :
    Nat → List (Fin 26) → List (Option (Fin 15) × Nat)
  | _, [] => []
  | k, c :: cs =>
    match tauEntryCode0 i r c with
    | none => tauTermListAux0 i r (k + 1) cs
    | some code => (code, k) :: tauTermListAux0 i r (k + 1) cs

private def tauTermList0 (i : Fin 5) (r : Fin 15) (cols : List (Fin 26)) :
    List (Option (Fin 15) × Nat) :=
  tauTermListAux0 i r 0 cols

private def lookupSpec0 :
    List (Fin 15 × List (Option (Fin 15) × Nat)) → Fin 15 → List (Option (Fin 15) × Nat)
  | [], _ => []
  | (r₀, ts) :: rest, r => if r = r₀ then ts else lookupSpec0 rest r

private def getK0 : List K → Nat → K
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getK0 xs k

private def evalTerms0 (v : Fin 15 → K) (xs : List K) : List (Option (Fin 15) × Nat) → K
  | [] => 0
  | (none, k) :: rest => getK0 xs k + evalTerms0 v xs rest
  | (some s, k) :: rest => v s * getK0 xs k + evalTerms0 v xs rest

private theorem tauMat_mulVec_sparseVec_terms_aux0 (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) :
    ∀ (k : Nat) (cols : List (Fin 26)) (xs ys : List K),
      cols.length = ys.length →
      (∀ m, getK0 xs (k + m) = getK0 ys m) →
      (tauMat (fun _ ↦ v) i *ᵥ sparseVec (cols.zip ys)) r =
        evalTerms0 v xs (tauTermListAux0 i r k cols)
  | _, [], _, [], _, _ => by
      simp [sparseVec_nil, tauTermListAux0, evalTerms0]
  | _, [], _, _ :: _, hlen, _ => nomatch hlen
  | _, _ :: _, _, [], hlen, _ => nomatch hlen
  | k, c :: cs, xs, y :: ys', hlen, hget => by
      have hlen' : cs.length = ys'.length := Nat.succ.inj hlen
      have hget' : ∀ m, getK0 xs ((k + 1) + m) = getK0 ys' m := fun m ↦ by
        have h := hget (m + 1)
        have hkm : k + (m + 1) = (k + 1) + m := by omega
        rw [← hkm, h]; rfl
      have h0 : getK0 xs k = y := by simpa [getK0] using hget 0
      rw [List.zip_cons_cons, sparseVec_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one,
        Matrix.col_apply, tauMat_mulVec_sparseVec_terms_aux0 v i r (k + 1) cs xs ys' hlen' hget']
      rw [tauMat_const_eq_code0, tauTermListAux0]
      cases tauEntryCode0 i r c with
      | none => simp
      | some code =>
        cases code with
        | none => simp [evalTerms0, h0]
        | some s => simp [evalTerms0, h0, mul_comm]

private theorem tauMat_mulVec_sparseVec_eq_evalTerms0 (v : Fin 15 → K) (i : Fin 5)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (spec : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspec : ∀ r : Fin 15, tauTermList0 i r cols = lookupSpec0 spec r) (r : Fin 15) :
    (tauMat (fun _ ↦ v) i *ᵥ sparseVec (cols.zip xs)) r = evalTerms0 v xs (lookupSpec0 spec r) := by
  rw [← hspec r]
  exact tauMat_mulVec_sparseVec_terms_aux0 v i r 0 cols xs xs hlen (fun m ↦ by simp)

private theorem lift_mem_of_spec0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {v : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ v) i *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (specJ specI : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspecJ : ∀ r : Fin 15, tauTermList0 j r cols = lookupSpec0 specJ r)
    (hspecI : ∀ r : Fin 15, tauTermList0 i r cols = lookupSpec0 specI r)
    {vj vi : Fin 15 → K}
    (hvj : embedV4 vj ∈ kerImgClosure S Q b)
    (heqj : ∀ r : Fin 15, evalTerms0 v xs (lookupSpec0 specJ r) = vj r)
    (heqi : ∀ r : Fin 15, evalTerms0 v xs (lookupSpec0 specI r) = vi r) :
    embedV4 vi ∈ kerImgClosure S Q b := by
  have hτj : tauUp Q b (embedV5 (sparseVec (cols.zip xs))) j = embedV4 vj := by
    rw [← embedV4_restrictV4 (tauUp_top Q b _ j), hG, restrictV5_embedV5]
    congr 1; funext r
    rw [tauMat_mulVec_sparseVec_eq_evalTerms0 v j cols xs hlen specJ hspecJ r, heqj r]
  have hτi : tauUp Q b (embedV5 (sparseVec (cols.zip xs))) i = embedV4 vi := by
    rw [← embedV4_restrictV4 (tauUp_top Q b _ i), hG, restrictV5_embedV5]
    congr 1; funext r
    rw [tauMat_mulVec_sparseVec_eq_evalTerms0 v i cols xs hlen specI hspecI r, heqi r]
  rw [← hτi]
  obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp (hτj.symm ▸ hvj)
  exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
    rw [kerImgStep]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨_, hn, rfl⟩))))⟩

private theorem ker_lift_mem_of_spec0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {v : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ v) i *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (specJ specI : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspecJ : ∀ r : Fin 15, tauTermList0 j r cols = lookupSpec0 specJ r)
    (hspecI : ∀ r : Fin 15, tauTermList0 i r cols = lookupSpec0 specI r)
    {vi : Fin 15 → K}
    (heqj : ∀ r : Fin 15, evalTerms0 v xs (lookupSpec0 specJ r) = 0)
    (heqi : ∀ r : Fin 15, evalTerms0 v xs (lookupSpec0 specI r) = vi r) :
    embedV4 vi ∈ kerImgClosure S Q b :=
  lift_mem_of_spec0 hG hi hj cols xs hlen specJ specI hspecJ hspecI
    (by change embedV4 0 ∈ _; rw [embedV4_zero]; exact (kerImgClosure S Q b).zero_mem) heqj heqi

private theorem lift_diff_mem_of_spec0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {v : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ v) i *ᵥ restrictV5 η)
    {i₁ i₂ j : Fin 5} (hi₁ : i₁ ∈ S) (hi₂ : i₂ ∈ S) (hj : j ∈ S)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (specJ spec₁ spec₂ : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspecJ : ∀ r : Fin 15, tauTermList0 j r cols = lookupSpec0 specJ r)
    (hspec₁ : ∀ r : Fin 15, tauTermList0 i₁ r cols = lookupSpec0 spec₁ r)
    (hspec₂ : ∀ r : Fin 15, tauTermList0 i₂ r cols = lookupSpec0 spec₂ r)
    {vj vd : Fin 15 → K}
    (hvj : embedV4 vj ∈ kerImgClosure S Q b)
    (heqj : ∀ r : Fin 15, evalTerms0 v xs (lookupSpec0 specJ r) = vj r)
    (heqd : ∀ r : Fin 15,
      evalTerms0 v xs (lookupSpec0 spec₁ r) - evalTerms0 v xs (lookupSpec0 spec₂ r) = vd r) :
    embedV4 vd ∈ kerImgClosure S Q b := by
  have h1 := lift_mem_of_spec0 hG hi₁ hj cols xs hlen specJ spec₁ hspecJ hspec₁ hvj heqj (fun _ ↦ rfl)
  have h2 := lift_mem_of_spec0 hG hi₂ hj cols xs hlen specJ spec₂ hspecJ hspec₂ hvj heqj (fun _ ↦ rfl)
  have hsub := (kerImgClosure S Q b).sub_mem h1 h2
  have heq : embedV4 vd =
      embedV4 (fun r ↦ evalTerms0 v xs (lookupSpec0 spec₁ r)) -
        embedV4 (fun r ↦ evalTerms0 v xs (lookupSpec0 spec₂ r)) := by
    have hneg : ∀ w : Fin 15 → K, embedV4 (-w) = -embedV4 w := fun w ↦ by
      rw [← neg_one_smul K w, embedV4_smul, neg_one_smul]
    rw [sub_eq_add_neg, ← hneg, ← embedV4_add]
    congr 1; funext r; simp only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, heqd r]
  rwa [heq]

private theorem embedV4_sub0 (u w : Fin 15 → K) : embedV4 (u - w) = embedV4 u - embedV4 w := by
  have hneg : embedV4 (-w) = -embedV4 w := by rw [← neg_one_smul K w, embedV4_smul, neg_one_smul]
  rw [sub_eq_add_neg, embedV4_add, hneg, sub_eq_add_neg]

private theorem single_mem_of_scale0 {E : Submodule K (Vertex 4 → K)} {r : Fin 15} {α : K}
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

private theorem embedV4_single_mem0 {E : Submodule K (Vertex 4 → K)} {r : Fin 15}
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

private def surjCode40 (i : Fin 5) (cols : Fin 4 → Fin 15) (q k : Fin 4) : Option (Fin 15) :=
  tauW3Src (i.succAbove q) (tauW3Col i (cols k))

private theorem surjBlock4_const_apply0 (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tab : Fin 4 → Fin 4 → Option (Fin 15)) (htab : ∀ q k, surjCode40 i cols q k = tab q k)
    (q k : Fin 4) :
    surjBlock4 (fun _ ↦ v) i cols q k = (tab q k).elim 0 v := by
  unfold surjBlock4 surjCode40 at *
  rw [Matrix.of_apply, htab q k]

/-! ### Section 2: Surjectivity Certificates & Universal `sameLift` Kill Theorems on `{1, 2, 3}` -/

private theorem surj_face2_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode40 2 ![11, 12, 13, 14] q k =
      ![![some 12, none, none, none], ![none, some 12, none, none],
        ![none, none, some 13, none], ![none, none, none, some 13]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![11, 12, 13, 14]).det = g 1 ^ 2 * g 2 ^ 2 := by
    rw [det_fin_four_ce]; simp [surjBlock4_const_apply0 _ _ _ _ htab, cagVec]; ring
  rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hg1) (pow_ne_zero 2 hg2)

private theorem surj_face3_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 3 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode40 3 ![11, 12, 13, 14] q k =
      ![![some 13, none, none, none], ![none, some 13, none, none],
        ![none, none, some 13, none], ![none, none, none, some 14]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![11, 12, 13, 14]).det = g 2 ^ 3 * g 3 := by
    rw [det_fin_four_ce]; simp [surjBlock4_const_apply0 _ _ _ _ htab, cagVec]; ring
  rw [hdet]; exact mul_ne_zero (pow_ne_zero 3 hg2) hg3

private theorem surj_face4_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg3 : g 3 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 4 v = w v := by
  refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
  have htab : ∀ q k, surjCode40 4 ![11, 12, 13, 14] q k =
      ![![some 14, none, none, none], ![none, some 14, none, none],
        ![none, none, some 14, none], ![none, none, none, some 14]] q k := by decide
  have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![11, 12, 13, 14]).det = g 3 ^ 4 := by
    rw [det_fin_four_ce]; simp [surjBlock4_const_apply0 _ _ _ _ htab, cagVec]; ring
  rw [hdet]; exact pow_ne_zero 4 hg3

private theorem surj_face1_of_nz_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v := by
  rcases hnz with h | h | h | h | h | h
  · refine surj_of_surjBlock4_det_ne_zero hG ![2, 12, 13, 14] ?_
    have htab : ∀ q k, surjCode40 1 ![2, 12, 13, 14] q k =
        ![![some 2, none, none, none], ![none, some 12, none, none],
          ![some 3, none, some 12, none], ![some 3, none, none, some 12]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![2, 12, 13, 14]).det = c 1 * g 1 ^ 3 := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_apply0 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero h (pow_ne_zero 3 hg1)
  · refine surj_of_surjBlock4_det_ne_zero hG ![3, 12, 13, 14] ?_
    have htab : ∀ q k, surjCode40 1 ![3, 12, 13, 14] q k =
        ![![some 3, none, none, none], ![some 3, some 12, none, none],
          ![none, none, some 12, none], ![some 4, none, none, some 12]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![3, 12, 13, 14]).det = c 2 * g 1 ^ 3 := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_apply0 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero h (pow_ne_zero 3 hg1)
  · refine surj_of_surjBlock4_det_ne_zero hG ![4, 12, 13, 14] ?_
    have htab : ∀ q k, surjCode40 1 ![4, 12, 13, 14] q k =
        ![![some 4, none, none, none], ![some 4, some 12, none, none],
          ![some 4, none, some 12, none], ![none, none, none, some 12]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![4, 12, 13, 14]).det = c 3 * g 1 ^ 3 := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_apply0 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero h (pow_ne_zero 3 hg1)
  · refine surj_of_surjBlock4_det_ne_zero hG ![5, 12, 13, 14] ?_
    have htab : ∀ q k, surjCode40 1 ![5, 12, 13, 14] q k =
        ![![some 5, none, none, none], ![some 5, some 12, none, none],
          ![none, none, some 12, none], ![none, none, none, some 12]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![5, 12, 13, 14]).det = a 0 * g 1 ^ 3 := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_apply0 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero h (pow_ne_zero 3 hg1)
  · refine surj_of_surjBlock4_det_ne_zero hG ![6, 12, 13, 14] ?_
    have htab : ∀ q k, surjCode40 1 ![6, 12, 13, 14] q k =
        ![![some 6, none, none, none], ![none, some 12, none, none],
          ![some 5, none, some 12, none], ![none, none, none, some 12]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![6, 12, 13, 14]).det = a 1 * g 1 ^ 3 := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_apply0 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero h (pow_ne_zero 3 hg1)
  · refine surj_of_surjBlock4_det_ne_zero hG ![7, 12, 13, 14] ?_
    have htab : ∀ q k, surjCode40 1 ![7, 12, 13, 14] q k =
        ![![some 7, none, none, none], ![none, some 12, none, none],
          ![none, none, some 12, none], ![some 5, none, none, some 12]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![7, 12, 13, 14]).det = a 2 * g 1 ^ 3 := by
      rw [det_fin_four_ce]
      simp [surjBlock4_const_apply0 _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero h (pow_ne_zero 3 hg1)

set_option maxHeartbeats 800000 in
/-- Universal low-coordinate extraction on any `S ⊇ {2, 3, 4}`: once all 7 coordinates
`{6, 7, 8, 9, 10, 13, 14}` lie in `kerImgClosure S Q b`, ALL 5 low coordinates `e_0..e_4` lie
in `kerImgClosure S Q b` (with ZERO `{5, 11, 12}` spillover!). -/
private theorem low_coords_mem_of_hi7_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h2S : (2 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (hhi : ∀ r : Fin 15, r ∈ ({6, 7, 8, 9, 10, 13, 14} : Finset (Fin 15)) →
      (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b) :
    ∀ r : Fin 15, r.1 < 5 → (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b := by
  set E := kerImgClosure S Q b
  let Hi7 : Finset (Fin 15) := {6, 7, 8, 9, 10, 13, 14}
  have hmem_of_hi7 (w : Fin 15 → K) (hw : ∀ r : Fin 15, r ∉ Hi7 → w r = 0) : embedV4 w ∈ E := by
    have heq : embedV4 w = ∑ r ∈ Hi7, w r • Pi.single (v4Low r) (1 : K) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [embedV4_top, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne (v4Low_ne_top r).symm]).symm
      · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
        rw [embedV4_v4Low, Finset.sum_apply]
        by_cases hs : s ∈ Hi7
        · rw [Finset.sum_eq_single s]
          · simp
          · intro r _ hrs; simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]
          · intro h; exact absurd hs h
        · rw [hw s hs]
          exact (Finset.sum_eq_zero fun r hr ↦ by
            have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
            simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]).symm
    rw [heq]; exact Submodule.sum_mem _ fun r hr ↦ E.smul_mem _ (hhi r hr)
  have hlow_ext (r₀ : Fin 15) (α : K) (hα0 : α ≠ 0) (w : Fin 15 → K)
      (hwE : embedV4 w ∈ E) (hw0 : w r₀ = α)
      (hw_other : ∀ r : Fin 15, r ∉ Hi7 → r ≠ r₀ → w r = 0) :
      (Pi.single (v4Low r₀) (1 : K) : Vertex 4 → K) ∈ E := by
    let rem : Fin 15 → K := fun r ↦ w r - sparseVec [(r₀, α)] r
    have hrem : embedV4 rem ∈ E := hmem_of_hi7 rem fun r hr ↦ by
      dsimp only [rem, sparseVec]
      by_cases heq : r = r₀
      · subst heq; simp [hw0]
      · simp [hw_other r hr heq, Ne.symm heq]
    have hsp : embedV4 (sparseVec [(r₀, α)]) ∈ E := by
      have hdiff : embedV4 (sparseVec [(r₀, α)]) = embedV4 w - embedV4 rem := by
        rw [← embedV4_sub0]; congr 1; funext r; dsimp only [Pi.sub_apply, rem]; ring
      rw [hdiff]; exact E.sub_mem hwE hrem
    exact single_mem_of_scale0 hα0 hsp
  -- r = 0: 3 ← 2, [4, 17, 21, 24], [g 1 * g 2, -c 3 * g 1, -c 2 * g 2, -c 2 * g 2]
  have he0 : (Pi.single (v4Low 0) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec0 hG h3S h2S [4, 17, 21, 24]
      [g 1 * g 2, -c 3 * g 1, -c 2 * g 2, -c 2 * g 2] rfl
      [(11, [(some 3, 0), (some 12, 3)]), (12, [(some 3, 0), (some 12, 2)]),
       (14, [(some 4, 0), (some 13, 1)])]
      [(0, [(none, 0)]), (6, [(none, 3)]), (8, [(none, 2)]), (10, [(none, 1)]),
       (11, [(some 3, 0), (some 12, 3)]), (12, [(some 3, 0), (some 12, 2)]),
       (13, [(some 3, 0), (some 14, 1), (some 12, 2), (some 11, 3)]),
       (14, [(some 4, 0), (some 13, 1)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_ext 0 (g 1 * g 2) (mul_ne_zero hg1 hg2) _ hv
      (by simp [lookupSpec0, evalTerms0, getK0])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (exfalso; apply hr; decide)
          | (dsimp only at hne; exact absurd rfl hne)
          | (simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring))
  -- r = 1: 3 ← 2, [8, 17, 21], [g 1 * g 2, -a 3 * g 1, -a 4 * g 2]
  have he1 : (Pi.single (v4Low 1) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec0 hG h3S h2S [8, 17, 21]
      [g 1 * g 2, -a 3 * g 1, -a 4 * g 2] rfl
      [(12, [(some 9, 0), (some 12, 2)]), (14, [(some 8, 0), (some 13, 1)])]
      [(1, [(none, 0)]), (8, [(none, 2)]), (10, [(none, 1)]),
       (12, [(some 9, 0), (some 12, 2)]), (13, [(some 9, 0), (some 14, 1), (some 12, 2)]),
       (14, [(some 8, 0), (some 13, 1)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_ext 1 (g 1 * g 2) (mul_ne_zero hg1 hg2) _ hv
      (by simp [lookupSpec0, evalTerms0, getK0])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (exfalso; apply hr; decide)
          | (dsimp only at hne; exact absurd rfl hne)
          | (simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring))
  -- r = 2: 3 ← 2, [11, 17, 24], [g 1 * g 2, -a 1 * g 1, -a 4 * g 2]
  have he2 : (Pi.single (v4Low 2) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec0 hG h3S h2S [11, 17, 24]
      [g 1 * g 2, -a 1 * g 1, -a 4 * g 2] rfl
      [(11, [(some 9, 0), (some 12, 2)]), (14, [(some 6, 0), (some 13, 1)])]
      [(2, [(none, 0)]), (6, [(none, 2)]), (10, [(none, 1)]),
       (11, [(some 9, 0), (some 12, 2)]), (13, [(some 7, 0), (some 14, 1), (some 11, 2)]),
       (14, [(some 6, 0), (some 13, 1)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_ext 2 (g 1 * g 2) (mul_ne_zero hg1 hg2) _ hv
      (by simp [lookupSpec0, evalTerms0, getK0])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (exfalso; apply hr; decide)
          | (dsimp only at hne; exact absurd rfl hne)
          | (simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring))
  -- r = 3: 2 ← 4, [13, 19, 22], [g 3, -a 2, -a 2]
  have he3 : (Pi.single (v4Low 3) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec0 hG h2S h4S [13, 19, 22] [g 3, -a 2, -a 2] rfl
      [(11, [(some 7, 0), (some 14, 2)]), (12, [(some 7, 0), (some 14, 1)])]
      [(3, [(none, 0)]), (7, [(none, 2)]), (9, [(none, 1)]),
       (11, [(some 7, 0), (some 14, 2)]), (12, [(some 7, 0), (some 14, 1)]),
       (14, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_ext 3 (g 3) hg3 _ hv (by simp [lookupSpec0, evalTerms0, getK0])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (exfalso; apply hr; decide)
          | (dsimp only at hne; exact absurd rfl hne)
          | (simp [lookupSpec0, evalTerms0, getK0, cagVec, hg0] <;> ring))
  -- r = 4: 3 ← 2, [15, 21, 24], [g 1, -a 0, -a 0]
  have he4 : (Pi.single (v4Low 4) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := ker_lift_mem_of_spec0 hG h3S h2S [15, 21, 24] [g 1, -a 0, -a 0] rfl
      [(11, [(some 5, 0), (some 12, 2)]), (12, [(some 5, 0), (some 12, 1)])]
      [(4, [(none, 0)]), (6, [(none, 2)]), (8, [(none, 1)]),
       (11, [(some 5, 0), (some 12, 2)]), (12, [(some 5, 0), (some 12, 1)]),
       (13, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    exact hlow_ext 4 (g 1) hg1 _ hv (by simp [lookupSpec0, evalTerms0, getK0])
      (fun r hr hne ↦ by
        fin_cases r <;> first
          | (exfalso; apply hr; decide)
          | (dsimp only at hne; exact absurd rfl hne)
          | (simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring))
  intro r hr
  fin_cases r <;> first
    | exact he0 | exact he1 | exact he2 | exact he3 | exact he4 | (dsimp only at hr; omega)

/-- `sameLift` kill on `S = {2, 3, 4}` (`U_same = {5, 11, 12}`): once all 7 coordinates
`{6, 7, 8, 9, 10, 13, 14}` lie in `kerImgClosure {2, 3, 4} Q b`, derive `False`! -/
private theorem false_of_hi7_S234_n0 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hhi : ∀ r : Fin 15, r ∈ ({6, 7, 8, 9, 10, 13, 14} : Finset (Fin 15)) →
      (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈
        kerImgClosure ({2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  let S234 : Finset (Fin 5) := {2, 3, 4}
  let U : Finset (Fin 15) := {5, 11, 12}
  have h2S : (2 : Fin 5) ∈ S234 := by decide
  have h3S : (3 : Fin 5) ∈ S234 := by decide
  have h4S : (4 : Fin 5) ∈ S234 := by decide
  have hSURJ : ∀ i ∈ S234, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi
    have hc : i = 2 ∨ i = 3 ∨ i = 4 := by simpa [S234] using hi
    rcases hc with rfl | rfl | rfl
    · exact surj_face2_n0 hG hg1 hg2
    · exact surj_face3_n0 hG hg2 hg3
    · exact surj_face4_n0 hG hg3
  have hlow := low_coords_mem_of_hi7_n0 hG hg0 hg1 hg2 hg3 h2S h3S h4S hhi
  have hnotU (r : Fin 15) (hr : r ∉ U) :
      (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S234 Q (layB x₀ x₁ x₂ x₃) := by
    by_cases hlt : r.1 < 5
    · exact hlow r hlt
    · exact hhi r (by fin_cases r <;> first | decide | (exfalso; apply hr; decide) | (dsimp only at hlt; omega))
  refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S234 hSURJ ⟨U.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
  · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
    have hr0 : r = 0 := v4Low_injective heq
    subst hr0; revert hr; decide
  · intro u hu i hi j hj
    rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
    revert r hr i hi j hj; decide
  · intro w hw_top hw_U
    have hw_eq : w = ∑ r ∈ Finset.univ.filter (· ∉ U), w (v4Low r) • Pi.single (v4Low r) (1 : K) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [hw_top, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne (v4Low_ne_top r).symm]).symm
      · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
        rw [Finset.sum_apply]
        by_cases hs : s ∈ U
        · rw [hw_U (v4Low s) (Finset.mem_image_of_mem v4Low hs)]
          exact (Finset.sum_eq_zero fun r hr ↦ by
            have hrs : r ≠ s := fun h ↦ (Finset.mem_filter.mp hr).2 (h ▸ hs)
            simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]).symm
        · rw [Finset.sum_eq_single s]
          · simp
          · intro r _ hrs; simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩) h
    rw [hw_eq]
    exact Submodule.sum_mem _ fun r hr ↦
      (kerImgClosure S234 Q (layB x₀ x₁ x₂ x₃)).smul_mem _ (hnotU r (Finset.mem_filter.mp hr).2)

/-- `CODIM1_SINGLE` kill on `S = {1, 2, 3, 4}` (`U_same = {11}`): once `e_5, e_{12}` and
`{6, 7, 8, 9, 10, 13, 14}` lie in `kerImgClosure {1, 2, 3, 4} Q b`, derive `False`! -/
private theorem false_of_hi9_S1234_n0 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hSURJ1 : ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η 1 v = w v)
    (he5 : (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃))
    (he12 : (Pi.single (v4Low 12) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃))
    (hhi : ∀ r : Fin 15, r ∈ ({6, 7, 8, 9, 10, 13, 14} : Finset (Fin 15)) →
      (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈
        kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  let S1234 : Finset (Fin 5) := {1, 2, 3, 4}
  let U : Finset (Fin 15) := {11}
  have h2S : (2 : Fin 5) ∈ S1234 := by decide
  have h3S : (3 : Fin 5) ∈ S1234 := by decide
  have h4S : (4 : Fin 5) ∈ S1234 := by decide
  have hSURJ : ∀ i ∈ S1234, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
    intro i hi
    have hc : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simpa [S1234] using hi
    rcases hc with rfl | rfl | rfl | rfl
    · exact hSURJ1
    · exact surj_face2_n0 hG hg1 hg2
    · exact surj_face3_n0 hG hg2 hg3
    · exact surj_face4_n0 hG hg3
  have hlow := low_coords_mem_of_hi7_n0 hG hg0 hg1 hg2 hg3 h2S h3S h4S hhi
  have hnotU (r : Fin 15) (hr : r ∉ U) :
      (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1234 Q (layB x₀ x₁ x₂ x₃) := by
    by_cases hlt : r.1 < 5
    · exact hlow r hlt
    · by_cases h5 : r = 5
      · subst h5; exact he5
      · by_cases h12 : r = 12
        · subst h12; exact he12
        · exact hhi r (by
            fin_cases r <;> first
              | decide
              | (exfalso; apply hr; decide)
              | (dsimp only at hlt; omega)
              | (dsimp only at h5; exact absurd rfl h5)
              | (dsimp only at h12; exact absurd rfl h12))
  refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S1234 hSURJ ⟨U.image v4Low, v4Low 0, ?_, v4Low_ne_top 0, ?_, ?_, ?_⟩
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
  · intro hm; rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
    have hr0 : r = 0 := v4Low_injective heq
    subst hr0; revert hr; decide
  · intro u hu i hi j hj
    rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
    revert r hr i hi j hj; decide
  · intro w hw_top hw_U
    have hw_eq : w = ∑ r ∈ Finset.univ.filter (· ∉ U), w (v4Low r) • Pi.single (v4Low r) (1 : K) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [hw_top, Finset.sum_apply]
        exact (Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne (v4Low_ne_top r).symm]).symm
      · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
        rw [Finset.sum_apply]
        by_cases hs : s ∈ U
        · rw [hw_U (v4Low s) (Finset.mem_image_of_mem v4Low hs)]
          exact (Finset.sum_eq_zero fun r hr ↦ by
            have hrs : r ≠ s := fun h ↦ (Finset.mem_filter.mp hr).2 (h ▸ hs)
            simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]).symm
        · rw [Finset.sum_eq_single s]
          · simp
          · intro r _ hrs; simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩) h
    rw [hw_eq]
    exact Submodule.sum_mem _ fun r hr ↦
      (kerImgClosure S1234 Q (layB x₀ x₁ x₂ x₃)).smul_mem _ (hnotU r (Finset.mem_filter.mp hr).2)

/-! ### Section 3: Pure-`g` Propagation Lemmas on `S ⊇ {2, 3, 4}` & `S = {1, 2, 3, 4}` -/

private theorem e7_of_e6_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0)
    {S : Finset (Fin 5)} (h2S : (2 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b) :
    (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b := by
  set E := kerImgClosure S Q b
  have hv : embedV4 (sparseVec [(6, -g 2), (7, g 1)]) ∈ E :=
    lift_mem_of_spec0 hG h4S h2S [23, 24] [g 1, -g 2] rfl
      [(6, [(none, 0)]), (11, [(some 13, 0), (some 12, 1)]), (13, [(some 11, 0)])]
      [(6, [(none, 1)]), (7, [(none, 0)]), (11, [(some 13, 0), (some 12, 1)]),
       (13, [(some 11, 1)]), (14, [(some 11, 0)])] (by decide) (by decide)
      (embedV4_single_mem0 he6 (g 1))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
  have hsp : embedV4 (sparseVec [(7, g 1)]) ∈ E := by
    have hcomb : embedV4 (sparseVec [(7, g 1)]) =
        embedV4 (sparseVec [(6, -g 2), (7, g 1)]) + g 2 • Pi.single (v4Low 6) 1 := by
      rw [← embedV4_single, ← embedV4_smul, ← embedV4_add]
      congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [hcomb]; exact E.add_mem hv (E.smul_mem _ he6)
  exact single_mem_of_scale0 hg1 hsp

private theorem e6_of_e7_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h2S : (2 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b) :
    (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b := by
  set E := kerImgClosure S Q b
  have hv : embedV4 (sparseVec [(6, -g 3), (7, g 2)]) ∈ E :=
    lift_mem_of_spec0 hG h2S h4S [22, 23] [g 2, -g 3] rfl
      [(7, [(none, 1)]), (11, [(some 14, 0), (some 13, 1)]), (14, [(some 11, 1)])]
      [(6, [(none, 1)]), (7, [(none, 0)]), (11, [(some 14, 0), (some 13, 1)]),
       (13, [(some 11, 1)]), (14, [(some 11, 0)])] (by decide) (by decide)
      (embedV4_single_mem0 he7 (-g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
  have hsp : embedV4 (sparseVec [(6, -g 3)]) ∈ E := by
    have hcomb : embedV4 (sparseVec [(6, -g 3)]) =
        embedV4 (sparseVec [(6, -g 3), (7, g 2)]) - g 2 • Pi.single (v4Low 7) 1 := by
      rw [← embedV4_single, ← embedV4_smul, ← embedV4_sub0]
      congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [hcomb]; exact E.sub_mem hv (E.smul_mem _ he7)
  exact single_mem_of_scale0 (neg_ne_zero.mpr hg3) hsp

private theorem e14_e10_of_e13_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h2S : (2 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b) :
    (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b ∧
    (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b := by
  set E := kerImgClosure S Q b
  have he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scale0 hg2 (lift_mem_of_spec0 hG h2S h4S [17] [1] rfl
      [(13, [(some 14, 0)])] [(14, [(some 13, 0)])] (by decide) (by decide)
      (embedV4_single_mem0 he13 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec]))
  have hv10 : embedV4 (sparseVec [(10, 1), (13, g 3), (14, g 2)]) ∈ E :=
    lift_mem_of_spec0 hG h3S h4S [17] [1] rfl
      [(13, [(some 14, 0)])] [(10, [(none, 0)]), (13, [(some 14, 0)]), (14, [(some 13, 0)])]
      (by decide) (by decide) (embedV4_single_mem0 he13 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have he10 : (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ E := by
    have hsp : embedV4 (sparseVec [(10, (1 : K))]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(10, (1 : K))]) =
          embedV4 (sparseVec [(10, 1), (13, g 3), (14, g 2)]) -
            g 3 • Pi.single (v4Low 13) 1 - g 2 • Pi.single (v4Low 14) 1 := by
        rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
          ← embedV4_sub0, ← embedV4_sub0]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem (E.sub_mem hv10 (E.smul_mem _ he13)) (E.smul_mem _ he14)
    exact single_mem_of_scale0 one_ne_zero hsp
  exact ⟨he14, he10⟩

private theorem e13_of_e14_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg3 : g 3 ≠ 0)
    {S : Finset (Fin 5)} (h2S : (2 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b) :
    (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b :=
  single_mem_of_scale0 hg3 (lift_mem_of_spec0 hG h4S h2S [17] [1] rfl
    [(14, [(some 13, 0)])] [(13, [(some 14, 0)])] (by decide) (by decide)
    (embedV4_single_mem0 he14 (g 2))
    (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec])
    (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec]))

private theorem e9_of_e8_e13_e14_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0)
    {S : Finset (Fin 5)} (h2S : (2 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b)
    (he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b)
    (he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b) :
    (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b := by
  set E := kerImgClosure S Q b
  have hin : embedV4 (sparseVec [(8, g 1), (13, g 1 ^ 2)]) ∈ E := by
    have hcomb : embedV4 (sparseVec [(8, g 1), (13, g 1 ^ 2)]) =
        g 1 • Pi.single (v4Low 8) 1 + g 1 ^ 2 • Pi.single (v4Low 13) 1 := by
      rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul, ← embedV4_add]
      congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [hcomb]; exact E.add_mem (E.smul_mem _ he8) (E.smul_mem _ he13)
  have hout : embedV4 (sparseVec [(8, -g 2), (9, g 1), (13, -g 1 * g 2), (14, g 1 ^ 2)]) ∈ E :=
    lift_mem_of_spec0 hG h4S h2S [20, 21] [g 1, -g 2] rfl
      [(8, [(none, 0)]), (12, [(some 13, 0), (some 12, 1)]), (13, [(some 12, 0)])]
      [(8, [(none, 1)]), (9, [(none, 0)]), (12, [(some 13, 0), (some 12, 1)]),
       (13, [(some 12, 1)]), (14, [(some 12, 0)])] (by decide) (by decide) hin
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have hsp : embedV4 (sparseVec [(9, g 1)]) ∈ E := by
    have hcomb : embedV4 (sparseVec [(9, g 1)]) =
        embedV4 (sparseVec [(8, -g 2), (9, g 1), (13, -g 1 * g 2), (14, g 1 ^ 2)]) +
          g 2 • Pi.single (v4Low 8) 1 + (g 1 * g 2) • Pi.single (v4Low 13) 1 -
          g 1 ^ 2 • Pi.single (v4Low 14) 1 := by
      rw [← embedV4_single, ← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
        ← embedV4_smul, ← embedV4_add, ← embedV4_add, ← embedV4_sub0]
      congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [hcomb]
    exact E.sub_mem (E.add_mem (E.add_mem hout (E.smul_mem _ he8)) (E.smul_mem _ he13))
      (E.smul_mem _ he14)
  exact single_mem_of_scale0 hg1 hsp

/-- On `S = {1, 2, 3, 4}`, `e_5 ∈ E` is free (`col 25: 2 ← 1`). -/
private theorem e5_mem_S1234_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) :
    (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b := by
  have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h2S : (2 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  exact single_mem_of_scale0 one_ne_zero (ker_lift_mem_of_spec0 hG h2S h1S [25] [1] rfl
    [(11, [(some 11, 0)])]
    [(5, [(none, 0)]), (11, [(some 11, 0)]), (12, [(some 11, 0)])] (by decide) (by decide)
    (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec, hg0])
    (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0]))

/-- On `S = {1, 2, 3, 4}`, having `e_{13} ∈ E` generates all 6 of `{e_8, e_9, e_{10}, e_{12}, e_{13}, e_{14}}`
in 5 one-column lifts! -/
private theorem block6_of_e13_S1234_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b) :
    let E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b
    (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E ∧
    (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E ∧
    (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ E ∧
    (Pi.single (v4Low 12) (1 : K) : Vertex 4 → K) ∈ E ∧
    (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ E := by
  set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b
  have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h2S : (2 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h3S : (3 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h4S : (4 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  obtain ⟨he14, he10⟩ := e14_e10_of_e13_n0 hG hg2 hg3 h2S h3S h4S he13
  have he12 : (Pi.single (v4Low 12) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scale0 hg2 (lift_mem_of_spec0 hG h3S h1S [20] [1] rfl
      [(13, [(some 12, 0)])] [(12, [(some 13, 0)])] (by decide) (by decide)
      (embedV4_single_mem0 he13 (g 1))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec]))
  have hv8 : embedV4 (sparseVec [(8, 1), (12, g 1), (13, g 1)]) ∈ E :=
    lift_mem_of_spec0 hG h4S h1S [21] [1] rfl
      [(12, [(some 12, 0)])] [(8, [(none, 0)]), (12, [(some 12, 0)]), (13, [(some 12, 0)])]
      (by decide) (by decide) (embedV4_single_mem0 he12 (g 1))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E := by
    have hsp : embedV4 (sparseVec [(8, (1 : K))]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(8, (1 : K))]) =
          embedV4 (sparseVec [(8, 1), (12, g 1), (13, g 1)]) -
            g 1 • Pi.single (v4Low 12) 1 - g 1 • Pi.single (v4Low 13) 1 := by
        rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
          ← embedV4_sub0, ← embedV4_sub0]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem (E.sub_mem hv8 (E.smul_mem _ he12)) (E.smul_mem _ he13)
    exact single_mem_of_scale0 one_ne_zero hsp
  have hv9 : embedV4 (sparseVec [(9, 1), (12, g 3), (14, g 1)]) ∈ E :=
    lift_mem_of_spec0 hG h2S h4S [19] [1] rfl
      [(12, [(some 14, 0)])] [(9, [(none, 0)]), (12, [(some 14, 0)]), (14, [(some 12, 0)])]
      (by decide) (by decide) (embedV4_single_mem0 he12 (g 3))
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E := by
    have hsp : embedV4 (sparseVec [(9, (1 : K))]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(9, (1 : K))]) =
          embedV4 (sparseVec [(9, 1), (12, g 3), (14, g 1)]) -
            g 3 • Pi.single (v4Low 12) 1 - g 1 • Pi.single (v4Low 14) 1 := by
        rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
          ← embedV4_sub0, ← embedV4_sub0]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem (E.sub_mem hv9 (E.smul_mem _ he12)) (E.smul_mem _ he14)
    exact single_mem_of_scale0 one_ne_zero hsp
  exact ⟨he8, he9, he10, he12, he14⟩

set_option maxHeartbeats 800000 in
/-- **Master `e_{13}` Kill on `S = {1, 2, 3, 4}`:** whenever ANY ONE of `c 1, c 2, c 3, a 0, a 1, a 2`
is nonzero, having `e_{13} ∈ E` (or `e_{14} ∈ E`) immediately yields `e_6, e_7 ∈ E` and hence `False`! -/
private theorem false_of_e13_mem_S1234_n0 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0)
    (he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)
  have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h2S : (2 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h3S : (3 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h4S : (4 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have hSURJ1 := surj_face1_of_nz_n0 hG hg1 hnz
  have he5 := e5_mem_S1234_n0 hG hg0
  obtain ⟨he8, he9, he10, he12, he14⟩ := block6_of_e13_S1234_n0 hG hg1 hg2 hg3 he13
  have kill_e6 (he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E) : False := by
    have he7 := e7_of_e6_n0 hG hg0 hg1 h2S h4S he6
    refine false_of_hi9_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hSURJ1 he5 he12 fun r hr ↦ ?_
    fin_cases r <;> first
      | exact he6 | exact he7 | exact he8 | exact he9 | exact he10 | exact he13 | exact he14
      | (exfalso; revert hr; decide)
  have kill_e7 (he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E) : False :=
    kill_e6 (e6_of_e7_n0 hG hg0 hg3 h2S h4S he7)
  by_cases ha1 : a 1 ≠ 0
  · have hv : embedV4 (sparseVec [(6, -a 1), (13, a 0 * g 2 - a 1 * g 1)]) ∈ E :=
      ker_lift_mem_of_spec0 hG h1S h3S [14, 20, 23] [g 2, -a 1, -a 1] rfl
        [(11, [(some 6, 0), (some 13, 2)]), (12, [(some 6, 0), (some 13, 1)])]
        [(6, [(none, 2)]), (11, [(some 6, 0), (some 13, 2)]),
         (13, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
    have hsp : embedV4 (sparseVec [(6, -a 1)]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(6, -a 1)]) =
          embedV4 (sparseVec [(6, -a 1), (13, a 0 * g 2 - a 1 * g 1)]) -
            (a 0 * g 2 - a 1 * g 1) • Pi.single (v4Low 13) 1 := by
        rw [← embedV4_single, ← embedV4_smul, ← embedV4_sub0]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.sub_mem hv (E.smul_mem _ he13)
    exact kill_e6 (single_mem_of_scale0 (neg_ne_zero.mpr ha1) hsp)
  · push Not at ha1
    by_cases ha2 : a 2 ≠ 0
    · have hv : embedV4 (sparseVec [(7, -a 2), (14, a 0 * g 3 - a 2 * g 1)]) ∈ E :=
        ker_lift_mem_of_spec0 hG h1S h4S [13, 19, 22] [g 3, -a 2, -a 2] rfl
          [(11, [(some 7, 0), (some 14, 2)]), (12, [(some 7, 0), (some 14, 1)])]
          [(7, [(none, 2)]), (11, [(some 7, 0), (some 14, 2)]),
           (14, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
      have hsp : embedV4 (sparseVec [(7, -a 2)]) ∈ E := by
        have hcomb : embedV4 (sparseVec [(7, -a 2)]) =
            embedV4 (sparseVec [(7, -a 2), (14, a 0 * g 3 - a 2 * g 1)]) -
              (a 0 * g 3 - a 2 * g 1) • Pi.single (v4Low 14) 1 := by
          rw [← embedV4_single, ← embedV4_smul, ← embedV4_sub0]
          congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
        rw [hcomb]; exact E.sub_mem hv (E.smul_mem _ he14)
      exact kill_e7 (single_mem_of_scale0 (neg_ne_zero.mpr ha2) hsp)
    · push Not at ha2
      by_cases hc1 : c 1 ≠ 0
      · have hv : embedV4 (sparseVec [(7, -c 1), (10, -c 2), (14, -c 1 * g 1)]) ∈ E :=
          ker_lift_mem_of_spec0 hG h1S h4S [3, 16, 19, 22] [g 3, -c 2, -c 1, -c 1] rfl
            [(11, [(some 2, 0), (some 14, 3)]), (12, [(some 2, 0), (some 14, 2)]),
             (14, [(some 3, 0), (some 14, 1)])]
            [(7, [(none, 3)]), (10, [(none, 1)]), (11, [(some 2, 0), (some 14, 3)]),
             (13, [(some 3, 0), (some 14, 1)]),
             (14, [(some 3, 0), (some 14, 1), (some 12, 2), (some 11, 3)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
        have hsp : embedV4 (sparseVec [(7, -c 1)]) ∈ E := by
          have hcomb : embedV4 (sparseVec [(7, -c 1)]) =
              embedV4 (sparseVec [(7, -c 1), (10, -c 2), (14, -c 1 * g 1)]) +
                c 2 • Pi.single (v4Low 10) 1 + (c 1 * g 1) • Pi.single (v4Low 14) 1 := by
            rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
              ← embedV4_add, ← embedV4_add]
            congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
          rw [hcomb]; exact E.add_mem (E.add_mem hv (E.smul_mem _ he10)) (E.smul_mem _ he14)
        exact kill_e7 (single_mem_of_scale0 (neg_ne_zero.mpr hc1) hsp)
      · push Not at hc1
        by_cases hc2 : c 2 ≠ 0
        · have hv : embedV4 (sparseVec [(7, -c 2), (9, -c 2), (14, -c 2 * g 1 - c 2 * g 2 + c 3 * g 3)]) ∈ E :=
            ker_lift_mem_of_spec0 hG h1S h4S [4, 17, 19, 22] [g 3, -c 2, -c 2, -c 2] rfl
              [(11, [(some 3, 0), (some 14, 3)]), (12, [(some 3, 0), (some 14, 2)]),
               (13, [(some 3, 0), (some 14, 1)])]
              [(7, [(none, 3)]), (9, [(none, 1)]), (11, [(some 3, 0), (some 14, 3)]),
               (12, [(some 3, 0), (some 14, 1)]),
               (14, [(some 4, 0), (some 13, 1), (some 12, 2), (some 11, 3)])] (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
          have hsp : embedV4 (sparseVec [(7, -c 2)]) ∈ E := by
            have hcomb : embedV4 (sparseVec [(7, -c 2)]) =
                embedV4 (sparseVec [(7, -c 2), (9, -c 2), (14, -c 2 * g 1 - c 2 * g 2 + c 3 * g 3)]) +
                  c 2 • Pi.single (v4Low 9) 1 -
                  (-c 2 * g 1 - c 2 * g 2 + c 3 * g 3) • Pi.single (v4Low 14) 1 := by
              rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
                ← embedV4_add, ← embedV4_sub0]
              congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
            rw [hcomb]; exact E.sub_mem (E.add_mem hv (E.smul_mem _ he9)) (E.smul_mem _ he14)
          exact kill_e7 (single_mem_of_scale0 (neg_ne_zero.mpr hc2) hsp)
        · push Not at hc2
          by_cases hc3 : c 3 ≠ 0
          · have hv : embedV4 (sparseVec [(6, -c 3), (8, -c 3), (13, -c 3 * g 1)]) ∈ E :=
              ker_lift_mem_of_spec0 hG h1S h3S [5, 18, 20, 23] [g 2, -c 3, -c 3, -c 3] rfl
                [(11, [(some 4, 0), (some 13, 3)]), (12, [(some 4, 0), (some 13, 2)]),
                 (13, [(some 4, 0), (some 13, 1)])]
                [(6, [(none, 3)]), (8, [(none, 1)]), (11, [(some 4, 0), (some 13, 3)]),
                 (12, [(some 4, 0), (some 13, 1)]),
                 (13, [(some 4, 0), (some 13, 1), (some 12, 2), (some 11, 3)])] (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
            have hsp : embedV4 (sparseVec [(6, -c 3)]) ∈ E := by
              have hcomb : embedV4 (sparseVec [(6, -c 3)]) =
                  embedV4 (sparseVec [(6, -c 3), (8, -c 3), (13, -c 3 * g 1)]) +
                    c 3 • Pi.single (v4Low 8) 1 + (c 3 * g 1) • Pi.single (v4Low 13) 1 := by
                rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
                  ← embedV4_add, ← embedV4_add]
                congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
              rw [hcomb]; exact E.add_mem (E.add_mem hv (E.smul_mem _ he8)) (E.smul_mem _ he13)
            exact kill_e6 (single_mem_of_scale0 (neg_ne_zero.mpr hc3) hsp)
          · push Not at hc3
            have ha0 : a 0 ≠ 0 := by rcases hnz with h | h | h | h | h | h <;> tauto
            -- `2 ← 3 col=14` (at `a 1 = 0`) gives `g 2 • e_4 + a 0 * g 2 • e_{13} ∈ E`, hence `e_4 ∈ E`!
            have hv4 : embedV4 (sparseVec [(4, g 2), (13, a 0 * g 2)]) ∈ E :=
              ker_lift_mem_of_spec0 hG h2S h3S [14, 20, 23] [g 2, -a 1, -a 1] rfl
                [(11, [(some 6, 0), (some 13, 2)]), (12, [(some 6, 0), (some 13, 1)])]
                [(4, [(none, 0)]), (6, [(none, 2)]), (8, [(none, 1)]),
                 (11, [(some 6, 0), (some 13, 2)]), (12, [(some 6, 0), (some 13, 1)]),
                 (13, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0, ha1] <;> ring)
            have he4 : (Pi.single (v4Low 4) (1 : K) : Vertex 4 → K) ∈ E := by
              have hsp : embedV4 (sparseVec [(4, g 2)]) ∈ E := by
                have hcomb : embedV4 (sparseVec [(4, g 2)]) =
                    embedV4 (sparseVec [(4, g 2), (13, a 0 * g 2)]) -
                      (a 0 * g 2) • Pi.single (v4Low 13) 1 := by
                  rw [← embedV4_single, ← embedV4_smul, ← embedV4_sub0]
                  congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
                rw [hcomb]; exact E.sub_mem hv4 (E.smul_mem _ he13)
              exact single_mem_of_scale0 hg2 hsp
            -- `3 ← 2 col=15` gives `g 1 • e_4 - a 0 • e_6 - a 0 • e_8 ∈ E` ⇒ `e_6 ∈ E`!
            have hv6 : embedV4 (sparseVec [(4, g 1), (6, -a 0), (8, -a 0)]) ∈ E :=
              ker_lift_mem_of_spec0 hG h3S h2S [15, 21, 24] [g 1, -a 0, -a 0] rfl
                [(11, [(some 5, 0), (some 12, 2)]), (12, [(some 5, 0), (some 12, 1)])]
                [(4, [(none, 0)]), (6, [(none, 2)]), (8, [(none, 1)]),
                 (11, [(some 5, 0), (some 12, 2)]), (12, [(some 5, 0), (some 12, 1)]),
                 (13, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
            have hsp6 : embedV4 (sparseVec [(6, -a 0)]) ∈ E := by
              have hcomb : embedV4 (sparseVec [(6, -a 0)]) =
                  embedV4 (sparseVec [(4, g 1), (6, -a 0), (8, -a 0)]) -
                    g 1 • Pi.single (v4Low 4) 1 + a 0 • Pi.single (v4Low 8) 1 := by
                rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
                  ← embedV4_sub0, ← embedV4_add]
                congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
              rw [hcomb]; exact E.add_mem (E.sub_mem hv6 (E.smul_mem _ he4)) (E.smul_mem _ he8)
            exact kill_e6 (single_mem_of_scale0 (neg_ne_zero.mpr ha0) hsp6)

/-! ### Section 4: `uCov6` Hyperplane Engine on `S = {1, 2, 3, 4}` -/

/-- Canonical 6-coordinate hyperplane covector on `{8, 9, 10, 12, 13, 14}` for `{1, 2, 3}`. -/
private def uCov6H0 (g : Fin 4 → K) (w : Fin 15 → K) : K :=
  -g 1 * g 2 * w 8 - g 1 * g 3 * w 9 - g 2 * g 3 * w 10 + g 1 * w 12 + g 2 * w 13 + g 3 * w 14

set_option maxHeartbeats 800000 in
/-- Having `d01 := g 1 • e_{13} - g 2 • e_{12}` in `E = kerImgClosure {1, 2, 3, 4} Q b` generates
the entire 5-dimensional hyperplane `ker(uCov6H0 g)` on `{8, 9, 10, 12, 13, 14}`. -/
private theorem ker_u6_mem_of_d01_S1234_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hd01 : embedV4 (sparseVec [(12, -g 2), (13, g 1)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b) :
    ∀ w : Fin 15 → K,
      (∀ r : Fin 15, r ∉ ({8, 9, 10, 12, 13, 14} : Finset (Fin 15)) → w r = 0) →
      uCov6H0 g w = 0 →
      embedV4 w ∈ kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b := by
  set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b
  have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h2S : (2 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h3S : (3 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h4S : (4 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  -- b1 = e_8 + g 1 • e_{13} via 2 ← 1 on [20, 21], [g 1, -g 2]
  have hd01_g1 : embedV4 (sparseVec [(12, -g 1 * g 2), (13, g 1 ^ 2)]) ∈ E := by
    have heq : embedV4 (sparseVec [(12, -g 1 * g 2), (13, g 1 ^ 2)]) =
        g 1 • embedV4 (sparseVec [(12, -g 2), (13, g 1)]) := by
      rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [heq]; exact E.smul_mem _ hd01
  have hb1_sc : embedV4 (sparseVec [(8, g 1), (13, g 1 ^ 2)]) ∈ E :=
    lift_mem_of_spec0 hG h2S h1S [20, 21] [g 1, -g 2] rfl
      [(12, [(some 12, 1)]), (13, [(some 12, 0)])]
      [(8, [(none, 0)]), (12, [(some 13, 0), (some 12, 1)]), (13, [(some 12, 0)])]
      (by decide) (by decide) hd01_g1
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have hb1 : embedV4 (sparseVec [(8, 1), (13, g 1)]) ∈ E := by
    have heq : embedV4 (sparseVec [(8, 1), (13, g 1)]) =
        (g 1)⁻¹ • embedV4 (sparseVec [(8, g 1), (13, g 1 ^ 2)]) := by
      rw [← embedV4_smul]; congr 1; funext r
      fin_cases r <;> simp [sparseVec] <;> field_simp [hg1] <;> ring
    rw [heq]; exact E.smul_mem _ hb1_sc
  -- b2 = e_9 + g 3 • e_{12} via 1 ← 4 on [17, 19], [g 1, -g 2]
  have hd01_g3 : embedV4 (sparseVec [(12, -g 2 * g 3), (13, g 1 * g 3)]) ∈ E := by
    have heq : embedV4 (sparseVec [(12, -g 2 * g 3), (13, g 1 * g 3)]) =
        g 3 • embedV4 (sparseVec [(12, -g 2), (13, g 1)]) := by
      rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [heq]; exact E.smul_mem _ hd01
  have hb2_sc : embedV4 (sparseVec [(9, g 1), (12, g 1 * g 3)]) ∈ E :=
    lift_mem_of_spec0 hG h1S h4S [17, 19] [g 1, -g 2] rfl
      [(12, [(some 14, 1)]), (13, [(some 14, 0)])]
      [(9, [(none, 0)]), (12, [(some 14, 0)]), (14, [(some 13, 0), (some 12, 1)])]
      (by decide) (by decide) hd01_g3
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have hb2 : embedV4 (sparseVec [(9, 1), (12, g 3)]) ∈ E := by
    have heq : embedV4 (sparseVec [(9, 1), (12, g 3)]) =
        (g 1)⁻¹ • embedV4 (sparseVec [(9, g 1), (12, g 1 * g 3)]) := by
      rw [← embedV4_smul]; congr 1; funext r
      fin_cases r <;> simp [sparseVec] <;> field_simp [hg1] <;> ring
    rw [heq]; exact E.smul_mem _ hb2_sc
  -- b4 = e_{10} + g 3 • e_{13} via 3 ← 4 on [17, 19], [g 1, -g 2]
  have hb4_raw : embedV4 (sparseVec [(9, -g 2), (10, g 1), (12, -g 2 * g 3), (13, g 1 * g 3)]) ∈ E :=
    lift_mem_of_spec0 hG h3S h4S [17, 19] [g 1, -g 2] rfl
      [(12, [(some 14, 1)]), (13, [(some 14, 0)])]
      [(9, [(none, 1)]), (10, [(none, 0)]), (12, [(some 14, 1)]), (13, [(some 14, 0)]),
       (14, [(some 13, 0), (some 12, 1)])] (by decide) (by decide) hd01_g3
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have hb4 : embedV4 (sparseVec [(10, 1), (13, g 3)]) ∈ E := by
    have heq : embedV4 (sparseVec [(10, 1), (13, g 3)]) =
        (g 1)⁻¹ • (embedV4 (sparseVec [(9, -g 2), (10, g 1), (12, -g 2 * g 3), (13, g 1 * g 3)]) +
          g 2 • embedV4 (sparseVec [(9, 1), (12, g 3)])) := by
      rw [← embedV4_smul, ← embedV4_add, ← embedV4_smul]; congr 1; funext r
      fin_cases r <;> simp [sparseVec] <;> field_simp [hg1] <;> ring
    rw [heq]; exact E.smul_mem _ (E.add_mem hb4_raw (E.smul_mem _ hb2))
  -- b3 = e_9 + g 1 • e_{14} via 4 ← 1 on [20, 21], [g 1, -g 2]
  have hb3_raw : embedV4 (sparseVec [(8, -g 2), (9, g 1), (13, -g 1 * g 2), (14, g 1 ^ 2)]) ∈ E :=
    lift_mem_of_spec0 hG h4S h1S [20, 21] [g 1, -g 2] rfl
      [(12, [(some 12, 1)]), (13, [(some 12, 0)])]
      [(8, [(none, 1)]), (9, [(none, 0)]), (12, [(some 13, 0), (some 12, 1)]),
       (13, [(some 12, 1)]), (14, [(some 12, 0)])] (by decide) (by decide) hd01_g1
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have hb3 : embedV4 (sparseVec [(9, 1), (14, g 1)]) ∈ E := by
    have heq : embedV4 (sparseVec [(9, 1), (14, g 1)]) =
        (g 1)⁻¹ • (embedV4 (sparseVec [(8, -g 2), (9, g 1), (13, -g 1 * g 2), (14, g 1 ^ 2)]) +
          g 2 • embedV4 (sparseVec [(8, 1), (13, g 1)])) := by
      rw [← embedV4_smul, ← embedV4_add, ← embedV4_smul]; congr 1; funext r
      fin_cases r <;>
        simp [sparseVec, -mul_eq_zero, -zero_eq_mul, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff] <;> field_simp [hg1] <;> ring
    rw [heq]; exact E.smul_mem _ (E.add_mem hb3_raw (E.smul_mem _ hb1))
  -- d02 = g 1 • e_{14} - g 3 • e_{12} = b3 - b2
  have hd02 : embedV4 (sparseVec [(12, -g 3), (14, g 1)]) ∈ E := by
    have heq : embedV4 (sparseVec [(12, -g 3), (14, g 1)]) =
        embedV4 (sparseVec [(9, 1), (14, g 1)]) - embedV4 (sparseVec [(9, 1), (12, g 3)]) := by
      rw [← embedV4_sub0]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [heq]; exact E.sub_mem hb3 hb2
  -- Express any `w` supported on `{8, 9, 10, 12, 13, 14}` with `uCov6H0 g w = 0` via `{b1, b2, b4, d01, d02}`!
  intro w hw_supp huc
  have hcomb : embedV4 w =
      w 8 • embedV4 (sparseVec [(8, 1), (13, g 1)]) +
      w 9 • embedV4 (sparseVec [(9, 1), (12, g 3)]) +
      w 10 • embedV4 (sparseVec [(10, 1), (13, g 3)]) +
      ((w 13 - g 1 * w 8 - g 3 * w 10) / g 1) • embedV4 (sparseVec [(12, -g 2), (13, g 1)]) +
      (w 14 / g 1) • embedV4 (sparseVec [(12, -g 3), (14, g 1)]) := by
    simp only [← embedV4_smul, ← embedV4_add]
    congr 1; funext r
    unfold uCov6H0 at huc
    fin_cases r <;> first
      | (rw [hw_supp _ (by decide)]; simp [sparseVec]; done)
      | (simp [sparseVec]; done)
      | (simp [sparseVec, -mul_eq_zero, -zero_eq_mul, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]; field_simp [hg1]; done)
      | (simp [sparseVec, -mul_eq_zero, -zero_eq_mul, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]; field_simp [hg1]; ring; done)
      | (simp [sparseVec, -mul_eq_zero, -zero_eq_mul, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]; field_simp [hg1]; change w 12 * g 1 = _; linear_combination huc)
  rw [hcomb]
  exact E.add_mem (E.add_mem (E.add_mem (E.add_mem
    (E.smul_mem _ hb1) (E.smul_mem _ hb2)) (E.smul_mem _ hb4)) (E.smul_mem _ hd01))
    (E.smul_mem _ hd02)

private theorem d01_of_b0_S1234_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg2 : g 2 ≠ 0)
    (hb0 : embedV4 (sparseVec [(8, 1), (12, g 2)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b) :
    embedV4 (sparseVec [(12, -g 2), (13, g 1)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b := by
  set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b
  have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h3S : (3 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have hin : embedV4 (sparseVec [(8, g 1), (12, g 1 * g 2)]) ∈ E := by
    have heq : embedV4 (sparseVec [(8, g 1), (12, g 1 * g 2)]) =
        g 1 • embedV4 (sparseVec [(8, 1), (12, g 2)]) := by
      rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [heq]; exact E.smul_mem _ hb0
  have hout : embedV4 (sparseVec [(12, -(g 2 ^ 2)), (13, g 1 * g 2)]) ∈ E :=
    lift_mem_of_spec0 hG h3S h1S [18, 20] [g 1, -g 2] rfl
      [(8, [(none, 0)]), (12, [(some 13, 0)]), (13, [(some 13, 0), (some 12, 1)])]
      [(12, [(some 13, 1)]), (13, [(some 13, 0)])] (by decide) (by decide) hin
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have heq : embedV4 (sparseVec [(12, -g 2), (13, g 1)]) =
      (g 2)⁻¹ • embedV4 (sparseVec [(12, -(g 2 ^ 2)), (13, g 1 * g 2)]) := by
    rw [← embedV4_smul]; congr 1; funext r
    fin_cases r <;> simp [sparseVec] <;> field_simp [hg2] <;> ring
  rw [heq]; exact E.smul_mem _ hout

private theorem d01_of_b1_S1234_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0)
    (hb1 : embedV4 (sparseVec [(8, 1), (13, g 1)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b) :
    embedV4 (sparseVec [(12, -g 2), (13, g 1)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b := by
  set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b
  have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h3S : (3 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have hin : embedV4 (sparseVec [(8, -g 2), (13, -g 1 * g 2)]) ∈ E := by
    have heq : embedV4 (sparseVec [(8, -g 2), (13, -g 1 * g 2)]) =
        (-g 2) • embedV4 (sparseVec [(8, 1), (13, g 1)]) := by
      rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [heq]; exact E.smul_mem _ hb1
  have hout : embedV4 (sparseVec [(12, -g 1 * g 2), (13, g 1 ^ 2)]) ∈ E :=
    lift_mem_of_spec0 hG h1S h3S [20, 21] [g 1, -g 2] rfl
      [(8, [(none, 1)]), (12, [(some 13, 0), (some 12, 1)]), (13, [(some 12, 1)])]
      [(12, [(some 12, 1)]), (13, [(some 12, 0)])] (by decide) (by decide) hin
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have heq : embedV4 (sparseVec [(12, -g 2), (13, g 1)]) =
      (g 1)⁻¹ • embedV4 (sparseVec [(12, -g 1 * g 2), (13, g 1 ^ 2)]) := by
    rw [← embedV4_smul]; congr 1; funext r
    fin_cases r <;> simp [sparseVec] <;> field_simp [hg1] <;> ring
  rw [heq]; exact E.smul_mem _ hout

private theorem d01_of_b2_S1234_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg3 : g 3 ≠ 0)
    (hb2 : embedV4 (sparseVec [(9, 1), (12, g 3)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b) :
    embedV4 (sparseVec [(12, -g 2), (13, g 1)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b := by
  set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q b
  have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h4S : (4 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have hin : embedV4 (sparseVec [(9, g 1), (12, g 1 * g 3)]) ∈ E := by
    have heq : embedV4 (sparseVec [(9, g 1), (12, g 1 * g 3)]) =
        g 1 • embedV4 (sparseVec [(9, 1), (12, g 3)]) := by
      rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
    rw [heq]; exact E.smul_mem _ hb2
  have hout : embedV4 (sparseVec [(12, -g 2 * g 3), (13, g 1 * g 3)]) ∈ E :=
    lift_mem_of_spec0 hG h4S h1S [17, 19] [g 1, -g 2] rfl
      [(9, [(none, 0)]), (12, [(some 14, 0)]), (14, [(some 13, 0), (some 12, 1)])]
      [(12, [(some 14, 1)]), (13, [(some 14, 0)])] (by decide) (by decide) hin
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
  have heq : embedV4 (sparseVec [(12, -g 2), (13, g 1)]) =
      (g 3)⁻¹ • embedV4 (sparseVec [(12, -g 2 * g 3), (13, g 1 * g 3)]) := by
    rw [← embedV4_smul]; congr 1; funext r
    fin_cases r <;> simp [sparseVec] <;> field_simp [hg3] <;> ring
  rw [heq]; exact E.smul_mem _ hout

/-- Once `d01 ∈ E` and `e_6 ∈ E` on `S = {1, 2, 3, 4}`, ANY vector `w` in `E` supported on
`{5, 6, 7, 8, 9, 10, 12, 13, 14}` with `uCov6H0 g w ≠ 0` gives `e_{13} ∈ E`, hence `False`! -/
private theorem false_of_d01_e6_and_out_S1234_n0 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0)
    (hd01 : embedV4 (sparseVec [(12, -g 2), (13, g 1)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃))
    (he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃))
    {w : Fin 15 → K}
    (hwE : embedV4 w ∈ kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃))
    (hw_supp : ∀ r : Fin 15, r ∉ ({5, 6, 7, 8, 9, 10, 12, 13, 14} : Finset (Fin 15)) → w r = 0)
    (huc : uCov6H0 g w ≠ 0) :
    False := by
  set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)
  have he5 := e5_mem_S1234_n0 hG hg0
  have he7 := e7_of_e6_n0 hG hg0 hg1 (by decide) (by decide) he6
  let α : K := uCov6H0 g w / g 2
  have hα_ne : α ≠ 0 := div_ne_zero huc hg2
  let w0 : Fin 15 → K := fun r ↦ w r - sparseVec [(5, w 5), (6, w 6), (7, w 7), (13, α)] r
  have hw0_mem : embedV4 w0 ∈ E :=
    ker_u6_mem_of_d01_S1234_n0 hG hg1 hg2 hg3 hd01 w0
      (fun r hr ↦ by
        dsimp only [w0]
        fin_cases r <;> first
          | (exfalso; apply hr; decide)
          | (rw [hw_supp _ (by decide)]; simp [sparseVec]; done)
          | (simp [sparseVec]; done))
      (by dsimp only [w0, α]; unfold uCov6H0; simp [sparseVec]; field_simp [hg2]; ring)
  have he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈ E := by
    have hsp : embedV4 (sparseVec [(13, α)]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(13, α)]) =
          embedV4 w - embedV4 w0 -
            w 5 • Pi.single (v4Low 5) 1 - w 6 • Pi.single (v4Low 6) 1 -
            w 7 • Pi.single (v4Low 7) 1 := by
        rw [← embedV4_single, ← embedV4_single, ← embedV4_single,
          ← embedV4_smul, ← embedV4_smul, ← embedV4_smul,
          ← embedV4_sub0, ← embedV4_sub0, ← embedV4_sub0, ← embedV4_sub0]
        congr 1; funext r; dsimp only [Pi.sub_apply, w0]
        fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]
      exact E.sub_mem (E.sub_mem (E.sub_mem (E.sub_mem hwE hw0_mem)
        (E.smul_mem _ he5)) (E.smul_mem _ he6)) (E.smul_mem _ he7)
    exact single_mem_of_scale0 hα_ne hsp
  exact false_of_e13_mem_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz he13

set_option maxHeartbeats 800000 in
/-- **2-Term Trigger (`α • e_6 + β • e_{13} ∈ E`, `β ≠ 0`) → `False` on `S = {1, 2, 3, 4}`:**
uses `eta_613` (`[23, 24, 18]`) to simultaneously extract `b0 = e_8 + g 2 • e_{12}` AND `e_7`! -/
private theorem false_of_e6_e13_S1234_n0 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0)
    {α β : K} (hβ : β ≠ 0)
    (hv : embedV4 (sparseVec [(6, α), (13, β)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)
  by_cases hα0 : α = 0
  · have he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈ E := by
      have heq : embedV4 (sparseVec [(13, β)]) = embedV4 (sparseVec [(6, α), (13, β)]) := by
        congr 1; funext r; fin_cases r <;> simp [sparseVec, hα0]
      exact single_mem_of_scale0 hβ (heq ▸ hv)
    exact false_of_e13_mem_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz he13
  · have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have h2S : (2 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have h3S : (3 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have h4S : (4 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have he5 := e5_mem_S1234_n0 hG hg0
    have hvg : embedV4 (sparseVec [(6, α * g 1 * g 2), (13, β * g 1 * g 2)]) ∈ E := by
      have heq : embedV4 (sparseVec [(6, α * g 1 * g 2), (13, β * g 1 * g 2)]) =
          (g 1 * g 2) • embedV4 (sparseVec [(6, α), (13, β)]) := by
        rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [heq]; exact E.smul_mem _ hv
    -- (T1 - T2) on [23, 24, 18], [α*g1*g2, -α*g2^2, β*g1] = -α*g2^2 • e_5 + β*g1 • (e_8 + g2•e_{12})!
    have hd12 : embedV4 (sparseVec [(5, -(α * g 2 ^ 2)), (8, β * g 1), (12, β * g 1 * g 2)]) ∈ E :=
      lift_diff_mem_of_spec0 hG h1S h2S h2S
        [23, 24, 18] [α * g 1 * g 2, -(α * g 2 ^ 2), β * g 1] rfl
        [(6, [(none, 0)]), (11, [(some 13, 0), (some 12, 1)]), (13, [(some 11, 0), (some 13, 2)])]
        [(5, [(none, 1)]), (6, [(none, 0)]), (8, [(none, 2)]),
         (11, [(some 13, 0), (some 12, 1)]), (12, [(some 11, 1), (some 13, 2)]),
         (13, [(some 11, 0), (some 13, 2)])]
        [(6, [(none, 0)]), (11, [(some 13, 0), (some 12, 1)]), (13, [(some 11, 0), (some 13, 2)])]
        (by decide) (by decide) (by decide) hvg
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
    have hb0 : embedV4 (sparseVec [(8, 1), (12, g 2)]) ∈ E := by
      have heq : embedV4 (sparseVec [(8, 1), (12, g 2)]) =
          (β * g 1)⁻¹ • (embedV4 (sparseVec [(5, -(α * g 2 ^ 2)), (8, β * g 1), (12, β * g 1 * g 2)]) +
            (α * g 2 ^ 2) • Pi.single (v4Low 5) 1) := by
        rw [← embedV4_single, ← embedV4_smul, ← embedV4_add, ← embedV4_smul]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> field_simp [hβ, hg1] <;> ring
      rw [heq]; exact E.smul_mem _ (E.add_mem hd12 (E.smul_mem _ he5))
    have hd01 := d01_of_b0_S1234_n0 hG hg2 hb0
    -- (T4 - T3) on [23, 24, 18] = α*g1*g2 • e_7 + β*g1 • (e_{10} + g2•e_{14})!
    have hd43 : embedV4 (sparseVec [(7, α * g 1 * g 2), (10, β * g 1), (14, β * g 1 * g 2)]) ∈ E :=
      lift_diff_mem_of_spec0 hG h4S h3S h2S
        [23, 24, 18] [α * g 1 * g 2, -(α * g 2 ^ 2), β * g 1] rfl
        [(6, [(none, 0)]), (11, [(some 13, 0), (some 12, 1)]), (13, [(some 11, 0), (some 13, 2)])]
        [(6, [(none, 1)]), (7, [(none, 0)]), (10, [(none, 2)]),
         (11, [(some 13, 0), (some 12, 1)]), (13, [(some 11, 1), (some 13, 2)]),
         (14, [(some 11, 0), (some 13, 2)])]
        [(6, [(none, 1)]), (11, [(some 13, 0), (some 12, 1)]), (13, [(some 11, 1), (some 13, 2)])]
        (by decide) (by decide) (by decide) hvg
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
    have hker10 : embedV4 (sparseVec [(10, β * g 1), (14, β * g 1 * g 2)]) ∈ E :=
      ker_u6_mem_of_d01_S1234_n0 hG hg1 hg2 hg3 hd01 _
        (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | simp [sparseVec])
        (by unfold uCov6H0; simp [sparseVec]; ring)
    have he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E := by
      have hsp : embedV4 (sparseVec [(7, α * g 1 * g 2)]) ∈ E := by
        have hcomb : embedV4 (sparseVec [(7, α * g 1 * g 2)]) =
            embedV4 (sparseVec [(7, α * g 1 * g 2), (10, β * g 1), (14, β * g 1 * g 2)]) -
              embedV4 (sparseVec [(10, β * g 1), (14, β * g 1 * g 2)]) := by
          rw [← embedV4_sub0]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
        rw [hcomb]; exact E.sub_mem hd43 hker10
      exact single_mem_of_scale0 (mul_ne_zero (mul_ne_zero hα0 hg1) hg2) hsp
    have he6 := e6_of_e7_n0 hG hg0 hg3 (by decide) (by decide) he7
    refine false_of_d01_e6_and_out_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz hd01 he6 hv
      (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | simp [sparseVec]) ?_
    rw [show uCov6H0 g (sparseVec [(6, α), (13, β)]) = β * g 2 by unfold uCov6H0; simp [sparseVec]; ring]
    exact mul_ne_zero hβ hg2

set_option maxHeartbeats 800000 in
/-- **Mirror 2-Term Trigger (`α • e_7 + γ • e_{14} ∈ E`, `γ ≠ 0`) → `False` on `S = {1, 2, 3, 4}`:**
uses `eta_714c` (`[22, 24, 17]`) to simultaneously extract `b2 = e_9 + g 3 • e_{12}` AND `e_7`! -/
private theorem false_of_e7_e14_S1234_n0 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0)
    {α γ : K} (hγ : γ ≠ 0)
    (hv : embedV4 (sparseVec [(7, α), (14, γ)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)
  by_cases hα0 : α = 0
  · have he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ E := by
      have heq : embedV4 (sparseVec [(14, γ)]) = embedV4 (sparseVec [(7, α), (14, γ)]) := by
        congr 1; funext r; fin_cases r <;> simp [sparseVec, hα0]
      exact single_mem_of_scale0 hγ (heq ▸ hv)
    exact false_of_e13_mem_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz
      (e13_of_e14_n0 hG hg3 (by decide) (by decide) he14)
  · have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have h2S : (2 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have h3S : (3 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have h4S : (4 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
    have he5 := e5_mem_S1234_n0 hG hg0
    have hvg : embedV4 (sparseVec [(7, α * g 1 * g 2), (14, γ * g 1 * g 2)]) ∈ E := by
      have heq : embedV4 (sparseVec [(7, α * g 1 * g 2), (14, γ * g 1 * g 2)]) =
          (g 1 * g 2) • embedV4 (sparseVec [(7, α), (14, γ)]) := by
        rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [heq]; exact E.smul_mem _ hv
    -- (T1 - T2) on [22, 24, 17], [α*g1*g2, -α*g2*g3, γ*g1] = -α*g2*g3 • e_5 + γ*g1 • (e_9 + g3•e_{12})!
    have hd12 : embedV4 (sparseVec [(5, -(α * g 2 * g 3)), (9, γ * g 1), (12, γ * g 1 * g 3)]) ∈ E :=
      lift_diff_mem_of_spec0 hG h1S h2S h2S
        [22, 24, 17] [α * g 1 * g 2, -(α * g 2 * g 3), γ * g 1] rfl
        [(7, [(none, 0)]), (11, [(some 14, 0), (some 12, 1)]), (14, [(some 11, 0), (some 13, 2)])]
        [(5, [(none, 1)]), (7, [(none, 0)]), (9, [(none, 2)]),
         (11, [(some 14, 0), (some 12, 1)]), (12, [(some 11, 1), (some 14, 2)]),
         (14, [(some 11, 0), (some 13, 2)])]
        [(7, [(none, 0)]), (11, [(some 14, 0), (some 12, 1)]), (14, [(some 11, 0), (some 13, 2)])]
        (by decide) (by decide) (by decide) hvg
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
    have hb2 : embedV4 (sparseVec [(9, 1), (12, g 3)]) ∈ E := by
      have heq : embedV4 (sparseVec [(9, 1), (12, g 3)]) =
          (γ * g 1)⁻¹ • (embedV4 (sparseVec [(5, -(α * g 2 * g 3)), (9, γ * g 1), (12, γ * g 1 * g 3)]) +
            (α * g 2 * g 3) • Pi.single (v4Low 5) 1) := by
        rw [← embedV4_single, ← embedV4_smul, ← embedV4_add, ← embedV4_smul]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> field_simp [hγ, hg1] <;> ring
      rw [heq]; exact E.smul_mem _ (E.add_mem hd12 (E.smul_mem _ he5))
    have hd01 := d01_of_b2_S1234_n0 hG hg3 hb2
    -- (T4 - T3) on [22, 24, 17] = -α*g1*g2 • e_7 - γ*g1 • (e_{10} + g2•e_{14})!
    have hd43 : embedV4 (sparseVec [(7, -(α * g 1 * g 2)), (10, -(γ * g 1)), (14, -(γ * g 1 * g 2))]) ∈ E :=
      lift_diff_mem_of_spec0 hG h4S h3S h2S
        [22, 24, 17] [α * g 1 * g 2, -(α * g 2 * g 3), γ * g 1] rfl
        [(7, [(none, 0)]), (11, [(some 14, 0), (some 12, 1)]), (14, [(some 11, 0), (some 13, 2)])]
        [(6, [(none, 1)]), (11, [(some 14, 0), (some 12, 1)]), (13, [(some 11, 1), (some 14, 2)])]
        [(6, [(none, 1)]), (7, [(none, 0)]), (10, [(none, 2)]),
         (11, [(some 14, 0), (some 12, 1)]), (13, [(some 11, 1), (some 14, 2)]),
         (14, [(some 11, 0), (some 13, 2)])]
        (by decide) (by decide) (by decide) hvg
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
    have hker10 : embedV4 (sparseVec [(10, -(γ * g 1)), (14, -(γ * g 1 * g 2))]) ∈ E :=
      ker_u6_mem_of_d01_S1234_n0 hG hg1 hg2 hg3 hd01 _
        (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | simp [sparseVec])
        (by unfold uCov6H0; simp [sparseVec]; ring)
    have he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E := by
      have hsp : embedV4 (sparseVec [(7, -(α * g 1 * g 2))]) ∈ E := by
        have hcomb : embedV4 (sparseVec [(7, -(α * g 1 * g 2))]) =
            embedV4 (sparseVec [(7, -(α * g 1 * g 2)), (10, -(γ * g 1)), (14, -(γ * g 1 * g 2))]) -
              embedV4 (sparseVec [(10, -(γ * g 1)), (14, -(γ * g 1 * g 2))]) := by
          rw [← embedV4_sub0]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
        rw [hcomb]; exact E.sub_mem hd43 hker10
      exact single_mem_of_scale0 (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hα0 hg1) hg2)) hsp
    have he6 := e6_of_e7_n0 hG hg0 hg3 (by decide) (by decide) he7
    refine false_of_d01_e6_and_out_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz hd01 he6 hv
      (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | simp [sparseVec]) ?_
    rw [show uCov6H0 g (sparseVec [(7, α), (14, γ)]) = γ * g 3 by unfold uCov6H0; simp [sparseVec]; ring]
    exact mul_ne_zero hγ hg3

set_option maxHeartbeats 800000 in
/-- Once `d01 ∈ E` and `e_6 ∈ E` on `S = {1, 2, 3, 4}`, ALL FIVE binomial equations follow in one stroke! -/
private theorem eq_binomial_of_d01_e6_S1234_n0 {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hnz : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0)
    (hd01 : embedV4 (sparseVec [(12, -g 2), (13, g 1)]) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃))
    (he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)) :
    c 1 * g 1 = c 2 * g 2 ∧ c 2 * g 2 = c 3 * g 3 ∧
    a 0 * g 2 = a 1 * g 1 ∧ a 0 * g 3 = a 2 * g 1 ∧
    a 3 * g 3 = a 4 * g 2 := by
  have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h3S : (3 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have h4S : (4 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
  have kill_out {w : Fin 15 → K} :=
    @false_of_d01_e6_and_out_S1234_n0 K _ Q hP x₀ x₁ x₂ x₃ hα hN c a g hG hg0 hg1 hg2 hg3 hnz hd01 he6 w
  have hc12 : c 1 * g 1 = c 2 * g 2 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec0 hG h1S h4S [3, 16, 19, 22] [g 3, -c 2, -c 1, -c 1] rfl
      [(11, [(some 2, 0), (some 14, 3)]), (12, [(some 2, 0), (some 14, 2)]),
       (14, [(some 3, 0), (some 14, 1)])]
      [(7, [(none, 3)]), (10, [(none, 1)]), (11, [(some 2, 0), (some 14, 3)]),
       (13, [(some 3, 0), (some 14, 1)]),
       (14, [(some 3, 0), (some 14, 1), (some 12, 2), (some 11, 3)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | (simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)) ?_
    intro h0
    apply neg_ne_zero.mpr (mul_ne_zero hg3 (sub_ne_zero.mpr hne))
    rw [← h0]; unfold uCov6H0
    simp [lookupSpec0, evalTerms0, getK0, cagVec, hg0, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  have hc23 : c 2 * g 2 = c 3 * g 3 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec0 hG h1S h4S [4, 17, 19, 22] [g 3, -c 2, -c 2, -c 2] rfl
      [(11, [(some 3, 0), (some 14, 3)]), (12, [(some 3, 0), (some 14, 2)]),
       (13, [(some 3, 0), (some 14, 1)])]
      [(7, [(none, 3)]), (9, [(none, 1)]), (11, [(some 3, 0), (some 14, 3)]),
       (12, [(some 3, 0), (some 14, 1)]),
       (14, [(some 4, 0), (some 13, 1), (some 12, 2), (some 11, 3)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | (simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)) ?_
    intro h0
    apply neg_ne_zero.mpr (mul_ne_zero hg3 (sub_ne_zero.mpr hne))
    rw [← h0]; unfold uCov6H0
    simp [lookupSpec0, evalTerms0, getK0, cagVec, hg0, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  have ha01 : a 0 * g 2 = a 1 * g 1 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec0 hG h1S h3S [14, 20, 23] [g 2, -a 1, -a 1] rfl
      [(11, [(some 6, 0), (some 13, 2)]), (12, [(some 6, 0), (some 13, 1)])]
      [(6, [(none, 2)]), (11, [(some 6, 0), (some 13, 2)]),
       (13, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | (simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)) ?_
    intro h0
    apply mul_ne_zero hg2 (sub_ne_zero.mpr hne)
    rw [← h0]; unfold uCov6H0
    simp [lookupSpec0, evalTerms0, getK0, cagVec, hg0, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  have ha02 : a 0 * g 3 = a 2 * g 1 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec0 hG h1S h4S [13, 19, 22] [g 3, -a 2, -a 2] rfl
      [(11, [(some 7, 0), (some 14, 2)]), (12, [(some 7, 0), (some 14, 1)])]
      [(7, [(none, 2)]), (11, [(some 7, 0), (some 14, 2)]),
       (14, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | (simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)) ?_
    intro h0
    apply mul_ne_zero hg3 (sub_ne_zero.mpr hne)
    rw [← h0]; unfold uCov6H0
    simp [lookupSpec0, evalTerms0, getK0, cagVec, hg0, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  have ha34 : a 3 * g 3 = a 4 * g 2 := by
    by_contra hne
    have hv := ker_lift_mem_of_spec0 hG h1S h4S [8, 17, 19] [g 3, -a 4, -a 4] rfl
      [(12, [(some 9, 0), (some 14, 2)]), (13, [(some 9, 0), (some 14, 1)])]
      [(9, [(none, 1)]), (12, [(some 9, 0), (some 14, 1)]),
       (14, [(some 8, 0), (some 13, 1), (some 12, 2)])] (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
      (fun _ ↦ rfl)
    refine kill_out hv (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | (simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)) ?_
    intro h0
    apply mul_ne_zero hg3 (sub_ne_zero.mpr hne)
    rw [← h0]; unfold uCov6H0
    simp [lookupSpec0, evalTerms0, getK0, cagVec, -mul_eq_mul_left_iff,
      -mul_eq_mul_right_iff]; ring
  exact ⟨hc12, hc23, ha01, ha02, ha34⟩

set_option maxHeartbeats 800000 in
/-- On any `S ⊇ {2, 3, 4}`, when `g 1 + g 2 ≠ 0 ∨ g 2 + g 3 ≠ 0`, `a 3 = 0`, `a 4 ≠ 0`,
having `e_8 ∈ E` gives `e_{13} ∈ E`! -/
private theorem e13_of_e8_a3_zero_n0 {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hg_ne : g 1 + g 2 ≠ 0 ∨ g 2 + g 3 ≠ 0)
    (ha3 : a 3 = 0) (ha4 : a 4 ≠ 0)
    {S : Finset (Fin 5)} (h2S : (2 : Fin 5) ∈ S) (h3S : (3 : Fin 5) ∈ S) (h4S : (4 : Fin 5) ∈ S)
    (he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b) :
    (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈ kerImgClosure S Q b := by
  set E := kerImgClosure S Q b
  by_cases hg12 : g 1 + g 2 ≠ 0
  · have hv3 : embedV4 (sparseVec [(8, -(g 2 ^ 2)), (13, -(g 1 * g 2 * (g 1 + g 2)))]) ∈ E :=
      lift_mem_of_spec0 hG h3S h2S [20, 21, 18] [g 1 * g 2, -(g 2 ^ 2), -(g 1 ^ 2)] rfl
        [(8, [(none, 0)]), (12, [(some 13, 0), (some 12, 1)]), (13, [(some 12, 0), (some 13, 2)])]
        [(8, [(none, 1)]), (12, [(some 13, 0), (some 12, 1)]), (13, [(some 12, 1), (some 13, 2)])]
        (by decide) (by decide) (embedV4_single_mem0 he8 (g 1 * g 2))
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
    have hsp : embedV4 (sparseVec [(13, -(g 1 * g 2 * (g 1 + g 2)))]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(13, -(g 1 * g 2 * (g 1 + g 2)))]) =
          embedV4 (sparseVec [(8, -(g 2 ^ 2)), (13, -(g 1 * g 2 * (g 1 + g 2)))]) +
            g 2 ^ 2 • Pi.single (v4Low 8) 1 := by
        rw [← embedV4_single, ← embedV4_smul, ← embedV4_add]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.add_mem hv3 (E.smul_mem _ he8)
    exact single_mem_of_scale0 (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hg1 hg2) hg12)) hsp
  · push Not at hg12
    have hg23 : g 2 + g 3 ≠ 0 := hg_ne.resolve_left (not_not.mpr hg12)
    have hg2_eq : g 2 = -g 1 := by linear_combination hg12
    -- `2 ← 4 col=8` at `a 3 = 0, g 2 = -g 1` gives `-a 4 • e_9 ∈ E`!
    have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E :=
      single_mem_of_scale0 (neg_ne_zero.mpr ha4)
        (ker_lift_mem_of_spec0 hG h2S h4S [8, 17, 19] [g 3, -a 4, -a 4] rfl
          [(12, [(some 9, 0), (some 14, 2)]), (13, [(some 9, 0), (some 14, 1)])]
          [(9, [(none, 2)]), (12, [(some 9, 0), (some 14, 2)]),
           (14, [(some 8, 0), (some 13, 1), (some 12, 2)])] (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, ha3, hg2_eq] <;> ring))
    -- `4 ← 2` on `eta_e8` at `g 2 = -g 1` gives `-g 1^2 • e_8 - g 1^2 • e_9 - g 1^2 • e_{10} ∈ E` ⇒ `e_{10} ∈ E`!
    have hv4 : embedV4 (sparseVec [(8, -(g 1 ^ 2)), (9, -(g 1 ^ 2)), (10, -(g 1 ^ 2))]) ∈ E :=
      lift_mem_of_spec0 hG h4S h2S [20, 21, 18] [g 1 * g 2, -(g 2 ^ 2), -(g 1 ^ 2)] rfl
        [(8, [(none, 0)]), (12, [(some 13, 0), (some 12, 1)]), (13, [(some 12, 0), (some 13, 2)])]
        [(8, [(none, 1)]), (9, [(none, 0)]), (10, [(none, 2)]),
         (12, [(some 13, 0), (some 12, 1)]), (13, [(some 12, 1), (some 13, 2)]),
         (14, [(some 12, 0), (some 13, 2)])] (by decide) (by decide)
        (embedV4_single_mem0 he8 (g 1 * g 2))
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg2_eq] <;> ring)
    have he10 : (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ E := by
      have hsp : embedV4 (sparseVec [(10, -(g 1 ^ 2))]) ∈ E := by
        have hcomb : embedV4 (sparseVec [(10, -(g 1 ^ 2))]) =
            embedV4 (sparseVec [(8, -(g 1 ^ 2)), (9, -(g 1 ^ 2)), (10, -(g 1 ^ 2))]) +
              g 1 ^ 2 • Pi.single (v4Low 8) 1 + g 1 ^ 2 • Pi.single (v4Low 9) 1 := by
          rw [← embedV4_single, ← embedV4_single, ← embedV4_smul, ← embedV4_smul,
            ← embedV4_add, ← embedV4_add]
          congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
        rw [hcomb]; exact E.add_mem (E.add_mem hv4 (E.smul_mem _ he8)) (E.smul_mem _ he9)
      exact single_mem_of_scale0 (neg_ne_zero.mpr (pow_ne_zero 2 hg1)) hsp
    -- `3 ← 2` on `eta_e10` `[16, 17, 18]`, `[g 2, -g 3, -g 3]` gives `-g 3 • e_{10} - g 3*(g 2 + g 3) • e_{13} ∈ E`!
    have hv13 : embedV4 (sparseVec [(10, -g 3), (13, -(g 3 * (g 2 + g 3)))]) ∈ E :=
      lift_mem_of_spec0 hG h3S h2S [16, 17, 18] [g 2, -g 3, -g 3] rfl
        [(10, [(none, 0)]), (13, [(some 14, 0), (some 13, 2)]), (14, [(some 14, 0), (some 13, 1)])]
        [(10, [(none, 1)]), (13, [(some 14, 1), (some 13, 2)]), (14, [(some 14, 0), (some 13, 1)])]
        (by decide) (by decide) (embedV4_single_mem0 he10 (g 2))
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
    have hsp13 : embedV4 (sparseVec [(13, -(g 3 * (g 2 + g 3)))]) ∈ E := by
      have hcomb : embedV4 (sparseVec [(13, -(g 3 * (g 2 + g 3)))]) =
          embedV4 (sparseVec [(10, -g 3), (13, -(g 3 * (g 2 + g 3)))]) +
            g 3 • Pi.single (v4Low 10) 1 := by
        rw [← embedV4_single, ← embedV4_smul, ← embedV4_add]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rw [hcomb]; exact E.add_mem hv13 (E.smul_mem _ he10)
    exact single_mem_of_scale0 (neg_ne_zero.mpr (mul_ne_zero hg3 hg23)) hsp13

/-! ### Section 5: Master Certificate Theorem for `{1, 2, 3}` -/

set_option maxHeartbeats 800000 in
/-- **Certificate-Driven Closure of `{1, 2, 3}` (`g 0 = 0, g 1 ≠ 0, g 2 ≠ 0, g 3 ≠ 0`) off the
codimension-`≥ 2` special locus:**
discharges ALL 766 generic non-survivor supports of `{1, 2, 3}` (1,532 in the `revDirPoly` orbit)
directly from `S2ZClosureBlockedPerturbed Q` via `World2S2ZCertEngine`. -/
theorem n0_on_special_locus_of_s2ZClosureBlockedPerturbed
    {Q : MvPolynomial (Vertex 4) K} (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB x₀ x₁ x₂ x₃) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (g 1 + g 2 = 0 ∧ g 2 + g 3 = 0) ∨
    (c 1 * g 1 = c 2 * g 2 ∧ c 2 * g 2 = c 3 * g 3 ∧
     a 0 * g 2 = a 1 * g 1 ∧ a 0 * g 3 = a 2 * g 1 ∧
     a 3 * g 3 = a 4 * g 2) := by
  by_cases hg_alt : g 1 + g 2 = 0 ∧ g 2 + g 3 = 0
  · exact Or.inl hg_alt
  · right
    have hg_ne : g 1 + g 2 ≠ 0 ∨ g 2 + g 3 ≠ 0 := by
      by_cases h12 : g 1 + g 2 = 0
      · exact Or.inr fun h23 ↦ hg_alt ⟨h12, h23⟩
      · exact Or.inl h12
    have hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
        tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 hW123
    by_cases hnz : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0
    · -- Half 2: Face 1 is surjective (`S = {1, 2, 3, 4}`, `U_same = {11}`).
      set E := kerImgClosure ({1, 2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)
      have h1S : (1 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
      have h2S : (2 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
      have h3S : (3 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
      have h4S : (4 : Fin 5) ∈ ({1, 2, 3, 4} : Finset (Fin 5)) := by decide
      have he5 := e5_mem_S1234_n0 hG hg0
      -- Step 1: `a 0 * g 2 = a 1 * g 1` via `1 ← 3 col=14` + `false_of_e6_e13_S1234_n0`
      have ha01 : a 0 * g 2 = a 1 * g 1 := by
        by_contra hne
        have hv : embedV4 (sparseVec [(6, -a 1), (13, a 0 * g 2 - a 1 * g 1)]) ∈ E :=
          ker_lift_mem_of_spec0 hG h1S h3S [14, 20, 23] [g 2, -a 1, -a 1] rfl
            [(11, [(some 6, 0), (some 13, 2)]), (12, [(some 6, 0), (some 13, 1)])]
            [(6, [(none, 2)]), (11, [(some 6, 0), (some 13, 2)]),
             (13, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
        exact false_of_e6_e13_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz (sub_ne_zero.mpr hne) hv
      -- Step 2: `a 0 * g 3 = a 2 * g 1` via `1 ← 4 col=13` + `false_of_e7_e14_S1234_n0`
      have ha02 : a 0 * g 3 = a 2 * g 1 := by
        by_contra hne
        have hv : embedV4 (sparseVec [(7, -a 2), (14, a 0 * g 3 - a 2 * g 1)]) ∈ E :=
          ker_lift_mem_of_spec0 hG h1S h4S [13, 19, 22] [g 3, -a 2, -a 2] rfl
            [(11, [(some 7, 0), (some 14, 2)]), (12, [(some 7, 0), (some 14, 1)])]
            [(7, [(none, 2)]), (11, [(some 7, 0), (some 14, 2)]),
             (14, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
        exact false_of_e7_e14_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz (sub_ne_zero.mpr hne) hv
      -- Step 3: Case split on `c 3 ≠ 0`
      by_cases hc3 : c 3 ≠ 0
      · -- `1 ← 2 col=5` gives `b0 = e_8 + g 2 • e_{12} ∈ E`, then `1 ← 3 col=5` gives `e_6 ∈ E`!
        have hv_b0 : embedV4 (sparseVec [(5, -(c 3 * g 2)), (8, -(c 3 * g 1)), (12, -(c 3 * g 1 * g 2))]) ∈ E :=
          ker_lift_mem_of_spec0 hG h1S h2S [5, 18, 21, 24]
            [g 1 * g 2, -c 3 * g 1, -c 3 * g 2, -c 3 * g 2] rfl
            [(11, [(some 4, 0), (some 12, 3)]), (12, [(some 4, 0), (some 12, 2)]),
             (13, [(some 4, 0), (some 13, 1)])]
            [(5, [(none, 3)]), (8, [(none, 1)]), (11, [(some 4, 0), (some 12, 3)]),
             (12, [(some 4, 0), (some 13, 1), (some 12, 2), (some 11, 3)]),
             (13, [(some 4, 0), (some 13, 1)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
        have hb0 : embedV4 (sparseVec [(8, 1), (12, g 2)]) ∈ E := by
          have heq : embedV4 (sparseVec [(8, 1), (12, g 2)]) =
              (-(c 3 * g 1))⁻¹ • (embedV4 (sparseVec [(5, -(c 3 * g 2)), (8, -(c 3 * g 1)), (12, -(c 3 * g 1 * g 2))]) +
                (c 3 * g 2) • Pi.single (v4Low 5) 1) := by
            rw [← embedV4_single, ← embedV4_smul, ← embedV4_add, ← embedV4_smul]
            congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> field_simp [hc3, hg1] <;> ring
          rw [heq]; exact E.smul_mem _ (E.add_mem hv_b0 (E.smul_mem _ he5))
        have hd01 := d01_of_b0_S1234_n0 hG hg2 hb0
        have hv_6 : embedV4 (sparseVec [(6, -c 3), (8, -c 3), (13, -(c 3 * g 1))]) ∈ E :=
          ker_lift_mem_of_spec0 hG h1S h3S [5, 18, 20, 23] [g 2, -c 3, -c 3, -c 3] rfl
            [(11, [(some 4, 0), (some 13, 3)]), (12, [(some 4, 0), (some 13, 2)]),
             (13, [(some 4, 0), (some 13, 1)])]
            [(6, [(none, 3)]), (8, [(none, 1)]), (11, [(some 4, 0), (some 13, 3)]),
             (12, [(some 4, 0), (some 13, 1)]),
             (13, [(some 4, 0), (some 13, 1), (some 12, 2), (some 11, 3)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
        have hker8 : embedV4 (sparseVec [(8, -c 3), (13, -(c 3 * g 1))]) ∈ E :=
          ker_u6_mem_of_d01_S1234_n0 hG hg1 hg2 hg3 hd01 _
            (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | simp [sparseVec])
            (by unfold uCov6H0; simp [sparseVec]; ring)
        have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E := by
          have hsp : embedV4 (sparseVec [(6, -c 3)]) ∈ E := by
            have hcomb : embedV4 (sparseVec [(6, -c 3)]) =
                embedV4 (sparseVec [(6, -c 3), (8, -c 3), (13, -(c 3 * g 1))]) -
                  embedV4 (sparseVec [(8, -c 3), (13, -(c 3 * g 1))]) := by
              rw [← embedV4_sub0]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
            rw [hcomb]; exact E.sub_mem hv_6 hker8
          exact single_mem_of_scale0 (neg_ne_zero.mpr hc3) hsp
        exact eq_binomial_of_d01_e6_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz hd01 he6
      · push Not at hc3
        by_cases hc2 : c 2 ≠ 0
        · exfalso
          -- `4 ← 2 col=4` at `c 3 = 0` gives `-c 2 * g 2 • (e_6 + e_8) ∈ E`!
          have hv68_sc : embedV4 (sparseVec [(6, -(c 2 * g 2)), (8, -(c 2 * g 2))]) ∈ E :=
            ker_lift_mem_of_spec0 hG h4S h2S [4, 17, 21, 24]
              [g 1 * g 2, -c 3 * g 1, -c 2 * g 2, -c 2 * g 2] rfl
              [(11, [(some 3, 0), (some 12, 3)]), (12, [(some 3, 0), (some 12, 2)]),
               (14, [(some 4, 0), (some 13, 1)])]
              [(6, [(none, 3)]), (8, [(none, 2)]), (11, [(some 3, 0), (some 12, 3)]),
               (12, [(some 3, 0), (some 12, 2)]),
               (13, [(some 3, 0), (some 14, 1), (some 12, 2), (some 11, 3)])] (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0, hc3] <;> ring)
          by_cases hg12 : g 1 + g 2 ≠ 0
          · have hv68 : embedV4 (sparseVec [(6, g 1 * g 2), (8, g 1 * g 2)]) ∈ E := by
              have heq : embedV4 (sparseVec [(6, g 1 * g 2), (8, g 1 * g 2)]) =
                  (-g 1 / c 2) • embedV4 (sparseVec [(6, -(c 2 * g 2)), (8, -(c 2 * g 2))]) := by
                rw [← embedV4_smul]; congr 1; funext r
                fin_cases r <;> simp [sparseVec] <;> field_simp [hc2] <;> ring
              rw [heq]; exact E.smul_mem _ hv68_sc
            have hd12 : embedV4 (sparseVec [(5, -(g 2 ^ 2)), (8, -(g 1 * (g 1 + g 2))),
                (12, -(g 1 * g 2 * (g 1 + g 2)))]) ∈ E :=
              lift_diff_mem_of_spec0 hG h1S h2S h2S [23, 24, 20, 21, 18]
                [g 1 * g 2, -(g 2 ^ 2), g 1 * g 2, -(g 2 ^ 2), -(g 1 ^ 2)] rfl
                [(6, [(none, 0)]), (8, [(none, 2)]), (11, [(some 13, 0), (some 12, 1)]),
                 (12, [(some 13, 2), (some 12, 3)]),
                 (13, [(some 11, 0), (some 12, 2), (some 13, 4)])]
                [(5, [(none, 1)]), (6, [(none, 0)]), (8, [(none, 4)]),
                 (11, [(some 13, 0), (some 12, 1)]),
                 (12, [(some 11, 1), (some 12, 3), (some 13, 4)]),
                 (13, [(some 11, 0), (some 12, 2), (some 13, 4)])]
                [(6, [(none, 0)]), (8, [(none, 2)]), (11, [(some 13, 0), (some 12, 1)]),
                 (12, [(some 13, 2), (some 12, 3)]),
                 (13, [(some 11, 0), (some 12, 2), (some 13, 4)])]
                (by decide) (by decide) (by decide) hv68
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
            have hb0 : embedV4 (sparseVec [(8, 1), (12, g 2)]) ∈ E := by
              have heq : embedV4 (sparseVec [(8, 1), (12, g 2)]) =
                  (-(g 1 * (g 1 + g 2)))⁻¹ •
                    (embedV4 (sparseVec [(5, -(g 2 ^ 2)), (8, -(g 1 * (g 1 + g 2))),
                      (12, -(g 1 * g 2 * (g 1 + g 2)))]) + g 2 ^ 2 • Pi.single (v4Low 5) 1) := by
                rw [← embedV4_single, ← embedV4_smul, ← embedV4_add, ← embedV4_smul]
                congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> field_simp [hg1, hg12] <;> ring
              rw [heq]; exact E.smul_mem _ (E.add_mem hd12 (E.smul_mem _ he5))
            have hd01 := d01_of_b0_S1234_n0 hG hg2 hb0
            have hb1 : embedV4 (sparseVec [(8, -(c 2 * g 2)), (13, -(c 2 * g 1 * g 2))]) ∈ E :=
              ker_u6_mem_of_d01_S1234_n0 hG hg1 hg2 hg3 hd01 _
                (fun r hr ↦ by fin_cases r <;> first | (exfalso; apply hr; decide) | simp [sparseVec])
                (by unfold uCov6H0; simp [sparseVec]; ring)
            have hv613 : embedV4 (sparseVec [(6, -(c 2 * g 2)), (13, c 2 * g 1 * g 2)]) ∈ E := by
              have hcomb : embedV4 (sparseVec [(6, -(c 2 * g 2)), (13, c 2 * g 1 * g 2)]) =
                  embedV4 (sparseVec [(6, -(c 2 * g 2)), (8, -(c 2 * g 2))]) -
                    embedV4 (sparseVec [(8, -(c 2 * g 2)), (13, -(c 2 * g 1 * g 2))]) := by
                rw [← embedV4_sub0]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
              rw [hcomb]; exact E.sub_mem hv68_sc hb1
            exact false_of_e6_e13_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz
              (mul_ne_zero (mul_ne_zero hc2 hg1) hg2) hv613
          · push Not at hg12
            have hg23 : g 2 + g 3 ≠ 0 := hg_ne.resolve_left (not_not.mpr hg12)
            have hg2_eq : g 2 = -g 1 := by linear_combination hg12
            -- `1 ← 4 col=4` at `c 3 = 0, g 2 = -g 1` gives `-c 2 • (e_7 + e_9) ∈ E`!
            have hv79_sc : embedV4 (sparseVec [(7, -c 2), (9, -c 2)]) ∈ E :=
              ker_lift_mem_of_spec0 hG h1S h4S [4, 17, 19, 22] [g 3, -c 2, -c 2, -c 2] rfl
                [(11, [(some 3, 0), (some 14, 3)]), (12, [(some 3, 0), (some 14, 2)]),
                 (13, [(some 3, 0), (some 14, 1)])]
                [(7, [(none, 3)]), (9, [(none, 1)]), (11, [(some 3, 0), (some 14, 3)]),
                 (12, [(some 3, 0), (some 14, 1)]),
                 (14, [(some 4, 0), (some 13, 1), (some 12, 2), (some 11, 3)])] (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0, hc3, hg2_eq] <;> ring)
            have hv79 : embedV4 (sparseVec [(7, g 3), (9, g 3)]) ∈ E := by
              have heq : embedV4 (sparseVec [(7, g 3), (9, g 3)]) =
                  (-g 3 / c 2) • embedV4 (sparseVec [(7, -c 2), (9, -c 2)]) := by
                rw [← embedV4_smul]; congr 1; funext r
                fin_cases r <;> simp [sparseVec] <;> field_simp [hc2] <;> ring
              rw [heq]; exact E.smul_mem _ hv79_sc
            have hv79_3 : embedV4 (sparseVec [(7, -g 2), (9, -g 2), (14, -(g 1 * (g 2 + g 3)))]) ∈ E :=
              lift_mem_of_spec0 hG h3S h4S [22, 23, 20, 19, 16] [-g 2, g 3, g 3, -g 2, -g 1] rfl
                [(7, [(none, 1)]), (9, [(none, 2)]), (11, [(some 14, 0), (some 13, 1)]),
                 (12, [(some 13, 2), (some 14, 3)]),
                 (14, [(some 11, 1), (some 12, 2), (some 14, 4)])]
                [(7, [(none, 0)]), (9, [(none, 3)]), (11, [(some 14, 0), (some 13, 1)]),
                 (12, [(some 13, 2), (some 14, 3)]),
                 (14, [(some 11, 0), (some 12, 3), (some 14, 4)])]
                (by decide) (by decide) hv79
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring)
            have he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ E := by
              have hsp : embedV4 (sparseVec [(14, -(g 1 * (g 2 + g 3)))]) ∈ E := by
                have hcomb : embedV4 (sparseVec [(14, -(g 1 * (g 2 + g 3)))]) =
                    embedV4 (sparseVec [(7, -g 2), (9, -g 2), (14, -(g 1 * (g 2 + g 3)))]) +
                      (g 2 / g 3) • embedV4 (sparseVec [(7, g 3), (9, g 3)]) := by
                  rw [← embedV4_smul, ← embedV4_add]; congr 1; funext r
                  fin_cases r <;> simp [sparseVec] <;> field_simp [hg3] <;> ring
                rw [hcomb]; exact E.add_mem hv79_3 (E.smul_mem _ hv79)
              exact single_mem_of_scale0 (neg_ne_zero.mpr (mul_ne_zero hg1 hg23)) hsp
            exact false_of_e13_mem_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz
              (e13_of_e14_n0 hG hg3 h2S h4S he14)
        · push Not at hc2
          by_cases hc1 : c 1 ≠ 0
          · exfalso
            have hv : embedV4 (sparseVec [(7, -c 1), (14, -(c 1 * g 1))]) ∈ E :=
              ker_lift_mem_of_spec0 hG h1S h4S [3, 16, 19, 22] [g 3, -c 2, -c 1, -c 1] rfl
                [(11, [(some 2, 0), (some 14, 3)]), (12, [(some 2, 0), (some 14, 2)]),
                 (14, [(some 3, 0), (some 14, 1)])]
                [(7, [(none, 3)]), (10, [(none, 1)]), (11, [(some 2, 0), (some 14, 3)]),
                 (13, [(some 3, 0), (some 14, 1)]),
                 (14, [(some 3, 0), (some 14, 1), (some 12, 2), (some 11, 3)])] (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0, hc2] <;> ring)
            exact false_of_e7_e14_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz
              (neg_ne_zero.mpr (mul_ne_zero hc1 hg1)) hv
          · push Not at hc1
            -- Now `c 1 = c 2 = c 3 = 0`, so `a 0, a 1, a 2` cannot all be 0, and by `ha01, ha02`, `a 1 ≠ 0`!
            have ha1 : a 1 ≠ 0 := by
              intro ha10
              have ha00 : a 0 = 0 := (mul_eq_zero.mp (by rw [ha01, ha10, zero_mul])).resolve_right hg2
              have ha20 : a 2 = 0 := (mul_eq_zero.mp (by rw [← ha02, ha00, zero_mul])).resolve_right hg1
              rcases hnz with h | h | h | h | h | h <;> tauto
            have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E :=
              single_mem_of_scale0 (neg_ne_zero.mpr ha1)
                (ker_lift_mem_of_spec0 hG h1S h3S [14, 20, 23] [g 2, -a 1, -a 1] rfl
                  [(11, [(some 6, 0), (some 13, 2)]), (12, [(some 6, 0), (some 13, 1)])]
                  [(6, [(none, 2)]), (11, [(some 6, 0), (some 13, 2)]),
                   (13, [(some 5, 0), (some 12, 1), (some 11, 2)])] (by decide) (by decide)
                  (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
                  (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0, ha01] <;> ring))
            have ha34 : a 3 * g 3 = a 4 * g 2 := by
              by_contra hne
              by_cases ha3 : a 3 ≠ 0
              · have hb1_sc : embedV4 (sparseVec [(8, -a 3), (13, -(a 3 * g 1))]) ∈ E :=
                  ker_lift_mem_of_spec0 hG h2S h3S [9, 18, 20] [g 2, -a 3, -a 3] rfl
                    [(12, [(some 8, 0), (some 13, 2)]), (13, [(some 8, 0), (some 13, 1)])]
                    [(8, [(none, 2)]), (12, [(some 8, 0), (some 13, 2)]),
                     (13, [(some 8, 0), (some 13, 1), (some 12, 2)])] (by decide) (by decide)
                    (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
                    (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
                have hb1 : embedV4 (sparseVec [(8, 1), (13, g 1)]) ∈ E := by
                  have heq : embedV4 (sparseVec [(8, 1), (13, g 1)]) =
                      (-a 3)⁻¹ • embedV4 (sparseVec [(8, -a 3), (13, -(a 3 * g 1))]) := by
                    rw [← embedV4_smul]; congr 1; funext r
                    fin_cases r <;> simp [sparseVec] <;> field_simp [ha3] <;> ring
                  rw [heq]; exact E.smul_mem _ hb1_sc
                have hd01 := d01_of_b1_S1234_n0 hG hg1 hb1
                exact hne (eq_binomial_of_d01_e6_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz hd01 he6).2.2.2.2
              · push Not at ha3
                have ha4 : a 4 ≠ 0 := fun h0 ↦ hne (by simp [ha3, h0])
                have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E :=
                  single_mem_of_scale0 (neg_ne_zero.mpr (mul_ne_zero ha4 hg2))
                    (ker_lift_mem_of_spec0 hG h4S h2S [8, 17, 21] [g 1 * g 2, -a 3 * g 1, -a 4 * g 2] rfl
                      [(12, [(some 9, 0), (some 12, 2)]), (14, [(some 8, 0), (some 13, 1)])]
                      [(8, [(none, 2)]), (12, [(some 9, 0), (some 12, 2)]),
                       (13, [(some 9, 0), (some 14, 1), (some 12, 2)])] (by decide) (by decide)
                      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
                      (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, ha3] <;> ring))
                exact false_of_e13_mem_S1234_n0 hP hα hN hG hg0 hg1 hg2 hg3 hnz
                  (e13_of_e8_a3_zero_n0 hG hg1 hg2 hg3 hg_ne ha3 ha4 h2S h3S h4S he8)
            exact ⟨by simp [hc1, hc2], by simp [hc2, hc3], ha01, ha02, ha34⟩
    · -- Half 1: `c 1 = c 2 = c 3 = a 0 = a 1 = a 2 = 0` (hence `c = 0`), work on `S = {2, 3, 4}`!
      push Not at hnz
      obtain ⟨hc1, hc2, hc3, ha0, ha1, ha2⟩ := hnz
      refine ⟨by simp [hc1, hc2], by simp [hc2, hc3], by simp [ha0, ha1], by simp [ha0, ha2], ?_⟩
      by_contra hne
      set E := kerImgClosure ({2, 3, 4} : Finset (Fin 5)) Q (layB x₀ x₁ x₂ x₃)
      have h2S : (2 : Fin 5) ∈ ({2, 3, 4} : Finset (Fin 5)) := by decide
      have h3S : (3 : Fin 5) ∈ ({2, 3, 4} : Finset (Fin 5)) := by decide
      have h4S : (4 : Fin 5) ∈ ({2, 3, 4} : Finset (Fin 5)) := by decide
      by_cases ha3 : a 3 ≠ 0
      · -- `3 ← 2 col=12` gives `-a 3 * g 2 • e_6 ∈ E` ⇒ `e_6, e_7 ∈ E`!
        have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E :=
          single_mem_of_scale0 (neg_ne_zero.mpr (mul_ne_zero ha3 hg2))
            (ker_lift_mem_of_spec0 hG h3S h2S [12, 18, 24] [g 1 * g 2, -a 1 * g 1, -a 3 * g 2] rfl
              [(11, [(some 8, 0), (some 12, 2)]), (13, [(some 6, 0), (some 13, 1)])]
              [(6, [(none, 2)]), (11, [(some 8, 0), (some 12, 2)]),
               (13, [(some 6, 0), (some 13, 1), (some 11, 2)])] (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0] <;> ring))
        have he7 := e7_of_e6_n0 hG hg0 hg1 h2S h4S he6
        have hv1 : embedV4 (sparseVec [(8, -(a 4 * g 2)), (13, -(a 3 * g 1 * g 3))]) ∈ E :=
          ker_lift_mem_of_spec0 hG h4S h2S [8, 17, 21] [g 1 * g 2, -a 3 * g 1, -a 4 * g 2] rfl
            [(12, [(some 9, 0), (some 12, 2)]), (14, [(some 8, 0), (some 13, 1)])]
            [(8, [(none, 2)]), (12, [(some 9, 0), (some 12, 2)]),
             (13, [(some 9, 0), (some 14, 1), (some 12, 2)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
        have hv2 : embedV4 (sparseVec [(8, -a 3), (13, -(a 3 * g 1))]) ∈ E :=
          ker_lift_mem_of_spec0 hG h2S h3S [9, 18, 20] [g 2, -a 3, -a 3] rfl
            [(12, [(some 8, 0), (some 13, 2)]), (13, [(some 8, 0), (some 13, 1)])]
            [(8, [(none, 2)]), (12, [(some 8, 0), (some 13, 2)]),
             (13, [(some 8, 0), (some 13, 1), (some 12, 2)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec] <;> ring)
        have he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈ E := by
          have hsp : embedV4 (sparseVec [(13, a 3 * g 1 * (a 4 * g 2 - a 3 * g 3))]) ∈ E := by
            have hcomb : embedV4 (sparseVec [(13, a 3 * g 1 * (a 4 * g 2 - a 3 * g 3))]) =
                a 3 • embedV4 (sparseVec [(8, -(a 4 * g 2)), (13, -(a 3 * g 1 * g 3))]) -
                  (a 4 * g 2) • embedV4 (sparseVec [(8, -a 3), (13, -(a 3 * g 1))]) := by
              rw [← embedV4_smul, ← embedV4_smul, ← embedV4_sub0]
              congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
            rw [hcomb]; exact E.sub_mem (E.smul_mem _ hv1) (E.smul_mem _ hv2)
          exact single_mem_of_scale0
            (mul_ne_zero (mul_ne_zero ha3 hg1) (sub_ne_zero.mpr (Ne.symm hne))) hsp
        obtain ⟨he14, he10⟩ := e14_e10_of_e13_n0 hG hg2 hg3 h2S h3S h4S he13
        have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E := by
          have hsp : embedV4 (sparseVec [(8, -a 3)]) ∈ E := by
            have hcomb : embedV4 (sparseVec [(8, -a 3)]) =
                embedV4 (sparseVec [(8, -a 3), (13, -(a 3 * g 1))]) +
                  (a 3 * g 1) • Pi.single (v4Low 13) 1 := by
              rw [← embedV4_single, ← embedV4_smul, ← embedV4_add]
              congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
            rw [hcomb]; exact E.add_mem hv2 (E.smul_mem _ he13)
          exact single_mem_of_scale0 (neg_ne_zero.mpr ha3) hsp
        have he9 := e9_of_e8_e13_e14_n0 hG hg1 h2S h4S he8 he13 he14
        refine false_of_hi7_S234_n0 hP hα hN hG hg0 hg1 hg2 hg3 fun r hr ↦ ?_
        fin_cases r <;> first
          | exact he6 | exact he7 | exact he8 | exact he9 | exact he10 | exact he13 | exact he14
          | (exfalso; revert hr; decide)
      · push Not at ha3
        have ha4 : a 4 ≠ 0 := fun h0 ↦ hne (by simp [ha3, h0])
        -- `2 ← 4 col=11` at `a 1 = a 2 = 0` gives `-a 4 • e_7 ∈ E` ⇒ `e_6, e_7 ∈ E`!
        have he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E :=
          single_mem_of_scale0 (neg_ne_zero.mpr ha4)
            (ker_lift_mem_of_spec0 hG h2S h4S [11, 17, 22] [g 3, -a 2, -a 4] rfl
              [(11, [(some 9, 0), (some 14, 2)]), (13, [(some 7, 0), (some 14, 1)])]
              [(7, [(none, 2)]), (11, [(some 9, 0), (some 14, 2)]),
               (14, [(some 6, 0), (some 13, 1), (some 11, 2)])] (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, hg0, ha1, ha2] <;> ring))
        have he6 := e6_of_e7_n0 hG hg0 hg3 h2S h4S he7
        have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E :=
          single_mem_of_scale0 (neg_ne_zero.mpr (mul_ne_zero ha4 hg2))
            (ker_lift_mem_of_spec0 hG h4S h2S [8, 17, 21] [g 1 * g 2, -a 3 * g 1, -a 4 * g 2] rfl
              [(12, [(some 9, 0), (some 12, 2)]), (14, [(some 8, 0), (some 13, 1)])]
              [(8, [(none, 2)]), (12, [(some 9, 0), (some 12, 2)]),
               (13, [(some 9, 0), (some 14, 1), (some 12, 2)])] (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, cagVec] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpec0, evalTerms0, getK0, sparseVec, cagVec, ha3] <;> ring))
        have he13 := e13_of_e8_a3_zero_n0 hG hg1 hg2 hg3 hg_ne ha3 ha4 h2S h3S h4S he8
        obtain ⟨he14, he10⟩ := e14_e10_of_e13_n0 hG hg2 hg3 h2S h3S h4S he13
        have he9 := e9_of_e8_e13_e14_n0 hG hg1 h2S h4S he8 he13 he14
        refine false_of_hi7_S234_n0 hP hα hN hG hg0 hg1 hg2 hg3 fun r hr ↦ ?_
        fin_cases r <;> first
          | exact he6 | exact he7 | exact he8 | exact he9 | exact he10 | exact he13 | exact he14
          | (exfalso; revert hr; decide)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
