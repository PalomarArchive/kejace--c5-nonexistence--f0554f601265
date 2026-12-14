/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertHole0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparsePartialW3N0Close
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparsePartialW3N1Close
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingCover

/-!
# World II, Subcase S2, `Sing`: Complete Closure of ALL `|W₃| ≥ 3` Supports (`World2S2ZSingW3Ge3Close`)

Closes **100% of ALL `|W₃| ≥ 3` supports** on `SingData Q` (pure kernel
`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`):

1. **Unconditional `{1, 2, 3}` Closure (`false_of_sing_w3SuppEq_123`):**
   combines `World2S2ZCertHole0.n0_on_special_locus_of_s2ZClosureBlockedPerturbed` with:
   - `c = 0` → `World2S2ZSparsePartialW3N0Close.false_of_sing_w3SuppEq_123_of_c_zero_pointwise`;
   - **Branch 2A** (`c ≠ 0`, `c 1 * g 1 = c 2 * g 2 = c 3 * g 3`, `a 0 * g 2 = a 1 * g 1`,
     `a 0 * g 3 = a 2 * g 1`, `a 3 * g 3 = a 4 * g 2`):
     * `a 5 * g 1 ≠ a 3 * g 3` → 2 kernel lifts → `e_12 ∈ E` → Universal 14D Explosion → `False`;
     * `a 5 * g 1 = a 3 * g 3` → unified invariant covector `uCov2A` + 13D closure →
       `dr_sum_of_perp_fixed_F_and_uCov_n0c` → `Dr` independent of all 3 coordinates `{1, 2, 3}` →
       `Dr = C α * X (singV 0)^r` contradicting `midProf` vanishing (`False`, zero `c = 0` needed!).
   - **Branch 2B** (`c ≠ 0`, `g 1 + g 2 = 0 ∧ g 2 + g 3 = 0`):
     * `c 1 = c 3 = 0, c 2 ≠ 0` → 4 lifts kill `a 3 ≠ 0 ∨ a 5 ≠ 0 ∨ a 0 + a 1 ≠ 0 ∨ a 0 ≠ a 2`
       via 14D Explosion, else `e_0..e_10 ∈ E` (`W₃`-only) → `semiInv_w3_only_1234_n0c` +
       excess-order induction (`false_of_unbounded_excess_F_n0c`) → `False`;
     * `c 1 = -c 2 = c 3 ≠ 0` → 3 lifts kill `a 0 + a 1 ≠ 0 ∨ a 0 ≠ a 2 ∨ a 3 + a 4 ≠ 0` via 14D
       Explosion, else reduces directly to Branch 2A → `False`;
     * `c 1 ≠ 0 ∨ c 3 ≠ 0` with `c 1 + c 2 ≠ 0 ∨ c 2 + c 3 ≠ 0` → pure `(c, g)` lifts →
       `e_12 / e_13 / e_14 ∈ E` → Universal 14D Explosion → `False`.
   (Completely unconditional — does NOT even require Lane `J_c`!)
2. **Unconditional `{0, 1, 2}` Closure (`false_of_sing_w3SuppEq_012`):**
   via `revDirPoly` (`singData_revDirPoly` + `singW3SuppEq_revDirPoly`).
3. **Master `|W₃| ≥ 3` Closure (`false_of_sing_w3Card_ge_3`):**
   dispatches all five `|W₃| ≥ 3` supports `{0, 1, 2, 3}`, `{1, 2, 3}`, `{0, 1, 2}`, `{0, 2, 3}`,
   `{0, 1, 3}` on `SingData Q` modulo ONLY Lane `J_c` (`∀ Q', S2GZeroNorm Q' → False`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revVertex revDirPoly revVertex_lagW3)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Fast `decide`-Checked Sparse Lift & `surjBlock4` Helpers + Universal 14D Explosion -/

private def S1234G : Finset (Fin 5) := {1, 2, 3, 4}

private def tauEntryCodeG (i : Fin 5) (r : Fin 15) (c : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if c = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) c).map some

private theorem tauMat_const_eq_codeG (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (c : Fin 26) :
    tauMat (fun _ ↦ v) i r c =
      match tauEntryCodeG i r c with
      | none => 0
      | some none => 1
      | some (some s) => v s := by
  unfold tauMat tauEntryCodeG
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) c <;> rfl

private def tauTermListAuxG (i : Fin 5) (r : Fin 15) :
    Nat → List (Fin 26) → List (Option (Fin 15) × Nat)
  | _, [] => []
  | k, c :: cs =>
    match tauEntryCodeG i r c with
    | none => tauTermListAuxG i r (k + 1) cs
    | some code => (code, k) :: tauTermListAuxG i r (k + 1) cs

private def tauTermListG (i : Fin 5) (r : Fin 15) (cols : List (Fin 26)) :
    List (Option (Fin 15) × Nat) :=
  tauTermListAuxG i r 0 cols

private def lookupSpecG :
    List (Fin 15 × List (Option (Fin 15) × Nat)) → Fin 15 → List (Option (Fin 15) × Nat)
  | [], _ => []
  | (r₀, ts) :: rest, r => if r = r₀ then ts else lookupSpecG rest r

private def getKG : List K → Nat → K
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getKG xs k

private def evalTermsG (v : Fin 15 → K) (xs : List K) : List (Option (Fin 15) × Nat) → K
  | [] => 0
  | (none, k) :: rest => getKG xs k + evalTermsG v xs rest
  | (some s, k) :: rest => v s * getKG xs k + evalTermsG v xs rest

private theorem tauMat_mulVec_sparseVec_terms_auxG (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) :
    ∀ (k : Nat) (cols : List (Fin 26)) (xs ys : List K),
      cols.length = ys.length →
      (∀ m, getKG xs (k + m) = getKG ys m) →
      (tauMat (fun _ ↦ v) i *ᵥ sparseVec (cols.zip ys)) r =
        evalTermsG v xs (tauTermListAuxG i r k cols)
  | _, [], _, [], _, _ => by
      simp [sparseVec_nil, tauTermListAuxG, evalTermsG]
  | _, [], _, _ :: _, hlen, _ => nomatch hlen
  | _, _ :: _, _, [], hlen, _ => nomatch hlen
  | k, c :: cs, xs, y :: ys', hlen, hget => by
      have hlen' : cs.length = ys'.length := Nat.succ.inj hlen
      have hget' : ∀ m, getKG xs ((k + 1) + m) = getKG ys' m := fun m ↦ by
        have h := hget (m + 1)
        have hkm : k + (m + 1) = (k + 1) + m := by omega
        rw [← hkm, h]; rfl
      have h0 : getKG xs k = y := by simpa [getKG] using hget 0
      rw [List.zip_cons_cons, sparseVec_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one,
        Matrix.col_apply, tauMat_mulVec_sparseVec_terms_auxG v i r (k + 1) cs xs ys' hlen' hget']
      rw [tauMat_const_eq_codeG, tauTermListAuxG]
      cases tauEntryCodeG i r c with
      | none => simp
      | some code =>
        cases code with
        | none => simp [evalTermsG, h0]
        | some s => simp [evalTermsG, h0, mul_comm]

private theorem tauMat_mulVec_sparseVec_eq_evalTermsG (v : Fin 15 → K) (i : Fin 5)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (spec : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspec : ∀ r : Fin 15, tauTermListG i r cols = lookupSpecG spec r) (r : Fin 15) :
    (tauMat (fun _ ↦ v) i *ᵥ sparseVec (cols.zip xs)) r = evalTermsG v xs (lookupSpecG spec r) := by
  rw [← hspec r]
  exact tauMat_mulVec_sparseVec_terms_auxG v i r 0 cols xs xs hlen (fun m ↦ by simp)

private theorem lift_mem_of_specG {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {v : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ v) i *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (specJ specI : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspecJ : ∀ r : Fin 15, tauTermListG j r cols = lookupSpecG specJ r)
    (hspecI : ∀ r : Fin 15, tauTermListG i r cols = lookupSpecG specI r)
    {vj vi : Fin 15 → K}
    (hvj : embedV4 vj ∈ kerImgClosure S Q b)
    (heqj : ∀ r : Fin 15, evalTermsG v xs (lookupSpecG specJ r) = vj r)
    (heqi : ∀ r : Fin 15, evalTermsG v xs (lookupSpecG specI r) = vi r) :
    embedV4 vi ∈ kerImgClosure S Q b := by
  have hτj : tauUp Q b (embedV5 (sparseVec (cols.zip xs))) j = embedV4 vj := by
    rw [← embedV4_restrictV4 (tauUp_top Q b _ j), hG, restrictV5_embedV5]
    congr 1; funext r
    rw [tauMat_mulVec_sparseVec_eq_evalTermsG v j cols xs hlen specJ hspecJ r, heqj r]
  have hτi : tauUp Q b (embedV5 (sparseVec (cols.zip xs))) i = embedV4 vi := by
    rw [← embedV4_restrictV4 (tauUp_top Q b _ i), hG, restrictV5_embedV5]
    congr 1; funext r
    rw [tauMat_mulVec_sparseVec_eq_evalTermsG v i cols xs hlen specI hspecI r, heqi r]
  rw [← hτi]
  obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp (hτj.symm ▸ hvj)
  exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
    rw [kerImgStep]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨_, hn, rfl⟩))))⟩

private theorem ker_lift_mem_of_specG {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {v : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ v) i *ᵥ restrictV5 η)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (cols : List (Fin 26)) (xs : List K) (hlen : cols.length = xs.length)
    (specJ specI : List (Fin 15 × List (Option (Fin 15) × Nat)))
    (hspecJ : ∀ r : Fin 15, tauTermListG j r cols = lookupSpecG specJ r)
    (hspecI : ∀ r : Fin 15, tauTermListG i r cols = lookupSpecG specI r)
    {vi : Fin 15 → K}
    (heqj : ∀ r : Fin 15, evalTermsG v xs (lookupSpecG specJ r) = 0)
    (heqi : ∀ r : Fin 15, evalTermsG v xs (lookupSpecG specI r) = vi r) :
    embedV4 vi ∈ kerImgClosure S Q b :=
  lift_mem_of_specG hG hi hj cols xs hlen specJ specI hspecJ hspecI
    (by change embedV4 0 ∈ _; rw [embedV4_zero]; exact (kerImgClosure S Q b).zero_mem) heqj heqi

private theorem embedV4_subG (u w : Fin 15 → K) : embedV4 (u - w) = embedV4 u - embedV4 w := by
  have hneg : embedV4 (-w) = -embedV4 w := by rw [← neg_one_smul K w, embedV4_smul, neg_one_smul]
  rw [sub_eq_add_neg, embedV4_add, hneg, sub_eq_add_neg]

private theorem single_mem_of_scaleG {E : Submodule K (Vertex 4 → K)} {r : Fin 15} {α : K}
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

private theorem embedV4_sparse_mem_of_singlesG {E : Submodule K (Vertex 4 → K)}
    (l : List (Fin 15 × K))
    (hl : ∀ p ∈ l, (Pi.single (v4Low p.1) (1 : K) : Vertex 4 → K) ∈ E) :
    embedV4 (sparseVec l) ∈ E := by
  induction l with
  | nil => rw [sparseVec_nil, embedV4_zero]; exact E.zero_mem
  | cons p ps ih =>
    rw [sparseVec_cons, embedV4_add, embedV4_smul, embedV4_single]
    exact E.add_mem (E.smul_mem p.2 (hl p (by simp))) (ih fun q hq ↦ hl q (by simp [hq]))

private def surjCode4G (i : Fin 5) (cols : Fin 4 → Fin 15) (q k : Fin 4) : Option (Fin 15) :=
  tauW3Src (i.succAbove q) (tauW3Col i (cols k))

private theorem surjBlock4_const_applyG (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tab : Fin 4 → Fin 4 → Option (Fin 15)) (htab : ∀ q k, surjCode4G i cols q k = tab q k)
    (q k : Fin 4) :
    surjBlock4 (fun _ ↦ v) i cols q k = (tab q k).elim 0 v := by
  unfold surjBlock4 surjCode4G at *
  rw [Matrix.of_apply, htab q k]

private theorem surj_S1234_of_c123_ne_zero {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hc : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0) :
    ∀ i ∈ S1234G, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v := by
  intro i hi
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    revert i hi; decide
  rcases hi_cases with rfl | rfl | rfl | rfl
  · rcases hc with hc1 | hc2 | hc3
    · refine surj_of_surjBlock4_det_ne_zero hG ![2, 12, 13, 14] ?_
      have htab : ∀ q k, surjCode4G 1 ![2, 12, 13, 14] q k =
          ![![some 2, none, none, none], ![none, some 12, none, none],
            ![some 3, none, some 12, none], ![some 3, none, none, some 12]] q k := by decide
      have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![2, 12, 13, 14]).det = c 1 * g 1 ^ 3 := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
      rw [hdet]; exact mul_ne_zero hc1 (pow_ne_zero 3 hg1)
    · refine surj_of_surjBlock4_det_ne_zero hG ![3, 12, 13, 14] ?_
      have htab : ∀ q k, surjCode4G 1 ![3, 12, 13, 14] q k =
          ![![some 3, none, none, none], ![some 3, some 12, none, none],
            ![none, none, some 12, none], ![some 4, none, none, some 12]] q k := by decide
      have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![3, 12, 13, 14]).det = c 2 * g 1 ^ 3 := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
      rw [hdet]; exact mul_ne_zero hc2 (pow_ne_zero 3 hg1)
    · refine surj_of_surjBlock4_det_ne_zero hG ![4, 12, 13, 14] ?_
      have htab : ∀ q k, surjCode4G 1 ![4, 12, 13, 14] q k =
          ![![some 4, none, none, none], ![some 4, some 12, none, none],
            ![some 4, none, some 12, none], ![none, none, none, some 12]] q k := by decide
      have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 1 ![4, 12, 13, 14]).det = c 3 * g 1 ^ 3 := by
        rw [det_fin_four_ce]; simp [surjBlock4_const_applyG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
      rw [hdet]; exact mul_ne_zero hc3 (pow_ne_zero 3 hg1)
  · refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
    have htab : ∀ q k, surjCode4G 2 ![11, 12, 13, 14] q k =
        ![![some 12, none, none, none], ![none, some 12, none, none],
          ![none, none, some 13, none], ![none, none, none, some 13]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 2 ![11, 12, 13, 14]).det = g 1 ^ 2 * g 2 ^ 2 := by
      rw [det_fin_four_ce]; simp [surjBlock4_const_applyG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero (pow_ne_zero 2 hg1) (pow_ne_zero 2 hg2)
  · refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
    have htab : ∀ q k, surjCode4G 3 ![11, 12, 13, 14] q k =
        ![![some 13, none, none, none], ![none, some 13, none, none],
          ![none, none, some 13, none], ![none, none, none, some 14]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 3 ![11, 12, 13, 14]).det = g 2 ^ 3 * g 3 := by
      rw [det_fin_four_ce]; simp [surjBlock4_const_applyG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact mul_ne_zero (pow_ne_zero 3 hg2) hg3
  · refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
    have htab : ∀ q k, surjCode4G 4 ![11, 12, 13, 14] q k =
        ![![some 14, none, none, none], ![none, some 14, none, none],
          ![none, none, some 14, none], ![none, none, none, some 14]] q k := by decide
    have hdet : (surjBlock4 (fun _ ↦ cagVec c a g) 4 ![11, 12, 13, 14]).det = g 3 ^ 4 := by
      rw [det_fin_four_ce]; simp [surjBlock4_const_applyG _ _ _ _ htab, cagVec, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]; ring
    rw [hdet]; exact pow_ne_zero 4 hg3

set_option maxHeartbeats 1600000 in
/-- **Universal 14D Explosion from `e_12 ∈ kerImgClosure {1,2,3,4}`:**
for ANY `(c, a, g)` with `g 0 = 0`, `g 1, g 2, g 3 ≠ 0`, and `c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0`,
having `Pi.single (v4Low 12) 1 ∈ E` immediately fills ALL 14 basis vectors `r ≠ 11`, yielding
`False` directly from `S2ZClosureBlockedPerturbed Q` (`U_same = {lagW3 0}`). -/
private theorem false_of_e12_mem_S1234G {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hc : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0)
    (he12 : (Pi.single (v4Low 12) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure S1234G Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  set E := kerImgClosure S1234G Q (layB x₀ x₁ x₂ x₃) with hE
  have h1S : (1 : Fin 5) ∈ S1234G := by decide
  have h2S : (2 : Fin 5) ∈ S1234G := by decide
  have h3S : (3 : Fin 5) ∈ S1234G := by decide
  have h4S : (4 : Fin 5) ∈ S1234G := by decide
  have he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scaleG hg1 (lift_mem_of_specG hG h1S h4S [19] [1] rfl
      [(12, [(some 14, 0)])] [(14, [(some 12, 0)])] (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(12, g 3)] (by simp [← hE, he12]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec]))
  have he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scaleG hg1 (lift_mem_of_specG hG h1S h3S [20] [1] rfl
      [(12, [(some 13, 0)])] [(13, [(some 12, 0)])] (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(12, g 2)] (by simp [← hE, he12]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec]))
  have he5 : (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scaleG one_ne_zero (ker_lift_mem_of_specG hG h2S h1S [25] [1] rfl
      [(11, [(some 11, 0)])] [(5, [(none, 0)]), (11, [(some 11, 0)]), (12, [(some 11, 0)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg0])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0]))
  have he1 : (Pi.single (v4Low 1) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_specG hG h1S h2S [6] [1] rfl
      [(13, [(some 10, 0)]), (14, [(some 10, 0)])]
      [(1, [(none, 0)]), (12, [(some 10, 0)]), (13, [(some 10, 0)]), (14, [(some 10, 0)])]
      (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(13, a 5), (14, a 5)] (by simp [← hE, he13, he14]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
      (vi := sparseVec [(1, 1), (12, a 5), (13, a 5), (14, a 5)])
    have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(12, a 5), (13, a 5), (14, a 5)]
      (by simp [← hE, he12, he13, he14]))
    refine single_mem_of_scaleG one_ne_zero ?_
    have heq : embedV4 (sparseVec [(1, (1 : K))]) =
        embedV4 (sparseVec [(1, 1), (12, a 5), (13, a 5), (14, a 5)]) -
          embedV4 (sparseVec [(12, a 5), (13, a 5), (14, a 5)]) := by
      rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
    rwa [heq]
  have he10 : (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_specG hG h1S h3S [16] [1] rfl
      [(14, [(some 14, 0)])] [(10, [(none, 0)]), (13, [(some 14, 0)]), (14, [(some 14, 0)])]
      (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(14, g 3)] (by simp [← hE, he14]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
      (vi := sparseVec [(10, 1), (13, g 3), (14, g 3)])
    have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(13, g 3), (14, g 3)] (by simp [← hE, he13, he14]))
    refine single_mem_of_scaleG one_ne_zero ?_
    have heq : embedV4 (sparseVec [(10, (1 : K))]) =
        embedV4 (sparseVec [(10, 1), (13, g 3), (14, g 3)]) -
          embedV4 (sparseVec [(13, g 3), (14, g 3)]) := by
      rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
    rwa [heq]
  have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_specG hG h1S h2S [17] [1] rfl
      [(14, [(some 13, 0)])] [(9, [(none, 0)]), (12, [(some 14, 0)]), (14, [(some 13, 0)])]
      (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(14, g 2)] (by simp [← hE, he14]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
      (vi := sparseVec [(9, 1), (12, g 3), (14, g 2)])
    have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(12, g 3), (14, g 2)] (by simp [← hE, he12, he14]))
    refine single_mem_of_scaleG one_ne_zero ?_
    have heq : embedV4 (sparseVec [(9, (1 : K))]) =
        embedV4 (sparseVec [(9, 1), (12, g 3), (14, g 2)]) -
          embedV4 (sparseVec [(12, g 3), (14, g 2)]) := by
      rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
    rwa [heq]
  have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_specG hG h1S h2S [18] [1] rfl
      [(13, [(some 13, 0)])] [(8, [(none, 0)]), (12, [(some 13, 0)]), (13, [(some 13, 0)])]
      (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(13, g 2)] (by simp [← hE, he13]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
      (vi := sparseVec [(8, 1), (12, g 2), (13, g 2)])
    have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(12, g 2), (13, g 2)] (by simp [← hE, he12, he13]))
    refine single_mem_of_scaleG one_ne_zero ?_
    have heq : embedV4 (sparseVec [(8, (1 : K))]) =
        embedV4 (sparseVec [(8, 1), (12, g 2), (13, g 2)]) -
          embedV4 (sparseVec [(12, g 2), (13, g 2)]) := by
      rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
    rwa [heq]
  have he3 : (Pi.single (v4Low 3) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_specG hG h1S h2S [11, 24] [g 1, -a 4] rfl
      [(11, [(some 9, 0), (some 12, 1)]), (14, [(some 6, 0)])]
      [(3, [(none, 0)]), (5, [(none, 1)]), (11, [(some 9, 0), (some 12, 1)]),
       (12, [(some 7, 0), (some 11, 1)]), (14, [(some 6, 0)])] (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(14, a 1 * g 1)] (by simp [← hE, he14]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
      (vi := sparseVec [(3, g 1), (5, -a 4), (12, a 2 * g 1), (14, a 1 * g 1)])
    have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(5, -a 4), (12, a 2 * g 1), (14, a 1 * g 1)]
      (by simp [← hE, he5, he12, he14]))
    refine single_mem_of_scaleG hg1 ?_
    have heq : embedV4 (sparseVec [(3, g 1)]) =
        embedV4 (sparseVec [(3, g 1), (5, -a 4), (12, a 2 * g 1), (14, a 1 * g 1)]) -
          embedV4 (sparseVec [(5, -a 4), (12, a 2 * g 1), (14, a 1 * g 1)]) := by
      rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
    rwa [heq]
  have he4 : (Pi.single (v4Low 4) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_specG hG h1S h2S [12, 24] [g 1, -a 3] rfl
      [(11, [(some 8, 0), (some 12, 1)]), (13, [(some 6, 0)])]
      [(4, [(none, 0)]), (5, [(none, 1)]), (11, [(some 8, 0), (some 12, 1)]),
       (12, [(some 6, 0), (some 11, 1)]), (13, [(some 6, 0)])] (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(13, a 1 * g 1)] (by simp [← hE, he13]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
      (vi := sparseVec [(4, g 1), (5, -a 3), (12, a 1 * g 1), (13, a 1 * g 1)])
    have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(5, -a 3), (12, a 1 * g 1), (13, a 1 * g 1)]
      (by simp [← hE, he5, he12, he13]))
    refine single_mem_of_scaleG hg1 ?_
    have heq : embedV4 (sparseVec [(4, g 1)]) =
        embedV4 (sparseVec [(4, g 1), (5, -a 3), (12, a 1 * g 1), (13, a 1 * g 1)]) -
          embedV4 (sparseVec [(5, -a 3), (12, a 1 * g 1), (13, a 1 * g 1)]) := by
      rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
    rwa [heq]
  have he0_e6 : (Pi.single (v4Low 0) (1 : K) : Vertex 4 → K) ∈ E ∧
      (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E := by
    rcases hc with hc1 | hc2 | hc3
    · have hv0 := lift_mem_of_specG hG h2S h1S [3, 24] [g 1, -c 1] rfl
        [(5, [(none, 1)]), (11, [(some 2, 0), (some 12, 1)]), (12, [(some 11, 1)]),
         (13, [(some 3, 0)]), (14, [(some 3, 0)])]
        [(0, [(none, 0)]), (11, [(some 2, 0), (some 12, 1)]), (12, [(some 2, 0)]),
         (13, [(some 3, 0)]), (14, [(some 3, 0)])] (by decide) (by decide)
        (embedV4_sparse_mem_of_singlesG [(5, -c 1), (13, c 2 * g 1), (14, c 2 * g 1)]
          (by simp [← hE, he5, he13, he14]))
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
        (vi := sparseVec [(0, g 1), (12, c 1 * g 1), (13, c 2 * g 1), (14, c 2 * g 1)])
      have he0 : (Pi.single (v4Low 0) (1 : K) : Vertex 4 → K) ∈ E := by
        have hsub := E.sub_mem hv0 (embedV4_sparse_mem_of_singlesG
          [(12, c 1 * g 1), (13, c 2 * g 1), (14, c 2 * g 1)] (by simp [← hE, he12, he13, he14]))
        refine single_mem_of_scaleG hg1 ?_
        have heq : embedV4 (sparseVec [(0, g 1)]) =
            embedV4 (sparseVec [(0, g 1), (12, c 1 * g 1), (13, c 2 * g 1), (14, c 2 * g 1)]) -
              embedV4 (sparseVec [(12, c 1 * g 1), (13, c 2 * g 1), (14, c 2 * g 1)]) := by
          rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
        rwa [heq]
      have hv6 := lift_mem_of_specG hG h3S h1S [3, 24] [g 1, -c 1] rfl
        [(5, [(none, 1)]), (11, [(some 2, 0), (some 12, 1)]), (12, [(some 11, 1)]),
         (13, [(some 3, 0)]), (14, [(some 3, 0)])]
        [(6, [(none, 1)]), (11, [(some 2, 0), (some 12, 1)]), (12, [(some 2, 0)]),
         (13, [(some 11, 1)]), (14, [(some 3, 0)])] (by decide) (by decide)
        (embedV4_sparse_mem_of_singlesG [(5, -c 1), (13, c 2 * g 1), (14, c 2 * g 1)]
          (by simp [← hE, he5, he13, he14]))
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (vi := sparseVec [(6, -c 1), (12, c 1 * g 1), (14, c 2 * g 1)])
      have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E := by
        have hsub := E.sub_mem hv6 (embedV4_sparse_mem_of_singlesG
          [(12, c 1 * g 1), (14, c 2 * g 1)] (by simp [← hE, he12, he14]))
        refine single_mem_of_scaleG (neg_ne_zero.mpr hc1) ?_
        have heq : embedV4 (sparseVec [(6, -c 1)]) =
            embedV4 (sparseVec [(6, -c 1), (12, c 1 * g 1), (14, c 2 * g 1)]) -
              embedV4 (sparseVec [(12, c 1 * g 1), (14, c 2 * g 1)]) := by
          rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
        rwa [heq]
      exact ⟨he0, he6⟩
    · have hv6 := lift_mem_of_specG hG h4S h1S [4, 24] [g 1, -c 2] rfl
        [(5, [(none, 1)]), (11, [(some 3, 0), (some 12, 1)]),
         (12, [(some 3, 0), (some 11, 1)]), (14, [(some 4, 0)])]
        [(6, [(none, 1)]), (11, [(some 3, 0), (some 12, 1)]),
         (12, [(some 3, 0)]), (13, [(some 3, 0), (some 11, 1)])] (by decide) (by decide)
        (embedV4_sparse_mem_of_singlesG [(5, -c 2), (12, c 2 * g 1), (14, c 3 * g 1)]
          (by simp [← hE, he5, he12, he14]))
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (vi := sparseVec [(6, -c 2), (12, c 2 * g 1), (13, c 2 * g 1)])
      have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E := by
        have hsub := E.sub_mem hv6 (embedV4_sparse_mem_of_singlesG
          [(12, c 2 * g 1), (13, c 2 * g 1)] (by simp [← hE, he12, he13]))
        refine single_mem_of_scaleG (neg_ne_zero.mpr hc2) ?_
        have heq : embedV4 (sparseVec [(6, -c 2)]) =
            embedV4 (sparseVec [(6, -c 2), (12, c 2 * g 1), (13, c 2 * g 1)]) -
              embedV4 (sparseVec [(12, c 2 * g 1), (13, c 2 * g 1)]) := by
          rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
        rwa [heq]
      have hv0 := lift_mem_of_specG hG h3S h1S [4, 24] [g 1, -c 2] rfl
        [(5, [(none, 1)]), (11, [(some 3, 0), (some 12, 1)]),
         (12, [(some 3, 0), (some 11, 1)]), (14, [(some 4, 0)])]
        [(0, [(none, 0)]), (6, [(none, 1)]), (11, [(some 3, 0), (some 12, 1)]),
         (12, [(some 3, 0)]), (13, [(some 3, 0), (some 11, 1)]), (14, [(some 4, 0)])]
        (by decide) (by decide)
        (embedV4_sparse_mem_of_singlesG [(5, -c 2), (12, c 2 * g 1), (14, c 3 * g 1)]
          (by simp [← hE, he5, he12, he14]))
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (vi := sparseVec [(0, g 1), (6, -c 2), (12, c 2 * g 1), (13, c 2 * g 1), (14, c 3 * g 1)])
      have he0 : (Pi.single (v4Low 0) (1 : K) : Vertex 4 → K) ∈ E := by
        have hsub := E.sub_mem hv0 (embedV4_sparse_mem_of_singlesG
          [(6, -c 2), (12, c 2 * g 1), (13, c 2 * g 1), (14, c 3 * g 1)] (by simp [← hE, he6, he12, he13, he14]))
        refine single_mem_of_scaleG hg1 ?_
        have heq : embedV4 (sparseVec [(0, g 1)]) =
            embedV4 (sparseVec [(0, g 1), (6, -c 2), (12, c 2 * g 1), (13, c 2 * g 1), (14, c 3 * g 1)]) -
              embedV4 (sparseVec [(6, -c 2), (12, c 2 * g 1), (13, c 2 * g 1), (14, c 3 * g 1)]) := by
          rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
        rwa [heq]
      exact ⟨he0, he6⟩
    · have hv6 := lift_mem_of_specG hG h3S h1S [5, 24] [g 1, -c 3] rfl
        [(5, [(none, 1)]), (11, [(some 4, 0), (some 12, 1)]),
         (12, [(some 4, 0), (some 11, 1)]), (13, [(some 4, 0)])]
        [(6, [(none, 1)]), (11, [(some 4, 0), (some 12, 1)]),
         (12, [(some 4, 0)]), (13, [(some 4, 0), (some 11, 1)])] (by decide) (by decide)
        (embedV4_sparse_mem_of_singlesG [(5, -c 3), (12, c 3 * g 1), (13, c 3 * g 1)]
          (by simp [← hE, he5, he12, he13]))
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (vi := sparseVec [(6, -c 3), (12, c 3 * g 1), (13, c 3 * g 1)])
      have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E := by
        have hsub := E.sub_mem hv6 (embedV4_sparse_mem_of_singlesG
          [(12, c 3 * g 1), (13, c 3 * g 1)] (by simp [← hE, he12, he13]))
        refine single_mem_of_scaleG (neg_ne_zero.mpr hc3) ?_
        have heq : embedV4 (sparseVec [(6, -c 3)]) =
            embedV4 (sparseVec [(6, -c 3), (12, c 3 * g 1), (13, c 3 * g 1)]) -
              embedV4 (sparseVec [(12, c 3 * g 1), (13, c 3 * g 1)]) := by
          rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
        rwa [heq]
      have hv0 := lift_mem_of_specG hG h4S h1S [5, 24] [g 1, -c 3] rfl
        [(5, [(none, 1)]), (11, [(some 4, 0), (some 12, 1)]),
         (12, [(some 4, 0), (some 11, 1)]), (13, [(some 4, 0)])]
        [(0, [(none, 0)]), (6, [(none, 1)]), (11, [(some 4, 0), (some 12, 1)]),
         (12, [(some 4, 0)]), (13, [(some 4, 0), (some 11, 1)]), (14, [(some 4, 0)])]
        (by decide) (by decide)
        (embedV4_sparse_mem_of_singlesG [(5, -c 3), (12, c 3 * g 1), (13, c 3 * g 1)]
          (by simp [← hE, he5, he12, he13]))
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (vi := sparseVec [(0, g 1), (6, -c 3), (12, c 3 * g 1), (13, c 3 * g 1), (14, c 3 * g 1)])
      have he0 : (Pi.single (v4Low 0) (1 : K) : Vertex 4 → K) ∈ E := by
        have hsub := E.sub_mem hv0 (embedV4_sparse_mem_of_singlesG
          [(6, -c 3), (12, c 3 * g 1), (13, c 3 * g 1), (14, c 3 * g 1)] (by simp [← hE, he6, he12, he13, he14]))
        refine single_mem_of_scaleG hg1 ?_
        have heq : embedV4 (sparseVec [(0, g 1)]) =
            embedV4 (sparseVec [(0, g 1), (6, -c 3), (12, c 3 * g 1), (13, c 3 * g 1), (14, c 3 * g 1)]) -
              embedV4 (sparseVec [(6, -c 3), (12, c 3 * g 1), (13, c 3 * g 1), (14, c 3 * g 1)]) := by
          rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
        rwa [heq]
      exact ⟨he0, he6⟩
  have he0 := he0_e6.1
  have he6 := he0_e6.2
  have he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_specG hG h4S h1S [23, 24] [g 1, -g 2] rfl
      [(5, [(none, 1)]), (6, [(none, 0)]), (11, [(some 13, 0), (some 12, 1)]),
       (12, [(some 11, 1)]), (13, [(some 11, 0)])]
      [(6, [(none, 1)]), (7, [(none, 0)]), (11, [(some 13, 0), (some 12, 1)]),
       (13, [(some 11, 1)]), (14, [(some 11, 0)])] (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(5, -g 2), (6, g 1)] (by simp [← hE, he5, he6]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
      (vi := sparseVec [(6, -g 2), (7, g 1)])
    have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(6, -g 2)] (by simp [← hE, he6]))
    refine single_mem_of_scaleG hg1 ?_
    have heq : embedV4 (sparseVec [(7, g 1)]) =
        embedV4 (sparseVec [(6, -g 2), (7, g 1)]) - embedV4 (sparseVec [(6, -g 2)]) := by
      rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
    rwa [heq]
  have he2 : (Pi.single (v4Low 2) (1 : K) : Vertex 4 → K) ∈ E := by
    have hv := lift_mem_of_specG hG h1S h3S [10, 24] [g 1, -a 5] rfl
      [(6, [(none, 1)]), (11, [(some 10, 0), (some 12, 1)]),
       (13, [(some 11, 1)]), (14, [(some 7, 0)])]
      [(2, [(none, 0)]), (5, [(none, 1)]), (11, [(some 10, 0), (some 12, 1)]),
       (12, [(some 11, 1)]), (13, [(some 7, 0)]), (14, [(some 7, 0)])] (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(6, -a 5), (14, a 2 * g 1)] (by simp [← hE, he6, he14]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
      (vi := sparseVec [(2, g 1), (5, -a 5), (13, a 2 * g 1), (14, a 2 * g 1)])
    have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(5, -a 5), (13, a 2 * g 1), (14, a 2 * g 1)]
      (by simp [← hE, he5, he13, he14]))
    refine single_mem_of_scaleG hg1 ?_
    have heq : embedV4 (sparseVec [(2, g 1)]) =
        embedV4 (sparseVec [(2, g 1), (5, -a 5), (13, a 2 * g 1), (14, a 2 * g 1)]) -
          embedV4 (sparseVec [(5, -a 5), (13, a 2 * g 1), (14, a 2 * g 1)]) := by
      rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
    rwa [heq]
  have hall : ∀ r : Fin 15, r ≠ 11 → (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ E := by
    intro r hr
    fin_cases r <;> first
      | exact he0 | exact he1 | exact he2 | exact he3 | exact he4 | exact he5 | exact he6
      | exact he7 | exact he8 | exact he9 | exact he10 | exact he12 | exact he13 | exact he14
      | exact absurd rfl hr
  have hSURJ := surj_S1234_of_c123_ne_zero hG hg1 hg2 hg3 hc
  refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S1234G hSURJ
    ⟨{lagW3 0}, lagW3 1, by decide, by decide, by decide, by decide, ?_⟩
  intro w hw_top hw_l0
  have hw_eq : w = ∑ r ∈ Finset.univ.filter (· ≠ (11 : Fin 15)), w (v4Low r) • Pi.single (v4Low r) 1 := by
    funext v
    by_cases hvt : v = top4V
    · subst hvt; rw [hw_top, Finset.sum_apply]
      exact (Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne (v4Low_ne_top r).symm]).symm
    · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
      rw [Finset.sum_apply]
      by_cases hs : s = 11
      · subst hs
        rw [hw_l0 (v4Low 11) (by decide)]
        refine (Finset.sum_eq_zero fun r hr ↦ ?_).symm
        have hrs : r ≠ 11 := (Finset.mem_filter.mp hr).2
        simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hrs; simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩) h
  rw [hw_eq]
  exact Submodule.sum_mem _ fun r hr ↦ E.smul_mem _ (hall r (Finset.mem_filter.mp hr).2)

private theorem false_of_e13_mem_S1234G {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hc : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0)
    (he13 : (Pi.single (v4Low 13) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure S1234G Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  have he12 : (Pi.single (v4Low 12) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure S1234G Q (layB x₀ x₁ x₂ x₃) :=
    single_mem_of_scaleG hg2 (lift_mem_of_specG hG (by decide : (3 : Fin 5) ∈ S1234G)
      (by decide : (1 : Fin 5) ∈ S1234G) [20] [1] rfl
      [(13, [(some 12, 0)])] [(12, [(some 13, 0)])] (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(13, g 1)] (by simp [he13]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec]))
  exact false_of_e12_mem_S1234G hP hα hN hG hg0 hg1 hg2 hg3 hc he12

private theorem false_of_e14_mem_S1234G {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hc : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0)
    (he14 : (Pi.single (v4Low 14) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure S1234G Q (layB x₀ x₁ x₂ x₃)) :
    False := by
  have he12 : (Pi.single (v4Low 12) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure S1234G Q (layB x₀ x₁ x₂ x₃) :=
    single_mem_of_scaleG hg3 (lift_mem_of_specG hG (by decide : (4 : Fin 5) ∈ S1234G)
      (by decide : (1 : Fin 5) ∈ S1234G) [19] [1] rfl
      [(14, [(some 12, 0)])] [(12, [(some 14, 0)])] (by decide) (by decide)
      (embedV4_sparse_mem_of_singlesG [(14, g 1)] (by simp [he14]))
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec]))
  exact false_of_e12_mem_S1234G hP hα hN hG hg0 hg1 hg2 hg3 hc he12

/-! ### Section 2: Branch 2A Closure (`uCov2A` + 3-Coordinate `Dr` Kill, Zero `c = 0` Needed) -/

private theorem eval_shiftPolyBT_g {σ : Type*} [DecidableEq σ] (base y : σ → K)
    (F : MvPolynomial σ K) :
    eval y (shiftPolyBT base F) = eval (fun v ↦ y v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C] at ih ⊢
    rw [ih]

/-- **3-Coordinate `Dr` Kill (Zero `c = 0` Needed!):**
if `Dr(lowEta η 1) = Dr(lowEta η 2) = Dr(lowEta η 3) = Dr(lowEta η 4)`, then `Dr` is independent
of all vertices with `v 1 = true ∨ v 2 = true ∨ v 3 = true` (plus `bot4V`), leaving ONLY `singV 0`.
Hence `Dr = C α * X (singV 0)^r` (`α ≠ 0`), contradicting `eval v₁ Dr = 0` along the uniform
weight-1 shift `v₁ = ∑ singV`! -/
private theorem false_of_dr_12_23_34_eq_of_singG [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hSing : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0)
    {x : Fin 4 → K}
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    (h12 : ∀ η : Vertex 5 → K,
      eval (lowEta η 2) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval (lowEta η 1) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))))
    (h23 : ∀ η : Vertex 5 → K,
      eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval (lowEta η 2) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))))
    (h34 : ∀ η : Vertex 5 → K,
      eval (lowEta η 4) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)))) :
    False := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set r := globalMinOrderBT hCQ
  set m := midTriple x
  set Dr := homogPartBT r (shiftPolyBT (midProf m) (botTopDisc Q))
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing hQ hα hΔ hW0 hW0R hSing
  have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
  have hDr_bot : Dr.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans
      ((degreeOf_shiftPolyBT_le _ _ bot4V).trans_eq (botTopDisc_deg_bot_top hMA).1))
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans
      ((degreeOf_shiftPolyBT_le _ _ top4V).trans_eq (botTopDisc_deg_bot_top hMA).2))
  have htop_ev (w : Vertex 4 → K) : eval (update w top4V 0) Dr = eval w Dr := by
    have hkt : killVarBT top4V Dr = Dr := by
      ext s; rw [coeff_killVarBT]; split_ifs with hs; · rfl
      by_contra hne; have := (monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne))).trans_eq hDr_top; omega
    rw [← eval_killVarBT, hkt]
  have hkill_of_adj (k₁ k₂ : Fin 5) (q : Fin 4)
      (hbit : ∀ u : Vertex 4, u q = true → (Fin.insertNth (α := fun _ ↦ Bool) k₁ false u) k₂ = true)
      (hrem : ∀ u : Vertex 4, (Fin.insertNth (α := fun _ ↦ Bool) k₁ false u) k₂ = false →
        Fin.removeNth k₂ (Fin.insertNth (α := fun _ ↦ Bool) k₁ false u) = u)
      (heq : ∀ η : Vertex 5 → K, eval (lowEta η k₂) Dr = eval (lowEta η k₁) Dr)
      (v : Vertex 4) (hv : v q = true) : Dr.degreeOf v = 0 := by
    by_cases htop : v = top4V; · exact htop ▸ hDr_top
    have hk : killVarBT v Dr = Dr := MvPolynomial.funext fun y ↦ by
      rw [eval_killVarBT]
      let η : Vertex 5 → K := fun u ↦
        if u k₂ = false then y (Fin.removeNth k₂ u)
        else if u k₁ = false then if Fin.removeNth k₁ u = v then 0 else y (Fin.removeNth k₁ u) else 0
      have h_k2 : lowEta η k₂ = update y top4V 0 := by
        funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
        rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
        rw [ite_eq_left (Fin.insertNth_apply_same (α := fun _ ↦ Bool) k₂ false u), Fin.removeNth_insertNth]
      have h_k1 : lowEta η k₁ = update (update y v 0) top4V 0 := by
        funext u; unfold lowEta; by_cases ht : u = top4V; · simp [ht]
        rw [ite_eq_right ht, update_of_ne ht]; dsimp only [η]
        by_cases huv : u = v
        · subst huv; simp [hbit u hv]
        · rw [update_of_ne huv]
          by_cases hb : (Fin.insertNth (α := fun _ ↦ Bool) k₁ false u) k₂ = false
          · simp [hb, hrem u hb]
          · simp [hb, huv]
      have h := heq η; rw [h_k2, h_k1, htop_ev, htop_ev] at h; exact h.symm
    rw [← hk]; exact degreeOf_killVarBT_self v Dr
  have hv1 : ∀ v : Vertex 4, v 1 = true → Dr.degreeOf v = 0 :=
    hkill_of_adj 1 2 1 (by decide) (by decide) h12
  have hv2 : ∀ v : Vertex 4, v 2 = true → Dr.degreeOf v = 0 :=
    hkill_of_adj 2 3 2 (by decide) (by decide) h23
  have hv3 : ∀ v : Vertex 4, v 3 = true → Dr.degreeOf v = 0 :=
    hkill_of_adj 3 4 3 (by decide) (by decide) h34
  have honly : ∀ v : Vertex 4, v ≠ singV 0 → Dr.degreeOf v = 0 := by
    intro v hv
    have hcases : v = bot4V ∨ v = singV 0 ∨ v 1 = true ∨ v 2 = true ∨ v 3 = true := by
      revert v; decide
    rcases hcases with rfl | rfl | h | h | h
    · exact hDr_bot
    · exact absurd rfl hv
    · exact hv1 v h
    · exact hv2 v h
    · exact hv3 v h
  set α : K := Dr.coeff (Finsupp.single (singV 0) r)
  have hDr_mon : Dr = C α * X (singV 0) ^ r := by
    ext s
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hs : s = Finsupp.single (singV 0) r
    · subst hs; simp [α]
    · rw [if_neg (Ne.symm hs), mul_zero]
      by_contra hne
      have hsupp : s ∈ Dr.support := mem_support_iff.mpr hne
      have hzero (v : Vertex 4) (hv : v ≠ singV 0) : s v = 0 :=
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hsupp).trans_eq (honly v hv))
      have hdeg : s.sum (fun _ e ↦ e) = r := by
        have h := hDr_hom hne
        simpa [Finsupp.weight_apply, Finsupp.sum] using h
      have hsum : s.sum (fun _ e ↦ e) = s (singV 0) := by
        rw [Finsupp.sum, Finset.sum_subset (Finset.subset_insert (singV 0) s.support) (fun v hv hnot ↦ by
          have hv' : v = singV 0 := (Finset.mem_insert.mp hv).resolve_right hnot
          subst hv'; exact Finsupp.notMem_support_iff.mp hnot)]
        rw [Finset.sum_eq_single (singV 0)]
        · intro v hv hne'; exact hzero v hne'
        · intro h; exact absurd (Finset.mem_insert_self _ _) h
      apply hs; ext v
      by_cases hv : v = singV 0
      · rw [hv, ← hsum, hdeg]; simp
      · rw [Finsupp.single_eq_of_ne hv, hzero v hv]
  have hα_ne : α ≠ 0 := fun h0 ↦ hDr_ne (by rw [hDr_mon, h0, map_zero, zero_mul])
  -- Evaluate `shiftPolyBT (midProf m) (botTopDisc Q)` along `t • v₁` where `v₁` is uniform on weight 1!
  let v₁ : Vertex 4 → K := fun v ↦ if Cube.weight v = 1 then 1 else 0
  have hshift_zero (t : K) : eval (t • v₁) (shiftPolyBT (midProf m) (botTopDisc Q)) = 0 := by
    have hadd : midProf m + t • v₁ = midProf ![m 0 + t, m 1, m 2] := by
      funext v
      have hle := Cube.CountingCompletion.weight_le v
      have hwf : weightFin5 v = ⟨Cube.weight v, by omega⟩ := rfl
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with hw | hw | hw | hw | hw <;>
        simp [midProf, v₁, hwf, hw]
    have hev_sh : eval (t • v₁) (shiftPolyBT (midProf m) (botTopDisc Q)) =
        eval (midProf ![m 0 + t, m 1, m 2]) (botTopDisc Q) := by
      have hfun : (fun v ↦ (t • v₁) v + midProf m v) = midProf m + t • v₁ := by
        funext v; rw [Pi.add_apply, add_comm]
      rw [← hadd, eval_shiftPolyBT_g, hfun]
    rw [hev_sh]
    have h0 := homogPartBT_lt_globalMinOrderBT_eq_zero hCQ (show 0 < r by omega) ![m 0 + t, m 1, m 2]
    have hc0 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) h0
    rw [map_zero] at hc0
    have h0_eq : eval (0 : Vertex 4 → K)
        (homogPartBT 0 (shiftPolyBT (midProf ![m 0 + t, m 1, m 2]) (botTopDisc Q))) =
        eval (midProf ![m 0 + t, m 1, m 2]) (botTopDisc Q) := by
      have h1 : (shiftPolyBT (midProf ![m 0 + t, m 1, m 2]) (botTopDisc Q)).coeff 0 =
          eval (midProf ![m 0 + t, m 1, m 2]) (botTopDisc Q) := by
        have h := eval_shiftPolyBT_g (midProf ![m 0 + t, m 1, m 2]) 0 (botTopDisc Q)
        simp only [Pi.zero_apply, zero_add] at h
        refine Eq.trans ?_ h
        rw [MvPolynomial.eval_zero]; rfl
      have h2 : homogPartBT 0 (shiftPolyBT (midProf ![m 0 + t, m 1, m 2]) (botTopDisc Q)) =
          C ((shiftPolyBT (midProf ![m 0 + t, m 1, m 2]) (botTopDisc Q)).coeff 0) := by
        ext s; rw [coeff_homogPartBT, coeff_C]
        by_cases hs : s = 0
        · subst hs; simp
        · rw [if_neg (Ne.symm hs)]
          have hne : s.sum (fun _ e ↦ e) ≠ 0 := by
            intro hsum
            apply hs; ext v
            show s v = 0
            by_contra hv
            have hv_mem : v ∈ s.support := Finsupp.mem_support_iff.mpr hv
            have hle := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hv_mem
            have : s.sum (fun _ e ↦ e) = ∑ u ∈ s.support, s u := rfl
            omega
          simp [hne]
      rw [h2, eval_C, h1]
    exact h0_eq.symm.trans hc0
  -- Extract coefficient of `t^r`: `eval v₁ Dr = 0`!
  set P := shiftPolyBT (midProf m) (botTopDisc Q)
  let qPoly : Polynomial K :=
    aeval (fun v : Vertex 4 ↦ Polynomial.C (v₁ v) * Polynomial.X) P
  have hq_eval (t : K) : Polynomial.eval t qPoly = eval (t • v₁) P := by
    dsimp only [qPoly]
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X, Polynomial.eval_C,
        Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
      ring
  have hq_zero : qPoly = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset qPoly.roots.toFinset
    exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (by rw [Polynomial.IsRoot, hq_eval, hshift_zero])))
  have hcoeff_r : qPoly.coeff r = eval v₁ Dr := by
    dsimp only [qPoly]
    have hcoeff_gen (F : MvPolynomial (Vertex 4) K) :
        (aeval (fun v : Vertex 4 ↦ Polynomial.C (v₁ v) * Polynomial.X) F).coeff r =
          eval v₁ (homogPartBT r F) := by
      induction F using MvPolynomial.induction_on' with
      | monomial s c =>
        rw [aeval_monomial, Finsupp.prod]
        have hprod : ∏ x ∈ s.support, (Polynomial.C (v₁ x) * Polynomial.X) ^ s x =
            Polynomial.C (∏ x ∈ s.support, v₁ x ^ s x) * Polynomial.X ^ (∑ x ∈ s.support, s x) := by
          simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum]
        rw [Polynomial.algebraMap_eq, hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        have hhom : homogPartBT r (monomial s c) =
            if s.sum (fun _ e ↦ e) = r then monomial s c else 0 := by
          ext s'; rw [coeff_homogPartBT, coeff_monomial]
          by_cases hss : s = s'
          · subst hss; split_ifs <;> simp_all
          · split_ifs <;> simp [hss]
        rw [hhom]
        have hsum_eq : (∑ x ∈ s.support, s x) = s.sum (fun _ e ↦ e) := rfl
        rw [hsum_eq]
        by_cases hsr : s.sum (fun _ e ↦ e) = r
        · rw [if_pos hsr.symm, if_pos hsr, eval_monomial, Finsupp.prod]
        · rw [if_neg (Ne.symm hsr), if_neg hsr, map_zero]
      | add p q hp hq =>
        rw [map_add, Polynomial.coeff_add, hp, hq]
        have hadd : homogPartBT r (p + q) = homogPartBT r p + homogPartBT r q := by
          ext s; simp only [coeff_homogPartBT, MvPolynomial.coeff_add]; split_ifs <;> simp
        rw [hadd, map_add]
    exact hcoeff_gen P
  have hev_v1 : eval v₁ Dr = 0 := by rw [← hcoeff_r, hq_zero, Polynomial.coeff_zero]
  have hev_v1' : eval v₁ Dr = α := by
    rw [hDr_mon, map_mul, eval_C, map_pow, eval_X]
    have hw1 : Cube.weight (singV 0) = 1 := by decide
    simp [v₁, hw1]
  exact hα_ne (hev_v1'.symm.trans hev_v1)

/-- Invariant covector vector on `Fin 15` for Branch 2A-2 (`a 5 * g 1 = a 3 * g 3 = a 4 * g 2`). -/
private def uCov2AVec (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Fin 15 → K
  | 0  => -(c 1 * g 1)
  | 1  => -(a 5 * g 1)
  | 2  => -(a 1 * g 3)
  | 3  => -(a 0 * g 3)
  | 4  => -(a 0 * g 2)
  | 5  => 0
  | 6  => 0
  | 7  => 0
  | 8  => -(g 1 * g 2)
  | 9  => -(g 1 * g 3)
  | 10 => -(g 2 * g 3)
  | 11 => 0
  | 12 => g 1
  | 13 => g 2
  | 14 => g 3

private def colTab1G : Fin 26 → List (Fin 15 × Option (Fin 15))
  | 0 => [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]
  | 1 => [(12, some 1), (13, some 1), (14, some 1)]
  | 2 => [(0, none), (11, some 1), (12, some 2), (13, some 2), (14, some 2)]
  | 3 => [(11, some 2), (13, some 3), (14, some 3)]
  | 4 => [(11, some 3), (12, some 3), (14, some 4)]
  | 5 => [(11, some 4), (12, some 4), (13, some 4)]
  | 6 => [(1, none), (12, some 10), (13, some 10), (14, some 10)]
  | 7 => [(13, some 9), (14, some 9)]
  | 8 => [(12, some 9), (14, some 8)]
  | 9 => [(12, some 8), (13, some 8)]
  | 10 => [(2, none), (11, some 10), (13, some 7), (14, some 7)]
  | 11 => [(3, none), (11, some 9), (12, some 7), (14, some 6)]
  | 12 => [(4, none), (11, some 8), (12, some 6), (13, some 6)]
  | 13 => [(11, some 7), (14, some 5)]
  | 14 => [(11, some 6), (13, some 5)]
  | 15 => [(11, some 5), (12, some 5)]
  | 16 => [(10, none), (13, some 14), (14, some 14)]
  | 17 => [(9, none), (12, some 14), (14, some 13)]
  | 18 => [(8, none), (12, some 13), (13, some 13)]
  | 19 => [(14, some 12)]
  | 20 => [(13, some 12)]
  | 21 => [(12, some 12)]
  | 22 => [(7, none), (11, some 14), (14, some 11)]
  | 23 => [(6, none), (11, some 13), (13, some 11)]
  | 24 => [(5, none), (11, some 12), (12, some 11)]
  | _ => [(11, some 11)]

private def colTab2G : Fin 26 → List (Fin 15 × Option (Fin 15))
  | 0 => [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]
  | 1 => [(12, some 1), (13, some 1), (14, some 1)]
  | 2 => [(11, some 1), (13, some 2), (14, some 2)]
  | 3 => [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)]
  | 4 => [(11, some 3), (12, some 3), (14, some 4)]
  | 5 => [(11, some 4), (12, some 4), (13, some 4)]
  | 6 => [(13, some 10), (14, some 10)]
  | 7 => [(1, none), (12, some 10), (13, some 9), (14, some 9)]
  | 8 => [(12, some 9), (14, some 8)]
  | 9 => [(12, some 8), (13, some 8)]
  | 10 => [(2, none), (11, some 10), (13, some 7), (14, some 7)]
  | 11 => [(11, some 9), (14, some 6)]
  | 12 => [(11, some 8), (13, some 6)]
  | 13 => [(3, none), (11, some 7), (12, some 7), (14, some 5)]
  | 14 => [(4, none), (11, some 6), (12, some 6), (13, some 5)]
  | 15 => [(11, some 5), (12, some 5)]
  | 16 => [(10, none), (13, some 14), (14, some 14)]
  | 17 => [(14, some 13)]
  | 18 => [(13, some 13)]
  | 19 => [(9, none), (12, some 14), (14, some 12)]
  | 20 => [(8, none), (12, some 13), (13, some 12)]
  | 21 => [(12, some 12)]
  | 22 => [(7, none), (11, some 14), (14, some 11)]
  | 23 => [(6, none), (11, some 13), (13, some 11)]
  | 24 => [(11, some 12)]
  | _ => [(5, none), (11, some 11), (12, some 11)]

private def colTab3G : Fin 26 → List (Fin 15 × Option (Fin 15))
  | 0 => [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]
  | 1 => [(12, some 1), (13, some 1), (14, some 1)]
  | 2 => [(11, some 1), (13, some 2), (14, some 2)]
  | 3 => [(11, some 2), (12, some 2), (14, some 3)]
  | 4 => [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)]
  | 5 => [(11, some 4), (12, some 4), (13, some 4)]
  | 6 => [(13, some 10), (14, some 10)]
  | 7 => [(12, some 10), (14, some 9)]
  | 8 => [(1, none), (12, some 9), (13, some 9), (14, some 8)]
  | 9 => [(12, some 8), (13, some 8)]
  | 10 => [(11, some 10), (14, some 7)]
  | 11 => [(2, none), (11, some 9), (13, some 7), (14, some 6)]
  | 12 => [(11, some 8), (13, some 6)]
  | 13 => [(3, none), (11, some 7), (12, some 7), (14, some 5)]
  | 14 => [(11, some 6), (12, some 6)]
  | 15 => [(4, none), (11, some 5), (12, some 5), (13, some 5)]
  | 16 => [(14, some 14)]
  | 17 => [(10, none), (13, some 14), (14, some 13)]
  | 18 => [(13, some 13)]
  | 19 => [(9, none), (12, some 14), (14, some 12)]
  | 20 => [(12, some 13)]
  | 21 => [(8, none), (12, some 12), (13, some 12)]
  | 22 => [(7, none), (11, some 14), (14, some 11)]
  | 23 => [(11, some 13)]
  | 24 => [(6, none), (11, some 12), (13, some 11)]
  | _ => [(5, none), (11, some 11), (12, some 11)]

private def colTab4G : Fin 26 → List (Fin 15 × Option (Fin 15))
  | 0 => [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]
  | 1 => [(12, some 1), (13, some 1), (14, some 1)]
  | 2 => [(11, some 1), (13, some 2), (14, some 2)]
  | 3 => [(11, some 2), (12, some 2), (14, some 3)]
  | 4 => [(11, some 3), (12, some 3), (13, some 3)]
  | 5 => [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)]
  | 6 => [(13, some 10), (14, some 10)]
  | 7 => [(12, some 10), (14, some 9)]
  | 8 => [(12, some 9), (13, some 9)]
  | 9 => [(1, none), (12, some 8), (13, some 8), (14, some 8)]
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
  | _ => [(5, none), (11, some 11), (12, some 11)]

private def evalColTabG (u v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: rest => u r + evalColTabG u v rest
  | (r, some s) :: rest => u r * v s + evalColTabG u v rest

private def colSpecAuxG (i : Fin 5) (col : Fin 26) : List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCodeG i r col with
    | none => colSpecAuxG i col rs
    | some code => (r, code) :: colSpecAuxG i col rs

private theorem sum_list_mul_tauMat_eq_evalColTabG (u v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (rs : List (Fin 15)) :
    (rs.map fun r ↦ u r * tauMat (fun _ ↦ v) i r col).sum =
      evalColTabG u v (colSpecAuxG i col rs) := by
  induction rs with
  | nil => simp [colSpecAuxG, evalColTabG]
  | cons r rs ih =>
    rw [List.map_cons, List.sum_cons, ih, tauMat_const_eq_codeG, colSpecAuxG]
    cases tauEntryCodeG i r col with
    | none => simp
    | some code =>
      cases code with
      | none => simp [evalColTabG]
      | some s => simp [evalColTabG]

private theorem sum_mul_tauMat_eq_evalColTabG (u v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (tab : Fin 26 → List (Fin 15 × Option (Fin 15)))
    (htab : ∀ c : Fin 26, colSpecAuxG i c (List.finRange 15) = tab c) :
    ∑ r : Fin 15, u r * tauMat (fun _ ↦ v) i r col = evalColTabG u v (tab col) := by
  rw [← htab col, ← sum_list_mul_tauMat_eq_evalColTabG]
  exact (Fin.sum_univ_def _).symm

set_option maxHeartbeats 1600000 in
private theorem uCov2A_dot_tauMat_eq {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0)
    (hc12 : c 1 * g 1 = c 2 * g 2) (hc23 : c 2 * g 2 = c 3 * g 3)
    (ha01 : a 0 * g 2 = a 1 * g 1) (ha02 : a 0 * g 3 = a 2 * g 1)
    (ha34 : a 3 * g 3 = a 4 * g 2) (ha53 : a 5 * g 1 = a 3 * g 3)
    (i : Fin 5) (hi : i ∈ S1234G) (col : Fin 26) :
    ∑ r : Fin 15, uCov2AVec c a g r * tauMat (fun _ ↦ cagVec c a g) i r col =
      ∑ r : Fin 15, uCov2AVec c a g r * tauMat (fun _ ↦ cagVec c a g) 1 r col := by
  have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i hi; decide
  have ha12 : a 1 * g 3 = a 2 * g 2 :=
    mul_left_cancel₀ hg1 (by linear_combination -(g 3 * ha01) + g 2 * ha02)
  have ht1 : ∀ col' : Fin 26, colSpecAuxG 1 col' (List.finRange 15) = colTab1G col' := by decide
  have ht2 : ∀ col' : Fin 26, colSpecAuxG 2 col' (List.finRange 15) = colTab2G col' := by decide
  have ht3 : ∀ col' : Fin 26, colSpecAuxG 3 col' (List.finRange 15) = colTab3G col' := by decide
  have ht4 : ∀ col' : Fin 26, colSpecAuxG 4 col' (List.finRange 15) = colTab4G col' := by decide
  rw [sum_mul_tauMat_eq_evalColTabG _ _ 1 col colTab1G ht1]
  rcases hi_cases with rfl | rfl | rfl | rfl
  · rw [sum_mul_tauMat_eq_evalColTabG _ _ 1 col colTab1G ht1]
  · rw [sum_mul_tauMat_eq_evalColTabG _ _ 2 col colTab2G ht2]
    fin_cases col <;> simp [colTab1G, colTab2G, evalColTabG, uCov2AVec, cagVec, hg0] <;>
      first | ring1 | linear_combination ha01 | linear_combination -ha01
            | linear_combination ha02 | linear_combination -ha02
  · rw [sum_mul_tauMat_eq_evalColTabG _ _ 3 col colTab3G ht3]
    fin_cases col <;> simp [colTab1G, colTab3G, evalColTabG, uCov2AVec, cagVec, hg0] <;>
      first | ring1 | linear_combination hc12 | linear_combination -hc12
            | linear_combination ha01 | linear_combination -ha01
            | linear_combination ha02 | linear_combination -ha02
            | linear_combination ha12 | linear_combination -ha12
            | linear_combination ha02 - ha12 | linear_combination -(ha02 - ha12)
            | linear_combination ha53 + ha34 | linear_combination -(ha53 + ha34)
  · rw [sum_mul_tauMat_eq_evalColTabG _ _ 4 col colTab4G ht4]
    fin_cases col <;> simp [colTab1G, colTab4G, evalColTabG, uCov2AVec, cagVec, hg0] <;>
      first | ring1 | linear_combination hc12 | linear_combination -hc12
            | linear_combination hc23 | linear_combination -hc23
            | linear_combination hc12 + hc23 | linear_combination -(hc12 + hc23)
            | linear_combination ha01 | linear_combination -ha01
            | linear_combination ha02 | linear_combination -ha02
            | linear_combination ha12 | linear_combination -ha12
            | linear_combination ha02 - ha12 | linear_combination -(ha02 - ha12)
            | linear_combination ha34 | linear_combination -ha34
            | linear_combination ha53 | linear_combination -ha53
            | linear_combination ha53 + ha34 | linear_combination -(ha53 + ha34)

set_option maxHeartbeats 1200000 in
/-- **Complete Branch 2A Closure:** closes EVERY `(c, a, g)` on Branch 2A with `c ≠ 0`
(both `a 5 * g 1 ≠ a 3 * g 3` via 14D Explosion and `a 5 * g 1 = a 3 * g 3` via `uCov2A` + 3-coord
`Dr` kill). -/
private theorem false_of_branch2A_of_singG [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η)
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hc : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0)
    (hc12 : c 1 * g 1 = c 2 * g 2) (hc23 : c 2 * g 2 = c 3 * g 3)
    (ha01 : a 0 * g 2 = a 1 * g 1) (ha02 : a 0 * g 3 = a 2 * g 1)
    (ha34 : a 3 * g 3 = a 4 * g 2) :
    False := by
  have hα' : eval ![x 1, x 2, x 3] (allDegAlpha Q) ≠ 0 := hαx
  have hN' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by
    have hx : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by funext i; fin_cases i <;> rfl
    rw [hx]; exact hAx
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set E := kerImgClosure S1234G Q b
  have h1S : (1 : Fin 5) ∈ S1234G := by decide
  have h2S : (2 : Fin 5) ∈ S1234G := by decide
  have h3S : (3 : Fin 5) ∈ S1234G := by decide
  have h4S : (4 : Fin 5) ∈ S1234G := by decide
  by_cases ha53 : a 5 * g 1 ≠ a 3 * g 3
  · -- **Subcase 2A-1 (`a 5 * g 1 ≠ a 3 * g 3`):** 2 kernel lifts → `e_12 ∈ E` → 14D Explosion!
    have hv8 : embedV4 (sparseVec [(9, -a 3), (12, -(a 3 * g 3))]) ∈ E :=
      ker_lift_mem_of_specG hG h2S h1S [8, 19, 21] [g 1, -a 3, -a 4] rfl
        [(12, [(some 9, 0), (some 12, 2)]), (14, [(some 8, 0), (some 12, 1)])]
        [(9, [(none, 1)]), (12, [(some 9, 0), (some 14, 1), (some 12, 2)]),
         (14, [(some 8, 0), (some 12, 1)])] (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
    have hv7 : embedV4 (sparseVec [(9, -a 4), (12, a 5 * g 1 - a 4 * g 2 - a 4 * g 3)]) ∈ E :=
      ker_lift_mem_of_specG hG h3S h1S [7, 19, 20] [g 1, -a 4, -a 4] rfl
        [(13, [(some 9, 0), (some 12, 2)]), (14, [(some 9, 0), (some 12, 1)])]
        [(9, [(none, 1)]), (12, [(some 10, 0), (some 14, 1), (some 13, 2)]),
         (14, [(some 9, 0), (some 12, 1)])] (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
    have he12 : (Pi.single (v4Low 12) (1 : K) : Vertex 4 → K) ∈ E := by
      have hcomb := E.sub_mem (E.smul_mem (g 2) hv7) (E.smul_mem (g 3) hv8)
      refine single_mem_of_scaleG (mul_ne_zero hg2 (sub_ne_zero.mpr ha53)) ?_
      have heq : embedV4 (sparseVec [(12, g 2 * (a 5 * g 1 - a 3 * g 3))]) =
          g 2 • embedV4 (sparseVec [(9, -a 4), (12, a 5 * g 1 - a 4 * g 2 - a 4 * g 3)]) -
            g 3 • embedV4 (sparseVec [(9, -a 3), (12, -(a 3 * g 3))]) := by
        rw [← embedV4_smul, ← embedV4_smul, ← embedV4_subG]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;>
          first | ring1 | linear_combination -ha34 | linear_combination (g 2 + g 3) * ha34 | linear_combination -(g 2 + g 3) * ha34
      rwa [heq]
    exact false_of_e12_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc he12
  · -- **Subcase 2A-2 (`a 5 * g 1 = a 3 * g 3 = a 4 * g 2`):** 13D `uCov2A` closure → 3-coord `Dr` kill!
    push Not at ha53
    have hc1 : c 1 ≠ 0 := by
      rcases hc with h1 | h2 | h3
      · exact h1
      · intro h0; rw [h0, zero_mul] at hc12; exact mul_ne_zero h2 hg2 hc12.symm
      · intro h0; rw [h0, zero_mul] at hc12; exact mul_ne_zero h3 hg3 (hc12.trans hc23).symm
    have hc2 : c 2 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hc12; exact mul_ne_zero hc1 hg1 hc12
    have hc3 : c 3 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hc23; exact mul_ne_zero hc2 hg2 hc23
    have ha12 : a 1 * g 3 = a 2 * g 2 :=
      mul_left_cancel₀ hg1 (by linear_combination -(g 3 * ha01) + g 2 * ha02)
    -- 1. `e_5 ∈ E`
    have he5 : (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈ E :=
      single_mem_of_scaleG one_ne_zero (ker_lift_mem_of_specG hG h2S h1S [25] [1] rfl
        [(11, [(some 11, 0)])] [(5, [(none, 0)]), (11, [(some 11, 0)]), (12, [(some 11, 0)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg0])
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0]))
    -- 2. `e_9 + g 3 • e_12 ∈ E` (from `L2_e9`: `2 -> 1`, `[4, 24, 21, 17]`)
    have hv9_raw : embedV4 (sparseVec [(5, -(c 2 * g 2)), (9, -(c 3 * g 1)), (12, -(c 3 * g 1 * g 3))]) ∈ E :=
      ker_lift_mem_of_specG hG h1S h2S [4, 24, 21, 17] [g 1 * g 2, -(c 2 * g 2), -(c 2 * g 2), -(c 3 * g 1)] rfl
        [(11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]), (14, [(some 4, 0), (some 13, 3)])]
        [(5, [(none, 1)]), (9, [(none, 3)]), (11, [(some 3, 0), (some 12, 1)]),
         (12, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]), (14, [(some 4, 0), (some 13, 3)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
    have hw9 : embedV4 (sparseVec [(9, (1 : K)), (12, g 3)]) ∈ E := by
      have h1 := E.add_mem hv9_raw (embedV4_sparse_mem_of_singlesG [(5, c 2 * g 2)] (by simp [he5]))
      have hsc := E.smul_mem (-(c 3 * g 1))⁻¹ h1
      have hne : -(c 3 * g 1) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc3 hg1)
      have heq : (-(c 3 * g 1))⁻¹ • (embedV4 (sparseVec [(5, -(c 2 * g 2)), (9, -(c 3 * g 1)),
          (12, -(c 3 * g 1 * g 3))]) + embedV4 (sparseVec [(5, c 2 * g 2)])) =
          embedV4 (sparseVec [(9, (1 : K)), (12, g 3)]) := by
        rw [← embedV4_add, ← embedV4_smul]; congr 1; funext r
        fin_cases r <;> simp [sparseVec] <;> first | ring1 | (field_simp [hne] <;> ring1)
      rwa [← heq]
    -- 3. `e_8 + g 2 • e_12 ∈ E` (from `L3_e8`: `2 -> 1`, `[5, 24, 21, 18]`)
    have hv8_raw : embedV4 (sparseVec [(5, -(c 3 * g 2)), (8, -(c 3 * g 1)), (12, -(c 3 * g 1 * g 2))]) ∈ E :=
      ker_lift_mem_of_specG hG h1S h2S [5, 24, 21, 18] [g 1 * g 2, -(c 3 * g 2), -(c 3 * g 2), -(c 3 * g 1)] rfl
        [(11, [(some 4, 0), (some 12, 1)]), (12, [(some 4, 0), (some 12, 2)]), (13, [(some 4, 0), (some 13, 3)])]
        [(5, [(none, 1)]), (8, [(none, 3)]), (11, [(some 4, 0), (some 12, 1)]),
         (12, [(some 4, 0), (some 11, 1), (some 12, 2), (some 13, 3)]), (13, [(some 4, 0), (some 13, 3)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
    have hw8 : embedV4 (sparseVec [(8, (1 : K)), (12, g 2)]) ∈ E := by
      have h1 := E.add_mem hv8_raw (embedV4_sparse_mem_of_singlesG [(5, c 3 * g 2)] (by simp [he5]))
      have hsc := E.smul_mem (-(c 3 * g 1))⁻¹ h1
      have hne : -(c 3 * g 1) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc3 hg1)
      have heq : (-(c 3 * g 1))⁻¹ • (embedV4 (sparseVec [(5, -(c 3 * g 2)), (8, -(c 3 * g 1)),
          (12, -(c 3 * g 1 * g 2))]) + embedV4 (sparseVec [(5, c 3 * g 2)])) =
          embedV4 (sparseVec [(8, (1 : K)), (12, g 2)]) := by
        rw [← embedV4_add, ← embedV4_smul]; congr 1; funext r
        fin_cases r <;> simp [sparseVec] <;> first | ring1 | (field_simp [hne] <;> ring1)
      rwa [← heq]
    -- 4. `e_1 + a 5 • e_12 ∈ E` (from `L4_e1`: `2 -> 1`, `[6, 18, 17]`)
    have hv1_raw : embedV4 (sparseVec [(1, g 2), (8, -a 5), (9, -a 5), (12, -(a 5 * g 3))]) ∈ E :=
      ker_lift_mem_of_specG hG h1S h2S [6, 18, 17] [g 2, -a 5, -a 5] rfl
        [(13, [(some 10, 0), (some 13, 1)]), (14, [(some 10, 0), (some 13, 2)])]
        [(1, [(none, 0)]), (8, [(none, 1)]), (9, [(none, 2)]),
         (12, [(some 10, 0), (some 13, 1), (some 14, 2)]),
         (13, [(some 10, 0), (some 13, 1)]), (14, [(some 10, 0), (some 13, 2)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
    have hw1 : embedV4 (sparseVec [(1, (1 : K)), (12, a 5)]) ∈ E := by
      have h1 := E.add_mem (E.add_mem hv1_raw (E.smul_mem (a 5) hw8)) (E.smul_mem (a 5) hw9)
      have hsc := E.smul_mem (g 2)⁻¹ h1
      have heq : (g 2)⁻¹ • ((embedV4 (sparseVec [(1, g 2), (8, -a 5), (9, -a 5), (12, -(a 5 * g 3))]) +
          a 5 • embedV4 (sparseVec [(8, (1 : K)), (12, g 2)])) +
          a 5 • embedV4 (sparseVec [(9, (1 : K)), (12, g 3)])) =
          embedV4 (sparseVec [(1, (1 : K)), (12, a 5)]) := by
        rw [← embedV4_smul, ← embedV4_smul, ← embedV4_add, ← embedV4_add, ← embedV4_smul]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> first | ring1 | (field_simp [hg2] <;> ring1)
      rwa [← heq]
    -- 5. `g 1 • e_13 - g 2 • e_12 ∈ E` (from `L12_e13`: `1 -> 3`, `[18, 20]`)
    have hw13_raw : embedV4 (sparseVec [(12, -(g 2 * g 2)), (13, g 1 * g 2)]) ∈ E :=
      lift_mem_of_specG hG h3S h1S [18, 20] [g 1, -g 2] rfl
        [(8, [(none, 0)]), (12, [(some 13, 0)]), (13, [(some 13, 0), (some 12, 1)])]
        [(12, [(some 13, 1)]), (13, [(some 13, 0)])] (by decide) (by decide)
        (by
          have heq : embedV4 (sparseVec [(8, g 1), (12, g 1 * g 2)]) =
              g 1 • embedV4 (sparseVec [(8, (1 : K)), (12, g 2)]) := by
            rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
          rw [heq]; exact E.smul_mem (g 1) hw8)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
    have hw13 : embedV4 (sparseVec [(12, -g 2), (13, g 1)]) ∈ E := by
      have hsc := E.smul_mem (g 2)⁻¹ hw13_raw
      have heq : (g 2)⁻¹ • embedV4 (sparseVec [(12, -(g 2 * g 2)), (13, g 1 * g 2)]) =
          embedV4 (sparseVec [(12, -g 2), (13, g 1)]) := by
        rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;>
          first | ring1 | (field_simp [hg2] <;> ring1)
      rwa [← heq]
    -- 6. `g 1 • e_14 - g 3 • e_12 ∈ E` (from `L13_e14`: `1 -> 4`, `[20, 21]`)
    have hv14_raw : embedV4 (sparseVec [(8, -g 2), (9, g 1), (13, -(g 1 * g 2)), (14, g 1 * g 1)]) ∈ E :=
      lift_mem_of_specG hG h4S h1S [20, 21] [g 1, -g 2] rfl
        [(12, [(some 12, 1)]), (13, [(some 12, 0)])]
        [(8, [(none, 1)]), (9, [(none, 0)]), (12, [(some 13, 0), (some 12, 1)]),
         (13, [(some 12, 1)]), (14, [(some 12, 0)])] (by decide) (by decide)
        (by
          have heq : embedV4 (sparseVec [(12, -(g 1 * g 2)), (13, g 1 * g 1)]) =
              g 1 • embedV4 (sparseVec [(12, -g 2), (13, g 1)]) := by
            rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
          rw [heq]; exact E.smul_mem (g 1) hw13)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
    have hw14 : embedV4 (sparseVec [(12, -g 3), (14, g 1)]) ∈ E := by
      have h1 := E.add_mem (E.add_mem (E.sub_mem hv14_raw (E.smul_mem (g 1) hw9))
        (E.smul_mem (g 2) hw8)) (E.smul_mem (g 2) hw13)
      have hsc := E.smul_mem (g 1)⁻¹ h1
      have heq : (g 1)⁻¹ • (((embedV4 (sparseVec [(8, -g 2), (9, g 1), (13, -(g 1 * g 2)), (14, g 1 * g 1)]) -
          g 1 • embedV4 (sparseVec [(9, (1 : K)), (12, g 3)])) +
          g 2 • embedV4 (sparseVec [(8, (1 : K)), (12, g 2)])) +
          g 2 • embedV4 (sparseVec [(12, -g 2), (13, g 1)])) =
          embedV4 (sparseVec [(12, -g 3), (14, g 1)]) := by
        rw [← embedV4_smul, ← embedV4_smul, ← embedV4_smul, ← embedV4_subG, ← embedV4_add, ← embedV4_add, ← embedV4_smul]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> first | ring1 | (field_simp [hg1] <;> ring1) | (field_simp [hg1]; right; ring1)
      rwa [← heq]
    -- 7. `e_6 ∈ E` (from `L5_e6`: `2 -> 4`, `[4, 24, 21, 17]`)
    have hv6_raw : embedV4 (sparseVec [(6, -(c 2 * g 2)), (8, -(c 2 * g 2)), (13, -(c 3 * g 1 * g 3))]) ∈ E :=
      ker_lift_mem_of_specG hG h4S h2S [4, 24, 21, 17] [g 1 * g 2, -(c 2 * g 2), -(c 2 * g 2), -(c 3 * g 1)] rfl
        [(11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]), (14, [(some 4, 0), (some 13, 3)])]
        [(6, [(none, 1)]), (8, [(none, 2)]), (11, [(some 3, 0), (some 12, 1)]),
         (12, [(some 3, 0), (some 12, 2)]), (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
    have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E := by
      have h1 := E.add_mem (E.add_mem hv6_raw (E.smul_mem (c 2 * g 2) hw8)) (E.smul_mem (c 2 * g 2) hw13)
      refine single_mem_of_scaleG (neg_ne_zero.mpr (mul_ne_zero hc2 hg2)) ?_
      have heq : embedV4 (sparseVec [(6, -(c 2 * g 2))]) =
          (embedV4 (sparseVec [(6, -(c 2 * g 2)), (8, -(c 2 * g 2)), (13, -(c 3 * g 1 * g 3))]) +
            (c 2 * g 2) • embedV4 (sparseVec [(8, (1 : K)), (12, g 2)])) +
            (c 2 * g 2) • embedV4 (sparseVec [(12, -g 2), (13, g 1)]) := by
        rw [← embedV4_smul, ← embedV4_smul, ← embedV4_add, ← embedV4_add]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> first | ring1 | linear_combination -(g 1) * hc23
      rwa [heq]
    -- 8. `g 1 • e_10 + g 2 * g 3 • e_12 ∈ E` (from `L6_e10`: `3 -> 1`, `[3, 23, 20, 16]`)
    have hv10_raw : embedV4 (sparseVec [(6, -(c 1 * g 3)), (10, -(c 2 * g 2)), (13, -(c 1 * g 1 * g 3))]) ∈ E :=
      ker_lift_mem_of_specG hG h1S h3S [3, 23, 20, 16] [g 2 * g 3, -(c 1 * g 3), -(c 1 * g 3), -(c 2 * g 2)] rfl
        [(11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 14, 3)])]
        [(6, [(none, 1)]), (10, [(none, 3)]), (11, [(some 2, 0), (some 13, 1)]),
         (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]), (14, [(some 3, 0), (some 14, 3)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
    have hw10 : embedV4 (sparseVec [(10, g 1), (12, g 2 * g 3)]) ∈ E := by
      have h1 := E.add_mem (E.add_mem hv10_raw (embedV4_sparse_mem_of_singlesG [(6, c 1 * g 3)] (by simp [he6])))
        (E.smul_mem (c 1 * g 3) hw13)
      have hsc := E.smul_mem (-c 1)⁻¹ h1
      have hne : -c 1 ≠ 0 := neg_ne_zero.mpr hc1
      have heq : (-c 1)⁻¹ • ((embedV4 (sparseVec [(6, -(c 1 * g 3)), (10, -(c 2 * g 2)), (13, -(c 1 * g 1 * g 3))]) +
          embedV4 (sparseVec [(6, c 1 * g 3)])) +
          (c 1 * g 3) • embedV4 (sparseVec [(12, -g 2), (13, g 1)])) =
          embedV4 (sparseVec [(10, g 1), (12, g 2 * g 3)]) := by
        rw [← embedV4_smul, ← embedV4_add, ← embedV4_add, ← embedV4_smul]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;>
          first | ring1 | (field_simp [hne]; done) | (field_simp [hne]; linear_combination -hc12) | (field_simp [hne]; right; ring1)
      rwa [← heq]
    -- 9. `e_7 ∈ E` (from `L11_e7`: `3 -> 4`, `[3, 23, 20, 16]`)
    have hv7_raw : embedV4 (sparseVec [(7, -(c 1 * g 3)), (9, -(c 1 * g 3)), (14, -(c 1 * g 1 * g 3))]) ∈ E :=
      ker_lift_mem_of_specG hG h4S h3S [3, 23, 20, 16] [g 2 * g 3, -(c 1 * g 3), -(c 1 * g 3), -(c 2 * g 2)] rfl
        [(11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 14, 3)])]
        [(7, [(none, 1)]), (9, [(none, 2)]), (11, [(some 2, 0), (some 13, 1)]),
         (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
    have he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E := by
      have h1 := E.add_mem (E.add_mem hv7_raw (E.smul_mem (c 1 * g 3) hw9)) (E.smul_mem (c 1 * g 3) hw14)
      refine single_mem_of_scaleG (neg_ne_zero.mpr (mul_ne_zero hc1 hg3)) ?_
      have heq : embedV4 (sparseVec [(7, -(c 1 * g 3))]) =
          (embedV4 (sparseVec [(7, -(c 1 * g 3)), (9, -(c 1 * g 3)), (14, -(c 1 * g 1 * g 3))]) +
            (c 1 * g 3) • embedV4 (sparseVec [(9, (1 : K)), (12, g 3)])) +
            (c 1 * g 3) • embedV4 (sparseVec [(12, -g 3), (14, g 1)]) := by
        rw [← embedV4_smul, ← embedV4_smul, ← embedV4_add, ← embedV4_add]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
      rwa [heq]
    -- 10. `e_0 + c 1 • e_12 ∈ E` (from `L7_e0`: `2 -> 3`, `[4, 24, 21, 17]`)
    have hv0_raw : embedV4 (sparseVec [(0, g 1 * g 2), (6, -(c 2 * g 2)), (8, -(c 2 * g 2)),
        (10, -(c 3 * g 1)), (13, -(c 3 * g 1 * g 3))]) ∈ E :=
      ker_lift_mem_of_specG hG h3S h2S [4, 24, 21, 17] [g 1 * g 2, -(c 2 * g 2), -(c 2 * g 2), -(c 3 * g 1)] rfl
        [(11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]), (14, [(some 4, 0), (some 13, 3)])]
        [(0, [(none, 0)]), (6, [(none, 1)]), (8, [(none, 2)]), (10, [(none, 3)]),
         (11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]),
         (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]), (14, [(some 4, 0), (some 13, 3)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
    have hw0 : embedV4 (sparseVec [(0, (1 : K)), (12, c 1)]) ∈ E := by
      have h1 := E.add_mem (E.sub_mem hv0_raw hv6_raw) (E.smul_mem (c 3) hw10)
      have hsc := E.smul_mem (g 1 * g 2)⁻¹ h1
      have hne : g 1 * g 2 ≠ 0 := mul_ne_zero hg1 hg2
      have heq : (g 1 * g 2)⁻¹ • ((embedV4 (sparseVec [(0, g 1 * g 2), (6, -(c 2 * g 2)), (8, -(c 2 * g 2)),
          (10, -(c 3 * g 1)), (13, -(c 3 * g 1 * g 3))]) -
          embedV4 (sparseVec [(6, -(c 2 * g 2)), (8, -(c 2 * g 2)), (13, -(c 3 * g 1 * g 3))])) +
          c 3 • embedV4 (sparseVec [(10, g 1), (12, g 2 * g 3)])) =
          embedV4 (sparseVec [(0, (1 : K)), (12, c 1)]) := by
        rw [← embedV4_subG, ← embedV4_smul, ← embedV4_add, ← embedV4_smul]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;>
          first | ring1 | (field_simp [hne]; done) | (field_simp [hne]; linear_combination -(hc12 + hc23))
      rwa [← heq]
    -- 11. `g 1 • e_3 + a 0 * g 3 • e_12 ∈ E` (from `L8_e3`: `2 -> 1`, `[11, 24, 17]`)
    have hv3_raw : embedV4 (sparseVec [(3, g 1 * g 2), (5, -(a 4 * g 2)), (9, -(a 1 * g 1))]) ∈ E :=
      ker_lift_mem_of_specG hG h1S h2S [11, 24, 17] [g 1 * g 2, -(a 4 * g 2), -(a 1 * g 1)] rfl
        [(11, [(some 9, 0), (some 12, 1)]), (14, [(some 6, 0), (some 13, 2)])]
        [(3, [(none, 0)]), (5, [(none, 1)]), (9, [(none, 2)]), (11, [(some 9, 0), (some 12, 1)]),
         (12, [(some 7, 0), (some 11, 1), (some 14, 2)]), (14, [(some 6, 0), (some 13, 2)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;>
          first | ring1 | linear_combination -g 1 * ha12)
    have hw3 : embedV4 (sparseVec [(3, g 1), (12, a 0 * g 3)]) ∈ E := by
      have h1 := E.add_mem (E.add_mem hv3_raw (embedV4_sparse_mem_of_singlesG [(5, a 4 * g 2)] (by simp [he5])))
        (E.smul_mem (a 1 * g 1) hw9)
      have hsc := E.smul_mem (g 2)⁻¹ h1
      have heq : (g 2)⁻¹ • ((embedV4 (sparseVec [(3, g 1 * g 2), (5, -(a 4 * g 2)), (9, -(a 1 * g 1))]) +
          embedV4 (sparseVec [(5, a 4 * g 2)])) +
          (a 1 * g 1) • embedV4 (sparseVec [(9, (1 : K)), (12, g 3)])) =
          embedV4 (sparseVec [(3, g 1), (12, a 0 * g 3)]) := by
        rw [← embedV4_smul, ← embedV4_add, ← embedV4_add, ← embedV4_smul]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;>
          first | ring1 | (field_simp [hg2] <;> linear_combination -ha01)
      rwa [← heq]
    -- 12. `g 1 • e_2 + a 1 * g 3 • e_12 ∈ E` (from `L9_e2`: `2 -> 3`, `[11, 24, 17]`)
    have hv2_raw : embedV4 (sparseVec [(2, g 1 * g 2), (6, -(a 4 * g 2)), (10, -(a 1 * g 1))]) ∈ E :=
      ker_lift_mem_of_specG hG h3S h2S [11, 24, 17] [g 1 * g 2, -(a 4 * g 2), -(a 1 * g 1)] rfl
        [(11, [(some 9, 0), (some 12, 1)]), (14, [(some 6, 0), (some 13, 2)])]
        [(2, [(none, 0)]), (6, [(none, 1)]), (10, [(none, 2)]), (11, [(some 9, 0), (some 12, 1)]),
         (13, [(some 7, 0), (some 11, 1), (some 14, 2)]), (14, [(some 6, 0), (some 13, 2)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;>
          first | ring1 | linear_combination -g 1 * ha12)
    have hw2 : embedV4 (sparseVec [(2, g 1), (12, a 1 * g 3)]) ∈ E := by
      have h1 := E.add_mem (E.add_mem hv2_raw (embedV4_sparse_mem_of_singlesG [(6, a 4 * g 2)] (by simp [he6])))
        (E.smul_mem (a 1) hw10)
      have hsc := E.smul_mem (g 2)⁻¹ h1
      have heq : (g 2)⁻¹ • ((embedV4 (sparseVec [(2, g 1 * g 2), (6, -(a 4 * g 2)), (10, -(a 1 * g 1))]) +
          embedV4 (sparseVec [(6, a 4 * g 2)])) +
          a 1 • embedV4 (sparseVec [(10, g 1), (12, g 2 * g 3)])) =
          embedV4 (sparseVec [(2, g 1), (12, a 1 * g 3)]) := by
        rw [← embedV4_smul, ← embedV4_add, ← embedV4_add, ← embedV4_smul]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> first | ring1 | (field_simp [hg2] <;> ring1)
      rwa [← heq]
    -- 13. `g 1 • e_4 + a 0 * g 2 • e_12 ∈ E` (from `L10_e4`: `2 -> 1`, `[12, 24, 18]`)
    have hv4_raw : embedV4 (sparseVec [(4, g 1 * g 2), (5, -(a 3 * g 2)), (8, -(a 1 * g 1))]) ∈ E :=
      ker_lift_mem_of_specG hG h1S h2S [12, 24, 18] [g 1 * g 2, -(a 3 * g 2), -(a 1 * g 1)] rfl
        [(11, [(some 8, 0), (some 12, 1)]), (13, [(some 6, 0), (some 13, 2)])]
        [(4, [(none, 0)]), (5, [(none, 1)]), (8, [(none, 2)]), (11, [(some 8, 0), (some 12, 1)]),
         (12, [(some 6, 0), (some 11, 1), (some 13, 2)]), (13, [(some 6, 0), (some 13, 2)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
    have hw4 : embedV4 (sparseVec [(4, g 1), (12, a 0 * g 2)]) ∈ E := by
      have h1 := E.add_mem (E.add_mem hv4_raw (embedV4_sparse_mem_of_singlesG [(5, a 3 * g 2)] (by simp [he5])))
        (E.smul_mem (a 1 * g 1) hw8)
      have hsc := E.smul_mem (g 2)⁻¹ h1
      have heq : (g 2)⁻¹ • ((embedV4 (sparseVec [(4, g 1 * g 2), (5, -(a 3 * g 2)), (8, -(a 1 * g 1))]) +
          embedV4 (sparseVec [(5, a 3 * g 2)])) +
          (a 1 * g 1) • embedV4 (sparseVec [(8, (1 : K)), (12, g 2)])) =
          embedV4 (sparseVec [(4, g 1), (12, a 0 * g 2)]) := by
        rw [← embedV4_smul, ← embedV4_add, ← embedV4_add, ← embedV4_smul]
        congr 1; funext r; fin_cases r <;> simp [sparseVec] <;>
          first | ring1 | (field_simp [hg2] <;> linear_combination -ha01)
      rwa [← heq]
    -- Assemble `uCov2A := embedV4 (uCov2AVec c a g)` and apply `dr_sum_of_perp_fixed_F_and_uCov_n0c`!
    set uCov : Vertex 4 → K := embedV4 (uCov2AVec c a g)
    have hsum_v4 (f : Vertex 4 → K) (hft : f top4V = 0) :
        ∑ v : Vertex 4, f v = ∑ r : Fin 15, f (v4Low r) := by
      have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
      rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
        by_cases hvt : v = top4V
        · exact hvt ▸ hft
        · exfalso; apply hv; obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hvt
          exact Finset.mem_image_of_mem v4Low (Finset.mem_univ r))]
      exact Finset.sum_image fun r₁ _ r₂ _ h ↦ v4Low_injective h
    have hu_inv : ∀ i ∈ S1234G, ∀ j ∈ S1234G, ∀ η : Vertex 5 → K,
        ∑ v : Vertex 4, uCov v * tauUp Q b η i v = ∑ v : Vertex 4, uCov v * tauUp Q b η j v := by
      have h1 (i : Fin 5) (hi : i ∈ S1234G) (η : Vertex 5 → K) :
          ∑ v : Vertex 4, uCov v * tauUp Q b η i v = ∑ v : Vertex 4, uCov v * tauUp Q b η 1 v := by
        rw [hsum_v4 _ (by simp [uCov, embedV4_top]), hsum_v4 _ (by simp [uCov, embedV4_top])]
        have hdot (m : Fin 5) :
            ∑ r : Fin 15, uCov (v4Low r) * tauUp Q b η m (v4Low r) =
              ∑ col : Fin 26, (∑ r : Fin 15, uCov2AVec c a g r *
                tauMat (fun _ ↦ cagVec c a g) m r col) * restrictV5 η col := by
          have hr (r : Fin 15) :
              uCov (v4Low r) * tauUp Q b η m (v4Low r) =
                ∑ col : Fin 26, uCov2AVec c a g r * tauMat (fun _ ↦ cagVec c a g) m r col *
                  restrictV5 η col := by
            have := congrFun (hG η m) r
            dsimp only [restrictV4, uCov] at this ⊢
            rw [embedV4_v4Low, this, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun col _ ↦ by ring
          simp_rw [hr]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun col _ ↦ by rw [Finset.sum_mul]
        rw [hdot i, hdot 1]
        refine Finset.sum_congr rfl fun col _ ↦ ?_
        rw [uCov2A_dot_tauMat_eq hg0 hg1 hc12 hc23 ha01 ha02 ha34 ha53 i hi col]
      intro i hi j hj η; exact (h1 i hi η).trans (h1 j hj η).symm
    have hPerp : ∀ w : Vertex 4 → K, w top4V = 0 →
        (∀ v ∈ ({lagW3 0} : Finset (Vertex 4)), w v = 0) →
        (∑ v : Vertex 4, uCov v * w v = 0) → w ∈ E := by
      intro w hwt hwF horth
      rw [hsum_v4 _ (by simp [uCov, embedV4_top])] at horth
      have h15 (f : Fin 15 → K) : ∑ r : Fin 15, f r =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
        simp [Fin.sum_univ_succ]; ring
      rw [h15] at horth
      simp only [uCov, embedV4_v4Low, uCov2AVec] at horth
      have hw11 : w (v4Low 11) = 0 := by
        have h0 := hwF (lagW3 0) (Finset.mem_singleton_self _)
        rwa [← v4Low_lagW3 0] at h0
      -- Express `w` explicitly as a linear combination of the 13 basis vectors in `E`!
      have hw_comb : w =
          w (v4Low 0) • embedV4 (sparseVec [(0, (1 : K)), (12, c 1)]) +
          w (v4Low 1) • embedV4 (sparseVec [(1, (1 : K)), (12, a 5)]) +
          (w (v4Low 2) / g 1) • embedV4 (sparseVec [(2, g 1), (12, a 1 * g 3)]) +
          (w (v4Low 3) / g 1) • embedV4 (sparseVec [(3, g 1), (12, a 0 * g 3)]) +
          (w (v4Low 4) / g 1) • embedV4 (sparseVec [(4, g 1), (12, a 0 * g 2)]) +
          w (v4Low 5) • Pi.single (v4Low 5) 1 +
          w (v4Low 6) • Pi.single (v4Low 6) 1 +
          w (v4Low 7) • Pi.single (v4Low 7) 1 +
          w (v4Low 8) • embedV4 (sparseVec [(8, (1 : K)), (12, g 2)]) +
          w (v4Low 9) • embedV4 (sparseVec [(9, (1 : K)), (12, g 3)]) +
          (w (v4Low 10) / g 1) • embedV4 (sparseVec [(10, g 1), (12, g 2 * g 3)]) +
          (w (v4Low 13) / g 1) • embedV4 (sparseVec [(12, -g 2), (13, g 1)]) +
          (w (v4Low 14) / g 1) • embedV4 (sparseVec [(12, -g 3), (14, g 1)]) := by
        funext v
        by_cases hvt : v = top4V
        · subst hvt
          simp [hwt, embedV4_top, Pi.single_eq_of_ne (v4Low_ne_top _).symm]
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hvt
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, embedV4_v4Low]
          fin_cases r <;> simp [sparseVec, hw11, Pi.single_eq_of_ne, v4Low_injective.ne] <;>
            first | ring1 | (field_simp [hg1] <;> ring1) | (field_simp [hg1]; linear_combination horth)
      rw [hw_comb]
      refine E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem
        (E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem (E.add_mem
        (E.smul_mem _ hw0) (E.smul_mem _ hw1)) (E.smul_mem _ hw2)) (E.smul_mem _ hw3))
        (E.smul_mem _ hw4)) (E.smul_mem _ he5)) (E.smul_mem _ he6)) (E.smul_mem _ he7))
        (E.smul_mem _ hw8)) (E.smul_mem _ hw9)) (E.smul_mem _ hw10)) (E.smul_mem _ hw13))
        (E.smul_mem _ hw14)
    have hSURJ := surj_S1234_of_c123_ne_zero hG hg1 hg2 hg3 hc
    have hu_l0 : uCov (lagW3 0) = 0 := by rw [← v4Low_lagW3 0]; simp [uCov, embedV4_v4Low, uCov2AVec]
    have hu_l1 : uCov (lagW3 1) = g 1 := by rw [← v4Low_lagW3 1]; simp [uCov, embedV4_v4Low, uCov2AVec]
    have hu_l2 : uCov (lagW3 2) = g 2 := by rw [← v4Low_lagW3 2]; simp [uCov, embedV4_v4Low, uCov2AVec]
    have hu_l3 : uCov (lagW3 3) = g 3 := by rw [← v4Low_lagW3 3]; simp [uCov, embedV4_v4Low, uCov2AVec]
    have hDr_sum := dr_sum_of_perp_fixed_F_and_uCov_n0c h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hA1 h.hB1
      h.hSing hαx hAx (S := S1234G) (F := {lagW3 0}) (by decide) (lagW3 1) (by decide) (by decide)
      (by decide) (by decide) hSURJ uCov (embedV4_top _)
      (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hu_l0) (by rw [hu_l1]; exact hg1)
      hu_inv hPerp
    have h12 (η : Vertex 5 → K) :
        eval (lowEta η 2) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
        eval (lowEta η 1) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) := by
      have h' := hDr_sum 1 h1S 2 h2S η
      rw [Fin.sum_univ_four, Fin.sum_univ_four, hu_l0, hu_l1, hu_l2, hu_l3] at h'
      simp only [zero_mul, zero_add,
        show (1 : Fin 5).succAbove 1 = 2 by decide, show (1 : Fin 5).succAbove 2 = 3 by decide,
        show (1 : Fin 5).succAbove 3 = 4 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
        show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide] at h'
      exact mul_left_cancel₀ hg1 (by linear_combination h')
    have h23 (η : Vertex 5 → K) :
        eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
        eval (lowEta η 2) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) := by
      have h' := hDr_sum 2 h2S 3 h3S η
      rw [Fin.sum_univ_four, Fin.sum_univ_four, hu_l0, hu_l1, hu_l2, hu_l3] at h'
      simp only [zero_mul, zero_add,
        show (2 : Fin 5).succAbove 1 = 1 by decide, show (2 : Fin 5).succAbove 2 = 3 by decide,
        show (2 : Fin 5).succAbove 3 = 4 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide] at h'
      exact mul_left_cancel₀ hg2 (by linear_combination h')
    have h34 (η : Vertex 5 → K) :
        eval (lowEta η 4) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
        eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) := by
      have h' := hDr_sum 3 h3S 4 h4S η
      rw [Fin.sum_univ_four, Fin.sum_univ_four, hu_l0, hu_l1, hu_l2, hu_l3] at h'
      simp only [zero_mul, zero_add,
        show (3 : Fin 5).succAbove 1 = 1 by decide, show (3 : Fin 5).succAbove 2 = 2 by decide,
        show (3 : Fin 5).succAbove 3 = 4 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
        show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide] at h'
      exact mul_left_cancel₀ hg3 (by linear_combination h')
    exact false_of_dr_12_23_34_eq_of_singG h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing hDr_ne h12 h23 h34

/-! ### Section 3: Branch 2B Closure (`g 1 + g 2 = 0 ∧ g 2 + g 3 = 0`, `c ≠ 0`) -/

private theorem eval_aeval_G {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (y : τ → K) (P : MvPolynomial σ K) :
    eval y (aeval f P) = eval (fun i ↦ eval y (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem isHomog_sum_eqGC {σ : Type*} {P : MvPolynomial σ K} {d : ℕ}
    (h : P.IsHomogeneous d) {s : σ →₀ ℕ} (hs : P.coeff s ≠ 0) :
    s.sum (fun _ e ↦ e) = d := by
  simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h hs

private theorem homogPartBT_zero_eq_CG {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ K) :
    homogPartBT 0 P = C (P.coeff 0) := by
  ext s; rw [coeff_homogPartBT, coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]
    have hpos : s.sum (fun _ e ↦ e) ≠ 0 := by
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs
      have h1 := Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hv
      have h2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have : ∑ u ∈ s.support, s u = s.sum (fun _ e ↦ e) := rfl; omega
    rw [ite_eq_right hpos]

private theorem eval_zero_eq_coeff_zeroGC {σ : Type*} [DecidableEq σ]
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

private theorem eval_shiftPolyBTGC {σ : Type*} [DecidableEq σ] (base w : σ → K) (F : MvPolynomial σ K) :
    eval w (shiftPolyBT base F) = eval (fun v ↦ w v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

private theorem homogPartBT_subGC {σ : Type*} [DecidableEq σ] (m : ℕ)
    (P₁ P₂ : MvPolynomial σ K) :
    homogPartBT m (P₁ - P₂) = homogPartBT m P₁ - homogPartBT m P₂ := by
  ext s; rw [coeff_homogPartBT, coeff_sub, coeff_sub, coeff_homogPartBT, coeff_homogPartBT]
  split_ifs <;> ring

private theorem homogPartBT_mul_eqGC {σ : Type*} [DecidableEq σ] (m : ℕ)
    (P₁ P₂ : MvPolynomial σ K) :
    homogPartBT m (P₁ * P₂) =
      ∑ pq ∈ Finset.antidiagonal m, homogPartBT pq.1 P₁ * homogPartBT pq.2 P₂ := by
  classical
  ext s
  rw [coeff_homogPartBT, coeff_sum]
  by_cases hs : s.sum (fun _ e ↦ e) = m
  · rw [ite_eq_left hs, MvPolynomial.coeff_mul]
    simp_rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hab_s : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
    have hsum_deg : ab.1.sum (fun _ e ↦ e) + ab.2.sum (fun _ e ↦ e) = m := by
      rw [← hs, ← hab_s, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rw [Finset.sum_eq_single (ab.1.sum (fun _ e ↦ e), ab.2.sum (fun _ e ↦ e))]
    · rw [coeff_homogPartBT, coeff_homogPartBT, ite_eq_left rfl, ite_eq_left rfl]
    · rintro ⟨p, q⟩ _ hne
      rw [coeff_homogPartBT, coeff_homogPartBT]
      by_cases h1 : ab.1.sum (fun _ e ↦ e) = p
      · have h2 : ab.2.sum (fun _ e ↦ e) ≠ q := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr hsum_deg) hnot
  · rw [ite_eq_right hs]
    symm; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hab_s : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
    have hpq_m : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
    rw [coeff_homogPartBT, coeff_homogPartBT]
    by_cases h1 : ab.1.sum (fun _ e ↦ e) = pq.1
    · have h2 : ab.2.sum (fun _ e ↦ e) ≠ pq.2 := fun h2 ↦ hs (by
        rw [← hab_s, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), h1, h2, hpq_m])
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private theorem homogPartBT_mul_lt_zeroG {σ : Type*} [DecidableEq σ]
    {P₁ P₂ : MvPolynomial σ K} {k₁ k₂ m : ℕ}
    (h1 : ∀ j < k₁, homogPartBT j P₁ = 0) (h2 : ∀ j < k₂, homogPartBT j P₂ = 0)
    (hm : m < k₁ + k₂) : homogPartBT m (P₁ * P₂) = 0 := by
  rw [homogPartBT_mul_eqGC]
  refine Finset.sum_eq_zero fun pq hpq ↦ ?_
  have hpqm : pq.1 + pq.2 = m := Finset.mem_antidiagonal.mp hpq
  by_cases hlt : pq.1 < k₁
  · rw [h1 pq.1 hlt, zero_mul]
  · rw [h2 pq.2 (by omega), mul_zero]

private theorem homogPartBT_mul_minG {σ : Type*} [DecidableEq σ]
    {P₁ P₂ : MvPolynomial σ K} {k₁ k₂ : ℕ}
    (h1 : ∀ j < k₁, homogPartBT j P₁ = 0) (h2 : ∀ j < k₂, homogPartBT j P₂ = 0) :
    homogPartBT (k₁ + k₂) (P₁ * P₂) = homogPartBT k₁ P₁ * homogPartBT k₂ P₂ := by
  rw [homogPartBT_mul_eqGC, Finset.sum_eq_single (k₁, k₂)]
  · rintro ⟨p, q⟩ hpq hne
    have hpqm : p + q = k₁ + k₂ := Finset.mem_antidiagonal.mp hpq
    by_cases hlt : p < k₁
    · rw [h1 p hlt, zero_mul]
    · have hq : q < k₂ := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
      rw [h2 q hq, mul_zero]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : k₁ + k₂ = k₁ + k₂)) hnot

private theorem homogPartBT_eq_self_of_isHomogeneousGC {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {d : ℕ} (hP : P.IsHomogeneous d) :
    homogPartBT d P = P ∧ ∀ m ≠ d, homogPartBT m P = 0 := by
  refine ⟨?_, fun m hmd ↦ ?_⟩
  · ext s; rw [coeff_homogPartBT]
    by_cases hs : P.coeff s = 0
    · rw [hs]; split_ifs <;> rfl
    · rw [ite_eq_left (isHomog_sum_eqGC hP hs)]
  · ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hs : P.coeff s = 0
    · rw [hs]; split_ifs <;> rfl
    · have hd := isHomog_sum_eqGC hP hs
      rw [ite_eq_right (by omega)]

private theorem exists_coprime_homog_factorizationG {σ : Type*} [DecidableEq σ]
    {H L : MvPolynomial σ K} {dH dL : ℕ}
    (hH_hom : H.IsHomogeneous dH) (hL_hom : L.IsHomogeneous dL)
    (hH_ne : H ≠ 0) (hL_ne : L ≠ 0) :
    ∃ G H' L' : MvPolynomial σ K,
      G ≠ 0 ∧ H' ≠ 0 ∧ L' ≠ 0 ∧
      H = G * H' ∧ L = G * L' ∧ IsRelPrime H' L' ∧
      ∃ dG dH' dL' : ℕ,
        G.IsHomogeneous dG ∧ H'.IsHomogeneous dH' ∧ L'.IsHomogeneous dL' ∧
        dG + dH' = dH ∧ dG + dL' = dL := by
  classical
  let _ : GCDMonoid (MvPolynomial σ K) := UniqueFactorizationMonoid.toGCDMonoid _
  set G : MvPolynomial σ K := gcd H L with hG_def
  obtain ⟨H', hH_eq⟩ := gcd_dvd_left H L
  obtain ⟨L', hL_eq⟩ := gcd_dvd_right H L
  rw [← hG_def] at hH_eq hL_eq
  have hG_ne : G ≠ 0 := fun h0 ↦ hH_ne (by rw [hH_eq, h0, zero_mul])
  have hH'_ne : H' ≠ 0 := fun h0 ↦ hH_ne (by rw [hH_eq, h0, mul_zero])
  have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL_eq, h0, mul_zero])
  have hRP : IsRelPrime H' L' := by
    intro D hDH' hDL'
    have hGD_H : G * D ∣ H := by
      obtain ⟨q, hq⟩ := hDH'; exact ⟨q, by rw [hH_eq, hq, mul_assoc]⟩
    have hGD_L : G * D ∣ L := by
      obtain ⟨q, hq⟩ := hDL'; exact ⟨q, by rw [hL_eq, hq, mul_assoc]⟩
    have hGD_G : G * D ∣ G := by rw [hG_def]; exact dvd_gcd hGD_H hGD_L
    obtain ⟨q, hq⟩ := hGD_G
    have hDq : D * q = 1 := mul_left_cancel₀ hG_ne (by linear_combination -hq)
    exact isUnit_iff_exists_inv.mpr ⟨q, hDq⟩
  obtain ⟨dG, dH', hsumH, hG_hom, hH'_hom⟩ :=
    isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (hH_eq ▸ hH_hom)
  obtain ⟨dG', dL', hsumL, hG_hom', hL'_hom⟩ :=
    isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (hL_eq ▸ hL_hom)
  have hdG_eq : dG' = dG := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hG_ne
    have h1 := isHomog_sum_eqGC hG_hom (mem_support_iff.mp hs)
    have h2 := isHomog_sum_eqGC hG_hom' (mem_support_iff.mp hs)
    omega
  exact ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH_eq, hL_eq, hRP,
    dG, dH', dL', hG_hom, hH'_hom, hL'_hom, hsumH, hdG_eq ▸ hsumL⟩

private theorem isHomogeneous_aeval_tauUpPolyG {Q : MvPolynomial (Vertex 4) K}
    {b : InitialData 4 K} (i : Fin 5) {P : MvPolynomial (Vertex 4) K} {d : ℕ}
    (hP : P.IsHomogeneous d) : (aeval (tauUpPoly Q b i) P).IsHomogeneous d := by
  have hlin (v : Vertex 4) : (tauUpPoly Q b i v).IsHomogeneous 1 := by
    unfold tauUpPoly
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun w _ ↦ ?_
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Vertex 5) _).mul (MvPolynomial.isHomogeneous_X K w)
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [aeval_monomial, Finsupp.prod]
  have hsd : ∑ v ∈ s.support, s v = d := isHomog_sum_eqGC hP (mem_support_iff.mp hs)
  have hprod : (∏ v ∈ s.support, (tauUpPoly Q b i v) ^ s v).IsHomogeneous (∑ v ∈ s.support, s v) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun v _ ↦ ?_
    simpa [mul_one] using (hlin v).pow (s v)
  rw [hsd] at hprod
  simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Vertex 5) (P.coeff s)).mul hprod


private theorem tauUp_sum_smulGC (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (i : Fin 5) {ι : Type*} (s : Finset ι) (c : ι → K) (η : ι → Vertex 5 → K) (v : Vertex 4) :
    tauUp Q b (fun u ↦ ∑ r ∈ s, c r * η r u) i v = ∑ r ∈ s, c r * tauUp Q b (η r) i v := by
  have hfun : (fun u ↦ ∑ r ∈ s, c r * η r u) = ∑ r ∈ s, c r • η r := by
    funext u; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  change (tauUpLin Q b i) (∑ r ∈ s, c r • η r) v = _
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]; rfl


private theorem fac_iGC [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {H' L' : MvPolynomial (Vertex 4) K} {dH' dL' : ℕ}
    (hH'_ne : H' ≠ 0) (hH'_top : H'.degreeOf top4V = 0) (hL'_top : L'.degreeOf top4V = 0)
    (hH'_hom : H'.IsHomogeneous dH') (hL'_hom : L'.IsHomogeneous dL')
    (hrel : IsRelPrime H' L')
    (hsurj234 : ∀ (i : Fin 5), (i = 2 ∨ i = 3 ∨ i = 4) →
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hW_1234 : ∀ (i j : Fin 5), (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) → (j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) →
      aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
      aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L')
    (hL2_ne : aeval (tauUpPoly Q b 2) L' ≠ 0)
    (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) :
    ∃ ci : K, aeval (tauUpPoly Q b i) H' = C ci * aeval (tauUpPoly Q b 2) H' ∧
              aeval (tauUpPoly Q b i) L' = C ci * aeval (tauUpPoly Q b 2) L' := by
  choose η_r hη_r using fun r' : Fin 15 ↦ hsurj234 2 (Or.inl rfl) (Pi.single (v4Low r') 1)
  let ψ2 : MvPolynomial (Vertex 5) K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval fun u : Vertex 5 ↦ ∑ r' : Fin 15, C (η_r r' u) * X (v4Low r')
  have hψ2 (F : MvPolynomial (Vertex 4) K) (hFtop : F.degreeOf top4V = 0) :
      ψ2 (aeval (tauUpPoly Q b 2) F) = F := by
    refine MvPolynomial.funext fun w ↦ ?_
    have hev_lin (v : Vertex 4) (hvt : v ≠ top4V) : eval w (ψ2 (tauUpPoly Q b 2 v)) = w v := by
      obtain ⟨r₀, rfl⟩ := v4Low_of_ne_top v hvt
      rw [eval_aeval_G, show (fun u ↦ eval w (∑ r' : Fin 15, C (η_r r' u) * X (v4Low r'))) =
          (fun u ↦ ∑ r' : Fin 15, w (v4Low r') * η_r r' u) by
        funext u; simp only [map_sum, map_mul, eval_C, eval_X]; refine Finset.sum_congr rfl fun r' _ ↦ mul_comm _ _]
      rw [eval_tauUpPoly, tauUp_sum_smulGC Q b 2, Finset.sum_eq_single r₀]
      · rw [hη_r r₀ (v4Low r₀) (v4Low_ne_top r₀), Pi.single_eq_same, mul_one]
      · intro r' _ hne; rw [hη_r r' (v4Low r₀) (v4Low_ne_top r₀),
          Pi.single_eq_of_ne (fun h ↦ hne (v4Low_injective h).symm), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ r₀) h'
    rw [eval_aeval_G, eval_aeval_G]; conv_lhs => rw [eval_eq']
    conv_rhs => rw [eval_eq']
    refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hvt : v = top4V
    · subst hvt; have hs0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hFtop)
      rw [hs0, pow_zero, pow_zero]
    · have hv_eq : eval (fun u ↦ eval w (∑ r' : Fin 15, C (η_r r' u) * X (v4Low r'))) (tauUpPoly Q b 2 v) = w v := by
        rw [← eval_aeval_G]; exact hev_lin v hvt
      rw [hv_eq]
  have hrel2 : IsRelPrime (aeval (tauUpPoly Q b 2) H') (aeval (tauUpPoly Q b 2) L') := by
    intro D hDH hDL
    have h1 : ψ2 D ∣ H' := by obtain ⟨M, hM⟩ := hDH; exact ⟨ψ2 M, by rw [← map_mul, ← hM, hψ2 H' hH'_top]⟩
    have h2 : ψ2 D ∣ L' := by obtain ⟨M, hM⟩ := hDL; exact ⟨ψ2 M, by rw [← map_mul, ← hM, hψ2 L' hL'_top]⟩
    obtain ⟨W, hW⟩ := (hrel h1 h2).exists_right_inv
    have hD_hom : ∃ dD, D.IsHomogeneous dD := by
      obtain ⟨M, hM⟩ := hDH
      by_cases hD0 : D = 0; · exact ⟨0, hD0 ▸ MvPolynomial.isHomogeneous_zero _ _ 0⟩
      by_cases hM0 : M = 0
      · exfalso; rw [hM0, mul_zero] at hM; exact hH'_ne (by rw [← hψ2 H' hH'_top, hM, map_zero])
      · obtain ⟨d1, _, _, h1', _⟩ := isHomogeneous_of_mul_isHomogeneous hD0 hM0
          (hM ▸ isHomogeneous_aeval_tauUpPolyG 2 hH'_hom)
        exact ⟨d1, h1'⟩
    obtain ⟨dD, hDd⟩ := hD_hom
    have hdD0 : dD = 0 := by
      by_contra hpos
      have h0 : (ψ2 D).coeff 0 = 0 := by
        have hψ_hom : (ψ2 D).IsHomogeneous dD := by
          dsimp only [ψ2]
          have hf_hom : ∀ u : Vertex 5,
              (∑ r' : Fin 15, C (η_r r' u) * X (v4Low r') : MvPolynomial (Vertex 4) K).IsHomogeneous 1 := fun u ↦ by
            refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r' _ ↦ ?_
            simpa using (MvPolynomial.isHomogeneous_C (Vertex 4) (η_r r' u)).mul
              (MvPolynomial.isHomogeneous_X K (v4Low r'))
          have h1 := MvPolynomial.IsHomogeneous.aeval hDd
            (fun u : Vertex 5 ↦ ∑ r' : Fin 15, C (η_r r' u) * X (v4Low r')) hf_hom
          simpa only [one_mul] using h1
        by_contra hne; have := isHomog_sum_eqGC hψ_hom hne; simp at this; omega
      have hev := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hW
      rw [map_mul, map_one, eval_zero_eq_coeff_zeroGC (ψ2 D), h0, zero_mul] at hev
      exact zero_ne_one hev
    have hD_C : D = C (D.coeff 0) := by
      ext s; rw [coeff_C]; by_cases hs : s = 0; · subst hs; simp
      rw [ite_eq_right (Ne.symm hs)]; by_contra hne
      have hsd := isHomog_sum_eqGC (hdD0 ▸ hDd) hne
      obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
      have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
      have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
    have hc0_ne : D.coeff 0 ≠ 0 := fun h0 ↦ by
      rw [hD_C, h0, map_zero, map_zero, zero_mul] at hW; exact zero_ne_one hW
    exact isUnit_iff_exists_inv.mpr ⟨C (D.coeff 0)⁻¹, by
      conv_lhs => arg 1; rw [hD_C]
      rw [← map_mul, mul_inv_cancel₀ hc0_ne, map_one]⟩
  have hdvd : aeval (tauUpPoly Q b 2) L' ∣ aeval (tauUpPoly Q b i) L' :=
    hrel2.symm.dvd_of_dvd_mul_left ⟨aeval (tauUpPoly Q b i) H', by rw [← hW_1234 i 2 hi (Or.inr (Or.inl rfl)), mul_comm]⟩
  obtain ⟨M, hM⟩ := hdvd
  have hM_hom : M.IsHomogeneous 0 := by
    by_cases hM0 : M = 0
    · rw [hM0]; exact MvPolynomial.isHomogeneous_zero _ _ 0
    · obtain ⟨d1, d2, hsum, h1', h2'⟩ := isHomogeneous_of_mul_isHomogeneous hL2_ne hM0
        (hM ▸ isHomogeneous_aeval_tauUpPolyG i hL'_hom)
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hL2_ne
      have := isHomog_sum_eqGC h1' (mem_support_iff.mp hs)
      have := isHomog_sum_eqGC (isHomogeneous_aeval_tauUpPolyG 2 hL'_hom) (mem_support_iff.mp hs)
      have hd2 : d2 = 0 := by omega
      rwa [hd2] at h2'
  set ci : K := M.coeff 0
  have hM_C : M = C ci := by
    ext s; rw [coeff_C]; by_cases hs : s = 0; · subst hs; simp [ci]
    rw [ite_eq_right (Ne.symm hs)]; by_contra hne
    have hsd := isHomog_sum_eqGC hM_hom hne
    obtain ⟨k', hk'⟩ := Finsupp.support_nonempty_iff.mpr hs
    have := Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _) hk'
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk')
    have : ∑ j ∈ s.support, s j = s.sum (fun _ e ↦ e) := rfl; omega
  refine ⟨ci, ?_, by rw [hM, hM_C, mul_comm]⟩
  have hcr := hW_1234 i 2 hi (Or.inr (Or.inl rfl))
  rw [hM, hM_C] at hcr; exact mul_right_cancel₀ hL2_ne (by linear_combination hcr)

private theorem mem_S1234G_iffC (i : Fin 5) : i ∈ S1234G ↔ (i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) := by
  revert i; decide

set_option maxHeartbeats 1200000 in
/-- **Universal `W₃`-Only Closure on `S = {1, 2, 3, 4}` (for ARBITRARY `c, a, g` with `hSURJ` on `{1,2,3,4}`):**
whenever `kerImgClosure {1,2,3,4} Q b` contains all 11 low basis vectors `e_0..e_10` and `tauUp`
is surjective on `{1, 2, 3, 4}`, `semiInv_w3_only_1234_n0c` + excess-order induction yields `False`! -/
private theorem false_of_w3_only_S1234G [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hSURJ : ∀ i ∈ S1234G, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i v = w v)
    (hlow : ∀ r : Fin 11, (Pi.single (v4Low ⟨r.1, by omega⟩) (1 : K) : Vertex 4 → K) ∈
      kerImgClosure S1234G Q (layB (x 0) (x 1) (x 2) (x 3))) :
    False := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  set A := shiftPolyBT U (pderiv top4V Q)
  set B := shiftPolyBT U (killVarBT top4V Q)
  have hAU : eval U (pderiv top4V Q) = 0 := by
    have h1 := eval_clearedA1 Q x hαx
    rw [h.hA1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegA Q) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
    rw [hsh] at h0
    unfold U layU
    rw [← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).1]
    exact h0
  have hBU : eval U (killVarBT top4V Q) = 0 := by
    have h1 := eval_clearedB1 Q x hαx
    rw [h.hB1, map_zero] at h1
    have h0 : eval (shift4Val Q x) (allDegB Q) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
      funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
    rw [hsh] at h0
    unfold U layU
    have hupd : update (topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0) top4V 0 =
        topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
      · simp [hv]
    rw [eval_killVarBT, hupd, ← eval_topB, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).2]
    exact h0
  have hA_ne : A ≠ 0 := by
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
    have h0 : (m - Finsupp.single top4V (1 : ℕ)) top4V = 0 := by
      simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm1]
    rw [hadd, h0, Nat.cast_zero, zero_add, mul_one] at hc; exact mem_support_iff.mp hm_supp hc
  have hex_a : ∃ k : ℕ, homogPartBT k A ≠ 0 := exists_homogPartBT_ne_zero hA_ne
  set a_ord : ℕ := Nat.find hex_a
  have ha_ne : homogPartBT a_ord A ≠ 0 := Nat.find_spec hex_a
  have ha_lt : ∀ m < a_ord, homogPartBT m A = 0 := fun m hm ↦ by by_contra h0; exact Nat.find_min hex_a hm h0
  have ha1 : 1 ≤ a_ord := by
    by_contra hlt; have ha0' : a_ord = 0 := by omega
    apply ha_ne; rw [ha0', homogPartBT_zero_eq_CG]
    have hA0 : A.coeff 0 = 0 := by
      rw [← eval_zero_eq_coeff_zeroGC, eval_shiftPolyBTGC,
        show (fun v ↦ (0 : Vertex 4 → K) v + U v) = U from funext fun v ↦ zero_add (U v), hAU]
    rw [hA0, map_zero]
  set L := homogPartBT a_ord A
  have hL_hom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
  have hL_MA (v : Vertex 4) : L.degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a_ord v _).trans ((degreeOf_shiftPolyBT_le U _ v).trans
      ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans
      ((degreeOf_shiftPolyBT_le U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))))
  refine false_of_unbounded_excess_F_n0c hCQ U ({lagW3 0} : Finset (Vertex 4))
    (by decide) (lagW3 1) (by decide) (by decide) fun n ↦ ?_
  induction n with
  | zero =>
    refine ⟨1, 0, 0, one_ne_zero, ?_, fun m hm ↦ by omega,
      fun v _ ↦ ⟨by simp, by simp⟩, fun m hm ↦ by omega⟩
    rw [homogPartBT_zero_eq_CG, coeff_zero_one, map_one]; exact one_ne_zero
  | succ n ih =>
    obtain ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, hRem_lt⟩ := ih
    set Rem := S_p * B - P_p * A
    by_cases hRem0 : Rem = 0
    · refine ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, fun m _ ↦ ?_⟩
      change homogPartBT m Rem = 0; rw [hRem0]
      ext s; rw [coeff_homogPartBT, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; split_ifs <;> rfl
    · by_cases hskip : homogPartBT (dS + n) Rem = 0
      · refine ⟨S_p, P_p, dS, hS_ne, hSd_ne, hS_lt, hSP_F, fun m hm ↦ ?_⟩
        by_cases hlt : m < dS + n
        · exact hRem_lt m hlt
        · have heq : m = dS + n := by omega
          subst heq; exact hskip
      · set k := dS + n
        have hk1 : 1 ≤ k := by
          by_contra hlt; have hk0 : k = 0 := by omega
          apply hskip; rw [hk0, homogPartBT_zero_eq_CG]
          have hR0 : Rem.coeff 0 = 0 := by
            have hU0 : (fun v ↦ (0 : Vertex 4 → K) v + U v) = U := funext fun v ↦ zero_add (U v)
            have hA0' : eval (0 : Vertex 4 → K) A = 0 := by
              rw [eval_shiftPolyBTGC, hU0, hAU]
            have hB0' : eval (0 : Vertex 4 → K) B = 0 := by
              rw [eval_shiftPolyBTGC, hU0, hBU]
            rw [← eval_zero_eq_coeff_zeroGC]
            change eval (0 : Vertex 4 → K) (S_p * B - P_p * A) = 0
            rw [map_sub, map_mul, map_mul, hA0', hB0', mul_zero, mul_zero, sub_self]
          rw [hR0, map_zero]
        set H := homogPartBT k Rem
        have hH_ne : H ≠ 0 := hskip
        have hH_hom : H.IsHomogeneous k := homogPartBT_isHomogeneous k _
        have hH_top : H.degreeOf top4V = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans ?_)
          refine (degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_)
          · refine (degreeOf_mul_le top4V _ _).trans ?_
            rw [(hSP_F top4V (by decide)).1, zero_add]
            exact (degreeOf_shiftPolyBT_le U _ top4V).trans_eq (degreeOf_killVarBT_self top4V Q)
          · refine (degreeOf_mul_le top4V _ _).trans ?_
            rw [(hSP_F top4V (by decide)).2, zero_add]
            exact (degreeOf_shiftPolyBT_le U _ top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
        have hH_MA_ne (v : Vertex 4) (hv : v ≠ lagW3 0) : H.degreeOf v ≤ 1 := by
          refine (degreeOf_homogPartBT_le k v _).trans ?_
          refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
          · refine (degreeOf_mul_le v _ _).trans ?_
            rw [(hSP_F v (by simpa)).1, zero_add]
            exact (degreeOf_shiftPolyBT_le U _ v).trans ((degreeOf_killVarBT_le top4V v Q).trans (hMA v))
          · refine (degreeOf_mul_le v _ _).trans ?_
            rw [(hSP_F v (by simpa)).2, zero_add]
            exact (degreeOf_shiftPolyBT_le U _ v).trans ((pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
        obtain ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH_eq, hL_eq, hrel, dG, dH', dL',
            hG_hom, hH'_hom, hL'_hom, hsumH, hsumL⟩ :=
          exists_coprime_homog_factorizationG hH_hom hL_hom hH_ne ha_ne
        have hG_top : G.degreeOf top4V = 0 := by
          have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hH'_top : H'.degreeOf top4V = 0 := by
          have := hH_top; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
        have hL'_top : L'.degreeOf top4V = 0 := by
          have := hL_top; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hL'_MA (v : Vertex 4) : L'.degreeOf v ≤ 1 := by
          have := hL_MA v; rw [hL_eq, MvPolynomial.degreeOf_mul_eq hG_ne hL'_ne] at this; omega
        have hH'_MA_ne (v : Vertex 4) (hv : v ≠ lagW3 0) : H'.degreeOf v ≤ 1 := by
          have := hH_MA_ne v hv; rw [hH_eq, MvPolynomial.degreeOf_mul_eq hG_ne hH'_ne] at this; omega
        have hpoly_ne (i : Fin 5) (hi : i ∈ S1234G) {P : MvPolynomial (Vertex 4) K}
            (hP_ne : P ≠ 0) (hP_top : P.degreeOf top4V = 0) : aeval (tauUpPoly Q b i) P ≠ 0 := by
          intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
          obtain ⟨η, hη⟩ := hSURJ i hi w
          have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_G] at hev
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
        have hW_poly (i j : Fin 5) (hi : i ∈ S1234G) (hj : j ∈ S1234G) :
            aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' =
            aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L' := by
          have hF_fix : ∀ v ∈ ({lagW3 0} : Finset (Vertex 4)),
              (Fin.insertNth i true v : Vertex 5) = Fin.insertNth j true v := by
            revert i hi j hj; decide
          have hcr_full : (aeval (tauUpPoly Q b i) G * aeval (tauUpPoly Q b j) G) *
              (aeval (tauUpPoly Q b i) H' * aeval (tauUpPoly Q b j) L' -
               aeval (tauUpPoly Q b j) H' * aeval (tauUpPoly Q b i) L') = 0 := by
            refine MvPolynomial.funext fun η ↦ ?_
            simp only [map_mul, map_sub, map_zero, eval_aeval_G]
            have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
              funext fun v ↦ eval_tauUpPoly Q b η m' v
            simp only [hτ]
            have h1 := (pair_and_dr_of_sing_polyCombo_F_n0c h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
              hαx hAx ({lagW3 0}) hF_fix hSP_F ha1 hk1 ha_lt hRem_lt η).1
            change eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
              eval (tauUp Q b η j) H * eval (tauUp Q b η i) L at h1
            rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1
            linear_combination h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hcr_full).resolve_left
            (mul_ne_zero (hpoly_ne i hi hG_ne hG_top) (hpoly_ne j hj hG_ne hG_top)))
        have hpair_ev (i : Fin 5) (hi : i ∈ S1234G) (j : Fin 5) (hj : j ∈ S1234G) (η : Vertex 5 → K) :
            eval (tauUp Q b η i) H' * eval (tauUp Q b η j) L' =
              eval (tauUp Q b η j) H' * eval (tauUp Q b η i) L' := by
          have hev := congrArg (MvPolynomial.eval η) (hW_poly i j hi hj)
          simp only [map_mul, eval_aeval_G] at hev
          have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly Q b m' v)) = tauUp Q b η m' :=
            funext fun v ↦ eval_tauUpPoly Q b η m' v
          simpa only [hτ] using hev
        have htrans : ∀ {e : Vertex 4 → K}, e ∈ kerImgClosure S1234G Q b →
            ∀ w : Vertex 4 → K, eval (w + e) H' = eval w H' ∧ eval (w + e) L' = eval w L' :=
          transInv_of_kerImgClosure_n0c hSURJ hH'_top hL'_top hH'_ne hL'_ne
          hH'_hom hrel hpair_ev
        have hdeg0_of_mem (v : Vertex 4)
            (hmem : (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosure S1234G Q b) :
            H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
          have hkill (P : MvPolynomial (Vertex 4) K)
              (hPtr : ∀ w, eval (w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K)) P = eval w P) :
              P.degreeOf v = 0 := by
            have hk : killVarBT v P = P := MvPolynomial.funext fun w ↦ by
              rw [eval_killVarBT]
              have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
                funext u; by_cases hu : u = v
                · subst hu; simp [update_self]
                · simp [hu]
              rw [← hupd]; exact hPtr w
            rw [← hk]; exact degreeOf_killVarBT_self v P
          exact ⟨hkill H' fun w ↦ (htrans (Submodule.smul_mem _ (-w v) hmem) w).1,
                 hkill L' fun w ↦ (htrans (Submodule.smul_mem _ (-w v) hmem) w).2⟩
        have hHL_w3 (v : Vertex 4) (h0 : v ≠ lagW3 0) (h1 : v ≠ lagW3 1) (h2 : v ≠ lagW3 2) (h3 : v ≠ lagW3 3) :
            H'.degreeOf v = 0 ∧ L'.degreeOf v = 0 := by
          by_cases hvt : v = top4V
          · exact ⟨hvt ▸ hH'_top, hvt ▸ hL'_top⟩
          · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hvt
            have hr11 : r.1 < 11 := by
              by_contra hge
              have hr_cases : r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 := by fin_cases r <;> omega
              rcases hr_cases with rfl | rfl | rfl | rfl
              · exact h0 (v4Low_lagW3 0)
              · exact h1 (v4Low_lagW3 1)
              · exact h2 (v4Low_lagW3 2)
              · exact h3 (v4Low_lagW3 3)
            exact hdeg0_of_mem (v4Low r) (hlow ⟨r.1, hr11⟩)
        -- Extract proportional scalar factors `c_i ≠ 0` across `i ∈ {1, 3, 4}` relative to `2`!
        have hfac_i (i : Fin 5) (hi : i ∈ S1234G) :
            ∃ ci : K, aeval (tauUpPoly Q b i) H' = C ci * aeval (tauUpPoly Q b 2) H' ∧
              aeval (tauUpPoly Q b i) L' = C ci * aeval (tauUpPoly Q b 2) L' := by
          exact fac_iGC hH'_ne hH'_top hL'_top hH'_hom hL'_hom hrel
            (fun i' hi' w ↦ hSURJ i' ((mem_S1234G_iffC i').mpr (Or.inr hi')) w)
            (fun i' j' hi' hj' ↦ hW_poly i' j' ((mem_S1234G_iffC i').mpr hi') ((mem_S1234G_iffC j').mpr hj'))
            (hpoly_ne 2 (by decide) hL'_ne hL'_top) i ((mem_S1234G_iffC i).mp hi)
        choose c1 hc1H hc1L using hfac_i 1 (by decide)
        choose c3 hc3H hc3L using hfac_i 3 (by decide)
        choose c4 hc4H hc4L using hfac_i 4 (by decide)
        have hc1_ne : c1 ≠ 0 := fun h0 ↦ hpoly_ne 1 (by decide) hL'_ne hL'_top (by rw [hc1L, h0, map_zero, zero_mul])
        have hc3_ne : c3 ≠ 0 := fun h0 ↦ hpoly_ne 3 (by decide) hL'_ne hL'_top (by rw [hc3L, h0, map_zero, zero_mul])
        have hc4_ne : c4 ≠ 0 := fun h0 ↦ hpoly_ne 4 (by decide) hL'_ne hL'_top (by rw [hc4L, h0, map_zero, zero_mul])
        have hH'_l0 := semiInv_w3_only_1234_n0c hg0 hg1 hg2 hg3 hW123
          (fun v h0 h1 h2 h3 ↦ (hHL_w3 v h0 h1 h2 h3).1)
          (hH'_MA_ne (lagW3 1) (by decide)) (hH'_MA_ne (lagW3 2) (by decide))
          (hH'_MA_ne (lagW3 3) (by decide)) hc1_ne hc3_ne hc4_ne hc1H hc3H hc4H
        have hL'_l0 := semiInv_w3_only_1234_n0c hg0 hg1 hg2 hg3 hW123
          (fun v h0 h1 h2 h3 ↦ (hHL_w3 v h0 h1 h2 h3).2)
          (hL'_MA (lagW3 1)) (hL'_MA (lagW3 2)) (hL'_MA (lagW3 3))
          hc1_ne hc3_ne hc4_ne hc1L hc3L hc4L
        -- Advance excess order `n → n + 1`!
        let S_new := L' * S_p
        let P_new := L' * P_p + H'
        have hL'_part := homogPartBT_eq_self_of_isHomogeneousGC hL'_hom
        have hH'_part := homogPartBT_eq_self_of_isHomogeneousGC hH'_hom
        have hS_new_lt : ∀ m < dL' + dS, homogPartBT m S_new = 0 := fun m hm ↦
          homogPartBT_mul_lt_zeroG (fun j hj ↦ hL'_part.2 j (by omega)) hS_lt hm
        have hS_new_d : homogPartBT (dL' + dS) S_new = L' * homogPartBT dS S_p := by
          rw [homogPartBT_mul_minG (fun j hj ↦ hL'_part.2 j (by omega)) hS_lt, hL'_part.1]
        have hS_new_d_ne : homogPartBT (dL' + dS) S_new ≠ 0 := by
          rw [hS_new_d]; exact mul_ne_zero hL'_ne hSd_ne
        have hSP_new_F (v : Vertex 4) (hv : v ∉ ({lagW3 0} : Finset (Vertex 4))) :
            S_new.degreeOf v = 0 ∧ P_new.degreeOf v = 0 := by
          have hv' : v ≠ lagW3 0 := by simpa using hv
          constructor
          · exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [hL'_l0 v hv', (hSP_F v hv).1]))
          · refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le ?_ (le_of_eq (hH'_l0 v hv'))))
            exact (degreeOf_mul_le v _ _).trans (by rw [hL'_l0 v hv', (hSP_F v hv).2])
        refine ⟨S_new, P_new, dL' + dS, mul_ne_zero hL'_ne hS_ne, hS_new_d_ne, hS_new_lt, hSP_new_F, fun m hm ↦ ?_⟩
        have hRem_new : S_new * B - P_new * A = L' * Rem - H' * A := by dsimp only [S_new, P_new, Rem]; ring
        rw [hRem_new, homogPartBT_subGC]
        have hdeg_eq : dL' + k = dH' + a_ord := by omega
        by_cases hlt : m < dL' + k
        · rw [homogPartBT_mul_lt_zeroG (k₁ := dL') (k₂ := k) (fun j hj ↦ hL'_part.2 j (by omega)) hRem_lt hlt,
            homogPartBT_mul_lt_zeroG (k₁ := dH') (k₂ := a_ord) (fun j hj ↦ hH'_part.2 j (by omega)) ha_lt
              (by omega), sub_self]
        · have heq : m = dL' + k := by omega
          subst heq
          rw [homogPartBT_mul_minG (fun j hj ↦ hL'_part.2 j (by omega)) hRem_lt,
            hdeg_eq, homogPartBT_mul_minG (fun j hj ↦ hH'_part.2 j (by omega)) ha_lt,
            hL'_part.1, hH'_part.1]
          change L' * H - H' * L = 0
          rw [hH_eq, hL_eq]; ring

set_option maxHeartbeats 1200000 in
/-- **Complete Branch 2B Closure (`g 1 + g 2 = 0 ∧ g 2 + g 3 = 0`, `c ≠ 0`):**
exhaustively closes:
- Subcase 2B-1 (`c 1 = 0 ∧ c 3 = 0 ∧ c 2 ≠ 0`): 14D Explosion or `W₃`-only excess-order closure;
- Subcase 2B-3 (`(c 1 ≠ 0 ∨ c 3 ≠ 0) ∧ (c 1 + c 2 ≠ 0 ∨ c 2 + c 3 ≠ 0)`): pure `(c, g)` 14D Explosion;
- Subcase 2B-2 (`c 1 = -c 2 = c 3 ≠ 0`): 14D Explosion or direct dispatch to Branch 2A! -/
private theorem false_of_branch2B_of_singG [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    (hDr_ne : homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) ≠ 0)
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (hg0 : g 0 = 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hc : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0)
    (hg12 : g 1 + g 2 = 0) (hg23 : g 2 + g 3 = 0) :
    False := by
  have hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 hW123
  have hα' : eval ![x 1, x 2, x 3] (allDegAlpha Q) ≠ 0 := by
    exact hαx
  have hN' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by
    have e : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by funext i; fin_cases i <;> rfl
    rwa [e]
  have hg2_eq : g 2 = -g 1 := eq_neg_of_add_eq_zero_right hg12
  have hg3_eq : g 3 = g 1 := by linear_combination hg23 - hg12
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set E := kerImgClosure S1234G Q b
  have h1S : (1 : Fin 5) ∈ S1234G := by decide
  have h2S : (2 : Fin 5) ∈ S1234G := by decide
  have h3S : (3 : Fin 5) ∈ S1234G := by decide
  have h4S : (4 : Fin 5) ∈ S1234G := by decide
  have he5 : (Pi.single (v4Low 5) (1 : K) : Vertex 4 → K) ∈ E :=
    single_mem_of_scaleG one_ne_zero (ker_lift_mem_of_specG hG h2S h1S [25] [1] rfl
      [(11, [(some 11, 0)])] [(5, [(none, 0)]), (11, [(some 11, 0)]), (12, [(some 11, 0)])]
      (by decide) (by decide)
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg0])
      (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0]))
  by_cases hc13 : c 1 = 0 ∧ c 3 = 0
  · -- **Subcase 2B-1 (`c 1 = 0 ∧ c 3 = 0 ∧ c 2 ≠ 0`):**
    obtain ⟨hc1, hc3⟩ := hc13
    have hc2 : c 2 ≠ 0 := by rcases hc with h1 | h2 | h3; exact absurd hc1 h1; exact h2; exact absurd hc3 h3
    have he0 : (Pi.single (v4Low 0) (1 : K) : Vertex 4 → K) ∈ E :=
      single_mem_of_scaleG one_ne_zero (ker_lift_mem_of_specG hG h4S h1S [5] [1] rfl
        [(11, [(some 4, 0)]), (12, [(some 4, 0)]), (13, [(some 4, 0)])]
        [(0, [(none, 0)]), (11, [(some 4, 0)]), (12, [(some 4, 0)]),
         (13, [(some 4, 0)]), (14, [(some 4, 0)])] (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hc3])
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hc3]))
    have he10 : (Pi.single (v4Low 10) (1 : K) : Vertex 4 → K) ∈ E :=
      single_mem_of_scaleG (neg_ne_zero.mpr hc2) (ker_lift_mem_of_specG hG h1S h3S [3, 16] [g 1, -c 2] rfl
        [(11, [(some 2, 0)]), (12, [(some 2, 0)]), (14, [(some 3, 0), (some 14, 1)])]
        [(10, [(none, 1)]), (11, [(some 2, 0)]), (13, [(some 3, 0), (some 14, 1)]),
         (14, [(some 3, 0), (some 14, 1)])] (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hc1, hg3_eq] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hc1, hg3_eq] <;> ring))
    have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E :=
      single_mem_of_scaleG (neg_ne_zero.mpr hc2)
        (ker_lift_mem_of_specG hG h3S h1S [3, 20, 19] [g 1, -c 2, -c 2] rfl
          [(11, [(some 2, 0)]), (13, [(some 3, 0), (some 12, 1)]), (14, [(some 3, 0), (some 12, 2)])]
          [(9, [(none, 2)]), (11, [(some 2, 0)]),
           (12, [(some 2, 0), (some 13, 1), (some 14, 2)]),
           (14, [(some 3, 0), (some 12, 2)])] (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hc1] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hc1, hg2_eq, hg3_eq] <;> ring))
    have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E := by
      have hv := ker_lift_mem_of_specG hG h2S h1S [3, 20, 19] [g 1, -c 2, -c 2] rfl
        [(11, [(some 2, 0)]), (13, [(some 3, 0), (some 12, 1)]), (14, [(some 3, 0), (some 12, 2)])]
        [(0, [(none, 0)]), (8, [(none, 1)]), (9, [(none, 2)]), (11, [(some 2, 0)]),
         (12, [(some 2, 0), (some 13, 1), (some 14, 2)]),
         (13, [(some 3, 0), (some 12, 1)]), (14, [(some 3, 0), (some 12, 2)])] (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hc1] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hc1, hg2_eq, hg3_eq] <;> ring)
        (vi := sparseVec [(0, g 1), (8, -c 2), (9, -c 2)])
      have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(0, g 1), (9, -c 2)] (by simp [he0, he9]))
      refine single_mem_of_scaleG (neg_ne_zero.mpr hc2) ?_
      have heq : embedV4 (sparseVec [(8, -c 2)]) =
          embedV4 (sparseVec [(0, g 1), (8, -c 2), (9, -c 2)]) -
            embedV4 (sparseVec [(0, g 1), (9, -c 2)]) := by
        rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
      rwa [heq]
    have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E := by
      have hv := ker_lift_mem_of_specG hG h4S h2S [4, 24, 21] [g 1, -c 2, -c 2] rfl
        [(11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]), (14, [(some 4, 0)])]
        [(6, [(none, 1)]), (8, [(none, 2)]), (11, [(some 3, 0), (some 12, 1)]),
         (12, [(some 3, 0), (some 12, 2)]), (13, [(some 3, 0), (some 11, 1), (some 12, 2)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hc3] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0] <;> ring)
        (vi := sparseVec [(6, -c 2), (8, -c 2)])
      have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(8, -c 2)] (by simp [he8]))
      refine single_mem_of_scaleG (neg_ne_zero.mpr hc2) ?_
      have heq : embedV4 (sparseVec [(6, -c 2)]) =
          embedV4 (sparseVec [(6, -c 2), (8, -c 2)]) - embedV4 (sparseVec [(8, -c 2)]) := by
        rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
      rwa [heq]
    have he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E := by
      have hv := ker_lift_mem_of_specG hG h1S h4S [4, 22, 19, 17] [g 1, -c 2, -c 2, -c 2] rfl
        [(11, [(some 3, 0), (some 14, 1)]), (12, [(some 3, 0), (some 14, 2)]), (13, [(some 3, 0), (some 14, 3)])]
        [(7, [(none, 1)]), (9, [(none, 3)]), (11, [(some 3, 0), (some 14, 1)]),
         (12, [(some 3, 0), (some 14, 3)]), (14, [(some 4, 0), (some 11, 1), (some 12, 2), (some 13, 3)])]
        (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg3_eq] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hc3, hg0, hg2_eq, hg3_eq] <;> ring)
        (vi := sparseVec [(7, -c 2), (9, -c 2)])
      have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(9, -c 2)] (by simp [he9]))
      refine single_mem_of_scaleG (neg_ne_zero.mpr hc2) ?_
      have heq : embedV4 (sparseVec [(7, -c 2)]) =
          embedV4 (sparseVec [(7, -c 2), (9, -c 2)]) - embedV4 (sparseVec [(9, -c 2)]) := by
        rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
      rwa [heq]
    by_cases ha3 : a 3 ≠ 0
    · have hv := ker_lift_mem_of_specG hG h2S h1S [9, 21, 20] [g 1, -a 3, -a 3] rfl
        [(12, [(some 8, 0), (some 12, 1)]), (13, [(some 8, 0), (some 12, 2)])]
        [(8, [(none, 2)]), (12, [(some 8, 0), (some 12, 1), (some 13, 2)]),
         (13, [(some 8, 0), (some 12, 2)])] (by decide) (by decide)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
        (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg2_eq] <;> ring)
        (vi := sparseVec [(8, -a 3), (12, a 3 * g 1)])
      have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(8, -a 3)] (by simp [he8]))
      refine false_of_e12_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
        (single_mem_of_scaleG (mul_ne_zero ha3 hg1) ?_)
      have heq : embedV4 (sparseVec [(12, a 3 * g 1)]) =
          embedV4 (sparseVec [(8, -a 3), (12, a 3 * g 1)]) - embedV4 (sparseVec [(8, -a 3)]) := by
        rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
      rwa [heq]
    · push Not at ha3
      by_cases ha5 : a 5 ≠ 0
      · have hv := ker_lift_mem_of_specG hG h3S h1S [7, 20, 19] [g 1, -a 4, -a 4] rfl
          [(13, [(some 9, 0), (some 12, 1)]), (14, [(some 9, 0), (some 12, 2)])]
          [(9, [(none, 2)]), (12, [(some 10, 0), (some 13, 1), (some 14, 2)]),
           (14, [(some 9, 0), (some 12, 2)])] (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg2_eq, hg3_eq] <;> ring)
          (vi := sparseVec [(9, -a 4), (12, a 5 * g 1)])
        have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(9, -a 4)] (by simp [he9]))
        refine false_of_e12_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
          (single_mem_of_scaleG (mul_ne_zero ha5 hg1) ?_)
        have heq : embedV4 (sparseVec [(12, a 5 * g 1)]) =
            embedV4 (sparseVec [(9, -a 4), (12, a 5 * g 1)]) - embedV4 (sparseVec [(9, -a 4)]) := by
          rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
        rwa [heq]
      · push Not at ha5
        by_cases ha01 : a 0 + a 1 ≠ 0
        · have hv := ker_lift_mem_of_specG hG h1S h3S [14, 23, 20] [g 1, a 1, a 1] rfl
            [(11, [(some 6, 0), (some 13, 1)]), (12, [(some 6, 0), (some 13, 2)])]
            [(6, [(none, 1)]), (11, [(some 6, 0), (some 13, 1)]),
             (13, [(some 5, 0), (some 11, 1), (some 12, 2)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq] <;> ring)
            (vi := sparseVec [(6, a 1), (13, g 1 * (a 0 + a 1))])
          have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(6, a 1)] (by simp [he6]))
          refine false_of_e13_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
            (single_mem_of_scaleG (mul_ne_zero hg1 ha01) ?_)
          have heq : embedV4 (sparseVec [(13, g 1 * (a 0 + a 1))]) =
              embedV4 (sparseVec [(6, a 1), (13, g 1 * (a 0 + a 1))]) - embedV4 (sparseVec [(6, a 1)]) := by
            rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
          rwa [heq]
        · push Not at ha01
          by_cases ha02 : a 0 ≠ a 2
          · have hv := ker_lift_mem_of_specG hG h1S h4S [13, 22, 19] [g 1, -a 2, -a 2] rfl
              [(11, [(some 7, 0), (some 14, 1)]), (12, [(some 7, 0), (some 14, 2)])]
              [(7, [(none, 1)]), (11, [(some 7, 0), (some 14, 1)]),
               (14, [(some 5, 0), (some 11, 1), (some 12, 2)])] (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg3_eq] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg3_eq] <;> ring)
              (vi := sparseVec [(7, -a 2), (14, g 1 * (a 0 - a 2))])
            have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(7, -a 2)] (by simp [he7]))
            refine false_of_e14_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
              (single_mem_of_scaleG (mul_ne_zero hg1 (sub_ne_zero.mpr ha02)) ?_)
            have heq : embedV4 (sparseVec [(14, g 1 * (a 0 - a 2))]) =
                embedV4 (sparseVec [(7, -a 2), (14, g 1 * (a 0 - a 2))]) - embedV4 (sparseVec [(7, -a 2)]) := by
              rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
            rwa [heq]
          · push Not at ha02
            -- `a 3 = a 5 = 0`, `a 1 = -a 0`, `a 2 = a 0` ⇒ ALL 11 `e_0..e_10 ∈ E` (`W₃`-only)!
            have ha12 : a 1 + a 2 = 0 := by linear_combination ha01 - ha02
            have he1 : (Pi.single (v4Low 1) (1 : K) : Vertex 4 → K) ∈ E :=
              single_mem_of_scaleG hg1 (ker_lift_mem_of_specG hG h1S h2S [6, 18, 17] [g 1, a 5, a 5] rfl
                [(13, [(some 10, 0), (some 13, 1)]), (14, [(some 10, 0), (some 13, 2)])]
                [(1, [(none, 0)]), (8, [(none, 1)]), (9, [(none, 2)]),
                 (12, [(some 10, 0), (some 13, 1), (some 14, 2)]),
                 (13, [(some 10, 0), (some 13, 1)]), (14, [(some 10, 0), (some 13, 2)])]
                (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, ha5])
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, ha5]))
            have he2 : (Pi.single (v4Low 2) (1 : K) : Vertex 4 → K) ∈ E := by
              have hv := ker_lift_mem_of_specG hG h1S h3S [10, 23, 16] [g 1, a 5, -a 2] rfl
                [(11, [(some 10, 0), (some 13, 1)]), (14, [(some 7, 0), (some 14, 2)])]
                [(2, [(none, 0)]), (6, [(none, 1)]), (10, [(none, 2)]), (11, [(some 10, 0), (some 13, 1)]),
                 (13, [(some 7, 0), (some 11, 1), (some 14, 2)]), (14, [(some 7, 0), (some 14, 2)])]
                (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, ha5, hg3_eq] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, ha5, hg0, hg3_eq] <;> ring)
                (vi := sparseVec [(2, g 1), (10, -a 2)])
              have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(10, -a 2)] (by simp [he10]))
              refine single_mem_of_scaleG hg1 ?_
              have heq : embedV4 (sparseVec [(2, g 1)]) =
                  embedV4 (sparseVec [(2, g 1), (10, -a 2)]) - embedV4 (sparseVec [(10, -a 2)]) := by
                rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
              rwa [heq]
            have he3 : (Pi.single (v4Low 3) (1 : K) : Vertex 4 → K) ∈ E := by
              have hv := ker_lift_mem_of_specG hG h1S h2S [11, 24, 17] [g 1, -a 4, a 1] rfl
                [(11, [(some 9, 0), (some 12, 1)]), (14, [(some 6, 0), (some 13, 2)])]
                [(3, [(none, 0)]), (5, [(none, 1)]), (9, [(none, 2)]), (11, [(some 9, 0), (some 12, 1)]),
                 (12, [(some 7, 0), (some 11, 1), (some 14, 2)]), (14, [(some 6, 0), (some 13, 2)])]
                (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;>
                  first | ring | linear_combination g 1 * ha12)
                (vi := sparseVec [(3, g 1), (5, -a 4), (9, a 1)])
              have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(5, -a 4), (9, a 1)] (by simp [he5, he9]))
              refine single_mem_of_scaleG hg1 ?_
              have heq : embedV4 (sparseVec [(3, g 1)]) =
                  embedV4 (sparseVec [(3, g 1), (5, -a 4), (9, a 1)]) -
                    embedV4 (sparseVec [(5, -a 4), (9, a 1)]) := by
                rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
              rwa [heq]
            have he4 : (Pi.single (v4Low 4) (1 : K) : Vertex 4 → K) ∈ E := by
              have hv := ker_lift_mem_of_specG hG h1S h2S [12, 24, 18] [g 1, -a 3, a 1] rfl
                [(11, [(some 8, 0), (some 12, 1)]), (13, [(some 6, 0), (some 13, 2)])]
                [(4, [(none, 0)]), (5, [(none, 1)]), (8, [(none, 2)]), (11, [(some 8, 0), (some 12, 1)]),
                 (12, [(some 6, 0), (some 11, 1), (some 13, 2)]), (13, [(some 6, 0), (some 13, 2)])]
                (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, ha3, hg2_eq] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, ha3, hg0, hg2_eq] <;> ring)
                (vi := sparseVec [(4, g 1), (8, a 1)])
              have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(8, a 1)] (by simp [he8]))
              refine single_mem_of_scaleG hg1 ?_
              have heq : embedV4 (sparseVec [(4, g 1)]) =
                  embedV4 (sparseVec [(4, g 1), (8, a 1)]) - embedV4 (sparseVec [(8, a 1)]) := by
                rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
              rwa [heq]
            refine false_of_w3_only_S1234G h hαx hAx hg0 hg1 hg2 hg3 hW123
              (surj_S1234_of_c123_ne_zero hG hg1 hg2 hg3 hc) fun r ↦ ?_
            fin_cases r <;> first
              | exact he0 | exact he1 | exact he2 | exact he3 | exact he4 | exact he5
              | exact he6 | exact he7 | exact he8 | exact he9 | exact he10
  · -- **Subcases 2B-2 & 2B-3 (`c 1 ≠ 0 ∨ c 3 ≠ 0`):**
    have hc13_ne : c 1 ≠ 0 ∨ c 3 ≠ 0 := by tauto
    by_cases hc23 : c 2 + c 3 ≠ 0
    · rcases hc13_ne with hc1 | hc3
      · -- `c 1 ≠ 0 ∧ c 2 + c 3 ≠ 0` ⇒ 2 kernel lifts (`col3 3->4`, `col4 4->1`) ⇒ `e_14 ∈ E`!
        have hv3 := ker_lift_mem_of_specG hG h4S h3S [3, 23, 20, 16] [g 1, c 1, c 1, -c 2] rfl
          [(11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 14, 3)])]
          [(7, [(none, 1)]), (9, [(none, 2)]), (11, [(some 2, 0), (some 13, 1)]),
           (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq, hg3_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
          (vi := sparseVec [(7, c 1), (9, c 1), (14, c 1 * g 1)])
        have hv4 := ker_lift_mem_of_specG hG h1S h4S [4, 22, 19, 17] [g 1, -c 2, -c 2, -c 2] rfl
          [(11, [(some 3, 0), (some 14, 1)]), (12, [(some 3, 0), (some 14, 2)]), (13, [(some 3, 0), (some 14, 3)])]
          [(7, [(none, 1)]), (9, [(none, 3)]), (11, [(some 3, 0), (some 14, 1)]),
           (12, [(some 3, 0), (some 14, 3)]), (14, [(some 4, 0), (some 11, 1), (some 12, 2), (some 13, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg3_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
          (vi := sparseVec [(7, -c 2), (9, -c 2), (14, c 3 * g 1)])
        have hcomb := E.add_mem (E.smul_mem (c 2) hv3) (E.smul_mem (c 1) hv4)
        refine false_of_e14_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
          (single_mem_of_scaleG (mul_ne_zero (mul_ne_zero hc1 hc23) hg1) ?_)
        have heq : embedV4 (sparseVec [(14, c 1 * (c 2 + c 3) * g 1)]) =
            c 2 • embedV4 (sparseVec [(7, c 1), (9, c 1), (14, c 1 * g 1)]) +
              c 1 • embedV4 (sparseVec [(7, -c 2), (9, -c 2), (14, c 3 * g 1)]) := by
          rw [← embedV4_smul, ← embedV4_smul, ← embedV4_add]
          congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
        rwa [heq]
      · -- `c 3 ≠ 0 ∧ c 2 + c 3 ≠ 0` ⇒ 2 kernel lifts (`col4 2->4`, `col5 3->1`) ⇒ `e_13 ∈ E`!
        have hv4 := ker_lift_mem_of_specG hG h4S h2S [4, 24, 21, 17] [g 1, -c 2, -c 2, c 3] rfl
          [(11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]), (14, [(some 4, 0), (some 13, 3)])]
          [(6, [(none, 1)]), (8, [(none, 2)]), (11, [(some 3, 0), (some 12, 1)]),
           (12, [(some 3, 0), (some 12, 2)]), (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg3_eq] <;> ring)
          (vi := sparseVec [(6, -c 2), (8, -c 2), (13, c 3 * g 1)])
        have hv5 := ker_lift_mem_of_specG hG h1S h3S [5, 23, 20, 18] [g 1, c 3, c 3, c 3] rfl
          [(11, [(some 4, 0), (some 13, 1)]), (12, [(some 4, 0), (some 13, 2)]), (13, [(some 4, 0), (some 13, 3)])]
          [(6, [(none, 1)]), (8, [(none, 3)]), (11, [(some 4, 0), (some 13, 1)]),
           (12, [(some 4, 0), (some 13, 3)]), (13, [(some 4, 0), (some 11, 1), (some 12, 2), (some 13, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq] <;> ring)
          (vi := sparseVec [(6, c 3), (8, c 3), (13, c 3 * g 1)])
        have hcomb := E.add_mem (E.smul_mem (c 3) hv4) (E.smul_mem (c 2) hv5)
        refine false_of_e13_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
          (single_mem_of_scaleG (mul_ne_zero (mul_ne_zero hc3 hc23) hg1) ?_)
        have heq : embedV4 (sparseVec [(13, c 3 * (c 2 + c 3) * g 1)]) =
            c 3 • embedV4 (sparseVec [(6, -c 2), (8, -c 2), (13, c 3 * g 1)]) +
              c 2 • embedV4 (sparseVec [(6, c 3), (8, c 3), (13, c 3 * g 1)]) := by
          rw [← embedV4_smul, ← embedV4_smul, ← embedV4_add]
          congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
        rwa [heq]
    · -- `c 2 + c 3 = 0` (`c 3 = -c 2`)
      push Not at hc23
      have hc3_eq : c 3 = -c 2 := eq_neg_of_add_eq_zero_right hc23
      by_cases hc2 : c 2 = 0
      · -- `c 2 = 0, c 3 = 0, c 1 ≠ 0`!
        have hc3 : c 3 = 0 := by rw [hc3_eq, hc2, neg_zero]
        have hc1 : c 1 ≠ 0 := by rcases hc13_ne with h1 | h3; exact h1; exact absurd hc3 h3
        have he0 : (Pi.single (v4Low 0) (1 : K) : Vertex 4 → K) ∈ E :=
          single_mem_of_scaleG one_ne_zero (ker_lift_mem_of_specG hG h4S h1S [5] [1] rfl
            [(11, [(some 4, 0)]), (12, [(some 4, 0)]), (13, [(some 4, 0)])]
            [(0, [(none, 0)]), (11, [(some 4, 0)]), (12, [(some 4, 0)]),
             (13, [(some 4, 0)]), (14, [(some 4, 0)])] (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hc3])
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hc3]))
        have hv3_32 := ker_lift_mem_of_specG hG h2S h3S [3, 23, 20, 16] [g 1, c 1, c 1, -c 2] rfl
          [(11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 14, 3)])]
          [(0, [(none, 0)]), (6, [(none, 1)]), (8, [(none, 2)]), (10, [(none, 3)]),
           (11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]),
           (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]), (14, [(some 3, 0), (some 14, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq, hg3_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
          (vi := sparseVec [(0, g 1), (6, c 1), (8, c 1), (10, -c 2), (13, c 1 * g 1)])
        have hv3_31 := ker_lift_mem_of_specG hG h1S h3S [3, 23, 20, 16] [g 1, c 1, c 1, -c 2] rfl
          [(11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 14, 3)])]
          [(6, [(none, 1)]), (10, [(none, 3)]), (11, [(some 2, 0), (some 13, 1)]),
           (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]), (14, [(some 3, 0), (some 14, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq, hg3_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
          (vi := sparseVec [(6, c 1), (10, -c 2), (13, c 1 * g 1)])
        have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E := by
          have hsub := E.sub_mem (E.sub_mem hv3_32 hv3_31)
            (embedV4_sparse_mem_of_singlesG [(0, g 1)] (by simp [he0]))
          refine single_mem_of_scaleG hc1 ?_
          have heq : embedV4 (sparseVec [(8, c 1)]) =
              (embedV4 (sparseVec [(0, g 1), (6, c 1), (8, c 1), (10, -c 2), (13, c 1 * g 1)]) -
                embedV4 (sparseVec [(6, c 1), (10, -c 2), (13, c 1 * g 1)])) -
                embedV4 (sparseVec [(0, g 1)]) := by
            rw [← embedV4_subG, ← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
          rwa [heq]
        have hv3_42 := ker_lift_mem_of_specG hG h2S h4S [3, 22, 19, 16] [g 1, -c 1, -c 1, -c 2] rfl
          [(11, [(some 2, 0), (some 14, 1)]), (12, [(some 2, 0), (some 14, 2)]), (14, [(some 3, 0), (some 14, 3)])]
          [(0, [(none, 0)]), (7, [(none, 1)]), (9, [(none, 2)]), (10, [(none, 3)]),
           (11, [(some 2, 0), (some 14, 1)]), (12, [(some 2, 0), (some 14, 2)]),
           (13, [(some 3, 0), (some 14, 3)]), (14, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg3_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg3_eq] <;> ring)
          (vi := sparseVec [(0, g 1), (7, -c 1), (9, -c 1), (10, -c 2), (14, -(c 1 * g 1))])
        have hv3_41 := ker_lift_mem_of_specG hG h1S h4S [3, 22, 19, 16] [g 1, -c 1, -c 1, -c 2] rfl
          [(11, [(some 2, 0), (some 14, 1)]), (12, [(some 2, 0), (some 14, 2)]), (14, [(some 3, 0), (some 14, 3)])]
          [(7, [(none, 1)]), (10, [(none, 3)]), (11, [(some 2, 0), (some 14, 1)]),
           (13, [(some 3, 0), (some 14, 3)]), (14, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg3_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg3_eq] <;> ring)
          (vi := sparseVec [(7, -c 1), (10, -c 2), (14, -(c 1 * g 1))])
        have he9 : (Pi.single (v4Low 9) (1 : K) : Vertex 4 → K) ∈ E := by
          have hsub := E.sub_mem (E.sub_mem hv3_42 hv3_41)
            (embedV4_sparse_mem_of_singlesG [(0, g 1)] (by simp [he0]))
          refine single_mem_of_scaleG (neg_ne_zero.mpr hc1) ?_
          have heq : embedV4 (sparseVec [(9, -c 1)]) =
              (embedV4 (sparseVec [(0, g 1), (7, -c 1), (9, -c 1), (10, -c 2), (14, -(c 1 * g 1))]) -
                embedV4 (sparseVec [(7, -c 1), (10, -c 2), (14, -(c 1 * g 1))])) -
                embedV4 (sparseVec [(0, g 1)]) := by
            rw [← embedV4_subG, ← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
          rwa [heq]
        have hv2 := ker_lift_mem_of_specG hG h1S h2S [2, 24, 18, 17] [g 1, -c 0, c 1, c 1] rfl
          [(11, [(some 1, 0), (some 12, 1)]), (13, [(some 2, 0), (some 13, 2)]), (14, [(some 2, 0), (some 13, 3)])]
          [(0, [(none, 0)]), (5, [(none, 1)]), (8, [(none, 2)]), (9, [(none, 3)]),
           (11, [(some 1, 0), (some 12, 1)]), (12, [(some 2, 0), (some 11, 1), (some 13, 2), (some 14, 3)]),
           (13, [(some 2, 0), (some 13, 2)]), (14, [(some 2, 0), (some 13, 3)])] (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
          (vi := sparseVec [(0, g 1), (5, -c 0), (8, c 1), (9, c 1), (12, c 1 * g 1)])
        have hsub := E.sub_mem hv2 (embedV4_sparse_mem_of_singlesG
          [(0, g 1), (5, -c 0), (8, c 1), (9, c 1)] (by simp [he0, he5, he8, he9]))
        refine false_of_e12_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
          (single_mem_of_scaleG (mul_ne_zero hc1 hg1) ?_)
        have heq : embedV4 (sparseVec [(12, c 1 * g 1)]) =
            embedV4 (sparseVec [(0, g 1), (5, -c 0), (8, c 1), (9, c 1), (12, c 1 * g 1)]) -
              embedV4 (sparseVec [(0, g 1), (5, -c 0), (8, c 1), (9, c 1)]) := by
          rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
        rwa [heq]
      · -- `c 3 = -c 2 ≠ 0`!
        have hc3 : c 3 ≠ 0 := by rw [hc3_eq]; exact neg_ne_zero.mpr hc2
        have hv9_raw := ker_lift_mem_of_specG hG h1S h2S [4, 24, 21, 17] [g 1, -c 2, -c 2, c 3] rfl
          [(11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]), (14, [(some 4, 0), (some 13, 3)])]
          [(5, [(none, 1)]), (9, [(none, 3)]), (11, [(some 3, 0), (some 12, 1)]),
           (12, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]), (14, [(some 4, 0), (some 13, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
          (vi := sparseVec [(5, -c 2), (9, c 3), (12, c 3 * g 1)])
        have hw9 : embedV4 (sparseVec [(9, (1 : K)), (12, g 1)]) ∈ E := by
          have h1 := E.add_mem hv9_raw (embedV4_sparse_mem_of_singlesG [(5, c 2)] (by simp [he5]))
          have hsc := E.smul_mem (c 3)⁻¹ h1
          have heq : (c 3)⁻¹ • (embedV4 (sparseVec [(5, -c 2), (9, c 3), (12, c 3 * g 1)]) +
              embedV4 (sparseVec [(5, c 2)])) = embedV4 (sparseVec [(9, (1 : K)), (12, g 1)]) := by
            rw [← embedV4_add, ← embedV4_smul]; congr 1; funext r
            fin_cases r <;> simp [sparseVec] <;> first | ring1 | field_simp
          rwa [← heq]
        have hv8_raw := ker_lift_mem_of_specG hG h1S h2S [5, 24, 21, 18] [g 1, -c 3, -c 3, c 3] rfl
          [(11, [(some 4, 0), (some 12, 1)]), (12, [(some 4, 0), (some 12, 2)]), (13, [(some 4, 0), (some 13, 3)])]
          [(5, [(none, 1)]), (8, [(none, 3)]), (11, [(some 4, 0), (some 12, 1)]),
           (12, [(some 4, 0), (some 11, 1), (some 12, 2), (some 13, 3)]), (13, [(some 4, 0), (some 13, 3)])]
          (by decide) (by decide)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
          (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq] <;> ring)
          (vi := sparseVec [(5, -c 3), (8, c 3), (12, -(c 3 * g 1))])
        have hw8 : embedV4 (sparseVec [(8, (1 : K)), (12, -g 1)]) ∈ E := by
          have h1 := E.add_mem hv8_raw (embedV4_sparse_mem_of_singlesG [(5, c 3)] (by simp [he5]))
          have hsc := E.smul_mem (c 3)⁻¹ h1
          have heq : (c 3)⁻¹ • (embedV4 (sparseVec [(5, -c 3), (8, c 3), (12, -(c 3 * g 1))]) +
              embedV4 (sparseVec [(5, c 3)])) = embedV4 (sparseVec [(8, (1 : K)), (12, -g 1)]) := by
            rw [← embedV4_add, ← embedV4_smul]; congr 1; funext r
            fin_cases r <;> simp [sparseVec] <;> first | ring1 | field_simp
          rwa [← heq]
        have hw89 : embedV4 (sparseVec [(8, (1 : K)), (9, (1 : K))]) ∈ E := by
          have h1 := E.add_mem hw8 hw9
          have heq : embedV4 (sparseVec [(8, (1 : K)), (9, (1 : K))]) =
              embedV4 (sparseVec [(8, (1 : K)), (12, -g 1)]) + embedV4 (sparseVec [(9, (1 : K)), (12, g 1)]) := by
            rw [← embedV4_add]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
          rwa [heq]
        by_cases hc12 : c 1 + c 2 ≠ 0
        · -- `c 3 = -c 2 ≠ 0` and `c 1 + c 2 ≠ 0` ⇒ `e_8 - e_10 ∈ E` and `c 1*e_8 + c 2*e_10 ∈ E` ⇒ `e_8 ∈ E` ⇒ `e_12 ∈ E`!
          have hw910 : embedV4 (sparseVec [(9, (1 : K)), (10, (1 : K))]) ∈ E :=
            lift_mem_of_specG hG h3S h1S [17, 18, 19, 20] [1, 1, 1, 1] rfl
              [(8, [(none, 1)]), (9, [(none, 0)]), (12, [(some 14, 0), (some 13, 1)]),
               (13, [(some 13, 1), (some 12, 3)]), (14, [(some 13, 0), (some 12, 2)])]
              [(9, [(none, 2)]), (10, [(none, 0)]), (12, [(some 14, 2), (some 13, 3)]),
               (13, [(some 14, 0), (some 13, 1)]), (14, [(some 13, 0), (some 12, 2)])]
              (by decide) (by decide) hw89
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg2_eq, hg3_eq] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg2_eq, hg3_eq] <;> ring)
          have hw8_10 : embedV4 (sparseVec [(8, (1 : K)), (10, (-1 : K))]) ∈ E := by
            have h1 := E.sub_mem hw89 hw910
            have heq : embedV4 (sparseVec [(8, (1 : K)), (10, (-1 : K))]) =
                embedV4 (sparseVec [(8, (1 : K)), (9, (1 : K))]) -
                  embedV4 (sparseVec [(9, (1 : K)), (10, (1 : K))]) := by
              rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
            rwa [heq]
          have hv3_32 := ker_lift_mem_of_specG hG h2S h3S [3, 23, 20, 16] [g 1, c 1, c 1, -c 2] rfl
            [(11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 14, 3)])]
            [(0, [(none, 0)]), (6, [(none, 1)]), (8, [(none, 2)]), (10, [(none, 3)]),
             (11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]),
             (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]), (14, [(some 3, 0), (some 14, 3)])]
            (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq, hg3_eq] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
            (vi := sparseVec [(0, g 1), (6, c 1), (8, c 1), (10, -c 2), (13, c 1 * g 1)])
          have hv3_31 := ker_lift_mem_of_specG hG h1S h3S [3, 23, 20, 16] [g 1, c 1, c 1, -c 2] rfl
            [(11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 14, 3)])]
            [(6, [(none, 1)]), (10, [(none, 3)]), (11, [(some 2, 0), (some 13, 1)]),
             (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]), (14, [(some 3, 0), (some 14, 3)])]
            (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq, hg3_eq] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
            (vi := sparseVec [(6, c 1), (10, -c 2), (13, c 1 * g 1)])
          have hv4_23 := ker_lift_mem_of_specG hG h3S h2S [4, 24, 21, 17] [g 1, -c 2, -c 2, c 3] rfl
            [(11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]), (14, [(some 4, 0), (some 13, 3)])]
            [(0, [(none, 0)]), (6, [(none, 1)]), (8, [(none, 2)]), (10, [(none, 3)]),
             (11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]),
             (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)]), (14, [(some 4, 0), (some 13, 3)])]
            (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
            (vi := sparseVec [(0, g 1), (6, -c 2), (8, -c 2), (10, c 3), (13, c 3 * g 1)])
          have hv4_24 := ker_lift_mem_of_specG hG h4S h2S [4, 24, 21, 17] [g 1, -c 2, -c 2, c 3] rfl
            [(11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]), (14, [(some 4, 0), (some 13, 3)])]
            [(6, [(none, 1)]), (8, [(none, 2)]), (11, [(some 3, 0), (some 12, 1)]),
             (12, [(some 3, 0), (some 12, 2)]), (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
            (by decide) (by decide)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
            (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg3_eq] <;> ring)
            (vi := sparseVec [(6, -c 2), (8, -c 2), (13, c 3 * g 1)])
          have he8 : (Pi.single (v4Low 8) (1 : K) : Vertex 4 → K) ∈ E := by
            have h1 := E.add_mem (E.sub_mem (E.sub_mem hv3_32 hv3_31) (E.sub_mem hv4_23 hv4_24))
              (E.smul_mem (c 2) hw8_10)
            refine single_mem_of_scaleG hc12 ?_
            have heq : embedV4 (sparseVec [(8, c 1 + c 2)]) =
                ((embedV4 (sparseVec [(0, g 1), (6, c 1), (8, c 1), (10, -c 2), (13, c 1 * g 1)]) -
                  embedV4 (sparseVec [(6, c 1), (10, -c 2), (13, c 1 * g 1)])) -
                 (embedV4 (sparseVec [(0, g 1), (6, -c 2), (8, -c 2), (10, c 3), (13, c 3 * g 1)]) -
                  embedV4 (sparseVec [(6, -c 2), (8, -c 2), (13, c 3 * g 1)]))) +
                  c 2 • embedV4 (sparseVec [(8, (1 : K)), (10, (-1 : K))]) := by
              rw [← embedV4_subG, ← embedV4_subG, ← embedV4_subG, ← embedV4_smul, ← embedV4_add]
              congr 1; funext r; fin_cases r <;> simp [sparseVec, hc3_eq] <;> ring
            rwa [heq]
          refine false_of_e12_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
            (single_mem_of_scaleG (neg_ne_zero.mpr hg1) ?_)
          have hsub := E.sub_mem hw8 (embedV4_sparse_mem_of_singlesG [(8, (1 : K))] (by simp [he8]))
          have heq : embedV4 (sparseVec [(12, -g 1)]) =
              embedV4 (sparseVec [(8, (1 : K)), (12, -g 1)]) - embedV4 (sparseVec [(8, (1 : K))]) := by
            rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
          rwa [heq]
        · -- **Subcase 2B-2 (`c 1 = -c 2 = c 3 ≠ 0`):**
          push Not at hc12
          have hc1_eq : c 1 = -c 2 := eq_neg_of_add_eq_zero_left hc12
          have hc1 : c 1 ≠ 0 := by rw [hc1_eq]; exact neg_ne_zero.mpr hc2
          have hw12_13 : embedV4 (sparseVec [(12, (1 : K)), (13, (1 : K))]) ∈ E := by
            have hv := lift_mem_of_specG hG h3S h1S [18, 20] [1, 1] rfl
              [(8, [(none, 0)]), (12, [(some 13, 0)]), (13, [(some 13, 0), (some 12, 1)])]
              [(12, [(some 13, 1)]), (13, [(some 13, 0)])] (by decide) (by decide) hw8
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg2_eq] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg2_eq] <;> ring)
              (vi := sparseVec [(12, -g 1), (13, -g 1)])
            have hsc := E.smul_mem (-g 1)⁻¹ hv
            have heq : (-g 1)⁻¹ • embedV4 (sparseVec [(12, -g 1), (13, -g 1)]) =
                embedV4 (sparseVec [(12, (1 : K)), (13, (1 : K))]) := by
              rw [← embedV4_smul]; congr 1; funext r
              fin_cases r <;> simp [sparseVec] <;> first | ring1 | field_simp
            rwa [← heq]
          have hw13_14 : embedV4 (sparseVec [(13, (1 : K)), (14, (1 : K))]) ∈ E := by
            have hv := lift_mem_of_specG hG h4S h1S [20, 21] [1, 1] rfl
              [(12, [(some 12, 1)]), (13, [(some 12, 0)])]
              [(8, [(none, 1)]), (9, [(none, 0)]), (12, [(some 13, 0), (some 12, 1)]),
               (13, [(some 12, 1)]), (14, [(some 12, 0)])] (by decide) (by decide)
              (by
                have heq : embedV4 (sparseVec [(12, g 1), (13, g 1)]) =
                    g 1 • embedV4 (sparseVec [(12, (1 : K)), (13, (1 : K))]) := by
                  rw [← embedV4_smul]; congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
                rw [heq]; exact E.smul_mem (g 1) hw12_13)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg2_eq] <;> ring)
              (vi := sparseVec [(8, (1 : K)), (9, (1 : K)), (13, g 1), (14, g 1)])
            have hsc := E.smul_mem (g 1)⁻¹ (E.sub_mem hv hw89)
            have heq : (g 1)⁻¹ • (embedV4 (sparseVec [(8, (1 : K)), (9, (1 : K)), (13, g 1), (14, g 1)]) -
                embedV4 (sparseVec [(8, (1 : K)), (9, (1 : K))])) =
                embedV4 (sparseVec [(13, (1 : K)), (14, (1 : K))]) := by
              rw [← embedV4_subG, ← embedV4_smul]; congr 1; funext r
              fin_cases r <;> simp [sparseVec] <;> first | ring1 | field_simp
            rwa [← heq]
          have he6 : (Pi.single (v4Low 6) (1 : K) : Vertex 4 → K) ∈ E := by
            have hv4 := ker_lift_mem_of_specG hG h4S h2S [4, 24, 21, 17] [g 1, -c 2, -c 2, c 3] rfl
              [(11, [(some 3, 0), (some 12, 1)]), (12, [(some 3, 0), (some 12, 2)]), (14, [(some 4, 0), (some 13, 3)])]
              [(6, [(none, 1)]), (8, [(none, 2)]), (11, [(some 3, 0), (some 12, 1)]),
               (12, [(some 3, 0), (some 12, 2)]), (13, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
              (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg3_eq] <;> ring)
              (vi := sparseVec [(6, -c 2), (8, -c 2), (13, c 3 * g 1)])
            have h1 := E.add_mem (E.add_mem hv4 (E.smul_mem (c 2) hw8)) (E.smul_mem (c 2 * g 1) hw12_13)
            refine single_mem_of_scaleG (neg_ne_zero.mpr hc2) ?_
            have heq : embedV4 (sparseVec [(6, -c 2)]) =
                (embedV4 (sparseVec [(6, -c 2), (8, -c 2), (13, c 3 * g 1)]) +
                  c 2 • embedV4 (sparseVec [(8, (1 : K)), (12, -g 1)])) +
                  (c 2 * g 1) • embedV4 (sparseVec [(12, (1 : K)), (13, (1 : K))]) := by
              rw [← embedV4_smul, ← embedV4_smul, ← embedV4_add, ← embedV4_add]
              congr 1; funext r; fin_cases r <;> simp [sparseVec, hc3_eq] <;> ring
            rwa [heq]
          have he7 : (Pi.single (v4Low 7) (1 : K) : Vertex 4 → K) ∈ E := by
            have hv3 := ker_lift_mem_of_specG hG h4S h3S [3, 23, 20, 16] [g 1, c 1, c 1, -c 2] rfl
              [(11, [(some 2, 0), (some 13, 1)]), (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 14, 3)])]
              [(7, [(none, 1)]), (9, [(none, 2)]), (11, [(some 2, 0), (some 13, 1)]),
               (12, [(some 2, 0), (some 13, 2)]), (14, [(some 3, 0), (some 11, 1), (some 12, 2), (some 14, 3)])]
              (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq, hg3_eq] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq, hg3_eq] <;> ring)
              (vi := sparseVec [(7, c 1), (9, c 1), (14, c 1 * g 1)])
            have h1 := E.sub_mem (E.add_mem (E.sub_mem hv3 (E.smul_mem (c 1) hw9))
              (E.smul_mem (c 1 * g 1) hw12_13)) (E.smul_mem (c 1 * g 1) hw13_14)
            refine single_mem_of_scaleG hc1 ?_
            have heq : embedV4 (sparseVec [(7, c 1)]) =
                ((embedV4 (sparseVec [(7, c 1), (9, c 1), (14, c 1 * g 1)]) -
                  c 1 • embedV4 (sparseVec [(9, (1 : K)), (12, g 1)])) +
                  (c 1 * g 1) • embedV4 (sparseVec [(12, (1 : K)), (13, (1 : K))])) -
                  (c 1 * g 1) • embedV4 (sparseVec [(13, (1 : K)), (14, (1 : K))]) := by
              rw [← embedV4_smul, ← embedV4_smul, ← embedV4_smul, ← embedV4_subG, ← embedV4_add, ← embedV4_subG]
              congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
            rwa [heq]
          by_cases ha01 : a 0 + a 1 ≠ 0
          · have hv := ker_lift_mem_of_specG hG h1S h3S [14, 23, 20] [g 1, a 1, a 1] rfl
              [(11, [(some 6, 0), (some 13, 1)]), (12, [(some 6, 0), (some 13, 2)])]
              [(6, [(none, 1)]), (11, [(some 6, 0), (some 13, 1)]),
               (13, [(some 5, 0), (some 11, 1), (some 12, 2)])] (by decide) (by decide)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
              (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg2_eq] <;> ring)
              (vi := sparseVec [(6, a 1), (13, g 1 * (a 0 + a 1))])
            have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(6, a 1)] (by simp [he6]))
            refine false_of_e13_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
              (single_mem_of_scaleG (mul_ne_zero hg1 ha01) ?_)
            have heq : embedV4 (sparseVec [(13, g 1 * (a 0 + a 1))]) =
                embedV4 (sparseVec [(6, a 1), (13, g 1 * (a 0 + a 1))]) - embedV4 (sparseVec [(6, a 1)]) := by
              rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
            rwa [heq]
          · push Not at ha01
            by_cases ha02 : a 0 ≠ a 2
            · have hv := ker_lift_mem_of_specG hG h1S h4S [13, 22, 19] [g 1, -a 2, -a 2] rfl
                [(11, [(some 7, 0), (some 14, 1)]), (12, [(some 7, 0), (some 14, 2)])]
                [(7, [(none, 1)]), (11, [(some 7, 0), (some 14, 1)]),
                 (14, [(some 5, 0), (some 11, 1), (some 12, 2)])] (by decide) (by decide)
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg3_eq] <;> ring)
                (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg0, hg3_eq] <;> ring)
                (vi := sparseVec [(7, -a 2), (14, g 1 * (a 0 - a 2))])
              have hsub := E.sub_mem hv (embedV4_sparse_mem_of_singlesG [(7, -a 2)] (by simp [he7]))
              refine false_of_e14_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
                (single_mem_of_scaleG (mul_ne_zero hg1 (sub_ne_zero.mpr ha02)) ?_)
              have heq : embedV4 (sparseVec [(14, g 1 * (a 0 - a 2))]) =
                  embedV4 (sparseVec [(7, -a 2), (14, g 1 * (a 0 - a 2))]) - embedV4 (sparseVec [(7, -a 2)]) := by
                rw [← embedV4_subG]; congr 1; funext r; fin_cases r <;> simp [sparseVec]
              rwa [heq]
            · push Not at ha02
              by_cases ha34 : a 3 + a 4 ≠ 0
              · have hv := ker_lift_mem_of_specG hG h4S h2S [8, 21, 17] [g 1, -a 4, a 3] rfl
                  [(12, [(some 9, 0), (some 12, 1)]), (14, [(some 8, 0), (some 13, 2)])]
                  [(8, [(none, 1)]), (12, [(some 9, 0), (some 12, 1)]),
                   (13, [(some 9, 0), (some 12, 1), (some 14, 2)])] (by decide) (by decide)
                  (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, cagVec, hg2_eq] <;> ring)
                  (fun r ↦ by fin_cases r <;> simp [lookupSpecG, evalTermsG, getKG, sparseVec, cagVec, hg3_eq] <;> ring)
                  (vi := sparseVec [(8, -a 4), (13, a 3 * g 1)])
                have h1 := E.add_mem (E.add_mem hv (E.smul_mem (a 4) hw8)) (E.smul_mem (a 4 * g 1) hw12_13)
                refine false_of_e13_mem_S1234G h.hS2Z hα' hN' hG hg0 hg1 hg2 hg3 hc
                  (single_mem_of_scaleG (mul_ne_zero hg1 ha34) ?_)
                have heq : embedV4 (sparseVec [(13, g 1 * (a 3 + a 4))]) =
                    (embedV4 (sparseVec [(8, -a 4), (13, a 3 * g 1)]) +
                      a 4 • embedV4 (sparseVec [(8, (1 : K)), (12, -g 1)])) +
                      (a 4 * g 1) • embedV4 (sparseVec [(12, (1 : K)), (13, (1 : K))]) := by
                  rw [← embedV4_smul, ← embedV4_smul, ← embedV4_add, ← embedV4_add]
                  congr 1; funext r; fin_cases r <;> simp [sparseVec] <;> ring
                rwa [heq]
              · push Not at ha34
                -- Every Branch 2A equation now holds! Dispatch directly to Branch 2A!
                exact false_of_branch2A_of_singG h hαx hAx hDr_ne hG hg0 hg1 hg2 hg3 hc
                  (by rw [hc1_eq, hg2_eq]; ring)
                  (by rw [hc3_eq, hg2_eq, hg3_eq]; ring)
                  (by rw [hg2_eq]; linear_combination -g 1 * ha01)
                  (by rw [hg3_eq, ha02])
                  (by rw [hg2_eq, hg3_eq]; linear_combination g 1 * ha34)

/-! ### Section 4: Master Unconditional `{1, 2, 3}`, `{0, 1, 2}`, and `|W₃| ≥ 3` Theorems -/

/-- **Unconditional `{1, 2, 3}` Closure on `SingData Q`:**
EVERY `SingData Q` with `SingW3SuppEq Q {1, 2, 3}` yields `False` (zero extra hypotheses — does
NOT require `c = 0`, does NOT require `hZeroGrad`, and does NOT even require Lane `J_c`!). -/
theorem false_of_sing_w3SuppEq_123 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hsupp : SingW3SuppEq Q {1, 2, 3}) :
    False := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg0_poly : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; have := (hsupp 0).mp hne; revert this; decide
  have hg1_poly : clearedGradX Q (lagW3 1) ≠ 0 := (hsupp 1).mpr (by decide)
  have hg2_poly : clearedGradX Q (lagW3 2) ≠ 0 := (hsupp 2).mpr (by decide)
  have hg3_poly : clearedGradX Q (lagW3 3) ≠ 0 := (hsupp 3).mpr (by decide)
  let S_nz : Finset (Vertex 4) := {lagW3 1, lagW3 2, lagW3 3}
  have hS_nz : ∀ v ∈ S_nz, clearedGradX Q v ≠ 0 := by
    intro v hv; simp only [S_nz, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl; exact hg1_poly; exact hg2_poly; exact hg3_poly
  obtain ⟨x, hαx, hAx, hDr_ne, hnz, hz⟩ := exists_generic_x_of_sing h.hQ h.hα S_nz hS_nz
  have hg0_ev : eval (splitProfX Q x) (pderiv (lagW3 0) Q) = 0 := hz (lagW3 0) hg0_poly
  have hg1_ev : eval (splitProfX Q x) (pderiv (lagW3 1) Q) ≠ 0 := hnz (lagW3 1) (by decide)
  have hg2_ev : eval (splitProfX Q x) (pderiv (lagW3 2) Q) ≠ 0 := hnz (lagW3 2) (by decide)
  have hg3_ev : eval (splitProfX Q x) (pderiv (lagW3 3) Q) ≠ 0 := hnz (lagW3 3) (by decide)
  set c : Fin 4 → K := fun p ↦ -eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)
  set a : Fin 6 → K := fun r ↦ -eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)
  set g : Fin 4 → K := fun q ↦ -eval (splitProfX Q x) (pderiv (lagW3 q) Q) / eval x (allDegA Q)
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [hg0_ev, neg_zero, zero_div]
  have hg1 : g 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg1_ev) hAx
  have hg2 : g 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg2_ev) hAx
  have hg3 : g 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hg3_ev) hAx
  have hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx
  have hcsum : c 0 + c 1 + c 2 + c 3 = 0 := sum_norm_w1_eq_zero_of_wronskian0 hMA h.hΔ h.hW0 hαx
  by_cases hc : c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ c 3 ≠ 0
  · have hα' : eval ![x 1, x 2, x 3] (allDegAlpha Q) ≠ 0 := by
      exact hαx
    have hN' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by
      have e : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by funext i; fin_cases i <;> rfl
      rwa [e]
    have hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
        tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 hW123
    rcases n0_on_special_locus_of_s2ZClosureBlockedPerturbed h.hS2Z hα' hN' hg0 hg1 hg2 hg3 hW123 with
      ⟨hg12, hg23⟩ | ⟨hc12, hc23, ha01, ha02, ha34⟩
    · exact false_of_branch2B_of_singG h hαx hAx hDr_ne hW123 hg0 hg1 hg2 hg3 hc hg12 hg23
    · exact false_of_branch2A_of_singG h hαx hAx hDr_ne hG hg0 hg1 hg2 hg3 hc hc12 hc23 ha01 ha02 ha34
  · push Not at hc
    obtain ⟨hc1, hc2, hc3⟩ := hc
    have hc0 : c 0 = 0 := by linear_combination hcsum - hc1 - hc2 - hc3
    have hc_ev : ∀ p : Fin 4, eval (splitProfX Q x) (pderiv (singV p) Q) = 0 := by
      intro p
      have hcp : c p = 0 := by fin_cases p <;> assumption
      dsimp only [c] at hcp
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp hcp).resolve_right hAx)
    exact false_of_sing_w3SuppEq_123_of_c_zero_pointwise h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hA1 h.hB1
      h.hSing hαx hAx hDr_ne hc_ev hg0_ev hg1_ev hg2_ev hg3_ev

/-- **Unconditional `{0, 1, 2}` Closure on `SingData Q` (via `revDirPoly`):**
EVERY `SingData Q` with `SingW3SuppEq Q {0, 1, 2}` yields `False`! -/
theorem false_of_sing_w3SuppEq_012 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hsupp : SingW3SuppEq Q {0, 1, 2}) :
    False := by
  have hrev := singW3SuppEq_revDirPoly hsupp
  have himg : ({0, 1, 2} : Finset (Fin 4)).image Fin.rev = {1, 2, 3} := by decide
  rw [himg] at hrev
  exact false_of_sing_w3SuppEq_123 (singData_revDirPoly h) hrev

open Classical in
/-- **Master `|W₃| ≥ 3` Closure Theorem on `SingData Q`:**
assuming ONLY Lane `J_c` (`∀ Q', S2GZeroNorm Q' → False`), EVERY `SingData Q` whose `W₃`-gradient
support has cardinality `≥ 3` (`{0,1,2,3}`, `{1,2,3}`, `{0,1,2}`, `{0,2,3}`, or `{0,1,3}`) yields
`False`! -/
theorem false_of_sing_w3Card_ge_3 [CharZero K] [IsAlgClosed K]
    (hJc : ∀ Q' : MvPolynomial (Vertex 4) K, S2Jc.S2GZeroNorm Q' → False)
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hcard : 3 ≤ (Finset.univ.filter fun q : Fin 4 ↦ clearedGradX Q (lagW3 q) ≠ 0).card) :
    False := by
  classical
  set T := Finset.univ.filter fun q : Fin 4 ↦ clearedGradX Q (lagW3 q) ≠ 0
  have hsupp : SingW3SuppEq Q T := fun q ↦ by simp [T]
  have hcases : T = {0, 1, 2, 3} ∨ T = {1, 2, 3} ∨ T = {0, 1, 2} ∨ T = {0, 2, 3} ∨ T = {0, 1, 3} := by
    have hT : ∀ S : Finset (Fin 4), 3 ≤ S.card →
        S = {0, 1, 2, 3} ∨ S = {1, 2, 3} ∨ S = {0, 1, 2} ∨ S = {0, 2, 3} ∨ S = {0, 1, 3} := by decide
    exact hT T hcard
  rcases hcases with hT | hT | hT | hT | hT
  · rw [hT] at hsupp
    exact false_of_singData_allW3 h fun q ↦ (hsupp q).mpr (by fin_cases q <;> decide)
  · rw [hT] at hsupp
    exact false_of_sing_w3SuppEq_123 h hsupp
  · rw [hT] at hsupp
    exact false_of_sing_w3SuppEq_012 h hsupp
  · rw [hT] at hsupp
    have hg1 : clearedGradX Q (lagW3 1) = 0 := by
      by_contra hne; have := (hsupp 1).mp hne; revert this; decide
    exact false_of_sing_w3SuppEq_023 hJc h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hA1 h.hB1 h.hSing
      hg1 ((hsupp 0).mpr (by decide)) ((hsupp 2).mpr (by decide)) ((hsupp 3).mpr (by decide))
  · rw [hT] at hsupp
    have hg2 : clearedGradX Q (lagW3 2) = 0 := by
      by_contra hne; have := (hsupp 2).mp hne; revert this; decide
    exact false_of_sing_w3SuppEq_013 hJc h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hA1 h.hB1 h.hSing
      hg2 ((hsupp 0).mpr (by decide)) ((hsupp 1).mpr (by decide)) ((hsupp 3).mpr (by decide))

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
