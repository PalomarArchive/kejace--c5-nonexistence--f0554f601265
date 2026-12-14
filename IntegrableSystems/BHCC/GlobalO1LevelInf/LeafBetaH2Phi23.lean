module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2Split
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaPhi3

/-!
# Leaf `(β)`, Hypothesis `H₂` (`y₀` dead on `S₁`): `φ₂`/`φ₃` transfers (`Λ₁₃`, `Λ₁₂`) and Subcase-I Möbius reduction (`LeafBetaH2Phi23`)

Pure-kernel formalization of **Astra's Lemma 7** (`φ₂` and `φ₃` transfers when `y₀` is dead on `S₁`,
replacing the dead `y₀` sweep on `S₁` by sweeping the nonconstant rational solve `f(U, W) = -β/α`)
and **Opus's Lemma 2' + Subcase-I degree count** (round `o1-leaf-beta-h2-class-anc-20261201`),
over **any infinite field `K` of arbitrary characteristic**:

1. **`clearedUpperW0_ne_zero_of_classAnc`**: Generic Lemma-7 engine proving `clearedUpperW P φ 0 (upSlot 0 mSkip) ≠ 0`
   on both `φ₂` (`mS = 2, mSkip ∈ {1, 3}`) and `φ₃` (`mS = 3, mSkip ∈ {1, 4}`).
2. **`s1_lambda13_clearTwoSlots_of_classAnc`**: In Class `(A-nc)`, `P` vanishes identically on
   `Λ₁₃ = H₁₃ ∩ {y₀ = y₂ = f(b, u₁)}`.
3. **`s1_lambda12_clearTwoSlots_of_classAnc`**: In Class `(A-nc)`, `P` vanishes identically on
   `Λ₁₂ = H₁₂ ∩ {y₀ = y₃ = f(b, u₁)}`.
4. **`classAnc_subcaseI_mobius_or_subcaseII`**: Restricting `Λ₂₃, Λ₁₃, Λ₁₂` to `S₁` yields the exact
   dichotomy for `H₀ := clearOneSlot id (w3Sub 0) α₀ β₀ hS`:
   - **Subcase I (`H₀ ≠ 0`):** `Q₁ * Q₂ * Q₃ ∣ H₀`, forcing `3 d₁ ≤ d₁ + 1` (`d₁ = 0`) and
     `3 d₂ ≤ d₂ + 3` (`d₂ ≤ 1`), so `f(U, W) = μ(W)` is **Möbius in `W` alone**
     (`α.vars, β.vars ⊆ {w2Sub 1 2}`, `degreeOf (w2Sub 1 2) ≤ 1`);
   - **Subcase II (`H₀ = 0`):** `(α₀ * X (w3Sub 0) + β₀) ∣ hS`.
5. **`GapLeafBetaClassAncNarrow`** and **`gapLeafBetaClassAnc_of_narrow`**: strictly narrower
   replacement for `GapLeafBetaClassAnc`, wired into `O1NarrowAssembly`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LeafBetaH2Phi23

variable {K : Type*} [Field K]

/-! ## 0. Coordinate shifts and small algebraic helpers -/

/-- Coordinate shift from `S₁`'s `(U, W) = (w1Sub 1, w2Sub 1 2)` to `H₁₃` / `H₁₂`'s `(b, u₁)`. -/
def shiftS1ToH13 (v : NonTop4) : NonTop4 :=
  if v = w1Sub 1 then bSub
  else if v = w2Sub 1 2 (by decide) then w1Sub 1
  else v

private theorem not_mem_vars_wronskianSub' [Infinite K] (P : MvPolynomial (Vertex 4) K)
    (s : NonTop4) (hMA : IsMultiAffine P) : s ∉ (wronskianSub P s).vars := by
  have hA : (topASub P).degreeOf s ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) s
  have hB : (topBSub P).degreeOf s ≤ 1 := degreeOf_restrictNonTop_le hMA s
  rw [wronskianSub]
  have hAeq := eq_add_X_mul_pderiv_of_degreeOf_le_one hA
  have hBeq := eq_add_X_mul_pderiv_of_degreeOf_le_one hB
  set A0 := aeval (fun w ↦ if w = s then (0 : MvPolynomial NonTop4 K) else X w) (topASub P)
  set B0 := aeval (fun w ↦ if w = s then (0 : MvPolynomial NonTop4 K) else X w) (topBSub P)
  have heq : pderiv s (topASub P) * topBSub P - topASub P * pderiv s (topBSub P) =
      pderiv s (topASub P) * B0 - A0 * pderiv s (topBSub P) := by
    calc pderiv s (topASub P) * topBSub P - topASub P * pderiv s (topBSub P)
        = pderiv s (topASub P) * (B0 + X s * pderiv s (topBSub P)) -
            (A0 + X s * pderiv s (topASub P)) * pderiv s (topBSub P) := by rw [← hAeq, ← hBeq]
      _ = _ := by ring
  rw [heq]
  have hpd_not (R : MvPolynomial NonTop4 K) (hR : R.degreeOf s ≤ 1) : s ∉ (pderiv s R).vars :=
    notMem_vars_pderiv_of_degreeOf_le_one hR
  have h0_not (R : MvPolynomial NonTop4 K) :
      s ∉ (aeval (fun w ↦ if w = s then (0 : MvPolynomial NonTop4 K) else X w) R).vars := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      intro hmem
      rcases Finset.mem_union.mp (vars_add_subset _ _ (by simpa [map_add] using hmem)) with h | h
      · exact hp h
      · exact hq h
    | mul_X p w ih =>
      intro hmem
      rw [map_mul, aeval_X] at hmem
      by_cases hws : w = s
      · subst hws; simp at hmem
      · rw [ite_eq_right hws] at hmem
        rcases Finset.mem_union.mp (vars_mul _ _ hmem) with hp | hw'
        · exact ih hp
        · rw [vars_X] at hw'; exact hws (Finset.mem_singleton.mp hw').symm
  intro hmem
  rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact hpd_not _ hA ha
    · exact h0_not _ hb
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact h0_not _ ha
    · exact hpd_not _ hB hb

private theorem add_C_mul_ne_zero_of_nonconst' {α β : MvPolynomial NonTop4 K}
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) (c : K) : β + C c * α ≠ 0 := by
  intro h0
  have hβ : β = -(C c) * α := by linear_combination h0
  have hu : IsUnit α := hcop α dvd_rfl ⟨-(C c), by rw [hβ, mul_comm]⟩
  have ha := eq_C_of_isUnit hu
  have hαv : α.vars = ∅ := by rw [ha, vars_C]
  have hβv : β.vars = ∅ := by rw [hβ, ha, ← map_neg, ← map_mul, vars_C]
  rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [hαv] at hv; exact Finset.notMem_empty v hv
  · rw [hβv] at hv; exact Finset.notMem_empty v hv

private def clearDeg2Slot' {τ : Type*} (incl : NonTop4 → τ) (σ : NonTop4)
    (αg βg : MvPolynomial τ K) (F : MvPolynomial NonTop4 K) : MvPolynomial τ K :=
  ∑ d ∈ F.support,
    C (F.coeff d) *
      ((d.erase σ).prod fun v e ↦ (X (incl v) : MvPolynomial τ K) ^ e) *
      (-βg) ^ (d σ) * αg ^ (2 - d σ)

private theorem eval_clearDeg2Slot' {τ : Type*} [DecidableEq τ] (incl : NonTop4 → τ) (σ : NonTop4)
    (αg βg : MvPolynomial τ K) {F : MvPolynomial NonTop4 K} (hF : F.degreeOf σ ≤ 2)
    (a : τ → K) (hαa : eval a αg ≠ 0) :
    eval a (clearDeg2Slot' incl σ αg βg F) =
      (eval a αg) ^ 2 * eval (update (a ∘ incl) σ (-eval a βg / eval a αg)) F := by
  classical
  unfold clearDeg2Slot'
  rw [map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd2 : d σ ≤ 2 := (monomial_le_degreeOf σ hd).trans hF
  simp only [map_mul, eval_C, map_pow, map_neg, eval_monomial]
  have hprod : d.prod (fun v e ↦ (update (a ∘ incl) σ (-eval a βg / eval a αg) v) ^ e) =
      ((d.erase σ).prod fun v e ↦ (a (incl v)) ^ e) * (-eval a βg / eval a αg) ^ (d σ) := by
    rw [Finsupp.prod, Finsupp.prod]
    by_cases hσ : σ ∈ d.support
    · rw [← Finset.mul_prod_erase _ _ hσ, update_self, mul_comm]
      congr 1
      have hsupp : (d.erase σ).support = d.support.erase σ := Finsupp.support_erase
      rw [hsupp]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ σ := (Finset.mem_erase.mp hv).1
      rw [update_of_ne hne, Finsupp.erase_ne hne]; rfl
    · have h0 : d σ = 0 := Finsupp.notMem_support_iff.mp hσ
      rw [h0, pow_zero, mul_one]
      have hsupp : (d.erase σ).support = d.support := by
        rw [Finsupp.support_erase, Finset.erase_eq_of_notMem hσ]
      rw [hsupp]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ σ := fun heq ↦ hσ (heq ▸ hv)
      rw [update_of_ne hne, Finsupp.erase_ne hne]; rfl
  rw [hprod]
  have hmap_prod : eval a ((d.erase σ).prod fun v e ↦ (X (incl v) : MvPolynomial τ K) ^ e) =
      (d.erase σ).prod fun v e ↦ (a (incl v)) ^ e := by
    rw [Finsupp.prod, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun v _ ↦ by simp
  rw [hmap_prod]
  have hdiv : (eval a αg) ^ 2 * (-eval a βg / eval a αg) ^ (d σ) =
      (-eval a βg) ^ (d σ) * (eval a αg) ^ (2 - d σ) := by
    rw [div_pow]
    have hpow : (eval a αg) ^ 2 = (eval a αg) ^ (d σ) * (eval a αg) ^ (2 - d σ) := by
      rw [← pow_add, Nat.add_sub_cancel' hd2]
    rw [hpow]
    field_simp [pow_ne_zero (d σ) hαa]
  calc F.coeff d * ((d.erase σ).prod fun v e ↦ a (incl v) ^ e) *
        (-eval a βg) ^ (d σ) * eval a αg ^ (2 - d σ)
      = F.coeff d * ((d.erase σ).prod fun v e ↦ a (incl v) ^ e) *
        ((-eval a βg) ^ (d σ) * eval a αg ^ (2 - d σ)) := by ring
    _ = F.coeff d * ((d.erase σ).prod fun v e ↦ a (incl v) ^ e) *
        (eval a αg ^ 2 * (-eval a βg / eval a αg) ^ (d σ)) := by rw [← hdiv]
    _ = eval a αg ^ 2 * (F.coeff d *
        (((d.erase σ).prod fun v e ↦ a (incl v) ^ e) * (-eval a βg / eval a αg) ^ (d σ))) := by
        ring

private theorem wronskianSub_degreeOf_le_two {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (s v : NonTop4) : (wronskianSub P s).degreeOf v ≤ 2 := by
  have hA : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hB : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  rw [wronskianSub]
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by have := (degreeOf_pderiv_le' s v (topASub P)).trans hA; omega)
  · exact (degreeOf_mul_le v _ _).trans (by have := (degreeOf_pderiv_le' s v (topBSub P)).trans hB; omega)

/-! ## 1. Generic Lemma-7 engine: `clearedUpperW P φ 0 (upSlot 0 mSkip) ≠ 0` -/

set_option maxHeartbeats 1200000 in
/-- **Astra's Lemma 7 (generic form):** When lower `mS ≠ 0` of `φ` sits on `S₁` with nonconstant
Class `(A-nc)` solve `-β(U, W) / α(U, W)` whose `(U, W)` vertices `{vU, vW}` are disjoint from upper `0`
and from the private `y₀`-movers `ea, eb` of the two remaining nonzero lowers `ma, mb`, the cleared
upper-`0` Wronskian at slot `upSlot 0 mSkip` (`mSkip ∉ {0, mS, ma, mb}`) is nonzero. -/
theorem clearedUpperW0_ne_zero_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (φ : InitialVertex 4 → InitialVertex 4)
    (mS mSkip ma mb : Fin 5)
    (hmS0 : mS ≠ 0) (hmSk0 : mSkip ≠ 0) (hma0 : ma ≠ 0) (hmb0 : mb ≠ 0)
    (hdist : mS ≠ mSkip ∧ mS ≠ ma ∧ mS ≠ mb ∧ mSkip ≠ ma ∧ mSkip ≠ mb ∧ ma ≠ mb)
    (hfacS : ∀ u : NonTop4, φ (lowerInitSub mS u) = φ (lowerInitSub mS (s1Collapse4 u)))
    (vU vW : InitialVertex 4) (hvUW_ne : vU ≠ vW)
    (hvU : φ (lowerInitSub mS (w1Sub 1)) = vU)
    (hvW : φ (lowerInitSub mS (w2Sub 1 2 (by decide))) = vW)
    (ea eb : InitialVertex 4)
    (hea_up : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      φ ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ ea)
    (heb_up : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      φ ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ eb)
    (hea_other : ∀ k : Fin 5, k ≠ 0 → k ≠ ma → ∀ u : NonTop4, φ (lowerInitSub k u) ≠ ea)
    (heb_other : ∀ k : Fin 5, k ≠ 0 → k ≠ mb → ∀ u : NonTop4, φ (lowerInitSub k u) ≠ eb)
    (hea_slot : ∀ u : NonTop4, φ (lowerInitSub ma u) = ea ↔ u = w3Sub 0)
    (heb_slot : ∀ u : NonTop4, φ (lowerInitSub mb u) = eb ↔ u = w3Sub 0)
    (incl : NonTop4 → InitialVertex 4)
    (hincl_dir : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      incl u = φ ⟨Fin.insertNth 0 true u.1, hw⟩)
    (hincl_inj : ∀ u v : NonTop4, u ≠ upSlot 0 mS → v ≠ upSlot 0 mS → incl u = incl v → u = v)
    (hincl_ne_UW : ∀ u : NonTop4, u ≠ upSlot 0 mS → incl u ≠ vU ∧ incl u ≠ vW)
    (hlowA : ∀ k : Fin 5, k ≠ 0 → rename φ (lowerA4 (polyFn P) k) ≠ 0)
    (hWa : rename (φ ∘ lowerInitSub ma) (wronskianSub P (w3Sub 0)) ≠ 0)
    (hWb : rename (φ ∘ lowerInitSub mb) (wronskianSub P (w3Sub 0)) ≠ 0) :
    clearedUpperW P φ 0 (upSlot 0 mSkip) ≠ 0 := by
  classical
  have hMA := h.multiAffine
  set σS := upSlot 0 mS
  set σSk := upSlot 0 mSkip
  set σa := upSlot 0 ma
  set σb := upSlot 0 mb
  have hσ_ne : σS ≠ σSk ∧ σS ≠ σa ∧ σS ≠ σb ∧ σSk ≠ σa ∧ σSk ≠ σb ∧ σa ≠ σb := by
    have hinj_up (i j : Fin 5) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
        upSlot 0 i ≠ upSlot 0 j := fun heq ↦
      hij (by rw [← missCoord_upSlot hi, ← missCoord_upSlot hj, heq])
    exact ⟨hinj_up _ _ hmS0 hmSk0 hdist.1, hinj_up _ _ hmS0 hma0 hdist.2.1,
      hinj_up _ _ hmS0 hmb0 hdist.2.2.1, hinj_up _ _ hmSk0 hma0 hdist.2.2.2.1,
      hinj_up _ _ hmSk0 hmb0 hdist.2.2.2.2.1, hinj_up _ _ hma0 hmb0 hdist.2.2.2.2.2⟩
  set αg := rename (φ ∘ lowerInitSub mS) α with hαg_def
  set βg := rename (φ ∘ lowerInitSub mS) β with hβg_def
  have hαg_ne : αg ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (φ ∘ lowerInitSub mS) (s1ClassAVars : Set NonTop4) := by
      intro x hx y hy hxy
      simp only [s1ClassAVars, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact absurd (by simpa [hvU, hvW] using hxy) hvUW_ne
      · exact absurd (by simpa [hvU, hvW] using hxy.symm) hvUW_ne
      · rfl
    exact hα (rename_eq_zero_of_injOn_vars hα_sub hinj h0)
  have hZ_mS (b : InitialData 4 K)
      (hAmS : eval (b ∘ φ) (lowerA4 (polyFn P) mS) ≠ 0) (hαb : eval b αg ≠ 0) :
      lowerZ P φ b mS = -eval b βg / eval b αg := by
    have hfac (R : MvPolynomial NonTop4 K) :
        rename (φ ∘ lowerInitSub mS) R = rename (φ ∘ lowerInitSub mS) (rename s1Collapse4 R) := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ hfacS u
    have hAv : eval (b ∘ φ) (lowerA4 (polyFn P) mS) =
        eval b (rename (φ ∘ lowerInitSub mS) hS) * eval b αg := by
      have h1 : eval (b ∘ φ) (lowerA4 (polyFn P) mS) =
          eval b (rename (φ ∘ lowerInitSub mS) (topASub P)) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; rfl
      rw [h1, hfac, hAeq, map_mul, map_mul]
    have hBv : eval (b ∘ φ) (lowerB4 (polyFn P) mS) =
        eval b (rename (φ ∘ lowerInitSub mS) hS) * eval b βg := by
      have h1 : eval (b ∘ φ) (lowerB4 (polyFn P) mS) =
          eval b (rename (φ ∘ lowerInitSub mS) (topBSub P)) := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; rfl
      rw [h1, hfac, hBeq, map_mul, map_mul]
    have hhSb : eval b (rename (φ ∘ lowerInitSub mS) hS) ≠ 0 :=
      left_ne_zero_of_mul (hAv ▸ hAmS)
    unfold lowerZ; rw [hAv, hBv]; field_simp [hhSb, hαb]
  have hW_ne : wronskianSub P σSk ≠ 0 :=
    wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine σSk
  have hW_no_sk : σSk ∉ (wronskianSub P σSk).vars := not_mem_vars_wronskianSub' P σSk hMA
  have hW_degS : (wronskianSub P σSk).degreeOf σS ≤ 2 := wronskianSub_degreeOf_le_two hMA σSk σS
  intro hUp0W_zero
  set G0 : MvPolynomial (InitialVertex 4) K :=
    (∏ k ∈ Finset.univ.erase (0 : Fin 5), rename φ (lowerA4 (polyFn P) k)) *
      rename (φ ∘ lowerInitSub ma) (wronskianSub P (w3Sub 0)) *
      rename (φ ∘ lowerInitSub mb) (wronskianSub P (w3Sub 0)) * αg
  have hG0_ne : G0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlowA k (Finset.mem_erase.mp hk).1) hWa) hWb) hαg_ne
  have hClear0 : clearDeg2Slot' incl σS αg βg (wronskianSub P σSk) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG0_ne fun a ha ↦ ?_
    dsimp only [G0] at ha
    rw [map_mul, map_mul, map_mul, map_prod] at ha
    have hαa : eval a αg ≠ 0 := (mul_ne_zero_iff.mp ha).2
    have h123 := (mul_ne_zero_iff.mp ha).1
    have hWba : eval (a ∘ φ ∘ lowerInitSub mb) (wronskianSub P (w3Sub 0)) ≠ 0 := by
      have := (mul_ne_zero_iff.mp h123).2; rwa [eval_rename] at this
    have hWaa : eval (a ∘ φ ∘ lowerInitSub ma) (wronskianSub P (w3Sub 0)) ≠ 0 := by
      have := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h123).1).2; rwa [eval_rename] at this
    have hlowAa (k : Fin 5) (hk0 : k ≠ 0) : eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
      have := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h123).1).1 k
        (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩)
      rwa [eval_rename] at this
    have hW_at (b : InitialData 4 K)
        (hb : ∀ k : Fin 5, k ≠ 0 → eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) :
        eval (collapseUpperProf P φ b 0) (wronskianSub P σSk) = 0 := by
      have hev := congrArg (MvPolynomial.eval b) hUp0W_zero
      rw [map_zero, eval_clearedUpperW hMA φ 0 σSk b hb] at hev
      have hprod : (∏ k ∈ Finset.univ.erase (0 : Fin 5),
          eval (b ∘ φ) (lowerA4 (polyFn P) k)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun k hk ↦ hb k (Finset.mem_erase.mp hk).1)
      exact (mul_eq_zero.mp hev).resolve_left hprod
    -- Sweep `σb` using `eb`
    have h_sweepb (b : InitialData 4 K)
        (hbA : ∀ k : Fin 5, k ≠ 0 → eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0)
        (hbWb : eval (b ∘ φ ∘ lowerInitSub mb) (wronskianSub P (w3Sub 0)) ≠ 0)
        (yb : K) :
        eval (update (collapseUpperProf P φ b 0) σb yb) (wronskianSub P σSk) = 0 := by
      set Gb : MvPolynomial (InitialVertex 4) K :=
        ∏ k ∈ Finset.univ.erase (0 : Fin 5), rename φ (lowerA4 (polyFn P) k)
      have hGbb : eval b Gb ≠ 0 := by
        dsimp only [Gb]; rw [map_prod]
        exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
          rw [eval_rename]; exact hbA k (Finset.mem_erase.mp hk).1
      set T : Set K := {t : K | eval (update b eb t) Gb = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line Gb b eb hGbb).infinite_compl
      have htA (t : K) (ht : t ∈ T) (k : Fin 5) (hk0 : k ≠ 0) :
          eval (update b eb t ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
        have := ht; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Gb] at this
        rw [map_prod] at this
        have h1 := Finset.prod_ne_zero_iff.mp this k (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩)
        rwa [eval_rename] at h1
      have hinj : Set.InjOn (fun t : K ↦ lowerZ P φ (update b eb t) mb) T := fun t ht t' ht' heq ↦
        lowerZ_update_inj hMA φ b mb eb (w3Sub 0) heb_slot hbWb (htA t ht mb hmb0)
          (htA t' ht' mb hmb0) heq
      have hprof (t : K) :
          collapseUpperProf P φ (update b eb t) 0 =
            update (collapseUpperProf P φ b 0) σb (lowerZ P φ (update b eb t) mb) := by
        have hZ : lowerZ P φ (update b eb t) =
            update (update (lowerZ P φ b) 0 (lowerZ P φ (update b eb t) 0)) mb
              (lowerZ P φ (update b eb t) mb) := by
          funext k
          by_cases hkb : k = mb
          · subst hkb; simp
          · rw [update_of_ne hkb]
            by_cases hk0 : k = 0
            · subst hk0; simp
            · rw [update_of_ne hk0]
              exact lowerZ_update_of_not_mem hMA φ b k eb t (heb_other k hk0 hkb)
        rw [collapseUpperProf_eq_sweepProf, hZ,
          sweepProf_update_data_of_not_up φ b 0 _ eb t heb_up,
          sweepProf_update φ b 0 _ hmb0, sweepProf_update_self,
          ← collapseUpperProf_eq_sweepProf, update_self]
      have hQ0 : uniSlice σb (collapseUpperProf P φ b 0) (wronskianSub P σSk) = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY
        show (uniSlice σb _ _).eval _ = 0
        rw [uniSlice_eval, ← hprof]
        exact hW_at _ (htA t ht)
      have := congrArg (Polynomial.eval yb) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval] at this
    -- Now sweep `σa` using `ea`
    have h_sweepab (ya yb : K) :
        eval (update (update (collapseUpperProf P φ a 0) σa ya) σb yb) (wronskianSub P σSk) = 0 := by
      set Ga : MvPolynomial (InitialVertex 4) K :=
        (∏ k ∈ Finset.univ.erase (0 : Fin 5), rename φ (lowerA4 (polyFn P) k)) *
          rename (φ ∘ lowerInitSub mb) (wronskianSub P (w3Sub 0))
      have hGaa : eval a Ga ≠ 0 := by
        dsimp only [Ga]; rw [map_mul, map_prod]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
          rw [eval_rename]; exact hlowAa k (Finset.mem_erase.mp hk).1) (by rw [eval_rename]; exact hWba)
      set T : Set K := {t : K | eval (update a ea t) Ga = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line Ga a ea hGaa).infinite_compl
      have htA (t : K) (ht : t ∈ T) (k : Fin 5) (hk0 : k ≠ 0) :
          eval (update a ea t ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
        have := ht; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Ga] at this
        rw [map_mul, map_prod] at this
        have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp this).1 k
          (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩)
        rwa [eval_rename] at h1
      have hinj : Set.InjOn (fun t : K ↦ lowerZ P φ (update a ea t) ma) T := fun t ht t' ht' heq ↦
        lowerZ_update_inj hMA φ a ma ea (w3Sub 0) hea_slot hWaa (htA t ht ma hma0)
          (htA t' ht' ma hma0) heq
      have hprof (t : K) :
          collapseUpperProf P φ (update a ea t) 0 =
            update (collapseUpperProf P φ a 0) σa (lowerZ P φ (update a ea t) ma) := by
        have hZ : lowerZ P φ (update a ea t) =
            update (update (lowerZ P φ a) 0 (lowerZ P φ (update a ea t) 0)) ma
              (lowerZ P φ (update a ea t) ma) := by
          funext k
          by_cases hka : k = ma
          · subst hka; simp
          · rw [update_of_ne hka]
            by_cases hk0 : k = 0
            · subst hk0; simp
            · rw [update_of_ne hk0]
              exact lowerZ_update_of_not_mem hMA φ a k ea t (hea_other k hk0 hka)
        rw [collapseUpperProf_eq_sweepProf, hZ,
          sweepProf_update_data_of_not_up φ a 0 _ ea t hea_up,
          sweepProf_update φ a 0 _ hma0, sweepProf_update_self,
          ← collapseUpperProf_eq_sweepProf, update_self]
      have hQ0 : uniSlice σa (update (collapseUpperProf P φ a 0) σb yb) (wronskianSub P σSk) = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY
        show (uniSlice σa _ _).eval _ = 0
        rw [uniSlice_eval, update_comm hσ_ne.2.2.2.2.2.symm, ← hprof]
        have hWbt : eval (update a ea t ∘ φ ∘ lowerInitSub mb) (wronskianSub P (w3Sub 0)) ≠ 0 := by
          have := ht; simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Ga] at this
          rw [map_mul] at this
          have h1 := (mul_ne_zero_iff.mp this).2
          rwa [eval_rename] at h1
        exact h_sweepb _ (htA t ht) hWbt yb
      have := congrArg (Polynomial.eval ya) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval, update_comm hσ_ne.2.2.2.2.2.symm] at this
    -- Match `update (a ∘ incl) σS (-eval a βg / eval a αg)` with `h_sweepab`
    rw [eval_clearDeg2Slot' incl σS αg βg hW_degS a hαa]
    have hZS := hZ_mS a (hlowAa mS hmS0) hαa
    have heq_on_vars : eval (update (a ∘ incl) σS (-eval a βg / eval a αg)) (wronskianSub P σSk) =
        eval (update (update (collapseUpperProf P φ a 0) σa (a (incl σa))) σb (a (incl σb)))
          (wronskianSub P σSk) := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hu_sk : u ≠ σSk := fun h1 ↦ hW_no_sk (h1 ▸ hu)
      by_cases hub : u = σb
      · subst hub; simp [update_of_ne hσ_ne.2.2.1.symm]
      · by_cases hua : u = σa
        · subst hua; simp [update_of_ne hσ_ne.2.1.symm, update_of_ne hσ_ne.2.2.2.2.2]
        · by_cases huS : u = σS
          · subst huS
            rw [update_self, update_of_ne hσ_ne.2.2.1, update_of_ne hσ_ne.2.1, ← hZS,
              collapseUpperProf_eq_sweepProf]
            exact (sweepProf_upSlot φ a hmS0 _).symm
          · rw [update_of_ne huS, update_of_ne hub, update_of_ne hua]
            have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by
              by_contra hge
              have hm0 : missCoord (Fin.insertNth (0 : Fin 5) true u.1) ≠ 0 := by
                have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 →
                    missCoord (Fin.insertNth (0 : Fin 5) true v.1) ≠ 0 := by decide
                exact this u hge
              have hm_cases : missCoord (Fin.insertNth (0 : Fin 5) true u.1) = mS ∨
                  missCoord (Fin.insertNth (0 : Fin 5) true u.1) = mSkip ∨
                  missCoord (Fin.insertNth (0 : Fin 5) true u.1) = ma ∨
                  missCoord (Fin.insertNth (0 : Fin 5) true u.1) = mb := by
                set k := missCoord (Fin.insertNth (0 : Fin 5) true u.1)
                have hfin : (Finset.univ.erase (0 : Fin 5)).card = 4 := by decide
                have hsub : ({mS, mSkip, ma, mb} : Finset (Fin 5)) ⊆ Finset.univ.erase 0 := by
                  intro x hx
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl <;>
                    exact Finset.mem_erase.mpr ⟨by assumption, Finset.mem_univ _⟩
                have hcard : ({mS, mSkip, ma, mb} : Finset (Fin 5)).card = 4 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                    Finset.card_insert_of_notMem, Finset.card_singleton]
                  · simp [hdist.2.2.2.2.2]
                  · simp [hdist.2.2.2.1, hdist.2.2.2.2.1]
                  · simp [hdist.1, hdist.2.1, hdist.2.2.1]
                have heq_set : ({mS, mSkip, ma, mb} : Finset (Fin 5)) = Finset.univ.erase 0 :=
                  Finset.eq_of_subset_of_card_le hsub (by omega)
                have hk_mem : k ∈ ({mS, mSkip, ma, mb} : Finset (Fin 5)) := by
                  rw [heq_set]; exact Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ k⟩
                simpa [Finset.mem_insert, Finset.mem_singleton] using hk_mem
              have hup_uniq (m : Fin 5) (hm : m ≠ 0)
                  (hm_eq : missCoord (Fin.insertNth (0 : Fin 5) true u.1) = m) :
                  u = upSlot 0 m := by
                have h1 : ∀ (m : Fin 5), m ≠ 0 → ∀ (v : NonTop4),
                    ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 →
                    missCoord (Fin.insertNth (0 : Fin 5) true v.1) = m → v = upSlot 0 m := by
                  decide
                exact h1 m hm u hge hm_eq
              rcases hm_cases with h1 | h1 | h1 | h1
              · exact huS (hup_uniq mS hmS0 h1)
              · exact hu_sk (hup_uniq mSkip hmSk0 h1)
              · exact hua (hup_uniq ma hma0 h1)
              · exact hub (hup_uniq mb hmb0 h1)
            unfold collapseUpperProf
            simp only [comp_apply, dite_eq_left hlt, hincl_dir u hlt]
    rw [heq_on_vars, h_sweepab, mul_zero]
  -- Contradict `hClear0` by plugging `g` with `eval g W ≠ 0` and sweeping nonconstant `(α, β)`
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW_ne
  set q : Polynomial K := uniSlice σS g (wronskianSub P σSk)
  have hq_ne : q ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval (g σS)) h0
    rw [Polynomial.eval_zero, uniSlice_eval, update_eq_self] at this
    exact hg this
  set Qprod : MvPolynomial NonTop4 K := α * ∏ r ∈ q.roots.toFinset, (β + C r * α)
  have hQprod_ne : Qprod ≠ 0 :=
    mul_ne_zero hα (Finset.prod_ne_zero_iff.mpr fun r _ ↦
      add_C_mul_ne_zero_of_nonconst' hcop hnc r)
  obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQprod_ne
  dsimp only [Qprod] at hp
  rw [map_mul, map_prod] at hp
  have hαp : eval p α ≠ 0 := (mul_ne_zero_iff.mp hp).1
  have hnotroot : ∀ r ∈ q.roots.toFinset, eval p β + r * eval p α ≠ 0 := by
    intro r hr
    have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).2 r hr
    simpa [map_add, map_mul, eval_C] using h1
  let a : InitialData 4 K := fun w ↦
    if w = vU then p (w1Sub 1)
    else if w = vW then p (w2Sub 1 2 (by decide))
    else if hmem : ∃ u : NonTop4, u ≠ σS ∧ incl u = w then g (Classical.choose hmem)
    else 0
  have ha_α : eval a αg = eval p α := by
    rw [hαg_def, eval_rename]
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    have hmem := hα_sub hu
    simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · simp [a, hvU]
    · simp [a, hvW, hvUW_ne.symm]
  have ha_β : eval a βg = eval p β := by
    rw [hβg_def, eval_rename]
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    have hmem := hβ_sub hu
    simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · simp [a, hvU]
    · simp [a, hvW, hvUW_ne.symm]
  have ha_incl (u : NonTop4) (hu : u ≠ σS) : a (incl u) = g u := by
    have hne := hincl_ne_UW u hu
    have hex : ∃ v : NonTop4, v ≠ σS ∧ incl v = incl u := ⟨u, hu, rfl⟩
    simp only [a, hne.1, hne.2, ite_false, dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [hincl_inj _ _ hspec.1 hu hspec.2]
  have hev0 := congrArg (MvPolynomial.eval a) hClear0
  rw [map_zero, eval_clearDeg2Slot' incl σS αg βg hW_degS a (ha_α ▸ hαp), ha_α, ha_β] at hev0
  have hW0 := (mul_eq_zero.mp hev0).resolve_left (pow_ne_zero 2 hαp)
  have hprof_eq : update (a ∘ incl) σS (-eval p β / eval p α) =
      update g σS (-eval p β / eval p α) := by
    funext u
    by_cases hu : u = σS
    · subst hu; simp
    · simp [update_of_ne hu, ha_incl u hu]
  rw [hprof_eq] at hW0
  have hroot : (-eval p β / eval p α) ∈ q.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot, uniSlice_eval]
    exact hW0
  apply hnotroot _ hroot
  field_simp [hαp]; ring

/-! ## 2. Placement `φ₂` in Class `(A-nc)` → `Λ₁₃` -/

private def inclPhi2Up0 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
    phi2Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 2
  else if u = w3Sub 2 then w2Init 1 2 (by decide)
  else w2Init 2 3 (by decide)

private theorem phi2_lowerA_ne_zero_1234_of_topA [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAS : rename s1Collapse4 (topASub P) ≠ 0)
    (k : Fin 5) (hk : k ≠ 0) :
    rename phi2Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  have hMA := h.multiAffine
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) (pairAlive_y0 h)
  have hA13 : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
    h13Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA h13Collapse_y0_iff h0)
  fin_cases k
  · exact absurd rfl hk
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective hAP
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac phi2_lower_facS2 collEmb_phi2S2_injective hAS
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
      (collEmb_phi2_13_injective 3 (by decide)) hA13
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
      (collEmb_phi2_13_injective 4 (by decide)) hA13

/-- Astra Lemma 7 on `φ₂`, slot `upSlot 0 1` (`y₀`). -/
theorem phi2_clearedUpperW0_y0_ne_zero_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    clearedUpperW P phi2Collapse5 0 (upSlot 0 1) ≠ 0 := by
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  exact clearedUpperW0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
    phi2Collapse5 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (w1Init 1) (w2Init 1 3 (by decide)) (by decide) (by decide) (by decide)
    (edgeY5 0 3 (by decide)) (edgeY5 0 4 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    inclPhi2Up0 (fun u hw ↦ by unfold inclPhi2Up0; rw [dite_eq_left hw])
    (by decide) (by decide) (phi2_lowerA_ne_zero_1234_of_topA h hAS)
    (lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
      (collEmb_phi2_13_injective 3 (by decide)) (h13Alive_y0 h))
    (lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
      (collEmb_phi2_13_injective 4 (by decide)) (h13Alive_y0 h))

/-- Astra Lemma 7 on `φ₂`, slot `upSlot 0 3` (`y₂`). -/
theorem phi2_clearedUpperW0_y2_ne_zero_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    clearedUpperW P phi2Collapse5 0 (upSlot 0 3) ≠ 0 := by
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  exact clearedUpperW0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
    phi2Collapse5 2 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (w1Init 1) (w2Init 1 3 (by decide)) (by decide) (by decide) (by decide)
    (edgeY5 0 1 (by decide)) (edgeY5 0 4 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    inclPhi2Up0 (fun u hw ↦ by unfold inclPhi2Up0; rw [dite_eq_left hw])
    (by decide) (by decide) (phi2_lowerA_ne_zero_1234_of_topA h hAS)
    (lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y0 h))
    (lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
      (collEmb_phi2_13_injective 4 (by decide)) (h13Alive_y0 h))

private theorem phi2_upper1_zero_at_Z2_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      eval (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) (lowerZ P phi2Collapse5 a 2))
        (topASub P) = 0 ∧
      eval (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) (lowerZ P phi2Collapse5 a 2))
        (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  obtain ⟨hΛ23A, hΛ23B⟩ :=
    s1_lambda23_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  set αg := rename (phi2Collapse5 ∘ lowerInitSub 2) α
  set βg := rename (phi2Collapse5 ∘ lowerInitSub 2) β
  have hαg_ne : αg ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (phi2Collapse5 ∘ lowerInitSub 2) (s1ClassAVars : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ s1ClassAVars := hx
      have hy' : y ∈ s1ClassAVars := hy
      revert x y hx' hy' hxy; decide
    exact hα (rename_eq_zero_of_injOn_vars hα_sub hinj h0)
  have hA2_ne : rename phi2Collapse5 (lowerA4 (polyFn P) 2) ≠ 0 :=
    phi2_lowerA_ne_zero_1234_of_topA h hAS 2 (by decide)
  refine ⟨αg * rename phi2Collapse5 (lowerA4 (polyFn P) 2), mul_ne_zero hαg_ne hA2_ne, fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  have hαa : eval a αg ≠ 0 := (mul_ne_zero_iff.mp ha).1
  have hA2a : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) 2) ≠ 0 := by
    have := (mul_ne_zero_iff.mp ha).2; rwa [eval_rename] at this
  have hfac2 (R : MvPolynomial NonTop4 K) :
      rename (phi2Collapse5 ∘ lowerInitSub 2) R =
        rename (phi2Collapse5 ∘ lowerInitSub 2) (rename s1Collapse4 R) := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun u _ ↦ (by decide : ∀ u : NonTop4,
      phi2Collapse5 (lowerInitSub 2 u) = phi2Collapse5 (lowerInitSub 2 (s1Collapse4 u))) u
  have hA2v : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) 2) =
      eval a (rename (phi2Collapse5 ∘ lowerInitSub 2) hS) * eval a αg := by
    have h1 : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) 2) =
        eval a (rename (phi2Collapse5 ∘ lowerInitSub 2) (topASub P)) := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; rfl
    rw [h1, hfac2, hAeq, map_mul, map_mul]
  have hB2v : eval (a ∘ phi2Collapse5) (lowerB4 (polyFn P) 2) =
      eval a (rename (phi2Collapse5 ∘ lowerInitSub 2) hS) * eval a βg := by
    have h1 : eval (a ∘ phi2Collapse5) (lowerB4 (polyFn P) 2) =
        eval a (rename (phi2Collapse5 ∘ lowerInitSub 2) (topBSub P)) := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; rfl
    rw [h1, hfac2, hBeq, map_mul, map_mul]
  have hhSa : eval a (rename (phi2Collapse5 ∘ lowerInitSub 2) hS) ≠ 0 :=
    left_ne_zero_of_mul (hA2v ▸ hA2a)
  have hZ2 : lowerZ P phi2Collapse5 a 2 = -eval a βg / eval a αg := by
    unfold lowerZ; rw [hA2v, hB2v]; field_simp [hhSa, hαa]
  set g := collapseUpperProf P phi2Collapse5 a 1
  have hg_pair : g ∘ pairCollapse23 = g := by
    funext u
    dsimp only [g, comp_apply, collapseUpperProf]
    have hwt : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 ↔
        Cube.weight (Fin.insertNth (1 : Fin 5) true (pairCollapse23 u).1) < 4 := by
      revert u; decide
    by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
    · have hw' := hwt.mp hw
      have hfac : phi2Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ =
          phi2Collapse5 ⟨Fin.insertNth (1 : Fin 5) true (pairCollapse23 u).1, hw'⟩ := by
        revert u hw hw'; decide
      simp only [hw, hw', ↓reduceDIte, hfac]
    · have hw' : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (pairCollapse23 u).1) < 4 :=
        fun h' ↦ hw (hwt.mpr h')
      have hfix : pairCollapse23 u = u := pairCollapse23_fix_upper1 u hw
      simp only [hw, hw', ↓reduceDIte, hfix]
  have hg_y1 : g (w3Sub 1) = lowerZ P phi2Collapse5 a 2 := by
    dsimp only [g, collapseUpperProf]
    have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) < 4 := by decide
    have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2 := by decide
    simp only [hnot, ↓reduceDIte, hm]; rfl
  have hmap23 :
      phi2Collapse5 ⟨Fin.insertNth (1 : Fin 5) true bSub.1, by decide⟩ =
        phi2Collapse5 (lowerInitSub 2 (w1Sub 1)) ∧
      phi2Collapse5 ⟨Fin.insertNth (1 : Fin 5) true (w1Sub 2).1, by decide⟩ =
        phi2Collapse5 (lowerInitSub 2 (w2Sub 1 2 (by decide))) := by decide
  have hg_eval_shift (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ s1ClassAVars) :
      eval g (rename shiftS1ToH23 F) = eval a (rename (phi2Collapse5 ∘ lowerInitSub 2) F) := by
    rw [eval_rename, eval_rename]
    refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
    have hm := hF hv
    simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · simp only [comp_apply, shiftS1ToH23, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true bSub.1) < 4 := by decide
      simp only [hw, ↓reduceDIte]; exact congrArg a hmap23.1
    · have hne : w2Sub 1 2 (by decide) ≠ w1Sub 1 := by decide
      simp only [comp_apply, shiftS1ToH23, hne, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (w1Sub 2).1) < 4 := by decide
      simp only [hw, ↓reduceDIte]; exact congrArg a hmap23.2
  have hg_α : eval g (rename shiftS1ToH23 α) = eval a αg := hg_eval_shift α hα_sub
  have hg_β : eval g (rename shiftS1ToH23 β) = eval a βg := hg_eval_shift β hβ_sub
  have hupd_eq : update (update (g ∘ pairCollapse23) (w3Sub 0)
      (-eval g (rename shiftS1ToH23 β) / eval g (rename shiftS1ToH23 α))) (w3Sub 1)
      (-eval g (rename shiftS1ToH23 β) / eval g (rename shiftS1ToH23 α)) =
      update g (w3Sub 0) (lowerZ P phi2Collapse5 a 2) := by
    rw [hg_pair, hg_α, hg_β, ← hZ2, ← hg_y1, update_comm (by decide : w3Sub 0 ≠ w3Sub 1),
      update_eq_self]
  constructor
  · have h1 := congrArg (MvPolynomial.eval g) hΛ23A
    rw [map_zero, eval_clearTwoSlots pairCollapse23 (by decide) _ _ (hAdeg _) (hAdeg _) g
      (hg_α ▸ hαa), hupd_eq] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (hg_α ▸ hαa))
  · have h1 := congrArg (MvPolynomial.eval g) hΛ23B
    rw [map_zero, eval_clearTwoSlots pairCollapse23 (by decide) _ _ (hBdeg _) (hBdeg _) g
      (hg_α ▸ hαa), hupd_eq] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (hg_α ▸ hαa))

private theorem false_of_phi2_upper1_line_zero' [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
    (hline : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 → ∀ c : K,
      eval (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) c) (topASub P) = 0 ∧
      eval (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) c) (topBSub P) = 0) :
    False := by
  classical
  have hMA := h.multiAffine
  have hF := h13Alive_y1 h
  set k : Fin 2 → Fin 5 := ![3, 4]
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
  have hNC (j : Fin 2) : lowerNC P phi2Collapse5 (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA phi2Collapse5 (k j) (v j) (w3Sub 1) (phi2_sweep_slot j) 0 1]
    refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
    fin_cases j
    · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
        (collEmb_phi2_13_injective 3 (by decide)) hF
    · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
        (collEmb_phi2_13_injective 4 (by decide)) hF
  have hAk (j : Fin 2) : rename phi2Collapse5 (lowerA4 (polyFn P) (k j)) ≠ 0 := by
    have hA13 : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
      h13Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA h13Collapse_y0_iff h0)
    fin_cases j
    · rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
        (collEmb_phi2_13_injective 3 (by decide)) hA13
    · rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
        (collEmb_phi2_13_injective 4 (by decide)) hA13
  have hM : Gopen * (∏ j, rename phi2Collapse5 (lowerA4 (polyFn P) (k j))) *
      (∏ j, lowerNC P phi2Collapse5 (k j) (v j) ((fun _ ↦ 0 : Fin 2 → K) j)
        ((fun _ ↦ 1 : Fin 2 → K) j)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAk j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
  have hFc (c : K) : rename pairCollapse23
      (aeval (subSlot (w3Sub 0) c) (wronskianSub P (w3Sub 1))) = 0 := by
    refine rename_eq_zero_of_sweepN_collapse hMA phi2Collapse5 1 k (by decide) (by decide) v
      phi2_upper1_ne_sweep phi2_sweep_tri pairCollapse23 phi2_upper1_pair_fac
      pairCollapse23_fix_upper1 Gopen (fun _ ↦ 0) (fun _ ↦ 1) hM _ ?_ ?_
    · intro m hm hmk g c'
      rw [eval_subSlot, eval_subSlot]
      rcases fin5_unswept_34_of_one m hm hmk with rfl | rfl
      · rw [upSlot_one_zero, update_idem]
      · rw [upSlot_one_two, update_comm (by decide : w3Sub 1 ≠ w3Sub 0),
          eval_update_wronskianSub_self hMA]
    · intro a ha _
      rw [eval_subSlot]
      obtain ⟨hAc, hBc⟩ := hline a ha c
      refine eval_wronskianSub_eq_zero_of_common_root hMA (w3Sub 1) _
        (update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) c (w3Sub 1)) ?_ ?_
      · rw [update_eq_self]; exact hAc
      · rw [update_eq_self]; exact hBc
  apply pairAlive_y1 h
  show rename pairCollapse23 (wronskianSub P (w3Sub 1)) = 0
  refine MvPolynomial.funext fun g ↦ ?_
  have h1 := congrArg (MvPolynomial.eval g) (hFc ((g ∘ pairCollapse23) (w3Sub 0)))
  rw [eval_rename, eval_subSlot, update_eq_self, map_zero] at h1
  rw [eval_rename, map_zero]
  exact h1

private theorem phi2_prof1_indep_e01 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (a : InitialData 4 K) (t : K) (u : NonTop4) (hu : u ≠ w3Sub 0) :
    collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 u =
      collapseUpperProf P phi2Collapse5 a 1 u := by
  unfold collapseUpperProf
  by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
  · simp only [hw, ↓reduceDIte]
    exact update_of_ne (phi2_upper1_ne_e01 u hw) t a
  · simp only [hw, ↓reduceDIte]
    set m := missCoord (Fin.insertNth (1 : Fin 5) true u.1)
    have hm0 : m ≠ 0 := by
      have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
          v ≠ w3Sub 0 → missCoord (Fin.insertNth (1 : Fin 5) true v.1) ≠ 0 := by decide
      exact this u hw hu
    have hm1 : m ≠ 1 := by
      have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
          missCoord (Fin.insertNth (1 : Fin 5) true v.1) ≠ 1 := by decide
      exact this u hw
    exact lowerZ_update_of_not_mem hMA phi2Collapse5 a m (edgeY5 0 1 (by decide)) t
      (phi2_lower_ne_e01 m hm1 hm0)

set_option maxHeartbeats 1200000 in
/-- **Lower `0` of `φ₂` has nonzero slope in Class `(A-nc)`.** -/
theorem phi2_lowerA0_ne_zero_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0 := by
  classical
  intro hA0
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have hA_succ (j : Fin 4) := phi2_lowerA_ne_zero_1234_of_topA h hAS j.succ (Fin.succ_ne_zero j)
  have hW1 : rename (phi2Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y0 h)
  have hWup0 : clearedUpperW P phi2Collapse5 0 (upSlot 0 1) ≠ 0 :=
    phi2_clearedUpperW0_y0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hA0_eval (a : InitialData 4 K) : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) 0) = 0 := by
    have := congrArg (MvPolynomial.eval a) hA0; rwa [eval_rename, map_zero] at this
  set Gbase : MvPolynomial (InitialVertex 4) K :=
    (∏ j : Fin 4, rename phi2Collapse5 (lowerA4 (polyFn P) j.succ)) *
      rename (phi2Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) *
      clearedUpperW P phi2Collapse5 0 (upSlot 0 1)
  have hGbase_ne : Gbase ≠ 0 := mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_succ j) hW1) hWup0
  have hsplit_base (a : InitialData 4 K) (ha : eval a Gbase ≠ 0) :
      (∀ k : Fin 5, k ≠ 0 → eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) k) ≠ 0) ∧
      eval (a ∘ phi2Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 ∧
      eval (collapseUpperProf P phi2Collapse5 a 0) (wronskianSub P (upSlot 0 1)) ≠ 0 := by
    dsimp only [Gbase] at ha
    rw [map_mul, map_mul, map_prod] at ha
    have hlow (k : Fin 5) (hk0 : k ≠ 0) : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk0
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 j
        (Finset.mem_univ j)
      rwa [eval_rename] at h1
    refine ⟨hlow, ?_, ?_⟩
    · have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2; rwa [eval_rename] at h1
    · have h1 := (mul_ne_zero_iff.mp ha).2
      rw [eval_clearedUpperW hMA phi2Collapse5 0 (upSlot 0 1) a hlow] at h1
      exact right_ne_zero_of_mul h1
  by_cases hB0 : rename phi2Collapse5 (lowerB4 (polyFn P) 0) = 0
  · have hB0_eval (a : InitialData 4 K) : eval (a ∘ phi2Collapse5) (lowerB4 (polyFn P) 0) = 0 := by
      have := congrArg (MvPolynomial.eval a) hB0; rwa [eval_rename, map_zero] at this
    refine false_of_phi2_upper1_line_zero' h Gbase hGbase_ne fun a ha c ↦ ?_
    obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit_base a ha
    refine eq_zero_of_parallel_upper_mover hMA phi2Collapse5 (r₁ := 0) (m := 1) (by decide)
      (edgeY5 0 1 (by decide)) phi2_upper0_ne_e01
      (fun k hk0 hk1 ↦ phi2_lower_ne_e01 k hk1 hk0) (w3Sub 0) phi2_lower1_e01_iff
      (1 : MvPolynomial (InitialVertex 4) K) a (by simp) hlow_a hW1a hWup0a _ _ ?_
    intro t _ hlow_t
    have hc0 := c0_identity_collapse h phi2Collapse5 (j₀ := 0) (i := 1) (by decide)
      (update a (edgeY5 0 1 (by decide)) t) (hA0_eval _) (hB0_eval _)
      (fun j hj0 _ ↦ hlow_t j hj0) c
    rw [upSlot_one_zero] at hc0
    have hupd : update (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
        (w3Sub 0) c = update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0) c := by
      funext u
      by_cases hu : u = w3Sub 0
      · subst hu; rw [update_self, update_self]
      · rw [update_of_ne hu, update_of_ne hu, phi2_prof1_indep_e01 hMA a t u hu]
    rw [hupd] at hc0
    have hEA := eval_upperA4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) 0 hlow_t
    have hEB := eval_upperB4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) 0 hlow_t
    dsimp only at hEA hEB
    change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (upperA4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topASub P) at hEA
    change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (upperB4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topBSub P) at hEB
    rw [hEA, hEB] at hc0
    have hprod_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
    refine mul_left_cancel₀ hprod_ne ?_
    linear_combination hc0
  · obtain ⟨G₂, hG₂, hZ2zero⟩ :=
      phi2_upper1_zero_at_Z2_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
    set Gopen : MvPolynomial (InitialVertex 4) K :=
      Gbase * rename phi2Collapse5 (lowerB4 (polyFn P) 0) * G₂
    have hGopen_ne : Gopen ≠ 0 := mul_ne_zero (mul_ne_zero hGbase_ne hB0) hG₂
    refine false_of_phi2_upper1_line_zero' h Gopen hGopen_ne fun a ha c ↦ ?_
    dsimp only [Gopen] at ha
    rw [map_mul, map_mul, eval_rename] at ha
    obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit_base a (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hB0a : eval (a ∘ phi2Collapse5) (lowerB4 (polyFn P) 0) ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hG2a : eval a G₂ ≠ 0 := (mul_ne_zero_iff.mp ha).2
    have hpderiv :
        eval (collapseUpperProf P phi2Collapse5 a 1) (pderiv (w3Sub 0) (topASub P)) = 0 ∧
        eval (collapseUpperProf P phi2Collapse5 a 1) (pderiv (w3Sub 0) (topBSub P)) = 0 := by
      refine eq_zero_of_parallel_upper_mover hMA phi2Collapse5 (r₁ := 0) (m := 1) (by decide)
        (edgeY5 0 1 (by decide)) phi2_upper0_ne_e01
        (fun k hk0 hk1 ↦ phi2_lower_ne_e01 k hk1 hk0) (w3Sub 0) phi2_lower1_e01_iff
        (rename phi2Collapse5 (lowerB4 (polyFn P) 0)) a (by rwa [eval_rename]) hlow_a hW1a hWup0a
        _ _ ?_
      intro t hB0t hlow_t
      rw [eval_rename] at hB0t
      have hcross := congrArg (MvPolynomial.eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5))
        (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
      rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
      have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) 0 hlow_t
      have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) 0 hlow_t
      dsimp only at hEA0 hEB0
      change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (upperA4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topASub P) at hEA0
      change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (upperB4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topBSub P) at hEB0
      have hEA1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (upperA4 (polyFn P) 1) =
          (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerB4 (polyFn P) 0)) *
            (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
              eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) k)) *
            eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) (topASub P)) := by
        rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperA4 h phi2Collapse5 1, ← upSlot_one_zero]
        exact eval_clearedCollapseUpper_of_lowerA_zero phi2Collapse5 (r := 1) (j₀ := 0) (by decide)
          (topASub P) hAdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
      have hEB1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (upperB4 (polyFn P) 1) =
          (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerB4 (polyFn P) 0)) *
            (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
              eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) k)) *
            eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) (topBSub P)) := by
        rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperB4 h phi2Collapse5 1, ← upSlot_one_zero]
        exact eval_clearedCollapseUpper_of_lowerA_zero phi2Collapse5 (r := 1) (j₀ := 0) (by decide)
          (topBSub P) hBdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
      have hpd_indep (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
          eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) R) =
            eval (collapseUpperProf P phi2Collapse5 a 1) (pderiv (w3Sub 0) R) := by
        have hEq : collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 =
            update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0)
              (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 (w3Sub 0)) := by
          funext u; by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self]
          · rw [update_of_ne hu]; exact phi2_prof1_indep_e01 hMA a t u hu
        rw [hEq]; exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
      rw [hpd_indep _ (hAdeg _)] at hEA1
      rw [hpd_indep _ (hBdeg _)] at hEB1
      rw [hEA0, hEB0, hEA1, hEB1] at hcross
      have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
      have hprod1_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_t k (Finset.mem_erase.mp hk).1
      have hfac_ne := mul_ne_zero hprod0_ne (mul_ne_zero (neg_ne_zero.mpr hB0t) hprod1_ne)
      refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hfac_ne)
      linear_combination -hcross
    obtain ⟨hzA, hzB⟩ := hZ2zero a hG2a
    exact ⟨eval_update_eq_zero_of_pderiv_zero_and_zero (hAdeg _) _ _ hzA hpderiv.1 c,
      eval_update_eq_zero_of_pderiv_zero_and_zero (hBdeg _) _ _ hzB hpderiv.2 c⟩

set_option maxHeartbeats 1200000 in
/-- **Transferred solve on `φ₂` in Class `(A-nc)`:** `B₀ * A₂ = B₂ * A₀` on `φ₂` (`Z₀ = Z₂`). -/
theorem phi2_lower0_solve_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    rename phi2Collapse5 (lowerB4 (polyFn P) 0) * rename phi2Collapse5 (lowerA4 (polyFn P) 2) =
      rename phi2Collapse5 (lowerB4 (polyFn P) 2) * rename phi2Collapse5 (lowerA4 (polyFn P) 0) := by
  classical
  by_contra hne
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hA0_ne := phi2_lowerA0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hA_ne (k : Fin 5) : rename phi2Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hA0_ne
    · exact phi2_lowerA_ne_zero_1234_of_topA h hAS k hk
  obtain ⟨G₂, hG₂, hZ2zero⟩ :=
    phi2_upper1_zero_at_Z2_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  set D02 := rename phi2Collapse5 (lowerB4 (polyFn P) 0) * rename phi2Collapse5 (lowerA4 (polyFn P) 2) -
    rename phi2Collapse5 (lowerB4 (polyFn P) 2) * rename phi2Collapse5 (lowerA4 (polyFn P) 0)
  have hD02_ne : D02 ≠ 0 := sub_ne_zero.mpr hne
  have hW1 : rename (phi2Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y0 h)
  have hWup0 : clearedUpperW P phi2Collapse5 0 (upSlot 0 1) ≠ 0 :=
    phi2_clearedUpperW0_y0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  set Gaux := G₂ * D02 * rename phi2Collapse5 (lowerA4 (polyFn P) 0)
  have hGaux_ne : Gaux ≠ 0 := mul_ne_zero (mul_ne_zero hG₂ hD02_ne) hA0_ne
  set Gtot := (∏ k ∈ Finset.univ.erase (0 : Fin 5), rename phi2Collapse5 (lowerA4 (polyFn P) k)) *
    rename (phi2Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) *
    clearedUpperW P phi2Collapse5 0 (upSlot 0 1) * Gaux
  have hGtot_ne : Gtot ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k) hW1) hWup0) hGaux_ne
  refine false_of_phi2_upper1_line_zero' h Gtot hGtot_ne fun a ha c ↦ ?_
  dsimp only [Gtot] at ha
  rw [map_mul, map_mul, map_mul, map_prod, eval_rename] at ha
  have hlow_a : ∀ k : Fin 5, k ≠ 0 → eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
    intro k hk
    have h1 := Finset.prod_ne_zero_iff.mp
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1 k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    rwa [eval_rename] at h1
  have hW1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
  have hWup0a : eval (collapseUpperProf P phi2Collapse5 a 0) (wronskianSub P (upSlot 0 1)) ≠ 0 := by
    have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    rw [eval_clearedUpperW hMA phi2Collapse5 0 (upSlot 0 1) a hlow_a] at h1
    exact right_ne_zero_of_mul h1
  have hGauxa := (mul_ne_zero_iff.mp ha).2
  have hpderiv :
      eval (collapseUpperProf P phi2Collapse5 a 1) (pderiv (w3Sub 0) (topASub P)) = 0 ∧
      eval (collapseUpperProf P phi2Collapse5 a 1) (pderiv (w3Sub 0) (topBSub P)) = 0 := by
    refine eq_zero_of_parallel_upper_mover hMA phi2Collapse5 (r₁ := 0) (m := 1) (by decide)
      (edgeY5 0 1 (by decide)) phi2_upper0_ne_e01 (fun k hk0 hk1 ↦ phi2_lower_ne_e01 k hk1 hk0)
      (w3Sub 0) phi2_lower1_e01_iff Gaux a hGauxa hlow_a hW1a hWup0a _ _ ?_
    intro t hGauxt hlow_t
    set a' := update a (edgeY5 0 1 (by decide)) t
    dsimp only [Gaux] at hGauxt; rw [map_mul, map_mul] at hGauxt
    have hG2t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxt).1).1
    have hD02t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxt).1).2
    have hA0t : eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) 0) ≠ 0 := by
      have := (mul_ne_zero_iff.mp hGauxt).2; rwa [eval_rename] at this
    have hlow_all (k : Fin 5) : eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      by_cases hk : k = 0
      · exact hk ▸ hA0t
      · exact hlow_t k hk
    have hA2t := hlow_t 2 (by decide)
    have hZ_ne : lowerZ P phi2Collapse5 a' 0 - lowerZ P phi2Collapse5 a' 2 ≠ 0 := by
      intro h0; apply hD02t; dsimp only [D02]
      rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename]
      have hZeq : lowerZ P phi2Collapse5 a' 0 = lowerZ P phi2Collapse5 a' 2 := sub_eq_zero.mp h0
      unfold lowerZ at hZeq
      have h1 := (div_eq_div_iff hA0t hA2t).mp hZeq
      linear_combination -h1
    obtain ⟨hzA, hzB⟩ := hZ2zero a' hG2t
    have hprof1_y0 : collapseUpperProf P phi2Collapse5 a' 1 (w3Sub 0) = lowerZ P phi2Collapse5 a' 0 := by
      unfold collapseUpperProf
      have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4 := by decide
      have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
      simp only [hnot, ↓reduceDIte, hm]; rfl
    have hlin_fac (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1)
        (hz : eval (update (collapseUpperProf P phi2Collapse5 a' 1) (w3Sub 0)
          (lowerZ P phi2Collapse5 a' 2)) R = 0) :
        eval (collapseUpperProf P phi2Collapse5 a' 1) R =
          (lowerZ P phi2Collapse5 a' 0 - lowerZ P phi2Collapse5 a' 2) *
            eval (collapseUpperProf P phi2Collapse5 a 1) (pderiv (w3Sub 0) R) := by
      have h1 := eval_update_of_degreeOf_le_one hR (collapseUpperProf P phi2Collapse5 a' 1)
        (lowerZ P phi2Collapse5 a' 0)
      rw [← hprof1_y0, update_eq_self] at h1
      have h2 := eval_update_of_degreeOf_le_one hR (collapseUpperProf P phi2Collapse5 a' 1)
        (lowerZ P phi2Collapse5 a' 2)
      rw [hz] at h2
      have hpd_eq : eval (collapseUpperProf P phi2Collapse5 a' 1) (pderiv (w3Sub 0) R) =
          eval (collapseUpperProf P phi2Collapse5 a 1) (pderiv (w3Sub 0) R) := by
        have hEq : collapseUpperProf P phi2Collapse5 a' 1 =
            update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0)
              (collapseUpperProf P phi2Collapse5 a' 1 (w3Sub 0)) := by
          funext u; by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self]
          · rw [update_of_ne hu]; exact phi2_prof1_indep_e01 hMA a t u hu
        rw [hEq]; exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
      rw [hprof1_y0, hpd_eq] at h1; rw [hpd_eq] at h2
      linear_combination h1 - h2
    have hcross := congrArg (MvPolynomial.eval (a' ∘ phi2Collapse5))
      (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
    rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
    have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi2Collapse5) 0 (fun k _ ↦ hlow_all k)
    have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi2Collapse5) 0 (fun k _ ↦ hlow_all k)
    have hEA1 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi2Collapse5) 1 (fun k _ ↦ hlow_all k)
    have hEB1 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi2Collapse5) 1 (fun k _ ↦ hlow_all k)
    dsimp only at hEA0 hEB0 hEA1 hEB1
    change eval (a' ∘ phi2Collapse5) (upperA4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi2Collapse5 a' 0) (topASub P) at hEA0
    change eval (a' ∘ phi2Collapse5) (upperB4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi2Collapse5 a' 0) (topBSub P) at hEB0
    change eval (a' ∘ phi2Collapse5) (upperA4 (polyFn P) 1) =
      (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi2Collapse5 a' 1) (topASub P) at hEA1
    change eval (a' ∘ phi2Collapse5) (upperB4 (polyFn P) 1) =
      (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi2Collapse5 a' 1) (topBSub P) at hEB1
    rw [hlin_fac _ (hAdeg _) hzA] at hEA1
    rw [hlin_fac _ (hBdeg _) hzB] at hEB1
    rw [hEA0, hEB0, hEA1, hEB1] at hcross
    have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all j
    have hprod1_ne : (∏ j ∈ Finset.univ.erase (1 : Fin 5),
        eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all j
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hprod0_ne hprod1_ne) hZ_ne) ?_
    linear_combination -hcross
  have hG2a : eval a G₂ ≠ 0 := by
    dsimp only [Gaux] at hGauxa; rw [map_mul, map_mul] at hGauxa
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxa).1).1
  obtain ⟨hzA, hzB⟩ := hZ2zero a hG2a
  exact ⟨eval_update_eq_zero_of_pderiv_zero_and_zero (hAdeg _) _ _ hzA hpderiv.1 c,
    eval_update_eq_zero_of_pderiv_zero_and_zero (hBdeg _) _ _ hzB hpderiv.2 c⟩

private def inclPhi2Up3 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4 then
    phi2Collapse5 ⟨Fin.insertNth 3 true u.1, hw⟩
  else if u = w3Sub 0 then w1Init 0
  else if u = w3Sub 1 then w1Init 2
  else if u = w3Sub 2 then w2Init 0 1 (by decide)
  else w2Init 0 2 (by decide)

private def projPhi2Up3 (w : InitialVertex 4) : NonTop4 :=
  if w = w1Init 1 then bSub
  else if w = w2Init 0 3 (by decide) then w1Sub 0
  else if w = w2Init 1 3 (by decide) then w1Sub 1
  else if w = w2Init 2 3 (by decide) then w1Sub 2
  else if w = edgeY5 2 4 (by decide) then w2Sub 0 1 (by decide)
  else if w = edgeY5 1 4 (by decide) then w2Sub 0 2 (by decide)
  else if w = edgeY5 1 2 (by decide) then w2Sub 0 3 (by decide)
  else if w = edgeY5 0 4 (by decide) then w2Sub 1 2 (by decide)
  else if w = edgeY5 0 2 (by decide) then w2Sub 1 3 (by decide)
  else if w = edgeY5 0 1 (by decide) then w2Sub 2 3 (by decide)
  else if w = w1Init 0 then w3Sub 0
  else if w = w1Init 2 then w3Sub 1
  else if w = w2Init 0 1 (by decide) then w3Sub 2
  else if w = w2Init 0 2 (by decide) then w3Sub 3
  else bSub

private theorem projPhi2Up3_incl : ∀ u : NonTop4, projPhi2Up3 (inclPhi2Up3 u) = h13Collapse u := by
  decide

private theorem projPhi2Up3_lower2 : ∀ v ∈ s1ClassAVars,
    projPhi2Up3 (phi2Collapse5 (lowerInitSub 2 v)) = shiftS1ToH13 v := by decide

set_option maxHeartbeats 1200000 in
/-- **Proposition A3' (`Λ₁₃` in Class `(A-nc)`):** `P` vanishes identically on
`Λ₁₃ = H₁₃ ∩ {y₀ = y₂ = f(b, u₁)}`, over any infinite field of arbitrary characteristic. -/
theorem s1_lambda13_clearTwoSlots_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0 ∧
    clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hA0_ne := phi2_lowerA0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hA_ne (k : Fin 5) : rename phi2Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hA0_ne
    · exact phi2_lowerA_ne_zero_1234_of_topA h hAS k hk
  have hZ02 := phi2_lower0_solve_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hW3 : rename (phi2Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
      (collEmb_phi2_13_injective 3 (by decide)) (h13Alive_y0 h)
  have hWup0 : clearedUpperW P phi2Collapse5 0 (upSlot 0 3) ≠ 0 :=
    phi2_clearedUpperW0_y2_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  -- Step 1: Upper `3` of `φ₂` is degenerate (moving `edgeY5 0 3` keeps upper `3` fixed via `Z₀ = Z₂`)
  have hdeg3 : clearedCollapseUpper P phi2Collapse5 3 (topASub P) = 0 ∧
      clearedCollapseUpper P phi2Collapse5 3 (topBSub P) = 0 := by
    set e03 := edgeY5 0 3 (by decide)
    have hup0_ne : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
        phi2Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e03 := by decide
    have hup3_ne : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4),
        phi2Collapse5 ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ e03 := by decide
    have hlow_ne : ∀ k : Fin 5, k ≠ 3 → k ≠ 0 → ∀ u : NonTop4,
        phi2Collapse5 (lowerInitSub k u) ≠ e03 := by decide
    have hlow3_iff : ∀ u : NonTop4, phi2Collapse5 (lowerInitSub 3 u) = e03 ↔ u = w3Sub 0 := by decide
    set Gopen : MvPolynomial (InitialVertex 4) K :=
      (∏ k : Fin 5, rename phi2Collapse5 (lowerA4 (polyFn P) k)) *
        rename (phi2Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) *
        clearedUpperW P phi2Collapse5 0 (upSlot 0 3)
    have hGopen_ne : Gopen ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k) hW3) hWup0
    have hprof3_indep (a : InitialData 4 K) (t : K)
        (hA0a : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) 0) ≠ 0)
        (hA2a : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) 2) ≠ 0)
        (hA0t : eval (update a e03 t ∘ phi2Collapse5) (lowerA4 (polyFn P) 0) ≠ 0) :
        collapseUpperProf P phi2Collapse5 (update a e03 t) 3 = collapseUpperProf P phi2Collapse5 a 3 := by
      have hcomp_m (m : Fin 5) (hm0 : m ≠ 0) (hm3 : m ≠ 3) :
          (update a e03 t ∘ phi2Collapse5) ∘ lowerInitSub m = (a ∘ phi2Collapse5) ∘ lowerInitSub m := by
        funext w; exact update_of_ne (hlow_ne m hm3 hm0 w) t a
      have hZ_eq (m : Fin 5) (hm0 : m ≠ 0) (hm3 : m ≠ 3) :
          lowerZ P phi2Collapse5 (update a e03 t) m = lowerZ P phi2Collapse5 a m := by
        unfold lowerZ
        rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
          eval_rename, eval_rename, eval_rename, eval_rename, hcomp_m m hm0 hm3]
      have hA2t : eval (update a e03 t ∘ phi2Collapse5) (lowerA4 (polyFn P) 2) ≠ 0 := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp_m 2 (by decide) (by decide),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hA2a
      have hZ0_eq (b : InitialData 4 K) (h0 : eval (b ∘ phi2Collapse5) (lowerA4 (polyFn P) 0) ≠ 0)
          (h2 : eval (b ∘ phi2Collapse5) (lowerA4 (polyFn P) 2) ≠ 0) :
          lowerZ P phi2Collapse5 b 0 = lowerZ P phi2Collapse5 b 2 := by
        have hev := congrArg (MvPolynomial.eval b) hZ02
        rw [map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hev
        unfold lowerZ; field_simp [h0, h2]; linear_combination -hev
      funext u; unfold collapseUpperProf
      by_cases hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4
      · simp only [hw, ↓reduceDIte]; exact update_of_ne (hup3_ne u hw) t a
      · simp only [hw, ↓reduceDIte]
        set m := missCoord (Fin.insertNth (3 : Fin 5) true u.1)
        have hm3 : m ≠ 3 := by
          have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4 →
              missCoord (Fin.insertNth (3 : Fin 5) true v.1) ≠ 3 := by decide
          exact this u hw
        change lowerZ P phi2Collapse5 (update a e03 t) m = lowerZ P phi2Collapse5 a m
        by_cases hm0 : m = 0
        · rw [hm0, hZ0_eq _ hA0t hA2t, hZ0_eq _ hA0a hA2a, hZ_eq 2 (by decide) (by decide)]
        · exact hZ_eq m hm0 hm3
    have hpt (a : InitialData 4 K) (ha : eval a Gopen ≠ 0) :
        eval (collapseUpperProf P phi2Collapse5 a 3) (topASub P) = 0 ∧
        eval (collapseUpperProf P phi2Collapse5 a 3) (topBSub P) = 0 := by
      dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_prod, eval_rename] at ha
      have hlow_all (k : Fin 5) : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
          (Finset.mem_univ k)
        rwa [eval_rename] at h1
      have hW3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have hWup0a : eval (collapseUpperProf P phi2Collapse5 a 0) (wronskianSub P (upSlot 0 3)) ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp ha).2
        rw [eval_clearedUpperW hMA phi2Collapse5 0 (upSlot 0 3) a (fun k _ ↦ hlow_all k)] at h1
        exact right_ne_zero_of_mul h1
      refine eq_zero_of_parallel_upper_mover hMA phi2Collapse5 (r₁ := 0) (m := 3) (by decide)
        e03 hup0_ne (fun k hk0 hk3 ↦ hlow_ne k hk3 hk0) (w3Sub 0) hlow3_iff
        (rename phi2Collapse5 (lowerA4 (polyFn P) 0)) a
        (by rw [eval_rename]; exact hlow_all 0) (fun k _ ↦ hlow_all k) hW3a hWup0a _ _ ?_
      intro t hA0t hlow_t
      rw [eval_rename] at hA0t
      set a' := update a e03 t
      have hlow_all' (k : Fin 5) : eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        by_cases hk : k = 0
        · exact hk ▸ hA0t
        · exact hlow_t k hk
      have hcross := congrArg (MvPolynomial.eval (a' ∘ phi2Collapse5))
        (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 3)
      rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
      have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi2Collapse5) 0 (fun k _ ↦ hlow_all' k)
      have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi2Collapse5) 0 (fun k _ ↦ hlow_all' k)
      have hEA3 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi2Collapse5) 3 (fun k _ ↦ hlow_all' k)
      have hEB3 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi2Collapse5) 3 (fun k _ ↦ hlow_all' k)
      dsimp only at hEA0 hEB0 hEA3 hEB3
      change eval (a' ∘ phi2Collapse5) (upperA4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P phi2Collapse5 a' 0) (topASub P) at hEA0
      change eval (a' ∘ phi2Collapse5) (upperB4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P phi2Collapse5 a' 0) (topBSub P) at hEB0
      change eval (a' ∘ phi2Collapse5) (upperA4 (polyFn P) 3) =
        (∏ j ∈ Finset.univ.erase (3 : Fin 5), eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P phi2Collapse5 a' 3) (topASub P) at hEA3
      change eval (a' ∘ phi2Collapse5) (upperB4 (polyFn P) 3) =
        (∏ j ∈ Finset.univ.erase (3 : Fin 5), eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P phi2Collapse5 a' 3) (topBSub P) at hEB3
      rw [hprof3_indep a t (hlow_all 0) (hlow_all 2) hA0t] at hEA3 hEB3
      rw [hEA0, hEB0, hEA3, hEB3] at hcross
      have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all' j
      have hprod3_ne : (∏ j ∈ Finset.univ.erase (3 : Fin 5),
          eval (a' ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all' j
      refine mul_left_cancel₀ (mul_ne_zero hprod0_ne hprod3_ne) ?_
      linear_combination -hcross
    constructor
    · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
      have hlow_all (k : Fin 5) : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_prod] at ha
        have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
          (Finset.mem_univ k)
        rwa [eval_rename] at h1
      rw [eval_clearedCollapseUpper phi2Collapse5 3 (topASub P) hAdeg a hlow_all, (hpt a ha).1, mul_zero]
    · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
      have hlow_all (k : Fin 5) : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_prod] at ha
        have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
          (Finset.mem_univ k)
        rwa [eval_rename] at h1
      rw [eval_clearedCollapseUpper phi2Collapse5 3 (topBSub P) hBdeg a hlow_all, (hpt a ha).2, mul_zero]
  -- Step 2: Sweep `Z₁, Z₄` on upper `3` and apply `clearTwoSlots_eq_zero_of_s1_pointwise` + `projPhi2Up3`
  set k : Fin 2 → Fin 5 := ![1, 4]
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 1 3 (by decide), edgeY5 3 4 (by decide)]
  set s : Fin 2 → NonTop4 := ![w3Sub 2, w3Sub 3]
  set Gopen : MvPolynomial (InitialVertex 4) K :=
    ∏ m : Fin 5, rename phi2Collapse5 (lowerA4 (polyFn P) m) with hGopen
  have hGopen_ne : Gopen ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m
  have hNC (j : Fin 2) : lowerNC P phi2Collapse5 (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA phi2Collapse5 (k j) (v j) (s j) (phi2_upper3_sweep_slot j) 0 1]
    refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
    fin_cases j
    · exact lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y2 h)
    · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
        (collEmb_phi2_13_injective 4 (by decide)) (h13Alive_y3 h)
  have hvan (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (hcl : clearedCollapseUpper P phi2Collapse5 3 R = 0) :
      ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
        (∀ j, eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) (k j)) ≠ 0) →
        eval (collapseUpperProf P phi2Collapse5 a 3) R = 0 := by
    intro a hG _
    have hlow : ∀ m : Fin 5, eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      intro m
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [hGopen, map_prod] at hG) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have h2 := eval_clearedCollapseUpper phi2Collapse5 3 R hR a hlow
    rw [hcl, map_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m)
  set Gsw := Gopen * (∏ j, rename phi2Collapse5 (lowerA4 (polyFn P) (k j))) *
    (∏ j, lowerNC P phi2Collapse5 (k j) (v j) 0 1)
  have hGsw_ne : Gsw ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_ne (k j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
  have hαg_ne : rename (phi2Collapse5 ∘ lowerInitSub 2) α ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (phi2Collapse5 ∘ lowerInitSub 2) (s1ClassAVars : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ s1ClassAVars := hx; have hy' : y ∈ s1ClassAVars := hy
      revert x y hx' hy' hxy; decide
    exact hα (rename_eq_zero_of_injOn_vars hα_sub hinj h0)
  have hpt3 : ∀ a : InitialData 4 K, eval a Gsw ≠ 0 →
      lowerZ P phi2Collapse5 a 0 = lowerZ P phi2Collapse5 a 2 ∧
      ∀ z : Fin 5 → K, z 2 = lowerZ P phi2Collapse5 a 2 → z 0 = lowerZ P phi2Collapse5 a 0 →
        eval (sweepProf phi2Collapse5 a 3 z) (topASub P) = 0 ∧
        eval (sweepProf phi2Collapse5 a 3 z) (topBSub P) = 0 := by
    intro a ha
    have hGopen_a : eval a Gopen ≠ 0 := by
      dsimp only [Gsw] at ha; rw [map_mul, map_mul] at ha
      exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hlow_a (m : Fin 5) : eval (a ∘ phi2Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [hGopen, map_prod] at hGopen_a) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have hZeq : lowerZ P phi2Collapse5 a 0 = lowerZ P phi2Collapse5 a 2 := by
      have hev := congrArg (MvPolynomial.eval a) hZ02
      rw [map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hev
      unfold lowerZ; field_simp [hlow_a 0, hlow_a 2]; linear_combination -hev
    refine ⟨hZeq, fun z hz2 hz0 ↦ ?_⟩
    have hzf : ∀ m : Fin 5, m ≠ 3 → (∀ j, k j ≠ m) → z m = lowerZ P phi2Collapse5 a m := by
      intro m hm hmk
      rcases fin5_unswept_14_of_three m hm hmk with rfl | rfl
      · exact hz0
      · exact hz2
    exact ⟨eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi2Collapse5 3 k (by decide) (by decide) v
        phi2_upper3_ne_sweep phi2_upper3_sweep_tri phi2_upper3_sweep_fixed Gopen (fun _ ↦ 0)
        (fun _ ↦ 1) (topASub P) (hvan _ hAdeg hdeg3.1) a ha z hzf,
      eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi2Collapse5 3 k (by decide) (by decide) v
        phi2_upper3_ne_sweep phi2_upper3_sweep_tri phi2_upper3_sweep_fixed Gopen (fun _ ↦ 0)
        (fun _ ↦ 1) (topBSub P) (hvan _ hBdeg hdeg3.2) a ha z hzf⟩
  obtain ⟨hCA, hCB⟩ := clearTwoSlots_eq_zero_of_s1_pointwise hMA hhS hα hAeq hBeq
    phi2Collapse5 3 2 0 (by decide) (by decide) (by decide)
    (by decide) (hA_ne 2) hαg_ne inclPhi2Up3
    (fun u hw ↦ by unfold inclPhi2Up3; rw [dite_eq_left hw]) Gsw hGsw_ne hpt3
  have hu32 : upSlot 3 2 = w3Sub 2 := by decide
  have hu30 : upSlot 3 0 = w3Sub 0 := by decide
  rw [hu32, hu30, clearTwoSlots_comm _ _ _ (by decide)] at hCA hCB
  have hprojA := congrArg (rename projPhi2Up3) hCA
  have hprojB := congrArg (rename projPhi2Up3) hCB
  rw [map_zero, rename_clearTwoSlots] at hprojA hprojB
  have hcomp_incl : projPhi2Up3 ∘ inclPhi2Up3 = h13Collapse := funext projPhi2Up3_incl
  have hproj_α : rename projPhi2Up3 (rename (phi2Collapse5 ∘ lowerInitSub 2) α) =
      rename shiftS1ToH13 α := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun u hu ↦ projPhi2Up3_lower2 u (hα_sub hu)
  have hproj_β : rename projPhi2Up3 (rename (phi2Collapse5 ∘ lowerInitSub 2) β) =
      rename shiftS1ToH13 β := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun u hu ↦ projPhi2Up3_lower2 u (hβ_sub hu)
  rw [hcomp_incl, hproj_α, hproj_β] at hprojA hprojB
  exact ⟨hprojA, hprojB⟩

/-! ## 3. Placement `φ₃` in Class `(A-nc)` → `Λ₁₂` -/

private def inclPhi3Up0 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
    phi3Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 3
  else if u = w3Sub 2 then w2Init 1 3 (by decide)
  else w2Init 2 3 (by decide)

private theorem phi3_lowerA_ne_zero_1234_of_topA [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAS : rename s1Collapse4 (topASub P) ≠ 0)
    (k : Fin 5) (hk : k ≠ 0) :
    rename phi3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  have hMA := h.multiAffine
  have hA13 : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
    h13Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA h13Collapse_y0_iff h0)
  have hA12 : rename h12Collapse (topASub P) ≠ 0 := fun h0 ↦
    h12Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  fin_cases k
  · exact absurd rfl hk
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
      (collEmb_phi3_13_injective 1 (Or.inl rfl)) hA13
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl))
      (collEmb_phi3_13_injective 2 (Or.inr rfl)) hA13
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac phi3_lower_facS3 collEmb_phi3_S3_injective hAS
  · rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective hA12

/-- Astra Lemma 7 on `φ₃`, slot `upSlot 0 1` (`y₀`). -/
theorem phi3_clearedUpperW0_y0_ne_zero_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    clearedUpperW P phi3Collapse5 0 (upSlot 0 1) ≠ 0 := by
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  exact clearedUpperW0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
    phi3Collapse5 3 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide)
    phi3_lower3_facS_id (w1Init 1) (w2Init 1 2 (by decide)) (by decide) (by decide) (by decide)
    (edgeY5 0 2 (by decide)) (edgeY5 0 4 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    inclPhi3Up0 (fun u hw ↦ by unfold inclPhi3Up0; rw [dite_eq_left hw])
    (by decide) (by decide) (phi3_lowerA_ne_zero_1234_of_topA h hAS)
    (lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl))
      (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y0 h))
    (lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective (h12Alive_y0 h))

/-- Astra Lemma 7 on `φ₃`, slot `upSlot 0 4` (`y₃`). -/
theorem phi3_clearedUpperW0_y3_ne_zero_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    clearedUpperW P phi3Collapse5 0 (upSlot 0 4) ≠ 0 := by
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  exact clearedUpperW0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
    phi3Collapse5 3 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    phi3_lower3_facS_id (w1Init 1) (w2Init 1 2 (by decide)) (by decide) (by decide) (by decide)
    (edgeY5 0 1 (by decide)) (edgeY5 0 2 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    inclPhi3Up0 (fun u hw ↦ by unfold inclPhi3Up0; rw [dite_eq_left hw])
    (by decide) (by decide) (phi3_lowerA_ne_zero_1234_of_topA h hAS)
    (lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
      (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y0 h))
    (lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl))
      (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y0 h))

private theorem phi3_upper1_zero_at_Z3_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      eval (update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) (lowerZ P phi3Collapse5 a 3))
        (topASub P) = 0 ∧
      eval (update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) (lowerZ P phi3Collapse5 a 3))
        (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  obtain ⟨hΛ13A, hΛ13B⟩ :=
    s1_lambda13_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  set αg := rename (phi3Collapse5 ∘ lowerInitSub 3) α
  set βg := rename (phi3Collapse5 ∘ lowerInitSub 3) β
  have hαg_ne : αg ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (phi3Collapse5 ∘ lowerInitSub 3) (s1ClassAVars : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ s1ClassAVars := hx; have hy' : y ∈ s1ClassAVars := hy
      revert x y hx' hy' hxy; decide
    exact hα (rename_eq_zero_of_injOn_vars hα_sub hinj h0)
  have hA3_ne : rename phi3Collapse5 (lowerA4 (polyFn P) 3) ≠ 0 :=
    phi3_lowerA_ne_zero_1234_of_topA h hAS 3 (by decide)
  refine ⟨αg * rename phi3Collapse5 (lowerA4 (polyFn P) 3), mul_ne_zero hαg_ne hA3_ne, fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  have hαa : eval a αg ≠ 0 := (mul_ne_zero_iff.mp ha).1
  have hA3a : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) ≠ 0 := by
    have := (mul_ne_zero_iff.mp ha).2; rwa [eval_rename] at this
  have hfac3 (R : MvPolynomial NonTop4 K) :
      rename (phi3Collapse5 ∘ lowerInitSub 3) R =
        rename (phi3Collapse5 ∘ lowerInitSub 3) (rename s1Collapse4 R) := by
    rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ phi3_lower3_facS_id u
  have hA3v : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) =
      eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) hS) * eval a αg := by
    have h1 : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) =
        eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) (topASub P)) := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; rfl
    rw [h1, hfac3, hAeq, map_mul, map_mul]
  have hB3v : eval (a ∘ phi3Collapse5) (lowerB4 (polyFn P) 3) =
      eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) hS) * eval a βg := by
    have h1 : eval (a ∘ phi3Collapse5) (lowerB4 (polyFn P) 3) =
        eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) (topBSub P)) := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; rfl
    rw [h1, hfac3, hBeq, map_mul, map_mul]
  have hhSa : eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) hS) ≠ 0 :=
    left_ne_zero_of_mul (hA3v ▸ hA3a)
  have hZ3 : lowerZ P phi3Collapse5 a 3 = -eval a βg / eval a αg := by
    unfold lowerZ; rw [hA3v, hB3v]; field_simp [hhSa, hαa]
  set g := collapseUpperProf P phi3Collapse5 a 1
  have hg_h13 : g ∘ h13Collapse = g := by
    funext u; dsimp only [g, comp_apply, collapseUpperProf]
    by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
    · have hw' := (phi3_upper1_h13_wt u).mp hw
      simp only [hw, hw', ↓reduceDIte, phi3_upper1_h13_fac u hw hw']
    · have hw' : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (h13Collapse u).1) < 4 := fun h' ↦
        hw ((phi3_upper1_h13_wt u).mpr h')
      simp only [hw, hw', ↓reduceDIte, phi3_upper1_h13_w3 u hw]
  have hg_y2 : g (w3Sub 2) = lowerZ P phi3Collapse5 a 3 := by
    dsimp only [g, collapseUpperProf]
    have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) < 4 := by decide
    have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3 := by decide
    simp only [hnot, ↓reduceDIte, hm]; rfl
  have hmap13 :
      phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true bSub.1, by decide⟩ =
        phi3Collapse5 (lowerInitSub 3 (w1Sub 1)) ∧
      phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true (w1Sub 1).1, by decide⟩ =
        phi3Collapse5 (lowerInitSub 3 (w2Sub 1 2 (by decide))) := by decide
  have hg_eval_shift (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ s1ClassAVars) :
      eval g (rename shiftS1ToH13 F) = eval a (rename (phi3Collapse5 ∘ lowerInitSub 3) F) := by
    rw [eval_rename, eval_rename]
    refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
    have hm := hF hv
    simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · simp only [comp_apply, shiftS1ToH13, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true bSub.1) < 4 := by decide
      simp only [hw, ↓reduceDIte]; exact congrArg a hmap13.1
    · have hne : w2Sub 1 2 (by decide) ≠ w1Sub 1 := by decide
      simp only [comp_apply, shiftS1ToH13, hne, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (w1Sub 1).1) < 4 := by decide
      simp only [hw, ↓reduceDIte]; exact congrArg a hmap13.2
  have hg_α : eval g (rename shiftS1ToH13 α) = eval a αg := hg_eval_shift α hα_sub
  have hg_β : eval g (rename shiftS1ToH13 β) = eval a βg := hg_eval_shift β hβ_sub
  have hupd_eq : update (update (g ∘ h13Collapse) (w3Sub 0)
      (-eval g (rename shiftS1ToH13 β) / eval g (rename shiftS1ToH13 α))) (w3Sub 2)
      (-eval g (rename shiftS1ToH13 β) / eval g (rename shiftS1ToH13 α)) =
      update g (w3Sub 0) (lowerZ P phi3Collapse5 a 3) := by
    rw [hg_h13, hg_α, hg_β, ← hZ3, ← hg_y2, update_comm (by decide : w3Sub 0 ≠ w3Sub 2),
      update_eq_self]
  constructor
  · have h1 := congrArg (MvPolynomial.eval g) hΛ13A
    rw [map_zero, eval_clearTwoSlots h13Collapse (by decide) _ _ (hAdeg _) (hAdeg _) g
      (hg_α ▸ hαa), hupd_eq] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (hg_α ▸ hαa))
  · have h1 := congrArg (MvPolynomial.eval g) hΛ13B
    rw [map_zero, eval_clearTwoSlots h13Collapse (by decide) _ _ (hBdeg _) (hBdeg _) g
      (hg_α ▸ hαa), hupd_eq] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (hg_α ▸ hαa))

private theorem false_of_phi3_upper1_line_zero' [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAS : rename s1Collapse4 (topASub P) ≠ 0)
    (G : MvPolynomial (InitialVertex 4) K) (hG : G ≠ 0)
    (hline : ∀ a : InitialData 4 K, eval a G ≠ 0 → ∀ c : K,
      eval (update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) c) (topASub P) = 0 ∧
      eval (update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) c) (topBSub P) = 0) :
    False := by
  classical
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  set k : Fin 2 → Fin 5 := ![2, 4]
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 1 2 (by decide), edgeY5 1 4 (by decide)]
  have hA_k (j : Fin 2) : rename phi3Collapse5 (lowerA4 (polyFn P) (k j)) ≠ 0 :=
    phi3_lowerA_ne_zero_1234_of_topA h hAS (k j) (by fin_cases j <;> decide)
  have hNC (j : Fin 2) : lowerNC P phi3Collapse5 (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA phi3Collapse5 (k j) (v j) (w3Sub 1) (phi3_upper1_sweep_slot j) 0 1]
    refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
    fin_cases j
    · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl))
        (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y1 h)
    · exact lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective (h12Alive_y1 h)
  have hW_c (c : K) (a : InitialData 4 K) (ha : eval a G ≠ 0) :
      eval (collapseUpperProf P phi3Collapse5 a 1)
        (aeval (fun w ↦ if w = w3Sub 0 then C c else X w) (wronskianSub P (w3Sub 2))) = 0 := by
    obtain ⟨hAc, hBc⟩ := hline a ha c
    set g := collapseUpperProf P phi3Collapse5 a 1
    have hsub_ev : (fun w ↦ eval g (if w = w3Sub 0 then (C c : MvPolynomial NonTop4 K) else X w)) =
        update g (w3Sub 0) c := by
      funext w; by_cases hw : w = w3Sub 0
      · subst hw; simp
      · simp [hw]
    rw [eval_aeval_eq, hsub_ev, wronskianSub, map_sub, map_mul, map_mul, hAc, hBc]; ring
  set Gtot := G * (∏ j : Fin 2, rename phi3Collapse5 (lowerA4 (polyFn P) (k j))) *
    (∏ j : Fin 2, lowerNC P phi3Collapse5 (k j) (v j) 0 1)
  have hGtot_ne : Gtot ≠ 0 :=
    mul_ne_zero (mul_ne_zero hG (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_k j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
  have hsw_all (a : InitialData 4 K) (ha : eval a Gtot ≠ 0) (c : K) (z : Fin 5 → K)
      (hz0 : z 0 = lowerZ P phi3Collapse5 a 0) (hz3 : z 3 = lowerZ P phi3Collapse5 a 3) :
      eval (update (sweepProf phi3Collapse5 a 1 z) (w3Sub 0) c) (wronskianSub P (w3Sub 2)) = 0 := by
    have hzf : ∀ m : Fin 5, m ≠ 1 → (∀ j, k j ≠ m) → z m = lowerZ P phi3Collapse5 a m := by
      intro m hm hmk
      have h03 : m = 0 ∨ m = 3 := by revert m hm hmk; decide
      rcases h03 with rfl | rfl
      · exact hz0
      · exact hz3
    have h1 := eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi3Collapse5 1 k (by decide) (by decide)
      v phi3_upper1_ne_sweep phi3_upper1_sweep_tri phi3_upper1_sweep_fixed G
      (fun _ ↦ 0) (fun _ ↦ 1)
      (aeval (fun w ↦ if w = w3Sub 0 then C c else X w) (wronskianSub P (w3Sub 2)))
      (fun a' ha' _ ↦ hW_c c a' ha') a ha z hzf
    rw [eval_aeval_eq] at h1
    have hsub : (fun w ↦ eval (sweepProf phi3Collapse5 a 1 z)
        (if w = w3Sub 0 then (C c : MvPolynomial NonTop4 K) else X w)) =
        update (sweepProf phi3Collapse5 a 1 z) (w3Sub 0) c := by
      funext w; by_cases hw : w = w3Sub 0
      · subst hw; simp
      · simp [hw]
    rwa [hsub] at h1
  let incl1 : NonTop4 → InitialVertex 4 := fun u ↦
    if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
      phi3Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩
    else if u = w3Sub 0 then w1Init 0
    else if u = w3Sub 1 then w1Init 3
    else if u = w3Sub 2 then w2Init 0 2 (by decide)
    else w2Init 0 3 (by decide)
  have hren0 : rename incl1 (wronskianSub P (w3Sub 2)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGtot_ne fun a ha ↦ ?_
    rw [eval_rename]
    let z : Fin 5 → K := fun m ↦
      if m = 0 then lowerZ P phi3Collapse5 a 0
      else if m = 3 then lowerZ P phi3Collapse5 a 3
      else if m = 2 then a (incl1 (w3Sub 1))
      else a (incl1 (w3Sub 3))
    have h0 := hsw_all a ha (a (incl1 (w3Sub 0))) z (by simp [z]) (by simp [z])
    have heq_on (x : K) :
        update (a ∘ incl1) (w3Sub 2) x =
          update (update (sweepProf phi3Collapse5 a 1 z) (w3Sub 0) (a (incl1 (w3Sub 0)))) (w3Sub 2) x := by
      funext u
      by_cases hu2 : u = w3Sub 2
      · subst hu2; rw [update_self, update_self]
      · rw [update_of_ne hu2, update_of_ne hu2]
        by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
        · have hu0 : u ≠ w3Sub 0 := fun he ↦ by subst he; revert hw; decide
          rw [update_of_ne hu0]; unfold sweepProf; simp only [hw, ↓reduceDIte, comp_apply, incl1]
        · have hcase : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
              v ≠ w3Sub 2 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 3 := by decide
          rcases hcase u hw hu2 with rfl | rfl | rfl
          · rw [update_self]; rfl
          · rw [update_of_ne (by decide)]; unfold sweepProf
            have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) < 4 := by decide
            have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2 := by decide
            simp only [hnot, ↓reduceDIte, hm, z]; rfl
          · rw [update_of_ne (by decide)]; unfold sweepProf
            have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4 := by decide
            have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4 := by decide
            simp only [hnot, ↓reduceDIte, hm, z]; rfl
    have hW_two (f : NonTop4 → K) : eval f (wronskianSub P (w3Sub 2)) =
        eval (update f (w3Sub 2) 1) (topASub P) * eval (update f (w3Sub 2) 0) (topBSub P) -
        eval (update f (w3Sub 2) 0) (topASub P) * eval (update f (w3Sub 2) 1) (topBSub P) := by
      have hA1 := eval_update_of_degreeOf_le_one (hAdeg (w3Sub 2)) f 1
      have hB1 := eval_update_of_degreeOf_le_one (hBdeg (w3Sub 2)) f 1
      have hAf := eval_update_of_degreeOf_le_one (hAdeg (w3Sub 2)) f (f (w3Sub 2))
      have hBf := eval_update_of_degreeOf_le_one (hBdeg (w3Sub 2)) f (f (w3Sub 2))
      rw [update_eq_self] at hAf hBf
      rw [wronskianSub, map_sub, map_mul, map_mul]
      linear_combination -(eval (update f (w3Sub 2) 0) (topBSub P)) * hA1 +
        (eval (update f (w3Sub 2) 0) (topASub P)) * hB1 -
        (eval f (pderiv (w3Sub 2) (topBSub P))) * hAf +
        (eval f (pderiv (w3Sub 2) (topASub P))) * hBf
    rw [hW_two, heq_on 0, heq_on 1, ← hW_two, h0]
  let proj1 : InitialVertex 4 → NonTop4 := fun w ↦
    if w = w1Init 1 then bSub
    else if w = w2Init 0 1 (by decide) then w1Sub 0
    else if w = w2Init 1 2 (by decide) then w1Sub 1
    else if w = w2Init 1 3 (by decide) then w1Sub 2
    else if w = edgeY5 3 4 (by decide) then w2Sub 0 1 (by decide)
    else if w = edgeY5 2 4 (by decide) then w2Sub 0 2 (by decide)
    else if w = edgeY5 2 3 (by decide) then w2Sub 0 3 (by decide)
    else if w = edgeY5 0 4 (by decide) then w2Sub 1 2 (by decide)
    else if w = edgeY5 0 3 (by decide) then w2Sub 1 3 (by decide)
    else if w = edgeY5 0 2 (by decide) then w2Sub 2 3 (by decide)
    else if w = w1Init 0 then w3Sub 0
    else if w = w1Init 3 then w3Sub 1
    else if w = w2Init 0 2 (by decide) then w3Sub 2
    else if w = w2Init 0 3 (by decide) then w3Sub 3
    else bSub
  have hcomp : proj1 ∘ incl1 = h13Collapse := funext (by decide)
  have h1 := congrArg (rename proj1) hren0
  rw [rename_rename, hcomp, map_zero] at h1
  exact h13Alive_y2 h h1

private theorem phi3_prof1_indep_e01' [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (a : InitialData 4 K) (t : K) (u : NonTop4) (hu : u ≠ w3Sub 0) :
    collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 u =
      collapseUpperProf P phi3Collapse5 a 1 u := by
  unfold collapseUpperProf
  by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
  · simp only [hw, ↓reduceDIte]
    exact update_of_ne (phi3_upper1_ne_e01 u hw) t a
  · simp only [hw, ↓reduceDIte]
    set m := missCoord (Fin.insertNth (1 : Fin 5) true u.1)
    have hm0 : m ≠ 0 := by
      have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
          v ≠ w3Sub 0 → missCoord (Fin.insertNth (1 : Fin 5) true v.1) ≠ 0 := by decide
      exact this u hw hu
    have hm1 : m ≠ 1 := by
      have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
          missCoord (Fin.insertNth (1 : Fin 5) true v.1) ≠ 1 := by decide
      exact this u hw
    exact lowerZ_update_of_not_mem hMA phi3Collapse5 a m (edgeY5 0 1 (by decide)) t
      (phi3_lower_ne_e01 m hm1 hm0)

set_option maxHeartbeats 1200000 in
/-- **Lower `0` of `φ₃` has nonzero slope in Class `(A-nc)`.** -/
theorem phi3_lowerA0_ne_zero_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    rename phi3Collapse5 (lowerA4 (polyFn P) 0) ≠ 0 := by
  classical
  intro hA0
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have hA_succ (j : Fin 4) := phi3_lowerA_ne_zero_1234_of_topA h hAS j.succ (Fin.succ_ne_zero j)
  have hW1 : rename (phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
      (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y0 h)
  have hWup0 : clearedUpperW P phi3Collapse5 0 (upSlot 0 1) ≠ 0 :=
    phi3_clearedUpperW0_y0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hA0_eval (a : InitialData 4 K) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) = 0 := by
    have := congrArg (MvPolynomial.eval a) hA0; rwa [eval_rename, map_zero] at this
  set Gbase : MvPolynomial (InitialVertex 4) K :=
    (∏ j : Fin 4, rename phi3Collapse5 (lowerA4 (polyFn P) j.succ)) *
      rename (phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) *
      clearedUpperW P phi3Collapse5 0 (upSlot 0 1)
  have hGbase_ne : Gbase ≠ 0 := mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_succ j) hW1) hWup0
  have hsplit_base (a : InitialData 4 K) (ha : eval a Gbase ≠ 0) :
      (∀ k : Fin 5, k ≠ 0 → eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0) ∧
      eval (a ∘ phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 ∧
      eval (collapseUpperProf P phi3Collapse5 a 0) (wronskianSub P (upSlot 0 1)) ≠ 0 := by
    dsimp only [Gbase] at ha; rw [map_mul, map_mul, map_prod] at ha
    have hlow (k : Fin 5) (hk0 : k ≠ 0) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk0
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 j
        (Finset.mem_univ j)
      rwa [eval_rename] at h1
    refine ⟨hlow, ?_, ?_⟩
    · have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2; rwa [eval_rename] at h1
    · have h1 := (mul_ne_zero_iff.mp ha).2
      rw [eval_clearedUpperW hMA phi3Collapse5 0 (upSlot 0 1) a hlow] at h1
      exact right_ne_zero_of_mul h1
  by_cases hB0 : rename phi3Collapse5 (lowerB4 (polyFn P) 0) = 0
  · have hB0_eval (a : InitialData 4 K) : eval (a ∘ phi3Collapse5) (lowerB4 (polyFn P) 0) = 0 := by
      have := congrArg (MvPolynomial.eval a) hB0; rwa [eval_rename, map_zero] at this
    refine false_of_phi3_upper1_line_zero' h hAS Gbase hGbase_ne fun a ha c ↦ ?_
    obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit_base a ha
    refine eq_zero_of_parallel_upper_mover hMA phi3Collapse5 (r₁ := 0) (m := 1) (by decide)
      (edgeY5 0 1 (by decide)) phi3_upper0_ne_e01
      (fun k hk0 hk1 ↦ phi3_lower_ne_e01 k hk1 hk0) (w3Sub 0) phi3_lower1_e01_iff
      (1 : MvPolynomial (InitialVertex 4) K) a (by simp) hlow_a hW1a hWup0a _ _ ?_
    intro t _ hlow_t
    have hc0 := c0_identity_collapse h phi3Collapse5 (j₀ := 0) (i := 1) (by decide)
      (update a (edgeY5 0 1 (by decide)) t) (hA0_eval _) (hB0_eval _)
      (fun j hj0 _ ↦ hlow_t j hj0) c
    rw [upSlot_one_zero] at hc0
    have hupd : update (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
        (w3Sub 0) c = update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0) c := by
      funext u
      by_cases hu : u = w3Sub 0
      · subst hu; rw [update_self, update_self]
      · rw [update_of_ne hu, update_of_ne hu, phi3_prof1_indep_e01' hMA a t u hu]
    rw [hupd] at hc0
    have hEA := eval_upperA4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) 0 hlow_t
    have hEB := eval_upperB4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) 0 hlow_t
    dsimp only at hEA hEB
    change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (upperA4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topASub P) at hEA
    change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (upperB4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topBSub P) at hEB
    rw [hEA, hEB] at hc0
    have hprod_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
    refine mul_left_cancel₀ hprod_ne ?_
    linear_combination hc0
  · obtain ⟨G₃, hG₃, hZ3zero⟩ :=
      phi3_upper1_zero_at_Z3_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
    set Gopen : MvPolynomial (InitialVertex 4) K :=
      Gbase * rename phi3Collapse5 (lowerB4 (polyFn P) 0) * G₃
    have hGopen_ne : Gopen ≠ 0 := mul_ne_zero (mul_ne_zero hGbase_ne hB0) hG₃
    refine false_of_phi3_upper1_line_zero' h hAS Gopen hGopen_ne fun a ha c ↦ ?_
    dsimp only [Gopen] at ha; rw [map_mul, map_mul, eval_rename] at ha
    obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit_base a (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hB0a : eval (a ∘ phi3Collapse5) (lowerB4 (polyFn P) 0) ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hG3a : eval a G₃ ≠ 0 := (mul_ne_zero_iff.mp ha).2
    have hpderiv :
        eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) (topASub P)) = 0 ∧
        eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) (topBSub P)) = 0 := by
      refine eq_zero_of_parallel_upper_mover hMA phi3Collapse5 (r₁ := 0) (m := 1) (by decide)
        (edgeY5 0 1 (by decide)) phi3_upper0_ne_e01
        (fun k hk0 hk1 ↦ phi3_lower_ne_e01 k hk1 hk0) (w3Sub 0) phi3_lower1_e01_iff
        (rename phi3Collapse5 (lowerB4 (polyFn P) 0)) a (by rwa [eval_rename]) hlow_a hW1a hWup0a
        _ _ ?_
      intro t hB0t hlow_t
      rw [eval_rename] at hB0t
      have hcross := congrArg (MvPolynomial.eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5))
        (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
      rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
      have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) 0 hlow_t
      have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) 0 hlow_t
      dsimp only at hEA0 hEB0
      change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (upperA4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topASub P) at hEA0
      change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (upperB4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topBSub P) at hEB0
      have hEA1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (upperA4 (polyFn P) 1) =
          (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerB4 (polyFn P) 0)) *
            (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
              eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) k)) *
            eval (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) (topASub P)) := by
        rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperA4 h phi3Collapse5 1, ← upSlot_one_zero]
        exact eval_clearedCollapseUpper_of_lowerA_zero phi3Collapse5 (r := 1) (j₀ := 0) (by decide)
          (topASub P) hAdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
      have hEB1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (upperB4 (polyFn P) 1) =
          (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerB4 (polyFn P) 0)) *
            (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
              eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) k)) *
            eval (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) (topBSub P)) := by
        rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperB4 h phi3Collapse5 1, ← upSlot_one_zero]
        exact eval_clearedCollapseUpper_of_lowerA_zero phi3Collapse5 (r := 1) (j₀ := 0) (by decide)
          (topBSub P) hBdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
      have hpd_indep (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
          eval (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) R) =
            eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) R) := by
        have hEq : collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 =
            update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0)
              (collapseUpperProf P phi3Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 (w3Sub 0)) := by
          funext u; by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self]
          · rw [update_of_ne hu]; exact phi3_prof1_indep_e01' hMA a t u hu
        rw [hEq]; exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
      rw [hpd_indep _ (hAdeg _)] at hEA1
      rw [hpd_indep _ (hBdeg _)] at hEB1
      rw [hEA0, hEB0, hEA1, hEB1] at hcross
      have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
      have hprod1_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi3Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_t k (Finset.mem_erase.mp hk).1
      have hfac_ne := mul_ne_zero hprod0_ne (mul_ne_zero (neg_ne_zero.mpr hB0t) hprod1_ne)
      refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hfac_ne)
      linear_combination -hcross
    obtain ⟨hzA, hzB⟩ := hZ3zero a hG3a
    exact ⟨eval_update_eq_zero_of_pderiv_zero_and_zero (hAdeg _) _ _ hzA hpderiv.1 c,
      eval_update_eq_zero_of_pderiv_zero_and_zero (hBdeg _) _ _ hzB hpderiv.2 c⟩

set_option maxHeartbeats 1200000 in
/-- **Transferred solve on `φ₃` in Class `(A-nc)`:** `B₀ * A₃ = B₃ * A₀` on `φ₃` (`Z₀ = Z₃`). -/
theorem phi3_lower0_solve_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    rename phi3Collapse5 (lowerB4 (polyFn P) 0) * rename phi3Collapse5 (lowerA4 (polyFn P) 3) =
      rename phi3Collapse5 (lowerB4 (polyFn P) 3) * rename phi3Collapse5 (lowerA4 (polyFn P) 0) := by
  classical
  by_contra hne
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hA0_ne := phi3_lowerA0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hA_ne (k : Fin 5) : rename phi3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hA0_ne
    · exact phi3_lowerA_ne_zero_1234_of_topA h hAS k hk
  obtain ⟨G₃, hG₃, hZ3zero⟩ :=
    phi3_upper1_zero_at_Z3_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  set D03 := rename phi3Collapse5 (lowerB4 (polyFn P) 0) * rename phi3Collapse5 (lowerA4 (polyFn P) 3) -
    rename phi3Collapse5 (lowerB4 (polyFn P) 3) * rename phi3Collapse5 (lowerA4 (polyFn P) 0)
  have hD03_ne : D03 ≠ 0 := sub_ne_zero.mpr hne
  have hW1 : rename (phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
      (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y0 h)
  have hWup0 : clearedUpperW P phi3Collapse5 0 (upSlot 0 1) ≠ 0 :=
    phi3_clearedUpperW0_y0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  set Gaux := G₃ * D03 * rename phi3Collapse5 (lowerA4 (polyFn P) 0)
  have hGaux_ne : Gaux ≠ 0 := mul_ne_zero (mul_ne_zero hG₃ hD03_ne) hA0_ne
  set Gtot := (∏ k ∈ Finset.univ.erase (0 : Fin 5), rename phi3Collapse5 (lowerA4 (polyFn P) k)) *
    rename (phi3Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) *
    clearedUpperW P phi3Collapse5 0 (upSlot 0 1) * Gaux
  have hGtot_ne : Gtot ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k) hW1) hWup0) hGaux_ne
  refine false_of_phi3_upper1_line_zero' h hAS Gtot hGtot_ne fun a ha c ↦ ?_
  dsimp only [Gtot] at ha; rw [map_mul, map_mul, map_mul, map_prod, eval_rename] at ha
  have hlow_a : ∀ k : Fin 5, k ≠ 0 → eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
    intro k hk
    have h1 := Finset.prod_ne_zero_iff.mp
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1 k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    rwa [eval_rename] at h1
  have hW1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
  have hWup0a : eval (collapseUpperProf P phi3Collapse5 a 0) (wronskianSub P (upSlot 0 1)) ≠ 0 := by
    have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    rw [eval_clearedUpperW hMA phi3Collapse5 0 (upSlot 0 1) a hlow_a] at h1
    exact right_ne_zero_of_mul h1
  have hGauxa := (mul_ne_zero_iff.mp ha).2
  have hpderiv :
      eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) (topASub P)) = 0 ∧
      eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) (topBSub P)) = 0 := by
    refine eq_zero_of_parallel_upper_mover hMA phi3Collapse5 (r₁ := 0) (m := 1) (by decide)
      (edgeY5 0 1 (by decide)) phi3_upper0_ne_e01 (fun k hk0 hk1 ↦ phi3_lower_ne_e01 k hk1 hk0)
      (w3Sub 0) phi3_lower1_e01_iff Gaux a hGauxa hlow_a hW1a hWup0a _ _ ?_
    intro t hGauxt hlow_t
    set a' := update a (edgeY5 0 1 (by decide)) t
    dsimp only [Gaux] at hGauxt; rw [map_mul, map_mul] at hGauxt
    have hG3t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxt).1).1
    have hD03t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxt).1).2
    have hA0t : eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) ≠ 0 := by
      have := (mul_ne_zero_iff.mp hGauxt).2; rwa [eval_rename] at this
    have hlow_all (k : Fin 5) : eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      by_cases hk : k = 0
      · exact hk ▸ hA0t
      · exact hlow_t k hk
    have hA3t := hlow_t 3 (by decide)
    have hZ_ne : lowerZ P phi3Collapse5 a' 0 - lowerZ P phi3Collapse5 a' 3 ≠ 0 := by
      intro h0; apply hD03t; dsimp only [D03]
      rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename]
      have hZeq : lowerZ P phi3Collapse5 a' 0 = lowerZ P phi3Collapse5 a' 3 := sub_eq_zero.mp h0
      unfold lowerZ at hZeq
      have h1 := (div_eq_div_iff hA0t hA3t).mp hZeq
      linear_combination -h1
    obtain ⟨hzA, hzB⟩ := hZ3zero a' hG3t
    have hprof1_y0 : collapseUpperProf P phi3Collapse5 a' 1 (w3Sub 0) = lowerZ P phi3Collapse5 a' 0 := by
      unfold collapseUpperProf
      have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4 := by decide
      have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
      simp only [hnot, ↓reduceDIte, hm]; rfl
    have hlin_fac (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1)
        (hz : eval (update (collapseUpperProf P phi3Collapse5 a' 1) (w3Sub 0)
          (lowerZ P phi3Collapse5 a' 3)) R = 0) :
        eval (collapseUpperProf P phi3Collapse5 a' 1) R =
          (lowerZ P phi3Collapse5 a' 0 - lowerZ P phi3Collapse5 a' 3) *
            eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) R) := by
      have h1 := eval_update_of_degreeOf_le_one hR (collapseUpperProf P phi3Collapse5 a' 1)
        (lowerZ P phi3Collapse5 a' 0)
      rw [← hprof1_y0, update_eq_self] at h1
      have h2 := eval_update_of_degreeOf_le_one hR (collapseUpperProf P phi3Collapse5 a' 1)
        (lowerZ P phi3Collapse5 a' 3)
      rw [hz] at h2
      have hpd_eq : eval (collapseUpperProf P phi3Collapse5 a' 1) (pderiv (w3Sub 0) R) =
          eval (collapseUpperProf P phi3Collapse5 a 1) (pderiv (w3Sub 0) R) := by
        have hEq : collapseUpperProf P phi3Collapse5 a' 1 =
            update (collapseUpperProf P phi3Collapse5 a 1) (w3Sub 0)
              (collapseUpperProf P phi3Collapse5 a' 1 (w3Sub 0)) := by
          funext u; by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self]
          · rw [update_of_ne hu]; exact phi3_prof1_indep_e01' hMA a t u hu
        rw [hEq]; exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
      rw [hprof1_y0, hpd_eq] at h1; rw [hpd_eq] at h2
      linear_combination h1 - h2
    have hcross := congrArg (MvPolynomial.eval (a' ∘ phi3Collapse5))
      (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
    rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
    have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 0 (fun k _ ↦ hlow_all k)
    have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 0 (fun k _ ↦ hlow_all k)
    have hEA1 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 1 (fun k _ ↦ hlow_all k)
    have hEB1 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 1 (fun k _ ↦ hlow_all k)
    dsimp only at hEA0 hEB0 hEA1 hEB1
    change eval (a' ∘ phi3Collapse5) (upperA4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi3Collapse5 a' 0) (topASub P) at hEA0
    change eval (a' ∘ phi3Collapse5) (upperB4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi3Collapse5 a' 0) (topBSub P) at hEB0
    change eval (a' ∘ phi3Collapse5) (upperA4 (polyFn P) 1) =
      (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi3Collapse5 a' 1) (topASub P) at hEA1
    change eval (a' ∘ phi3Collapse5) (upperB4 (polyFn P) 1) =
      (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi3Collapse5 a' 1) (topBSub P) at hEB1
    rw [hlin_fac _ (hAdeg _) hzA] at hEA1
    rw [hlin_fac _ (hBdeg _) hzB] at hEB1
    rw [hEA0, hEB0, hEA1, hEB1] at hcross
    have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all j
    have hprod1_ne : (∏ j ∈ Finset.univ.erase (1 : Fin 5),
        eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all j
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hprod0_ne hprod1_ne) hZ_ne) ?_
    linear_combination -hcross
  have hG3a : eval a G₃ ≠ 0 := by
    dsimp only [Gaux] at hGauxa; rw [map_mul, map_mul] at hGauxa
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxa).1).1
  obtain ⟨hzA, hzB⟩ := hZ3zero a hG3a
  exact ⟨eval_update_eq_zero_of_pderiv_zero_and_zero (hAdeg _) _ _ hzA hpderiv.1 c,
    eval_update_eq_zero_of_pderiv_zero_and_zero (hBdeg _) _ _ hzB hpderiv.2 c⟩

private def inclPhi3Up4 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (4 : Fin 5) true u.1) < 4 then
    phi3Collapse5 ⟨Fin.insertNth 4 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 0
  else if u = w3Sub 2 then w1Init 3
  else w2Init 0 1 (by decide)

private def projPhi3Up4 (w : InitialVertex 4) : NonTop4 :=
  if w = w1Init 1 then bSub
  else if w = w2Init 0 4 (by decide) then w1Sub 0
  else if w = w2Init 1 2 (by decide) then w1Sub 1
  else if w = w2Init 3 4 (by decide) then w1Sub 3
  else if w = edgeY5 2 3 (by decide) then w2Sub 0 1 (by decide)
  else if w = edgeY5 1 3 (by decide) then w2Sub 0 2 (by decide)
  else if w = edgeY5 1 2 (by decide) then w2Sub 0 3 (by decide)
  else if w = edgeY5 0 3 (by decide) then w2Sub 1 2 (by decide)
  else if w = edgeY5 0 2 (by decide) then w2Sub 1 3 (by decide)
  else if w = edgeY5 0 1 (by decide) then w2Sub 2 3 (by decide)
  else if w = emptyInit then w3Sub 0
  else if w = w1Init 0 then w3Sub 1
  else if w = w1Init 3 then w3Sub 2
  else if w = w2Init 0 1 (by decide) then w3Sub 3
  else bSub

private theorem projPhi3Up4_incl : ∀ u : NonTop4, projPhi3Up4 (inclPhi3Up4 u) = h12Collapse u := by
  decide

private theorem projPhi3Up4_lower3 : ∀ v ∈ s1ClassAVars,
    projPhi3Up4 (phi3Collapse5 (lowerInitSub 3 v)) = shiftS1ToH13 v := by decide

set_option maxHeartbeats 1200000 in
/-- **Proposition A3'' (`Λ₁₂` in Class `(A-nc)`):** `P` vanishes identically on
`Λ₁₂ = H₁₂ ∩ {y₀ = y₃ = f(b, u₁)}`, over any infinite field of arbitrary characteristic. -/
theorem s1_lambda12_clearTwoSlots_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0 ∧
    clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hA0_ne := phi3_lowerA0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hA_ne (k : Fin 5) : rename phi3Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hA0_ne
    · exact phi3_lowerA_ne_zero_1234_of_topA h hAS k hk
  have hZ03 := phi3_lower0_solve_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hW4 : rename (phi3Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective (h12Alive_y0 h)
  have hWup0 : clearedUpperW P phi3Collapse5 0 (upSlot 0 4) ≠ 0 :=
    phi3_clearedUpperW0_y3_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  -- Step 1: Upper `4` of `φ₃` is degenerate
  have hdeg4 : clearedCollapseUpper P phi3Collapse5 4 (topASub P) = 0 ∧
      clearedCollapseUpper P phi3Collapse5 4 (topBSub P) = 0 := by
    set e04 := edgeY5 0 4 (by decide)
    set Gopen : MvPolynomial (InitialVertex 4) K :=
      (∏ k : Fin 5, rename phi3Collapse5 (lowerA4 (polyFn P) k)) *
        rename (phi3Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) *
        clearedUpperW P phi3Collapse5 0 (upSlot 0 4)
    have hGopen_ne : Gopen ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k) hW4) hWup0
    have hprof4_indep (a : InitialData 4 K) (t : K)
        (hA0a : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) ≠ 0)
        (hA3a : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) ≠ 0)
        (hA0t : eval (update a e04 t ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) ≠ 0) :
        collapseUpperProf P phi3Collapse5 (update a e04 t) 4 = collapseUpperProf P phi3Collapse5 a 4 := by
      have hcomp_m (m : Fin 5) (hm0 : m ≠ 0) (hm4 : m ≠ 4) :
          (update a e04 t ∘ phi3Collapse5) ∘ lowerInitSub m = (a ∘ phi3Collapse5) ∘ lowerInitSub m := by
        funext w; exact update_of_ne (phi3_lower_ne_e04 m hm4 hm0 w) t a
      have hZ_eq (m : Fin 5) (hm0 : m ≠ 0) (hm4 : m ≠ 4) :
          lowerZ P phi3Collapse5 (update a e04 t) m = lowerZ P phi3Collapse5 a m := by
        unfold lowerZ
        rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
          eval_rename, eval_rename, eval_rename, eval_rename, hcomp_m m hm0 hm4]
      have hA3t : eval (update a e04 t ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) ≠ 0 := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp_m 3 (by decide) (by decide),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]; exact hA3a
      have hZ0_eq (b : InitialData 4 K) (h0 : eval (b ∘ phi3Collapse5) (lowerA4 (polyFn P) 0) ≠ 0)
          (h3 : eval (b ∘ phi3Collapse5) (lowerA4 (polyFn P) 3) ≠ 0) :
          lowerZ P phi3Collapse5 b 0 = lowerZ P phi3Collapse5 b 3 := by
        have hev := congrArg (MvPolynomial.eval b) hZ03
        rw [map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hev
        unfold lowerZ; field_simp [h0, h3]; linear_combination -hev
      funext u; unfold collapseUpperProf
      by_cases hw : Cube.weight (Fin.insertNth (4 : Fin 5) true u.1) < 4
      · simp only [hw, ↓reduceDIte]; exact update_of_ne (phi3_upper4_ne_e04 u hw) t a
      · simp only [hw, ↓reduceDIte]
        set m := missCoord (Fin.insertNth (4 : Fin 5) true u.1)
        have hm4 : m ≠ 4 := by
          have : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (4 : Fin 5) true v.1) < 4 →
              missCoord (Fin.insertNth (4 : Fin 5) true v.1) ≠ 4 := by decide
          exact this u hw
        change lowerZ P phi3Collapse5 (update a e04 t) m = lowerZ P phi3Collapse5 a m
        by_cases hm0 : m = 0
        · rw [hm0, hZ0_eq _ hA0t hA3t, hZ0_eq _ hA0a hA3a, hZ_eq 3 (by decide) (by decide)]
        · exact hZ_eq m hm0 hm4
    have hpt (a : InitialData 4 K) (ha : eval a Gopen ≠ 0) :
        eval (collapseUpperProf P phi3Collapse5 a 4) (topASub P) = 0 ∧
        eval (collapseUpperProf P phi3Collapse5 a 4) (topBSub P) = 0 := by
      dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_prod, eval_rename] at ha
      have hlow_all (k : Fin 5) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
          (Finset.mem_univ k)
        rwa [eval_rename] at h1
      have hW4a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have hWup0a : eval (collapseUpperProf P phi3Collapse5 a 0) (wronskianSub P (upSlot 0 4)) ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp ha).2
        rw [eval_clearedUpperW hMA phi3Collapse5 0 (upSlot 0 4) a (fun k _ ↦ hlow_all k)] at h1
        exact right_ne_zero_of_mul h1
      refine eq_zero_of_parallel_upper_mover hMA phi3Collapse5 (r₁ := 0) (m := 4) (by decide)
        e04 phi3_upper0_ne_e04 (fun k hk0 hk4 ↦ phi3_lower_ne_e04 k hk4 hk0)
        (w3Sub 0) phi3_lower4_e04_iff (rename phi3Collapse5 (lowerA4 (polyFn P) 0)) a
        (by rw [eval_rename]; exact hlow_all 0) (fun k _ ↦ hlow_all k) hW4a hWup0a _ _ ?_
      intro t hA0t hlow_t
      rw [eval_rename] at hA0t
      set a' := update a e04 t
      have hlow_all' (k : Fin 5) : eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        by_cases hk : k = 0
        · exact hk ▸ hA0t
        · exact hlow_t k hk
      have hcross := congrArg (MvPolynomial.eval (a' ∘ phi3Collapse5))
        (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 4)
      rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
      have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 0 (fun k _ ↦ hlow_all' k)
      have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 0 (fun k _ ↦ hlow_all' k)
      have hEA4 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 4 (fun k _ ↦ hlow_all' k)
      have hEB4 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi3Collapse5) 4 (fun k _ ↦ hlow_all' k)
      dsimp only at hEA0 hEB0 hEA4 hEB4
      change eval (a' ∘ phi3Collapse5) (upperA4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P phi3Collapse5 a' 0) (topASub P) at hEA0
      change eval (a' ∘ phi3Collapse5) (upperB4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P phi3Collapse5 a' 0) (topBSub P) at hEB0
      change eval (a' ∘ phi3Collapse5) (upperA4 (polyFn P) 4) =
        (∏ j ∈ Finset.univ.erase (4 : Fin 5), eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P phi3Collapse5 a' 4) (topASub P) at hEA4
      change eval (a' ∘ phi3Collapse5) (upperB4 (polyFn P) 4) =
        (∏ j ∈ Finset.univ.erase (4 : Fin 5), eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P phi3Collapse5 a' 4) (topBSub P) at hEB4
      rw [hprof4_indep a t (hlow_all 0) (hlow_all 3) hA0t] at hEA4 hEB4
      rw [hEA0, hEB0, hEA4, hEB4] at hcross
      have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all' j
      have hprod4_ne : (∏ j ∈ Finset.univ.erase (4 : Fin 5),
          eval (a' ∘ phi3Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all' j
      refine mul_left_cancel₀ (mul_ne_zero hprod0_ne hprod4_ne) ?_
      linear_combination -hcross
    constructor
    · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
      have hlow_all (k : Fin 5) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_prod] at ha
        have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
          (Finset.mem_univ k)
        rwa [eval_rename] at h1
      rw [eval_clearedCollapseUpper phi3Collapse5 4 (topASub P) hAdeg a hlow_all, (hpt a ha).1, mul_zero]
    · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
      have hlow_all (k : Fin 5) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_prod] at ha
        have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 k
          (Finset.mem_univ k)
        rwa [eval_rename] at h1
      rw [eval_clearedCollapseUpper phi3Collapse5 4 (topBSub P) hBdeg a hlow_all, (hpt a ha).2, mul_zero]
  -- Step 2: Sweep `Z₁, Z₂` on upper `4` and apply `clearTwoSlots_eq_zero_of_s1_pointwise` + `projPhi3Up4`
  set k : Fin 2 → Fin 5 := ![1, 2]
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 1 4 (by decide), edgeY5 2 4 (by decide)]
  set Gopen : MvPolynomial (InitialVertex 4) K :=
    ∏ m : Fin 5, rename phi3Collapse5 (lowerA4 (polyFn P) m) with hGopen
  have hGopen_ne : Gopen ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m
  have hNC (j : Fin 2) : lowerNC P phi3Collapse5 (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA phi3Collapse5 (k j) (v j) (w3Sub 3) (phi3_upper4_sweep_slot j) 0 1]
    refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
    fin_cases j
    · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl))
        (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y3 h)
    · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl))
        (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y3 h)
  have hvan (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (hcl : clearedCollapseUpper P phi3Collapse5 4 R = 0) :
      ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
        (∀ j, eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) (k j)) ≠ 0) →
        eval (collapseUpperProf P phi3Collapse5 a 4) R = 0 := by
    intro a hG _
    have hlow : ∀ m : Fin 5, eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      intro m
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [hGopen, map_prod] at hG) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have h2 := eval_clearedCollapseUpper phi3Collapse5 4 R hR a hlow
    rw [hcl, map_zero] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m)
  set Gsw := Gopen * (∏ j, rename phi3Collapse5 (lowerA4 (polyFn P) (k j))) *
    (∏ j, lowerNC P phi3Collapse5 (k j) (v j) 0 1)
  have hGsw_ne : Gsw ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_ne (k j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
  have hαg_ne : rename (phi3Collapse5 ∘ lowerInitSub 3) α ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (phi3Collapse5 ∘ lowerInitSub 3) (s1ClassAVars : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ s1ClassAVars := hx; have hy' : y ∈ s1ClassAVars := hy
      revert x y hx' hy' hxy; decide
    exact hα (rename_eq_zero_of_injOn_vars hα_sub hinj h0)
  have hpt4 : ∀ a : InitialData 4 K, eval a Gsw ≠ 0 →
      lowerZ P phi3Collapse5 a 0 = lowerZ P phi3Collapse5 a 3 ∧
      ∀ z : Fin 5 → K, z 3 = lowerZ P phi3Collapse5 a 3 → z 0 = lowerZ P phi3Collapse5 a 0 →
        eval (sweepProf phi3Collapse5 a 4 z) (topASub P) = 0 ∧
        eval (sweepProf phi3Collapse5 a 4 z) (topBSub P) = 0 := by
    intro a ha
    have hGopen_a : eval a Gopen ≠ 0 := by
      dsimp only [Gsw] at ha; rw [map_mul, map_mul] at ha
      exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hlow_a (m : Fin 5) : eval (a ∘ phi3Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [hGopen, map_prod] at hGopen_a) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have hZeq : lowerZ P phi3Collapse5 a 0 = lowerZ P phi3Collapse5 a 3 := by
      have hev := congrArg (MvPolynomial.eval a) hZ03
      rw [map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename] at hev
      unfold lowerZ; field_simp [hlow_a 0, hlow_a 3]; linear_combination -hev
    refine ⟨hZeq, fun z hz3 hz0 ↦ ?_⟩
    have hzf : ∀ m : Fin 5, m ≠ 4 → (∀ j, k j ≠ m) → z m = lowerZ P phi3Collapse5 a m := by
      intro m hm hmk
      rcases fin5_unswept_12_of_four m hm hmk with rfl | rfl
      · exact hz0
      · exact hz3
    exact ⟨eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi3Collapse5 4 k (by decide) (by decide) v
        phi3_upper4_ne_sweep phi3_upper4_sweep_tri phi3_upper4_sweep_fixed Gopen (fun _ ↦ 0)
        (fun _ ↦ 1) (topASub P) (hvan _ hAdeg hdeg4.1) a ha z hzf,
      eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi3Collapse5 4 k (by decide) (by decide) v
        phi3_upper4_ne_sweep phi3_upper4_sweep_tri phi3_upper4_sweep_fixed Gopen (fun _ ↦ 0)
        (fun _ ↦ 1) (topBSub P) (hvan _ hBdeg hdeg4.2) a ha z hzf⟩
  obtain ⟨hCA, hCB⟩ := clearTwoSlots_eq_zero_of_s1_pointwise hMA hhS hα hAeq hBeq
    phi3Collapse5 4 3 0 (by decide) (by decide) (by decide)
    phi3_lower3_facS_id (hA_ne 3) hαg_ne inclPhi3Up4
    (fun u hw ↦ by unfold inclPhi3Up4; rw [dite_eq_left hw]) Gsw hGsw_ne hpt4
  have hu43 : upSlot 4 3 = w3Sub 3 := by decide
  have hu40 : upSlot 4 0 = w3Sub 0 := by decide
  rw [hu43, hu40, clearTwoSlots_comm _ _ _ (by decide)] at hCA hCB
  have hprojA := congrArg (rename projPhi3Up4) hCA
  have hprojB := congrArg (rename projPhi3Up4) hCB
  rw [map_zero, rename_clearTwoSlots] at hprojA hprojB
  have hcomp_incl : projPhi3Up4 ∘ inclPhi3Up4 = h12Collapse := funext projPhi3Up4_incl
  have hproj_α : rename projPhi3Up4 (rename (phi3Collapse5 ∘ lowerInitSub 3) α) =
      rename shiftS1ToH13 α := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun u hu ↦ projPhi3Up4_lower3 u (hα_sub hu)
  have hproj_β : rename projPhi3Up4 (rename (phi3Collapse5 ∘ lowerInitSub 3) β) =
      rename shiftS1ToH13 β := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun u hu ↦ projPhi3Up4_lower3 u (hβ_sub hu)
  rw [hcomp_incl, hproj_α, hproj_β] at hprojA hprojB
  exact ⟨hprojA, hprojB⟩

/-! ## 4. Opus's Lemma 2' + Subcase-I Möbius / Subcase-II Dichotomy -/

private theorem degreeOf_linear_graph_eq_max {σ : Type*} [DecidableEq σ]
    {a b : MvPolynomial σ K} {y v : σ} (hyv : y ≠ v)
    (hya : y ∉ a.vars) (hyb : y ∉ b.vars) :
    (a * X y + b).degreeOf v = max (a.degreeOf v) (b.degreeOf v) := by
  classical
  have hdisj : Disjoint (a * X y).support b.support := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 : d y = 1 := by
      have hm := mem_support_iff.mp hd1
      rw [coeff_mul_X'] at hm
      split_ifs at hm with hge
      · have hge1 : 1 ≤ d y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hge)
        have h0 : (d - Finsupp.single y 1 : σ →₀ ℕ) y = 0 := by
          by_contra hne
          exact hya ((mem_vars_iff_mem_support y).mpr
            ⟨d - Finsupp.single y 1, mem_support_iff.mpr hm, Finsupp.mem_support_iff.mpr hne⟩)
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
        omega
      · exact absurd rfl hm
    have h0 : d y = 0 := by
      by_contra hne
      exact hyb ((mem_vars_iff_mem_support y).mpr ⟨d, hd2, Finsupp.mem_support_iff.mpr hne⟩)
    omega
  have hsupp : (a * X y + b).support = (a * X y).support ∪ b.support :=
    Finsupp.support_add_eq hdisj
  have hdeg_ax : (a * X y).degreeOf v = a.degreeOf v := by
    by_cases ha : a = 0
    · simp [ha]
    · rw [degreeOf_mul_eq ha (X_ne_zero y), degreeOf_X, ite_eq_right hyv.symm, add_zero]
  rw [degreeOf_eq_sup, hsupp, Finset.sup_union, ← degreeOf_eq_sup, ← degreeOf_eq_sup, hdeg_ax]

private theorem degreeOf_rename_s1Collapse4_u1_le {R : MvPolynomial NonTop4 K}
    (hR : ∀ v : NonTop4, R.degreeOf v ≤ 1) :
    (rename s1Collapse4 R).degreeOf (w1Sub 1) ≤ 3 := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [mem_support_iff] at hm
  have hex : ∃ d ∈ R.support, Finsupp.mapDomain s1Collapse4 d = m := by
    by_contra hnot
    push Not at hnot
    apply hm
    rw [R.as_sum, map_sum, coeff_sum]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [rename_monomial, coeff_monomial, ite_eq_right (hnot d hd)]
  obtain ⟨d, hd, rfl⟩ := hex
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  have hpre : ∀ x : NonTop4, s1Collapse4 x = w1Sub 1 ↔
      x ∈ ({w1Sub 1, w1Sub 2, w1Sub 3} : Finset NonTop4) := by decide
  calc ∑ x ∈ d.support, (Finsupp.single (s1Collapse4 x) (d x)) (w1Sub 1)
      ≤ ∑ x ∈ ({w1Sub 1, w1Sub 2, w1Sub 3} : Finset NonTop4), 1 := by
        calc ∑ x ∈ d.support, (Finsupp.single (s1Collapse4 x) (d x)) (w1Sub 1)
            = ∑ x ∈ d.support.filter (fun x ↦ s1Collapse4 x = w1Sub 1), d x := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finsupp.single_apply]
          _ ≤ ∑ x ∈ d.support.filter (fun x ↦ s1Collapse4 x = w1Sub 1), 1 :=
              Finset.sum_le_sum fun x _ ↦ (monomial_le_degreeOf x hd).trans (hR x)
          _ ≤ ∑ x ∈ ({w1Sub 1, w1Sub 2, w1Sub 3} : Finset NonTop4), 1 := by
              refine Finset.sum_le_sum_of_subset fun x hx ↦ (hpre x).mp (Finset.mem_filter.mp hx).2
    _ = 3 := by decide

private theorem degreeOf_aeval_zero_le {σ : Type*} [DecidableEq σ]
    (s v : σ) (f : MvPolynomial σ K) :
    (aeval (fun w ↦ if w = s then (0 : MvPolynomial σ K) else X w) f).degreeOf v ≤ f.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hex : ∃ d ∈ f.support, d = m := by
    by_contra hnot
    push Not at hnot
    have hcoeff : (aeval (fun w ↦ if w = s then (0 : MvPolynomial σ K) else X w) f).coeff m = 0 := by
      rw [f.as_sum, map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [aeval_monomial]
      by_cases hds : d s = 0
      · have hprod : (d.prod fun w e ↦ (if w = s then (0 : MvPolynomial σ K) else X w) ^ e) =
            monomial d (1 : K) := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
          refine Finset.prod_congr rfl fun w hw ↦ ?_
          have hws : w ≠ s := fun heq ↦ Finsupp.mem_support_iff.mp hw (heq ▸ hds)
          rw [ite_eq_right hws]
        rw [hprod, algebraMap_eq, C_mul_monomial, mul_one, coeff_monomial, ite_eq_right (hnot d hd)]
      · have hprod0 : (d.prod fun w e ↦ (if w = s then (0 : MvPolynomial σ K) else X w) ^ e) = 0 := by
          rw [Finsupp.prod]
          exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds) (by simp [zero_pow hds])
        rw [hprod0, mul_zero]; simp
    exact (mem_support_iff.mp hm) hcoeff
  obtain ⟨d, hd, rfl⟩ := hex
  exact monomial_le_degreeOf v hd

set_option maxHeartbeats 1200000 in
/-- **Subcase-I Möbius / Subcase-II dichotomy for Class `(A-nc)` (Opus's Lemma 2' + degree count):**
For every Class `(A-nc)` candidate, let `α₀ := rename shiftS1GraphEquiv α`,
`β₀ := rename shiftS1GraphEquiv β` (in `K[b, U]`), and `H₀ := clearOneSlot id (w3Sub 0) α₀ β₀ hS`.
Then **either**:
- **Subcase I (`H₀ ≠ 0`):** `α, β ∈ K[W]` have degree `≤ 1` in `W = w2Sub 1 2` (so `f(U, W) = μ(W)`
  is **Möbius in `W` alone**) and `(α₀ X y₁ + β₀)(α₀ X y₂ + β₀)(α₀ X y₃ + β₀) ∣ H₀`,
- **Or Subcase II (`H₀ = 0`):** `(α₀ X y₀ + β₀) ∣ hS`.
Holds over **every infinite field `K` of arbitrary characteristic**. -/
theorem classAnc_subcaseI_mobius_or_subcaseII [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    (α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) ∧
      β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) ∧
      α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 ∧
      β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 ∧
      (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) ∣
        clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β) hS) ∨
    (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS := by
  classical
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hdeg_s1 (v : NonTop4) (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      (rename s1Collapse4 (topASub P)).degreeOf v ≤ 1 := by
    have hcvv : s1Collapse4 v = v := (hcv v).mpr rfl
    have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub P) v
      (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
    rw [hcvv] at h1
    exact h1.trans (hAdeg v)
  have hhS_deg (v : NonTop4) (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) : hS.degreeOf v ≤ 1 :=
    (degreeOf_dvd_le hAS ⟨α, hAeq⟩ v).trans (hdeg_s1 v hcv)
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  have hα₀_ne : α₀ ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hcop₀ : ∀ q, q ∣ α₀ → q ∣ β₀ → IsUnit q := coprime_rename_of_equiv shiftS1GraphEquiv hcop
  have hα₀_sub : α₀.vars ⊆ ({bSub, w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    exact (by decide : ∀ u : NonTop4, u ∈ s1ClassAVars →
      shiftS1GraphEquiv u ∈ ({bSub, w1Sub 1} : Finset NonTop4)) u (hα_sub hu)
  have hβ₀_sub : β₀.vars ⊆ ({bSub, w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    exact (by decide : ∀ u : NonTop4, u ∈ s1ClassAVars →
      shiftS1GraphEquiv u ∈ ({bSub, w1Sub 1} : Finset NonTop4)) u (hβ_sub hu)
  set H₀ := clearOneSlot id (w3Sub 0) α₀ β₀ hS
  by_cases hH₀ : H₀ = 0
  · refine Or.inr ?_
    unfold H₀ clearOneSlot at hH₀
    simp only [rename_id, AlgHom.id_apply] at hH₀
    exact dvd_of_linear_graph_rel hα₀_ne hcop₀ (hhS_deg (w3Sub 0) (by decide)) (sub_eq_zero.mp hH₀)
  · left
    -- Project `Λ₂₃`, `Λ₁₃`, `Λ₁₂` onto `S₁` via `rename s1Collapse4`
    have hΛ23A := (s1_lambda23_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc).1
    have hΛ13A := (s1_lambda13_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc).1
    have hΛ12A := (s1_lambda12_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc).1
    have hS1_clearTwo (σ : NonTop4) (hcv : ∀ y, s1Collapse4 y = σ ↔ y = σ)
        (coll : NonTop4 → NonTop4) (hcs : s1Collapse4 ∘ coll = s1Collapse4)
        (sh : NonTop4 → NonTop4)
        (hsh : ∀ v ∈ s1ClassAVars, s1Collapse4 (sh v) = shiftS1GraphEquiv v)
        (hcl : clearTwoSlots coll (w3Sub 0) σ (rename sh α) (rename sh β) (topASub P) = 0) :
        clearTwoSlots id (w3Sub 0) σ α₀ β₀ (hS * α) = 0 := by
      have h1 := congrArg (rename s1Collapse4) hcl
      rw [map_zero, rename_clearTwoSlots, hcs] at h1
      have hα_sh : rename s1Collapse4 (rename sh α) = α₀ := by
        rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ hsh v (hα_sub hv)
      have hβ_sh : rename s1Collapse4 (rename sh β) = β₀ := by
        rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ hsh v (hβ_sub hv)
      rw [hα_sh, hβ_sh] at h1
      have hcomp := clearTwoSlots_comp_s1 (K := K) id σ hcv α₀ β₀ (topASub P)
      rw [Function.id_comp] at hcomp
      rwa [hcomp, hAeq] at h1
    have hct1 : clearTwoSlots id (w3Sub 0) (w3Sub 1) α₀ β₀ (hS * α) = 0 :=
      hS1_clearTwo (w3Sub 1) (by decide) pairCollapse23 (funext (by decide)) shiftS1ToH23
        (by decide) hΛ23A
    have hct2 : clearTwoSlots id (w3Sub 0) (w3Sub 2) α₀ β₀ (hS * α) = 0 :=
      hS1_clearTwo (w3Sub 2) (by decide) h13Collapse (funext (by decide)) shiftS1ToH13
        (by decide) hΛ13A
    have hct3 : clearTwoSlots id (w3Sub 0) (w3Sub 3) α₀ β₀ (hS * α) = 0 :=
      hS1_clearTwo (w3Sub 3) (by decide) h12Collapse (funext (by decide)) shiftS1ToH13
        (by decide) hΛ12A
    -- For each `j ∈ {1, 2, 3}`, show `(α₀ * X (w3Sub j) + β₀) ∣ H₀`
    have hdvd_Qj (σ : NonTop4) (hσ0 : σ ≠ w3Sub 0)
        (hcv : ∀ y, s1Collapse4 y = σ ↔ y = σ)
        (hσ_not_α : σ ∉ α.vars) (hσ_not_α₀ : σ ∉ α₀.vars) (hσ_not_β₀ : σ ∉ β₀.vars)
        (hct : clearTwoSlots id (w3Sub 0) σ α₀ β₀ (hS * α) = 0) :
        (α₀ * X σ + β₀) ∣ H₀ := by
      have hH₀_deg : H₀.degreeOf σ ≤ 1 := by
        unfold H₀ clearOneSlot
        simp only [rename_id, AlgHom.id_apply]
        refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
        · refine (degreeOf_mul_le σ _ _).trans ?_
          have h1 : α₀.degreeOf σ = 0 := by
            by_contra hne; exact hσ_not_α₀ (mem_vars_iff_degreeOf_ne_zero.mpr hne)
          have h2 := (degreeOf_aeval_zero_le (w3Sub 0) σ hS).trans (hhS_deg σ hcv)
          omega
        · refine (degreeOf_mul_le σ _ _).trans ?_
          have h1 : β₀.degreeOf σ = 0 := by
            by_contra hne; exact hσ_not_β₀ (mem_vars_iff_degreeOf_ne_zero.mpr hne)
          have h2 := (degreeOf_pderiv_le' (w3Sub 0) σ hS).trans (hhS_deg σ hcv)
          omega
      have hcl_H₀ : clearOneSlot id σ α₀ β₀ H₀ = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hα₀_ne hα) fun g hg ↦ ?_
        rw [map_mul] at hg
        have hα₀g := (mul_ne_zero_iff.mp hg).1
        have hαg := (mul_ne_zero_iff.mp hg).2
        set z := -eval g β₀ / eval g α₀
        have hα₀_upd : eval (update g σ z) α₀ = eval g α₀ :=
          eval_update_of_notMem_vars hσ_not_α₀ _ _
        have hβ₀_upd : eval (update g σ z) β₀ = eval g β₀ :=
          eval_update_of_notMem_vars hσ_not_β₀ _ _
        have h1 := eval_clearOneSlot id σ α₀ β₀ hH₀_deg g hα₀g
        rw [Function.comp_id] at h1
        have h2 := eval_clearOneSlot id (w3Sub 0) α₀ β₀ (hhS_deg (w3Sub 0) (by decide))
          (update g σ z) (hα₀_upd ▸ hα₀g)
        rw [Function.comp_id, hα₀_upd, hβ₀_upd] at h2
        have h3 := congrArg (MvPolynomial.eval g) hct
        rw [map_zero, eval_clearTwoSlots id hσ0.symm α₀ β₀
          (by rw [← hAeq]; exact hdeg_s1 (w3Sub 0) (by decide))
          (by rw [← hAeq]; exact hdeg_s1 σ hcv) g hα₀g,
          Function.comp_id, map_mul] at h3
        have hα_upd : eval (update (update g (w3Sub 0) z) σ z) α = eval g α := by
          have hy0_not_α : w3Sub 0 ∉ α.vars := fun hv ↦ absurd (hα_sub hv) (by decide)
          rw [eval_update_of_notMem_vars hσ_not_α, eval_update_of_notMem_vars hy0_not_α]
        rw [hα_upd] at h3
        have hhS_zero : eval (update (update g (w3Sub 0) z) σ z) hS = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hα₀g))).resolve_right hαg
        rw [h1, h2, update_comm hσ0, hhS_zero, mul_zero, mul_zero]
      unfold clearOneSlot at hcl_H₀
      simp only [rename_id, AlgHom.id_apply] at hcl_H₀
      exact dvd_of_linear_graph_rel hα₀_ne hcop₀ hH₀_deg (sub_eq_zero.mp hcl_H₀)
    set Q₁ := α₀ * X (w3Sub 1) + β₀
    set Q₂ := α₀ * X (w3Sub 2) + β₀
    set Q₃ := α₀ * X (w3Sub 3) + β₀
    have hQ1_dvd : Q₁ ∣ H₀ := hdvd_Qj (w3Sub 1) (by decide) (by decide)
      (fun hv ↦ absurd (hα_sub hv) (by decide)) (fun hv ↦ absurd (hα₀_sub hv) (by decide))
      (fun hv ↦ absurd (hβ₀_sub hv) (by decide)) hct1
    have hQ2_dvd : Q₂ ∣ H₀ := hdvd_Qj (w3Sub 2) (by decide) (by decide)
      (fun hv ↦ absurd (hα_sub hv) (by decide)) (fun hv ↦ absurd (hα₀_sub hv) (by decide))
      (fun hv ↦ absurd (hβ₀_sub hv) (by decide)) hct2
    have hQ3_dvd : Q₃ ∣ H₀ := hdvd_Qj (w3Sub 3) (by decide) (by decide)
      (fun hv ↦ absurd (hα_sub hv) (by decide)) (fun hv ↦ absurd (hα₀_sub hv) (by decide))
      (fun hv ↦ absurd (hβ₀_sub hv) (by decide)) hct3
    have hQ_irr (σ : NonTop4) (hσa : σ ∉ α₀.vars) (hσb : σ ∉ β₀.vars) :
        Irreducible (α₀ * X σ + β₀) :=
      irreducible_linear_graph hα₀_ne hσa hσb hcop₀
    have hQ1_irr : Irreducible Q₁ :=
      hQ_irr (w3Sub 1) (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
    have hQ2_irr : Irreducible Q₂ :=
      hQ_irr (w3Sub 2) (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
    have hQ3_irr : Irreducible Q₃ :=
      hQ_irr (w3Sub 3) (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
    have hQ_has (σ : NonTop4) (hσa : σ ∉ α₀.vars) (hσb : σ ∉ β₀.vars) :
        σ ∈ (α₀ * X σ + β₀).vars := by
      by_contra hnot
      have hpd := pderiv_eq_zero_of_notMem_vars hnot
      rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hσa,
        pderiv_eq_zero_of_notMem_vars hσb] at hpd
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
      exact hα₀_ne hpd
    have hQ_not_has (σ τ : NonTop4) (hne : τ ≠ σ) (hτa : τ ∉ α₀.vars) (hτb : τ ∉ β₀.vars) :
        τ ∉ (α₀ * X σ + β₀).vars := by
      intro hv
      rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h1
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
        · exact hτa h2
        · rw [vars_X] at h2; exact hne (Finset.mem_singleton.mp h2)
      · exact hτb h1
    have hQ2_prime : Prime Q₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ2_irr
    have hQ3_prime : Prime Q₃ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ3_irr
    have hQ2_not_Q1 : ¬ Q₂ ∣ Q₁ := fun hd ↦
      notMem_vars_of_dvd hQ1_irr.ne_zero hd
        (hQ_not_has (w3Sub 1) (w3Sub 2) (by decide)
          (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
        (hQ_has (w3Sub 2)
          (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
    have hQ3_not_Q1 : ¬ Q₃ ∣ Q₁ := fun hd ↦
      notMem_vars_of_dvd hQ1_irr.ne_zero hd
        (hQ_not_has (w3Sub 1) (w3Sub 3) (by decide)
          (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
        (hQ_has (w3Sub 3)
          (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
    have hQ3_not_Q2 : ¬ Q₃ ∣ Q₂ := fun hd ↦
      notMem_vars_of_dvd hQ2_irr.ne_zero hd
        (hQ_not_has (w3Sub 2) (w3Sub 3) (by decide)
          (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
        (hQ_has (w3Sub 3)
          (fun hv ↦ absurd (hα₀_sub hv) (by decide)) (fun hv ↦ absurd (hβ₀_sub hv) (by decide)))
    obtain ⟨q₁, hq₁⟩ := hQ1_dvd
    have hQ2_dvd_q1 : Q₂ ∣ q₁ := (hQ2_prime.dvd_or_dvd (hq₁ ▸ hQ2_dvd)).resolve_left hQ2_not_Q1
    obtain ⟨q₂, hq₂⟩ := hQ2_dvd_q1
    have hH0_12 : H₀ = Q₁ * Q₂ * q₂ := by rw [hq₁, hq₂]; ring
    have hQ3_not_Q12 : ¬ Q₃ ∣ Q₁ * Q₂ := fun hd ↦
      (hQ3_prime.dvd_or_dvd hd).elim hQ3_not_Q1 hQ3_not_Q2
    have hQ3_dvd_q2 : Q₃ ∣ q₂ := (hQ3_prime.dvd_or_dvd (hH0_12 ▸ hQ3_dvd)).resolve_left hQ3_not_Q12
    obtain ⟨q₃, hq₃⟩ := hQ3_dvd_q2
    have hQ123_dvd : Q₁ * Q₂ * Q₃ ∣ H₀ := ⟨q₃, by rw [hH0_12, hq₃]; ring⟩
    -- Degree count in `bSub` (`d₁`) and `w1Sub 1` (`d₂`)
    have hQ_deg (v : NonTop4) (hv : v ∈ ({bSub, w1Sub 1} : Finset NonTop4)) :
        (Q₁ * Q₂ * Q₃).degreeOf v = 3 * max (α₀.degreeOf v) (β₀.degreeOf v) := by
      have hne1 : w3Sub 1 ≠ v := fun he ↦ absurd (he ▸ hv) (by decide)
      have hne2 : w3Sub 2 ≠ v := fun he ↦ absurd (he ▸ hv) (by decide)
      have hne3 : w3Sub 3 ≠ v := fun he ↦ absurd (he ▸ hv) (by decide)
      have h1 := degreeOf_linear_graph_eq_max (K := K) hne1
        (fun h' ↦ absurd (hα₀_sub h') (by decide)) (fun h' ↦ absurd (hβ₀_sub h') (by decide))
      have h2 := degreeOf_linear_graph_eq_max (K := K) hne2
        (fun h' ↦ absurd (hα₀_sub h') (by decide)) (fun h' ↦ absurd (hβ₀_sub h') (by decide))
      have h3 := degreeOf_linear_graph_eq_max (K := K) hne3
        (fun h' ↦ absurd (hα₀_sub h') (by decide)) (fun h' ↦ absurd (hβ₀_sub h') (by decide))
      rw [degreeOf_mul_eq (mul_ne_zero hQ1_irr.ne_zero hQ2_irr.ne_zero) hQ3_irr.ne_zero,
        degreeOf_mul_eq hQ1_irr.ne_zero hQ2_irr.ne_zero, h1, h2, h3]; omega
    have hH0_deg_le (v : NonTop4) :
        H₀.degreeOf v ≤ max (α₀.degreeOf v) (β₀.degreeOf v) + hS.degreeOf v := by
      unfold H₀ clearOneSlot; simp only [rename_id, AlgHom.id_apply]
      refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 := degreeOf_aeval_zero_le (w3Sub 0) v hS
        have h2 : α₀.degreeOf v ≤ max (α₀.degreeOf v) (β₀.degreeOf v) := le_max_left _ _
        omega
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 := degreeOf_pderiv_le' (w3Sub 0) v hS
        have h2 : β₀.degreeOf v ≤ max (α₀.degreeOf v) (β₀.degreeOf v) := le_max_right _ _
        omega
    -- `bSub`: `3 d₁ ≤ d₁ + 1` → `d₁ = 0`
    have hd1_zero : max (α₀.degreeOf bSub) (β₀.degreeOf bSub) = 0 := by
      have hle1 := (degreeOf_dvd_le hH₀ hQ123_dvd bSub).trans (hH0_deg_le bSub)
      rw [hQ_deg bSub (by decide)] at hle1
      have hhb : hS.degreeOf bSub ≤ 1 := hhS_deg bSub (by decide)
      omega
    have hα₀_b : α₀.degreeOf bSub = 0 := by omega
    have hβ₀_b : β₀.degreeOf bSub = 0 := by omega
    have hα_u1 : α.degreeOf (w1Sub 1) = 0 := by
      have h1 : α₀.degreeOf (shiftS1GraphEquiv (w1Sub 1)) = α.degreeOf (w1Sub 1) :=
        degreeOf_rename_of_injective shiftS1GraphEquiv.injective (w1Sub 1)
      have h2 : shiftS1GraphEquiv (w1Sub 1) = bSub := by decide
      rw [h2, hα₀_b] at h1; exact h1.symm
    have hβ_u1 : β.degreeOf (w1Sub 1) = 0 := by
      have h1 : β₀.degreeOf (shiftS1GraphEquiv (w1Sub 1)) = β.degreeOf (w1Sub 1) :=
        degreeOf_rename_of_injective shiftS1GraphEquiv.injective (w1Sub 1)
      have h2 : shiftS1GraphEquiv (w1Sub 1) = bSub := by decide
      rw [h2, hβ₀_b] at h1; exact h1.symm
    -- `w1Sub 1`: `3 d₂ ≤ d₂ + 3` → `d₂ ≤ 1`
    have hd2_le1 : max (α₀.degreeOf (w1Sub 1)) (β₀.degreeOf (w1Sub 1)) ≤ 1 := by
      have hle2 := (degreeOf_dvd_le hH₀ hQ123_dvd (w1Sub 1)).trans (hH0_deg_le (w1Sub 1))
      rw [hQ_deg (w1Sub 1) (by decide)] at hle2
      have hhu : hS.degreeOf (w1Sub 1) ≤ 3 :=
        (degreeOf_dvd_le hAS ⟨α, hAeq⟩ (w1Sub 1)).trans (degreeOf_rename_s1Collapse4_u1_le hAdeg)
      omega
    have hα_W : α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 := by
      have h1 : α₀.degreeOf (shiftS1GraphEquiv (w2Sub 1 2 (by decide))) =
          α.degreeOf (w2Sub 1 2 (by decide)) :=
        degreeOf_rename_of_injective shiftS1GraphEquiv.injective (w2Sub 1 2 (by decide))
      have h2 : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
      rw [h2] at h1; omega
    have hβ_W : β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 := by
      have h1 : β₀.degreeOf (shiftS1GraphEquiv (w2Sub 1 2 (by decide))) =
          β.degreeOf (w2Sub 1 2 (by decide)) :=
        degreeOf_rename_of_injective shiftS1GraphEquiv.injective (w2Sub 1 2 (by decide))
      have h2 : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
      rw [h2] at h1; omega
    have hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) := by
      intro v hv
      have hm := hα_sub hv
      simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact absurd hα_u1 (mem_vars_iff_degreeOf_ne_zero.mp hv)
      · exact Finset.mem_singleton_self _
    have hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) := by
      intro v hv
      have hm := hβ_sub hv
      simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact absurd hβ_u1 (mem_vars_iff_degreeOf_ne_zero.mp hv)
      · exact Finset.mem_singleton_self _
    exact ⟨hα_subW, hβ_subW, hα_W, hβ_W, hQ123_dvd⟩

/-- **Strictly narrower Class `(A-nc)` residual:** supplies all three graph-vanishing loci
`Λ₂₃, Λ₁₃, Λ₁₂` AND the Subcase-I Möbius (`f = μ(W)`) / Subcase-II (`Q₀ ∣ hS`) dichotomy. -/
def GapLeafBetaClassAncNarrow (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
    ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
    rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0 →
    ∀ hS α β : MvPolynomial NonTop4 K,
      hS ≠ 0 → α ≠ 0 →
      (∀ q : MvPolynomial NonTop4 K, q ∣ α → q ∣ β → IsUnit q) →
      α.vars ⊆ ({w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) →
      β.vars ⊆ ({w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) →
      (α.vars.Nonempty ∨ β.vars.Nonempty) →
      rename s1Collapse4 (topASub P) = hS * α →
      rename s1Collapse4 (topBSub P) = hS * β →
      clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0 →
      clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0 →
      clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0 →
      clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0 →
      clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0 →
      clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0 →
      ((α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) ∧
          β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) ∧
          α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 ∧
          β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 ∧
          (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) ∣
            clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β) hS) ∨
        (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS) →
      False

/-- **Strictly narrower reduction:** `GapLeafBetaClassAncNarrow K → GapLeafBetaClassAnc K`. -/
theorem gapLeafBetaClassAnc_of_narrow [Infinite K] (hN : GapLeafBetaClassAncNarrow K) :
    GapLeafBetaClassAnc K := by
  intro P h h5c hnI1 hn4 hy0 hS α β hhS hα hcop hα_sub hβ_sub hnc hAeq hBeq hL23A hL23B
  obtain ⟨hL13A, hL13B⟩ :=
    s1_lambda13_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨hL12A, hL12B⟩ :=
    s1_lambda12_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hdich :=
    classAnc_subcaseI_mobius_or_subcaseII h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  exact hN P h h5c hnI1 hn4 hy0 hS α β hhS hα hcop hα_sub hβ_sub hnc hAeq hBeq
    hL23A hL23B hL13A hL13B hL12A hL12B hdich

end LeafBetaH2Phi23

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
