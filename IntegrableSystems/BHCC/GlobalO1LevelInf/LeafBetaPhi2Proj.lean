module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaPhi2Edge
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH13Y2

/-!
# Projective transfer on `φ₂` and the locus `Λ₁₃` (`LeafBetaPhi2Proj`)

Discharges the `hA0 : rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0` hypothesis of
`LeafBetaPhi2Solve` and `LeafBetaPhi2Edge` (Lemma 7 of `draft-1.md` of round
`o1-leaf-beta-caseb-empty-20261201`), and establishes the pointwise `Λ₁₃` locus
(`stratum5c_phi2_upper3_zero_at`, Lemma 8).

* `clearedCollapseUpper_eq_rename_upperA4`, `clearedCollapseUpper_eq_rename_upperB4`:
  polynomial identities valid for every `φ` (including when some lower slope vanishes on `φ`).
* `eval_clearedCollapseUpper_of_lowerA_zero`: when `lowerA4 j₀` vanishes and all other `lowerA4 k`
  (`k ≠ r, j₀`) are nonzero, `clearedCollapseUpper P φ r R` evaluates to
  `(-lowerB4 j₀) * (∏ k ≠ r, j₀, lowerA4 k) * eval prof (pderiv (upSlot r j₀) R)`.
* `stratum5c_phi2_lowerA0_ne_zero`: in Stratum 5c with `y₀` alive on `S₁`,
  `rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0` (excluding both `A₀ = B₀ = 0` via the
  pointwise `c₀` identity and `A₀ = 0, B₀ ≠ 0` via `eval_clearedCollapseUpper_of_lowerA_zero`).
* `stratum5c_phi2_lower0_solve_uncond`, `stratum5c_phi2_upper34_degenerate_uncond`:
  unconditional versions of `LeafBetaPhi2Solve` / `LeafBetaPhi2Edge` using `h13Alive_y1`.
* `stratum5c_phi2_upper3_zero_at`: **`A = B = 0` on `Λ₁₃`, pointwise.**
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

section LeafBetaPhi2Proj

variable {K : Type*} [Field K]

/-! ## 1. Polynomial identity between `clearedCollapseUpper` and `upperA4`/`upperB4` -/

private theorem rename_id_eq_proj (φ : InitialVertex 4 → InitialVertex 4)
    (x : MvPolynomial (InitialVertex 4) K) :
    rename φ (rename id x) = rename φ x := by
  simp [rename_rename, Function.comp_id]

private theorem rename_neg_id_eq_proj (φ : InitialVertex 4 → InitialVertex 4)
    (x : MvPolynomial (InitialVertex 4) K) :
    rename φ (-rename id x) = -rename φ x := by
  simp [map_neg, rename_rename, Function.comp_id]

private theorem eval_neg_rename_eq_proj (a : InitialData 4 K)
    (φ : InitialVertex 4 → InitialVertex 4) (x : MvPolynomial (InitialVertex 4) K) :
    eval a (-rename φ x) = -eval (a ∘ φ) x := by
  rw [map_neg, eval_rename]

theorem rename_clearedCollapseUpper (P : MvPolynomial (Vertex 4) K)
    (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) (R : MvPolynomial NonTop4 K) :
    rename φ (clearedCollapseUpper P id r R) = clearedCollapseUpper P φ r R := by
  classical
  simp only [clearedCollapseUpper, map_sum, map_mul, rename_C, map_prod]
  refine Finset.sum_congr rfl fun d _ ↦ congrArg _ (Finset.prod_congr rfl fun v _ ↦ ?_)
  split_ifs with hw hd
  · simp [map_pow, rename_X]
  · exact rename_id_eq_proj φ _
  · exact rename_neg_id_eq_proj φ _

theorem clearedCollapseUpper_id_topASub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (r : Fin 5) :
    clearedCollapseUpper P id r (topASub P) = upperA4 (polyFn P) r := by
  classical
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have htopA_ne : topASub P ≠ 0 := (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
  have hlow_ne (k : Fin 5) : lowerA4 (polyFn P) k ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective k))).mpr htopA_ne
  set G : MvPolynomial (InitialVertex 4) K := ∏ k ∈ Finset.univ.erase r, lowerA4 (polyFn P) k
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlow_ne k
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG fun a ha ↦ ?_)
  rw [map_sub, sub_eq_zero]
  have hlow (k : Fin 5) (hkr : k ≠ r) : eval a (lowerA4 (polyFn P) k) ≠ 0 := by
    rw [map_prod] at ha
    exact Finset.prod_ne_zero_iff.mp ha k (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩)
  have h1 := eval_clearedCollapseUpper_erase (P := P) id r (topASub P) hAdeg a hlow
  have h2 := eval_upperA4_of_lowerA4_ne_zero hMA a r hlow
  dsimp only at h2
  rw [h1, h2]
  rfl

theorem clearedCollapseUpper_id_topBSub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (r : Fin 5) :
    clearedCollapseUpper P id r (topBSub P) = upperB4 (polyFn P) r := by
  classical
  have hMA := h.multiAffine
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have htopA_ne : topASub P ≠ 0 := (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
  have hlow_ne (k : Fin 5) : lowerA4 (polyFn P) k ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective k))).mpr htopA_ne
  set G : MvPolynomial (InitialVertex 4) K := ∏ k ∈ Finset.univ.erase r, lowerA4 (polyFn P) k
  have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlow_ne k
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG fun a ha ↦ ?_)
  rw [map_sub, sub_eq_zero]
  have hlow (k : Fin 5) (hkr : k ≠ r) : eval a (lowerA4 (polyFn P) k) ≠ 0 := by
    rw [map_prod] at ha
    exact Finset.prod_ne_zero_iff.mp ha k (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩)
  have h1 := eval_clearedCollapseUpper_erase (P := P) id r (topBSub P) hBdeg a hlow
  have h2 := eval_upperB4_of_lowerA4_ne_zero hMA a r hlow
  dsimp only at h2
  rw [h1, h2]
  rfl

theorem clearedCollapseUpper_eq_rename_upperA4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) :
    clearedCollapseUpper P φ r (topASub P) = rename φ (upperA4 (polyFn P) r) := by
  rw [← rename_clearedCollapseUpper, clearedCollapseUpper_id_topASub h r]

theorem clearedCollapseUpper_eq_rename_upperB4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) :
    clearedCollapseUpper P φ r (topBSub P) = rename φ (upperB4 (polyFn P) r) := by
  rw [← rename_clearedCollapseUpper, clearedCollapseUpper_id_topBSub h r]

/-! ## 2. Evaluation of `clearedCollapseUpper` when one lower slope vanishes -/

private theorem weight_upSlot_not_lt (r j₀ : Fin 5) (hjr : j₀ ≠ r) :
    ¬ Cube.weight (Fin.insertNth r true (upSlot r j₀).1) < 4 := by
  revert r j₀ hjr; decide

private theorem missCoord_upSlot_eq (r j₀ : Fin 5) (hjr : j₀ ≠ r) :
    missCoord (Fin.insertNth r true (upSlot r j₀).1) = j₀ := by
  revert r j₀ hjr; decide

private theorem upSlot_unique_missCoord (r j₀ : Fin 5) (hjr : j₀ ≠ r) (v : NonTop4)
    (hw : ¬ Cube.weight (Fin.insertNth r true v.1) < 4) :
    missCoord (Fin.insertNth r true v.1) = j₀ ↔ v = upSlot r j₀ := by
  revert r j₀ hjr v hw; decide

private theorem eval_pderiv_eq_sum_support {R : MvPolynomial NonTop4 K}
    (hR : ∀ v : NonTop4, R.degreeOf v ≤ 1) (σ : NonTop4) (g : NonTop4 → K) :
    eval g (pderiv σ R) =
      ∑ d ∈ R.support, if d σ = 0 then 0 else
        R.coeff d * ∏ v ∈ Finset.univ.erase σ, g v ^ d v := by
  classical
  conv_lhs => rw [R.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdσ : d σ ≤ 1 := (monomial_le_degreeOf σ hd).trans (hR σ)
  rw [pderiv_monomial]
  interval_cases h : d σ
  · simp
  · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_one, mul_one, eval_monomial]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ)]
    have hs : (d - Finsupp.single σ 1 : NonTop4 →₀ ℕ) σ = 0 := by
      simp [Finsupp.tsub_apply, h]
    rw [hs, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvs : v ≠ σ := (Finset.mem_erase.mp hv).1
    have hdv : (d - Finsupp.single σ 1 : NonTop4 →₀ ℕ) v = d v := by
      simp [Finsupp.tsub_apply, hvs]
    rw [hdv]

/-- **Evaluation of `clearedCollapseUpper` when `lowerA4 j₀ = 0` and the other three slopes are
nonzero.** -/
theorem eval_clearedCollapseUpper_of_lowerA_zero {P : MvPolynomial (Vertex 4) K}
    (φ : InitialVertex 4 → InitialVertex 4) {r j₀ : Fin 5} (hjr : j₀ ≠ r)
    (R : MvPolynomial NonTop4 K) (hR : ∀ v : NonTop4, R.degreeOf v ≤ 1) (a : InitialData 4 K)
    (hA0 : eval (a ∘ φ) (lowerA4 (polyFn P) j₀) = 0)
    (hlow_nz : ∀ k : Fin 5, k ≠ r → k ≠ j₀ → eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) :
    eval a (clearedCollapseUpper P φ r R) =
      (-eval (a ∘ φ) (lowerB4 (polyFn P) j₀)) *
        (∏ k ∈ (Finset.univ.erase r).erase j₀, eval (a ∘ φ) (lowerA4 (polyFn P) k)) *
        eval (collapseUpperProf P φ a r) (pderiv (upSlot r j₀) R) := by
  classical
  set σ := upSlot r j₀ with hσ
  have hprod_bij : (∏ k ∈ (Finset.univ.erase r).erase j₀, eval (a ∘ φ) (lowerA4 (polyFn P) k)) =
      ∏ v ∈ Finset.univ.erase σ, if Cube.weight (Fin.insertNth r true v.1) < 4 then (1 : K)
        else eval (a ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) := by
    have hbij_full : (∏ k ∈ Finset.univ.erase r,
        if k = j₀ then (1 : K) else eval (a ∘ φ) (lowerA4 (polyFn P) k)) =
        ∏ v : NonTop4, if Cube.weight (Fin.insertNth r true v.1) < 4 then (1 : K)
          else if missCoord (Fin.insertNth r true v.1) = j₀ then (1 : K)
          else eval (a ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth r true v.1) < 4)]
      have h1 : ∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth r true v.1) < 4),
          (if Cube.weight (Fin.insertNth r true v.1) < 4 then (1 : K)
            else if missCoord (Fin.insertNth r true v.1) = j₀ then (1 : K)
            else eval (a ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1)))) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
      rw [h1, one_mul]
      have hstep1 : (∏ k ∈ Finset.univ.erase r,
          if k = j₀ then (1 : K) else eval (a ∘ φ) (lowerA4 (polyFn P) k)) =
          ∏ s : Fin 4, if r.succAbove s = j₀ then (1 : K)
            else eval (a ∘ φ) (lowerA4 (polyFn P) (r.succAbove s)) := by
        symm
        refine Finset.prod_bij (fun (s : Fin 4) _ ↦ r.succAbove s)
          (fun s _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r s, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_ (fun _ _ ↦ rfl)
        intro k hk; obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
        exact ⟨s, Finset.mem_univ s, rfl⟩
      rw [hstep1]
      refine Finset.prod_bij (fun (s : Fin 4) _ ↦ ⟨lagW3 s, lagW3_ne_top4V s⟩) ?_ ?_ ?_ ?_
      · intro s _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp only; have hwt := weight_insertNth_true' r (lagW3 s); have := weight_lagW3 s; omega
      · intro s1 _ s2 _ heq
        exact (by decide : ∀ a b : Fin 4, lagW3 a = lagW3 b → a = b) s1 s2 (congrArg Subtype.val heq)
      · intro v hv
        have hge : ¬ Cube.weight (Fin.insertNth r true v.1) < 4 := (Finset.mem_filter.mp hv).2
        have hw3 : Cube.weight v.1 = 3 := by
          have h1' := weight_insertNth_true' r v.1
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        exact ⟨lagW3Idx v.1, Finset.mem_univ _, Subtype.ext (lagW3_lagW3Idx' v.1 hw3)⟩
      · intro s _
        dsimp only; have hwt := weight_insertNth_true' r (lagW3 s); have := weight_lagW3 s
        have hnotlt : ¬ Cube.weight (Fin.insertNth r true (lagW3 s)) < 4 := by omega
        rw [if_neg hnotlt, missCoord_insertNth_true_lagW3_eq r s]
    have hl : (∏ k ∈ (Finset.univ.erase r).erase j₀, eval (a ∘ φ) (lowerA4 (polyFn P) k)) =
        ∏ k ∈ Finset.univ.erase r, if k = j₀ then (1 : K) else eval (a ∘ φ) (lowerA4 (polyFn P) k) := by
      rw [← Finset.mul_prod_erase (Finset.univ.erase r) _ (Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ _⟩)]
      simp only [↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun k hk ↦ by rw [if_neg (Finset.mem_erase.mp hk).1]
    rw [hl, hbij_full, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ)]
    have hσ1 : (if Cube.weight (Fin.insertNth r true σ.1) < 4 then (1 : K)
        else if missCoord (Fin.insertNth r true σ.1) = j₀ then (1 : K)
        else eval (a ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true σ.1)))) = 1 := by
      rw [if_neg (weight_upSlot_not_lt r j₀ hjr), if_pos (missCoord_upSlot_eq r j₀ hjr)]
    rw [hσ1, one_mul]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
    · simp [hw]
    · rw [if_neg hw, if_neg hw, if_neg]
      intro hm
      exact (Finset.mem_erase.mp hv).1 ((upSlot_unique_missCoord r j₀ hjr v hw).mp hm)
  rw [clearedCollapseUpper, map_sum, eval_pderiv_eq_sum_support hR σ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdσ : d σ ≤ 1 := (monomial_le_degreeOf σ hd).trans (hR σ)
  rw [map_mul, eval_C, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ σ)]
  have hnotlt : ¬ Cube.weight (Fin.insertNth r true σ.1) < 4 := weight_upSlot_not_lt r j₀ hjr
  have hmc : missCoord (Fin.insertNth r true σ.1) = j₀ := missCoord_upSlot_eq r j₀ hjr
  interval_cases h : d σ
  · simp only [↓reduceIte, hnotlt, ↓reduceDIte, hmc, eval_rename, hA0, zero_mul, mul_zero]
  · simp only [Nat.reduceEqDiff, ↓reduceIte, hnotlt, ↓reduceDIte, hmc, eval_neg_rename_eq_proj]
    have htail : (∏ v ∈ Finset.univ.erase σ, eval a (if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
          X (φ ⟨Fin.insertNth r true v.1, hw⟩) ^ d v
        else
          let k := missCoord (Fin.insertNth r true v.1)
          if d v = 0 then rename φ (lowerA4 (polyFn P) k) else -rename φ (lowerB4 (polyFn P) k))) =
        (∏ k ∈ (Finset.univ.erase r).erase j₀, eval (a ∘ φ) (lowerA4 (polyFn P) k)) *
          ∏ v ∈ Finset.univ.erase σ, (collapseUpperProf P φ a r v) ^ d v := by
      rw [hprod_bij, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hdv : d v ≤ 1 := (monomial_le_degreeOf v hd).trans (hR v)
      by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
      · simp only [hw, ↓reduceDIte, ↓reduceIte, one_mul, map_pow, eval_X, collapseUpperProf]
      · simp only [hw, ↓reduceDIte, ↓reduceIte, collapseUpperProf]
        have hne_j0 : missCoord (Fin.insertNth r true v.1) ≠ j₀ := fun hm ↦
          (Finset.mem_erase.mp hv).1 ((upSlot_unique_missCoord r j₀ hjr v hw).mp hm)
        have hw3 : Cube.weight v.1 = 3 := by
          have h1' := weight_insertNth_true' r v.1
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        have hne_r : missCoord (Fin.insertNth r true v.1) ≠ r := by
          rw [missCoord_insertNth_true_wt3' r v.1 hw3]; exact Fin.succAbove_ne r _
        interval_cases hdve : d v
        · simp [eval_rename]
        · simp only [pow_one, Nat.reduceEqDiff, ↓reduceIte, eval_neg_rename_eq_proj]
          exact (mul_div_cancel₀ _ (hlow_nz _ hne_r hne_j0)).symm
    rw [htail]; ring

theorem eval_update_eq_zero_of_pderiv_zero_and_zero {R : MvPolynomial NonTop4 K} {σ : NonTop4}
    (hR : R.degreeOf σ ≤ 1) (g : NonTop4 → K) (s : K)
    (hs : eval (update g σ s) R = 0) (hp : eval g (pderiv σ R) = 0) (c : K) :
    eval (update g σ c) R = 0 := by
  have hc := eval_update_of_degreeOf_le_one hR g c
  have hs' := eval_update_of_degreeOf_le_one hR g s
  rw [hp, mul_zero, zero_add] at hc hs'
  rw [hc, ← hs', hs]

/-! ## 3. Lower `0` of `φ₂` has nonzero slope (`A₀ ≠ 0`) -/

private theorem phi2_lowerA_succ_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (j : Fin 4) : rename phi2Collapse5 (lowerA4 (polyFn P) j.succ) ≠ 0 := by
  have hMA := h.multiAffine
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) (pairAlive_y0 h)
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  have hA13 : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
    h13Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA h13Collapse_y0_iff h0)
  fin_cases j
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

private theorem phi2_clearedUpperW0_ne_zero_uncond [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (u : NonTop4) : clearedUpperW P phi2Collapse5 0 u ≠ 0 := by
  have hy13 := h13Alive_y0 h
  refine clearedUpperW_ne_zero_of_slots h phi2Collapse5 0 u (fun j : Fin 4 ↦ j.succ)
    (Fin.succ_injective 4) (fun j ↦ Fin.succ_ne_zero j) (by decide)
    (fun j : Fin 4 ↦ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) phi2_upper0_inj
    phi2_upper0_ne_edge phi2_lower_ne_edge0 (fun _ ↦ w3Sub 0) phi2_lower_edge0_iff
    (fun j ↦ phi2_lowerA_succ_ne_zero h hy0S j) ?_
  intro j; fin_cases j
  · exact lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y0 h)
  · exact lower_rename_ne_zero_of_fac phi2_lower_facS2 collEmb_phi2S2_injective hy0S
  · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide))
      (collEmb_phi2_13_injective 3 (by decide)) hy13
  · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide))
      (collEmb_phi2_13_injective 4 (by decide)) hy13

/-- **Moving `t = e` in upper `r₁` kills any `t`-independent vector `(α, β)` parallel to upper `r₁`.**
Reusable engine for excluding `A₀ = 0` (both `B₀ = 0` and `B₀ ≠ 0`) on `φ₂` and `φ₃`. -/
theorem eq_zero_of_parallel_upper_mover [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4)
    {r₁ m : Fin 5} (hmr : m ≠ r₁) (e : InitialVertex 4)
    (he_up : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4),
      φ ⟨Fin.insertNth r₁ true u.1, hw⟩ ≠ e)
    (he_other : ∀ k : Fin 5, k ≠ r₁ → k ≠ m → ∀ u : NonTop4, φ (lowerInitSub k u) ≠ e)
    (sW : NonTop4) (hWiff : ∀ u : NonTop4, φ (lowerInitSub m u) = e ↔ u = sW)
    (G : MvPolynomial (InitialVertex 4) K) (a : InitialData 4 K)
    (haG : eval a G ≠ 0)
    (hlow_a : ∀ k : Fin 5, k ≠ r₁ → eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0)
    (hWm : eval (a ∘ φ ∘ lowerInitSub m) (wronskianSub P sW) ≠ 0)
    (hWup : eval (collapseUpperProf P φ a r₁) (wronskianSub P (upSlot r₁ m)) ≠ 0)
    (α β : K)
    (hpar : ∀ t : K, eval (update a e t) G ≠ 0 →
      (∀ k : Fin 5, k ≠ r₁ → eval (update a e t ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) →
      eval (collapseUpperProf P φ (update a e t) r₁) (topASub P) * β =
        eval (collapseUpperProf P φ (update a e t) r₁) (topBSub P) * α) :
    α = 0 ∧ β = 0 := by
  classical
  have hAdeg : (topASub P).degreeOf (upSlot r₁ m) ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) _
  have hBdeg : (topBSub P).degreeOf (upSlot r₁ m) ≤ 1 := degreeOf_restrictNonTop_le hMA _
  set σ := upSlot r₁ m with hσ
  set p1 := collapseUpperProf P φ a r₁ with hp1
  set Gp : MvPolynomial (InitialVertex 4) K :=
    G * ∏ k ∈ Finset.univ.erase r₁, rename φ (lowerA4 (polyFn P) k)
  have hGp_a : eval a Gp ≠ 0 := by
    rw [map_mul, map_prod]
    exact mul_ne_zero haG (Finset.prod_ne_zero_iff.mpr fun k hk ↦ by
      rw [eval_rename]; exact hlow_a k (Finset.mem_erase.mp hk).1)
  set T : Set K := {t : K | eval (update a e t) Gp = 0}ᶜ
  have hTinf : T.Infinite := (finite_bad_line Gp a e hGp_a).infinite_compl
  have hlow_t (t : K) (ht : t ∈ T) (k : Fin 5) (hkr : k ≠ r₁) :
      eval (update a e t ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
    have h1 : eval (update a e t) Gp ≠ 0 := ht
    rw [map_mul, map_prod] at h1
    have h2 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).2 k
      (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ k⟩)
    rwa [eval_rename] at h2
  have hprof1 (t : K) : collapseUpperProf P φ (update a e t) r₁ =
      update p1 σ (lowerZ P φ (update a e t) m) := by
    funext u
    rw [collapseUpperProf_eq_sweepProf]
    unfold sweepProf
    by_cases hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4
    · have hu_ne : u ≠ σ := fun h' ↦ weight_upSlot_not_lt r₁ m hmr (hσ ▸ h' ▸ hw)
      rw [dif_pos hw, update_of_ne hu_ne,
        hp1, collapseUpperProf_eq_sweepProf]; unfold sweepProf; rw [dif_pos hw]
      exact update_of_ne (he_up u hw) _ _
    · rw [dif_neg hw]
      by_cases hu : u = σ
      · subst hu; rw [update_self, missCoord_upSlot_eq r₁ m hmr]
      · rw [update_of_ne hu, hp1, collapseUpperProf_eq_sweepProf]; unfold sweepProf; rw [dif_neg hw]
        have hne_m : missCoord (Fin.insertNth r₁ true u.1) ≠ m := fun hm ↦
          hu ((upSlot_unique_missCoord r₁ m hmr u hw).mp hm)
        have hw3 : Cube.weight u.1 = 3 := by
          have h1' := weight_insertNth_true' r₁ u.1
          have hle := Cube.CountingCompletion.weight_le u.1
          have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
          omega
        have hne_r : missCoord (Fin.insertNth r₁ true u.1) ≠ r₁ := by
          rw [missCoord_insertNth_true_wt3' r₁ u.1 hw3]; exact Fin.succAbove_ne r₁ _
        exact lowerZ_update_of_not_mem hMA φ a _ e t (he_other _ hne_r hne_m)
  have fA := eval_update_of_degreeOf_le_one hAdeg p1
  have fB := eval_update_of_degreeOf_le_one hBdeg p1
  let Rp : Polynomial K :=
    (Polynomial.C (MvPolynomial.eval (update p1 σ 0) (topASub P)) +
        Polynomial.C (MvPolynomial.eval p1 (pderiv σ (topASub P))) * Polynomial.X) *
      Polynomial.C β -
    (Polynomial.C (MvPolynomial.eval (update p1 σ 0) (topBSub P)) +
        Polynomial.C (MvPolynomial.eval p1 (pderiv σ (topBSub P))) * Polynomial.X) *
      Polynomial.C α
  have hRp (Y : K) : Rp.eval Y =
      eval (update p1 σ Y) (topASub P) * β - eval (update p1 σ Y) (topBSub P) * α := by
    simp only [Rp, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [fA Y, fB Y]; ring
  have hinj : Set.InjOn (fun t : K ↦ lowerZ P φ (update a e t) m) T := by
    intro t ht t' ht' heq
    exact lowerZ_update_inj hMA φ a m e sW hWiff hWm (hlow_t t ht m hmr) (hlow_t t' ht' m hmr) heq
  have hR0 : Rp = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Rp ((hTinf.image hinj).mono fun Y hY ↦ ?_)
    obtain ⟨t, ht, rfl⟩ := hY
    show Rp.eval _ = 0
    rw [hRp, ← hprof1]
    have hGt : eval (update a e t) G ≠ 0 := by
      have h1 : eval (update a e t) Gp ≠ 0 := ht
      rw [map_mul] at h1; exact (mul_ne_zero_iff.mp h1).1
    exact sub_eq_zero.mpr (hpar t hGt (hlow_t t ht))
  have hR1 := hRp 1
  have hRz := hRp 0
  rw [hR0, Polynomial.eval_zero] at hR1 hRz
  have gA := fA (p1 σ); have gB := fB (p1 σ)
  have gA1 := fA 1; have gB1 := fB 1
  rw [update_eq_self] at gA gB
  set A0 := eval (update p1 σ 0) (topASub P)
  set B0 := eval (update p1 σ 0) (topBSub P)
  set A' := eval p1 (pderiv σ (topASub P))
  set B' := eval p1 (pderiv σ (topBSub P))
  have h0' : A0 * β - B0 * α = 0 := by linear_combination -hRz
  have h1' : A' * β - B' * α = 0 := by linear_combination -hR1 + hRz - β * gA1 + α * gB1
  by_contra hne
  have hαβ : α ≠ 0 ∨ β ≠ 0 := by by_contra hc; push Not at hc; exact hne hc
  apply hWup
  rw [wronskianSub, map_sub, map_mul, map_mul]
  rcases hαβ with hα | hβ
  · refine mul_left_cancel₀ hα ?_
    linear_combination (α * A') * gB - (α * B') * gA - A' * h0' + A0 * h1'
  · refine mul_left_cancel₀ hβ ?_
    linear_combination (β * A') * gB - (β * B') * gA + B0 * h1' - B' * h0'

/-- **Sweeping `y₀`-line degeneracy on upper `1` of `φ₂` contradicts `pairAlive_y1`.** -/
private theorem false_of_phi2_upper1_line_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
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

set_option maxHeartbeats 1200000 in
/-- **Lower `0` of `φ₂` has nonzero slope** (discharges `hA0` in both exceptional branches
`A₀ = B₀ = 0` and `A₀ = 0, B₀ ≠ 0`). -/
theorem stratum5c_phi2_lowerA0_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0 := by
  classical
  intro hA0
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have hA_succ := phi2_lowerA_succ_ne_zero h hy0S
  have hW1 : rename (phi2Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y0 h)
  have hWup0 : clearedUpperW P phi2Collapse5 0 (upSlot 0 1) ≠ 0 :=
    phi2_clearedUpperW0_ne_zero_uncond h hy0S (upSlot 0 1)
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
    · have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      rwa [eval_rename] at h1
    · have h1 := (mul_ne_zero_iff.mp ha).2
      rw [eval_clearedUpperW hMA phi2Collapse5 0 (upSlot 0 1) a hlow] at h1
      exact right_ne_zero_of_mul h1
  -- `prof1` at `update a (edgeY5 0 1) t` does not depend on `t` outside slot `w3Sub 0`
  have hprof1_indep (a : InitialData 4 K) (t : K) (u : NonTop4) (hu : u ≠ w3Sub 0) :
      collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 u =
        collapseUpperProf P phi2Collapse5 a 1 u := by
    rw [collapseUpperProf_eq_sweepProf, collapseUpperProf_eq_sweepProf]
    unfold sweepProf
    by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
    · rw [dif_pos hw, dif_pos hw]
      exact update_of_ne (phi2_upper1_ne_e01 u hw) _ _
    · rw [dif_neg hw, dif_neg hw]
      have hne0 : missCoord (Fin.insertNth (1 : Fin 5) true u.1) ≠ 0 := fun hm ↦
        hu ((upSlot_unique_missCoord 1 0 (by decide) u hw).mp hm)
      have hw3 : Cube.weight u.1 = 3 := by
        have h1' := weight_insertNth_true' (1 : Fin 5) u.1
        have hle := Cube.CountingCompletion.weight_le u.1
        have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
        omega
      have hne1 : missCoord (Fin.insertNth (1 : Fin 5) true u.1) ≠ 1 := by
        rw [missCoord_insertNth_true_wt3' (1 : Fin 5) u.1 hw3]; exact Fin.succAbove_ne 1 _
      exact lowerZ_update_of_not_mem hMA phi2Collapse5 a _ (edgeY5 0 1 (by decide)) t
        (phi2_lower_ne_e01 _ hne1 hne0)
  by_cases hB0 : rename phi2Collapse5 (lowerB4 (polyFn P) 0) = 0
  · -- Branch 1: `A₀ = B₀ = 0` (lower 0 completely degenerate) -> pointwise `c₀` identity
    have hB0_eval (a : InitialData 4 K) : eval (a ∘ phi2Collapse5) (lowerB4 (polyFn P) 0) = 0 := by
      have := congrArg (MvPolynomial.eval a) hB0; rwa [eval_rename, map_zero] at this
    refine false_of_phi2_upper1_line_zero h Gbase hGbase_ne fun a ha c ↦ ?_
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
      · rw [update_of_ne hu, update_of_ne hu, hprof1_indep a t u hu]
    rw [hupd] at hc0
    have hEA := eval_upperA4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5)
      0 hlow_t
    have hEB := eval_upperB4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5)
      0 hlow_t
    dsimp only at hEA hEB
    have hprof0 : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
          (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) ⟨_, hw⟩
        else -eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5)
            (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5)
            (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))) =
        collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0 := rfl
    rw [hprof0] at hEA hEB
    rw [hEA, hEB] at hc0
    have hprod_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
    refine mul_left_cancel₀ hprod_ne ?_
    linear_combination hc0
  · -- Branch 2: `A₀ = 0, B₀ ≠ 0` (`Z₀ = ∞`) -> cleared cross identity gives `pderiv y₀ (A, B) = 0`
    obtain ⟨G₁, hG₁, H⟩ := stratum5c_phi1_upper2_zero_at h h5c hy0S
    set Gopen : MvPolynomial (InitialVertex 4) K :=
      Gbase * rename phi2Collapse5 (lowerB4 (polyFn P) 0) * rename swap12 G₁
    have hGopen_ne : Gopen ≠ 0 := mul_ne_zero (mul_ne_zero hGbase_ne hB0)
      ((map_ne_zero_iff _ (rename_injective _ swap12_injective)).mpr hG₁)
    refine false_of_phi2_upper1_line_zero h Gopen hGopen_ne fun a ha c ↦ ?_
    dsimp only [Gopen] at ha
    rw [map_mul, map_mul, eval_rename, eval_rename] at ha
    obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit_base a (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hB0a : eval (a ∘ phi2Collapse5) (lowerB4 (polyFn P) 0) ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hG1a : eval (a ∘ swap12) G₁ ≠ 0 := (mul_ne_zero_iff.mp ha).2
    -- First show `pderiv (w3Sub 0) A = 0` and `pderiv (w3Sub 0) B = 0` at `prof1`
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
      have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA
        (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) 0 hlow_t
      have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA
        (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) 0 hlow_t
      dsimp only at hEA0 hEB0
      have hprof0 : (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
            (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) ⟨_, hw⟩
          else -eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5)
              (lowerB4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1))) /
            eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5)
              (lowerA4 (polyFn P) (missCoord (Fin.insertNth (0 : Fin 5) true v.1)))) =
          collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0 := rfl
      rw [hprof0] at hEA0 hEB0
      have hEA1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (upperA4 (polyFn P) 1) =
          (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerB4 (polyFn P) 0)) *
            (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
              eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) k)) *
            eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) (topASub P)) := by
        rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperA4 h phi2Collapse5 1,
          ← upSlot_one_zero]
        exact eval_clearedCollapseUpper_of_lowerA_zero phi2Collapse5 (r := 1) (j₀ := 0) (by decide)
          (topASub P) hAdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
      have hEB1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (upperB4 (polyFn P) 1) =
          (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerB4 (polyFn P) 0)) *
            (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
              eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) k)) *
            eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) (topBSub P)) := by
        rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperB4 h phi2Collapse5 1,
          ← upSlot_one_zero]
        exact eval_clearedCollapseUpper_of_lowerA_zero phi2Collapse5 (r := 1) (j₀ := 0) (by decide)
          (topBSub P) hBdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
      have hpd_indep (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
          eval (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) R) =
            eval (collapseUpperProf P phi2Collapse5 a 1) (pderiv (w3Sub 0) R) := by
        have hEq : collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 =
            update (collapseUpperProf P phi2Collapse5 a 1) (w3Sub 0)
              (collapseUpperProf P phi2Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 (w3Sub 0)) := by
          funext u
          by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self]
          · rw [update_of_ne hu]; exact hprof1_indep a t u hu
        rw [hEq]
        exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
      rw [hpd_indep _ (hAdeg _)] at hEA1
      rw [hpd_indep _ (hBdeg _)] at hEB1
      rw [hEA0, hEB0, hEA1, hEB1] at hcross
      have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
      have hprod1_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_t k (Finset.mem_erase.mp hk).1
      have hfac_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) j)) *
          ((-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerB4 (polyFn P) 0)) *
            ∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
              eval (update a (edgeY5 0 1 (by decide)) t ∘ phi2Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
        mul_ne_zero hprod0_ne (mul_ne_zero (neg_ne_zero.mpr hB0t) hprod1_ne)
      refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hfac_ne)
      linear_combination -hcross
    -- Now combine `pderiv (w3Sub 0) (A, B) = 0` with the zero at `y₀ = lowerZ P φ₁ (a ∘ swap12) 0`
    set z : Fin 5 → K := fun m ↦ lowerZ P phi2Collapse5 a (Equiv.swap (1 : Fin 5) 2 m) with hz
    have hz1 : z 1 = lowerZ P phi1Collapse5 (a ∘ swap12) 1 := by
      rw [hz]
      show lowerZ P phi2Collapse5 a (Equiv.swap (1 : Fin 5) 2 1) = _
      rw [Equiv.swap_apply_left]
      exact lowerZ_phi2_two hMA a
    obtain ⟨hA2, hB2⟩ := H (a ∘ swap12) hG1a
      (update z 0 (lowerZ P phi1Collapse5 (a ∘ swap12) 0)) (by rw [update_self])
      (by rw [update_of_ne (by decide)]; exact hz1)
    rw [sweepProf_update phi1Collapse5 (a ∘ swap12) 2 z (by decide : (0 : Fin 5) ≠ 2),
      upSlot_two_zero, ← phi2_prof1_eq] at hA2 hB2
    exact ⟨eval_update_eq_zero_of_pderiv_zero_and_zero (hAdeg _) _ _ hA2 hpderiv.1 c,
      eval_update_eq_zero_of_pderiv_zero_and_zero (hBdeg _) _ _ hB2 hpderiv.2 c⟩

/-- **Proposition 7.1, unconditional.** -/
theorem stratum5c_phi2_lower0_solve_uncond [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    rename phi2Collapse5 (lowerB4 (polyFn P) 0) *
        rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) =
      rename swap12 (rename phi1Collapse5 (lowerB4 (polyFn P) 0)) *
        rename phi2Collapse5 (lowerA4 (polyFn P) 0) :=
  stratum5c_phi2_lower0_solve h h5c hy0S (stratum5c_phi2_lowerA0_ne_zero h h5c hy0S)
    (h13Alive_y1 h)

/-- **Uppers `3, 4` of `φ₂` are degenerate, unconditional.** -/
theorem stratum5c_phi2_upper34_degenerate_uncond [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) (r : Fin 5) (hr : 3 ≤ r.val) :
    clearedCollapseUpper P phi2Collapse5 r (topASub P) = 0 ∧
      clearedCollapseUpper P phi2Collapse5 r (topBSub P) = 0 :=
  stratum5c_phi2_upper34_degenerate h h5c hy0S (stratum5c_phi2_lowerA0_ne_zero h h5c hy0S)
    (h13Alive_y1 h) r hr

/-! ## 4. The locus `Λ₁₃` in pointwise form (upper `3` of `φ₂`) -/

theorem phi2_upper3_ne_sweep : ∀ (j : Fin 2) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4),
    phi2Collapse5 ⟨Fin.insertNth (3 : Fin 5) true u.1, hw⟩ ≠
      (![edgeY5 1 3 (by decide), edgeY5 3 4 (by decide)] : Fin 2 → InitialVertex 4) j := by
  decide

theorem phi2_upper3_sweep_tri : ∀ i j : Fin 2, i < j → ∀ u : NonTop4,
    phi2Collapse5 (lowerInitSub ((![1, 4] : Fin 2 → Fin 5) i) u) ≠
      (![edgeY5 1 3 (by decide), edgeY5 3 4 (by decide)] : Fin 2 → InitialVertex 4) j := by
  decide

theorem phi2_upper3_sweep_fixed : ∀ m : Fin 5, m ≠ 3 → (∀ j, (![1, 4] : Fin 2 → Fin 5) j ≠ m) →
    ∀ (j : Fin 2) (u : NonTop4), phi2Collapse5 (lowerInitSub m u) ≠
      (![edgeY5 1 3 (by decide), edgeY5 3 4 (by decide)] : Fin 2 → InitialVertex 4) j := by
  decide

theorem phi2_upper3_sweep_slot : ∀ (j : Fin 2) (u : NonTop4),
    phi2Collapse5 (lowerInitSub ((![1, 4] : Fin 2 → Fin 5) j) u) =
      (![edgeY5 1 3 (by decide), edgeY5 3 4 (by decide)] : Fin 2 → InitialVertex 4) j ↔
    u = (![w3Sub 2, w3Sub 3] : Fin 2 → NonTop4) j := by decide

theorem fin5_unswept_14_of_three : ∀ m : Fin 5, m ≠ 3 → (∀ j, (![1, 4] : Fin 2 → Fin 5) j ≠ m) →
    m = 0 ∨ m = 2 := by decide

set_option maxHeartbeats 800000 in
/-- **`A = B = 0` on `Λ₁₃`, pointwise.** Stratum 5c with `y₀` alive on `S₁`: at generic data `a`
of `φ₂`, `A` and `B` vanish at the profile of upper `3` with the solves of lowers `0, 2` at their
slots (`y₀, y₂`) and arbitrary values at the slots of lowers `1, 4` (`y₁, y₃`). -/
theorem stratum5c_phi2_upper3_zero_at [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      ∀ z : Fin 5 → K, z 0 = lowerZ P phi2Collapse5 a 0 → z 2 = lowerZ P phi2Collapse5 a 2 →
        eval (sweepProf phi2Collapse5 a 3 z) (topASub P) = 0 ∧
          eval (sweepProf phi2Collapse5 a 3 z) (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hA0 := stratum5c_phi2_lowerA0_ne_zero h h5c hy0S
  have hA := phi2_lowerA_ne_zero h hy0S hA0
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  obtain ⟨hdA, hdB⟩ := stratum5c_phi2_upper34_degenerate_uncond h h5c hy0S 3 (by decide)
  set k : Fin 2 → Fin 5 := ![1, 4]
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 1 3 (by decide), edgeY5 3 4 (by decide)]
  set s : Fin 2 → NonTop4 := ![w3Sub 2, w3Sub 3]
  set Gopen : MvPolynomial (InitialVertex 4) K :=
    ∏ m : Fin 5, rename phi2Collapse5 (lowerA4 (polyFn P) m) with hGopen
  have hGopen_ne : Gopen ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA m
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
    exact (mul_eq_zero.mp h2.symm).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m)
  refine ⟨Gopen * (∏ j, rename phi2Collapse5 (lowerA4 (polyFn P) (k j))) *
    (∏ j, lowerNC P phi2Collapse5 (k j) (v j) 0 1),
    mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA (k j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j), fun a ha z hz0 hz2 ↦ ?_⟩
  have hzf : ∀ m : Fin 5, m ≠ 3 → (∀ j, k j ≠ m) → z m = lowerZ P phi2Collapse5 a m := by
    intro m hm hmk
    rcases fin5_unswept_14_of_three m hm hmk with rfl | rfl
    · exact hz0
    · exact hz2
  exact ⟨eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi2Collapse5 3 k (by decide) (by decide) v
      phi2_upper3_ne_sweep phi2_upper3_sweep_tri phi2_upper3_sweep_fixed Gopen (fun _ ↦ 0)
      (fun _ ↦ 1) (topASub P) (hvan _ hAdeg hdA) a ha z hzf,
    eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi2Collapse5 3 k (by decide) (by decide) v
      phi2_upper3_ne_sweep phi2_upper3_sweep_tri phi2_upper3_sweep_fixed Gopen (fun _ ↦ 0)
      (fun _ ↦ 1) (topBSub P) (hvan _ hBdeg hdB) a ha z hzf⟩

end LeafBetaPhi2Proj

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
