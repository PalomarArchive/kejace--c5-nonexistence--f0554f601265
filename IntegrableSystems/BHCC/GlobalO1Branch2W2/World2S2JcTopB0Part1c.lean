module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part1b

/-!
# World II Subcase S2 (`G ≡ 0`, `Q ∈ J_c`) with `topB(Q) = 0`: Part 1c (Steps 3.2A, 3.2B, Theorem 3)

Pure-kernel formalization of Steps 3.2A, 3.2B, and top-level Theorem 3 (`y₁, y₂ ∤ Bhat`) of
`docs/conjectures/o1-s2-jc-topb0-proof.md` (accepted in `20261202-O1-s2-jc-topb0-r3`) over
**every infinite field `K` of arbitrary characteristic**:

- **Section 0:** Small local helpers (`irreducible_rename_of_injOn`,
  `sub_dvd_of_rename_eq_zero_unique_pair`, `eq_zero_of_5var_wLow_and_pderivs_zero`).
- **Section 1 (Step 3.2A):** Elimination of `B = y₀ y₁ y₃ · B'` (`y₂ ∤ B'`) when `B'` has a
  `W_low`-vanishing irreducible factor `P_y` depending on `y₂` (Subcases 3.2A(i) and 3.2A(ii),
  including explicit `N₁ ≠ 0` and clean `L`-adic power cancellation).
- **Section 2 (Step 3.2B):** Elimination of `B = y₀ y₁ y₃ · B'` (`y₂ ∤ B'`) when no
  `W_low`-vanishing irreducible factor of `B'` depends on `y₂` (unimodular 5-var lemma,
  admissible `j* ∈ {1, 2}`, `P* ∣ G`, and call to `false_of_sweep_upper0_on_le2_factor`).
- **Section 3 (Theorem 3):** `not_dvd_y1_and_not_dvd_y2_Bhat` (closing `y₂` via reversal).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
open IntegrableSystems.BHCC.GlobalO1LevelInf

noncomputable section

section TopB0Part1c

variable {K : Type*} [Field K]

/-! ## Section 0. Local Helpers -/

theorem evalZeroVar_X_self {σ : Type*} [DecidableEq σ] (w₀ : σ) :
    evalZeroVar w₀ (X w₀ : MvPolynomial σ K) = 0 := by
  simp [evalZeroVar]

theorem irreducible_X_mv {σ : Type*} [DecidableEq σ] (v : σ) :
    Irreducible (X v : MvPolynomial σ K) := by
  have hdeg : (X v : MvPolynomial σ K).totalDegree = 1 := MvPolynomial.totalDegree_X v
  have hne : (X v : MvPolynomial σ K) ≠ 0 := X_ne_zero v
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hC := eq_C_of_isUnit hu
    rw [hC, totalDegree_C] at hdeg; exact zero_ne_one hdeg
  · have ha : a ≠ 0 := fun h0 ↦ hne (by rw [hab, h0, zero_mul])
    have hb : b ≠ 0 := fun h0 ↦ hne (by rw [hab, h0, mul_zero])
    have hsum : a.totalDegree + b.totalDegree = 1 := by
      rw [← hdeg, hab, totalDegree_mul_of_isDomain ha hb]
    have hcase : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
    rcases hcase with ha0 | hb0
    · left
      rw [totalDegree_eq_zero_iff_eq_C.mp ha0]
      exact isUnit_C_of_ne_zero fun h0 ↦ ha (by rw [totalDegree_eq_zero_iff_eq_C.mp ha0, h0, map_zero])
    · right
      rw [totalDegree_eq_zero_iff_eq_C.mp hb0]
      exact isUnit_C_of_ne_zero fun h0 ↦ hb (by rw [totalDegree_eq_zero_iff_eq_C.mp hb0, h0, map_zero])

theorem pderiv_rename_of_unique_preimage' {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → τ) (v : σ) (hf : ∀ y, f y = f v ↔ y = v) (F : MvPolynomial σ K) :
    pderiv (f v) (rename f F) = rename f (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, rename_X, pderiv_mul']
    by_cases hu : u = v
    · subst hu
      rw [pderiv_X_self, pderiv_X_self, map_add, map_mul, map_mul, rename_X, map_one, ih]
    · have hne : f u ≠ f v := fun he ↦ hu ((hf u).mp he)
      rw [pderiv_X_of_ne (Ne.symm hu), pderiv_X_of_ne hne.symm, mul_zero, zero_add,
        mul_zero, zero_add, map_mul, rename_X, ih]

theorem updW3_eq_updates_rev {g : NonTop4 → K} (z₀ z₁ z₂ z₃ : K) :
    updW3 g ![z₀, z₁, z₂, z₃] =
      update (update (update (update g (w3Sub 3) z₃) (w3Sub 2) z₂) (w3Sub 1) z₁) (w3Sub 0) z₀ := by
  funext u; rw [updW3_eq_updates]
  by_cases h0 : u = w3Sub 0; · subst h0; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
  by_cases h1 : u = w3Sub 1; · subst h1; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
  by_cases h2 : u = w3Sub 2; · subst h2; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
  by_cases h3 : u = w3Sub 3; · subst h3; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
  simp [h0, h1, h2, h3]

theorem updW3_eq_updates_slice {g : NonTop4 → K} (z₀ z₁ z₂ z₃ : K) :
    updW3 g ![z₀, z₁, z₂, z₃] =
      update (update (update (update g (w3Sub 2) z₂) (w3Sub 3) z₃) (w3Sub 1) z₁) (w3Sub 0) z₀ := by
  funext u; rw [updW3_eq_updates]
  by_cases h0 : u = w3Sub 0; · subst h0; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
  by_cases h1 : u = w3Sub 1; · subst h1; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
  by_cases h2 : u = w3Sub 2; · subst h2; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
  by_cases h3 : u = w3Sub 3; · subst h3; simp [(by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
  simp [h0, h1, h2, h3]

/-- Renaming an irreducible polynomial along a map injective on its `vars` preserves irreducibility. -/
theorem irreducible_rename_of_injOn [Infinite K] {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] {f : σ → τ} {P : MvPolynomial σ K}
    (hinj : ∀ u ∈ P.vars, ∀ v ∈ P.vars, f u = f v → u = v)
    (hP : Irreducible P) :
    Irreducible (rename f P) := by
  classical
  let S := {u : σ // u ∈ P.vars}
  have hsub : Injective (Subtype.val : S → σ) := Subtype.val_injective
  have hfS : Injective (f ∘ Subtype.val : S → τ) := fun a b hab ↦ Subtype.ext (hinj a.1 a.2 b.1 b.2 hab)
  obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) hsub (p := P)
    (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hP'_irr : Irreducible P' := by
    refine ⟨fun hu ↦ hP.not_isUnit (by rw [← hP']; exact hu.map _), fun a b hab ↦ ?_⟩
    rcases hP.isUnit_or_isUnit (by rw [← hP', hab, map_mul]) with ha | hb
    · left
      have hC := eq_C_of_isUnit ha
      have hne : (rename Subtype.val a).coeff 0 ≠ 0 := fun hc ↦ ha.ne_zero (by rw [hC, hc, map_zero])
      have ha_eq : a = C ((rename Subtype.val a).coeff 0) :=
        rename_injective _ hsub (by rw [rename_C]; exact hC)
      rw [ha_eq]; exact isUnit_C_of_ne_zero hne
    · right
      have hC := eq_C_of_isUnit hb
      have hne : (rename Subtype.val b).coeff 0 ≠ 0 := fun hc ↦ hb.ne_zero (by rw [hC, hc, map_zero])
      have hb_eq : b = C ((rename Subtype.val b).coeff 0) :=
        rename_injective _ hsub (by rw [rename_C]; exact hC)
      rw [hb_eq]; exact isUnit_C_of_ne_zero hne
  rw [← hP', rename_rename]
  refine ⟨fun hu ↦ hP'_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · have hC := eq_C_of_isUnit hu
    have hne : (rename (f ∘ Subtype.val) P').coeff 0 ≠ 0 := fun hc ↦ hu.ne_zero (by rw [hC, hc, map_zero])
    have hEq : P' = C ((rename (f ∘ Subtype.val) P').coeff 0) :=
      rename_injective _ hfS (by rw [rename_C]; exact hC)
    rw [hEq]; exact isUnit_C_of_ne_zero hne
  · have ha_ne : a ≠ 0 := fun h0 ↦ hP'_irr.ne_zero (rename_injective _ hfS (by rw [hab, h0, zero_mul, map_zero]))
    have hb_ne : b ≠ 0 := fun h0 ↦ hP'_irr.ne_zero (rename_injective _ hfS (by rw [hab, h0, mul_zero, map_zero]))
    have hvars_sub (F G : MvPolynomial τ K) (hF : F ≠ 0) (hFG : F * G = rename (f ∘ Subtype.val) P') :
        ∀ w ∈ G.vars, ∃ u : S, (f ∘ Subtype.val) u = w := by
      intro w hw; by_contra hnot
      have hnotFG : w ∉ (rename (f ∘ Subtype.val) P').vars := fun hm ↦ by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ P' hm)
        exact hnot ⟨u, rfl⟩
      have hnotF : w ∉ F.vars := fun hmF ↦ by
        have hFdeg : 1 ≤ F.degreeOf w := Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hmF)
        have hFGdeg : (F * G).degreeOf w = 0 := notMem_vars_iff_degreeOf_eq_zero.mp (hFG.symm ▸ hnotFG)
        have hle := degreeOf_dvd_le (by rw [hFG]; intro h0; exact hP'_irr.ne_zero (rename_injective _ hfS (h0.trans (map_zero _).symm)))
          ⟨G, rfl⟩ w
        omega
      exact notMem_vars_of_mul_notMem_vars hF hnotF (hFG.symm ▸ hnotFG) hw
    obtain ⟨a', ha'⟩ := exists_rename_eq_of_vars_subset (K := K) hfS (p := a)
      (hvars_sub b a hb_ne (by rw [mul_comm, ← hab]))
    obtain ⟨b', hb'⟩ := exists_rename_eq_of_vars_subset (K := K) hfS (p := b)
      (hvars_sub a b ha_ne hab.symm)
    have hmul : P' = a' * b' := rename_injective _ hfS (by rw [map_mul, ha', hb', hab])
    rcases hP'_irr.isUnit_or_isUnit hmul with hu | hu
    · exact Or.inl (by rw [← ha']; exact hu.map _)
    · exact Or.inr (by rw [← hb']; exact hu.map _)

/-- General unique-collision-pair divisibility (for `s1Collapse4`, `s1c3`, or any `c : NonTop4 → τ`). -/
theorem sub_dvd_of_rename_eq_zero_unique_pair [Infinite K] {τ : Type*} [DecidableEq τ]
    {c : NonTop4 → τ} {u v : NonTop4} (huv : c u = c v) {P : MvPolynomial NonTop4 K}
    (hdeg : ∀ w : NonTop4, P.degreeOf w ≤ 1)
    (hinj : ∀ w₁ ∈ P.vars, ∀ w₂ ∈ P.vars, c w₁ = c w₂ →
      w₁ = w₂ ∨ (w₁ = u ∧ w₂ = v) ∨ (w₁ = v ∧ w₂ = u))
    (hdist : ∀ w ∈ P.vars, w ≠ u → w ≠ v → c w ≠ c u)
    (hzero : rename c P = 0) :
    (X u - X v : MvPolynomial NonTop4 K) ∣ P := by
  let c₁₁ := pderiv u (pderiv v P)
  let c₁₀ := pderiv u (evalZeroVar v P)
  let c₀₁ := evalZeroVar u (pderiv v P)
  let c₀₀ := evalZeroVar u (evalZeroVar v P)
  have hdec : P = c₀₀ + X u * c₁₀ + X v * c₀₁ + X u * X v * c₁₁ := by
    have hv := eq_X_mul_pderiv_add_evalZeroVar (hdeg v)
    have hup := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le v u P).trans (hdeg u))
    have hue := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le v u P).trans (hdeg u))
    dsimp only [c₁₁, c₁₀, c₀₁, c₀₀]
    conv_lhs => rw [hv, hup, hue]
    ring
  have hvars_sub (F : MvPolynomial NonTop4 K)
      (hsub : F.vars ⊆ P.vars) (hnu : u ∉ F.vars) (hnv : v ∉ F.vars) :
      c u ∉ (rename c F).vars ∧ (rename c F = 0 → F = 0) := by
    refine ⟨fun hmem ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename c F hmem)
      exact hdist w (hsub hw) (fun e ↦ hnu (e ▸ hw)) (fun e ↦ hnv (e ▸ hw)) heq
    · by_contra hFne
      let S := {w : NonTop4 // w ∈ F.vars}
      obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := F)
        (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
      have hinjS : Injective (fun w : S ↦ c w.1) := fun a b hab ↦ Subtype.ext <| by
        rcases hinj a.1 (hsub a.2) b.1 (hsub b.2) hab with h1 | ⟨ha, _⟩ | ⟨_, hb⟩
        · exact h1
        · exact absurd (ha ▸ a.2) hnu
        · exact absurd (hb ▸ b.2) hnu
      rw [← hF', rename_rename] at h0
      exact hFne (by rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero])
  have hc00_s : c₀₀.vars ⊆ P.vars := (vars_evalZeroVar_subset u _).trans (vars_evalZeroVar_subset v P)
  have hc10_s : c₁₀.vars ⊆ P.vars := (vars_pderiv_sub u _).trans (vars_evalZeroVar_subset v P)
  have hc01_s : c₀₁.vars ⊆ P.vars := (vars_evalZeroVar_subset u _).trans (vars_pderiv_sub v P)
  have hc11_s : c₁₁.vars ⊆ P.vars := (vars_pderiv_sub u _).trans (vars_pderiv_sub v P)
  have hc00_nu : u ∉ c₀₀.vars := notMem_vars_evalZeroVar u _
  have hc00_nv : v ∉ c₀₀.vars := fun hm ↦ notMem_vars_evalZeroVar v P (vars_evalZeroVar_subset u _ hm)
  have hc10_nu : u ∉ c₁₀.vars := notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le v u P).trans (hdeg u))
  have hc10_nv : v ∉ c₁₀.vars := fun hm ↦ notMem_vars_evalZeroVar v P (vars_pderiv_sub u _ hm)
  have hc01_nu : u ∉ c₀₁.vars := notMem_vars_evalZeroVar u _
  have hc01_nv : v ∉ c₀₁.vars := fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hdeg v) (vars_evalZeroVar_subset u _ hm)
  have hc11_nu : u ∉ c₁₁.vars := notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le v u P).trans (hdeg u))
  have hc11_nv : v ∉ c₁₁.vars := fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hdeg v) (vars_pderiv_sub u _ hm)
  have hsum_s : (c₁₀ + c₀₁).vars ⊆ P.vars := fun z hz ↦
    (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hz)).elim (fun h ↦ hc10_s h) (fun h ↦ hc01_s h)
  have hsum_nu : u ∉ (c₁₀ + c₀₁).vars := fun hm ↦
    (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hc10_nu hc01_nu
  have hsum_nv : v ∉ (c₁₀ + c₀₁).vars := fun hm ↦
    (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hc10_nv hc01_nv
  have hren : rename c c₀₀ + X (c u) * rename c (c₁₀ + c₀₁) + X (c u) ^ 2 * rename c c₁₁ = 0 := by
    have h1 := congrArg (rename c) hdec
    rw [hzero, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      rename_X, rename_X, ← huv] at h1
    rw [map_add]; linear_combination -h1
  have hq : rename c c₀₀ = 0 ∧ rename c (c₁₀ + c₀₁) = 0 ∧ rename c c₁₁ = 0 := by
    have hquad (x : τ → K) :
        eval x (rename c c₀₀) = 0 ∧ eval x (rename c (c₁₀ + c₀₁)) = 0 ∧ eval x (rename c c₁₁) = 0 := by
      let p : Polynomial K := Polynomial.C (MvPolynomial.eval x (rename c c₀₀)) +
        Polynomial.C (MvPolynomial.eval x (rename c (c₁₀ + c₀₁))) * Polynomial.X +
        Polynomial.C (MvPolynomial.eval x (rename c c₁₁)) * Polynomial.X ^ 2
      have hp0 : p = 0 := by
        refine poly_eq_zero_of_eval_zero_outside p 1 one_ne_zero fun t _ ↦ ?_
        have hev := congrArg (MvPolynomial.eval (update x (c u) t)) hren
        rw [map_zero, map_add, map_add, map_mul, map_mul, map_pow, eval_X, update_self,
          eval_update_of_notMem (hvars_sub c₀₀ hc00_s hc00_nu hc00_nv).1,
          eval_update_of_notMem (hvars_sub (c₁₀ + c₀₁) hsum_s hsum_nu hsum_nv).1,
          eval_update_of_notMem (hvars_sub c₁₁ hc11_s hc11_nu hc11_nv).1] at hev
        simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Polynomial.eval_pow]
        linear_combination hev
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (fun f : Polynomial K ↦ f.coeff 0) hp0; simpa [p] using this
      · have := congrArg (fun f : Polynomial K ↦ f.coeff 1) hp0; simpa [p] using this
      · have := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0; simpa [p] using this
    -- Restrict to `Finset.univ` image? Actually `rename c F` has finite `vars`, so `eval = 0` everywhere ⇒ `= 0`!
    have heq0 (F : MvPolynomial τ K) (hF : ∀ x : τ → K, eval x F = 0) : F = 0 := by
      let S := {w : τ // w ∈ F.vars}
      obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := F)
        (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
      have hF'0 : F' = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial S K)) one_ne_zero fun x _ ↦ ?_
        let ext : τ → K := fun w ↦ if hw : w ∈ F.vars then x ⟨w, hw⟩ else 0
        have h1 := hF ext
        rw [← hF', eval_rename] at h1
        have hc : ext ∘ Subtype.val = x := funext fun w ↦ by simp [ext, w.2]
        rwa [hc] at h1
      rw [← hF', hF'0, map_zero]
    exact ⟨heq0 _ fun x ↦ (hquad x).1, heq0 _ fun x ↦ (hquad x).2.1, heq0 _ fun x ↦ (hquad x).2.2⟩
  have hc00_0 := (hvars_sub c₀₀ hc00_s hc00_nu hc00_nv).2 hq.1
  have hsum_0 := (hvars_sub (c₁₀ + c₀₁) hsum_s hsum_nu hsum_nv).2 hq.2.1
  have hc11_0 := (hvars_sub c₁₁ hc11_s hc11_nu hc11_nv).2 hq.2.2
  refine ⟨c₁₀, ?_⟩
  rw [hdec, hc00_0, eq_neg_of_add_eq_zero_right hsum_0, hc11_0]; ring

/-- **Characteristic-Free Unimodular 5-Variable Lemma (Step 3.2B):**
If `P` is multiaffine, `P.vars ⊆ {bSub, w1Sub 0, w2Sub 0 1, w2Sub 0 3, w2Sub 1 3}`, and
`P`, `∂_{w₁₃} P`, and `∂_{w₀₃} P` all vanish on `W_low`, then `P = 0` (no division by `2`!). -/
theorem eq_zero_of_5var_wLow_and_pderivs_zero [Infinite K] {P : MvPolynomial NonTop4 K}
    (hdeg : ∀ w : NonTop4, P.degreeOf w ≤ 1)
    (hsub : ∀ w ∈ P.vars, w = bSub ∨ w = w1Sub 0 ∨
      w = w2Sub 0 1 (by decide) ∨ w = w2Sub 0 3 (by decide) ∨ w = w2Sub 1 3 (by decide))
    (hP0 : rename wLowCollapse P = 0)
    (hPw : rename wLowCollapse (pderiv (w2Sub 1 3 (by decide)) P) = 0)
    (hPv : rename wLowCollapse (pderiv (w2Sub 0 3 (by decide)) P) = 0) :
    P = 0 := by
  let u := w2Sub 0 1 (by decide)
  let v := w2Sub 0 3 (by decide)
  let w := w2Sub 1 3 (by decide)
  -- Expand `P` in `(u, v, w)` with 8 coefficients `c_{ijk}` supported on `{bSub, w1Sub 0}`:
  let p1 := pderiv w P
  let p0 := evalZeroVar w P
  let c111 := pderiv u (pderiv v p1)
  let c011 := evalZeroVar u (pderiv v p1)
  let c101 := pderiv u (evalZeroVar v p1)
  let c001 := evalZeroVar u (evalZeroVar v p1)
  let c110 := pderiv u (pderiv v p0)
  let c010 := evalZeroVar u (pderiv v p0)
  let c100 := pderiv u (evalZeroVar v p0)
  let c000 := evalZeroVar u (evalZeroVar v p0)
  have hp1_deg : ∀ z : NonTop4, p1.degreeOf z ≤ 1 := fun z ↦ (degreeOf_pderiv_le w z P).trans (hdeg z)
  have hp0_deg : ∀ z : NonTop4, p0.degreeOf z ≤ 1 := fun z ↦ (degreeOf_evalZeroVar_le w z P).trans (hdeg z)
  have hp1_dec : p1 = c001 + X u * c101 + X v * c011 + X u * X v * c111 := by
    have hv1 := eq_X_mul_pderiv_add_evalZeroVar (hp1_deg v)
    have hu1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le v u p1).trans (hp1_deg u))
    have hu0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le v u p1).trans (hp1_deg u))
    dsimp only [c111, c011, c101, c001]
    conv_lhs => rw [hv1, hu1, hu0]
    ring
  have hp0_dec : p0 = c000 + X u * c100 + X v * c010 + X u * X v * c110 := by
    have hv1 := eq_X_mul_pderiv_add_evalZeroVar (hp0_deg v)
    have hu1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le v u p0).trans (hp0_deg u))
    have hu0 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le v u p0).trans (hp0_deg u))
    dsimp only [c110, c010, c100, c000]
    conv_lhs => rw [hv1, hu1, hu0]
    ring
  have hP_dec : P = p0 + X w * p1 := by
    dsimp only [p0, p1]; rw [add_comm]; exact eq_X_mul_pderiv_add_evalZeroVar (hdeg w)
  -- Helper: any polynomial supported on `{bSub, w1Sub 0}` has `2 ∉ (rename wLowCollapse F).vars`
  -- and `rename wLowCollapse F = 0 → F = 0`:
  have hbase (F : MvPolynomial NonTop4 K) (hF : ∀ z ∈ F.vars, z = bSub ∨ z = w1Sub 0) :
      (2 : Fin 4) ∉ (rename wLowCollapse F).vars ∧ (rename wLowCollapse F = 0 → F = 0) := by
    refine ⟨fun hm ↦ ?_, fun h0 ↦ ?_⟩
    · obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp (vars_rename wLowCollapse F hm)
      rcases hF z hz with rfl | rfl <;> revert heq <;> decide
    · by_contra hne
      let S := {z : NonTop4 // z ∈ F.vars}
      obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := F)
        (fun z hz ↦ ⟨⟨z, hz⟩, rfl⟩)
      have hinjS : Injective (fun z : S ↦ wLowCollapse z.1) := fun a b hab ↦ Subtype.ext <| by
        dsimp only at hab
        rcases hF a.1 a.2 with ha | ha <;> rcases hF b.1 b.2 with hb | hb <;>
          rw [ha, hb] at hab ⊢ <;> first | rfl | (revert hab; decide)
      rw [← hF', rename_rename] at h0
      exact hne (by rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero])
  -- Helper: if `F.vars ⊆ P.vars` and `u, v, w ∉ F.vars`, then `F.vars ⊆ {bSub, w1Sub 0}`:
  have hsub2 (F : MvPolynomial NonTop4 K) (hFs : F.vars ⊆ P.vars)
      (hnu : u ∉ F.vars) (hnv : v ∉ F.vars) (hnw : w ∉ F.vars) :
      ∀ z ∈ F.vars, z = bSub ∨ z = w1Sub 0 := fun z hz ↦ by
    rcases hsub z (hFs hz) with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hz hnu
    · exact absurd hz hnv
    · exact absurd hz hnw
  have hc_sub : (∀ z ∈ c111.vars, z = bSub ∨ z = w1Sub 0) ∧
      (∀ z ∈ c011.vars, z = bSub ∨ z = w1Sub 0) ∧
      (∀ z ∈ c101.vars, z = bSub ∨ z = w1Sub 0) ∧
      (∀ z ∈ c001.vars, z = bSub ∨ z = w1Sub 0) ∧
      (∀ z ∈ c110.vars, z = bSub ∨ z = w1Sub 0) ∧
      (∀ z ∈ c010.vars, z = bSub ∨ z = w1Sub 0) ∧
      (∀ z ∈ c100.vars, z = bSub ∨ z = w1Sub 0) ∧
      (∀ z ∈ c000.vars, z = bSub ∨ z = w1Sub 0) := by
    have hnw1 : w ∉ p1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hdeg w)
    have hnw0 : w ∉ p0.vars := notMem_vars_evalZeroVar w P
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsub2 c111 ((vars_pderiv_sub u _).trans ((vars_pderiv_sub v _).trans (vars_pderiv_sub w P)))
        (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le v u p1).trans (hp1_deg u)))
        (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hp1_deg v) (vars_pderiv_sub u _ hm))
        (fun hm ↦ hnw1 (vars_pderiv_sub v _ (vars_pderiv_sub u _ hm)))
    · exact hsub2 c011 ((vars_evalZeroVar_subset u _).trans ((vars_pderiv_sub v _).trans (vars_pderiv_sub w P)))
        (notMem_vars_evalZeroVar u _)
        (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hp1_deg v) (vars_evalZeroVar_subset u _ hm))
        (fun hm ↦ hnw1 (vars_pderiv_sub v _ (vars_evalZeroVar_subset u _ hm)))
    · exact hsub2 c101 ((vars_pderiv_sub u _).trans ((vars_evalZeroVar_subset v _).trans (vars_pderiv_sub w P)))
        (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le v u p1).trans (hp1_deg u)))
        (fun hm ↦ notMem_vars_evalZeroVar v p1 (vars_pderiv_sub u _ hm))
        (fun hm ↦ hnw1 (vars_evalZeroVar_subset v _ (vars_pderiv_sub u _ hm)))
    · exact hsub2 c001 ((vars_evalZeroVar_subset u _).trans ((vars_evalZeroVar_subset v _).trans (vars_pderiv_sub w P)))
        (notMem_vars_evalZeroVar u _)
        (fun hm ↦ notMem_vars_evalZeroVar v p1 (vars_evalZeroVar_subset u _ hm))
        (fun hm ↦ hnw1 (vars_evalZeroVar_subset v _ (vars_evalZeroVar_subset u _ hm)))
    · exact hsub2 c110 ((vars_pderiv_sub u _).trans ((vars_pderiv_sub v _).trans (vars_evalZeroVar_subset w P)))
        (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le v u p0).trans (hp0_deg u)))
        (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hp0_deg v) (vars_pderiv_sub u _ hm))
        (fun hm ↦ hnw0 (vars_pderiv_sub v _ (vars_pderiv_sub u _ hm)))
    · exact hsub2 c010 ((vars_evalZeroVar_subset u _).trans ((vars_pderiv_sub v _).trans (vars_evalZeroVar_subset w P)))
        (notMem_vars_evalZeroVar u _)
        (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hp0_deg v) (vars_evalZeroVar_subset u _ hm))
        (fun hm ↦ hnw0 (vars_pderiv_sub v _ (vars_evalZeroVar_subset u _ hm)))
    · exact hsub2 c100 ((vars_pderiv_sub u _).trans ((vars_evalZeroVar_subset v _).trans (vars_evalZeroVar_subset w P)))
        (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le v u p0).trans (hp0_deg u)))
        (fun hm ↦ notMem_vars_evalZeroVar v p0 (vars_pderiv_sub u _ hm))
        (fun hm ↦ hnw0 (vars_evalZeroVar_subset v _ (vars_pderiv_sub u _ hm)))
    · exact hsub2 c000 ((vars_evalZeroVar_subset u _).trans ((vars_evalZeroVar_subset v _).trans (vars_evalZeroVar_subset w P)))
        (notMem_vars_evalZeroVar u _)
        (fun hm ↦ notMem_vars_evalZeroVar v p0 (vars_evalZeroVar_subset u _ hm))
        (fun hm ↦ hnw0 (vars_evalZeroVar_subset v _ (vars_evalZeroVar_subset u _ hm)))
  -- Helper: extract coefficients of `X 2 ^ 0, 1, 2, 3` from `f₀ + X 2 * f₁ + X 2 ^ 2 * f₂ + X 2 ^ 3 * f₃ = 0`:
  have hcubic (f₀ f₁ f₂ f₃ : MvPolynomial NonTop4 K)
      (h0 : ∀ z ∈ f₀.vars, z = bSub ∨ z = w1Sub 0) (h1 : ∀ z ∈ f₁.vars, z = bSub ∨ z = w1Sub 0)
      (h2 : ∀ z ∈ f₂.vars, z = bSub ∨ z = w1Sub 0) (h3 : ∀ z ∈ f₃.vars, z = bSub ∨ z = w1Sub 0)
      (heq : rename wLowCollapse f₀ + X 2 * rename wLowCollapse f₁ +
        X 2 ^ 2 * rename wLowCollapse f₂ + X 2 ^ 3 * rename wLowCollapse f₃ = 0) :
      f₀ = 0 ∧ f₁ = 0 ∧ f₂ = 0 ∧ f₃ = 0 := by
    have hpt (x : Fin 4 → K) :
        eval x (rename wLowCollapse f₀) = 0 ∧ eval x (rename wLowCollapse f₁) = 0 ∧
        eval x (rename wLowCollapse f₂) = 0 ∧ eval x (rename wLowCollapse f₃) = 0 := by
      let poly : Polynomial K := Polynomial.C (MvPolynomial.eval x (rename wLowCollapse f₀)) +
        Polynomial.C (MvPolynomial.eval x (rename wLowCollapse f₁)) * Polynomial.X +
        Polynomial.C (MvPolynomial.eval x (rename wLowCollapse f₂)) * Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.eval x (rename wLowCollapse f₃)) * Polynomial.X ^ 3
      have hp0 : poly = 0 := by
        refine poly_eq_zero_of_eval_zero_outside poly 1 one_ne_zero fun t _ ↦ ?_
        have hev := congrArg (MvPolynomial.eval (update x 2 t)) heq
        rw [map_zero, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow,
          eval_X, update_self,
          eval_update_of_notMem (hbase f₀ h0).1, eval_update_of_notMem (hbase f₁ h1).1,
          eval_update_of_notMem (hbase f₂ h2).1, eval_update_of_notMem (hbase f₃ h3).1] at hev
        simp only [poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_pow]
        linear_combination hev
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := congrArg (fun f : Polynomial K ↦ f.coeff 0) hp0; simpa [poly] using this
      · have := congrArg (fun f : Polynomial K ↦ f.coeff 1) hp0; simpa [poly] using this
      · have := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp0; simpa [poly] using this
      · have := congrArg (fun f : Polynomial K ↦ f.coeff 3) hp0; simpa [poly] using this
    have hall (F : MvPolynomial NonTop4 K) (hF : ∀ z ∈ F.vars, z = bSub ∨ z = w1Sub 0)
        (hv : ∀ x : Fin 4 → K, eval x (rename wLowCollapse F) = 0) : F = 0 :=
      (hbase F hF).2 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ hv x)
    exact ⟨hall f₀ h0 fun x ↦ (hpt x).1, hall f₁ h1 fun x ↦ (hpt x).2.1,
      hall f₂ h2 fun x ↦ (hpt x).2.2.1, hall f₃ h3 fun x ↦ (hpt x).2.2.2⟩
  have hw_u : wLowCollapse u = 2 := by decide
  have hw_v : wLowCollapse v = 2 := by decide
  have hw_w : wLowCollapse w = 2 := by decide
  have hadd_sub (F G : MvPolynomial NonTop4 K)
      (hF : ∀ z ∈ F.vars, z = bSub ∨ z = w1Sub 0) (hG : ∀ z ∈ G.vars, z = bSub ∨ z = w1Sub 0) :
      ∀ z ∈ (F + G).vars, z = bSub ∨ z = w1Sub 0 := fun z hz ↦
    (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hz)).elim (hF z) (hG z)
  -- 1. From `hPw : rename wLowCollapse p1 = 0`: `c001 = 0`, `c101 + c011 = 0`, `c111 = 0`:
  have hrel1 : c001 = 0 ∧ c101 + c011 = 0 ∧ c111 = 0 := by
    have heq : rename wLowCollapse c001 + X 2 * rename wLowCollapse (c101 + c011) +
        X 2 ^ 2 * rename wLowCollapse c111 + X 2 ^ 3 * rename wLowCollapse (0 : MvPolynomial NonTop4 K) = 0 := by
      have h1 := congrArg (rename wLowCollapse) hp1_dec
      rw [show p1 = pderiv w P from rfl, hPw, map_add, map_add, map_add, map_mul, map_mul,
        map_mul, map_mul, rename_X, rename_X, hw_u, hw_v] at h1
      rw [map_add, map_zero, mul_zero, add_zero]; linear_combination -h1
    have hc := hcubic c001 (c101 + c011) c111 0 hc_sub.2.2.2.1
      (hadd_sub _ _ hc_sub.2.2.1 hc_sub.2.1) hc_sub.1 (by simp) heq
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  -- 2. From `hPv : rename wLowCollapse (pderiv v P) = 0`: `c010 = 0`, `c110 + c011 = 0`, `c111 = 0`:
  have hpdv_dec : pderiv v P = c010 + X u * c110 + X w * c011 + X u * X w * c111 := by
    have hnotv (F : MvPolynomial NonTop4 K) (hF : ∀ z ∈ F.vars, z = bSub ∨ z = w1Sub 0) :
        pderiv v F = 0 := MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hm ↦ by
      rcases hF v hm with he | he <;> revert he <;> decide
    have hvu : pderiv v (X u : MvPolynomial NonTop4 K) = 0 := pderiv_X_of_ne (by decide)
    have hvw : pderiv v (X w : MvPolynomial NonTop4 K) = 0 := pderiv_X_of_ne (by decide)
    conv_lhs => rw [hP_dec, hp0_dec, hp1_dec]
    simp only [map_add, pderiv_mul', pderiv_X_self, hvu, hvw,
      hnotv c000 hc_sub.2.2.2.2.2.2.2, hnotv c100 hc_sub.2.2.2.2.2.2.1,
      hnotv c010 hc_sub.2.2.2.2.2.1, hnotv c110 hc_sub.2.2.2.2.1,
      hnotv c001 hc_sub.2.2.2.1, hnotv c101 hc_sub.2.2.1,
      hnotv c011 hc_sub.2.1, hnotv c111 hc_sub.1]
    ring
  have hrel2 : c010 = 0 ∧ c110 + c011 = 0 := by
    have heq : rename wLowCollapse c010 + X 2 * rename wLowCollapse (c110 + c011) +
        X 2 ^ 2 * rename wLowCollapse c111 + X 2 ^ 3 * rename wLowCollapse (0 : MvPolynomial NonTop4 K) = 0 := by
      have h1 := congrArg (rename wLowCollapse) hpdv_dec
      rw [hPv, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
        rename_X, rename_X, hw_u, hw_w] at h1
      rw [map_add, map_zero, mul_zero, add_zero]; linear_combination -h1
    have hc := hcubic c010 (c110 + c011) c111 0 hc_sub.2.2.2.2.2.1
      (hadd_sub _ _ hc_sub.2.2.2.2.1 hc_sub.2.1) hc_sub.1 (by simp) heq
    exact ⟨hc.1, hc.2.1⟩
  -- 3. From `hP0 : rename wLowCollapse P = 0`: `c000 = 0`, `c100 + c010 + c001 = 0`,
  -- `c110 + c101 + c011 = 0`!
  have hrel3 : c000 = 0 ∧ c100 + c010 + c001 = 0 ∧ c110 + c101 + c011 = 0 := by
    have heq : rename wLowCollapse c000 + X 2 * rename wLowCollapse (c100 + c010 + c001) +
        X 2 ^ 2 * rename wLowCollapse (c110 + c101 + c011) + X 2 ^ 3 * rename wLowCollapse c111 = 0 := by
      have h1 := congrArg (rename wLowCollapse) (by rw [hP_dec, hp0_dec, hp1_dec] :
        P = (c000 + X u * c100 + X v * c010 + X u * X v * c110) +
            X w * (c001 + X u * c101 + X v * c011 + X u * X v * c111))
      rw [hP0] at h1
      simp only [map_add, map_mul, rename_X, hw_u, hw_v, hw_w] at h1
      rw [map_add, map_add, map_add, map_add]
      linear_combination -h1
    have hc := hcubic c000 (c100 + c010 + c001) (c110 + c101 + c011) c111
      hc_sub.2.2.2.2.2.2.2
      (hadd_sub _ _ (hadd_sub _ _ hc_sub.2.2.2.2.2.2.1 hc_sub.2.2.2.2.2.1) hc_sub.2.2.2.1)
      (hadd_sub _ _ (hadd_sub _ _ hc_sub.2.2.2.2.1 hc_sub.2.2.1) hc_sub.2.1)
      hc_sub.1 heq
    exact ⟨hc.1, hc.2.1, hc.2.2.1⟩
  -- Unimodular kill (zero division by 2!):
  have hc011_0 : c011 = 0 := by linear_combination hrel1.2.1 + hrel2.2 - hrel3.2.2
  have hc101_0 : c101 = 0 := by linear_combination hrel1.2.1 - hc011_0
  have hc110_0 : c110 = 0 := by linear_combination hrel2.2 - hc011_0
  have hc100_0 : c100 = 0 := by linear_combination hrel3.2.1 - hrel2.1 - hrel1.1
  rw [hP_dec, hp0_dec, hp1_dec, hrel3.1, hc100_0, hrel2.1, hc110_0, hrel1.1, hc101_0, hc011_0, hrel1.2.2]
  ring

/-- If `P * Q` is nonzero with `(P * Q).degreeOf v ≤ 1` and `v ∈ P.vars`, then `v ∉ Q.vars`. -/
theorem notMem_vars_right_of_mul_degreeOf_le_one [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {v : σ} {P Q : MvPolynomial σ K}
    (hPQ_ne : P * Q ≠ 0) (hPQ_deg : (P * Q).degreeOf v ≤ 1) (hvP : v ∈ P.vars) :
    v ∉ Q.vars := by
  intro hvQ
  have hP_ne : P ≠ 0 := left_ne_zero_of_mul hPQ_ne
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul hPQ_ne
  have hPdeg : P.degreeOf v = 1 := le_antisymm ((degreeOf_dvd_le hPQ_ne (dvd_mul_right P Q) v).trans hPQ_deg)
    (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hvP))
  have hQdeg : Q.degreeOf v = 1 := le_antisymm ((degreeOf_dvd_le hPQ_ne (dvd_mul_left Q P) v).trans hPQ_deg)
    (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hvQ))
  have hPe := eq_X_mul_pderiv_add_evalZeroVar (le_of_eq hPdeg)
  have hQe := eq_X_mul_pderiv_add_evalZeroVar (le_of_eq hQdeg)
  have hp1_ne : pderiv v P ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_add] at hPe; exact notMem_vars_evalZeroVar v P (hPe ▸ hvP)
  have hq1_ne : pderiv v Q ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_add] at hQe; exact notMem_vars_evalZeroVar v Q (hQe ▸ hvQ)
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr (mul_ne_zero hp1_ne hq1_ne)
  have hnp1 : v ∉ (pderiv v P).vars := notMem_vars_pderiv_of_degreeOf_le_one (le_of_eq hPdeg)
  have hnq1 : v ∉ (pderiv v Q).vars := notMem_vars_pderiv_of_degreeOf_le_one (le_of_eq hQdeg)
  have hnp0 : v ∉ (evalZeroVar v P).vars := notMem_vars_evalZeroVar v P
  have hnq0 : v ∉ (evalZeroVar v Q).vars := notMem_vars_evalZeroVar v Q
  have hmv : m v = 0 := by
    by_contra hne
    have hmem : v ∈ (pderiv v P * pderiv v Q).vars :=
      (mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
    exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem)).elim hnp1 hnq1
  have hzero_v (R : MvPolynomial σ K) (hnv : v ∉ R.vars) (d : σ →₀ ℕ) (hd : d v ≠ 0) :
      R.coeff d = 0 := by
    by_contra hc
    exact hnv ((mem_vars_iff_mem_support v).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hc, Finsupp.mem_support_iff.mpr hd⟩)
  have hcoeff : (P * Q).coeff (m + Finsupp.single v 2) = (pderiv v P * pderiv v Q).coeff m := by
    set p₁ := pderiv v P; set p₀ := evalZeroVar v P
    set q₁ := pderiv v Q; set q₀ := evalZeroVar v Q
    have hPQeq : P * Q = X v ^ 2 * (p₁ * q₁) + X v * (p₁ * q₀ + p₀ * q₁) + p₀ * q₀ := by
      conv_lhs => rw [hPe, hQe]
      ring
    rw [hPQeq, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
    have ht3 : (p₀ * q₀).coeff (m + Finsupp.single v 2) = 0 :=
      hzero_v _ (fun hmem ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hmem)).elim hnp0 hnq0)
        _ (by simp [hmv])
    have ht2 : (X v * (p₁ * q₀ + p₀ * q₁)).coeff (m + Finsupp.single v 2) = 0 := by
      have heq : m + Finsupp.single v 2 = (m + Finsupp.single v 1) + Finsupp.single v 1 := by
        ext u; by_cases hu : u = v <;> simp [hu]
      rw [heq, mul_comm, coeff_mul_X]
      refine hzero_v _ (fun hmem ↦ ?_) _ (by simp [hmv])
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hmem) with h1 | h2
      · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim hnp1 hnq0
      · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim hnp0 hnq1
    have ht1 : (X v ^ 2 * (p₁ * q₁)).coeff (m + Finsupp.single v 2) = (p₁ * q₁).coeff m := by
      have hre : X v ^ 2 * (p₁ * q₁) = (p₁ * q₁) * X v * X v := by ring
      have heq : m + Finsupp.single v 2 = (m + Finsupp.single v 1) + Finsupp.single v 1 := by
        ext u; by_cases hu : u = v <;> simp [hu]
      rw [hre, heq, coeff_mul_X, coeff_mul_X]
    rw [ht1, ht2, ht3, add_zero, add_zero]
  have hmem2 : m + Finsupp.single v 2 ∈ (P * Q).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact MvPolynomial.mem_support_iff.mp hm)
  have hle2 : 2 ≤ (P * Q).degreeOf v := by
    have := (MvPolynomial.degreeOf_eq_sup v (P * Q)) ▸ Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d v) hmem2
    simp [hmv] at this; exact this
  omega

/-- Helper: if `evalW3 ![0, z₁, z₂, z₃] F = 0` for all `z₁, z₂, z₃ : K` and `F` is multiaffine,
then `evalZeroVar (w3Sub 0) F = 0`. -/
theorem evalZeroVar_w3Sub0_eq_zero_of_evalW3 [Infinite K] {F : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (h0 : ∀ z₁ z₂ z₃ : K, evalW3 ![0, z₁, z₂, z₃] F = 0) :
    evalZeroVar (w3Sub 0) F = 0 := by
  have heq (z₁ z₂ z₃ : K) :
      evalW3 ![0, z₁, z₂, z₃] F =
        evalOneVar (w3Sub 3) z₃ (evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 1) z₁ (evalZeroVar (w3Sub 0) F))) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
    rw [map_sub, eval_evalW3, eval_evalOneVar, eval_evalOneVar, eval_evalOneVar, eval_evalZeroVar,
      updW3_eq_updates_rev, sub_self]
  have hdvd (z₁ z₂ z₃ : K) : (0 : MvPolynomial NonTop4 K) ∣
      evalOneVar (w3Sub 3) z₃ (evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 1) z₁ (evalZeroVar (w3Sub 0) F))) := by
    rw [← heq, h0]
  have hF0deg : ∀ u : NonTop4, (evalZeroVar (w3Sub 0) F).degreeOf u ≤ 1 := fun u ↦
    (degreeOf_evalZeroVar_le (w3Sub 0) u F).trans (hFdeg u)
  have h12 (z₁ z₂ : K) : (0 : MvPolynomial NonTop4 K) ∣
      evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 1) z₁ (evalZeroVar (w3Sub 0) F)) :=
    dvd_of_dvd_evalOneVar_01
      ((degreeOf_evalOneVar_le ((degreeOf_evalOneVar_le (hF0deg _) _ _).trans (hF0deg _)) _ _).trans
        ((degreeOf_evalOneVar_le (hF0deg _) _ _).trans (hF0deg _)))
      (hdvd z₁ z₂ 0) (hdvd z₁ z₂ 1)
  have h1 (z₁ : K) : (0 : MvPolynomial NonTop4 K) ∣ evalOneVar (w3Sub 1) z₁ (evalZeroVar (w3Sub 0) F) :=
    dvd_of_dvd_evalOneVar_01 ((degreeOf_evalOneVar_le (hF0deg _) _ _).trans (hF0deg _))
      (h12 z₁ 0) (h12 z₁ 1)
  exact zero_dvd_iff.mp (dvd_of_dvd_evalOneVar_01 (hF0deg _) (h1 0) (h1 1))

/-! ## Section 1. Step 3.2A (`B = y₀ y₁ y₃ · B'`, `y₂ ∤ B'`, with a `W_low`-vanishing factor containing `y₂`) -/

private theorem peel24_and_dvd_aux [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) {Bhat B' P_y : MvPolynomial NonTop4 K}
    (hBeq : topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat)
    (hBhat_eq : Bhat = X (w3Sub 1) * B')
    (hB'_ne : B' ≠ 0)
    (hB'_vars : ∀ u ∈ B'.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2)
    (hPy_irr : Irreducible P_y) (hPy_dvd : P_y ∣ B')
    (hPy_y2 : w3Sub 2 ∈ P_y.vars)
    (hMA : IsMultiAffine Q) (hB_ne : topBSub Q ≠ 0)
    (hB'_deg : ∀ u : NonTop4, B'.degreeOf u ≤ 1)
    (hPy_deg : ∀ u : NonTop4, P_y.degreeOf u ≤ 1)
    (hA_y0_ne : evalZeroVar (w3Sub 0) (topASub Q) ≠ 0)
    (hPy_bit2 : ∀ u ∈ P_y.vars, u.1 2 = false)
    {v0 : NonTop4} (hv0 : v0 ∈ P_y.vars) (hv0_bit : v0.1 0 = false)
    (hq₀_eq_P₃ : rename (lowerInitSub 0) P_y = rename (lowerInitSub 3) (rename map03 P_y))
    (hq₁_eq_P₃' : rename (lowerInitSub 1) P_y = rename (lowerInitSub 3) (rename map13 P_y))
    (hP₃_irr : Irreducible (rename map03 P_y))
    (hP₃'_irr : Irreducible (rename map13 P_y))
    (hP₃_wLow : rename wLowCollapse (rename map03 P_y) = 0)
    (hP₃'_wLow : rename wLowCollapse (rename map13 P_y) = 0)
    (hq₀_not_Lm : ∀ (m : Fin 5), m ≠ 0 → m ≠ 3 → ∀ {F : MvPolynomial NonTop4 K}, F ≠ 0 →
      ¬ rename (lowerInitSub 0) P_y ∣ rename (lowerInitSub m) F)
    (hq₁_not_Lm : ∀ (m : Fin 5), m ≠ 1 → m ≠ 3 → ∀ {F : MvPolynomial NonTop4 K}, F ≠ 0 →
      ¬ rename (lowerInitSub 1) P_y ∣ rename (lowerInitSub m) F)
    (hq₀_not_A : ∀ m : Fin 5, ¬ rename (lowerInitSub 0) P_y ∣ lowerA4 (polyFn Q) m)
    (hq₁_not_A : ∀ m : Fin 5, ¬ rename (lowerInitSub 1) P_y ∣ lowerA4 (polyFn Q) m)
    (hq₀_not_BU0 : ¬ rename (lowerInitSub 0) P_y ∣ clearedUpperEval Q 0 B')
    (hq₁_not_BU1 : ¬ rename (lowerInitSub 1) P_y ∣ clearedUpperEval Q 1 B')
    (i j_op : Fin 5) (hij : (i = 0 ∧ j_op = 1) ∨ (i = 1 ∧ j_op = 0)) :
    ∃ G24 : MvPolynomial (InitialVertex 4) K,
      ¬ rename (lowerInitSub i) P_y ∣ G24 ∧
      (∀ a : InitialData 4 K, eval a (rename (lowerInitSub i) P_y) = 0 → eval a G24 ≠ 0 →
        ∀ z₂ z₄ : K, eval (updW3 (a ∘ upperInitMap j_op) ![0, z₂, lowerZ Q id a 3, z₄]) (topASub Q) = 0) ∧
      (rename (if i = 0 then map03 else map13) P_y) ∣
        evalZeroVar (if i = 0 then w3Sub 1 else w3Sub 0) (topASub Q) := by
  classical
  set P₃ := rename map03 P_y
  set P₃' := rename map13 P_y
  set qi := rename (lowerInitSub i) P_y
  have hqi_irr : Irreducible qi :=
    irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective i h) hPy_irr
  have hqi_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi_irr
  have hqi_deg : ∀ w : InitialVertex 4, qi.degreeOf w ≤ 1 := fun w ↦ by
    by_cases hw : ∃ u : NonTop4, lowerInitSub i u = w
    · obtain ⟨u, rfl⟩ := hw; rw [degreeOf_rename_of_injective (lowerInitSub_injective i)]; exact hPy_deg u
    · have hnot : w ∉ qi.vars := fun hm ↦ by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub i) P_y hm); exact hw ⟨u, heq⟩
      rw [notMem_vars_iff_degreeOf_eq_zero.mp hnot]; exact Nat.zero_le 1
  obtain ⟨w_qi, _, hw_qi_deg⟩ := exists_var_degreeOf_eq_one_of_irred hqi_irr hqi_deg
  have hqi_not_BUi : ¬ qi ∣ clearedUpperEval Q i B' := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hq₀_not_BU0
    · exact hq₁_not_BU1
  let G0 : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn Q) m) *
    (∏ m ∈ (Finset.univ.erase i).erase 3, lowerB4 (polyFn Q) m) *
    clearedUpperEval Q i B'
  have hqi_not_G0 : ¬ qi ∣ G0 := by
    intro hdvd
    rcases hqi_prime.dvd_or_dvd hdvd with h12 | h3
    · rcases hqi_prime.dvd_or_dvd h12 with hA | hB
      · obtain ⟨m, _, hm⟩ := (hqi_prime.dvd_finsetProd_iff _).mp hA
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq₀_not_A m hm
        · exact hq₁_not_A m hm
      · obtain ⟨m, hm, hqm⟩ := (hqi_prime.dvd_finsetProd_iff _).mp hB
        have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        have hm3 : m ≠ 3 := (Finset.mem_erase.mp hm).1
        rw [lowerB4_eq_rename_topBSub hMA] at hqm
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq₀_not_Lm m hmi hm3 hB_ne hqm
        · exact hq₁_not_Lm m hmi hm3 hB_ne hqm
    · exact hqi_not_BUi h3
  have hij_ne : i ≠ j_op := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hups : upSlot j_op i = w3Sub 0 ∧ upSlot j_op 2 = w3Sub 1 ∧
      upSlot j_op 3 = w3Sub 2 ∧ upSlot j_op 4 = w3Sub 3 ∧
      upSlot i j_op = w3Sub 0 ∧ upSlot i 2 = w3Sub 1 ∧ upSlot i 4 = w3Sub 3 := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hAUj_van : ∀ a : InitialData 4 K, eval a qi = 0 → eval a G0 ≠ 0 →
      eval (upperProf Q a j_op) (topASub Q) = 0 := by
    intro a haq haG
    rw [map_mul, map_mul, map_prod, map_prod] at haG
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul haG)) m (Finset.mem_univ m)
    have haB : ∀ m : Fin 5, m ≠ i → m ≠ 3 → eval a (lowerB4 (polyFn Q) m) ≠ 0 := fun m hmi hm3 ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul haG)) m
        (Finset.mem_erase.mpr ⟨hm3, Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩⟩)
    have haCU := right_ne_zero_of_mul haG
    rw [eval_clearedUpperEval i hB'_deg a (fun m _ ↦ haA m)] at haCU
    have hB'Ui_ne : eval (upperProf Q a i) B' ≠ 0 := right_ne_zero_of_mul haCU
    have hzi : lowerZ Q id a i = 0 := by
      rw [lowerZ_id_eq hMA]
      have hBi : eval (a ∘ lowerInitSub i) (topBSub Q) = 0 := by
        obtain ⟨H, hH⟩ := hPy_dvd
        have hPyi : eval (a ∘ lowerInitSub i) P_y = 0 := by rw [← eval_rename]; exact haq
        rw [hBeq, hBhat_eq, hH, map_mul, map_mul, map_mul, map_mul, hPyi, zero_mul, mul_zero, mul_zero]
      rw [hBi, neg_zero, zero_div]
    have hzm_ne (m : Fin 5) (hmi : m ≠ i) (hm3 : m ≠ 3) : lowerZ Q id a m ≠ 0 := by
      rw [lowerZ_id_eq hMA]
      have h1 := haA m; have h2 := haB m hmi hm3
      rw [lowerA4_eq_rename_topASub hMA, eval_rename] at h1
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename] at h2
      exact div_ne_zero (neg_ne_zero.mpr h2) h1
    have hBUi_ne : eval (upperProf Q a i) (topBSub Q) ≠ 0 := by
      rw [hBeq, hBhat_eq, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X,
        ← hups.2.2.2.2.1, ← hups.2.2.2.2.2.1, ← hups.2.2.2.2.2.2,
        upperProf_upSlot Q a hij_ne.symm,
        upperProf_upSlot Q a (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide),
        upperProf_upSlot Q a (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
      exact mul_ne_zero (mul_ne_zero (hzm_ne j_op hij_ne.symm (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))
          (hzm_ne 4 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (by decide)))
        (mul_ne_zero (hzm_ne 2 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (by decide)) hB'Ui_ne)
    have hBUj : eval (upperProf Q a j_op) (topBSub Q) = 0 := by
      rw [hBeq, map_mul, map_mul, eval_X, ← hups.1, upperProf_upSlot Q a hij_ne, hzi, zero_mul, zero_mul]
    have hcross := cross_upperProf h.cand a i j_op haA
    rw [hBUj, zero_mul] at hcross
    exact (mul_eq_zero.mp hcross).resolve_left hBUi_ne
  -- Peel `z_2` and `z_4` via `edgeY5 j_op 2` and `edgeY5 j_op 4`:
  have hj2 : (2 : Fin 5) ≠ j_op := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hj4 : (4 : Fin 5) ≠ j_op := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have he_not_qi (m : Fin 5) (hmi : m ≠ i) (hmj : m ≠ j_op) : edgeY5 j_op m hmj.symm ∉ qi.vars := by
    intro hm'; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub i) P_y hm')
    have hbi := congrArg (fun x : InitialVertex 4 ↦ x.1 i) heq
    have h1 : (lowerInitSub i u).1 i = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2 : (edgeY5 j_op m hmj.symm).1 i = true := by simp [edgeY5_val, hij_ne, hmi.symm]
    rw [h1, h2] at hbi; exact Bool.false_ne_true hbi
  have hqi_not_W (m : Fin 5) (hmi : m ≠ i) (hm3 : m ≠ 3) :
      ¬ qi ∣ rename (lowerInitSub m) (wronskianSub Q (upSlot m j_op)) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hq₀_not_Lm m hmi hm3 (wronskianSub_ne_zero_of_topB0 h _)
    · exact hq₁_not_Lm m hmi hm3 (wronskianSub_ne_zero_of_topB0 h _)
  obtain ⟨G2, hqG2, hG2_van⟩ := peel_mobius_on_hypersurface hMA hqi_irr hj2
    (he_not_qi 2 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hj2)
    (hqi_not_W 2 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (by decide)) hqi_not_G0
    (fun (_ : Unit) a ↦ upperProf Q a j_op)
    (fun _ a t _ ↦ upperProf_update_edgeY5 hMA hj2 a t)
    (fun a haq haG _ ↦ hAUj_van a haq haG)
  have hup_j2 : upSlot j_op 2 = w3Sub 1 := hups.2.1
  have hup_j3 : upSlot j_op 3 = w3Sub 2 := hups.2.2.1
  have hup_j4 : upSlot j_op 4 = w3Sub 3 := hups.2.2.2.1
  obtain ⟨G24_raw, hqG24_raw, hG24_raw_van⟩ := peel_mobius_on_hypersurface hMA hqi_irr hj4
    (he_not_qi 4 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hj4)
    (hqi_not_W 4 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (by decide)) hqG2
    (fun (z₂ : K) a ↦ update (upperProf Q a j_op) (w3Sub 1) z₂)
    (fun z₂ a t _ ↦ by
      rw [upperProf_update_edgeY5 hMA hj4 a t, hup_j4]
      exact Function.update_comm (by decide : w3Sub 3 ≠ w3Sub 1) _ _ _)
    (fun a haq haG z₂ ↦ by simpa [hup_j2] using hG2_van a haq haG () z₂)
  let G24 := G24_raw * lowerA4 (polyFn Q) i
  have hqG24 : ¬ qi ∣ G24 := fun hdvd ↦ (hqi_prime.dvd_or_dvd hdvd).elim hqG24_raw
    (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hq₀_not_A 0; exact hq₁_not_A 1)
  have hG24_van : ∀ a : InitialData 4 K, eval a qi = 0 → eval a G24 ≠ 0 → ∀ z₂ z₄ : K,
      eval (updW3 (a ∘ upperInitMap j_op) ![0, z₂, lowerZ Q id a 3, z₄]) (topASub Q) = 0 := by
    intro a haq haG z₂ z₄
    rw [map_mul] at haG
    have h1 := hG24_raw_van a haq (left_ne_zero_of_mul haG) z₂ z₄
    have hzi : lowerZ Q id a i = 0 := by
      rw [lowerZ_id_eq hMA]
      have hBi : eval (a ∘ lowerInitSub i) (topBSub Q) = 0 := by
        obtain ⟨H, hH⟩ := hPy_dvd
        have hPyi : eval (a ∘ lowerInitSub i) P_y = 0 := by rw [← eval_rename]; exact haq
        rw [hBeq, hBhat_eq, hH, map_mul, map_mul, map_mul, map_mul, hPyi, zero_mul, mul_zero, mul_zero]
      rw [hBi, neg_zero, zero_div]
    have harg : updW3 (a ∘ upperInitMap j_op) ![0, z₂, lowerZ Q id a 3, z₄] =
        update (update (upperProf Q a j_op) (w3Sub 1) z₂) (upSlot j_op 4) z₄ := by
      funext u
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw; decide
        have hne4 : u ≠ upSlot j_op 4 := fun h ↦ by subst h; rw [hup_j4] at hw; revert hw; decide
        rw [updW3_of_le2 _ _ u hw, update_of_ne hne4, update_of_ne hne1]
        have hlt := upperInitMap_weight_lt4 j_op u hw
        rw [upperProf_of_lt _ _ _ _ hlt]; simp [Function.comp_apply, upperInitMap, hlt]
      · have hw3 : Cube.weight u.1 = 3 := by
          have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
        have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · conv_rhs => rw [hup_j4, update_of_ne (by decide), update_of_ne (by decide), ← hups.1,
            upperProf_upSlot Q a hij_ne, hzi]
          simp [updW3]
        · simp [hup_j4, updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
        · conv_rhs => rw [hup_j4, update_of_ne (by decide), update_of_ne (by decide), ← hup_j3,
            upperProf_upSlot Q a (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
          simp [updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
        · simp [hup_j4, updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
    rwa [harg]
  -- Prove divisibility `Pi3 ∣ evalZeroVar (w3Sub (1 - i)) (topASub Q)` by contradiction (peeling `z_3` via `edgeY5 j_op 3`):
  refine ⟨G24, hqG24, hG24_van, ?_⟩
  by_contra hnot_dvd
  have hj3 : (3 : Fin 5) ≠ j_op := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hup3j : upSlot 3 j_op = if i = 0 then w3Sub 1 else w3Sub 0 := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- `¬ qi ∣ rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 j_op))`!
  have hqi_not_W3 : ¬ qi ∣ rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 j_op)) := by
    set w_slot := upSlot 3 j_op
    have hB_w : topBSub Q = X w_slot * pderiv w_slot (topBSub Q) := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA w_slot)
      have h0 : evalZeroVar w_slot (topBSub Q) = 0 := by
        rw [hup3j]; rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (rw [hBeq, hBhat_eq]; simp [evalZeroVar_mul, evalZeroVar_X_self])
      rwa [h0, add_zero] at h1
    have hW_eq : wronskianSub Q w_slot = -evalZeroVar w_slot (topASub Q) * pderiv w_slot (topBSub Q) := by
      rw [wronskianSub]
      have hA1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA w_slot)
      set a₁ := pderiv w_slot (topASub Q)
      set a₀ := evalZeroVar w_slot (topASub Q)
      set b₁ := pderiv w_slot (topBSub Q)
      change a₁ * topBSub Q - topASub Q * b₁ = -a₀ * b₁
      rw [hA1, hB_w]; ring
    rw [hW_eq, neg_mul, map_neg, dvd_neg, map_mul]
    intro hdvd
    rcases hqi_prime.dvd_or_dvd hdvd with hA_div | hB_div
    · apply hnot_dvd
      have hqi_L3 : qi = rename (lowerInitSub 3) (rename (if i = 0 then map03 else map13) P_y) := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq₀_eq_P₃
        · exact hq₁_eq_P₃'
      rw [hqi_L3, hup3j] at hA_div
      exact dvd_of_rename_dvd_rename_of_injOn (by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hP₃_irr.ne_zero
        · exact hP₃'_irr.ne_zero) (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hA_div
    · -- `¬ Pi3 ∣ pderiv w_slot (topBSub Q)` (since `w3Sub 0` or `w3Sub 1` is in `Pi3.vars` and NOT in `pderiv w_slot B`?
      -- Careful: `pderiv y₁ B = y₀ y₃ B'` DOES contain `y₀`! Only `y₀` is a single variable while `P₃` is irreducible with `≥ 2` vars!)
      have hqi_L3 : qi = rename (lowerInitSub 3) (rename (if i = 0 then map03 else map13) P_y) := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hq₀_eq_P₃; exact hq₁_eq_P₃'
      rw [hqi_L3] at hB_div
      have hPi3_irr : Irreducible (rename (if i = 0 then map03 else map13) P_y) := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hP₃_irr; exact hP₃'_irr
      have hPi3_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi3_irr
      have hPi3_wLow : rename wLowCollapse (rename (if i = 0 then map03 else map13) P_y) = 0 := by
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hP₃_wLow; exact hP₃'_wLow
      have hdvd_B := dvd_of_rename_dvd_rename_of_injOn hPi3_irr.ne_zero (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hB_div
      have hnotX (u : NonTop4) : ¬ rename (if i = 0 then map03 else map13) P_y ∣ (X u : MvPolynomial NonTop4 K) := by
        have := not_dvd_X_of_wLow_zero (f := id) hPi3_irr hPi3_wLow (fun a _ b _ h ↦ h) u
        rwa [rename_id] at this
      have hnotB' : ¬ rename (if i = 0 then map03 else map13) P_y ∣ B' := by
        intro hd
        rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hmem : w3Sub 0 ∈ P₃.vars := by
            rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ map03_injOn a b (hPy_bit2 a ha) (hPy_bit2 b hb) h)]
            exact Finset.mem_image.mpr ⟨w3Sub 2, hPy_y2, by decide⟩
          have hnot : w3Sub 0 ∉ B'.vars := fun hm ↦ by rcases hB'_vars _ hm with hw | hw <;> (revert hw; decide)
          exact hB'_ne (eq_zero_of_dvd_of_mem_vars_notMem hmem hnot hd)
        · have hmem : w3Sub 1 ∈ P₃'.vars := by
            rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ map13_injOn a b (hPy_bit2 a ha) (hPy_bit2 b hb) h)]
            exact Finset.mem_image.mpr ⟨w3Sub 2, hPy_y2, by decide⟩
          have hnot : w3Sub 1 ∉ B'.vars := fun hm ↦ by rcases hB'_vars _ hm with hw | hw <;> (revert hw; decide)
          exact hB'_ne (eq_zero_of_dvd_of_mem_vars_notMem hmem hnot hd)
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hpd : pderiv w_slot (topBSub Q) = X (w3Sub 0) * X (w3Sub 3) * B' := by
          rw [hup3j, hBeq, hBhat_eq]
          simp only [↓reduceIte]
          have hnot1 : w3Sub 1 ∉ (X (w3Sub 0) * X (w3Sub 3) * B').vars := fun hm ↦ by
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h11 | h11 <;>
                (simp [MvPolynomial.vars_X] at h11; revert h11; decide)
            · rcases hB'_vars _ h2 with hw | hw <;> (revert hw; decide)
          have hre : X (w3Sub 0) * X (w3Sub 3) * (X (w3Sub 1) * B') =
              X (w3Sub 1) * (X (w3Sub 0) * X (w3Sub 3) * B') := by ring
          rw [hre, pderiv_mul', pderiv_X_self, mul_one,
            MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot1, mul_zero, zero_add]
        rw [hpd] at hdvd_B
        exact (hPi3_prime.dvd_or_dvd hdvd_B).elim
          (fun h1 ↦ (hPi3_prime.dvd_or_dvd h1).elim (hnotX _) (hnotX _)) hnotB'
      · have hpd : pderiv w_slot (topBSub Q) = X (w3Sub 3) * X (w3Sub 1) * B' := by
          rw [hup3j, hBeq, hBhat_eq]
          simp only [(by decide : (1 : Fin 5) ≠ 0), ↓reduceIte]
          have hnot0 : w3Sub 0 ∉ (X (w3Sub 3) * X (w3Sub 1) * B').vars := fun hm ↦ by
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h11 | h11 <;>
                (simp [MvPolynomial.vars_X] at h11; revert h11; decide)
            · rcases hB'_vars _ h2 with hw | hw <;> (revert hw; decide)
          have hre : X (w3Sub 0) * X (w3Sub 3) * (X (w3Sub 1) * B') =
              X (w3Sub 0) * (X (w3Sub 3) * X (w3Sub 1) * B') := by ring
          rw [hre, pderiv_mul', pderiv_X_self, mul_one,
            MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot0, mul_zero, zero_add]
        rw [hpd] at hdvd_B
        exact (hPi3_prime.dvd_or_dvd hdvd_B).elim
          (fun h1 ↦ (hPi3_prime.dvd_or_dvd h1).elim (hnotX _) (hnotX _)) hnotB'
  -- Peel `z_3` via `edgeY5 j_op 3`:
  obtain ⟨G3, hqG3, hG3_van⟩ := peel_mobius_on_hypersurface hMA hqi_irr hj3
    (he_not_qi 3 (by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) hj3) hqi_not_W3 hqG24
    (fun (z24 : K × K) a ↦ updW3 (a ∘ upperInitMap j_op) ![0, z24.1, lowerZ Q id a 3, z24.2])
    (fun z24 a t _ ↦ by
      funext u
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hune : u ≠ upSlot j_op 3 := fun h ↦ by subst h; rw [hups.2.2.1] at hw; revert hw; decide
        have hne : upperInitMap j_op u ≠ edgeY5 j_op 3 hj3.symm := by
          intro heq; have hbj := congrArg (fun x : InitialVertex 4 ↦ x.1 j_op) heq
          have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide) j_op u hw
          have h2 : (edgeY5 j_op 3 hj3.symm).1 j_op = false := by simp [edgeY5_val]
          rw [h1, h2] at hbj; exact Bool.false_ne_true hbj.symm
        rw [updW3_of_le2 _ _ u hw, update_of_ne hune, updW3_of_le2 _ _ u hw,
          Function.comp_apply, Function.comp_apply, update_of_ne hne]
      · have hw3 : Cube.weight u.1 = 3 := by
          have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
        have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl <;>
          simp [hups.2.2.1, updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)])
    (fun a haq haG z24 ↦ hG24_van a haq haG z24.1 z24.2)
  -- Now `evalW3 ![0, z₁, z₂, z₃] (topASub Q) = 0` for all `z₁, z₂, z₃` (since `v0` has bit `j_op = false` in `L_i'`!):
  apply hA_y0_ne
  refine evalZeroVar_w3Sub0_eq_zero_of_evalW3 (degreeOf_topASub_le_one hMA) fun z₁ z₂ z₃ ↦ ?_
  have hdvd_ren : qi ∣ rename (upperInitMap j_op) (evalW3 ![0, z₁, z₂, z₃] (topASub Q)) := by
    refine dvd_of_irred_degreeOf_eq_one_of_eval_zero_outside hqi_irr hw_qi_deg hqG3 fun a haq haG ↦ ?_
    rw [eval_rename, eval_evalW3]
    have h1 := hG3_van a haq haG (z₁, z₃) z₂
    have harg : updW3 (a ∘ upperInitMap j_op) ![0, z₁, z₂, z₃] =
        update (updW3 (a ∘ upperInitMap j_op) ![0, z₁, lowerZ Q id a 3, z₃]) (upSlot j_op 3) z₂ := by
      funext u
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hune : u ≠ upSlot j_op 3 := fun h ↦ by subst h; rw [hups.2.2.1] at hw; revert hw; decide
        rw [updW3_of_le2 _ _ u hw, update_of_ne hune, updW3_of_le2 _ _ u hw]
      · have hw3 : Cube.weight u.1 = 3 := by
          have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
        have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl <;>
          simp [hups.2.2.1, updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
    rwa [harg]
  have hw_mem : lowerInitSub i v0 ∈ qi.vars := by
    rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective i h)]
    exact Finset.mem_image_of_mem _ hv0
  have hw_bit : (lowerInitSub i v0).1 j_op = false := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 0 x).1 1 = false by decide) v0 hv0_bit
    · exact (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 1 x).1 0 = false by decide) v0 hv0_bit
  have hw_not : lowerInitSub i v0 ∉ (rename (upperInitMap j_op) (evalW3 ![0, z₁, z₂, z₃] (topASub Q))).vars := fun hm ↦ by
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap j_op) _ hm)
    have hbj := congrArg (fun x : InitialVertex 4 ↦ x.1 j_op) heq
    have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
      j_op v (vars_evalW3_le2 _ _ v hv)
    rw [h1, hw_bit] at hbj; exact Bool.false_ne_true hbj.symm
  have h0_ren := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd_ren
  let S := {v : NonTop4 // v ∈ (evalW3 ![0, z₁, z₂, z₃] (topASub Q)).vars}
  obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
    (p := evalW3 ![0, z₁, z₂, z₃] (topASub Q)) (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
  have hinjS : Injective (fun v : S ↦ upperInitMap j_op v.1) := fun a b hab ↦
    Subtype.ext (upperInitMap_inj_on_le2 j_op a.1 b.1
      (vars_evalW3_le2 _ _ a.1 a.2) (vars_evalW3_le2 _ _ b.1 b.2) hab)
  rw [← hF', rename_rename] at h0_ren
  rw [← hF', rename_injective _ hinjS (h0_ren.trans (map_zero _).symm), map_zero]

set_option maxHeartbeats 1200000 in
theorem false_of_y1_dvd_exists_y2_wLow_factor [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) {Bhat B' P_y : MvPolynomial NonTop4 K}
    (hBeq : topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat)
    (hBhat_eq : Bhat = X (w3Sub 1) * B')
    (hB'_ne : B' ≠ 0)
    (hB'_vars : ∀ u ∈ B'.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2)
    (hB'0_ne : evalZeroVar (w3Sub 2) B' ≠ 0)
    (hPy_irr : Irreducible P_y) (hPy_dvd : P_y ∣ B')
    (hPy_y2 : w3Sub 2 ∈ P_y.vars) (hPy_wLow : rename wLowCollapse P_y = 0) :
    False := by
  classical
  have hMA := h.cand.multiAffine
  have hB_ne : topBSub Q ≠ 0 := (coprime_topABSub_of_topB0 h).2.1
  have hA_ne : topASub Q ≠ 0 := fun h0 ↦ h.wLowA_ne (by rw [h0, map_zero])
  have hB'_deg : ∀ u : NonTop4, B'.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le hB_ne ⟨X (w3Sub 0) * X (w3Sub 3) * X (w3Sub 1), by rw [hBeq, hBhat_eq]; ring⟩ u).trans
      (degreeOf_topBSub_le_one hMA u)
  have hPy_deg : ∀ u : NonTop4, P_y.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le hB'_ne hPy_dvd u).trans (hB'_deg u)
  have hPy_vars : ∀ u ∈ P_y.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
    by_contra hnot
    have hnu : u ∉ B'.vars := fun hm ↦ hnot (hB'_vars u hm)
    exact hB'_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hnu hPy_dvd)
  have hA_y0_ne : evalZeroVar (w3Sub 0) (topASub Q) ≠ 0 := (exists_topBSub_y0_y3_factor h).2.2.1
  -- Decompose `P_y = P_{y,0} + X y₂ * P_{y,1}`:
  set Py0 := evalZeroVar (w3Sub 2) P_y
  set Py1 := pderiv (w3Sub 2) P_y
  have hPy_eq : P_y = X (w3Sub 2) * Py1 + Py0 := eq_X_mul_pderiv_add_evalZeroVar (hPy_deg (w3Sub 2))
  have hPy0_le2 : ∀ u ∈ Py0.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
    (hPy_vars u (vars_evalZeroVar_subset _ _ hu)).resolve_right
      (fun he ↦ notMem_vars_evalZeroVar (w3Sub 2) P_y (by subst he; exact hu))
  have hPy1_le2 : ∀ u ∈ Py1.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
    (hPy_vars u (vars_pderiv_sub _ _ hu)).resolve_right
      (fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hPy_deg (w3Sub 2)) (by subst he; exact hu))
  have hPy1_ne : Py1 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_add] at hPy_eq
    exact notMem_vars_evalZeroVar (w3Sub 2) P_y (show w3Sub 2 ∈ Py0.vars by rw [← hPy_eq]; exact hPy_y2)
  have hPy0_ne : Py0 ≠ 0 := fun h0 ↦ by
    rw [h0, add_zero] at hPy_eq
    have hdvd_y2 : (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ B' := dvd_trans ⟨Py1, hPy_eq⟩ hPy_dvd
    obtain ⟨H, hH⟩ := hdvd_y2
    apply hB'0_ne
    rw [hH, evalZeroVar_mul, evalZeroVar_X_self, zero_mul]
  have hPy01_wLow : rename wLowCollapse Py0 = 0 ∧ rename wLowCollapse Py1 = 0 := by
    have hnot3 (F : MvPolynomial NonTop4 K) (hF : ∀ u ∈ F.vars, Cube.weight u.1 ≤ 2) :
        (3 : Fin 4) ∉ (rename wLowCollapse F).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename wLowCollapse F hm)
      have hle := hF u hu
      have h3 : (wLowCollapse u).val = Cube.weight u.1 := rfl
      have h3' := congrArg Fin.val heq
      rw [h3] at h3'; omega
    have h1 := congrArg (rename wLowCollapse) hPy_eq
    rw [hPy_wLow, map_add, map_mul, rename_X, (by decide : wLowCollapse (w3Sub 2) = 3)] at h1
    have hpd := congrArg (pderiv (3 : Fin 4)) h1
    rw [map_zero, map_add, pderiv_mul', pderiv_X_self, mul_one,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hnot3 Py1 hPy1_le2),
      MvPolynomial.pderiv_eq_zero_of_notMem_vars (hnot3 Py0 hPy0_le2), mul_zero, zero_add, add_zero] at hpd
    rw [← hpd, mul_zero, zero_add] at h1
    exact ⟨h1.symm, hpd.symm⟩
  have hPy01_cop : ∀ R : MvPolynomial NonTop4 K, Irreducible R → ¬ (R ∣ Py0 ∧ R ∣ Py1) := by
    intro R hR ⟨hR0, hR1⟩
    have hR_Py : R ∣ P_y := by rw [hPy_eq]; exact dvd_add (dvd_mul_of_dvd_right hR1 _) hR0
    have hass : Associated R P_y := hR.associated_of_dvd hPy_irr hR_Py
    have hPy_dvd0 : P_y ∣ Py0 := hass.symm.dvd.trans hR0
    exact hPy0_ne (eq_zero_of_dvd_of_mem_vars_notMem hPy_y2 (notMem_vars_evalZeroVar (w3Sub 2) P_y) hPy_dvd0)
  have hB'0_le2 : ∀ u ∈ (evalZeroVar (w3Sub 2) B').vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
    (hB'_vars u (vars_evalZeroVar_subset _ _ hu)).resolve_right
      (fun he ↦ notMem_vars_evalZeroVar (w3Sub 2) B' (he ▸ hu))
  have hB'1_le2 : ∀ u ∈ (pderiv (w3Sub 2) B').vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
    (hB'_vars u (vars_pderiv_sub _ _ hu)).resolve_right
      (fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hB'_deg (w3Sub 2)) (he ▸ hu))
  -- Split on whether `∃ v_star ∈ P_y.vars, v_star.1 2 = true` (Subcase 3.2A(i) vs 3.2A(ii))!
  by_cases hZ : ∃ v_star ∈ P_y.vars, v_star.1 2 = true
  · -- ======================== Subcase 3.2A(i): `Z(S) = ∅` ========================
    obtain ⟨v_star, hv_star, hv_star_2⟩ := hZ
    -- Pick `j ∈ {1, 2}` and `u_j ∈ P_y.vars` with `(lowerInitSub 0 u_j).1 j = false`:
    have hex_j : (∃ u ∈ P_y.vars, u.1 0 = false) ∨ (∃ u ∈ P_y.vars, u.1 1 = false) := by
      by_contra hnone; push Not at hnone
      have hall : ∀ u ∈ P_y.vars, u = w2Sub 0 1 (by decide) ∨ u = w3Sub 2 := fun u hu ↦ by
        have h0 : u.1 0 = true := Bool.eq_true_of_not_eq_false (hnone.1 u hu)
        have h1 : u.1 1 = true := Bool.eq_true_of_not_eq_false (hnone.2 u hu)
        exact (show ∀ x : NonTop4, (Cube.weight x.1 ≤ 2 ∨ x = w3Sub 2) → x.1 0 = true → x.1 1 = true →
          x = w2Sub 0 1 (by decide) ∨ x = w3Sub 2 by decide) u (hPy_vars u hu) h0 h1
      let S := {u : NonTop4 // u ∈ P_y.vars}
      obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := P_y)
        (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinjS : Injective (fun u : S ↦ wLowCollapse u.1) := fun a b hab ↦ Subtype.ext <| by
        dsimp only at hab
        rcases hall a.1 a.2 with ha | ha <;> rcases hall b.1 b.2 with hb | hb <;>
          rw [ha, hb] at hab ⊢ <;> first | rfl | (revert hab; decide)
      rw [← hP', rename_rename] at hPy_wLow
      exact hPy_irr.ne_zero (by rw [← hP', rename_injective _ hinjS (hPy_wLow.trans (map_zero _).symm), map_zero])
    let j : Fin 5 := if ∃ u ∈ P_y.vars, u.1 0 = false then 1 else 2
    have hj12 : j = 1 ∨ j = 2 := by dsimp only [j]; split_ifs <;> simp
    have hj_not0 : j ≠ 0 := by rcases hj12 with hj | hj <;> simp [hj]
    obtain ⟨u_j, hu_j, hu_j_bit⟩ : ∃ u ∈ P_y.vars, (lowerInitSub 0 u).1 j = false := by
      dsimp only [j]
      split_ifs with h1
      · obtain ⟨u, hu, hu0⟩ := h1
        exact ⟨u, hu, (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 0 x).1 1 = false by decide) u hu0⟩
      · obtain ⟨u, hu, hu1⟩ := hex_j.resolve_left h1
        exact ⟨u, hu, (show ∀ x : NonTop4, x.1 1 = false → (lowerInitSub 0 x).1 2 = false by decide) u hu1⟩
    set q₀ := rename (lowerInitSub 0) P_y
    have hq₀_irr : Irreducible q₀ :=
      irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h) hPy_irr
    have hq₀_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
    have hq₀_deg : ∀ w : InitialVertex 4, q₀.degreeOf w ≤ 1 := fun w ↦ by
      by_cases hw : ∃ u : NonTop4, lowerInitSub 0 u = w
      · obtain ⟨u, rfl⟩ := hw
        rw [degreeOf_rename_of_injective (lowerInitSub_injective 0)]; exact hPy_deg u
      · have hnot : w ∉ q₀.vars := fun hm ↦ by
          obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) P_y hm)
          exact hw ⟨u, heq⟩
        rw [notMem_vars_iff_degreeOf_eq_zero.mp hnot]; exact Nat.zero_le 1
    obtain ⟨w_p, _, hw_p_deg⟩ := exists_var_degreeOf_eq_one_of_irred hq₀_irr hq₀_deg
    -- `q₀` divides NO nonzero `rename (lowerInitSub m) F` for `m ∈ {1, 2, 3, 4}`:
    have hq₀_not_Lm (m : Fin 5) (hm : m ≠ 0) {F : MvPolynomial NonTop4 K} (hF : F ≠ 0) :
        ¬ q₀ ∣ rename (lowerInitSub m) F := by
      intro hdvd
      have hex_w : ∃ w ∈ q₀.vars, w.1 m = true := by
        have hvars : q₀.vars = P_y.vars.image (lowerInitSub 0) :=
          vars_rename_eq_image_of_injOn fun a _ b _ h ↦ lowerInitSub_injective 0 h
        fin_cases m
        · exact absurd rfl hm
        · exact ⟨lowerInitSub 0 (w3Sub 2), hvars ▸ Finset.mem_image_of_mem _ hPy_y2, by decide⟩
        · exact ⟨lowerInitSub 0 (w3Sub 2), hvars ▸ Finset.mem_image_of_mem _ hPy_y2, by decide⟩
        · exact ⟨lowerInitSub 0 v_star, hvars ▸ Finset.mem_image_of_mem _ hv_star,
            (show ∀ x : NonTop4, x.1 2 = true → (lowerInitSub 0 x).1 3 = true by decide) v_star hv_star_2⟩
        · exact ⟨lowerInitSub 0 (w3Sub 2), hvars ▸ Finset.mem_image_of_mem _ hPy_y2, by decide⟩
      obtain ⟨w, hw, hwm⟩ := hex_w
      have hwnot : w ∉ (rename (lowerInitSub m) F).vars := fun hm' ↦ by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F hm')
        have hbm := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
        have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
        rw [h1, hwm] at hbm; exact Bool.false_ne_true hbm
      exact hF (rename_injective _ (lowerInitSub_injective m)
        ((eq_zero_of_dvd_of_mem_vars_notMem hw hwnot hdvd).trans (map_zero _).symm))
    -- `¬ q₀ ∣ lowerA4 0`:
    have hq₀_not_A0 : ¬ q₀ ∣ lowerA4 (polyFn Q) 0 := by
      rw [lowerA4_eq_rename_topASub hMA]
      intro hdvd
      have hPy_A : P_y ∣ topASub Q :=
        dvd_of_rename_dvd_rename_of_injOn hPy_irr.ne_zero (fun a _ b _ h ↦ lowerInitSub_injective 0 h) hdvd
      have hPy_B : P_y ∣ topBSub Q :=
        hPy_dvd.trans ⟨X (w3Sub 0) * X (w3Sub 3) * X (w3Sub 1), by rw [hBeq, hBhat_eq]; ring⟩
      exact hPy_irr.not_isUnit ((coprime_topABSub_of_topB0 h).2.2 P_y hPy_A hPy_B)
    -- `¬ q₀ ∣ clearedUpperEval Q 0 B'` (algebraic 12-line proof via `w_star := lowerInitSub 0 v_star`!):
    have hq₀_not_BU0 : ¬ q₀ ∣ clearedUpperEval Q 0 B' := by
      rw [clearedUpperEval_y2_linear hMA hA_ne (Or.inl rfl) hB'_deg hB'_vars]
      intro hdvd
      rcases hq₀_prime.dvd_or_dvd hdvd with hprod | hlin
      · obtain ⟨m, hm, hqm⟩ := (hq₀_prime.dvd_finsetProd_iff _).mp hprod
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        rw [lowerA4_eq_rename_topASub hMA] at hqm
        exact hq₀_not_Lm m hm0 hA_ne hqm
      · -- `lowerInitSub 0 v_star ∈ q₀.vars` has bit `0 = false` and bit `3 = true`, so absent from `hlin`!
        let w_star := lowerInitSub 0 v_star
        have hw_mem : w_star ∈ q₀.vars := by
          rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h)]
          exact Finset.mem_image_of_mem _ hv_star
        have hw0 : w_star.1 0 = false := by simp [w_star, lowerInitSub, lowerInit_val_self]
        have hw3 : w_star.1 3 = true :=
          (show ∀ x : NonTop4, x.1 2 = true → (lowerInitSub 0 x).1 3 = true by decide) v_star hv_star_2
        have hnot_L3 (F : MvPolynomial NonTop4 K) : w_star ∉ (rename (lowerInitSub 3) F).vars := fun hm ↦ by
          obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) F hm)
          have h3 := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq
          have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
          rw [h1, hw3] at h3; exact Bool.false_ne_true h3
        have hnot_U0 (F : MvPolynomial NonTop4 K) (hF : ∀ u ∈ F.vars, Cube.weight u.1 ≤ 2) :
            w_star ∉ (rename (upperInitMap 0) F).vars := fun hm ↦ by
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 0) F hm)
          have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
          have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 0 x).1 0 = true by decide) u (hF u hu)
          rw [h1, hw0] at h0; exact Bool.false_ne_true h0.symm
        have hw_not_lin : w_star ∉ (lowerA4 (polyFn Q) 3 * rename (upperInitMap 0) (evalZeroVar (w3Sub 2) B') -
            lowerB4 (polyFn Q) 3 * rename (upperInitMap 0) (pderiv (w3Sub 2) B')).vars := fun hm ↦ by
          rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA] at hm
          rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim (hnot_L3 _) (hnot_U0 _ hB'0_le2)
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim (hnot_L3 _) (hnot_U0 _ hB'1_le2)
        have hlin0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not_lin hlin
        -- Evaluate at `edgeY5 0 3 = 0`: kills `lowerB4 3` while keeping `lowerA4 3 * B'₀(U_0') ≠ 0`!
        have hev0 := congrArg (evalZeroVar (edgeY5 0 3 (by decide))) hlin0
        rw [map_zero, map_sub, evalZeroVar_mul, evalZeroVar_mul,
          lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA] at hev0
        have hB3_0 : evalZeroVar (edgeY5 0 3 (by decide)) (rename (lowerInitSub 3) (topBSub Q)) = 0 := by
          simp only [hBeq, map_mul, rename_X,
            (show lowerInitSub 3 (w3Sub 0) = edgeY5 0 3 (by decide) by decide),
            evalZeroVar_X_self, zero_mul]
        have hA3_ne : evalZeroVar (edgeY5 0 3 (by decide)) (rename (lowerInitSub 3) (topASub Q)) ≠ 0 := by
          have h1 : evalZeroVar (edgeY5 0 3 (by decide)) (rename (lowerInitSub 3) (topASub Q)) =
              rename (lowerInitSub 3) (evalZeroVar (w3Sub 0) (topASub Q)) := by
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_)
            rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
            have harg : update a (edgeY5 0 3 (by decide)) 0 ∘ lowerInitSub 3 =
                update (a ∘ lowerInitSub 3) (w3Sub 0) 0 := by
              funext u; dsimp only [Function.comp_apply]
              by_cases hu : u = w3Sub 0
              · subst hu; rw [(show lowerInitSub 3 (w3Sub 0) = edgeY5 0 3 (by decide) by decide), update_self, update_self]
              · have hne : lowerInitSub 3 u ≠ edgeY5 0 3 (by decide) := fun he ↦ hu (lowerInitSub_injective 3
                  (he.trans (show edgeY5 0 3 (by decide) = lowerInitSub 3 (w3Sub 0) by decide)))
                rw [update_of_ne hne, update_of_ne hu]; rfl
            rw [harg, sub_self]
          rw [h1]; intro h0
          exact hA_y0_ne (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
        have hU0_ne : evalZeroVar (edgeY5 0 3 (by decide)) (rename (upperInitMap 0) (evalZeroVar (w3Sub 2) B')) ≠ 0 := by
          have hnot : edgeY5 0 3 (by decide) ∉ (rename (upperInitMap 0) (evalZeroVar (w3Sub 2) B')).vars := fun hm ↦ by
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 0) _ hm)
            have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
            have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 0 x).1 0 = true by decide) u (hB'0_le2 u hu)
            have h2 : (edgeY5 0 3 (by decide)).1 0 = false := by decide
            rw [h1, h2] at h0; exact Bool.false_ne_true h0.symm
          rw [evalZeroVar_eq_self_of_notMem_vars hnot]
          intro h0; apply hB'0_ne
          let S := {u : NonTop4 // u ∈ (evalZeroVar (w3Sub 2) B').vars}
          obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
            (p := evalZeroVar (w3Sub 2) B') (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
          have hinjS : Injective (fun u : S ↦ upperInitMap 0 u.1) := fun a b hab ↦
            Subtype.ext (upperInitMap_inj_on_le2 0 a.1 b.1 (hB'0_le2 a.1 a.2) (hB'0_le2 b.1 b.2) hab)
          rw [← hF', rename_rename] at h0
          rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
        rw [hB3_0, zero_mul, sub_zero] at hev0
        exact mul_ne_zero hA3_ne hU0_ne hev0
    -- By `cross_upperProf`, `eval (upperProf Q a j) (topASub Q) = 0` on `H = {q₀ = 0}` outside `G_ex`:
    let G_ex : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, lowerA4 (polyFn Q) m) *
      (∏ m ∈ (Finset.univ.erase 0).erase 3, lowerB4 (polyFn Q) m) *
      clearedUpperEval Q 0 B'
    have hq_not_Gex : ¬ q₀ ∣ G_ex := by
      intro hdvd
      rcases hq₀_prime.dvd_or_dvd hdvd with h12 | h3
      · rcases hq₀_prime.dvd_or_dvd h12 with hA | hB
        · obtain ⟨m, _, hm⟩ := (hq₀_prime.dvd_finsetProd_iff _).mp hA
          by_cases hm0 : m = 0
          · subst hm0; exact hq₀_not_A0 hm
          · rw [lowerA4_eq_rename_topASub hMA] at hm; exact hq₀_not_Lm m hm0 hA_ne hm
        · obtain ⟨m, hm, hqm⟩ := (hq₀_prime.dvd_finsetProd_iff _).mp hB
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
          rw [lowerB4_eq_rename_topBSub hMA] at hqm; exact hq₀_not_Lm m hm0 hB_ne hqm
      · exact hq₀_not_BU0 h3
    have hAUj_van : ∀ a : InitialData 4 K, eval a q₀ = 0 → eval a G_ex ≠ 0 →
        eval (upperProf Q a j) (topASub Q) = 0 := by
      intro a haq haG
      rw [map_mul, map_mul, map_prod, map_prod] at haG
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦
        Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul haG)) m (Finset.mem_univ m)
      have haB : ∀ m : Fin 5, m ≠ 0 → m ≠ 3 → eval a (lowerB4 (polyFn Q) m) ≠ 0 := fun m hm0 hm3 ↦
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul haG)) m
          (Finset.mem_erase.mpr ⟨hm3, Finset.mem_erase.mpr ⟨hm0, Finset.mem_univ m⟩⟩)
      have haCU0 : eval a (clearedUpperEval Q 0 B') ≠ 0 := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval 0 hB'_deg a (fun m _ ↦ haA m)] at haCU0
      have hB'U0_ne : eval (upperProf Q a 0) B' ≠ 0 := right_ne_zero_of_mul haCU0
      have hz0 : lowerZ Q id a 0 = 0 := by
        rw [lowerZ_id_eq hMA]
        have hB0 : eval (a ∘ lowerInitSub 0) (topBSub Q) = 0 := by
          obtain ⟨H, hH⟩ := hPy_dvd
          have hPy0' : eval (a ∘ lowerInitSub 0) P_y = 0 := by rw [← eval_rename]; exact haq
          rw [hBeq, hBhat_eq, hH, map_mul, map_mul, map_mul, map_mul, hPy0', zero_mul, mul_zero, mul_zero]
        rw [hB0, neg_zero, zero_div]
      have hzm_ne (m : Fin 5) (hm0 : m ≠ 0) (hm3 : m ≠ 3) : lowerZ Q id a m ≠ 0 := by
        rw [lowerZ_id_eq hMA]
        have h1 := haA m; have h2 := haB m hm0 hm3
        rw [lowerA4_eq_rename_topASub hMA, eval_rename] at h1
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename] at h2
        exact div_ne_zero (neg_ne_zero.mpr h2) h1
      have hBU0_ne : eval (upperProf Q a 0) (topBSub Q) ≠ 0 := by
        rw [hBeq, hBhat_eq, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X]
        have h0 : upperProf Q a 0 (w3Sub 0) = lowerZ Q id a 1 := by
          rw [show w3Sub 0 = upSlot 0 1 by decide, upperProf_upSlot Q a (by decide)]
        have h1 : upperProf Q a 0 (w3Sub 1) = lowerZ Q id a 2 := by
          rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q a (by decide)]
        have h3 : upperProf Q a 0 (w3Sub 3) = lowerZ Q id a 4 := by
          rw [show w3Sub 3 = upSlot 0 4 by decide, upperProf_upSlot Q a (by decide)]
        rw [h0, h1, h3]
        exact mul_ne_zero (mul_ne_zero (hzm_ne 1 (by decide) (by decide)) (hzm_ne 4 (by decide) (by decide)))
          (mul_ne_zero (hzm_ne 2 (by decide) (by decide)) hB'U0_ne)
      have hBUj : eval (upperProf Q a j) (topBSub Q) = 0 := by
        rw [hBeq, map_mul, map_mul, eval_X]
        have hup0 : upSlot j 0 = w3Sub 0 := (show ∀ k : Fin 5, k ≠ 0 → upSlot k 0 = w3Sub 0 by decide) j hj_not0
        rw [← hup0, upperProf_upSlot Q a hj_not0.symm, hz0, zero_mul, zero_mul]
      have hcross := cross_upperProf h.cand a 0 j haA
      rw [hBUj, zero_mul] at hcross
      exact (mul_eq_zero.mp hcross).resolve_left hBU0_ne
    -- Peel the 3 remaining weight-3 slots `(m₁, m₂, m₃)` of `U_j'` (`m ≠ 0, j`) via `edgeY5 j m`:
    let k₁ : Fin 5 := if j = 1 then 2 else 1
    let k₂ : Fin 5 := 3
    let k₃ : Fin 5 := 4
    have hk_specs : k₁ ≠ 0 ∧ k₁ ≠ j ∧ k₂ ≠ 0 ∧ k₂ ≠ j ∧ k₃ ≠ 0 ∧ k₃ ≠ j ∧
        upSlot j 0 = w3Sub 0 ∧ upSlot j k₁ = w3Sub 1 ∧ upSlot j k₂ = w3Sub 2 ∧ upSlot j k₃ = w3Sub 3 := by
      rcases hj12 with hj | hj <;> (dsimp only [k₁, k₂, k₃]; rw [hj]; decide)
    have he_not_q₀ (m : Fin 5) (hm0 : m ≠ 0) (hmj : m ≠ j) : edgeY5 j m hmj.symm ∉ q₀.vars := by
      intro hm'; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) P_y hm')
      have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
      have h1 : (lowerInitSub 0 u).1 0 = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : (edgeY5 j m hmj.symm).1 0 = true := by simp [edgeY5_val, hj_not0.symm, hm0.symm]
      rw [h1, h2] at h0; exact Bool.false_ne_true h0
    have hq_not_W (m : Fin 5) (hm0 : m ≠ 0) :
        ¬ q₀ ∣ rename (lowerInitSub m) (wronskianSub Q (upSlot m j)) :=
      hq₀_not_Lm m hm0 (wronskianSub_ne_zero_of_topB0 h (upSlot m j))
    have hup_k1 : upSlot j k₁ = w3Sub 1 := hk_specs.2.2.2.2.2.2.2.1
    have hup_k2 : upSlot j k₂ = w3Sub 2 := hk_specs.2.2.2.2.2.2.2.2.1
    have hup_k3 : upSlot j k₃ = w3Sub 3 := hk_specs.2.2.2.2.2.2.2.2.2
    obtain ⟨G1, hqG1, hG1_van⟩ := peel_mobius_on_hypersurface hMA hq₀_irr hk_specs.2.1
      (he_not_q₀ k₁ hk_specs.1 hk_specs.2.1) (hq_not_W k₁ hk_specs.1) hq_not_Gex
      (fun (_ : Unit) a ↦ upperProf Q a j)
      (fun _ a t _ ↦ upperProf_update_edgeY5 hMA hk_specs.2.1 a t)
      (fun a haq haG _ ↦ hAUj_van a haq haG)
    obtain ⟨G2, hqG2, hG2_van⟩ := peel_mobius_on_hypersurface hMA hq₀_irr hk_specs.2.2.2.1
      (he_not_q₀ k₂ hk_specs.2.2.1 hk_specs.2.2.2.1) (hq_not_W k₂ hk_specs.2.2.1) hqG1
      (fun (z₁ : K) a ↦ update (upperProf Q a j) (w3Sub 1) z₁)
      (fun z₁ a t _ ↦ by
        rw [upperProf_update_edgeY5 hMA hk_specs.2.2.2.1 a t]
        exact Function.update_comm (by rw [hup_k2]; decide : upSlot j k₂ ≠ w3Sub 1) _ _ _)
      (fun a haq haG z₁ ↦ by simpa [hup_k1] using hG1_van a haq haG () z₁)
    obtain ⟨G3, hqG3, hG3_van⟩ := peel_mobius_on_hypersurface hMA hq₀_irr hk_specs.2.2.2.2.2.1
      (he_not_q₀ k₃ hk_specs.2.2.2.2.1 hk_specs.2.2.2.2.2.1) (hq_not_W k₃ hk_specs.2.2.2.2.1) hqG2
      (fun (z12 : K × K) a ↦ update (update (upperProf Q a j) (w3Sub 1) z12.1) (w3Sub 2) z12.2)
      (fun z12 a t _ ↦ by
        rw [upperProf_update_edgeY5 hMA hk_specs.2.2.2.2.2.1 a t,
          Function.update_comm (by rw [hup_k3]; decide : upSlot j k₃ ≠ w3Sub 1),
          Function.update_comm (by rw [hup_k3]; decide : upSlot j k₃ ≠ w3Sub 2)])
      (fun a haq haG z12 ↦ by simpa [hup_k2] using hG2_van a haq haG z12.1 z12.2)
    -- Also require `eval a (lowerA4 0) ≠ 0` so `z₀ = 0` on `H = {q₀ = 0}`!
    let Gfin := G3 * lowerA4 (polyFn Q) 0
    have hqGfin : ¬ q₀ ∣ Gfin := fun hdvd ↦ (hq₀_prime.dvd_or_dvd hdvd).elim hqG3 hq₀_not_A0
    apply hA_y0_ne
    refine evalZeroVar_w3Sub0_eq_zero_of_evalW3 (degreeOf_topASub_le_one hMA) fun z₁ z₂ z₃ ↦ ?_
    have hdvd_ren : q₀ ∣ rename (upperInitMap j) (evalW3 ![0, z₁, z₂, z₃] (topASub Q)) := by
      refine dvd_of_irred_degreeOf_eq_one_of_eval_zero_outside hq₀_irr hw_p_deg hqGfin fun a haq haG ↦ ?_
      rw [map_mul] at haG
      have h1 := hG3_van a haq (left_ne_zero_of_mul haG) (z₁, z₂) z₃
      rw [eval_rename, eval_evalW3]
      have hz0 : lowerZ Q id a 0 = 0 := by
        rw [lowerZ_id_eq hMA]
        have hB0 : eval (a ∘ lowerInitSub 0) (topBSub Q) = 0 := by
          obtain ⟨H, hH⟩ := hPy_dvd
          have hPy0' : eval (a ∘ lowerInitSub 0) P_y = 0 := by rw [← eval_rename]; exact haq
          rw [hBeq, hBhat_eq, hH, map_mul, map_mul, map_mul, map_mul, hPy0', zero_mul, mul_zero, mul_zero]
        rw [hB0, neg_zero, zero_div]
      have harg : updW3 (a ∘ upperInitMap j) ![0, z₁, z₂, z₃] =
          update (update (update (upperProf Q a j) (w3Sub 1) z₁) (w3Sub 2) z₂) (upSlot j k₃) z₃ := by
        funext u
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw; decide
          have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw; decide
          have hne3 : u ≠ upSlot j k₃ := fun h ↦ by
            subst h; rw [hk_specs.2.2.2.2.2.2.2.2.2] at hw; revert hw; decide
          rw [updW3_of_le2 _ _ u hw, update_of_ne hne3, update_of_ne hne2, update_of_ne hne1]
          have hlt := upperInitMap_weight_lt4 j u hw
          rw [upperProf_of_lt _ _ _ _ hlt]; simp [Function.comp_apply, upperInitMap, hlt]
        · have hw3 : Cube.weight u.1 = 3 := by
            have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
          have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
            v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl
          · conv_rhs => rw [hup_k3, update_of_ne (by decide), update_of_ne (by decide),
              update_of_ne (by decide), ← hk_specs.2.2.2.2.2.2.1, upperProf_upSlot Q a hj_not0.symm, hz0]
            simp [updW3]
          · simp [hk_specs.2.2.2.2.2.2.2.2.2, updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
          · simp [hk_specs.2.2.2.2.2.2.2.2.2, updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
          · simp [hk_specs.2.2.2.2.2.2.2.2.2, updW3, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b)]
      rwa [harg]
    -- `lowerInitSub 0 u_j ∈ q₀.vars` has bit `j = false` (absent from `upperInitMap j`), so `evalW3 = 0`!
    have hw_mem : lowerInitSub 0 u_j ∈ q₀.vars := by
      rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h)]
      exact Finset.mem_image_of_mem _ hu_j
    have hw_not : lowerInitSub 0 u_j ∉ (rename (upperInitMap j) (evalW3 ![0, z₁, z₂, z₃] (topASub Q))).vars := fun hm ↦ by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap j) _ hm)
      have hbj := congrArg (fun x : InitialVertex 4 ↦ x.1 j) heq
      have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
        j v (vars_evalW3_le2 _ _ v hv)
      rw [h1, hu_j_bit] at hbj; exact Bool.false_ne_true hbj.symm
    have h0_ren := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd_ren
    let S := {v : NonTop4 // v ∈ (evalW3 ![0, z₁, z₂, z₃] (topASub Q)).vars}
    obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
      (p := evalW3 ![0, z₁, z₂, z₃] (topASub Q)) (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
    have hinjS : Injective (fun v : S ↦ upperInitMap j v.1) := fun a b hab ↦
      Subtype.ext (upperInitMap_inj_on_le2 j a.1 b.1
        (vars_evalW3_le2 _ _ a.1 a.2) (vars_evalW3_le2 _ _ b.1 b.2) hab)
    rw [← hF', rename_rename] at h0_ren
    rw [← hF', rename_injective _ hinjS (h0_ren.trans (map_zero _).symm), map_zero]
  · -- ======================== Subcase 3.2A(ii): `Z(S) = {2}` ========================
    push Not at hZ
    have hPy_bit2 : ∀ u ∈ P_y.vars, u.1 2 = false := fun u hu ↦
      Bool.eq_false_iff.mpr (hZ u hu)
    -- Lemma 3.0 gives `v0 ∈ P_y.vars` (`v0.1 0 = false`) and `v1 ∈ P_y.vars` (`v1.1 1 = false`):
    have hex_v0 : ∃ v ∈ P_y.vars, v.1 0 = false := by
      by_contra hall; push Not at hall
      have hsub : ∀ u ∈ P_y.vars, u = w1Sub 0 ∨ u = w2Sub 0 1 (by decide) ∨
          u = w2Sub 0 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦
        (show ∀ x : NonTop4, (Cube.weight x.1 ≤ 2 ∨ x = w3Sub 2) → x.1 2 = false → x.1 0 = true →
          x = w1Sub 0 ∨ x = w2Sub 0 1 (by decide) ∨ x = w2Sub 0 3 (by decide) ∨ x = w3Sub 2 by decide)
          u (hPy_vars u hu) (hPy_bit2 u hu) (Bool.eq_true_of_not_eq_false (hall u hu))
      obtain ⟨c, hPc, _, _⟩ := sub_dvd_of_wLow_eq_zero_unique_pair (u := w2Sub 0 1 (by decide))
        (v := w2Sub 0 3 (by decide)) (by decide) (by decide) hPy_deg
        (fun a ha b hb heq ↦ by
          rcases hsub a ha with rfl | rfl | rfl | rfl <;> rcases hsub b hb with rfl | rfl | rfl | rfl <;>
            first | (simp; done) | (revert heq; decide))
        (fun a ha hna hnb ↦ by
          rcases hsub a ha with rfl | rfl | rfl | rfl
          · decide
          · exact absurd rfl hna
          · exact absurd rfl hnb
          · decide)
        hPy_wLow
      have hass := (irreducible_X_sub_X (by decide)).associated_of_dvd hPy_irr ⟨c, hPc⟩
      exact (irreducible_X_sub_X (by decide : w2Sub 0 1 (by decide) ≠ w2Sub 0 3 (by decide))).ne_zero
        (eq_zero_of_dvd_of_mem_vars_notMem hPy_y2 (by
          intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h1 <;>
            (simp [MvPolynomial.vars_X] at h1; revert h1; decide)) hass.symm.dvd)
    have hex_v1 : ∃ v ∈ P_y.vars, v.1 1 = false := by
      by_contra hall; push Not at hall
      have hsub : ∀ u ∈ P_y.vars, u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨
          u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦
        (show ∀ x : NonTop4, (Cube.weight x.1 ≤ 2 ∨ x = w3Sub 2) → x.1 2 = false → x.1 1 = true →
          x = w1Sub 1 ∨ x = w2Sub 0 1 (by decide) ∨ x = w2Sub 1 3 (by decide) ∨ x = w3Sub 2 by decide)
          u (hPy_vars u hu) (hPy_bit2 u hu) (Bool.eq_true_of_not_eq_false (hall u hu))
      obtain ⟨c, hPc, _, _⟩ := sub_dvd_of_wLow_eq_zero_unique_pair (u := w2Sub 0 1 (by decide))
        (v := w2Sub 1 3 (by decide)) (by decide) (by decide) hPy_deg
        (fun a ha b hb heq ↦ by
          rcases hsub a ha with rfl | rfl | rfl | rfl <;> rcases hsub b hb with rfl | rfl | rfl | rfl <;>
            first | (simp; done) | (revert heq; decide))
        (fun a ha hna hnb ↦ by
          rcases hsub a ha with rfl | rfl | rfl | rfl
          · decide
          · exact absurd rfl hna
          · exact absurd rfl hnb
          · decide)
        hPy_wLow
      have hass := (irreducible_X_sub_X (by decide)).associated_of_dvd hPy_irr ⟨c, hPc⟩
      exact (irreducible_X_sub_X (by decide : w2Sub 0 1 (by decide) ≠ w2Sub 1 3 (by decide))).ne_zero
        (eq_zero_of_dvd_of_mem_vars_notMem hPy_y2 (by
          intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h1 <;>
            (simp [MvPolynomial.vars_X] at h1; revert h1; decide)) hass.symm.dvd)
    obtain ⟨v0, hv0, hv0_bit⟩ := hex_v0
    obtain ⟨v1, hv1, hv1_bit⟩ := hex_v1
    -- Define `P3, P3', q0, q1` and their decompositions in `w3Sub 0` and `w3Sub 1`:
    set q₀ := rename (lowerInitSub 0) P_y
    set q₁ := rename (lowerInitSub 1) P_y
    set P₃ := rename map03 P_y
    set P₃' := rename map13 P_y
    set P30 := rename map03 Py0
    set P31 := rename map03 Py1
    set P30' := rename map13 Py0
    set P31' := rename map13 Py1
    have hq₀_eq_P₃ : q₀ = rename (lowerInitSub 3) P₃ := by
      dsimp only [q₀, P₃]; rw [rename_rename]
      exact rename_congr_on_vars fun u hu ↦ ((map03_spec u (hPy_bit2 u hu)).1).symm
    have hq₁_eq_P₃' : q₁ = rename (lowerInitSub 3) P₃' := by
      dsimp only [q₁, P₃']; rw [rename_rename]
      exact rename_congr_on_vars fun u hu ↦ ((map13_spec u (hPy_bit2 u hu)).1).symm
    have hP₃_eq : P₃ = X (w3Sub 0) * P31 + P30 := by
      dsimp only [P₃, P31, P30]; conv_lhs => rw [hPy_eq]
      rw [map_add, map_mul, rename_X, (by decide : map03 (w3Sub 2) = w3Sub 0)]
    have hP₃'_eq : P₃' = X (w3Sub 1) * P31' + P30' := by
      dsimp only [P₃', P31', P30']; conv_lhs => rw [hPy_eq]
      rw [map_add, map_mul, rename_X, (by decide : map13 (w3Sub 2) = w3Sub 1)]
    have hP₃_irr : Irreducible P₃ :=
      irreducible_rename_of_injOn (fun a ha b hb h ↦ map03_injOn a b (hPy_bit2 a ha) (hPy_bit2 b hb) h) hPy_irr
    have hP₃'_irr : Irreducible P₃' :=
      irreducible_rename_of_injOn (fun a ha b hb h ↦ map13_injOn a b (hPy_bit2 a ha) (hPy_bit2 b hb) h) hPy_irr
    have hq₀_irr : Irreducible q₀ :=
      irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h) hPy_irr
    have hq₁_irr : Irreducible q₁ :=
      irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 1 h) hPy_irr
    have hq₀_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
    have hq₁_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₁_irr
    have hP₃_wLow : rename wLowCollapse P₃ = 0 := by
      dsimp only [P₃]; rw [rename_rename]
      rw [show rename (wLowCollapse ∘ map03) P_y = rename wLowCollapse P_y from
        rename_congr_on_vars fun u hu ↦ (map03_spec u (hPy_bit2 u hu)).2.1]
      exact hPy_wLow
    have hP₃'_wLow : rename wLowCollapse P₃' = 0 := by
      dsimp only [P₃']; rw [rename_rename]
      rw [show rename (wLowCollapse ∘ map13) P_y = rename wLowCollapse P_y from
        rename_congr_on_vars fun u hu ↦ (map13_spec u (hPy_bit2 u hu)).2.1]
      exact hPy_wLow
    have hP30_bit0 : ∀ u ∈ P30.vars, u.1 0 = false ∧ Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename map03 Py0 hu)
      have hv2 := hPy_bit2 v (vars_evalZeroVar_subset _ _ hv)
      refine ⟨(map03_spec v hv2).2.2, ?_⟩
      have hwt := (map03_spec v hv2).2.1
      have hle := hPy0_le2 v hv
      have hval := congrArg Fin.val hwt; dsimp [wLowCollapse] at hval; omega
    have hP31_bit0 : ∀ u ∈ P31.vars, u.1 0 = false ∧ Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename map03 Py1 hu)
      have hv2 := hPy_bit2 v (vars_pderiv_sub _ _ hv)
      refine ⟨(map03_spec v hv2).2.2, ?_⟩
      have hwt := (map03_spec v hv2).2.1
      have hle := hPy1_le2 v hv
      have hval := congrArg Fin.val hwt; dsimp [wLowCollapse] at hval; omega
    have hP30'_bit1 : ∀ u ∈ P30'.vars, u.1 1 = false ∧ Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename map13 Py0 hu)
      have hv2 := hPy_bit2 v (vars_evalZeroVar_subset _ _ hv)
      refine ⟨(map13_spec v hv2).2.2, ?_⟩
      have hwt := (map13_spec v hv2).2.1
      have hle := hPy0_le2 v hv
      have hval := congrArg Fin.val hwt; dsimp [wLowCollapse] at hval; omega
    have hP31'_bit1 : ∀ u ∈ P31'.vars, u.1 1 = false ∧ Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename map13 Py1 hu)
      have hv2 := hPy_bit2 v (vars_pderiv_sub _ _ hv)
      refine ⟨(map13_spec v hv2).2.2, ?_⟩
      have hwt := (map13_spec v hv2).2.1
      have hle := hPy1_le2 v hv
      have hval := congrArg Fin.val hwt; dsimp [wLowCollapse] at hval; omega
    have hP30_wLow : rename wLowCollapse P30 = 0 := by
      dsimp only [P30]; rw [rename_rename]
      rw [show rename (wLowCollapse ∘ map03) Py0 = rename wLowCollapse Py0 from
        rename_congr_on_vars fun u hu ↦ (map03_spec u (hPy_bit2 u (vars_evalZeroVar_subset _ _ hu))).2.1]
      exact hPy01_wLow.1
    have hP31_wLow : rename wLowCollapse P31 = 0 := by
      dsimp only [P31]; rw [rename_rename]
      rw [show rename (wLowCollapse ∘ map03) Py1 = rename wLowCollapse Py1 from
        rename_congr_on_vars fun u hu ↦ (map03_spec u (hPy_bit2 u (vars_pderiv_sub _ _ hu))).2.1]
      exact hPy01_wLow.2
    have hP30'_wLow : rename wLowCollapse P30' = 0 := by
      dsimp only [P30']; rw [rename_rename]
      rw [show rename (wLowCollapse ∘ map13) Py0 = rename wLowCollapse Py0 from
        rename_congr_on_vars fun u hu ↦ (map13_spec u (hPy_bit2 u (vars_evalZeroVar_subset _ _ hu))).2.1]
      exact hPy01_wLow.1
    have hP31'_wLow : rename wLowCollapse P31' = 0 := by
      dsimp only [P31']; rw [rename_rename]
      rw [show rename (wLowCollapse ∘ map13) Py1 = rename wLowCollapse Py1 from
        rename_congr_on_vars fun u hu ↦ (map13_spec u (hPy_bit2 u (vars_pderiv_sub _ _ hu))).2.1]
      exact hPy01_wLow.2
    have hP30_ne : P30 ≠ 0 := by
      intro h0; apply hPy0_ne
      let S := {u : NonTop4 // u ∈ Py0.vars}
      obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Py0)
        (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinjS : Injective (fun u : S ↦ map03 u.1) := fun a b hab ↦
        Subtype.ext (map03_injOn a.1 b.1 (hPy_bit2 a.1 (vars_evalZeroVar_subset _ _ a.2))
          (hPy_bit2 b.1 (vars_evalZeroVar_subset _ _ b.2)) hab)
      dsimp only [P30] at h0; rw [← hF', rename_rename] at h0
      rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
    have hP31_ne : P31 ≠ 0 := by
      intro h0; apply hPy1_ne
      let S := {u : NonTop4 // u ∈ Py1.vars}
      obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Py1)
        (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinjS : Injective (fun u : S ↦ map03 u.1) := fun a b hab ↦
        Subtype.ext (map03_injOn a.1 b.1 (hPy_bit2 a.1 (vars_pderiv_sub _ _ a.2))
          (hPy_bit2 b.1 (vars_pderiv_sub _ _ b.2)) hab)
      dsimp only [P31] at h0; rw [← hF', rename_rename] at h0
      rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
    have hP30'_ne : P30' ≠ 0 := by
      intro h0; apply hPy0_ne
      let S := {u : NonTop4 // u ∈ Py0.vars}
      obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Py0)
        (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinjS : Injective (fun u : S ↦ map13 u.1) := fun a b hab ↦
        Subtype.ext (map13_injOn a.1 b.1 (hPy_bit2 a.1 (vars_evalZeroVar_subset _ _ a.2))
          (hPy_bit2 b.1 (vars_evalZeroVar_subset _ _ b.2)) hab)
      dsimp only [P30'] at h0; rw [← hF', rename_rename] at h0
      rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
    have hP31'_ne : P31' ≠ 0 := by
      intro h0; apply hPy1_ne
      let S := {u : NonTop4 // u ∈ Py1.vars}
      obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Py1)
        (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinjS : Injective (fun u : S ↦ map13 u.1) := fun a b hab ↦
        Subtype.ext (map13_injOn a.1 b.1 (hPy_bit2 a.1 (vars_pderiv_sub _ _ a.2))
          (hPy_bit2 b.1 (vars_pderiv_sub _ _ b.2)) hab)
      dsimp only [P31'] at h0; rw [← hF', rename_rename] at h0
      rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
    -- Non-divisibility of `L_m'` (`m ∉ {i, 3}`) by `q_i`, and of `A, B'` in `L_3'`:
    have hq₀_not_Lm (m : Fin 5) (hm0 : m ≠ 0) (hm3 : m ≠ 3) {F : MvPolynomial NonTop4 K} (hF : F ≠ 0) :
        ¬ q₀ ∣ rename (lowerInitSub m) F := by
      intro hdvd
      have hw_mem : lowerInitSub 0 (w3Sub 2) ∈ q₀.vars := by
        rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h)]
        exact Finset.mem_image_of_mem _ hPy_y2
      have hwm : (lowerInitSub 0 (w3Sub 2)).1 m = true := by
        fin_cases m <;> first | exact absurd rfl hm0 | exact absurd rfl hm3 | decide
      have hw_not : lowerInitSub 0 (w3Sub 2) ∉ (rename (lowerInitSub m) F).vars := fun hm' ↦ by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F hm')
        have hbm := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
        have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
        rw [h1, hwm] at hbm; exact Bool.false_ne_true hbm
      exact hF (rename_injective _ (lowerInitSub_injective m)
        ((eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd).trans (map_zero _).symm))
    have hq₁_not_Lm (m : Fin 5) (hm1 : m ≠ 1) (hm3 : m ≠ 3) {F : MvPolynomial NonTop4 K} (hF : F ≠ 0) :
        ¬ q₁ ∣ rename (lowerInitSub m) F := by
      intro hdvd
      have hw_mem : lowerInitSub 1 (w3Sub 2) ∈ q₁.vars := by
        rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 1 h)]
        exact Finset.mem_image_of_mem _ hPy_y2
      have hwm : (lowerInitSub 1 (w3Sub 2)).1 m = true := by
        fin_cases m <;> first | exact absurd rfl hm1 | exact absurd rfl hm3 | decide
      have hw_not : lowerInitSub 1 (w3Sub 2) ∉ (rename (lowerInitSub m) F).vars := fun hm' ↦ by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F hm')
        have hbm := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
        have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
        rw [h1, hwm] at hbm; exact Bool.false_ne_true hbm
      exact hF (rename_injective _ (lowerInitSub_injective m)
        ((eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd).trans (map_zero _).symm))
    have hq₀_not_A (m : Fin 5) : ¬ q₀ ∣ lowerA4 (polyFn Q) m := by
      rw [lowerA4_eq_rename_topASub hMA]
      rintro ⟨H, hH⟩; apply h.wLowA_ne
      have h1 := congrArg (rename wLowInit) hH
      have hq0_wLow : rename wLowInit q₀ = 0 := by
        dsimp only [q₀]; rw [rename_rename]
        rw [show rename (wLowInit ∘ lowerInitSub 0) P_y = rename wLowCollapse P_y from
          rename_congr_on_vars fun u _ ↦ wLowInit_lowerInitSub 0 u]
        exact hPy_wLow
      rw [map_mul, hq0_wLow, zero_mul, rename_rename,
        show rename (wLowInit ∘ lowerInitSub m) (topASub Q) = rename wLowCollapse (topASub Q) from
          rename_congr_on_vars fun u _ ↦ wLowInit_lowerInitSub m u] at h1
      exact h1
    have hq₁_not_A (m : Fin 5) : ¬ q₁ ∣ lowerA4 (polyFn Q) m := by
      rw [lowerA4_eq_rename_topASub hMA]
      rintro ⟨H, hH⟩; apply h.wLowA_ne
      have h1 := congrArg (rename wLowInit) hH
      have hq1_wLow : rename wLowInit q₁ = 0 := by
        dsimp only [q₁]; rw [rename_rename]
        rw [show rename (wLowInit ∘ lowerInitSub 1) P_y = rename wLowCollapse P_y from
          rename_congr_on_vars fun u _ ↦ wLowInit_lowerInitSub 1 u]
        exact hPy_wLow
      rw [map_mul, hq1_wLow, zero_mul, rename_rename,
        show rename (wLowInit ∘ lowerInitSub m) (topASub Q) = rename wLowCollapse (topASub Q) from
          rename_congr_on_vars fun u _ ↦ wLowInit_lowerInitSub m u] at h1
      exact h1
    -- **Claim B** (unified for `i = 0` and `i = 1`): `¬ q₀ ∣ clearedUpperEval Q 0 B'` and `¬ q₁ ∣ clearedUpperEval Q 1 B'`!
    have hclaimB (i : Fin 5) (hi : i = 0 ∨ i = 1)
        (yi : NonTop4) (hyi : yi = if i = 0 then w3Sub 0 else w3Sub 1)
        (ei : InitialVertex 4) (hei : ei = lowerInitSub 3 yi)
        (mapi : NonTop4 → NonTop4) (hmapi : mapi = if i = 0 then map03 else map13)
        (vi : NonTop4) (hvi : vi ∈ P_y.vars) (hvi_bit : (lowerInitSub 3 vi).1 i = false) :
        ¬ rename (lowerInitSub i) P_y ∣ clearedUpperEval Q i B' := by
      set qi := rename (lowerInitSub i) P_y
      have hqi_irr : Irreducible qi :=
        irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective i h) hPy_irr
      have hqi_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hqi_irr
      rw [clearedUpperEval_y2_linear hMA hA_ne (hi.imp id Or.inl) hB'_deg hB'_vars]
      intro hdvd
      rcases hqi_prime.dvd_or_dvd hdvd with hprod | hlin
      · obtain ⟨m, _, hqm⟩ := (hqi_prime.dvd_finsetProd_iff _).mp hprod
        rcases hi with rfl | rfl
        · exact hq₀_not_A m hqm
        · exact hq₁_not_A m hqm
      · -- Express `qi`, `lowerA4 3`, `lowerB4 3` linearly in `ei = lowerInitSub 3 yi` (absent from `U_i'^{\le 2}`!):
        have hqi_eq : qi = rename (lowerInitSub 3) (rename mapi Py0) +
            X ei * rename (lowerInitSub 3) (rename mapi Py1) := by
          rcases hi with rfl | rfl
          · subst hmapi; subst hyi; subst hei
            change q₀ = _; rw [hq₀_eq_P₃, hP₃_eq, map_add, map_mul, rename_X, add_comm]; rfl
          · subst hmapi; subst hyi; subst hei
            change q₁ = _; rw [hq₁_eq_P₃', hP₃'_eq, map_add, map_mul, rename_X, add_comm]; rfl
        have hei_bit : ei.1 i = false := by
          rcases hi with rfl | rfl <;> (subst hyi; subst hei; decide)
        have hnot_ei_Ui (F : MvPolynomial NonTop4 K) (hF : ∀ u ∈ F.vars, Cube.weight u.1 ≤ 2) :
            ei ∉ (rename (upperInitMap i) F).vars := fun hm ↦ by
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap i) F hm)
          have hbi := congrArg (fun x : InitialVertex 4 ↦ x.1 i) heq
          have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
            i u (hF u hu)
          rw [h1, hei_bit] at hbi; exact Bool.false_ne_true hbi.symm
        have hnot_ei_P (F : MvPolynomial NonTop4 K) (hF : ∀ u ∈ F.vars, Cube.weight u.1 ≤ 2) :
            ei ∉ (rename (lowerInitSub 3) (rename mapi F)).vars := fun hm ↦ by
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) _ hm)
          have hu_eq : u = yi := lowerInitSub_injective 3 (heq.trans hei)
          obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp (vars_rename mapi F (hu_eq ▸ hu))
          have hle := hF v hv
          rcases hi with rfl | rfl
          · subst hmapi; subst hyi
            have hwt := (map03_spec v (by
              --Wait: `F` is `Py0` or `Py1`, so `v.1 2 = false`? Let's pass `hF_bit2`!
              by_contra htr; exact False.elim (by
                have := congrArg (fun x : NonTop4 ↦ Cube.weight x.1) hvu
                -- Directly check `map03 v = w3Sub 0` implies `Cube.weight v.1 = 3`!
                have h3 : ∀ x : NonTop4, map03 x = w3Sub 0 → Cube.weight x.1 = 3 := by decide
                have := h3 v hvu; omega))).2.1
            have h3 : ∀ x : NonTop4, map03 x = w3Sub 0 → Cube.weight x.1 = 3 := by decide
            have := h3 v hvu; omega
          · subst hmapi; subst hyi
            have h3 : ∀ x : NonTop4, map13 x = w3Sub 1 → Cube.weight x.1 = 3 := by decide
            have := h3 v hvu; omega
        have hB_yi : topBSub Q = X yi * pderiv yi (topBSub Q) := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA yi)
          have h0 : evalZeroVar yi (topBSub Q) = 0 := by
            rcases hi with rfl | rfl <;> (subst hyi; rw [hBeq, hBhat_eq]; simp [evalZeroVar_mul, evalZeroVar_X_self])
          rwa [h0, add_zero] at h1
        have hA_yi := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA yi)
        set Ai0 := evalZeroVar yi (topASub Q)
        set Ai1 := pderiv yi (topASub Q)
        set Bi1 := pderiv yi (topBSub Q)
        have hnot_ei_L3 (F : MvPolynomial NonTop4 K) (hF : yi ∉ F.vars) :
            ei ∉ (rename (lowerInitSub 3) F).vars := fun hm ↦ by
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) F hm)
          exact hF ((lowerInitSub_injective 3 (heq.trans hei)) ▸ hu)
        have hlin_eq : lowerA4 (polyFn Q) 3 * rename (upperInitMap i) (evalZeroVar (w3Sub 2) B') -
            lowerB4 (polyFn Q) 3 * rename (upperInitMap i) (pderiv (w3Sub 2) B') =
            (rename (lowerInitSub 3) Ai0 * rename (upperInitMap i) (evalZeroVar (w3Sub 2) B')) +
            X ei * (rename (lowerInitSub 3) Ai1 * rename (upperInitMap i) (evalZeroVar (w3Sub 2) B') -
              rename (lowerInitSub 3) Bi1 * rename (upperInitMap i) (pderiv (w3Sub 2) B')) := by
          rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA]
          conv_lhs => rw [hA_yi, hB_yi]
          rw [map_add, map_mul, map_mul, rename_X, ← hei]; ring
        rw [hqi_eq, hlin_eq] at hlin
        have hPi1_ne : rename (lowerInitSub 3) (rename mapi Py1) ≠ 0 := by
          intro h0
          have h1 := rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm)
          rcases hi with rfl | rfl <;> (subst hmapi; first | exact hP31_ne h1 | exact hP31'_ne h1)
        have helim := elim_linear_dvd (hnot_ei_P Py0 hPy0_le2) (hnot_ei_P Py1 hPy1_le2)
          (fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim
            (hnot_ei_L3 Ai0 (notMem_vars_evalZeroVar yi _)) (hnot_ei_Ui _ hB'0_le2))
          (fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm)).elim
            (fun h1 ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
              (hnot_ei_L3 Ai1 (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA yi)))
              (hnot_ei_Ui _ hB'0_le2))
            (fun h2 ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
              (hnot_ei_L3 Bi1 (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA yi)))
              (hnot_ei_Ui _ hB'1_le2)))
          hPi1_ne hlin
        -- Rearrange `helim` to `B'₀(U_i') * (Pi1 * Ai0 - Pi0 * Ai1)(L_3') = -B'₁(U_i') * Pi0(L_3') * Bi1(L_3')`:
        set Pi0 := rename mapi Py0
        set Pi1 := rename mapi Py1
        have hrel : rename (upperInitMap i) (evalZeroVar (w3Sub 2) B') *
            rename (lowerInitSub 3) (Pi1 * Ai0 - Pi0 * Ai1) =
            -rename (upperInitMap i) (pderiv (w3Sub 2) B') *
            rename (lowerInitSub 3) Pi0 * rename (lowerInitSub 3) Bi1 := by
          rw [map_sub, map_mul, map_mul]; linear_combination helim
        -- Every irreducible factor of `Pi0(L_3')` has all vars with bit `i = false`, so doesn't divide `B'₀(U_i')`,
        -- nor `Pi1(L_3')`, hence divides `Ai0(L_3')`. Since `Pi0` is multiaffine, `Pi0 ∣ Ai0`!
        have hPi0_ne : Pi0 ≠ 0 := by rcases hi with rfl | rfl <;> (subst hmapi; first | exact hP30_ne | exact hP30'_ne)
        have hPi0_deg : ∀ u : NonTop4, Pi0.degreeOf u ≤ 1 := fun u ↦ by
          rcases hi with rfl | rfl <;> subst hmapi
          · by_cases hu : ∃ v ∈ Py0.vars, map03 v = u
            · obtain ⟨v, hv, rfl⟩ := hu
              have hinj : ∀ a ∈ Py0.vars, ∀ b ∈ Py0.vars, map03 a = map03 b → a = b :=
                fun a ha b hb h ↦ map03_injOn a b (hPy_bit2 a (vars_evalZeroVar_subset _ _ ha))
                  (hPy_bit2 b (vars_evalZeroVar_subset _ _ hb)) h
              let S := {x : NonTop4 // x ∈ Py0.vars}
              obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Py0)
                (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
              have hinjS : Injective (map03 ∘ Subtype.val : S → NonTop4) := fun a b hab ↦ Subtype.ext (hinj a.1 a.2 b.1 b.2 hab)
              dsimp only [Pi0]; rw [← hF', rename_rename]
              have hdegF' : F'.degreeOf ⟨v, hv⟩ ≤ 1 := by
                have h1 := degreeOf_rename_of_injective (Subtype.val_injective (p := (· ∈ Py0.vars))) (p := F') ⟨v, hv⟩
                rw [hF'] at h1; rw [← h1]
                exact (degreeOf_evalZeroVar_le (w3Sub 2) v P_y).trans (hPy_deg v)
              have h2 := degreeOf_rename_of_injective hinjS (p := F') ⟨v, hv⟩
              dsimp only [Function.comp_apply] at h2
              simp only [↓reduceIte]
              rwa [h2]
            · have hnot : u ∉ Pi0.vars := fun hm ↦ by
                obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename map03 Py0 hm)
                exact hu ⟨v, hv, rfl⟩
              rw [notMem_vars_iff_degreeOf_eq_zero.mp hnot]; exact Nat.zero_le 1
          · by_cases hu : ∃ v ∈ Py0.vars, map13 v = u
            · obtain ⟨v, hv, rfl⟩ := hu
              have hinj : ∀ a ∈ Py0.vars, ∀ b ∈ Py0.vars, map13 a = map13 b → a = b :=
                fun a ha b hb h ↦ map13_injOn a b (hPy_bit2 a (vars_evalZeroVar_subset _ _ ha))
                  (hPy_bit2 b (vars_evalZeroVar_subset _ _ hb)) h
              let S := {x : NonTop4 // x ∈ Py0.vars}
              obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := Py0)
                (fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩)
              have hinjS : Injective (map13 ∘ Subtype.val : S → NonTop4) := fun a b hab ↦ Subtype.ext (hinj a.1 a.2 b.1 b.2 hab)
              dsimp only [Pi0]; rw [← hF', rename_rename]
              have hdegF' : F'.degreeOf ⟨v, hv⟩ ≤ 1 := by
                have h1 := degreeOf_rename_of_injective (Subtype.val_injective (p := (· ∈ Py0.vars))) (p := F') ⟨v, hv⟩
                rw [hF'] at h1; rw [← h1]
                exact (degreeOf_evalZeroVar_le (w3Sub 2) v P_y).trans (hPy_deg v)
              have h2 := degreeOf_rename_of_injective hinjS (p := F') ⟨v, hv⟩
              dsimp only [Function.comp_apply] at h2
              simp only [(by decide : (1 : Fin 5) ≠ 0), ↓reduceIte]
              rwa [h2]
            · have hnot : u ∉ Pi0.vars := fun hm ↦ by
                obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename map13 Py0 hm)
                exact hu ⟨v, hv, rfl⟩
              rw [notMem_vars_iff_degreeOf_eq_zero.mp hnot]; exact Nat.zero_le 1
        have hPi0_dvd_Ai0 : Pi0 ∣ Ai0 := by
          refine dvd_of_irred_dvd_of_multiaffine hPi0_ne hPi0_deg fun R hR hR_Pi0 ↦ ?_
          have hR_L3_irr : Irreducible (rename (lowerInitSub 3) R) :=
            irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hR
          have hR_L3_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hR_L3_irr
          have hR_L3_dvd : rename (lowerInitSub 3) R ∣
              rename (upperInitMap i) (evalZeroVar (w3Sub 2) B') * rename (lowerInitSub 3) (Pi1 * Ai0 - Pi0 * Ai1) := by
            rw [hrel]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (map_dvd (rename (lowerInitSub 3)) hR_Pi0) _) _
          -- `R(L_3')` has a variable with bit `i = false`, so `¬ R(L_3') ∣ B'₀(U_i')`!
          have hR_not_Ui : ¬ rename (lowerInitSub 3) R ∣ rename (upperInitMap i) (evalZeroVar (w3Sub 2) B') := by
            intro hdvd
            have hR_deg : ∀ u : NonTop4, R.degreeOf u ≤ 1 := fun u ↦
              (degreeOf_dvd_le hPi0_ne hR_Pi0 u).trans (hPi0_deg u)
            obtain ⟨u, hu, _⟩ := exists_var_degreeOf_eq_one_of_irred hR hR_deg
            have hu_Pi0 : u ∈ Pi0.vars := by
              by_contra hnot; exact hPi0_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hnot hR_Pi0)
            have hubit : (lowerInitSub 3 u).1 i = false := by
              rcases hi with rfl | rfl <;> subst hmapi
              · exact (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 3 x).1 0 = false by decide) u (hP30_bit0 u hu_Pi0).1
              · exact (show ∀ x : NonTop4, x.1 1 = false → (lowerInitSub 3 x).1 1 = false by decide) u (hP30'_bit1 u hu_Pi0).1
            have hw_mem : lowerInitSub 3 u ∈ (rename (lowerInitSub 3) R).vars := by
              rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h)]
              exact Finset.mem_image_of_mem _ hu
            have hw_not : lowerInitSub 3 u ∉ (rename (upperInitMap i) (evalZeroVar (w3Sub 2) B')).vars := fun hm ↦ by
              obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap i) _ hm)
              have hbi := congrArg (fun x : InitialVertex 4 ↦ x.1 i) heq
              have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
                i v (hB'0_le2 v hv)
              rw [h1, hubit] at hbi; exact Bool.false_ne_true hbi.symm
            have h0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd
            apply hB'0_ne
            let S := {v : NonTop4 // v ∈ (evalZeroVar (w3Sub 2) B').vars}
            obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
              (p := evalZeroVar (w3Sub 2) B') (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
            have hinjS : Injective (fun v : S ↦ upperInitMap i v.1) := fun a b hab ↦
              Subtype.ext (upperInitMap_inj_on_le2 i a.1 b.1 (hB'0_le2 a.1 a.2) (hB'0_le2 b.1 b.2) hab)
            rw [← hF', rename_rename] at h0
            rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
          have hR_sub := dvd_of_rename_dvd_rename_of_injOn hR.ne_zero (fun a _ b _ h ↦ lowerInitSub_injective 3 h)
            ((hR_L3_prime.dvd_or_dvd hR_L3_dvd).resolve_left hR_not_Ui)
          have hR_prod : R ∣ Pi1 * Ai0 := (dvd_sub_left (dvd_mul_of_dvd_left hR_Pi0 Ai1)).mp hR_sub
          have hR_not_Pi1 : ¬ R ∣ Pi1 := by
            intro hR_Pi1
            have hR_Pi : R ∣ rename mapi P_y := by
              rcases hi with rfl | rfl
              · subst hmapi; simp only [↓reduceIte]
                change R ∣ P₃; rw [hP₃_eq]; exact dvd_add (dvd_mul_of_dvd_right hR_Pi1 _) hR_Pi0
              · subst hmapi; simp only [(by decide : (1 : Fin 5) ≠ 0), ↓reduceIte]
                change R ∣ P₃'; rw [hP₃'_eq]; exact dvd_add (dvd_mul_of_dvd_right hR_Pi1 _) hR_Pi0
            have hPi_irr : Irreducible (rename mapi P_y) := by
              rcases hi with rfl | rfl
              · subst hmapi; simp only [↓reduceIte]; exact hP₃_irr
              · subst hmapi; simp only [(by decide : (1 : Fin 5) ≠ 0), ↓reduceIte]; exact hP₃'_irr
            have hass := hR.associated_of_dvd hPi_irr hR_Pi
            have hyi_mem : yi ∈ (rename mapi P_y).vars := by
              rcases hi with rfl | rfl
              · subst hmapi; subst hyi; simp only [↓reduceIte]
                rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ map03_injOn a b (hPy_bit2 a ha) (hPy_bit2 b hb) h)]
                exact Finset.mem_image.mpr ⟨w3Sub 2, hPy_y2, by decide⟩
              · subst hmapi; subst hyi; simp only [(by decide : (1 : Fin 5) ≠ 0), ↓reduceIte]
                rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ map13_injOn a b (hPy_bit2 a ha) (hPy_bit2 b hb) h)]
                exact Finset.mem_image.mpr ⟨w3Sub 2, hPy_y2, by decide⟩
            have hyi_not : yi ∉ Pi0.vars := fun hm ↦ by
              rcases hi with rfl | rfl
              · subst hmapi; subst hyi; simp only [↓reduceIte] at hm
                have := (hP30_bit0 _ hm).2; revert this; decide
              · subst hmapi; subst hyi; simp only [(by decide : (1 : Fin 5) ≠ 0), ↓reduceIte] at hm
                have := (hP30'_bit1 _ hm).2; revert this; decide
            exact hPi0_ne (eq_zero_of_dvd_of_mem_vars_notMem hyi_mem hyi_not (hass.symm.dvd.trans hR_Pi0))
          exact ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hR).dvd_or_dvd hR_prod).resolve_left hR_not_Pi1
        -- Cancel `Pi0(L_3')` from `hrel`, then `P_y(L_3') ∣ (Pi1 * Ãi0 - Ai1)(L_3')`, evaluate on `W_low`!
        obtain ⟨Ai0', hAi0'⟩ := hPi0_dvd_Ai0
        have hrel2 : rename (upperInitMap i) (evalZeroVar (w3Sub 2) B') *
            rename (lowerInitSub 3) (Pi1 * Ai0' - Ai1) =
            -rename (upperInitMap i) (pderiv (w3Sub 2) B') * rename (lowerInitSub 3) Bi1 := by
          have hPi0_L3_ne : rename (lowerInitSub 3) Pi0 ≠ 0 := fun h0 ↦
            hPi0_ne (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
          refine mul_left_cancel₀ hPi0_L3_ne ?_
          have h1 : rename (lowerInitSub 3) Pi0 * rename (lowerInitSub 3) (Pi1 * Ai0' - Ai1) =
              rename (lowerInitSub 3) (Pi1 * Ai0 - Pi0 * Ai1) := by
            rw [← map_mul]; congr 1; rw [hAi0']; ring
          linear_combination hrel + rename (upperInitMap i) (evalZeroVar (w3Sub 2) B') * h1
        have hPy_dvd_Bi1 : P_y ∣ Bi1 := by
          have h1 : Bi1 = pderiv yi (topBSub Q) := rfl
          rcases hi with rfl | rfl <;> (subst hyi; rw [h1, hBeq, hBhat_eq]; simp only [↓reduceIte, (by decide : (1 : Fin 5) ≠ 0)])
          · have hBi : pderiv (w3Sub 0) (X (w3Sub 0) * X (w3Sub 3) * (X (w3Sub 1) * B')) =
                X (w3Sub 3) * (X (w3Sub 1) * B') := by
              have hnot0 : w3Sub 0 ∉ (X (w3Sub 3) * (X (w3Sub 1) * B')).vars := fun hm ↦ by
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
                · simp [MvPolynomial.vars_X] at h1; revert h1; decide
                · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h21 | h22
                  · simp [MvPolynomial.vars_X] at h21; revert h21; decide
                  · rcases hB'_vars _ h22 with hw | hw <;> (revert hw; decide)
              rw [mul_assoc, pderiv_mul', pderiv_X_self, mul_one,
                MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot0, mul_zero, zero_add]
            rw [hBi]; exact hPy_dvd.trans ⟨X (w3Sub 3) * X (w3Sub 1), by ring⟩
          · have hBi : pderiv (w3Sub 1) (X (w3Sub 0) * X (w3Sub 3) * (X (w3Sub 1) * B')) =
                X (w3Sub 0) * X (w3Sub 3) * B' := by
              have hnot1 : w3Sub 1 ∉ (X (w3Sub 0) * X (w3Sub 3) * B').vars := fun hm ↦ by
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
                · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h11 | h11 <;>
                    (simp [MvPolynomial.vars_X] at h11; revert h11; decide)
                · rcases hB'_vars _ h2 with hw | hw <;> (revert hw; decide)
              have hre : X (w3Sub 0) * X (w3Sub 3) * (X (w3Sub 1) * B') =
                  X (w3Sub 1) * (X (w3Sub 0) * X (w3Sub 3) * B') := by ring
              rw [hre, pderiv_mul', pderiv_X_self, mul_one,
                MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot1, mul_zero, zero_add]
            rw [hBi]; exact hPy_dvd.trans ⟨X (w3Sub 0) * X (w3Sub 3), by ring⟩
        have hPy_L3_irr : Irreducible (rename (lowerInitSub 3) P_y) :=
          irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hPy_irr
        have hPy_L3_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPy_L3_irr
        have hPy_not_Ui : ¬ rename (lowerInitSub 3) P_y ∣ rename (upperInitMap i) (evalZeroVar (w3Sub 2) B') := by
          intro hdvd
          have hw_mem : lowerInitSub 3 vi ∈ (rename (lowerInitSub 3) P_y).vars := by
            rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h)]
            exact Finset.mem_image_of_mem _ hvi
          have hw_not : lowerInitSub 3 vi ∉ (rename (upperInitMap i) (evalZeroVar (w3Sub 2) B')).vars := fun hm ↦ by
            obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap i) _ hm)
            have hbi := congrArg (fun x : InitialVertex 4 ↦ x.1 i) heq
            have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
              i v (hB'0_le2 v hv)
            rw [h1, hvi_bit] at hbi; exact Bool.false_ne_true hbi.symm
          have h0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd
          apply hB'0_ne
          let S := {v : NonTop4 // v ∈ (evalZeroVar (w3Sub 2) B').vars}
          obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
            (p := evalZeroVar (w3Sub 2) B') (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
          have hinjS : Injective (fun v : S ↦ upperInitMap i v.1) := fun a b hab ↦
            Subtype.ext (upperInitMap_inj_on_le2 i a.1 b.1 (hB'0_le2 a.1 a.2) (hB'0_le2 b.1 b.2) hab)
          rw [← hF', rename_rename] at h0
          rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
        have hPy_dvd_diff : P_y ∣ (Pi1 * Ai0' - Ai1) := by
          have hdvd1 : rename (lowerInitSub 3) P_y ∣
              rename (upperInitMap i) (evalZeroVar (w3Sub 2) B') * rename (lowerInitSub 3) (Pi1 * Ai0' - Ai1) := by
            rw [hrel2]; exact dvd_mul_of_dvd_right (map_dvd (rename (lowerInitSub 3)) hPy_dvd_Bi1) _
          exact dvd_of_rename_dvd_rename_of_injOn hPy_irr.ne_zero (fun a _ b _ h ↦ lowerInitSub_injective 3 h)
            ((hPy_L3_prime.dvd_or_dvd hdvd1).resolve_left hPy_not_Ui)
        -- Evaluate on `W_low`: `Pi0, Pi1, P_y` all vanish on `W_low`, so `Ai0(W_low) = Ai1(W_low) = 0 ⇒ A(W_low) = 0`!
        have hPi0_wLow : rename wLowCollapse Pi0 = 0 := by rcases hi with rfl | rfl <;> (subst hmapi; first | exact hP30_wLow | exact hP30'_wLow)
        have hPi1_wLow : rename wLowCollapse Pi1 = 0 := by rcases hi with rfl | rfl <;> (subst hmapi; first | exact hP31_wLow | exact hP31'_wLow)
        have hAi0_wLow : rename wLowCollapse Ai0 = 0 := by rw [hAi0', map_mul, hPi0_wLow, zero_mul]
        have hAi1_wLow : rename wLowCollapse Ai1 = 0 := by
          obtain ⟨H, hH⟩ := hPy_dvd_diff
          have h1 := congrArg (rename wLowCollapse) hH
          rw [map_sub, map_mul, map_mul, hPi1_wLow, hPy_wLow, zero_mul, zero_mul, zero_sub, neg_eq_zero] at h1
          exact h1
        apply h.wLowA_ne
        rw [hA_yi, map_add, map_mul, hAi1_wLow, hAi0_wLow, mul_zero, add_zero]
    have hq₀_not_BU0 : ¬ q₀ ∣ clearedUpperEval Q 0 B' :=
      hclaimB 0 (Or.inl rfl) (w3Sub 0) rfl (lowerInitSub 3 (w3Sub 0)) rfl map03 rfl v0 hv0
        ((show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 3 x).1 0 = false by decide) v0 hv0_bit)
    have hq₁_not_BU1 : ¬ q₁ ∣ clearedUpperEval Q 1 B' :=
      hclaimB 1 (Or.inr rfl) (w3Sub 1) rfl (lowerInitSub 3 (w3Sub 1)) rfl map13 rfl v1 hv1
        ((show ∀ x : NonTop4, x.1 1 = false → (lowerInitSub 3 x).1 1 = false by decide) v1 hv1_bit)
    -- From Claim B + `cross_upperProf`: `A(U_1')|_{H_0} = 0` and `A(U_0')|_{H_1} = 0`!
    -- Build a helper that takes `(i, j_op)` in `{(0, 1), (1, 0)}`, peels `(z_2, z_4)` on `H_i`, and yields:
    -- (a) `G24` with `¬ q_i ∣ G24` such that on `H_i` outside `G24`, for ALL `z₂, z₄ : K`,
    --     `eval (updW3 (a ∘ upperInitMap j_op) ![0, z₂, lowerZ Q id a 3, z₄]) (topASub Q) = 0`;
    -- (b) consequently `P_i3 ∣ evalZeroVar (w3Sub (1 - i)) (topASub Q)`!
    -- Apply `peel24_and_dvd_aux` to `(0, 1)` AND `(1, 0)`:
    obtain ⟨G24, hqG24, hG24_van, hP3_dvd_Ay1⟩ :=
      peel24_and_dvd_aux h hBeq hBhat_eq hB'_ne hB'_vars hPy_irr hPy_dvd hPy_y2
        hMA hB_ne hB'_deg hPy_deg hA_y0_ne hPy_bit2 hv0 hv0_bit
        hq₀_eq_P₃ hq₁_eq_P₃' hP₃_irr hP₃'_irr hP₃_wLow hP₃'_wLow
        hq₀_not_Lm hq₁_not_Lm hq₀_not_A hq₁_not_A hq₀_not_BU0 hq₁_not_BU1 0 1 (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨_, _, _, hP3'_dvd_Ay0⟩ :=
      peel24_and_dvd_aux h hBeq hBhat_eq hB'_ne hB'_vars hPy_irr hPy_dvd hPy_y2
        hMA hB_ne hB'_deg hPy_deg hA_y0_ne hPy_bit2 hv0 hv0_bit
        hq₀_eq_P₃ hq₁_eq_P₃' hP₃_irr hP₃'_irr hP₃_wLow hP₃'_wLow
        hq₀_not_Lm hq₁_not_Lm hq₀_not_A hq₁_not_A hq₀_not_BU0 hq₁_not_BU1 1 0 (Or.inr ⟨rfl, rfl⟩)
    simp only [↓reduceIte, (by decide : (1 : Fin 5) ≠ 0)] at hP3_dvd_Ay1 hP3'_dvd_Ay0
    -- Write `topASub Q = A₀₀ + y₀ A₁₀ + y₁ A₀₁ + y₀ y₁ A₁₁` and factor `A₀₀ = P30 Q₁₀ = P30' Q₀₁`:
    set A00 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q))
    set A10 := pderiv (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q))
    set A01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 1) (topASub Q))
    set A11 := pderiv (w3Sub 0) (pderiv (w3Sub 1) (topASub Q))
    have hAy1_eq : evalZeroVar (w3Sub 1) (topASub Q) = X (w3Sub 0) * A10 + A00 :=
      eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) (w3Sub 0) _).trans (degreeOf_topASub_le_one hMA _))
    have hAy0_eq : evalZeroVar (w3Sub 0) (topASub Q) = X (w3Sub 1) * A01 + A00 := by
      have hcomm : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q)) =
          evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub Q)) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
        rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar,
          Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 1), sub_self]
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 0) (w3Sub 1) _).trans (degreeOf_topASub_le_one hMA _))
      have hpd_comm : pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub Q)) = A01 :=
        (evalZeroVar_pderiv (by decide) (degreeOf_topASub_le_one hMA (w3Sub 1))).symm
      rw [hpd_comm, ← hcomm] at h1; exact h1
    have hA_full : topASub Q = A00 + X (w3Sub 0) * A10 + X (w3Sub 1) * A01 + X (w3Sub 0) * X (w3Sub 1) * A11 := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 1))
      have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) (w3Sub 0) _).trans (degreeOf_topASub_le_one hMA _))
      rw [hAy1_eq] at h1; rw [h2] at h1; dsimp only [A11, A01, A10, A00] at *; linear_combination h1
    obtain ⟨Q10, hQ10⟩ := hP3_dvd_Ay1
    obtain ⟨Q01, hQ01⟩ := hP3'_dvd_Ay0
    change evalZeroVar (w3Sub 1) (topASub Q) = P₃ * Q10 at hQ10
    change evalZeroVar (w3Sub 0) (topASub Q) = P₃' * Q01 at hQ01
    have hAy1_ne : evalZeroVar (w3Sub 1) (topASub Q) ≠ 0 := fun h0 ↦ by
      have hy1_dvd_A : (X (w3Sub 1) : MvPolynomial NonTop4 K) ∣ topASub Q := by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 1))
        rw [h0, add_zero] at h1; exact ⟨_, h1⟩
      have hy1_dvd_B : (X (w3Sub 1) : MvPolynomial NonTop4 K) ∣ topBSub Q :=
        ⟨X (w3Sub 0) * X (w3Sub 3) * B', by rw [hBeq, hBhat_eq]; ring⟩
      exact (irreducible_X_mv (K := K) (w3Sub 1)).not_isUnit
        ((coprime_topABSub_of_topB0 h).2.2 _ hy1_dvd_A hy1_dvd_B)
    have hP3_mem0 : w3Sub 0 ∈ P₃.vars := by
      rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ map03_injOn a b (hPy_bit2 a ha) (hPy_bit2 b hb) h)]
      exact Finset.mem_image.mpr ⟨w3Sub 2, hPy_y2, by decide⟩
    have hP3'_mem1 : w3Sub 1 ∈ P₃'.vars := by
      rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ map13_injOn a b (hPy_bit2 a ha) (hPy_bit2 b hb) h)]
      exact Finset.mem_image.mpr ⟨w3Sub 2, hPy_y2, by decide⟩
    have hQ10_not0 : w3Sub 0 ∉ Q10.vars :=
      notMem_vars_right_of_mul_degreeOf_le_one (hQ10 ▸ hAy1_ne)
        (hQ10 ▸ ((degreeOf_evalZeroVar_le (w3Sub 1) (w3Sub 0) _).trans (degreeOf_topASub_le_one hMA _))) hP3_mem0
    have hQ01_not1 : w3Sub 1 ∉ Q01.vars :=
      notMem_vars_right_of_mul_degreeOf_le_one (hQ01 ▸ hA_y0_ne)
        (hQ01 ▸ ((degreeOf_evalZeroVar_le (w3Sub 0) (w3Sub 1) _).trans (degreeOf_topASub_le_one hMA _))) hP3'_mem1
    have hQ10_ne : Q10 ≠ 0 := fun h0 ↦ hAy1_ne (by rw [hQ10, h0, mul_zero])
    have hQ01_ne : Q01 ≠ 0 := fun h0 ↦ hA_y0_ne (by rw [hQ01, h0, mul_zero])
    have hP30_not0' : w3Sub 0 ∉ P30.vars := fun hm ↦ by have := (hP30_bit0 _ hm).2; revert this; decide
    have hP31_not0' : w3Sub 0 ∉ P31.vars := fun hm ↦ by have := (hP31_bit0 _ hm).2; revert this; decide
    have hP30'_not1' : w3Sub 1 ∉ P30'.vars := fun hm ↦ by have := (hP30'_bit1 _ hm).2; revert this; decide
    have hP31'_not1' : w3Sub 1 ∉ P31'.vars := fun hm ↦ by have := (hP31'_bit1 _ hm).2; revert this; decide
    have hA00_eq1 : A00 = P30 * Q10 := by
      have h1 := congrArg (evalZeroVar (w3Sub 0)) hQ10
      change A00 = evalZeroVar (w3Sub 0) (P₃ * Q10) at h1
      rw [hP₃_eq, evalZeroVar_mul, evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self, zero_mul,
        zero_add, evalZeroVar_eq_self_of_notMem_vars hP30_not0',
        evalZeroVar_eq_self_of_notMem_vars hQ10_not0] at h1
      exact h1
    have hA10_eq : A10 = P31 * Q10 := by
      have h1 := congrArg (pderiv (w3Sub 0)) hQ10
      change A10 = pderiv (w3Sub 0) (P₃ * Q10) at h1
      rw [hP₃_eq, pderiv_mul', map_add, pderiv_mul', pderiv_X_self, mul_one,
        MvPolynomial.pderiv_eq_zero_of_notMem_vars hP31_not0',
        MvPolynomial.pderiv_eq_zero_of_notMem_vars hP30_not0',
        MvPolynomial.pderiv_eq_zero_of_notMem_vars hQ10_not0] at h1
      linear_combination h1
    have hA00_eq2 : A00 = P30' * Q01 := by
      have hcomm : evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub Q)) = A00 := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
        rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar,
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 0), sub_self]
      have h1 := congrArg (evalZeroVar (w3Sub 1)) hQ01
      rw [hcomm, hP₃'_eq, evalZeroVar_mul, evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self, zero_mul,
        zero_add, evalZeroVar_eq_self_of_notMem_vars hP30'_not1',
        evalZeroVar_eq_self_of_notMem_vars hQ01_not1] at h1
      exact h1
    have hA01_eq : A01 = P31' * Q01 := by
      have hpd_comm : pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub Q)) = A01 :=
        (evalZeroVar_pderiv (by decide) (degreeOf_topASub_le_one hMA (w3Sub 1))).symm
      have h1 := congrArg (pderiv (w3Sub 1)) hQ01
      rw [hpd_comm, hP₃'_eq, pderiv_mul', map_add, pderiv_mul', pderiv_X_self, mul_one,
        MvPolynomial.pderiv_eq_zero_of_notMem_vars hP31'_not1',
        MvPolynomial.pderiv_eq_zero_of_notMem_vars hP30'_not1',
        MvPolynomial.pderiv_eq_zero_of_notMem_vars hQ01_not1] at h1
      linear_combination h1
    have hA00_ne : A00 ≠ 0 := by rw [hA00_eq1]; exact mul_ne_zero hP30_ne hQ10_ne
    have hA00_deg : ∀ u : NonTop4, A00.degreeOf u ≤ 1 := fun u ↦
      ((degreeOf_evalZeroVar_le (w3Sub 0) u _).trans (degreeOf_evalZeroVar_le (w3Sub 1) u _)).trans
        (degreeOf_topASub_le_one hMA u)
    have hA11_wLow_ne : rename wLowCollapse A11 ≠ 0 := fun h0 ↦ h.wLowA_ne (by
      rw [hA_full, hA00_eq1, hA10_eq, hA01_eq, map_add, map_add, map_add, map_mul, map_mul,
        map_mul, map_mul, map_mul, map_mul, map_mul, hP30_wLow, hP31_wLow, hP31'_wLow, h0]
      ring)
    -- **Dichotomy:** every `W_low`-vanishing irreducible factor of `Py0` is associate to `w₁ - w₃` or `w₀₁ - w₀₃`!
    have hPy0_factor_dichotomy (R : MvPolynomial NonTop4 K) (hR : Irreducible R)
        (hR_dvd : R ∣ Py0) (hR_wLow : rename wLowCollapse R = 0) :
        Associated R (X (w1Sub 1) - X (w1Sub 3)) ∨
        Associated R (X (w2Sub 0 1 (by decide)) - X (w2Sub 0 3 (by decide))) := by
      have hR_le2 : ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 ∧ u.1 2 = false := fun u hu ↦ by
        have hm : u ∈ Py0.vars := by by_contra hnot; exact hPy0_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hnot hR_dvd)
        exact ⟨hPy0_le2 u hm, hPy_bit2 u (vars_evalZeroVar_subset _ _ hm)⟩
      have hR_deg : ∀ u : NonTop4, R.degreeOf u ≤ 1 := fun u ↦
        (degreeOf_dvd_le hPy0_ne hR_dvd u).trans ((degreeOf_evalZeroVar_le (w3Sub 2) u P_y).trans (hPy_deg u))
      have hR_split : (∀ u ∈ R.vars, u.1 0 = false) ∨ (∀ u ∈ R.vars, u.1 0 = true) := by
        by_contra hmix; push Not at hmix
        obtain ⟨⟨u_t, hu_t, hbit_t'⟩, ⟨u_f, hu_f, hbit_f'⟩⟩ := hmix
        have hbit_t : u_t.1 0 = true := Bool.eq_true_of_not_eq_false hbit_t'
        have hbit_f : u_f.1 0 = false := Bool.eq_false_iff.mpr hbit_f'
        let R3 := rename map03 R
        let R3' := rename map13 R
        have hR3_irr : Irreducible R3 :=
          irreducible_rename_of_injOn (fun a ha b hb h ↦ map03_injOn a b (hR_le2 a ha).2 (hR_le2 b hb).2 h) hR
        have hR3'_irr : Irreducible R3' :=
          irreducible_rename_of_injOn (fun a ha b hb h ↦ map13_injOn a b (hR_le2 a ha).2 (hR_le2 b hb).2 h) hR
        have hR3_dvd : R3 ∣ A00 := by rw [hA00_eq1]; exact (map_dvd (rename map03) hR_dvd).trans (dvd_mul_right _ _)
        have hR3'_dvd : R3' ∣ A00 := by rw [hA00_eq2]; exact (map_dvd (rename map13) hR_dvd).trans (dvd_mul_right _ _)
        have hshared : map03 u_f = map13 u_f :=
          (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → x.1 2 = false → x.1 0 = false → map03 x = map13 x by decide)
            u_f (hR_le2 u_f hu_f).1 (hR_le2 u_f hu_f).2 hbit_f
        have hmem_f3 : map03 u_f ∈ R3.vars := by
          rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ map03_injOn a b (hR_le2 a ha).2 (hR_le2 b hb).2 h)]
          exact Finset.mem_image_of_mem _ hu_f
        have hmem_f3' : map03 u_f ∈ R3'.vars := by
          rw [hshared, vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ map13_injOn a b (hR_le2 a ha).2 (hR_le2 b hb).2 h)]
          exact Finset.mem_image_of_mem _ hu_f
        have hmem_t3 : map03 u_t ∈ R3.vars := by
          rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ map03_injOn a b (hR_le2 a ha).2 (hR_le2 b hb).2 h)]
          exact Finset.mem_image_of_mem _ hu_t
        have hnot_t3' : map03 u_t ∉ R3'.vars := fun hm ↦ by
          obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename map13 R hm)
          have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → x.1 2 = false → x.1 0 = true → (map03 x).1 1 = true by decide)
            u_t (hR_le2 u_t hu_t).1 (hR_le2 u_t hu_t).2 hbit_t
          have h2 := (map13_spec v (hR_le2 v hv).2).2.2
          have := congrArg (fun x : NonTop4 ↦ x.1 1) heq
          rw [h2, h1] at this; exact Bool.false_ne_true this
        have hnot_ass : ¬ Associated R3 R3' := fun hA ↦ by
          obtain ⟨u, hu⟩ := hA
          have hC := eq_C_of_isUnit u.isUnit
          have hcne : (u : MvPolynomial NonTop4 K).coeff 0 ≠ 0 := fun hc ↦ u.ne_zero (by rw [hC, hc, map_zero])
          have hv_eq : R3.vars = R3'.vars := by
            rw [← hu, hC]; ext x; simp only [mem_vars_iff_degreeOf_ne_zero]
            rw [mul_comm, degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hcne)]
          exact hnot_t3' (hv_eq ▸ hmem_t3)
        have hdisj := disjoint_vars_of_not_associated_dvd_multiaffine hA00_ne hA00_deg
          hR3_irr hR3'_irr hnot_ass hR3_dvd hR3'_dvd
        exact Finset.disjoint_left.mp hdisj hmem_f3 hmem_f3'
      rcases hR_split with hf | ht
      · left
        have hsub : ∀ u ∈ R.vars, u = bSub ∨ u = w1Sub 1 ∨ u = w1Sub 3 ∨ u = w2Sub 1 3 (by decide) := fun u hu ↦
          (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → x.1 2 = false → x.1 0 = false →
            x = bSub ∨ x = w1Sub 1 ∨ x = w1Sub 3 ∨ x = w2Sub 1 3 (by decide) by decide)
            u (hR_le2 u hu).1 (hR_le2 u hu).2 (hf u hu)
        obtain ⟨c, hRc, _, _⟩ := sub_dvd_of_wLow_eq_zero_unique_pair (u := w1Sub 1) (v := w1Sub 3)
          (by decide) (by decide) hR_deg
          (fun a ha b hb heq ↦ by
            rcases hsub a ha with rfl | rfl | rfl | rfl <;> rcases hsub b hb with rfl | rfl | rfl | rfl <;>
              first | (simp; done) | (revert heq; decide))
          (fun a ha hna hnb ↦ by
            rcases hsub a ha with rfl | rfl | rfl | rfl
            · decide
            · exact absurd rfl hna
            · exact absurd rfl hnb
            · decide)
          hR_wLow
        exact ((irreducible_X_sub_X (by decide)).associated_of_dvd hR ⟨c, hRc⟩).symm
      · right
        have hsub : ∀ u ∈ R.vars, u = w1Sub 0 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 0 3 (by decide) := fun u hu ↦
          (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → x.1 2 = false → x.1 0 = true →
            x = w1Sub 0 ∨ x = w2Sub 0 1 (by decide) ∨ x = w2Sub 0 3 (by decide) by decide)
            u (hR_le2 u hu).1 (hR_le2 u hu).2 (ht u hu)
        obtain ⟨c, hRc, _, _⟩ := sub_dvd_of_wLow_eq_zero_unique_pair (u := w2Sub 0 1 (by decide))
          (v := w2Sub 0 3 (by decide)) (by decide) (by decide) hR_deg
          (fun a ha b hb heq ↦ by
            rcases hsub a ha with rfl | rfl | rfl <;> rcases hsub b hb with rfl | rfl | rfl <;>
              first | (simp; done) | (revert heq; decide))
          (fun a ha hna hnb ↦ by
            rcases hsub a ha with rfl | rfl | rfl
            · decide
            · exact absurd rfl hna
            · exact absurd rfl hnb)
          hR_wLow
        exact ((irreducible_X_sub_X (by decide)).associated_of_dvd hR ⟨c, hRc⟩).symm
    -- Extract coprime multiaffine `N, D ∈ K[V4_le2]` (`N ≠ 0`, `D ≠ 0`) with `N(U_1') = z_3 * D(U_1')` on `H_0`!
    -- From `hG24_van`, expand `evalZeroVar (w3Sub 0) (topASub Q)` in `(w3Sub 1, w3Sub 3)` and `w3Sub 2`!
    have hex_ND : ∃ N D : MvPolynomial NonTop4 K,
        N ≠ 0 ∧ D ≠ 0 ∧
        (∀ u ∈ N.vars, Cube.weight u.1 ≤ 2) ∧ (∀ u ∈ D.vars, Cube.weight u.1 ≤ 2) ∧
        (∀ u : NonTop4, N.degreeOf u ≤ 1) ∧ (∀ u : NonTop4, D.degreeOf u ≤ 1) ∧
        (∀ R : MvPolynomial NonTop4 K, Irreducible R → ¬ (R ∣ N ∧ R ∣ D)) ∧
        q₀ ∣ (rename (upperInitMap 1) N * rename (lowerInitSub 3) (A01 + X (w3Sub 0) * A11) +
          rename (upperInitMap 1) D * rename (lowerInitSub 3) (X (w3Sub 0) * X (w3Sub 3) * B')) := by
      -- For any `(z₂, z₄) ∈ {(0,0), (1,0), (0,1), (1,1)}`, `evalOneVar y₃ z₄ (evalOneVar y₁ z₂ (evalZeroVar y₀ A))`
      -- is linear in `y₂`: `c₀(z₂, z₄) + X y₂ * c₁(z₂, z₄)`, and vanishes when `y₂ := z_3` on `H_0`!
      let A_y0 := evalZeroVar (w3Sub 0) (topASub Q)
      let slice (z₂ z₄ : K) : MvPolynomial NonTop4 K :=
        evalOneVar (w3Sub 3) z₄ (evalOneVar (w3Sub 1) z₂ A_y0)
      have hslice_deg (z₂ z₄ : K) (u : NonTop4) : (slice z₂ z₄).degreeOf u ≤ 1 :=
        (degreeOf_evalOneVar_le ((degreeOf_evalOneVar_le
          ((degreeOf_evalZeroVar_le (w3Sub 0) _ _).trans (degreeOf_topASub_le_one hMA _)) _ _).trans
          ((degreeOf_evalZeroVar_le (w3Sub 0) _ _).trans (degreeOf_topASub_le_one hMA _))) _ _).trans
          ((degreeOf_evalOneVar_le ((degreeOf_evalZeroVar_le (w3Sub 0) _ _).trans (degreeOf_topASub_le_one hMA _)) _ _).trans
            ((degreeOf_evalZeroVar_le (w3Sub 0) _ _).trans (degreeOf_topASub_le_one hMA _)))
      have hslice_c_le2 (z₂ z₄ : K) :
          (∀ u ∈ (evalZeroVar (w3Sub 2) (slice z₂ z₄)).vars, Cube.weight u.1 ≤ 2) ∧
          (∀ u ∈ (pderiv (w3Sub 2) (slice z₂ z₄)).vars, Cube.weight u.1 ≤ 2) := by
        have hnot (z₂ z₄ : K) (q : Fin 4) (hq : q = 0 ∨ q = 1 ∨ q = 3) : w3Sub q ∉ (slice z₂ z₄).vars := by
          have h0 : evalOneVar (w3Sub q) 0 (slice z₂ z₄) = slice z₂ z₄ := by
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
            rw [map_sub, eval_evalOneVar]; dsimp only [slice, A_y0]
            rw [eval_evalOneVar, eval_evalOneVar, eval_evalZeroVar,
              eval_evalOneVar, eval_evalOneVar, eval_evalZeroVar]
            rcases hq with rfl | rfl | rfl
            · rw [Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 3),
                Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 1), Function.update_idem, sub_self]
            · rw [Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 3), Function.update_idem, sub_self]
            · rw [Function.update_idem, sub_self]
          intro hm
          have heq : evalZeroVar (w3Sub q) (slice z₂ z₄) = slice z₂ z₄ := by
            have := evalOneVar_eq_C_mul_pderiv_add (hslice_deg z₂ z₄ (w3Sub q)) 0
            rw [map_zero, zero_mul, zero_add] at this; rw [← this, h0]
          exact notMem_vars_evalZeroVar (w3Sub q) _ (heq ▸ hm)
        refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
        · by_contra hgt
          have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
          have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl
          · exact hnot z₂ z₄ 0 (Or.inl rfl) (vars_evalZeroVar_subset _ _ hu)
          · exact hnot z₂ z₄ 1 (Or.inr (Or.inl rfl)) (vars_evalZeroVar_subset _ _ hu)
          · exact notMem_vars_evalZeroVar (w3Sub 2) _ hu
          · exact hnot z₂ z₄ 3 (Or.inr (Or.inr rfl)) (vars_evalZeroVar_subset _ _ hu)
        · by_contra hgt
          have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
          have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl
          · exact hnot z₂ z₄ 0 (Or.inl rfl) (vars_pderiv_sub _ _ hu)
          · exact hnot z₂ z₄ 1 (Or.inr (Or.inl rfl)) (vars_pderiv_sub _ _ hu)
          · exact notMem_vars_pderiv_of_degreeOf_le_one (hslice_deg z₂ z₄ (w3Sub 2)) hu
          · exact hnot z₂ z₄ 3 (Or.inr (Or.inr rfl)) (vars_pderiv_sub _ _ hu)
      -- At least one `(z₂, z₄) ∈ {0, 1}²` has `pderiv (w3Sub 2) (slice z₂ z₄) ≠ 0`!
      have hex_c1 : ∃ z₂ z₄ : K, pderiv (w3Sub 2) (slice z₂ z₄) ≠ 0 := by
        by_contra hall; push Not at hall
        have hslice0 (z₂ z₄ : K) : slice z₂ z₄ = 0 := by
          have hlin := eq_X_mul_pderiv_add_evalZeroVar (hslice_deg z₂ z₄ (w3Sub 2))
          rw [hall z₂ z₄, mul_zero, zero_add] at hlin
          have hq₀_deg : ∀ w : InitialVertex 4, q₀.degreeOf w ≤ 1 := fun w ↦ by
            by_cases hw : ∃ u : NonTop4, lowerInitSub 0 u = w
            · obtain ⟨u, rfl⟩ := hw; rw [degreeOf_rename_of_injective (lowerInitSub_injective 0)]; exact hPy_deg u
            · have hnot : w ∉ q₀.vars := fun hm ↦ by
                obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) P_y hm); exact hw ⟨u, heq⟩
              rw [notMem_vars_iff_degreeOf_eq_zero.mp hnot]; exact Nat.zero_le 1
          obtain ⟨w_p, _, hw_p_deg⟩ := exists_var_degreeOf_eq_one_of_irred hq₀_irr hq₀_deg
          have hdvd_ren : q₀ ∣ rename (upperInitMap 1) (slice z₂ z₄) := by
            refine dvd_of_irred_degreeOf_eq_one_of_eval_zero_outside hq₀_irr hw_p_deg hqG24 fun a haq haG ↦ ?_
            rw [eval_rename, hlin]
            have h1 := hG24_van a haq haG z₂ z₄
            have hev : eval (updW3 (a ∘ upperInitMap 1) ![0, z₂, lowerZ Q id a 3, z₄]) (topASub Q) =
                eval (a ∘ upperInitMap 1) (evalZeroVar (w3Sub 2) (slice z₂ z₄)) := by
              have h2 : eval (updW3 (a ∘ upperInitMap 1) ![0, z₂, lowerZ Q id a 3, z₄]) (topASub Q) =
                  eval (update (a ∘ upperInitMap 1) (w3Sub 2) (lowerZ Q id a 3)) (slice z₂ z₄) := by
                dsimp only [slice, A_y0]
                rw [eval_evalOneVar, eval_evalOneVar, eval_evalZeroVar, updW3_eq_updates_slice]
              rw [h2]; conv_lhs => rw [hlin]
              exact eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub 2) _) _ _
            rw [← hev]; exact h1
          have hw_mem : lowerInitSub 0 v0 ∈ q₀.vars := by
            rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h)]
            exact Finset.mem_image_of_mem _ hv0
          have hw_bit : (lowerInitSub 0 v0).1 1 = false :=
            (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 0 x).1 1 = false by decide) v0 hv0_bit
          have hle2_s : ∀ u ∈ (slice z₂ z₄).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
            rw [hlin] at hu; exact (hslice_c_le2 z₂ z₄).1 u hu
          have hw_not : lowerInitSub 0 v0 ∉ (rename (upperInitMap 1) (slice z₂ z₄)).vars := fun hm ↦ by
            obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) _ hm)
            have hb1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
            have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) v (hle2_s v hv)
            rw [h1, hw_bit] at hb1; exact Bool.false_ne_true hb1.symm
          have h0_ren := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd_ren
          let S := {v : NonTop4 // v ∈ (slice z₂ z₄).vars}
          obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
            (p := slice z₂ z₄) (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
          have hinjS : Injective (fun v : S ↦ upperInitMap 1 v.1) := fun a b hab ↦
            Subtype.ext (upperInitMap_inj_on_le2 1 a.1 b.1 (hle2_s a.1 a.2) (hle2_s b.1 b.2) hab)
          rw [← hF', rename_rename] at h0_ren
          rw [← hF', rename_injective _ hinjS (h0_ren.trans (map_zero _).symm), map_zero]
        have h1 (z₂ : K) : (0 : MvPolynomial NonTop4 K) ∣ evalOneVar (w3Sub 1) z₂ A_y0 :=
          dvd_of_dvd_evalOneVar_01 ((degreeOf_evalOneVar_le
            ((degreeOf_evalZeroVar_le (w3Sub 0) _ _).trans (degreeOf_topASub_le_one hMA _)) _ _).trans
            ((degreeOf_evalZeroVar_le (w3Sub 0) _ _).trans (degreeOf_topASub_le_one hMA _)))
            (by rw [zero_dvd_iff]; exact hslice0 z₂ 0) (by rw [zero_dvd_iff]; exact hslice0 z₂ 1)
        exact hA_y0_ne (zero_dvd_iff.mp (dvd_of_dvd_evalOneVar_01
          ((degreeOf_evalZeroVar_le (w3Sub 0) _ _).trans (degreeOf_topASub_le_one hMA _))
          (h1 0) (h1 1)))
      obtain ⟨z₂₀, z₄₀, hc1_ne⟩ := hex_c1
      set N_raw := -evalZeroVar (w3Sub 2) (slice z₂₀ z₄₀)
      set D_raw := pderiv (w3Sub 2) (slice z₂₀ z₄₀)
      obtain ⟨H_gcd, N, D, hN_eq, hD_eq, hD_ne, hND_cop⟩ := exists_coprime_factorization N_raw D_raw hc1_ne
      have hH_ne : H_gcd ≠ 0 := fun h0 ↦ hc1_ne (by rw [hD_eq, h0, zero_mul])
      have hN_deg : ∀ u : NonTop4, N.degreeOf u ≤ 1 := fun u ↦ by
        by_cases hN0 : N = 0
        · rw [hN0, degreeOf_zero]; exact Nat.zero_le 1
        · exact (degreeOf_dvd_le (b := N_raw) (by rw [hN_eq]; exact mul_ne_zero hH_ne hN0) ⟨H_gcd, by rw [hN_eq, mul_comm]⟩ u).trans
            (by rw [degreeOf_neg]; exact (degreeOf_evalZeroVar_le (w3Sub 2) u _).trans (hslice_deg z₂₀ z₄₀ u))
      have hD_deg : ∀ u : NonTop4, D.degreeOf u ≤ 1 := fun u ↦
        (degreeOf_dvd_le hc1_ne ⟨H_gcd, by rw [hD_eq, mul_comm]⟩ u).trans
          ((degreeOf_pderiv_le (w3Sub 2) u _).trans (hslice_deg z₂₀ z₄₀ u))
      have hN_le2 : ∀ u ∈ N.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        by_contra hgt
        have hnot : u ∉ N_raw.vars := fun hm ↦ hgt ((hslice_c_le2 z₂₀ z₄₀).1 u (by
          simpa [N_raw, MvPolynomial.vars_neg] using hm))
        exact (by intro h0; rw [h0] at hu; simp at hu : N ≠ 0) (by
          have hNR0 := eq_zero_of_dvd_of_mem_vars_notMem hu hnot ⟨H_gcd, by rw [hN_eq, mul_comm]⟩
          exact (mul_eq_zero.mp (hN_eq.symm.trans hNR0)).resolve_left hH_ne)
      have hD_le2 : ∀ u ∈ D.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        by_contra hgt
        have hnot : u ∉ D_raw.vars := fun hm ↦ hgt ((hslice_c_le2 z₂₀ z₄₀).2 u hm)
        exact hc1_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hnot ⟨H_gcd, by rw [hD_eq, mul_comm]⟩)
      have hH_le2 : ∀ u ∈ H_gcd.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        by_contra hgt
        have hnot : u ∉ D_raw.vars := fun hm ↦ hgt ((hslice_c_le2 z₂₀ z₄₀).2 u hm)
        exact hc1_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hnot ⟨D, hD_eq⟩)
      -- Show `q₀ ∣ rename (upperInitMap 1) N * (A01 + y₀ A11)(L_3') + rename (upperInitMap 1) D * (y₀ y₃ B')(L_3')`:
      have hq₀_deg : ∀ w : InitialVertex 4, q₀.degreeOf w ≤ 1 := fun w ↦ by
        by_cases hw : ∃ u : NonTop4, lowerInitSub 0 u = w
        · obtain ⟨u, rfl⟩ := hw; rw [degreeOf_rename_of_injective (lowerInitSub_injective 0)]; exact hPy_deg u
        · have hnot : w ∉ q₀.vars := fun hm ↦ by
            obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) P_y hm); exact hw ⟨u, heq⟩
          rw [notMem_vars_iff_degreeOf_eq_zero.mp hnot]; exact Nat.zero_le 1
      obtain ⟨w_p, _, hw_p_deg⟩ := exists_var_degreeOf_eq_one_of_irred hq₀_irr hq₀_deg
      have hq₀_not_H : ¬ q₀ ∣ rename (upperInitMap 1) H_gcd := by
        intro hdvd
        have hw_mem : lowerInitSub 0 v0 ∈ q₀.vars := by
          rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h)]
          exact Finset.mem_image_of_mem _ hv0
        have hw_bit : (lowerInitSub 0 v0).1 1 = false :=
          (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 0 x).1 1 = false by decide) v0 hv0_bit
        have hw_not : lowerInitSub 0 v0 ∉ (rename (upperInitMap 1) H_gcd).vars := fun hm ↦ by
          obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) _ hm)
          have hb1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
          have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) v (hH_le2 v hv)
          rw [h1, hw_bit] at hb1; exact Bool.false_ne_true hb1.symm
        have h0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd
        apply hH_ne
        let S := {v : NonTop4 // v ∈ H_gcd.vars}
        obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := H_gcd)
          (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
        have hinjS : Injective (fun v : S ↦ upperInitMap 1 v.1) := fun a b hab ↦
          Subtype.ext (upperInitMap_inj_on_le2 1 a.1 b.1 (hH_le2 a.1 a.2) (hH_le2 b.1 b.2) hab)
        rw [← hF', rename_rename] at h0
        rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
      have hq₀_not_e13 : ¬ q₀ ∣ (X (edgeY5 1 3 (by decide)) : MvPolynomial (InitialVertex 4) K) :=
        not_dvd_X_of_wLow_zero hPy_irr hPy_wLow (fun a _ b _ h ↦ lowerInitSub_injective 0 h) _
      let G_ND := G24 * lowerA4 (polyFn Q) 3 * X (edgeY5 1 3 (by decide))
      have hqG_ND : ¬ q₀ ∣ G_ND := fun hdvd ↦
        (hq₀_prime.dvd_or_dvd hdvd).elim
          (fun h1 ↦ (hq₀_prime.dvd_or_dvd h1).elim hqG24 (hq₀_not_A 3)) hq₀_not_e13
      have hdvd_raw : q₀ ∣ rename (upperInitMap 1) H_gcd *
          (rename (upperInitMap 1) N * rename (lowerInitSub 3) (A01 + X (w3Sub 0) * A11) +
            rename (upperInitMap 1) D * rename (lowerInitSub 3) (X (w3Sub 0) * X (w3Sub 3) * B')) := by
        refine dvd_of_irred_degreeOf_eq_one_of_eval_zero_outside hq₀_irr hw_p_deg hqG_ND fun a haq haG ↦ ?_
        rw [map_mul, map_mul, eval_X] at haG
        have haG24 := left_ne_zero_of_mul (left_ne_zero_of_mul haG)
        have haA3 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
        have ha13 := right_ne_zero_of_mul haG
        have hvan := hG24_van a haq haG24 z₂₀ z₄₀
        have hev : eval (updW3 (a ∘ upperInitMap 1) ![0, z₂₀, lowerZ Q id a 3, z₄₀]) (topASub Q) =
            lowerZ Q id a 3 * eval (a ∘ upperInitMap 1) D_raw - eval (a ∘ upperInitMap 1) N_raw := by
          have h1 : eval (updW3 (a ∘ upperInitMap 1) ![0, z₂₀, lowerZ Q id a 3, z₄₀]) (topASub Q) =
              eval (update (a ∘ upperInitMap 1) (w3Sub 2) (lowerZ Q id a 3)) (slice z₂₀ z₄₀) := by
            dsimp only [slice, A_y0]
            rw [eval_evalOneVar, eval_evalOneVar, eval_evalZeroVar, updW3_eq_updates_slice]
          rw [h1, eval_update_linear (hslice_deg z₂₀ z₄₀ (w3Sub 2))]
          dsimp only [N_raw, D_raw]; rw [map_neg]; ring
        rw [hev] at hvan
        -- On `H_0`, `A(L_3') = a₁₃ * (A01 + y₀ A11)(L_3')` and `B(L_3') = a₁₃ * (y₀ y₃ B')(L_3')`!
        have hA3_eq : eval (a ∘ lowerInitSub 3) (topASub Q) =
            a (edgeY5 1 3 (by decide)) * eval (a ∘ lowerInitSub 3) (A01 + X (w3Sub 0) * A11) := by
          have hP3_0 : eval (a ∘ lowerInitSub 3) P₃ = 0 := by rw [← eval_rename, ← hq₀_eq_P₃]; exact haq
          have h1 : topASub Q = P₃ * Q10 + X (w3Sub 1) * (A01 + X (w3Sub 0) * A11) := by
            linear_combination hA_full + hQ10 - hAy1_eq
          rw [h1, map_add, map_mul, map_mul, eval_X, Function.comp_apply,
            (show lowerInitSub 3 (w3Sub 1) = edgeY5 1 3 (by decide) by decide), hP3_0, zero_mul, zero_add]
        have hB3_eq : eval (a ∘ lowerInitSub 3) (topBSub Q) =
            a (edgeY5 1 3 (by decide)) * eval (a ∘ lowerInitSub 3) (X (w3Sub 0) * X (w3Sub 3) * B') := by
          have h1 : topBSub Q = X (w3Sub 1) * (X (w3Sub 0) * X (w3Sub 3) * B') := by rw [hBeq, hBhat_eq]; ring
          rw [h1, map_mul, eval_X, Function.comp_apply,
            (show lowerInitSub 3 (w3Sub 1) = edgeY5 1 3 (by decide) by decide)]
        have hA3_ne' : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename] at haA3; exact haA3
        have hden_ne : eval (a ∘ lowerInitSub 3) (A01 + X (w3Sub 0) * A11) ≠ 0 := fun h0 ↦
          hA3_ne' (by rw [hA3_eq, h0, mul_zero])
        have hz3 : lowerZ Q id a 3 =
            -eval (a ∘ lowerInitSub 3) (X (w3Sub 0) * X (w3Sub 3) * B') /
              eval (a ∘ lowerInitSub 3) (A01 + X (w3Sub 0) * A11) := by
          rw [lowerZ_id_eq hMA, hA3_eq, hB3_eq, ← mul_neg, mul_div_mul_left _ _ ha13]
        rw [hz3] at hvan
        have hclear : eval (a ∘ upperInitMap 1) N_raw * eval (a ∘ lowerInitSub 3) (A01 + X (w3Sub 0) * A11) +
            eval (a ∘ upperInitMap 1) D_raw * eval (a ∘ lowerInitSub 3) (X (w3Sub 0) * X (w3Sub 3) * B') = 0 := by
          have hmul := congrArg (· * eval (a ∘ lowerInitSub 3) (A01 + X (w3Sub 0) * A11)) hvan
          rw [sub_mul, mul_right_comm, div_mul_cancel₀ _ hden_ne, zero_mul] at hmul
          linear_combination -hmul
        rw [map_mul, map_add, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename, eval_rename]
        have hN' : eval (a ∘ upperInitMap 1) N_raw = eval (a ∘ upperInitMap 1) H_gcd * eval (a ∘ upperInitMap 1) N := by
          rw [hN_eq, map_mul]
        have hD' : eval (a ∘ upperInitMap 1) D_raw = eval (a ∘ upperInitMap 1) H_gcd * eval (a ∘ upperInitMap 1) D := by
          rw [hD_eq, map_mul]
        rw [hN', hD'] at hclear; linear_combination hclear
      have hdvd_ND := (hq₀_prime.dvd_or_dvd hdvd_raw).resolve_left hq₀_not_H
      have hN_ne : N ≠ 0 := by
        intro hN0
        rw [hN0, map_zero, zero_mul, zero_add] at hdvd_ND
        have hq₀_not_D : ¬ q₀ ∣ rename (upperInitMap 1) D := by
          intro hd
          have hw_mem : lowerInitSub 0 v0 ∈ q₀.vars := by
            rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h)]
            exact Finset.mem_image_of_mem _ hv0
          have hw_bit : (lowerInitSub 0 v0).1 1 = false :=
            (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 0 x).1 1 = false by decide) v0 hv0_bit
          have hw_not : lowerInitSub 0 v0 ∉ (rename (upperInitMap 1) D).vars := fun hm ↦ by
            obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) _ hm)
            have hb1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
            have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) v (hD_le2 v hv)
            rw [h1, hw_bit] at hb1; exact Bool.false_ne_true hb1.symm
          have h0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hd
          apply hD_ne
          let S := {v : NonTop4 // v ∈ D.vars}
          obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := D)
            (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
          have hinjS : Injective (fun v : S ↦ upperInitMap 1 v.1) := fun a b hab ↦
            Subtype.ext (upperInitMap_inj_on_le2 1 a.1 b.1 (hD_le2 a.1 a.2) (hD_le2 b.1 b.2) hab)
          rw [← hF', rename_rename] at h0
          rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
        have hdvd_B := (hq₀_prime.dvd_or_dvd hdvd_ND).resolve_left hq₀_not_D
        rw [hq₀_eq_P₃] at hdvd_B
        have hP3_dvd_B := dvd_of_rename_dvd_rename_of_injOn hP₃_irr.ne_zero
          (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hdvd_B
        have hP3_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP₃_irr
        have hnotX (u : NonTop4) : ¬ P₃ ∣ (X u : MvPolynomial NonTop4 K) := by
          have := not_dvd_X_of_wLow_zero (f := id) hP₃_irr hP₃_wLow (fun a _ b _ h ↦ h) u
          rwa [rename_id] at this
        have hnotB' : ¬ P₃ ∣ B' := fun hd ↦
          hB'_ne (eq_zero_of_dvd_of_mem_vars_notMem hP3_mem0
            (fun hm ↦ by rcases hB'_vars _ hm with hw | hw <;> (revert hw; decide)) hd)
        exact (hP3_prime.dvd_or_dvd hP3_dvd_B).elim
          (fun h1 ↦ (hP3_prime.dvd_or_dvd h1).elim (hnotX _) (hnotX _)) hnotB'
      exact ⟨N, D, hN_ne, hD_ne, hN_le2, hD_le2, hN_deg, hD_deg, hND_cop, hdvd_ND⟩
    obtain ⟨N, D, hN_ne, hD_ne, hN_le2, hD_le2, hN_deg, hD_deg, hND_cop, hq₀_dvd_ND⟩ := hex_ND
    -- **Derive Equation (3.3)** via `elim_quad_dvd` in `e03 := edgeY5 0 3 = lowerInitSub 3 (w3Sub 0) = upperInitMap 1 (w2Sub 1 3)`!
    let e03 := edgeY5 0 3 (by decide)
    have he03_L3 : lowerInitSub 3 (w3Sub 0) = e03 := by decide
    have he03_U1 : upperInitMap 1 (w2Sub 1 3 (by decide)) = e03 := by decide
    set NU := rename (upperInitMap 1) N
    set DU := rename (upperInitMap 1) D
    set N0 := evalZeroVar e03 NU
    set N1 := pderiv e03 NU
    set D0 := evalZeroVar e03 DU
    set D1 := pderiv e03 DU
    have hNU_deg : NU.degreeOf e03 ≤ 1 := degreeOf_rename_upperInitMap_le hN_le2 hN_deg e03
    have hDU_deg : DU.degreeOf e03 ≤ 1 := degreeOf_rename_upperInitMap_le hD_le2 hD_deg e03
    have hNU_eq : NU = X e03 * N1 + N0 := eq_X_mul_pderiv_add_evalZeroVar hNU_deg
    have hDU_eq : DU = X e03 * D1 + D0 := eq_X_mul_pderiv_add_evalZeroVar hDU_deg
    have hnot_e03_L3 (F : MvPolynomial NonTop4 K) (hF : w3Sub 0 ∉ F.vars) :
        e03 ∉ (rename (lowerInitSub 3) F).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) F hm)
      exact hF ((lowerInitSub_injective 3 (heq.trans he03_L3.symm)) ▸ hu)
    have hA01_not0 : w3Sub 0 ∉ A01.vars := notMem_vars_evalZeroVar (w3Sub 0) _
    have hA11_not0 : w3Sub 0 ∉ A11.vars := notMem_vars_pderiv_of_degreeOf_le_one
      ((degreeOf_pderiv_le (w3Sub 1) (w3Sub 0) _).trans (degreeOf_topASub_le_one hMA _))
    have hB'y3_not0 : w3Sub 0 ∉ (X (w3Sub 3) * B').vars := fun hm ↦ by
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
      · simp [MvPolynomial.vars_X] at h1; revert h1; decide
      · rcases hB'_vars _ h2 with hw | hw <;> (revert hw; decide)
    have hP30_not0 : w3Sub 0 ∉ P30.vars := fun hm ↦ by have := (hP30_bit0 _ hm).2; revert this; decide
    have hP31_not0 : w3Sub 0 ∉ P31.vars := fun hm ↦ by have := (hP31_bit0 _ hm).2; revert this; decide
    have hq₀_lin : q₀ = rename (lowerInitSub 3) P30 + X e03 * rename (lowerInitSub 3) P31 := by
      rw [hq₀_eq_P₃, hP₃_eq, map_add, map_mul, rename_X, he03_L3, add_comm]
    have hquad_eq : NU * rename (lowerInitSub 3) (A01 + X (w3Sub 0) * A11) +
        DU * rename (lowerInitSub 3) (X (w3Sub 0) * X (w3Sub 3) * B') =
        (N0 * rename (lowerInitSub 3) A01) +
        X e03 * (N1 * rename (lowerInitSub 3) A01 + N0 * rename (lowerInitSub 3) A11 +
          D0 * rename (lowerInitSub 3) (X (w3Sub 3) * B')) +
        X e03 ^ 2 * (N1 * rename (lowerInitSub 3) A11 + D1 * rename (lowerInitSub 3) (X (w3Sub 3) * B')) := by
      conv_lhs =>
        rw [hNU_eq, hDU_eq, mul_assoc (X (w3Sub 0)) (X (w3Sub 3)) B',
          map_add, map_mul, map_mul, rename_X, he03_L3]
      ring
    rw [hq₀_lin, hquad_eq] at hq₀_dvd_ND
    have hP31_L3_ne : rename (lowerInitSub 3) P31 ≠ 0 := fun h0 ↦
      hP31_ne (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
    have heq33_raw := elim_quad_dvd (hnot_e03_L3 P30 hP30_not0) (hnot_e03_L3 P31 hP31_not0)
      (fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim
        (notMem_vars_evalZeroVar e03 _) (hnot_e03_L3 A01 hA01_not0))
      (fun hm ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h12 | h3
        · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h12) with h1 | h2
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
              (notMem_vars_pderiv_of_degreeOf_le_one hNU_deg) (hnot_e03_L3 A01 hA01_not0)
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
              (notMem_vars_evalZeroVar e03 _) (hnot_e03_L3 A11 hA11_not0)
        · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h3)).elim
            (notMem_vars_evalZeroVar e03 _) (hnot_e03_L3 _ hB'y3_not0))
      (fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim
        (fun h1 ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
          (notMem_vars_pderiv_of_degreeOf_le_one hNU_deg) (hnot_e03_L3 A11 hA11_not0))
        (fun h2 ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
          (notMem_vars_pderiv_of_degreeOf_le_one hDU_deg) (hnot_e03_L3 _ hB'y3_not0)))
      hP31_L3_ne hq₀_dvd_ND
    -- Rewrite `heq33_raw` into exact Equation (3.3):
    have heq33 : (rename (lowerInitSub 3) P31 * N0 - rename (lowerInitSub 3) P30 * N1) *
        (rename (lowerInitSub 3) P31 * rename (lowerInitSub 3) P31' * rename (lowerInitSub 3) Q01 -
          rename (lowerInitSub 3) P30 * rename (lowerInitSub 3) A11) =
        (rename (lowerInitSub 3) P31 * D0 - rename (lowerInitSub 3) P30 * D1) *
          rename (lowerInitSub 3) P30 * X (edgeY5 3 4 (by decide)) * rename (lowerInitSub 3) B' := by
      have hA01_L3 : rename (lowerInitSub 3) A01 = rename (lowerInitSub 3) P31' * rename (lowerInitSub 3) Q01 := by
        rw [hA01_eq, map_mul]
      have hB'_L3 : rename (lowerInitSub 3) (X (w3Sub 3) * B') = X (edgeY5 3 4 (by decide)) * rename (lowerInitSub 3) B' := by
        rw [map_mul, rename_X, (show lowerInitSub 3 (w3Sub 3) = edgeY5 3 4 (by decide) by decide)]
      rw [hA01_L3, hB'_L3] at heq33_raw
      linear_combination heq33_raw
    -- Now split on `(w₁ - w₃) ∣ Py0` vs `¬ (w₁ - w₃) ∣ Py0` (and hence `(w₀₁ - w₀₃) ∣ Py0`!):
    by_cases hw13 : (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ Py0
    · -- ======================== Branch 1: `(w₁ - w₃) ∣ Py0` ========================
      have hL0_P30 : (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ P30 := by
        have h1 : rename map03 (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K) = X (w1Sub 2) - X (w1Sub 3) := by
          rw [map_sub, rename_X, rename_X,
            (by decide : map03 (w1Sub 1) = w1Sub 2), (by decide : map03 (w1Sub 3) = w1Sub 3)]
        rw [← h1]; exact map_dvd (rename map03) hw13
      have hL0_P30' : (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ P30' := by
        have h1 : rename map13 (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K) = X (w1Sub 2) - X (w1Sub 3) := by
          rw [map_sub, rename_X, rename_X,
            (by decide : map13 (w1Sub 1) = w1Sub 2), (by decide : map13 (w1Sub 3) = w1Sub 3)]
        rw [← h1]; exact map_dvd (rename map13) hw13
      have hL0_irr : Irreducible (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) :=
        irreducible_X_sub_X (by decide)
      have hL0_not_P31 : ¬ (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ P31 := by
        intro hdvd
        have h1 : rename map03 (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ rename map03 Py1 := by
          rwa [map_sub, rename_X, rename_X, (by decide : map03 (w1Sub 1) = w1Sub 2),
            (by decide : map03 (w1Sub 3) = w1Sub 3)]
        have hd_y : (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ Py1 :=
          dvd_of_rename_dvd_rename_of_injOn (irreducible_X_sub_X (by decide)).ne_zero (fun a ha b hb h ↦
            map03_injOn a b
              ((Finset.mem_union.mp ha).elim (fun hm ↦ by
                  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h1 <;>
                    (simp [MvPolynomial.vars_X] at h1; subst h1; decide))
                (fun hm ↦ hPy_bit2 a (vars_pderiv_sub _ _ hm)))
              ((Finset.mem_union.mp hb).elim (fun hm ↦ by
                  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h1 <;>
                    (simp [MvPolynomial.vars_X] at h1; subst h1; decide))
                (fun hm ↦ hPy_bit2 b (vars_pderiv_sub _ _ hm))) h) h1
        exact hPy01_cop _ (irreducible_X_sub_X (by decide)) ⟨hw13, hd_y⟩
      have hL0_not_P31' : ¬ (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ P31' := by
        intro hdvd
        have h1 : rename map13 (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ rename map13 Py1 := by
          rwa [map_sub, rename_X, rename_X, (by decide : map13 (w1Sub 1) = w1Sub 2),
            (by decide : map13 (w1Sub 3) = w1Sub 3)]
        have hd_y : (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ Py1 :=
          dvd_of_rename_dvd_rename_of_injOn (irreducible_X_sub_X (by decide)).ne_zero (fun a ha b hb h ↦
            map13_injOn a b
              ((Finset.mem_union.mp ha).elim (fun hm ↦ by
                  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h1 <;>
                    (simp [MvPolynomial.vars_X] at h1; subst h1; decide))
                (fun hm ↦ hPy_bit2 a (vars_pderiv_sub _ _ hm)))
              ((Finset.mem_union.mp hb).elim (fun hm ↦ by
                  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h1 <;>
                    (simp [MvPolynomial.vars_X] at h1; subst h1; decide))
                (fun hm ↦ hPy_bit2 b (vars_pderiv_sub _ _ hm))) h) h1
        exact hPy01_cop _ (irreducible_X_sub_X (by decide)) ⟨hw13, hd_y⟩
      have hQ01_not23 : w1Sub 2 ∉ Q01.vars ∧ w1Sub 3 ∉ Q01.vars := by
        obtain ⟨R, hR⟩ := hL0_P30'
        have hAeq : A00 = (X (w1Sub 2) - X (w1Sub 3)) * (R * Q01) := by rw [hA00_eq2, hR]; ring
        have h2mem : w1Sub 2 ∈ (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K).vars := by
          refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
          have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
          rw [map_sub, pderiv_X_self, pderiv_X_of_ne (by decide), sub_zero] at hpd; exact one_ne_zero hpd
        have h3mem : w1Sub 3 ∈ (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K).vars := by
          refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
          have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
          rw [map_sub, pderiv_X_of_ne (by decide), pderiv_X_self, zero_sub] at hpd
          exact neg_ne_zero.mpr one_ne_zero hpd
        have hRne : R ≠ 0 := fun h0 ↦ hP30'_ne (by rw [hR, h0, mul_zero])
        have hn2 := notMem_vars_right_of_mul_degreeOf_le_one (hAeq ▸ hA00_ne) (hAeq ▸ hA00_deg _) h2mem
        have hn3 := notMem_vars_right_of_mul_degreeOf_le_one (hAeq ▸ hA00_ne) (hAeq ▸ hA00_deg _) h3mem
        exact ⟨fun hm ↦ by
            have := degreeOf_dvd_le (mul_ne_zero hRne hQ01_ne) (dvd_mul_left Q01 R) (w1Sub 2)
            rw [notMem_vars_iff_degreeOf_eq_zero.mp hn2] at this
            exact mem_vars_iff_degreeOf_ne_zero.mp hm (Nat.eq_zero_of_le_zero this),
          fun hm ↦ by
            have := degreeOf_dvd_le (mul_ne_zero hRne hQ01_ne) (dvd_mul_left Q01 R) (w1Sub 3)
            rw [notMem_vars_iff_degreeOf_eq_zero.mp hn3] at this
            exact mem_vars_iff_degreeOf_ne_zero.mp hm (Nat.eq_zero_of_le_zero this)⟩
      let e_w2 := lowerInitSub 3 (w1Sub 2)
      let e_w3 := lowerInitSub 3 (w1Sub 3)
      let subst23 := pairCollapse e_w2 e_w3
      have hsubst23_fix_U1 (F : MvPolynomial (InitialVertex 4) K)
          (hF : ∀ w ∈ F.vars, w.1 1 = true) : rename subst23 F = F := by
        have h1 : rename subst23 F = rename id F := rename_congr_on_vars fun w hw ↦ by
          dsimp only [subst23, pairCollapse, id]
          split_ifs with he
          · subst he
            have h1 := hF e_w3 hw
            have h2 : e_w3.1 1 = false := by decide
            rw [h2] at h1; exact absurd h1 Bool.false_ne_true
          · rfl
        simpa using h1
      have hN0_bit1 : ∀ w ∈ N0.vars, w.1 1 = true := fun w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) N (vars_evalZeroVar_subset _ _ hw))
        exact (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) u (hN_le2 u hu)
      have hN1_bit1 : ∀ w ∈ N1.vars, w.1 1 = true := fun w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) N (vars_pderiv_sub _ _ hw))
        exact (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) u (hN_le2 u hu)
      have hD0_bit1 : ∀ w ∈ D0.vars, w.1 1 = true := fun w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) D (vars_evalZeroVar_subset _ _ hw))
        exact (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) u (hD_le2 u hu)
      have hsub_P30 : rename subst23 (rename (lowerInitSub 3) P30) = 0 := by
        rw [rename_pairCollapse_eq_zero_iff_sub_dvd (by decide : e_w2 ≠ e_w3)]
        simpa [map_sub, rename_X] using map_dvd (rename (lowerInitSub 3)) hL0_P30
      have hsub_P31_ne : rename subst23 (rename (lowerInitSub 3) P31) ≠ 0 := by
        rw [ne_eq, rename_pairCollapse_eq_zero_iff_sub_dvd (by decide : e_w2 ≠ e_w3)]
        intro hdvd; apply hL0_not_P31
        refine dvd_of_rename_dvd_rename_of_injOn hL0_irr.ne_zero (fun a _ b _ h ↦ lowerInitSub_injective 3 h) ?_
        simpa [map_sub, rename_X] using hdvd
      have hsub_P31'_ne : rename subst23 (rename (lowerInitSub 3) P31') ≠ 0 := by
        rw [ne_eq, rename_pairCollapse_eq_zero_iff_sub_dvd (by decide : e_w2 ≠ e_w3)]
        intro hdvd; apply hL0_not_P31'
        refine dvd_of_rename_dvd_rename_of_injOn hL0_irr.ne_zero (fun a _ b _ h ↦ lowerInitSub_injective 3 h) ?_
        simpa [map_sub, rename_X] using hdvd
      have hsub_Q01 : rename subst23 (rename (lowerInitSub 3) Q01) = rename (lowerInitSub 3) Q01 := by
        have h1 : rename subst23 (rename (lowerInitSub 3) Q01) = rename id (rename (lowerInitSub 3) Q01) :=
          rename_congr_on_vars fun w hw ↦ by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) Q01 hw)
            dsimp only [subst23, pairCollapse, id]
            split_ifs with he
            · exact absurd ((lowerInitSub_injective 3 he) ▸ hu) hQ01_not23.2
            · rfl
        simpa using h1
      -- Apply `rename subst23` to `heq33` ⇒ `N0 = 0`!
      have hN0_eq0 : N0 = 0 := by
        have h1 := congrArg (rename subst23) heq33
        simp only [map_mul, map_sub, hsub_P30, zero_mul, sub_zero, mul_zero,
          hsubst23_fix_U1 N0 hN0_bit1, hsub_Q01] at h1
        have hQ01_L3_ne : rename (lowerInitSub 3) Q01 ≠ 0 := fun h0 ↦
          hQ01_ne (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
        have hfac : rename subst23 (rename (lowerInitSub 3) P31) * rename subst23 (rename (lowerInitSub 3) P31) *
            rename subst23 (rename (lowerInitSub 3) P31') * rename (lowerInitSub 3) Q01 * N0 = 0 := by
          linear_combination h1
        exact (mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hsub_P31_ne hsub_P31_ne) hsub_P31'_ne) hQ01_L3_ne)
      -- Explicit Round 3 check: `N1 ≠ 0` and `D0 ≠ 0`!
      have hN1_ne : N1 ≠ 0 := by
        intro h0
        have hNU0 : NU = 0 := by rw [hNU_eq, h0, hN0_eq0, mul_zero, add_zero]
        apply hN_ne
        let S := {v : NonTop4 // v ∈ N.vars}
        obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := N)
          (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
        have hinjS : Injective (fun v : S ↦ upperInitMap 1 v.1) := fun a b hab ↦
          Subtype.ext (upperInitMap_inj_on_le2 1 a.1 b.1 (hN_le2 a.1 a.2) (hN_le2 b.1 b.2) hab)
        dsimp only [NU] at hNU0; rw [← hF', rename_rename] at hNU0
        rw [← hF', rename_injective _ hinjS (hNU0.trans (map_zero _).symm), map_zero]
      have hD0_ne : D0 ≠ 0 := by
        intro h0
        have hNU_div : (X e03 : MvPolynomial (InitialVertex 4) K) ∣ NU := ⟨N1, by rw [hNU_eq, hN0_eq0, add_zero]⟩
        have hDU_div : (X e03 : MvPolynomial (InitialVertex 4) K) ∣ DU := ⟨D1, by rw [hDU_eq, h0, add_zero]⟩
        have hw13_N : (X (w2Sub 1 3 (by decide)) : MvPolynomial NonTop4 K) ∣ N :=
          dvd_of_rename_dvd_rename_of_injOn (X_ne_zero _) (fun a ha b hb h ↦
            upperInitMap_inj_on_le2 1 a b
              ((Finset.mem_union.mp ha).elim (fun hm ↦ by simp [MvPolynomial.vars_X] at hm; subst hm; decide) (hN_le2 a))
              ((Finset.mem_union.mp hb).elim (fun hm ↦ by simp [MvPolynomial.vars_X] at hm; subst hm; decide) (hN_le2 b)) h)
            (by rw [rename_X, he03_U1]; exact hNU_div)
        have hw13_D : (X (w2Sub 1 3 (by decide)) : MvPolynomial NonTop4 K) ∣ D :=
          dvd_of_rename_dvd_rename_of_injOn (X_ne_zero _) (fun a ha b hb h ↦
            upperInitMap_inj_on_le2 1 a b
              ((Finset.mem_union.mp ha).elim (fun hm ↦ by simp [MvPolynomial.vars_X] at hm; subst hm; decide) (hD_le2 a))
              ((Finset.mem_union.mp hb).elim (fun hm ↦ by simp [MvPolynomial.vars_X] at hm; subst hm; decide) (hD_le2 b)) h)
            (by rw [rename_X, he03_U1]; exact hDU_div)
        exact hND_cop _ (irreducible_X_mv _) ⟨hw13_N, hw13_D⟩
      -- Cancel `P30(L_3')`, apply `rename subst23`, cancel `rename subst23 (P31(L_3'))`:
      have heq33_c : -N1 * (rename (lowerInitSub 3) P31 * rename (lowerInitSub 3) P31' * rename (lowerInitSub 3) Q01 -
          rename (lowerInitSub 3) P30 * rename (lowerInitSub 3) A11) =
          (rename (lowerInitSub 3) P31 * D0 - rename (lowerInitSub 3) P30 * D1) *
            X (edgeY5 3 4 (by decide)) * rename (lowerInitSub 3) B' := by
        have hP30_L3_ne : rename (lowerInitSub 3) P30 ≠ 0 := fun h0 ↦
          hP30_ne (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
        refine mul_left_cancel₀ hP30_L3_ne ?_
        rw [hN0_eq0, mul_zero, zero_sub] at heq33; linear_combination heq33
      have hsub_eq : -N1 * rename subst23 (rename (lowerInitSub 3) P31') * rename (lowerInitSub 3) Q01 =
          D0 * X (edgeY5 3 4 (by decide)) * rename subst23 (rename (lowerInitSub 3) B') := by
        have h1 := congrArg (rename subst23) heq33_c
        have hfix_e34 : subst23 (edgeY5 3 4 (by decide)) = edgeY5 3 4 (by decide) := by decide
        simp only [map_mul, map_sub, map_neg, rename_X, hfix_e34, hsub_P30, zero_mul, sub_zero,
          hsubst23_fix_U1 N1 hN1_bit1, hsubst23_fix_U1 D0 hD0_bit1, hsub_Q01] at h1
        refine mul_left_cancel₀ hsub_P31_ne ?_
        linear_combination h1
      -- `Py_sub := rename subst23 (rename (lowerInitSub 3) P_y)` is irreducible, divides RHS, contains `e_w2` AND `edgeY5 2 3`!
      set Py_sub := rename subst23 (rename (lowerInitSub 3) P_y)
      have hPy_not_w2 : w1Sub 2 ∉ P_y.vars := fun hm ↦ by have := hPy_bit2 _ hm; revert this; decide
      have hPy_sub_inj : ∀ w₁ ∈ (rename (lowerInitSub 3) P_y).vars, ∀ w₂ ∈ (rename (lowerInitSub 3) P_y).vars,
          subst23 w₁ = subst23 w₂ → w₁ = w₂ := by
        intro w₁ hw₁ w₂ hw₂ heq
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P_y hw₁)
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P_y hw₂)
        have hne1 : lowerInitSub 3 u₁ ≠ e_w2 := fun h ↦ hPy_not_w2 ((lowerInitSub_injective 3 h) ▸ hu₁)
        have hne2 : lowerInitSub 3 u₂ ≠ e_w2 := fun h ↦ hPy_not_w2 ((lowerInitSub_injective 3 h) ▸ hu₂)
        dsimp only [subst23, pairCollapse] at heq
        split_ifs at heq with h1 h2 h2
        · exact h1.trans h2.symm
        · exact absurd heq.symm hne2
        · exact absurd heq hne1
        · exact heq
      have hPy_sub_irr : Irreducible Py_sub :=
        irreducible_rename_of_injOn hPy_sub_inj
          (irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hPy_irr)
      have hPy_sub_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPy_sub_irr
      have hPy_sub_dvd : Py_sub ∣ (-N1 * rename subst23 (rename (lowerInitSub 3) P31') * rename (lowerInitSub 3) Q01) := by
        rw [hsub_eq]; exact dvd_mul_of_dvd_right (map_dvd (rename subst23) (map_dvd (rename (lowerInitSub 3)) hPy_dvd)) _
      have hw3_Py : w1Sub 3 ∈ P_y.vars := by
        have h3m : w1Sub 3 ∈ Py0.vars := by
          by_contra hnot
          have h3in : w1Sub 3 ∈ (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K).vars := by
            refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
            have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
            rw [map_sub, pderiv_X_of_ne (by decide), pderiv_X_self, zero_sub] at hpd
            exact neg_ne_zero.mpr one_ne_zero hpd
          exact hPy0_ne (eq_zero_of_dvd_of_mem_vars_notMem h3in hnot hw13)
        exact vars_evalZeroVar_subset _ _ h3m
      have he_w2_mem : e_w2 ∈ Py_sub.vars := by
        rw [vars_rename_eq_image_of_injOn hPy_sub_inj,
          vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h)]
        exact Finset.mem_image.mpr ⟨e_w3, Finset.mem_image.mpr ⟨w1Sub 3, hw3_Py, rfl⟩, by simp [subst23, pairCollapse]⟩
      have he_y2_mem : edgeY5 2 3 (by decide) ∈ Py_sub.vars := by
        rw [vars_rename_eq_image_of_injOn hPy_sub_inj,
          vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h)]
        exact Finset.mem_image.mpr ⟨lowerInitSub 3 (w3Sub 2), Finset.mem_image.mpr ⟨w3Sub 2, hPy_y2, rfl⟩, by decide⟩
      rcases hPy_sub_prime.dvd_or_dvd hPy_sub_dvd with h12 | h3
      · rcases hPy_sub_prime.dvd_or_dvd h12 with h1 | h2
        · -- `e_w2 ∉ (-N1).vars` (bit `1 = false` vs `true`):
          have hnot : e_w2 ∉ (-N1).vars := fun hm ↦ by
            have := hN1_bit1 e_w2 (by simpa [MvPolynomial.vars_neg] using hm)
            have h2' : e_w2.1 1 = false := by decide
            rw [h2'] at this; exact Bool.false_ne_true this
          exact neg_ne_zero.mpr hN1_ne (eq_zero_of_dvd_of_mem_vars_notMem he_w2_mem hnot h1)
        · -- `edgeY5 2 3 ∉ (rename subst23 (rename (lowerInitSub 3) P31')).vars` (`P31'` has weight `≤ 2`!):
          have hnot : edgeY5 2 3 (by decide) ∉ (rename subst23 (rename (lowerInitSub 3) P31')).vars := fun hm ↦ by
            obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename subst23 _ hm)
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P31' hw)
            have hwt := (hP31'_bit1 u hu).2
            have hwt_sub : Cube.weight (subst23 (lowerInitSub 3 u)).1 ≤ 2 := by
              dsimp only [subst23, pairCollapse]
              split_ifs
              · decide
              · have := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → Cube.weight (lowerInitSub 3 x).1 ≤ 2 by decide) u hwt
                exact this
            have h3' : Cube.weight (edgeY5 2 3 (by decide)).1 = 3 := by decide
            rw [heq, h3'] at hwt_sub; omega
          exact hsub_P31'_ne (eq_zero_of_dvd_of_mem_vars_notMem he_y2_mem hnot h2)
      · -- `e_w2 ∉ (rename (lowerInitSub 3) Q01).vars`:
        have hnot : e_w2 ∉ (rename (lowerInitSub 3) Q01).vars := fun hm ↦ by
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) Q01 hm)
          exact hQ01_not23.1 ((lowerInitSub_injective 3 heq) ▸ hu)
        exact hQ01_ne (rename_injective _ (lowerInitSub_injective 3)
          ((eq_zero_of_dvd_of_mem_vars_notMem he_w2_mem hnot h3).trans (map_zero _).symm))
    · -- ======================== Branch 2: `(w₁ - w₃) ∤ Py0` and `(w₀₁ - w₀₃) ∣ Py0` ========================
      obtain ⟨R₀, hR₀_irr, hR₀_dvd, hR₀_wLow⟩ := exists_irred_factor_rename_eq_zero hPy0_ne wLowCollapse hPy01_wLow.1
      have hw0103 : (X (w2Sub 0 1 (by decide)) - X (w2Sub 0 3 (by decide)) : MvPolynomial NonTop4 K) ∣ Py0 := by
        rcases hPy0_factor_dichotomy R₀ hR₀_irr hR₀_dvd hR₀_wLow with hA1 | hA2
        · exact absurd (hA1.symm.dvd.trans hR₀_dvd) hw13
        · exact hA2.symm.dvd.trans hR₀_dvd
      let L4 : MvPolynomial NonTop4 K := X (w2Sub 1 2 (by decide)) - X (w2Sub 1 3 (by decide))
      let e12 := lowerInitSub 3 (w2Sub 1 2 (by decide))
      let e13 := lowerInitSub 3 (w2Sub 1 3 (by decide))
      let L : MvPolynomial (InitialVertex 4) K := X e12 - X e13
      have hL_eq : rename (lowerInitSub 3) L4 = L := by
        dsimp only [L4, L, e12, e13]; rw [map_sub, rename_X, rename_X]
      have hL4_irr : Irreducible L4 := irreducible_X_sub_X (by decide)
      have hL_irr : Irreducible L := irreducible_X_sub_X (by decide)
      have hL_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hL_irr
      have hL4_P30 : L4 ∣ P30 := by
        have h1 : rename map03 (X (w2Sub 0 1 (by decide)) - X (w2Sub 0 3 (by decide)) : MvPolynomial NonTop4 K) = L4 := by
          dsimp only [L4]
          rw [map_sub, rename_X, rename_X,
            (by decide : map03 (w2Sub 0 1 (by decide)) = w2Sub 1 2 (by decide)),
            (by decide : map03 (w2Sub 0 3 (by decide)) = w2Sub 1 3 (by decide))]
        rw [← h1]; exact map_dvd (rename map03) hw0103
      obtain ⟨P30t, hP30_fac⟩ := hL4_P30
      have hP30t_wLow_ne : rename wLowCollapse P30t ≠ 0 := by
        intro h0
        have hP30t_ne : P30t ≠ 0 := fun hz ↦ hP30_ne (by rw [hP30_fac, hz, mul_zero])
        obtain ⟨R3, hR3_irr, hR3_dvd, hR3_wLow⟩ := exists_irred_factor_rename_eq_zero hP30t_ne wLowCollapse h0
        -- Pull `R3` back to an irreducible factor `R` of `Py0`:
        have hR3_P30 : R3 ∣ P30 := by rw [hP30_fac]; exact hR3_dvd.trans (dvd_mul_left P30t L4)
        have hR3_sub : ∀ u ∈ R3.vars, ∃ v ∈ Py0.vars, map03 v = u := fun u hu ↦ by
          have hm : u ∈ P30.vars := by by_contra hnot; exact hP30_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hnot hR3_P30)
          exact Finset.mem_image.mp (vars_rename map03 Py0 hm)
        let S := {v : NonTop4 // v ∈ Py0.vars}
        have hinjS : Injective (fun v : S ↦ map03 v.1) := fun a b hab ↦
          Subtype.ext (map03_injOn a.1 b.1 (hPy_bit2 a.1 (vars_evalZeroVar_subset _ _ a.2))
            (hPy_bit2 b.1 (vars_evalZeroVar_subset _ _ b.2)) hab)
        obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset (K := K) hinjS (p := R3)
          (fun u hu ↦ let ⟨v, hv, heq⟩ := hR3_sub u hu; ⟨⟨v, hv⟩, heq⟩)
        let R := rename Subtype.val R'
        have hR_map : rename map03 R = R3 := by rw [rename_rename]; exact hR'
        have hR_irr : Irreducible R := by
          have h1 : Irreducible R' := by
            refine ⟨fun hu ↦ hR3_irr.not_isUnit (by rw [← hR']; exact hu.map _), fun a b hab ↦ ?_⟩
            rcases hR3_irr.isUnit_or_isUnit (by rw [← hR', hab, map_mul]) with ha | hb
            · left; have hC := eq_C_of_isUnit ha
              have hne : (rename (fun v : S ↦ map03 v.1) a).coeff 0 ≠ 0 := fun hc ↦ ha.ne_zero (by rw [hC, hc, map_zero])
              have ha_eq : a = C ((rename (fun v : S ↦ map03 v.1) a).coeff 0) :=
                rename_injective (fun v : S ↦ map03 v.1) hinjS (by rw [rename_C]; exact hC)
              rw [ha_eq]
              exact isUnit_C_of_ne_zero hne
            · right; have hC := eq_C_of_isUnit hb
              have hne : (rename (fun v : S ↦ map03 v.1) b).coeff 0 ≠ 0 := fun hc ↦ hb.ne_zero (by rw [hC, hc, map_zero])
              have hb_eq : b = C ((rename (fun v : S ↦ map03 v.1) b).coeff 0) :=
                rename_injective (fun v : S ↦ map03 v.1) hinjS (by rw [rename_C]; exact hC)
              rw [hb_eq]
              exact isUnit_C_of_ne_zero hne
          exact irreducible_rename_of_injOn (fun a _ b _ h ↦ Subtype.val_injective h) h1
        have hR_sub : R.vars ⊆ Py0.vars := fun u hu ↦ by
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (vars_rename Subtype.val R' hu); exact v.2
        have hR_dvd : R ∣ Py0 := dvd_of_rename_dvd_rename_of_injOn hR_irr.ne_zero (fun a ha b hb h ↦
          map03_injOn a b
            (hPy_bit2 a (vars_evalZeroVar_subset _ _ ((Finset.mem_union.mp ha).elim (fun hm ↦ hR_sub hm) id)))
            (hPy_bit2 b (vars_evalZeroVar_subset _ _ ((Finset.mem_union.mp hb).elim (fun hm ↦ hR_sub hm) id))) h)
          (hR_map.symm ▸ hR3_P30)
        have hR_wLow : rename wLowCollapse R = 0 := by
          calc rename wLowCollapse R
              = rename (wLowCollapse ∘ map03) R :=
                (rename_congr_on_vars fun u hu ↦
                  (map03_spec u (hPy_bit2 u (vars_evalZeroVar_subset _ _ (hR_sub hu)))).2.1).symm
            _ = rename wLowCollapse (rename map03 R) := (rename_rename _ _ _).symm
            _ = 0 := by rw [hR_map, hR3_wLow]
        rcases hPy0_factor_dichotomy R hR_irr hR_dvd hR_wLow with hA1 | hA2
        · exact hw13 (hA1.symm.dvd.trans hR_dvd)
        · -- `R ~ w₀₁ - w₀₃` ⇒ `L4 ~ R3`, so `L4 * L4 ∣ P30`, contradicting multiaffinity of `P30 ∣ A00`!
          have hL4_dvd_R3 : L4 ∣ R3 := by
            have h1 : rename map03 (X (w2Sub 0 1 (by decide)) - X (w2Sub 0 3 (by decide)) : MvPolynomial NonTop4 K) = L4 := by
              dsimp only [L4]
              rw [map_sub, rename_X, rename_X,
                (by decide : map03 (w2Sub 0 1 (by decide)) = w2Sub 1 2 (by decide)),
                (by decide : map03 (w2Sub 0 3 (by decide)) = w2Sub 1 3 (by decide))]
            rw [← h1, ← hR_map]; exact map_dvd (rename map03) hA2.symm.dvd
          have hsq : L4 * L4 ∣ A00 := by
            rw [hA00_eq1, hP30_fac]
            exact (mul_dvd_mul_left L4 (hL4_dvd_R3.trans hR3_dvd)).trans (dvd_mul_right _ Q10)
          exact not_sq_dvd_of_degreeOf_le_one hA00_ne hA00_deg hL4_irr hsq
      have hL4_dvd_Q01 : L4 ∣ Q01 := by
        have hL4_dvd_A00 : L4 ∣ P30' * Q01 := by
          rw [← hA00_eq2, hA00_eq1, hP30_fac]; exact dvd_mul_of_dvd_left (dvd_mul_right L4 P30t) Q10
        have hL4_not_P30' : ¬ L4 ∣ P30' := fun hdvd ↦ by
          have h12mem : w2Sub 1 2 (by decide) ∈ L4.vars := by
            refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
            have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
            dsimp only [L4] at hpd
            rw [map_sub, pderiv_X_self, pderiv_X_of_ne (by decide), sub_zero] at hpd; exact one_ne_zero hpd
          have hnot : w2Sub 1 2 (by decide) ∉ P30'.vars := fun hm ↦ by
            have := (hP30'_bit1 _ hm).1; revert this; decide
          exact hP30'_ne (eq_zero_of_dvd_of_mem_vars_notMem h12mem hnot hdvd)
        exact ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hL4_irr).dvd_or_dvd hL4_dvd_A00).resolve_left hL4_not_P30'
      obtain ⟨Q01t, hQ01_fac⟩ := hL4_dvd_Q01
      -- Cancel `L` from `heq33` to get Equation (3.3'): `M_N * W = M_D * P30t(L_3') * a₃₄ * B'(L_3')`!
      set M_N := rename (lowerInitSub 3) P31 * N0 - rename (lowerInitSub 3) P30 * N1
      set M_D := rename (lowerInitSub 3) P31 * D0 - rename (lowerInitSub 3) P30 * D1
      set W4 := P31 * P31' * Q01t - P30t * A11
      set W := rename (lowerInitSub 3) W4
      have heq33' : M_N * W = M_D * rename (lowerInitSub 3) P30t * X (edgeY5 3 4 (by decide)) * rename (lowerInitSub 3) B' := by
        refine mul_left_cancel₀ hL_irr.ne_zero ?_
        have h1 : L * W = rename (lowerInitSub 3) P31 * rename (lowerInitSub 3) P31' * rename (lowerInitSub 3) Q01 -
            rename (lowerInitSub 3) P30 * rename (lowerInitSub 3) A11 := by
          dsimp only [W, W4]
          rw [← hL_eq, hQ01_fac, hP30_fac]
          simp only [map_sub, map_mul]
          ring
        have h2 : L * rename (lowerInitSub 3) P30t = rename (lowerInitSub 3) P30 := by
          rw [← hL_eq, ← map_mul, hP30_fac]
        linear_combination heq33 + M_N * h1 - M_D * h2 * X (edgeY5 3 4 (by decide)) * rename (lowerInitSub 3) B'
      -- Non-vanishing of `M_N, M_D, W` and non-divisibility by `L`:
      have hMN_ne : M_N ≠ 0 := by
        intro h0
        -- `M_N = 0` ⇒ `q₀ ∣ NU` (since `P31(L_3') * NU = P31(L_3') * (N0 + e03 N1) = q₀ * N1`), impossible as `v0` has bit `1 = false`!
        have hdvd_NU : q₀ ∣ rename (lowerInitSub 3) P31 * NU := ⟨N1, by
          rw [hq₀_lin, hNU_eq]; linear_combination h0⟩
        have hq₀_not_P31 : ¬ q₀ ∣ rename (lowerInitSub 3) P31 := fun hd ↦ by
          rw [hq₀_eq_P₃] at hd
          have hP3_dvd := dvd_of_rename_dvd_rename_of_injOn hP₃_irr.ne_zero
            (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hd
          exact hP31_ne (eq_zero_of_dvd_of_mem_vars_notMem hP3_mem0 hP31_not0 hP3_dvd)
        have hd := (hq₀_prime.dvd_or_dvd hdvd_NU).resolve_left hq₀_not_P31
        have hw_mem : lowerInitSub 0 v0 ∈ q₀.vars := by
          rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h)]
          exact Finset.mem_image_of_mem _ hv0
        have hw_bit : (lowerInitSub 0 v0).1 1 = false :=
          (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 0 x).1 1 = false by decide) v0 hv0_bit
        have hw_not : lowerInitSub 0 v0 ∉ NU.vars := fun hm ↦ by
          obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) N hm)
          have hb1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
          have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) v (hN_le2 v hv)
          rw [h1, hw_bit] at hb1; exact Bool.false_ne_true hb1.symm
        have hNU0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hd
        apply hN_ne
        let S := {v : NonTop4 // v ∈ N.vars}
        obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := N)
          (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
        have hinjS : Injective (fun v : S ↦ upperInitMap 1 v.1) := fun a b hab ↦
          Subtype.ext (upperInitMap_inj_on_le2 1 a.1 b.1 (hN_le2 a.1 a.2) (hN_le2 b.1 b.2) hab)
        dsimp only [NU] at hNU0; rw [← hF', rename_rename] at hNU0
        rw [← hF', rename_injective _ hinjS (hNU0.trans (map_zero _).symm), map_zero]
      have hMD_ne : M_D ≠ 0 := by
        intro h0
        have hdvd_DU : q₀ ∣ rename (lowerInitSub 3) P31 * DU := ⟨D1, by
          rw [hq₀_lin, hDU_eq]; linear_combination h0⟩
        have hq₀_not_P31 : ¬ q₀ ∣ rename (lowerInitSub 3) P31 := fun hd ↦ by
          rw [hq₀_eq_P₃] at hd
          exact hP31_ne (eq_zero_of_dvd_of_mem_vars_notMem hP3_mem0 hP31_not0
            (dvd_of_rename_dvd_rename_of_injOn hP₃_irr.ne_zero (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hd))
        have hd := (hq₀_prime.dvd_or_dvd hdvd_DU).resolve_left hq₀_not_P31
        have hw_mem : lowerInitSub 0 v0 ∈ q₀.vars := by
          rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 0 h)]
          exact Finset.mem_image_of_mem _ hv0
        have hw_bit : (lowerInitSub 0 v0).1 1 = false :=
          (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 0 x).1 1 = false by decide) v0 hv0_bit
        have hw_not : lowerInitSub 0 v0 ∉ DU.vars := fun hm ↦ by
          obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) D hm)
          have hb1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
          have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) v (hD_le2 v hv)
          rw [h1, hw_bit] at hb1; exact Bool.false_ne_true hb1.symm
        have hDU0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hd
        apply hD_ne
        let S := {v : NonTop4 // v ∈ D.vars}
        obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := D)
          (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
        have hinjS : Injective (fun v : S ↦ upperInitMap 1 v.1) := fun a b hab ↦
          Subtype.ext (upperInitMap_inj_on_le2 1 a.1 b.1 (hD_le2 a.1 a.2) (hD_le2 b.1 b.2) hab)
        dsimp only [DU] at hDU0; rw [← hF', rename_rename] at hDU0
        rw [← hF', rename_injective _ hinjS (hDU0.trans (map_zero _).symm), map_zero]
      have hW_wLow_ne : rename wLowInit W ≠ 0 := by
        dsimp only [W, W4]; rw [rename_rename]
        rw [show rename (wLowInit ∘ lowerInitSub 3) W4 = rename wLowCollapse W4 from
          rename_congr_on_vars fun u _ ↦ wLowInit_lowerInitSub 3 u]
        rw [map_sub, map_mul, map_mul, map_mul, hP31_wLow, zero_mul, zero_mul, zero_sub, neg_ne_zero]
        exact mul_ne_zero hP30t_wLow_ne hA11_wLow_ne
      have hL_wLow : rename wLowInit L = 0 := by
        dsimp only [L, e12, e13]
        rw [map_sub, rename_X, rename_X,
          (by decide : wLowInit (lowerInitSub 3 (w2Sub 1 2 (by decide))) =
            wLowInit (lowerInitSub 3 (w2Sub 1 3 (by decide)))), sub_self]
      have hL_not_W : ¬ L ∣ W := fun ⟨H, hH⟩ ↦ hW_wLow_ne (by rw [hH, map_mul, hL_wLow, zero_mul])
      have hL_not_P30t : ¬ L ∣ rename (lowerInitSub 3) P30t := fun ⟨H, hH⟩ ↦ hP30t_wLow_ne (by
        have h1 := congrArg (rename wLowInit) hH
        rw [map_mul, hL_wLow, zero_mul, rename_rename,
          show rename (wLowInit ∘ lowerInitSub 3) P30t = rename wLowCollapse P30t from
            rename_congr_on_vars fun u _ ↦ wLowInit_lowerInitSub 3 u] at h1; exact h1)
      have hL_not_a34 : ¬ L ∣ (X (edgeY5 3 4 (by decide)) : MvPolynomial (InitialVertex 4) K) := by
        intro hdvd
        have h12mem : e12 ∈ L.vars := by
          refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
          have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
          dsimp only [L] at hpd; rw [map_sub, pderiv_X_self, pderiv_X_of_ne (by decide), sub_zero] at hpd
          exact one_ne_zero hpd
        have hnot : e12 ∉ (X (edgeY5 3 4 (by decide)) : MvPolynomial (InitialVertex 4) K).vars := by
          simp [MvPolynomial.vars_X]; decide
        exact X_ne_zero _ (eq_zero_of_dvd_of_mem_vars_notMem h12mem hnot hdvd)
      -- Factor out maximal powers of `L` from `M_N`, `M_D`, `B'(L_3')`!
      have hB'_L3_ne : rename (lowerInitSub 3) B' ≠ 0 := fun h0 ↦
        hB'_ne (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
      obtain ⟨eN, MNt, hMN_fac, hL_not_MNt⟩ := exists_sub_pow_mul_not_dvd (by decide : e12 ≠ e13) hMN_ne
      obtain ⟨eD, MDt, hMD_fac, hL_not_MDt⟩ := exists_sub_pow_mul_not_dvd (by decide : e12 ≠ e13) hMD_ne
      obtain ⟨eB, B't, hB'_fac, hL_not_B't⟩ := exists_sub_pow_mul_not_dvd (by decide : e12 ≠ e13) hB'_L3_ne
      change M_N = L ^ eN * MNt at hMN_fac
      change M_D = L ^ eD * MDt at hMD_fac
      change rename (lowerInitSub 3) B' = L ^ eB * B't at hB'_fac
      have he_eq : eN = eD + eB := by
        have hprod_eq : L ^ eN * (MNt * W) = L ^ (eD + eB) * (MDt * rename (lowerInitSub 3) P30t * X (edgeY5 3 4 (by decide)) * B't) := by
          rw [pow_add]; rw [hMN_fac, hMD_fac, hB'_fac] at heq33'; linear_combination heq33'
        have hL_not_lhs : ¬ L ∣ (MNt * W) := fun hd ↦ (hL_prime.dvd_or_dvd hd).elim hL_not_MNt hL_not_W
        have hL_not_rhs : ¬ L ∣ (MDt * rename (lowerInitSub 3) P30t * X (edgeY5 3 4 (by decide)) * B't) := fun hd ↦
          (hL_prime.dvd_or_dvd hd).elim (fun h123 ↦ (hL_prime.dvd_or_dvd h123).elim
            (fun h12 ↦ (hL_prime.dvd_or_dvd h12).elim hL_not_MDt hL_not_P30t) hL_not_a34) hL_not_B't
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
          rw [hk, pow_add, pow_succ] at hprod_eq
          have hc := mul_left_cancel₀ (pow_ne_zero eN hL_irr.ne_zero) (by linear_combination hprod_eq :
            L ^ eN * (MNt * W) = L ^ eN * (L * (L ^ k * (MDt * rename (lowerInitSub 3) P30t * X (edgeY5 3 4 (by decide)) * B't))))
          exact hL_not_lhs ⟨_, hc⟩
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
          rw [hk, pow_add, pow_succ] at hprod_eq
          have hc := mul_left_cancel₀ (pow_ne_zero (eD + eB) hL_irr.ne_zero) (by linear_combination -hprod_eq :
            L ^ (eD + eB) * (MDt * rename (lowerInitSub 3) P30t * X (edgeY5 3 4 (by decide)) * B't) =
              L ^ (eD + eB) * (L * (L ^ k * (MNt * W))))
          exact hL_not_rhs ⟨_, hc⟩
      have hcancel : MNt * W = MDt * rename (lowerInitSub 3) P30t * X (edgeY5 3 4 (by decide)) * B't := by
        refine mul_left_cancel₀ (pow_ne_zero eN hL_irr.ne_zero) ?_
        rw [hMN_fac, hMD_fac, hB'_fac] at heq33'
        have : L ^ eN = L ^ eD * L ^ eB := by rw [he_eq, pow_add]
        linear_combination heq33' - this * (MDt * rename (lowerInitSub 3) P30t * X (edgeY5 3 4 (by decide)) * B't)
      -- `v_bad := lowerInitSub 3 (w2Sub 0 3) = (1,0,0,0,1)` is ABSENT from `MNt` automatically!
      let v_bad := lowerInitSub 3 (w2Sub 0 3 (by decide))
      have hv_bad_not_MN : v_bad ∉ M_N.vars := fun hm ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
          · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P31 h1a)
            have h0 := (hP31_bit0 u hu).1
            have h1' : (lowerInitSub 3 u).1 0 = false :=
              (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 3 x).1 0 = false by decide) u h0
            have h2' : v_bad.1 0 = true := by decide
            rw [heq, h2'] at h1'; exact Bool.false_ne_true h1'.symm
          · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) N (vars_evalZeroVar_subset _ _ h1b))
            have h1' := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) u (hN_le2 u hu)
            have h2' : v_bad.1 1 = false := by decide
            rw [heq, h2'] at h1'; exact Bool.false_ne_true h1'
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
          · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P30 h2a)
            have h0 := (hP30_bit0 u hu).1
            have h1' : (lowerInitSub 3 u).1 0 = false :=
              (show ∀ x : NonTop4, x.1 0 = false → (lowerInitSub 3 x).1 0 = false by decide) u h0
            have h2' : v_bad.1 0 = true := by decide
            rw [heq, h2'] at h1'; exact Bool.false_ne_true h1'.symm
          · obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) N (vars_pderiv_sub _ _ h2b))
            have h1' := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true by decide) u (hN_le2 u hu)
            have h2' : v_bad.1 1 = false := by decide
            rw [heq, h2'] at h1'; exact Bool.false_ne_true h1'
      have hv_bad_not_Lpow : v_bad ∉ (L ^ eN).vars := by
        suffices ∀ n : ℕ, v_bad ∉ (L ^ n).vars from this eN
        intro n
        induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]; intro hm
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
          · exact ih h1
          · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | ha <;>
              (simp [MvPolynomial.vars_X] at ha; revert ha; decide)
      have hv_bad_not_MNt : v_bad ∉ MNt.vars :=
        notMem_vars_of_mul_notMem_vars (pow_ne_zero eN hL_irr.ne_zero) hv_bad_not_Lpow (hMN_fac ▸ hv_bad_not_MN)
      -- `P_y(L_3') ∣ B't` (since `P_y(L_3')` contains `edgeY5 2 3 ∉ L.vars`):
      have hPy_L3_irr : Irreducible (rename (lowerInitSub 3) P_y) :=
        irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hPy_irr
      have hPy_L3_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPy_L3_irr
      have hPy_dvd_B't : rename (lowerInitSub 3) P_y ∣ B't := by
        have hd : rename (lowerInitSub 3) P_y ∣ L ^ eB * B't := hB'_fac ▸ map_dvd (rename (lowerInitSub 3)) hPy_dvd
        refine (hPy_L3_prime.dvd_or_dvd hd).resolve_left fun hdL ↦ ?_
        have hPy_L := hPy_L3_prime.dvd_of_dvd_pow hdL
        have hm : edgeY5 2 3 (by decide) ∈ (rename (lowerInitSub 3) P_y).vars := by
          rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h)]
          exact Finset.mem_image.mpr ⟨w3Sub 2, hPy_y2, by decide⟩
        have hnot : edgeY5 2 3 (by decide) ∉ L.vars := fun hmem ↦ by
          rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hmem) with ha | ha <;>
            (simp [MvPolynomial.vars_X] at ha; revert ha; decide)
        exact hL_irr.ne_zero (eq_zero_of_dvd_of_mem_vars_notMem hm hnot hPy_L)
      -- Apply `subst123 := pairCollapse e12 e13` to `hcancel`!
      let subst123 := pairCollapse e12 e13
      have hsub_cancel := congrArg (rename subst123) hcancel
      rw [map_mul, map_mul, map_mul, map_mul] at hsub_cancel
      have hPy_not_w12 : w2Sub 1 2 (by decide) ∉ P_y.vars := fun hm ↦ by have := hPy_bit2 _ hm; revert this; decide
      have hPy_sub_inj : ∀ w₁ ∈ (rename (lowerInitSub 3) P_y).vars, ∀ w₂ ∈ (rename (lowerInitSub 3) P_y).vars,
          subst123 w₁ = subst123 w₂ → w₁ = w₂ := by
        intro w₁ hw₁ w₂ hw₂ heq
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P_y hw₁)
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) P_y hw₂)
        have hne1 : lowerInitSub 3 u₁ ≠ e12 := fun h ↦ hPy_not_w12 ((lowerInitSub_injective 3 h) ▸ hu₁)
        have hne2 : lowerInitSub 3 u₂ ≠ e12 := fun h ↦ hPy_not_w12 ((lowerInitSub_injective 3 h) ▸ hu₂)
        dsimp only [subst123, pairCollapse] at heq
        split_ifs at heq with h1 h2 h2
        · exact h1.trans h2.symm
        · exact absurd heq.symm hne2
        · exact absurd heq hne1
        · exact heq
      set Py_sub := rename subst123 (rename (lowerInitSub 3) P_y)
      have hPy_sub_irr : Irreducible Py_sub := irreducible_rename_of_injOn hPy_sub_inj hPy_L3_irr
      have hPy_sub_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPy_sub_irr
      have hPy_sub_dvd_prod : Py_sub ∣ rename subst123 MNt * rename subst123 W := by
        rw [hsub_cancel]; exact dvd_mul_of_dvd_right (map_dvd (rename subst123) hPy_dvd_B't) _
      have hv_bad_mem : v_bad ∈ Py_sub.vars := by
        have hw03_Py : w2Sub 0 3 (by decide) ∈ P_y.vars := by
          have hm0 : w2Sub 0 3 (by decide) ∈ Py0.vars := by
            by_contra hnot
            have h03in : w2Sub 0 3 (by decide) ∈ (X (w2Sub 0 1 (by decide)) - X (w2Sub 0 3 (by decide)) : MvPolynomial NonTop4 K).vars := by
              refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
              have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
              rw [map_sub, pderiv_X_of_ne (by decide), pderiv_X_self, zero_sub] at hpd
              exact neg_ne_zero.mpr one_ne_zero hpd
            exact hPy0_ne (eq_zero_of_dvd_of_mem_vars_notMem h03in hnot hw0103)
          exact vars_evalZeroVar_subset _ _ hm0
        rw [vars_rename_eq_image_of_injOn hPy_sub_inj,
          vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h)]
        exact Finset.mem_image.mpr ⟨v_bad, Finset.mem_image.mpr ⟨w2Sub 0 3 (by decide), hw03_Py, rfl⟩, by decide⟩
      have hv_bad_not_sub : v_bad ∉ (rename subst123 MNt).vars := fun hm ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename subst123 MNt hm)
        dsimp only [subst123, pairCollapse] at heq
        split_ifs at heq with hw13
        · revert heq; decide
        · exact hv_bad_not_MNt (heq ▸ hw)
      have hsub_MNt_ne : rename subst123 MNt ≠ 0 := by
        rw [ne_eq, rename_pairCollapse_eq_zero_iff_sub_dvd (by decide : e12 ≠ e13)]; exact hL_not_MNt
      have hPy_sub_not_MNt : ¬ Py_sub ∣ rename subst123 MNt := fun hd ↦
        hsub_MNt_ne (eq_zero_of_dvd_of_mem_vars_notMem hv_bad_mem hv_bad_not_sub hd)
      have hPy_sub_dvd_W : Py_sub ∣ rename subst123 W :=
        (hPy_sub_prime.dvd_or_dvd hPy_sub_dvd_prod).resolve_left hPy_sub_not_MNt
      -- Apply `rename wLowInit` to `Py_sub ∣ rename subst123 W`:
      obtain ⟨H, hH⟩ := hPy_sub_dvd_W
      have hwLow_subst : ∀ w : InitialVertex 4, wLowInit (subst123 w) = wLowInit w := by decide
      have hPy_sub_wLow : rename wLowInit Py_sub = 0 := by
        dsimp only [Py_sub]; rw [rename_rename, rename_rename]
        have hc : (wLowInit ∘ subst123) ∘ lowerInitSub 3 = wLowCollapse := funext fun u ↦ by
          dsimp only [Function.comp_apply]; rw [hwLow_subst, wLowInit_lowerInitSub]
        rw [hc]; exact hPy_wLow
      have hW_sub_wLow : rename wLowInit (rename subst123 W) = rename wLowInit W := by
        rw [rename_rename]; exact rename_congr_on_vars fun w _ ↦ hwLow_subst w
      apply hW_wLow_ne
      rw [← hW_sub_wLow, hH, map_mul, hPy_sub_wLow, zero_mul]

/-! ## Section 2. Step 3.2B (`B = y₀ y₁ y₃ · B'`, `y₂ ∤ B'`, no `W_low`-vanishing factor has `y₂`) -/

/-- `S₁^{(0)}` collapse using representative `w1Sub 2` for weight 1 (fixes `U_2'`'s base `w₂ = (0,0,1,0,0)`). -/
private def s1Collapse4Rep2 (u : NonTop4) : NonTop4 :=
  if u = w1Sub 1 ∨ u = w1Sub 3 then w1Sub 2
  else if u = w2Sub 1 3 (by decide) ∨ u = w2Sub 2 3 (by decide) then w2Sub 1 2 (by decide)
  else u

private theorem s1Collapse4Rep2_comp : ∀ u : NonTop4,
    s1Collapse4 (s1Collapse4Rep2 u) = s1Collapse4 u := by
  decide

private theorem wLowCollapse_s1Collapse4Rep2 : ∀ u : NonTop4,
    wLowCollapse (s1Collapse4Rep2 u) = wLowCollapse u := by
  decide

/-- Specialization map on `InitialVertex 4` mapping `L_3'` into `S₁^{(0)}` while acting on
`U_j'^{\le 2}` (`j = 1` or `j = 2`) ONLY by collapsing `w1Sub 3 ↦ w1Sub 1`. -/
private def s1L3Map (j : Fin 5) (w : InitialVertex 4) : InitialVertex 4 :=
  if h : w.1 3 = false then
    let u : NonTop4 := ⟨delCoord 3 w.1, by
      intro heq
      have hwt : Cube.weight (delCoord 3 w.1) ≤ Cube.weight w.1 :=
        (show ∀ v : InitialVertex 4, Cube.weight (delCoord 3 v.1) ≤ Cube.weight v.1 by decide) w
      have h4 : Cube.weight top4V = 4 := by decide
      have := w.2; rw [heq, h4] at hwt; omega⟩
    lowerInitSub 3 (if j = 1 then s1Collapse4 u else s1Collapse4Rep2 u)
  else w

private theorem s1L3Map_lowerInitSub : ∀ (j : Fin 5) (u : NonTop4),
    s1L3Map j (lowerInitSub 3 u) = lowerInitSub 3 (if j = 1 then s1Collapse4 u else s1Collapse4Rep2 u) := by
  decide

private theorem s1L3Map_upperInitMap : ∀ (j : Fin 5), (j = 1 ∨ j = 2) → ∀ (u : NonTop4),
    Cube.weight u.1 ≤ 2 →
    s1L3Map j (upperInitMap j u) = upperInitMap j (pairCollapse (w1Sub 1) (w1Sub 3) u) := by
  decide

private theorem s1L3Map_fix_bit0_true : ∀ (j : Fin 5) (w : InitialVertex 4),
    w.1 0 = true → s1L3Map j w = w := by
  decide

set_option maxHeartbeats 1000000 in
theorem false_of_y1_dvd_no_y2_wLow_factor [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) {Bhat B' : MvPolynomial NonTop4 K}
    (hBeq : topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat)
    (hBhat_ne : Bhat ≠ 0) (hnot0 : w3Sub 0 ∉ Bhat.vars) (hnot3 : w3Sub 3 ∉ Bhat.vars)
    (hBhat_s1 : rename s1Collapse4 Bhat = 0) (hBhat_s1c3 : rename s1c3 Bhat = 0)
    (hBhat_eq : Bhat = X (w3Sub 1) * B')
    (hB'_ne : B' ≠ 0)
    (hB'_vars : ∀ u ∈ B'.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2)
    (hB'0_ne : evalZeroVar (w3Sub 2) B' ≠ 0)
    (hno_y2 : ∀ R : MvPolynomial NonTop4 K, Irreducible R → R ∣ B' →
      rename wLowCollapse R = 0 → w3Sub 2 ∉ R.vars) :
    False := by
  classical
  have hMA := h.cand.multiAffine
  have hA_ne : topASub Q ≠ 0 := fun h0 ↦ h.wLowA_ne (by rw [h0, map_zero])
  have hB_ne : topBSub Q ≠ 0 := (coprime_topABSub_of_topB0 h).2.1
  have hB'_deg : ∀ u : NonTop4, B'.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le hB_ne ⟨X (w3Sub 0) * X (w3Sub 3) * X (w3Sub 1), by rw [hBeq, hBhat_eq]; ring⟩ u).trans
      (degreeOf_topBSub_le_one hMA u)
  have hXne {c : NonTop4 → NonTop4} (u : NonTop4) : rename c (X u : MvPolynomial NonTop4 K) ≠ 0 := by
    rw [rename_X]; exact X_ne_zero _
  have hB'_s1 : rename s1Collapse4 B' = 0 := by
    rw [hBhat_eq, map_mul] at hBhat_s1
    exact (mul_eq_zero.mp hBhat_s1).resolve_left (hXne _)
  have hB'_s1c3 : rename s1c3 B' = 0 := by
    rw [hBhat_eq, map_mul] at hBhat_s1c3
    exact (mul_eq_zero.mp hBhat_s1c3).resolve_left (hXne _)
  have hB'_le2_fac : ∀ R : MvPolynomial NonTop4 K, Irreducible R → R ∣ B' →
      rename wLowCollapse R = 0 → ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 := fun R h1 h2 h3 u hu ↦ by
    have hmemB' : u ∈ B'.vars := by by_contra hn; exact hB'_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hn h2)
    exact (hB'_vars u hmemB').resolve_right fun he ↦ hno_y2 R h1 h2 h3 (he ▸ hu)
  obtain ⟨P, hP_irr, hP_dvd, hP_le2, hP_wLow, hP_max, hP_choice⟩ :=
    exists_max_weight_le2_wLow_factor hB'_ne hB'_s1 hB'_s1c3 hB'_le2_fac
  set q₀ := rename (upperInitMap 0) P
  have hq₀_irr : Irreducible q₀ := irreducible_rename_upperInitMap hP_irr hP_le2
  have hq₀_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
  have hP_deg : ∀ u : NonTop4, P.degreeOf u ≤ 1 := fun u ↦ (degreeOf_dvd_le hB'_ne hP_dvd u).trans (hB'_deg u)
  have hP_not_B'L (m : Fin 5) : ¬ q₀ ∣ rename (lowerInitSub m) B' :=
    not_dvd_lower_of_max_weight hB'_ne hP_irr hP_le2 hP_wLow
      (fun R h1 h2 h3 ↦ ⟨hB'_le2_fac R h1 h2 h3, hP_max R h1 h2 h3⟩) m
  have hP_not_BL (m : Fin 5) : ¬ q₀ ∣ rename (lowerInitSub m) Bhat := by
    rw [hBhat_eq, map_mul, rename_X]
    intro hdvd
    exact (hq₀_prime.dvd_or_dvd hdvd).elim
      (not_dvd_X_of_wLow_zero hP_irr hP_wLow
        (fun a ha b hb heq ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) heq) _)
      (hP_not_B'L m)
  have hq₀_wLow : rename wLowInit q₀ = 0 := by
    have h1 : rename (wLowInit ∘ upperInitMap 0) P = rename (shiftFin4 ∘ wLowCollapse) P :=
      rename_congr_on_vars fun u hu ↦
        (show ∀ v : NonTop4, Cube.weight v.1 ≤ 2 →
          wLowInit (upperInitMap 0 v) = shiftFin4 (wLowCollapse v) by decide) u (hP_le2 u hu)
    rw [rename_rename, h1, ← rename_rename, hP_wLow, map_zero]
  have hq₀_not_Am (m : Fin 5) : ¬ q₀ ∣ lowerA4 (polyFn Q) m := by
    rw [lowerA4_eq_rename_topASub hMA]
    rintro ⟨H, hH⟩; apply h.wLowA_ne
    have h1 := congrArg (rename wLowInit) hH
    rw [map_mul, hq₀_wLow, zero_mul, rename_rename,
      show rename (wLowInit ∘ lowerInitSub m) (topASub Q) = rename wLowCollapse (topASub Q) from
        rename_congr_on_vars fun u _ ↦ wLowInit_lowerInitSub m u] at h1
    exact h1
  have hq₀_not_Bm (m : Fin 5) : ¬ q₀ ∣ lowerB4 (polyFn Q) m := by
    rw [lowerB4_eq_rename_topBSub hMA, hBeq, map_mul, map_mul, rename_X, rename_X]
    intro hdvd
    have hnotX (w : InitialVertex 4) : ¬ q₀ ∣ (X w : MvPolynomial (InitialVertex 4) K) :=
      not_dvd_X_of_wLow_zero hP_irr hP_wLow
        (fun a ha b hb heq ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) heq) w
    rcases hq₀_prime.dvd_or_dvd hdvd with h12 | h3
    · exact (hq₀_prime.dvd_or_dvd h12).elim (hnotX _) (hnotX _)
    · exact hP_not_BL m h3
  -- Define admissibility for `j ∈ {1, 2}`: `∃ u ∈ P.vars, (upperInitMap 0 u).1 j = false`!
  let admissible (j : Fin 5) : Prop := (j = 1 ∨ j = 2) ∧ ∃ u ∈ P.vars, (upperInitMap 0 u).1 j = false
  have hq₀_not_Uj {j : Fin 5} (hadm : admissible j) {F : MvPolynomial NonTop4 K} (hF : F ≠ 0)
      (hF_le2 : ∀ u ∈ F.vars, Cube.weight u.1 ≤ 2) :
      ¬ q₀ ∣ rename (upperInitMap j) F := by
    intro hdvd
    obtain ⟨_, u, hu, hubit⟩ := hadm
    have hw_mem : upperInitMap 0 u ∈ q₀.vars := by
      rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) h)]
      exact Finset.mem_image_of_mem _ hu
    have hw_not : upperInitMap 0 u ∉ (rename (upperInitMap j) F).vars := fun hm ↦ by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap j) F hm)
      have hbj := congrArg (fun x : InitialVertex 4 ↦ x.1 j) heq
      have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
        j v (hF_le2 v hv)
      rw [h1, hubit] at hbj; exact Bool.false_ne_true hbj.symm
    have h0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd
    apply hF
    let S := {v : NonTop4 // v ∈ F.vars}
    obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := F)
      (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
    have hinjS : Injective (fun v : S ↦ upperInitMap j v.1) := fun a b hab ↦
      Subtype.ext (upperInitMap_inj_on_le2 j a.1 b.1 (hF_le2 a.1 a.2) (hF_le2 b.1 b.2) hab)
    rw [← hF', rename_rename] at h0
    rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
  -- At least one of `j = 1, 2` is admissible:
  have hex_adm : admissible 1 ∨ admissible 2 := by
    by_contra hnone; dsimp only [admissible] at hnone; push Not at hnone
    have hall : ∀ u ∈ P.vars, u = w2Sub 0 1 (by decide) := fun u hu ↦ by
      have h1 : (upperInitMap 0 u).1 1 = true := Bool.eq_true_of_not_eq_false (hnone.1 (Or.inl rfl) u hu)
      have h2 : (upperInitMap 0 u).1 2 = true := Bool.eq_true_of_not_eq_false (hnone.2 (Or.inr rfl) u hu)
      exact (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 0 x).1 1 = true →
        (upperInitMap 0 x).1 2 = true → x = w2Sub 0 1 (by decide) by decide) u (hP_le2 u hu) h1 h2
    let S := {u : NonTop4 // u ∈ P.vars}
    obtain ⟨P', hP'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := P)
      (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (fun u : S ↦ wLowCollapse u.1) := fun a b _ ↦
      Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)
    rw [← hP', rename_rename] at hP_wLow
    exact hP_irr.ne_zero (by rw [← hP', rename_injective _ hinjS (hP_wLow.trans (map_zero _).symm), map_zero])
  -- Prove there exists an admissible `j ∈ {1, 2}` with `¬ q₀ ∣ clearedUpperEval Q j B'`:
  have hex_good_j : ∃ j : Fin 5, (j = 1 ∨ j = 2) ∧ ¬ q₀ ∣ clearedUpperEval Q j B' := by
    by_contra hall_bad; push Not at hall_bad
    have hbad (j : Fin 5) (hadm : admissible j) :
        q₀ ∣ (lowerA4 (polyFn Q) 3 * rename (upperInitMap j) (evalZeroVar (w3Sub 2) B') -
          lowerB4 (polyFn Q) 3 * rename (upperInitMap j) (pderiv (w3Sub 2) B')) := by
      have hd := hall_bad j hadm.1
      rw [clearedUpperEval_y2_linear hMA hA_ne (Or.inr hadm.1) hB'_deg hB'_vars] at hd
      refine (hq₀_prime.dvd_or_dvd hd).resolve_left fun hprod ↦ ?_
      obtain ⟨m, _, hqm⟩ := (hq₀_prime.dvd_finsetProd_iff _).mp hprod
      exact hq₀_not_Am m hqm
    have hB'0_le2 : ∀ u ∈ (evalZeroVar (w3Sub 2) B').vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
      (hB'_vars u (vars_evalZeroVar_subset _ _ hu)).resolve_right
        (fun he ↦ notMem_vars_evalZeroVar (w3Sub 2) B' (he ▸ hu))
    have hB'1_le2 : ∀ u ∈ (pderiv (w3Sub 2) B').vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
      (hB'_vars u (vars_pderiv_sub _ _ hu)).resolve_right
        (fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hB'_deg (w3Sub 2)) (he ▸ hu))
    obtain ⟨j₁, hadm₁⟩ : ∃ j : Fin 5, admissible j :=
      hex_adm.elim (fun h1 ↦ ⟨1, h1⟩) (fun h2 ↦ ⟨2, h2⟩)
    -- Case 1: some `u ∈ P.vars` has `u.1 2 = true` (`q₀ ⊈ L_3'`): kill via `b₅ = (0,0,0,0,0)`!
    by_cases hnot_L3 : ∃ u ∈ P.vars, u.1 2 = true
    · obtain ⟨u₃, hu₃, hu₃_bit⟩ := hnot_L3
      have hbad₁ := hbad j₁ hadm₁
      let b5 := lowerInitSub 3 bSub
      have hb5_not_q₀ : b5 ∉ q₀.vars := fun hm ↦ by
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 0) P hm)
        have h0 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
        have h1 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 0 x).1 0 = true by decide) u (hP_le2 u hu)
        have h2 : b5.1 0 = false := by decide
        rw [h1, h2] at h0; exact Bool.false_ne_true h0.symm
      have hb5_not_Uj (F : MvPolynomial NonTop4 K) (hF : ∀ u ∈ F.vars, Cube.weight u.1 ≤ 2) :
          b5 ∉ (rename (upperInitMap j₁) F).vars := fun hm ↦ by
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap j₁) F hm)
        have hbj := congrArg (fun x : InitialVertex 4 ↦ x.1 j₁) heq
        have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
          j₁ u (hF u hu)
        have h2 : b5.1 j₁ = false := by rcases hadm₁.1 with hj | hj <;> (rw [hj]; decide)
        rw [h1, h2] at hbj; exact Bool.false_ne_true hbj.symm
      -- `q₀` divides BOTH `pderiv b5` and `evalZeroVar b5` of `lowerA4 3 * B'₀(U_{j₁}') - lowerB4 3 * B'₁(U_{j₁}')`,
      -- hence divides `B'₀(U_{j₁}') * W_b(L_3')`!
      have hpd_dvd : q₀ ∣ (pderiv b5 (lowerA4 (polyFn Q) 3) * rename (upperInitMap j₁) (evalZeroVar (w3Sub 2) B') -
          pderiv b5 (lowerB4 (polyFn Q) 3) * rename (upperInitMap j₁) (pderiv (w3Sub 2) B')) := by
        obtain ⟨H, hH⟩ := hbad₁
        have h1 := congrArg (pderiv b5) hH
        rw [pderiv_mul', MvPolynomial.pderiv_eq_zero_of_notMem_vars hb5_not_q₀, mul_zero, add_zero,
          map_sub, pderiv_mul', pderiv_mul',
          MvPolynomial.pderiv_eq_zero_of_notMem_vars (hb5_not_Uj _ hB'0_le2),
          MvPolynomial.pderiv_eq_zero_of_notMem_vars (hb5_not_Uj _ hB'1_le2),
          mul_zero, mul_zero, zero_add, zero_add] at h1
        exact ⟨pderiv b5 H, by linear_combination h1⟩
      have hwron_dvd : q₀ ∣ rename (upperInitMap j₁) (evalZeroVar (w3Sub 2) B') *
          rename (lowerInitSub 3) (wronskianSub Q bSub) := by
        have hpd_ren (F : MvPolynomial NonTop4 K) :
            pderiv b5 (rename (lowerInitSub 3) F) = rename (lowerInitSub 3) (pderiv bSub F) :=
          pderiv_rename_of_unique_preimage' (lowerInitSub 3) bSub (fun u ↦ (lowerInitSub_injective 3).eq_iff) F
        have hid : rename (upperInitMap j₁) (evalZeroVar (w3Sub 2) B') *
              rename (lowerInitSub 3) (wronskianSub Q bSub) =
            lowerB4 (polyFn Q) 3 *
              (pderiv b5 (lowerA4 (polyFn Q) 3) * rename (upperInitMap j₁) (evalZeroVar (w3Sub 2) B') -
                pderiv b5 (lowerB4 (polyFn Q) 3) * rename (upperInitMap j₁) (pderiv (w3Sub 2) B')) -
            pderiv b5 (lowerB4 (polyFn Q) 3) *
              (lowerA4 (polyFn Q) 3 * rename (upperInitMap j₁) (evalZeroVar (w3Sub 2) B') -
                lowerB4 (polyFn Q) 3 * rename (upperInitMap j₁) (pderiv (w3Sub 2) B')) := by
          rw [wronskianSub, map_sub, map_mul, map_mul,
            lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, hpd_ren, hpd_ren]; ring
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right hpd_dvd _) (dvd_mul_of_dvd_right hbad₁ _)
      have hd_W := (hq₀_prime.dvd_or_dvd hwron_dvd).resolve_left (hq₀_not_Uj hadm₁ hB'0_ne hB'0_le2)
      have hw_mem : upperInitMap 0 u₃ ∈ q₀.vars := by
        rw [vars_rename_eq_image_of_injOn (fun a ha b hb h ↦ upperInitMap_inj_on_le2 0 a b (hP_le2 a ha) (hP_le2 b hb) h)]
        exact Finset.mem_image_of_mem _ hu₃
      have hw_not : upperInitMap 0 u₃ ∉ (rename (lowerInitSub 3) (wronskianSub Q bSub)).vars := fun hm ↦ by
        obtain ⟨v, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) _ hm)
        have h3 := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq
        have h1 : (lowerInitSub 3 v).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2 := (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → x.1 2 = true → (upperInitMap 0 x).1 3 = true by decide)
          u₃ (hP_le2 u₃ hu₃) hu₃_bit
        rw [h1, h2] at h3; exact Bool.false_ne_true h3
      exact wronskianSub_ne_zero_of_topB0 h bSub (rename_injective _ (lowerInitSub_injective 3)
        ((eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hd_W).trans (map_zero _).symm))
    · -- Case 2: `∀ u ∈ P.vars, u.1 2 = false`, so `q₀ = rename (lowerInitSub 3) P₃`!
      push Not at hnot_L3
      have hP_bit2 : ∀ u ∈ P.vars, u.1 2 = false := fun u hu ↦ Bool.eq_false_iff.mpr (hnot_L3 u hu)
      set P₃ := rename (pullMap 3) P
      have hq₀_eq_P₃ : q₀ = rename (lowerInitSub 3) P₃ := by
        dsimp only [q₀, P₃]; rw [rename_rename]
        exact rename_congr_on_vars fun u hu ↦ ((pullMap_spec 3 (by decide) u (hP_le2 u hu) (hP_bit2 u hu)).1).symm
      have hB'1_ne : pderiv (w3Sub 2) B' ≠ 0 := by
        intro h0
        have hbad₁ := hbad j₁ hadm₁
        rw [h0, map_zero, mul_zero, sub_zero] at hbad₁
        exact (hq₀_prime.dvd_or_dvd hbad₁).elim (hq₀_not_Am 3) (hq₀_not_Uj hadm₁ hB'0_ne hB'0_le2)
      -- Coprime factorization `B'₀ = G * b0`, `B'₁ = G * b1`, `B' = G * F` (`F := b0 + y₂ b1` irreducible):
      obtain ⟨G, b0, b1, hb0_eq, hb1_eq, hb1_ne, hcop_b⟩ :=
        exists_coprime_factorization (evalZeroVar (w3Sub 2) B') (pderiv (w3Sub 2) B') hB'1_ne
      have hG_ne : G ≠ 0 := fun h0 ↦ hB'1_ne (by rw [hb1_eq, h0, zero_mul])
      have hb0_ne : b0 ≠ 0 := fun h0 ↦ hB'0_ne (by rw [hb0_eq, h0, mul_zero])
      have hG_le2 : ∀ u ∈ G.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        by_contra hgt
        exact hB'1_ne (eq_zero_of_dvd_of_mem_vars_notMem hu (fun hm ↦ hgt (hB'1_le2 u hm)) ⟨b1, hb1_eq⟩)
      have hb0_le2 : ∀ u ∈ b0.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        by_contra hgt
        exact hB'0_ne (eq_zero_of_dvd_of_mem_vars_notMem hu (fun hm ↦ hgt (hB'0_le2 u hm)) ⟨G, by rw [hb0_eq, mul_comm]⟩)
      have hb1_le2 : ∀ u ∈ b1.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        by_contra hgt
        exact hB'1_ne (eq_zero_of_dvd_of_mem_vars_notMem hu (fun hm ↦ hgt (hB'1_le2 u hm)) ⟨G, by rw [hb1_eq, mul_comm]⟩)
      let F := b0 + X (w3Sub 2) * b1
      have hB'_fac : B' = G * F := by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB'_deg (w3Sub 2))
        dsimp only [F]; rw [hb0_eq, hb1_eq] at h1; linear_combination h1
      have hF_irr : Irreducible F := by
        have hF_deg2 : F.degreeOf (w3Sub 2) = 1 := by
          have hle : F.degreeOf (w3Sub 2) ≤ 1 :=
            (degreeOf_dvd_le hB'_ne ⟨G, by rw [hB'_fac, mul_comm]⟩ (w3Sub 2)).trans (hB'_deg (w3Sub 2))
          have hmem : w3Sub 2 ∈ F.vars := by
            refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ hb1_ne ?_
            have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
            have hnb0 : w3Sub 2 ∉ b0.vars := fun hm ↦ by have := hb0_le2 _ hm; revert this; decide
            have hnb1 : w3Sub 2 ∉ b1.vars := fun hm ↦ by have := hb1_le2 _ hm; revert this; decide
            dsimp only [F] at hpd
            rw [map_add, pderiv_mul', pderiv_X_self, mul_one, MvPolynomial.pderiv_eq_zero_of_notMem_vars hnb0,
              MvPolynomial.pderiv_eq_zero_of_notMem_vars hnb1, mul_zero, zero_add, zero_add] at hpd
            exact hpd
          exact le_antisymm hle (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hmem))
        have hF_ne : F ≠ 0 := fun h0 ↦ hB'_ne (by rw [hB'_fac, h0, mul_zero])
        refine ⟨fun hu ↦ by have hC := eq_C_of_isUnit hu; rw [hC, degreeOf_C] at hF_deg2; exact zero_ne_one hF_deg2, fun a b hab ↦ ?_⟩
        have hF_deg : ∀ u : NonTop4, F.degreeOf u ≤ 1 := fun u ↦
          (degreeOf_dvd_le hB'_ne ⟨G, by rw [hB'_fac, mul_comm]⟩ u).trans (hB'_deg u)
        -- One of `a, b` does not contain `w3Sub 2`:
        have hcase : w3Sub 2 ∉ a.vars ∨ w3Sub 2 ∉ b.vars := by
          by_contra hboth; push Not at hboth
          exact notMem_vars_right_of_mul_degreeOf_le_one (hab ▸ hF_ne) (hab ▸ le_of_eq hF_deg2) hboth.1 hboth.2
        have hunit_of_not2 (c d : MvPolynomial NonTop4 K) (hcd : F = c * d) (hnc : w3Sub 2 ∉ c.vars) : IsUnit c := by
          have hc0 : c ∣ b0 := by
            have h1 := congrArg (evalZeroVar (w3Sub 2)) hcd
            have hnb0 : w3Sub 2 ∉ b0.vars := fun hm ↦ by have := hb0_le2 _ hm; revert this; decide
            dsimp only [F] at h1
            rw [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self, zero_mul, add_zero,
              evalZeroVar_eq_self_of_notMem_vars hnb0, evalZeroVar_mul, evalZeroVar_eq_self_of_notMem_vars hnc] at h1
            exact ⟨_, h1⟩
          have hc1 : c ∣ b1 := by
            have h1 := congrArg (pderiv (w3Sub 2)) hcd
            have hnb0 : w3Sub 2 ∉ b0.vars := fun hm ↦ by have := hb0_le2 _ hm; revert this; decide
            have hnb1 : w3Sub 2 ∉ b1.vars := fun hm ↦ by have := hb1_le2 _ hm; revert this; decide
            dsimp only [F] at h1
            rw [map_add, pderiv_mul', pderiv_X_self, mul_one, MvPolynomial.pderiv_eq_zero_of_notMem_vars hnb0,
              MvPolynomial.pderiv_eq_zero_of_notMem_vars hnb1, mul_zero, zero_add, zero_add,
              pderiv_mul', MvPolynomial.pderiv_eq_zero_of_notMem_vars hnc, mul_zero, add_zero] at h1
            exact ⟨_, h1⟩
          by_contra hnu
          have hcne : c ≠ 0 := fun h0 ↦ hF_ne (by rw [hcd, h0, zero_mul])
          obtain ⟨R, hR_irr, hR_c⟩ := WfDvdMonoid.exists_irreducible_factor hnu hcne
          exact hcop_b R hR_irr ⟨hR_c.trans hc0, hR_c.trans hc1⟩
        rcases hcase with hna | hnb
        · exact Or.inl (hunit_of_not2 a b hab hna)
        · exact Or.inr (hunit_of_not2 b a (by rw [hab, mul_comm]) hnb)
      have hF_y2 : w3Sub 2 ∈ F.vars := by
        refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ hb1_ne ?_
        have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
        have hnb0 : w3Sub 2 ∉ b0.vars := fun hm ↦ by have := hb0_le2 _ hm; revert this; decide
        have hnb1 : w3Sub 2 ∉ b1.vars := fun hm ↦ by have := hb1_le2 _ hm; revert this; decide
        dsimp only [F] at hpd
        rw [map_add, pderiv_mul', pderiv_X_self, mul_one, MvPolynomial.pderiv_eq_zero_of_notMem_vars hnb0,
          MvPolynomial.pderiv_eq_zero_of_notMem_vars hnb1, mul_zero, zero_add, zero_add] at hpd
        exact hpd
      have hF_wLow_ne : rename wLowCollapse F ≠ 0 := fun h0 ↦
        hno_y2 F hF_irr ⟨G, by rw [hB'_fac, mul_comm]⟩ h0 hF_y2
      have hbad_b (j : Fin 5) (hadm : admissible j) :
          q₀ ∣ (lowerA4 (polyFn Q) 3 * rename (upperInitMap j) b0 -
            lowerB4 (polyFn Q) 3 * rename (upperInitMap j) b1) := by
        have h1 := hbad j hadm
        have hfac : lowerA4 (polyFn Q) 3 * rename (upperInitMap j) (evalZeroVar (w3Sub 2) B') -
            lowerB4 (polyFn Q) 3 * rename (upperInitMap j) (pderiv (w3Sub 2) B') =
            rename (upperInitMap j) G *
              (lowerA4 (polyFn Q) 3 * rename (upperInitMap j) b0 -
                lowerB4 (polyFn Q) 3 * rename (upperInitMap j) b1) := by
          rw [hb0_eq, hb1_eq, map_mul, map_mul]; ring
        rw [hfac] at h1
        exact (hq₀_prime.dvd_or_dvd h1).resolve_left (hq₀_not_Uj hadm hG_ne hG_le2)
      -- Apply `rename (s1L3Map j₁)` to `hbad_b j₁ hadm₁` ⇒ `(w₁ - w₃) ∣ b0`!
      have hw13_dvd_b0 : (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K) ∣ b0 := by
        have h1 := map_dvd (rename (s1L3Map j₁)) (hbad_b j₁ hadm₁)
        have hfix_q₀ : rename (s1L3Map j₁) q₀ = q₀ := by
          have hq : rename (s1L3Map j₁) q₀ = rename id q₀ := rename_congr_on_vars fun w hw ↦ by
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 0) P hw)
            exact s1L3Map_fix_bit0_true j₁ _
              ((show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 0 x).1 0 = true by decide) u (hP_le2 u hu))
          simpa using hq
        have hB3_s1 : rename (s1L3Map j₁) (lowerB4 (polyFn Q) 3) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, rename_rename,
            show rename (s1L3Map j₁ ∘ lowerInitSub 3) (topBSub Q) =
              rename (lowerInitSub 3 ∘ (if j₁ = 1 then s1Collapse4 else s1Collapse4Rep2)) (topBSub Q) from
              rename_congr_on_vars fun u _ ↦ by
                dsimp only [Function.comp_apply]; rw [s1L3Map_lowerInitSub]; split_ifs <;> rfl,
            ← rename_rename]
          split_ifs
          · have hBs : rename s1Collapse4 (topBSub Q) = 0 := by rw [hBeq, map_mul, hBhat_s1, mul_zero]
            rw [hBs, map_zero]
          · have hBs : rename s1Collapse4Rep2 (topBSub Q) = 0 := by
              -- `s1Collapse4Rep2` has the exact same quotient as `s1Collapse4` (via `s1Collapse4 ∘ s1Collapse4Rep2 = s1Collapse4`
              -- and `s1Collapse4Rep2` differs from `s1Collapse4` by swapping `w1Sub 1 ↔ w1Sub 2`!)
              let sw : NonTop4 → NonTop4 := fun u ↦ if u = w1Sub 1 then w1Sub 2 else if u = w1Sub 2 then w1Sub 1 else u
              have hc : s1Collapse4Rep2 = sw ∘ s1Collapse4 := by funext u; revert u; decide
              have hBs1 : rename s1Collapse4 (topBSub Q) = 0 := by rw [hBeq, map_mul, hBhat_s1, mul_zero]
              rw [hc, ← rename_rename, hBs1, map_zero]
            rw [hBs, map_zero]
        have hA3_not_q₀ : ¬ q₀ ∣ rename (s1L3Map j₁) (lowerA4 (polyFn Q) 3) := by
          rintro ⟨H, hH⟩; apply h.wLowA_ne
          have h2 := congrArg (rename wLowInit) hH
          rw [map_mul, hq₀_wLow, zero_mul, lowerA4_eq_rename_topASub hMA, rename_rename, rename_rename] at h2
          have hc : (wLowInit ∘ s1L3Map j₁) ∘ lowerInitSub 3 = wLowCollapse := funext fun u ↦ by
            dsimp only [Function.comp_apply]; rw [s1L3Map_lowerInitSub, wLowInit_lowerInitSub]
            split_ifs
            · exact wLowCollapse_comp_s1Collapse4 u
            · exact wLowCollapse_s1Collapse4Rep2 u
          rw [hc] at h2; exact h2
        rw [hfix_q₀, map_sub, map_mul, map_mul, hB3_s1, zero_mul, sub_zero] at h1
        have hd_b0 := (hq₀_prime.dvd_or_dvd h1).resolve_left hA3_not_q₀
        rw [rename_rename,
          show rename (s1L3Map j₁ ∘ upperInitMap j₁) b0 =
            rename (upperInitMap j₁ ∘ pairCollapse (w1Sub 1) (w1Sub 3)) b0 from
            rename_congr_on_vars fun u hu ↦ s1L3Map_upperInitMap j₁ hadm₁.1 u (hb0_le2 u hu),
          ← rename_rename] at hd_b0
        have hcol_le2 : ∀ u ∈ (rename (pairCollapse (w1Sub 1) (w1Sub 3)) b0).vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename _ b0 hu)
          dsimp only [pairCollapse]; split_ifs
          · decide
          · exact hb0_le2 v hv
        have hcol0 : rename (pairCollapse (w1Sub 1) (w1Sub 3)) b0 = 0 := by
          by_contra hne; exact hq₀_not_Uj hadm₁ hne hcol_le2 hd_b0
        exact (rename_pairCollapse_eq_zero_iff_sub_dvd (by decide : w1Sub 1 ≠ w1Sub 3) b0).mp hcol0
      -- Since `B' = G * F` is multiaffine and `w₁, w₃ ∈ b0.vars ⊆ F.vars`, `w₁, w₃ ∉ G.vars`, and `P ∣ G`!
      have hP_dvd_G : P ∣ G :=
        ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hP_irr).dvd_or_dvd (hB'_fac ▸ hP_dvd)).resolve_right
          fun hd ↦ hF_wLow_ne (by obtain ⟨H, hH⟩ := hd; rw [hH, map_mul, hP_wLow, zero_mul])
      have hF_w13 : w1Sub 1 ∈ F.vars ∧ w1Sub 3 ∈ F.vars := by
        have hmem_b0 (v : NonTop4) (hv : v ∈ (X (w1Sub 1) - X (w1Sub 3) : MvPolynomial NonTop4 K).vars) : v ∈ b0.vars := by
          by_contra hnot; exact hb0_ne (eq_zero_of_dvd_of_mem_vars_notMem hv hnot hw13_dvd_b0)
        have h1m : w1Sub 1 ∈ b0.vars := hmem_b0 (w1Sub 1) (by
          refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
          have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
          rw [map_sub, pderiv_X_self, pderiv_X_of_ne (by decide), sub_zero] at hpd; exact one_ne_zero hpd)
        have h3m : w1Sub 3 ∈ b0.vars := hmem_b0 (w1Sub 3) (by
          refine mem_vars_iff_degreeOf_ne_zero.mpr fun h0 ↦ ?_
          have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr h0)
          rw [map_sub, pderiv_X_of_ne (by decide), pderiv_X_self, zero_sub] at hpd
          exact neg_ne_zero.mpr one_ne_zero hpd)
        have hsub_ev : b0 = evalZeroVar (w3Sub 2) F := by
          dsimp only [F]
          have hnb0 : w3Sub 2 ∉ b0.vars := fun hm ↦ by have := hb0_le2 _ hm; revert this; decide
          rw [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self, zero_mul, add_zero,
            evalZeroVar_eq_self_of_notMem_vars hnb0]
        exact ⟨vars_evalZeroVar_subset (w3Sub 2) F (hsub_ev ▸ h1m),
          vars_evalZeroVar_subset (w3Sub 2) F (hsub_ev ▸ h3m)⟩
      have hG_not13 : w1Sub 1 ∉ G.vars ∧ w1Sub 3 ∉ G.vars :=
        ⟨notMem_vars_right_of_mul_degreeOf_le_one (by rw [mul_comm, ← hB'_fac]; exact hB'_ne)
            (by rw [mul_comm, ← hB'_fac]; exact hB'_deg _) hF_w13.1,
          notMem_vars_right_of_mul_degreeOf_le_one (by rw [mul_comm, ← hB'_fac]; exact hB'_ne)
            (by rw [mul_comm, ← hB'_fac]; exact hB'_deg _) hF_w13.2⟩
      have hP_5var : ∀ u ∈ P.vars, u = bSub ∨ u = w1Sub 0 ∨
          u = w2Sub 0 1 (by decide) ∨ u = w2Sub 0 3 (by decide) ∨ u = w2Sub 1 3 (by decide) := fun u hu ↦ by
        have huG : u ∈ G.vars := by by_contra hnot; exact hG_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hnot hP_dvd_G)
        have hne1 : u ≠ w1Sub 1 := fun h ↦ hG_not13.1 (h ▸ huG)
        have hne3 : u ≠ w1Sub 3 := fun h ↦ hG_not13.2 (h ▸ huG)
        exact (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → x.1 2 = false → x ≠ w1Sub 1 → x ≠ w1Sub 3 →
          x = bSub ∨ x = w1Sub 0 ∨ x = w2Sub 0 1 (by decide) ∨ x = w2Sub 0 3 (by decide) ∨
            x = w2Sub 1 3 (by decide) by decide) u (hP_le2 u hu) (hP_bit2 u hu) hne1 hne3
      -- Unimodular 5-var lemma ⇒ NOT both `∂_{w₁₃} P(W_low)` and `∂_{w₀₃} P(W_low)` vanish!
      have hex_deriv : rename wLowCollapse (pderiv (w2Sub 1 3 (by decide)) P) ≠ 0 ∨
          rename wLowCollapse (pderiv (w2Sub 0 3 (by decide)) P) ≠ 0 := by
        by_contra hboth; push Not at hboth
        exact hP_irr.ne_zero (eq_zero_of_5var_wLow_and_pderivs_zero hP_deg hP_5var hP_wLow hboth.1 hboth.2)
      -- Choose admissible `j_star ∈ {1, 2}` and weight-3 variable `w₀ ∈ P₃.vars` (`y₁` or `y₂`)!
      have hex_jstar : ∃ (j_star : Fin 5) (w₀ : NonTop4),
          admissible j_star ∧ (w₀ = w3Sub 1 ∨ w₀ = w3Sub 2) ∧
          (lowerInitSub 3 w₀).1 j_star = false ∧
          rename wLowCollapse (pderiv w₀ P₃) ≠ 0 := by
        have hpd_pull (v : NonTop4) (hv_le : Cube.weight v.1 ≤ 2) (hv2 : v.1 2 = false) :
            pderiv (pullMap 3 v) P₃ = rename (pullMap 3) (pderiv v P) := by
          -- Express `P` as `X v * pderiv v P + evalZeroVar v P`!
          have hP_ev := eq_X_mul_pderiv_add_evalZeroVar (hP_deg v)
          dsimp only [P₃]; conv_lhs => rw [hP_ev]
          rw [map_add, map_mul, rename_X, map_add, pderiv_mul', pderiv_X_self, mul_one]
          have hnot_im (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ P.vars) (hnv : v ∉ R.vars) :
              pullMap 3 v ∉ (rename (pullMap 3) R).vars := fun hm ↦ by
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (pullMap 3) R hm)
            exact hnv ((pullMap_injOn 3 (by decide) u v (hP_le2 u (hRs hu)) (hP_bit2 u (hRs hu)) hv_le hv2 heq) ▸ hu)
          rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars (hnot_im _ (vars_pderiv_sub v P) (notMem_vars_pderiv_of_degreeOf_le_one (hP_deg v))),
            MvPolynomial.pderiv_eq_zero_of_notMem_vars (hnot_im _ (vars_evalZeroVar_subset v P) (notMem_vars_evalZeroVar v P)),
            mul_zero, zero_add, add_zero]
        have hwLow_pull (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ P.vars)
            (hR_ne : rename wLowCollapse R ≠ 0) :
            rename wLowCollapse (rename (pullMap 3) R) ≠ 0 := by
          rw [rename_rename,
            show rename (wLowCollapse ∘ pullMap 3) R = rename (shiftFin4 ∘ wLowCollapse) R from
              rename_congr_on_vars fun u hu ↦
                (pullMap_spec 3 (by decide) u (hP_le2 u (hRs hu)) (hP_bit2 u (hRs hu))).2.1,
            ← rename_rename]
          intro h0; apply hR_ne
          -- Every `u ∈ R.vars` has weight `≤ 2`, so `wLowCollapse u ∈ {0, 1, 2}`, on which `shiftFin4` is INJECTIVE!
          let S := {k : Fin 4 // k ∈ (rename wLowCollapse R).vars}
          obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
            (p := rename wLowCollapse R) (fun k hk ↦ ⟨⟨k, hk⟩, rfl⟩)
          have hinjS : Injective (fun k : S ↦ shiftFin4 k.1) := fun a b hab ↦ Subtype.ext <| by
            obtain ⟨u, hu, hau⟩ := Finset.mem_image.mp (vars_rename wLowCollapse R a.2)
            obtain ⟨v, hv, hbv⟩ := Finset.mem_image.mp (vars_rename wLowCollapse R b.2)
            have ha2 : a.1.val ≤ 2 := by rw [← hau]; exact hP_le2 u (hRs hu)
            have hb2 : b.1.val ≤ 2 := by rw [← hbv]; exact hP_le2 v (hRs hv)
            exact (show ∀ x y : Fin 4, x.val ≤ 2 → y.val ≤ 2 → shiftFin4 x = shiftFin4 y → x = y by decide)
              a.1 b.1 ha2 hb2 hab
          rw [← hF', rename_rename] at h0
          rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
        rcases hex_deriv with h13 | h03
        · have hmem : w2Sub 1 3 (by decide) ∈ P.vars := by
            by_contra hnot; exact h13 (by rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, map_zero])
          refine ⟨1, w3Sub 1, ⟨Or.inl rfl, w2Sub 1 3 (by decide), hmem, by decide⟩, Or.inl rfl, by decide, ?_⟩
          rw [show w3Sub 1 = pullMap 3 (w2Sub 1 3 (by decide)) by decide, hpd_pull _ (by decide) (by decide)]
          exact hwLow_pull _ (vars_pderiv_sub _ P) h13
        · have hmem : w2Sub 0 3 (by decide) ∈ P.vars := by
            by_contra hnot; exact h03 (by rw [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot, map_zero])
          refine ⟨2, w3Sub 2, ⟨Or.inr rfl, w2Sub 0 3 (by decide), hmem, by decide⟩, Or.inr rfl, by decide, ?_⟩
          rw [show w3Sub 2 = pullMap 3 (w2Sub 0 3 (by decide)) by decide, hpd_pull _ (by decide) (by decide)]
          exact hwLow_pull _ (vars_pderiv_sub _ P) h03
      obtain ⟨j_star, w₀, hadm_star, hw0_12, he0_bit, hc1_wLow_ne⟩ := hex_jstar
      -- Find an irreducible `P_star ∣ G` vanishing on `W_low` with some `u_star ∈ P_star.vars` such that
      -- `(lowerInitSub 3 u_star).1 j_star = false` (absent from `U_{j*}'^{\le 2}`!):
      have hG_s1 : rename s1Collapse4 G = 0 := by
        rw [hB'_fac, map_mul] at hB'_s1
        have hF_s1_ne : rename s1Collapse4 F ≠ 0 := fun h0 ↦ hF_wLow_ne (by
          have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 := funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
          rw [hc, ← rename_rename, h0, map_zero])
        exact (mul_eq_zero.mp hB'_s1).resolve_right hF_s1_ne
      have hG_s1c3 : rename s1c3 G = 0 := by
        rw [hB'_fac, map_mul] at hB'_s1c3
        have hF_s1c3_ne : rename s1c3 F ≠ 0 := fun h0 ↦ hF_wLow_ne (by
          have hc : wLowCollapse = wLowCollapse ∘ s1c3 := funext fun u ↦ (wLowCollapse_comp_s1c3 u).symm
          rw [hc, ← rename_rename, h0, map_zero])
        exact (mul_eq_zero.mp hB'_s1c3).resolve_right hF_s1c3_ne
      have hG_deg : ∀ u : NonTop4, G.degreeOf u ≤ 1 := fun u ↦
        (degreeOf_dvd_le hB'_ne ⟨F, hB'_fac⟩ u).trans (hB'_deg u)
      obtain ⟨Q₀, hQ₀_irr, hQ₀_dvd, hQ₀_s1⟩ := exists_irred_factor_rename_eq_zero hG_ne s1Collapse4 hG_s1
      obtain ⟨Q₃, hQ₃_irr, hQ₃_dvd, hQ₃_s1c3⟩ := exists_irred_factor_rename_eq_zero hG_ne s1c3 hG_s1c3
      have hex_Pstar : ∃ P_star : MvPolynomial NonTop4 K,
          Irreducible P_star ∧ P_star ∣ G ∧ rename wLowCollapse P_star = 0 ∧
          ∃ u_star ∈ P_star.vars, (lowerInitSub 3 u_star).1 j_star = false := by
        by_cases h0 : ∃ u ∈ Q₀.vars, (lowerInitSub 3 u).1 j_star = false
        · exact ⟨Q₀, hQ₀_irr, hQ₀_dvd, by
            have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 := funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
            rw [hc, ← rename_rename, hQ₀_s1, map_zero], h0⟩
        · by_cases h3 : ∃ u ∈ Q₃.vars, (lowerInitSub 3 u).1 j_star = false
          · exact ⟨Q₃, hQ₃_irr, hQ₃_dvd, by
              have hc : wLowCollapse = wLowCollapse ∘ s1c3 := funext fun u ↦ (wLowCollapse_comp_s1c3 u).symm
              rw [hc, ← rename_rename, hQ₃_s1c3, map_zero], h3⟩
          · -- Both `Q₀` and `Q₃` lie inside `{u ∈ V4_le2 | (lowerInitSub 3 u).1 j_star = true}` ⇒ share `w₁₂`, contradiction!
            exfalso; push Not at h0 h3
            have hQ0_deg : ∀ u : NonTop4, Q₀.degreeOf u ≤ 1 := fun u ↦ (degreeOf_dvd_le hG_ne hQ₀_dvd u).trans (hG_deg u)
            have hQ3_deg : ∀ u : NonTop4, Q₃.degreeOf u ≤ 1 := fun u ↦ (degreeOf_dvd_le hG_ne hQ₃_dvd u).trans (hG_deg u)
            have hQ0_le2 : ∀ u ∈ Q₀.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
              hG_le2 u (by by_contra hn; exact hG_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hn hQ₀_dvd))
            have hQ3_le2 : ∀ u ∈ Q₃.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦
              hG_le2 u (by by_contra hn; exact hG_ne (eq_zero_of_dvd_of_mem_vars_notMem hu hn hQ₃_dvd))
            have hkill_share {a b c : NonTop4} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
                (h1 : (X a - X b : MvPolynomial NonTop4 K) ∣ G)
                (h2 : (X b - X c : MvPolynomial NonTop4 K) ∣ G) : False := by
              have hvars_sub {x y : NonTop4} (hxy : x ≠ y) :
                  (X x - X y : MvPolynomial NonTop4 K).vars = {x, y} := by
                ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                constructor
                · intro hz
                  rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hz) with h1' | h2'
                  · left; simpa [MvPolynomial.vars_X] using h1'
                  · right; simpa [MvPolynomial.vars_X] using h2'
                · rintro (rfl | rfl)
                  · refine mem_vars_iff_degreeOf_ne_zero.mpr fun hz0 ↦ ?_
                    have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr hz0)
                    rw [map_sub, pderiv_X_self, pderiv_X_of_ne hxy, sub_zero] at hpd; exact one_ne_zero hpd
                  · refine mem_vars_iff_degreeOf_ne_zero.mpr fun hz0 ↦ ?_
                    have hpd := MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_iff_degreeOf_eq_zero.mpr hz0)
                    rw [map_sub, pderiv_X_of_ne hxy.symm, pderiv_X_self, zero_sub] at hpd; exact neg_ne_zero.mpr one_ne_zero hpd
              have hna : ¬ Associated (X a - X b : MvPolynomial NonTop4 K) (X b - X c) := fun hA ↦ by
                obtain ⟨u, hu⟩ := hA
                have hC := eq_C_of_isUnit u.isUnit
                have hcne : (u : MvPolynomial NonTop4 K).coeff 0 ≠ 0 := fun hc ↦ u.ne_zero (by rw [hC, hc, map_zero])
                have hv : (X a - X b : MvPolynomial NonTop4 K).vars = (X b - X c : MvPolynomial NonTop4 K).vars := by
                  rw [← hu, hC]; ext z; simp only [mem_vars_iff_degreeOf_ne_zero]; rw [mul_comm, degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero hcne)]
                rw [hvars_sub hab, hvars_sub hbc] at hv
                have hmem : a ∈ ({b, c} : Finset NonTop4) := hv ▸ Finset.mem_insert_self a {b}
                rw [Finset.mem_insert, Finset.mem_singleton] at hmem
                exact hmem.elim hab hac
              have hdisj := disjoint_vars_of_not_associated_dvd_multiaffine hG_ne hG_deg
                (irreducible_X_sub_X hab) (irreducible_X_sub_X hbc) hna h1 h2
              rw [hvars_sub hab, hvars_sub hbc] at hdisj
              exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
                (Finset.mem_insert_self b {c})
            rcases hadm_star.1 with rfl | rfl
            · have hsub0 : ∀ u ∈ Q₀.vars, u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨
                  u = w2Sub 1 2 (by decide) ∨ u = w2Sub 1 3 (by decide) := fun u hu ↦
                (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (lowerInitSub 3 x).1 1 = true →
                  x = w1Sub 1 ∨ x = w2Sub 0 1 (by decide) ∨ x = w2Sub 1 2 (by decide) ∨ x = w2Sub 1 3 (by decide) by decide)
                  u (hQ0_le2 u hu) (Bool.eq_true_of_not_eq_false (h0 u hu))
              have hsub3 : ∀ u ∈ Q₃.vars, u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨
                  u = w2Sub 1 2 (by decide) ∨ u = w2Sub 1 3 (by decide) := fun u hu ↦
                (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (lowerInitSub 3 x).1 1 = true →
                  x = w1Sub 1 ∨ x = w2Sub 0 1 (by decide) ∨ x = w2Sub 1 2 (by decide) ∨ x = w2Sub 1 3 (by decide) by decide)
                  u (hQ3_le2 u hu) (Bool.eq_true_of_not_eq_false (h3 u hu))
              have hd1 : (X (w2Sub 1 3 (by decide)) - X (w2Sub 1 2 (by decide)) : MvPolynomial NonTop4 K) ∣ G :=
                (sub_dvd_of_rename_eq_zero_unique_pair (c := s1Collapse4) (u := w2Sub 1 3 (by decide))
                  (v := w2Sub 1 2 (by decide)) (by decide) hQ0_deg
                  (fun x hx y hy heq ↦ by
                    rcases hsub0 x hx with rfl | rfl | rfl | rfl <;>
                      rcases hsub0 y hy with rfl | rfl | rfl | rfl <;> first | (simp; done) | (revert heq; decide))
                  (fun x hx h1 h2 ↦ by
                    rcases hsub0 x hx with rfl | rfl | rfl | rfl <;>
                      first | decide | exact absurd rfl h1 | exact absurd rfl h2) hQ₀_s1).trans hQ₀_dvd
              have hd2 : (X (w2Sub 1 2 (by decide)) - X (w2Sub 0 1 (by decide)) : MvPolynomial NonTop4 K) ∣ G :=
                (sub_dvd_of_rename_eq_zero_unique_pair (c := s1c3) (u := w2Sub 1 2 (by decide))
                  (v := w2Sub 0 1 (by decide)) (by decide) hQ3_deg
                  (fun x hx y hy heq ↦ by
                    rcases hsub3 x hx with rfl | rfl | rfl | rfl <;>
                      rcases hsub3 y hy with rfl | rfl | rfl | rfl <;> first | (simp; done) | (revert heq; decide))
                  (fun x hx h1 h2 ↦ by
                    rcases hsub3 x hx with rfl | rfl | rfl | rfl <;>
                      first | decide | exact absurd rfl h1 | exact absurd rfl h2) hQ₃_s1c3).trans hQ₃_dvd
              exact hkill_share (by decide) (by decide) (by decide) hd1 hd2
            · have hsub0 : ∀ u ∈ Q₀.vars, u = w1Sub 2 ∨ u = w2Sub 0 2 (by decide) ∨
                  u = w2Sub 1 2 (by decide) ∨ u = w2Sub 2 3 (by decide) := fun u hu ↦
                (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (lowerInitSub 3 x).1 2 = true →
                  x = w1Sub 2 ∨ x = w2Sub 0 2 (by decide) ∨ x = w2Sub 1 2 (by decide) ∨ x = w2Sub 2 3 (by decide) by decide)
                  u (hQ0_le2 u hu) (Bool.eq_true_of_not_eq_false (h0 u hu))
              have hsub3 : ∀ u ∈ Q₃.vars, u = w1Sub 2 ∨ u = w2Sub 0 2 (by decide) ∨
                  u = w2Sub 1 2 (by decide) ∨ u = w2Sub 2 3 (by decide) := fun u hu ↦
                (show ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (lowerInitSub 3 x).1 2 = true →
                  x = w1Sub 2 ∨ x = w2Sub 0 2 (by decide) ∨ x = w2Sub 1 2 (by decide) ∨ x = w2Sub 2 3 (by decide) by decide)
                  u (hQ3_le2 u hu) (Bool.eq_true_of_not_eq_false (h3 u hu))
              have hd1 : (X (w2Sub 2 3 (by decide)) - X (w2Sub 1 2 (by decide)) : MvPolynomial NonTop4 K) ∣ G :=
                (sub_dvd_of_rename_eq_zero_unique_pair (c := s1Collapse4) (u := w2Sub 2 3 (by decide))
                  (v := w2Sub 1 2 (by decide)) (by decide) hQ0_deg
                  (fun x hx y hy heq ↦ by
                    rcases hsub0 x hx with rfl | rfl | rfl | rfl <;>
                      rcases hsub0 y hy with rfl | rfl | rfl | rfl <;> first | (simp; done) | (revert heq; decide))
                  (fun x hx h1 h2 ↦ by
                    rcases hsub0 x hx with rfl | rfl | rfl | rfl <;>
                      first | decide | exact absurd rfl h1 | exact absurd rfl h2) hQ₀_s1).trans hQ₀_dvd
              have hd2 : (X (w2Sub 1 2 (by decide)) - X (w2Sub 0 2 (by decide)) : MvPolynomial NonTop4 K) ∣ G :=
                (sub_dvd_of_rename_eq_zero_unique_pair (c := s1c3) (u := w2Sub 1 2 (by decide))
                  (v := w2Sub 0 2 (by decide)) (by decide) hQ3_deg
                  (fun x hx y hy heq ↦ by
                    rcases hsub3 x hx with rfl | rfl | rfl | rfl <;>
                      rcases hsub3 y hy with rfl | rfl | rfl | rfl <;> first | (simp; done) | (revert heq; decide))
                  (fun x hx h1 h2 ↦ by
                    rcases hsub3 x hx with rfl | rfl | rfl | rfl <;>
                      first | decide | exact absurd rfl h1 | exact absurd rfl h2) hQ₃_s1c3).trans hQ₃_dvd
              exact hkill_share (by decide) (by decide) (by decide) hd1 hd2
      obtain ⟨P_star, hPs_irr, hPs_dvd_G, hPs_wLow, u_star, hu_star, hu_star_bit⟩ := hex_Pstar
      -- Final kill via `elim_linear_dvd` in `e₀ := lowerInitSub 3 w₀`!
      let e₀ := lowerInitSub 3 w₀
      have hbad_star := hbad_b j_star hadm_star
      have hP₃_deg : ∀ u : NonTop4, P₃.degreeOf u ≤ 1 := fun u ↦ by
        have hqdeg : q₀.degreeOf (lowerInitSub 3 u) ≤ 1 :=
          degreeOf_rename_upperInitMap_le hP_le2 hP_deg (lowerInitSub 3 u)
        rw [hq₀_eq_P₃, degreeOf_rename_of_injective (lowerInitSub_injective 3)] at hqdeg
        exact hqdeg
      set c₀ := evalZeroVar w₀ P₃
      set c₁ := pderiv w₀ P₃
      set A₀ := evalZeroVar w₀ (topASub Q)
      set A₁ := pderiv w₀ (topASub Q)
      set B₀ := evalZeroVar w₀ (topBSub Q)
      set B₁ := pderiv w₀ (topBSub Q)
      have hP₃_lin : P₃ = c₀ + X w₀ * c₁ := by
        rw [add_comm]; exact eq_X_mul_pderiv_add_evalZeroVar (hP₃_deg w₀)
      have hA_lin : topASub Q = A₀ + X w₀ * A₁ := by
        rw [add_comm]; exact eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA w₀)
      have hB_lin : topBSub Q = B₀ + X w₀ * B₁ := by
        rw [add_comm]; exact eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA w₀)
      have hnot_e0_L3 (R : MvPolynomial NonTop4 K) (hR : w₀ ∉ R.vars) :
          e₀ ∉ (rename (lowerInitSub 3) R).vars := fun hm ↦ by
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) R hm)
        exact hR ((lowerInitSub_injective 3 heq) ▸ hu)
      have hnot_e0_U (R : MvPolynomial NonTop4 K) (hR : ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2) :
          e₀ ∉ (rename (upperInitMap j_star) R).vars := fun hm ↦ by
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap j_star) R hm)
        have hbj := congrArg (fun x : InitialVertex 4 ↦ x.1 j_star) heq
        have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
          j_star u (hR u hu)
        rw [h1, he0_bit] at hbj; exact Bool.false_ne_true hbj.symm
      have hq₀_lin : q₀ = rename (lowerInitSub 3) c₀ + X e₀ * rename (lowerInitSub 3) c₁ := by
        rw [hq₀_eq_P₃, hP₃_lin, map_add, map_mul, rename_X]
      have hlin_eq : lowerA4 (polyFn Q) 3 * rename (upperInitMap j_star) b0 -
          lowerB4 (polyFn Q) 3 * rename (upperInitMap j_star) b1 =
          (rename (lowerInitSub 3) A₀ * rename (upperInitMap j_star) b0 -
            rename (lowerInitSub 3) B₀ * rename (upperInitMap j_star) b1) +
          X e₀ * (rename (lowerInitSub 3) A₁ * rename (upperInitMap j_star) b0 -
            rename (lowerInitSub 3) B₁ * rename (upperInitMap j_star) b1) := by
        rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, hA_lin, hB_lin,
          map_add, map_add, map_mul, map_mul, rename_X]; ring
      rw [hq₀_lin, hlin_eq] at hbad_star
      have hc1_L3_ne : rename (lowerInitSub 3) c₁ ≠ 0 := fun h0 ↦ hc1_wLow_ne (by
        have hc10 : c₁ = 0 := rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm)
        rw [hc10, map_zero])
      have helim := elim_linear_dvd (hnot_e0_L3 c₀ (notMem_vars_evalZeroVar w₀ _))
        (hnot_e0_L3 c₁ (notMem_vars_pderiv_of_degreeOf_le_one (hP₃_deg w₀)))
        (fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm)).elim
          (fun h1 ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
            (hnot_e0_L3 A₀ (notMem_vars_evalZeroVar w₀ _)) (hnot_e0_U b0 hb0_le2))
          (fun h2 ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
            (hnot_e0_L3 B₀ (notMem_vars_evalZeroVar w₀ _)) (hnot_e0_U b1 hb1_le2)))
        (fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm)).elim
          (fun h1 ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
            (hnot_e0_L3 A₁ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA w₀)))
            (hnot_e0_U b0 hb0_le2))
          (fun h2 ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
            (hnot_e0_L3 B₁ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA w₀)))
            (hnot_e0_U b1 hb1_le2)))
        hc1_L3_ne hbad_star
      have hrel : rename (lowerInitSub 3) (c₁ * A₀ - c₀ * A₁) * rename (upperInitMap j_star) b0 =
          rename (lowerInitSub 3) (c₁ * B₀ - c₀ * B₁) * rename (upperInitMap j_star) b1 := by
        rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]; linear_combination helim
      -- `P_star ∣ B₀` and `P_star ∣ B₁` (since `w₀ ∉ P_star.vars` as `P_star.vars ⊆ G.vars ⊆ V4_le2`!):
      have hPs_not_w0 : w₀ ∉ P_star.vars := fun hm ↦ by
        have hle := hG_le2 w₀ (by by_contra hn; exact hG_ne (eq_zero_of_dvd_of_mem_vars_notMem hm hn hPs_dvd_G))
        rcases hw0_12 with rfl | rfl <;> (revert hle; decide)
      have hPs_dvd_B : P_star ∣ topBSub Q :=
        hPs_dvd_G.trans ⟨X (w3Sub 0) * X (w3Sub 3) * X (w3Sub 1) * F, by rw [hBeq, hBhat_eq, hB'_fac]; ring⟩
      have hPs_dvd_B0 : P_star ∣ B₀ := by
        obtain ⟨H, hH⟩ := hPs_dvd_B
        have h1 := congrArg (evalZeroVar w₀) hH
        rw [evalZeroVar_mul, evalZeroVar_eq_self_of_notMem_vars hPs_not_w0] at h1; exact ⟨_, h1⟩
      have hPs_dvd_B1 : P_star ∣ B₁ := by
        obtain ⟨H, hH⟩ := hPs_dvd_B
        have h1 := congrArg (pderiv w₀) hH
        rw [pderiv_mul', MvPolynomial.pderiv_eq_zero_of_notMem_vars hPs_not_w0, mul_zero, add_zero] at h1; exact ⟨_, h1⟩
      have hPs_L3_irr : Irreducible (rename (lowerInitSub 3) P_star) :=
        irreducible_rename_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h) hPs_irr
      have hPs_L3_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPs_L3_irr
      have hPs_not_b0 : ¬ rename (lowerInitSub 3) P_star ∣ rename (upperInitMap j_star) b0 := by
        intro hdvd
        have hw_mem : lowerInitSub 3 u_star ∈ (rename (lowerInitSub 3) P_star).vars := by
          rw [vars_rename_eq_image_of_injOn (fun a _ b _ h ↦ lowerInitSub_injective 3 h)]
          exact Finset.mem_image_of_mem _ hu_star
        have hw_not : lowerInitSub 3 u_star ∉ (rename (upperInitMap j_star) b0).vars := fun hm ↦ by
          obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap j_star) b0 hm)
          have hbj := congrArg (fun x : InitialVertex 4 ↦ x.1 j_star) heq
          have h1 := (show ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true by decide)
            j_star v (hb0_le2 v hv)
          rw [h1, hu_star_bit] at hbj; exact Bool.false_ne_true hbj.symm
        have h0 := eq_zero_of_dvd_of_mem_vars_notMem hw_mem hw_not hdvd
        apply hb0_ne
        let S := {v : NonTop4 // v ∈ b0.vars}
        obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := b0)
          (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
        have hinjS : Injective (fun v : S ↦ upperInitMap j_star v.1) := fun a b hab ↦
          Subtype.ext (upperInitMap_inj_on_le2 j_star a.1 b.1 (hb0_le2 a.1 a.2) (hb0_le2 b.1 b.2) hab)
        rw [← hF', rename_rename] at h0
        rw [← hF', rename_injective _ hinjS (h0.trans (map_zero _).symm), map_zero]
      have hPs_dvd_lhs : rename (lowerInitSub 3) P_star ∣
          rename (lowerInitSub 3) (c₁ * A₀ - c₀ * A₁) * rename (upperInitMap j_star) b0 := by
        rw [hrel]
        exact dvd_mul_of_dvd_left (map_dvd (rename (lowerInitSub 3))
          (dvd_sub (dvd_mul_of_dvd_right hPs_dvd_B0 c₁) (dvd_mul_of_dvd_right hPs_dvd_B1 c₀))) _
      have hPs_dvd_A : P_star ∣ (c₁ * A₀ - c₀ * A₁) :=
        dvd_of_rename_dvd_rename_of_injOn hPs_irr.ne_zero (fun a _ b _ h ↦ lowerInitSub_injective 3 h)
          ((hPs_L3_prime.dvd_or_dvd hPs_dvd_lhs).resolve_right hPs_not_b0)
      -- Evaluate on `W_low`: `c₀(W_low) = -X 3 * c₁(W_low)` ⇒ `c₁(W_low) * A(W_low) = 0`, contradiction!
      have hP₃_wLow : rename wLowCollapse P₃ = 0 := by
        dsimp only [P₃]; rw [rename_rename,
          show rename (wLowCollapse ∘ pullMap 3) P = rename (shiftFin4 ∘ wLowCollapse) P from
            rename_congr_on_vars fun u hu ↦ (pullMap_spec 3 (by decide) u (hP_le2 u hu) (hP_bit2 u hu)).2.1,
          ← rename_rename, hP_wLow, map_zero]
      have hw0_wt : wLowCollapse w₀ = 3 := by rcases hw0_12 with rfl | rfl <;> decide
      have hc0_wLow : rename wLowCollapse c₀ = -(X 3 * rename wLowCollapse c₁) := by
        have h1 := congrArg (rename wLowCollapse) hP₃_lin
        rw [hP₃_wLow, map_add, map_mul, rename_X, hw0_wt] at h1
        linear_combination -h1
      obtain ⟨H, hH⟩ := hPs_dvd_A
      have h1 := congrArg (rename wLowCollapse) hH
      rw [map_sub, map_mul, map_mul, map_mul, hPs_wLow, zero_mul, hc0_wLow] at h1
      have hprod : rename wLowCollapse c₁ * rename wLowCollapse (topASub Q) = 0 := by
        rw [hA_lin, map_add, map_mul, rename_X, hw0_wt]; linear_combination h1
      exact mul_ne_zero hc1_wLow_ne h.wLowA_ne hprod
  -- Now we have `j ∈ {1, 2}` with `¬ q₀ ∣ clearedUpperEval Q j B'`: apply `cross_upperProf` and call `false_of_sweep_upper0_on_le2_factor`!
  obtain ⟨j, hj12, hq₀_not_BUj⟩ := hex_good_j
  let G_ex : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn Q) m) *
    (∏ m ∈ (Finset.univ.erase j).erase 3, lowerB4 (polyFn Q) m) *
    clearedUpperEval Q j B'
  have hq_not_Gex : ¬ q₀ ∣ G_ex := by
    intro hdvd
    rcases hq₀_prime.dvd_or_dvd hdvd with h12 | h3
    · rcases hq₀_prime.dvd_or_dvd h12 with hA | hB
      · obtain ⟨m, _, hm⟩ := (hq₀_prime.dvd_finsetProd_iff _).mp hA; exact hq₀_not_Am m hm
      · obtain ⟨m, _, hm⟩ := (hq₀_prime.dvd_finsetProd_iff _).mp hB; exact hq₀_not_Bm m hm
    · exact hq₀_not_BUj h3
  have hAU0_van : ∀ a : InitialData 4 K, eval a q₀ = 0 → eval a G_ex ≠ 0 →
      eval (upperProf Q a 0) (topASub Q) = 0 := by
    intro a haq haG
    rw [map_mul, map_mul, map_prod, map_prod] at haG
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul haG)) m (Finset.mem_univ m)
    have haB : ∀ m : Fin 5, m ≠ j → m ≠ 3 → eval a (lowerB4 (polyFn Q) m) ≠ 0 := fun m hmj hm3 ↦
      Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul haG)) m
        (Finset.mem_erase.mpr ⟨hm3, Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩⟩)
    have haCU := right_ne_zero_of_mul haG
    rw [eval_clearedUpperEval j hB'_deg a (fun m _ ↦ haA m)] at haCU
    have hB'Uj_ne : eval (upperProf Q a j) B' ≠ 0 := right_ne_zero_of_mul haCU
    have hzm_ne (m : Fin 5) (hmj : m ≠ j) (hm3 : m ≠ 3) : lowerZ Q id a m ≠ 0 := by
      rw [lowerZ_id_eq hMA]
      have h1 := haA m; have h2 := haB m hmj hm3
      rw [lowerA4_eq_rename_topASub hMA, eval_rename] at h1
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename] at h2
      exact div_ne_zero (neg_ne_zero.mpr h2) h1
    have hBU0 : eval (upperProf Q a 0) (topBSub Q) = 0 := by
      rw [hBeq, hBhat_eq, map_mul, map_mul, map_mul]
      have hB'0 : eval (upperProf Q a 0) B' = 0 := by
        obtain ⟨H, hH⟩ := hP_dvd
        rw [hH, map_mul, ← eval_rename_upperInitMap Q a 0 hP_le2, haq, zero_mul]
      rw [hB'0, mul_zero, mul_zero]
    have hBUj_ne : eval (upperProf Q a j) (topBSub Q) ≠ 0 := by
      rw [hBeq, hBhat_eq, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X]
      have hw3_ne (q : Fin 4) (hq : q = 0 ∨ q = 1 ∨ q = 3) : upperProf Q a j (w3Sub q) ≠ 0 := by
        obtain ⟨m, hmj, hm3, hmup⟩ : ∃ m : Fin 5, m ≠ j ∧ m ≠ 3 ∧ upSlot j m = w3Sub q := by
          rcases hj12 with rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> decide
        rw [← hmup, upperProf_upSlot Q a hmj]; exact hzm_ne m hmj hm3
      exact mul_ne_zero (mul_ne_zero (hw3_ne 0 (Or.inl rfl)) (hw3_ne 3 (Or.inr (Or.inr rfl))))
        (mul_ne_zero (hw3_ne 1 (Or.inr (Or.inl rfl))) hB'Uj_ne)
    have hcross := cross_upperProf h.cand a 0 j haA
    rw [hBU0, zero_mul] at hcross
    exact (mul_eq_zero.mp hcross.symm).resolve_left hBUj_ne
  exact false_of_sweep_upper0_on_le2_factor h hBeq hBhat_ne hnot0 hnot3 hBhat_s1
    hP_irr (hP_dvd.trans ⟨X (w3Sub 1), by rw [hBhat_eq, mul_comm]⟩)
    hP_le2 hP_wLow hP_not_BL hq_not_Gex hAU0_van
    (hP_choice.imp id fun ⟨heq, hdvd⟩ ↦
      ⟨heq, hdvd.trans ⟨X (w3Sub 1), by rw [hBhat_eq, mul_comm]⟩⟩)

/-! ## Section 3. Theorem 3 (`not_dvd_y1_and_not_dvd_y2_Bhat`) -/

/-- Half of Theorem 3: `y₁ ∤ Bhat` (`evalZeroVar (w3Sub 1) Bhat ≠ 0`). -/
private theorem not_dvd_y1_Bhat [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) {Bhat : MvPolynomial NonTop4 K}
    (hBeq : topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat)
    (hBhat_ne : Bhat ≠ 0) (hnot0 : w3Sub 0 ∉ Bhat.vars) (hnot3 : w3Sub 3 ∉ Bhat.vars)
    (hBhat_s1 : rename s1Collapse4 Bhat = 0) (hBhat_s1c3 : rename s1c3 Bhat = 0) :
    evalZeroVar (w3Sub 1) Bhat ≠ 0 := by
  intro hy1
  by_cases hy2 : evalZeroVar (w3Sub 2) Bhat = 0
  · exact not_dvd_y1_y2_Bhat h hBeq hBhat_ne hnot0 hnot3 hBhat_s1 hBhat_s1c3 hy1 hy2
  · have hMA := h.cand.multiAffine
    have hdeg_Bhat : ∀ v : NonTop4, Bhat.degreeOf v ≤ 1 := fun v ↦
      (degreeOf_dvd_le (coprime_topABSub_of_topB0 h).2.1 ⟨X (w3Sub 0) * X (w3Sub 3), by rw [hBeq, mul_comm]⟩ v).trans
        (degreeOf_topBSub_le_one hMA v)
    have hB1 := eq_X_mul_pderiv_add_evalZeroVar (hdeg_Bhat (w3Sub 1))
    rw [hy1, add_zero] at hB1
    set B' := pderiv (w3Sub 1) Bhat
    have hB'_ne : B' ≠ 0 := fun h0 ↦ hBhat_ne (by rw [hB1, h0, mul_zero])
    have hB'_vars : ∀ u ∈ B'.vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
      by_cases hw : Cube.weight u.1 ≤ 2
      · exact Or.inl hw
      · right
        have hw3 : Cube.weight u.1 = 3 := by
          have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
        have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd (vars_pderiv_sub (w3Sub 1) Bhat hu) hnot0
        · exact absurd hu (notMem_vars_pderiv_of_degreeOf_le_one (hdeg_Bhat (w3Sub 1)))
        · rfl
        · exact absurd (vars_pderiv_sub (w3Sub 1) Bhat hu) hnot3
    have hB'0_ne : evalZeroVar (w3Sub 2) B' ≠ 0 := fun h0 ↦ hy2 (by
      rw [hB1, evalZeroVar_mul, h0, mul_zero])
    by_cases hex : ∃ P_y : MvPolynomial NonTop4 K, Irreducible P_y ∧ P_y ∣ B' ∧
        w3Sub 2 ∈ P_y.vars ∧ rename wLowCollapse P_y = 0
    · obtain ⟨P_y, h1, h2, h3, h4⟩ := hex
      exact false_of_y1_dvd_exists_y2_wLow_factor h hBeq hB1 hB'_ne hB'_vars hB'0_ne h1 h2 h3 h4
    · push Not at hex
      exact false_of_y1_dvd_no_y2_wLow_factor h hBeq hBhat_ne hnot0 hnot3 hBhat_s1 hBhat_s1c3
        hB1 hB'_ne hB'_vars hB'0_ne fun R h1 h2 h3 hmem ↦ hex R h1 h2 hmem h3

/-- **Theorem 3 (`not_dvd_y1_and_not_dvd_y2_Bhat`):**
Under `TopB0Hyp Q` and `topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat`, neither `y₁` nor `y₂`
divides `Bhat` (i.e., `evalZeroVar (w3Sub 1) Bhat ≠ 0` and `evalZeroVar (w3Sub 2) Bhat ≠ 0`). -/
theorem not_dvd_y1_and_not_dvd_y2_Bhat [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) {Bhat : MvPolynomial NonTop4 K}
    (hBeq : topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat) :
    evalZeroVar (w3Sub 1) Bhat ≠ 0 ∧ evalZeroVar (w3Sub 2) Bhat ≠ 0 := by
  obtain ⟨_, _, _, _, Bhat₀, hBhat₀_ne, hnot0₀, hnot3₀, _, hBhat₀_s1, hBhat₀_s1c3, _, hBeq₀⟩ :=
    exists_topBSub_y0_y3_factor h
  have hBhat_eq : Bhat = Bhat₀ := mul_left_cancel₀ (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
    (hBeq.symm.trans hBeq₀)
  subst hBhat_eq
  refine ⟨not_dvd_y1_Bhat h hBeq hBhat₀_ne hnot0₀ hnot3₀ hBhat₀_s1 hBhat₀_s1c3, ?_⟩
  -- Apply `not_dvd_y1_Bhat` to `revDirPoly Q`!
  have hrev := topB0Hyp_revDirPoly h
  set Bhat_rev := rename revNonTop Bhat
  have hBeq_rev : topBSub (revDirPoly Q) = X (w3Sub 0) * X (w3Sub 3) * Bhat_rev := by
    rw [topBSub_revDirPoly' Q, hBeq, map_mul, map_mul, rename_X, rename_X,
      revNonTop_w3Sub_0, revNonTop_w3Sub_3]; ring
  have hBhat_rev_ne : Bhat_rev ≠ 0 := fun h0 ↦
    hBhat₀_ne (rename_injective revNonTop revNonTop_injective (h0.trans (map_zero _).symm))
  have hnot0_rev : w3Sub 0 ∉ Bhat_rev.vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop Bhat hm)
    exact hnot3₀ ((revNonTop_injective (heq.trans revNonTop_w3Sub_3.symm)) ▸ hu)
  have hnot3_rev : w3Sub 3 ∉ Bhat_rev.vars := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop Bhat hm)
    exact hnot0₀ ((revNonTop_injective (heq.trans revNonTop_w3Sub_0.symm)) ▸ hu)
  have hBhat_rev_s1 : rename s1Collapse4 Bhat_rev = 0 := by
    dsimp only [Bhat_rev]; rw [rename_rename]
    have hc : s1Collapse4 ∘ revNonTop = (revNonTop ∘ s1c3Swap) ∘ s1c3 := funext s1Collapse4_revNonTop
    rw [hc, ← rename_rename, hBhat₀_s1c3, map_zero]
  have hBhat_rev_s1c3 : rename s1c3 Bhat_rev = 0 := by
    dsimp only [Bhat_rev]; rw [rename_rename]
    have hc : s1c3 ∘ revNonTop = (s1c3Swap ∘ revNonTop) ∘ s1Collapse4 := funext fun u ↦ by revert u; decide
    rw [hc, ← rename_rename, hBhat₀_s1, map_zero]
  have hy1_rev := not_dvd_y1_Bhat hrev hBeq_rev hBhat_rev_ne hnot0_rev hnot3_rev hBhat_rev_s1 hBhat_rev_s1c3
  intro hy2; apply hy1_rev
  have hev_rev : evalZeroVar (w3Sub 1) Bhat_rev = rename revNonTop (evalZeroVar (w3Sub 2) Bhat) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
    rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
    have harg : update g (w3Sub 1) 0 ∘ revNonTop = update (g ∘ revNonTop) (w3Sub 2) 0 := by
      funext u; dsimp only [Function.comp_apply]
      by_cases hu : u = w3Sub 2
      · subst hu; rw [revNonTop_w3Sub_2, update_self, update_self]
      · have hne : revNonTop u ≠ w3Sub 1 := fun he ↦ hu (revNonTop_injective (he.trans revNonTop_w3Sub_2.symm))
        rw [update_of_ne hne, update_of_ne hu]; rfl
    rw [harg, sub_self]
  rw [hev_rev, hy2, map_zero]

end TopB0Part1c

end
end IntegrableSystems.BHCC.GlobalO1Branch2W2

