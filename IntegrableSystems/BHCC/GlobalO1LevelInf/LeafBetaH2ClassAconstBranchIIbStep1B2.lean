module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep1B1

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 2B (`Step1B2`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of:
1. Subcase `4B-2` Steps 4–5 (`f₁₀ = 0, g₁₀ ≠ 0 → False`), yielding **`AllZeroHyp.g10_eq_zero`**;
2. Subcase `4B-4a/b`: **`AllZeroHyp.B'_mul_g01_eq_A'_mul_f01`** (`B' * g₀₁ = A' * f₀₁` and
   `f₀₁ = 0 ↔ g₀₁ = 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section BranchIIbStep1B2

variable {K : Type*} [Field K]

/-- If a univariate polynomial `Q` vanishes at `-(b0 + b1 t)/(a0 + a1 t)` for every `t` with
`a0 + a1 t ≠ 0`, and `b1 * a0 - b0 * a1 ≠ 0`, then `Q = 0`. -/
theorem poly_eq_zero_of_eval_mobius_eq_zero [Infinite K] (Q : Polynomial K)
    {a0 a1 b0 b1 : K} (hdet : b1 * a0 - b0 * a1 ≠ 0)
    (hvan : ∀ t : K, a0 + a1 * t ≠ 0 → Q.eval (-(b0 + b1 * t) / (a0 + a1 * t)) = 0) :
    Q = 0 := by
  classical
  by_contra hQne
  have ha_ne : Polynomial.C a0 + Polynomial.C a1 * Polynomial.X ≠ 0 := by
    intro h0
    have h0' := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
    have h1' := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_succ, Polynomial.coeff_X_one, mul_zero,
      mul_one, add_zero, zero_add, Polynomial.coeff_zero] at h0' h1'
    exact hdet (by rw [h0', h1']; ring)
  have hlin_ne (r : K) : Polynomial.C (-(b0 + r * a0)) + Polynomial.C (-(b1 + r * a1)) * Polynomial.X ≠ 0 := by
    intro h0
    have h0' := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
    have h1' := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_succ, Polynomial.coeff_X_one, mul_zero,
      mul_one, add_zero, zero_add, Polynomial.coeff_zero, neg_eq_zero] at h0' h1'
    exact hdet (by linear_combination a0 * h1' - a1 * h0')
  let bad : Polynomial K := (Polynomial.C a0 + Polynomial.C a1 * Polynomial.X) *
    (Q.roots.toFinset.prod fun r ↦ Polynomial.C (-(b0 + r * a0)) + Polynomial.C (-(b1 + r * a1)) * Polynomial.X)
  have hbad : bad ≠ 0 := mul_ne_zero ha_ne (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hlin_ne r)
  obtain ⟨t, ht⟩ : ∃ t : K, bad.eval t ≠ 0 := by
    by_contra hall; push Not at hall
    exact hbad (Polynomial.funext fun x ↦ by rw [Polynomial.eval_zero]; exact hall x)
  simp only [bad, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, mul_ne_zero_iff] at ht
  obtain ⟨hda, hprod⟩ := ht
  have hz0 := hvan t hda
  have hmem : -(b0 + b1 * t) / (a0 + a1 * t) ∈ Q.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr hz0)
  have hne := (Finset.prod_ne_zero_iff.mp hprod) (-(b0 + b1 * t) / (a0 + a1 * t)) hmem
  apply hne
  have hinv : (a0 + a1 * t) * (-(b0 + b1 * t) / (a0 + a1 * t)) = -(b0 + b1 * t) := mul_div_cancel₀ _ hda
  have hfac : (a0 + a1 * t) * (-(b0 + -(b0 + b1 * t) / (a0 + a1 * t) * a0) +
      -(b1 + -(b0 + b1 * t) / (a0 + a1 * t) * a1) * t) = 0 := by
    linear_combination -(a0 + a1 * t) * hinv
  exact (mul_eq_zero.mp hfac).resolve_left hda

/-- On polynomials free of `{u₃, w₁₃, w₂₃}`, `s1Collapse4` agrees with `u2ToU1Sub`. -/
theorem rename_s1Collapse4_eq_u2ToU1Sub {Q : MvPolynomial NonTop4 K}
    (hu3 : u3SubB ∉ Q.vars) (hw13 : w13SubB ∉ Q.vars) (hw23 : w23SubB ∉ Q.vars) :
    rename s1Collapse4 Q = rename u2ToU1Sub Q := by
  have hclosed : ∀ u : NonTop4, u ≠ u3SubB → u ≠ w13SubB → u ≠ w23SubB → s1Collapse4 u = u2ToU1Sub u := by decide
  exact rename_eq_of_eq_on_vars fun u hu ↦
    hclosed u (fun h ↦ hu3 (h ▸ hu)) (fun h ↦ hw13 (h ▸ hu)) (fun h ↦ hw23 (h ▸ hu))

namespace AllZeroHyp

set_option maxHeartbeats 800000 in
/-- **Subcase `4B-2`, Step 4a:** Prove `∃ c : K, c ≠ 0 ∧ f01 P = C c * g10 P` via (4B2-5a) and (4B2-5b). -/
private theorem subcase_4B2_step4a [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ f01 P = C c * g10 P := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  obtain ⟨ha111_0, hf01_ne, hg01_0, hg10_u3, hg10_w03, hf01_u3, hf01_w03, _, hHr⟩ :=
    hz.subcase_4B2_steps123 hf10 hg10
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2), notMem_vars_evalZeroVar _ _⟩
  have hg10_dead : w3Sub 0 ∉ (g10 P).vars ∧ w3Sub 1 ∉ (g10 P).vars ∧ w3Sub 2 ∉ (g10 P).vars ∧ w23SubB ∉ (g10 P).vars ∧ w13SubB ∉ (g10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_evalZeroVar _ _,
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg w13SubB))⟩
  -- Write `f01 = w03 * u3 * f01_h` and `g10 = w03 * u3 * g10_h`:
  set f01_h := pderiv u3SubB (pderiv w03SubB (f01 P))
  set g10_h := pderiv u3SubB (pderiv w03SubB (g10 P))
  have hf01_h_eq : f01 P = X w03SubB * (X u3SubB * f01_h) := by
    have h1 := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf01_deg w03SubB) hf01_w03
    have hez : evalZeroVar u3SubB (pderiv w03SubB (f01 P)) = 0 := by
      have h2 := congrArg (evalZeroVar u3SubB) h1
      rw [hf01_u3, map_mul, evalZeroVar_X_of_ne (by decide : w03SubB ≠ u3SubB)] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (MvPolynomial.X_ne_zero w03SubB)
    rw [h1, eq_X_mul_pderiv_of_evalZeroVar_eq_zero (deg_le_one_pd hf01_deg _ _) hez]
  have hg10_h_eq : g10 P = X w03SubB * (X u3SubB * g10_h) := by
    have h1 := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg10_deg w03SubB) hg10_w03
    have hez : evalZeroVar u3SubB (pderiv w03SubB (g10 P)) = 0 := by
      have h2 := congrArg (evalZeroVar u3SubB) h1
      rw [hg10_u3, map_mul, evalZeroVar_X_of_ne (by decide : w03SubB ≠ u3SubB)] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (MvPolynomial.X_ne_zero w03SubB)
    rw [h1, eq_X_mul_pderiv_of_evalZeroVar_eq_zero (deg_le_one_pd hg10_deg _ _) hez]
  have hf01_h_ne : f01_h ≠ 0 := fun h0 ↦ hf01_ne (by rw [hf01_h_eq, h0, mul_zero, mul_zero])
  have hg10_h_ne : g10_h ≠ 0 := fun h0 ↦ hg10 (by rw [hg10_h_eq, h0, mul_zero, mul_zero])
  have hf01_h_deg : ∀ v, f01_h.degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hf01_deg _) _
  have hg10_h_deg : ∀ v, g10_h.degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hg10_deg _) _
  have hf01_h_dead : w3Sub 0 ∉ f01_h.vars ∧ w3Sub 1 ∉ f01_h.vars ∧ w3Sub 2 ∉ f01_h.vars ∧
      w23SubB ∉ f01_h.vars ∧ w13SubB ∉ f01_h.vars ∧ u3SubB ∉ f01_h.vars ∧ w03SubB ∉ f01_h.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf01_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hf01_deg u3SubB)),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hf01_deg w03SubB))⟩
  have hg10_h_dead : w3Sub 0 ∉ g10_h.vars ∧ w3Sub 1 ∉ g10_h.vars ∧ w3Sub 2 ∉ g10_h.vars ∧
      w23SubB ∉ g10_h.vars ∧ w13SubB ∉ g10_h.vars ∧ u3SubB ∉ g10_h.vars ∧ w03SubB ∉ g10_h.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hg10_deg u3SubB)),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg10_deg w03SubB))⟩
  -- **Step 4a: Prove `∃ c : K, c ≠ 0 ∧ f01 P = C c * g10 P` via (4B2-5a) and (4B2-5b)!**
  -- **(4B2-5a):** `f01_h(U₁) g10_h(U₂) = f01_h(U₂) g10_h(U₁)` for all `a` with `A(L₄) ≠ 0`!
  have h5a : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (upperProf P a 1) f01_h * eval (upperProf P a 2) g10_h =
        eval (upperProf P a 2) f01_h * eval (upperProf P a 1) g10_h := by
    have hE5a : clearedUpperEval4 P 1 f01_h * clearedUpperEval4 P 2 g10_h -
        clearedUpperEval4 P 2 f01_h * clearedUpperEval4 P 1 g10_h = 0 := by
      let G5a := (∏ m : Fin 5, lowerA4 (polyFn P) m) * rename (lowerInitSub 3) (A011 P) *
        rename (lowerInitSub 3) (B111 P) * clearedUpperEval P 3 (A011 P) * clearedUpperEval P 3 (B111 P) *
        X w13_3V * X e23V * X w23_3V * X e13V
      have hG5a : G5a ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
          (rename_lowerInitSub_ne_zero 3 hz.A011_ne)) (rename_lowerInitSub_ne_zero 3 hz.B111_ne))
          (clearedUpperEval_ne_zero hz.cand 3 hz.A011_deg hz.A011_ne))
          (clearedUpperEval_ne_zero hz.cand 3 hz.B111_deg hz.B111_ne))
          (MvPolynomial.X_ne_zero w13_3V)) (MvPolynomial.X_ne_zero e23V))
          (MvPolynomial.X_ne_zero w23_3V)) (MvPolynomial.X_ne_zero e13V)
      refine eq_zero_of_mul_eq_zero_right hG5a (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G5a = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G5a, map_mul, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hbA', hL3A⟩, hL3B⟩, hclA3⟩, hclB3⟩, hw13⟩, he23⟩, hw23⟩, he13⟩ := hb
        have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hbA') m (Finset.mem_univ m)
        rw [eval_clearedUpperEval 3 hz.A011_deg b (fun k _ ↦ hbA k)] at hclA3
        rw [eval_clearedUpperEval 3 hz.B111_deg b (fun k _ ↦ hbA k)] at hclB3
        have h1 := hHr 1 (Or.inl rfl) b (hbA 2) (hbA 4)
        have h2 := hHr 2 (Or.inr rfl) b (hbA 2) (hbA 4)
        have hfac1 : eval (upperProf P b 3) (B111 P) * eval (b ∘ lowerInitSub 3) (A011 P) *
            eval (upperProf P b 3) (A011 P) * eval (b ∘ lowerInitSub 3) (B111 P) *
            (eval (upperProf P b 1) (f01 P) * eval (upperProf P b 2) (g10 P) -
              eval (upperProf P b 2) (f01 P) * eval (upperProf P b 1) (g10 P)) = 0 := by
          linear_combination eval (upperProf P b 3) (B111 P) * eval (b ∘ lowerInitSub 3) (A011 P) *
            (eval (upperProf P b 2) (g10 P) * h1 - eval (upperProf P b 1) (g10 P) * h2)
        have hfg := (mul_eq_zero.mp hfac1).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul hclB3) hL3A) (right_ne_zero_of_mul hclA3)) hL3B)
        rw [hf01_h_eq, hg10_h_eq] at hfg
        simp only [map_mul, eval_X,
          upperProf_eq_of_lt_eq P b 1 u3SubB w13_3V (by decide) (by decide),
          upperProf_eq_of_lt_eq P b 1 w03SubB e23V (by decide) (by decide),
          upperProf_eq_of_lt_eq P b 2 u3SubB w23_3V (by decide) (by decide),
          upperProf_eq_of_lt_eq P b 2 w03SubB e13V (by decide) (by decide)] at hfg
        have hfac2 : b w13_3V * b e23V * b w23_3V * b e13V *
            (eval (upperProf P b 1) f01_h * eval (upperProf P b 2) g10_h -
              eval (upperProf P b 2) f01_h * eval (upperProf P b 1) g10_h) = 0 := by linear_combination hfg
        have h3 := (mul_eq_zero.mp hfac2).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hw13 he23) hw23) he13)
        simp only [map_sub, map_mul,
          eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf01_h_deg hf01_h_dead.1 hf01_h_dead.2.1 hf01_h_dead.2.2.1 b (hbA 4),
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_h_deg hg10_h_dead.1 hg10_h_dead.2.1 hg10_h_dead.2.2.1 b (hbA 4),
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_h_deg hf01_h_dead.1 hf01_h_dead.2.1 hf01_h_dead.2.2.1 b (hbA 4),
          eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hg10_h_deg hg10_h_dead.1 hg10_h_dead.2.1 hg10_h_dead.2.2.1 b (hbA 4)]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h3
    intro a haA4
    have hev := congrArg (MvPolynomial.eval a) hE5a
    simp only [map_zero, map_sub, map_mul,
      eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf01_h_deg hf01_h_dead.1 hf01_h_dead.2.1 hf01_h_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_h_deg hg10_h_dead.1 hg10_h_dead.2.1 hg10_h_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_h_deg hf01_h_dead.1 hf01_h_dead.2.1 hf01_h_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hg10_h_deg hg10_h_dead.1 hg10_h_dead.2.1 hg10_h_dead.2.2.1 a haA4] at hev
    have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
        (eval (upperProf P a 1) f01_h * eval (upperProf P a 2) g10_h -
          eval (upperProf P a 2) f01_h * eval (upperProf P a 1) g10_h) = 0 := by linear_combination hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4))
  -- **(4B2-5b):** `f01_h(U₃) g10_h(U₄) = f01_h(U₄) g10_h(U₃)` on a nonempty open locus!
  let G5b : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 1 *
      X e01V * X w0V * X e12V * rename (lowerInitSub 0) (B111 P) * rename (lowerInitSub 0) (A110 P) *
      rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 2) (B111 P) *
      clearedUpperEval P 2 (A011 P) * clearedUpperEval P 2 (B111 P) *
      X (⟨Fin.insertNth 4 true u3SubB.1, by decide⟩ : InitialVertex 4) *
      X (⟨Fin.insertNth 4 true w03SubB.1, by decide⟩ : InitialVertex 4)
  have hG5b : G5b ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (hB_ne 1))
        (MvPolynomial.X_ne_zero e01V)) (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e12V))
        (rename_lowerInitSub_ne_zero 0 hz.B111_ne)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
        (rename_lowerInitSub_ne_zero 2 hz.A011_ne)) (rename_lowerInitSub_ne_zero 2 hz.B111_ne))
        (clearedUpperEval_ne_zero hz.cand 2 hz.A011_deg hz.A011_ne))
        (clearedUpperEval_ne_zero hz.cand 2 hz.B111_deg hz.B111_ne))
        (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)
  have h5b : ∀ a : InitialData 4 K, eval a G5b ≠ 0 →
      eval (upperProf P a 3) f01_h * eval (upperProf P a 4) g10_h =
        eval (upperProf P a 4) f01_h * eval (upperProf P a 3) g10_h := by
    intro a haG
    simp only [G5b, map_mul, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hB1⟩, he01⟩, hw0⟩, he12⟩, hL0B⟩, hL0A⟩, hL2A⟩, hL2B⟩, hcl2A⟩, hcl2B⟩, hu4u3⟩, hu4w03⟩ := haG
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
    rw [eval_clearedUpperEval 2 hz.A011_deg a (fun k _ ↦ haA k)] at hcl2A
    rw [eval_clearedUpperEval 2 hz.B111_deg a (fun k _ ↦ haA k)] at hcl2B
    have hZ1 : lowerZ P id a 1 ≠ 0 := by
      rw [lowerZ_id_eq hMA]; exact div_ne_zero (neg_ne_zero.mpr (by simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hB1))
        (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1)
    have h3 := hz.hEq 3 (Or.inl rfl) a he01 hw0 he12 hL0B hL0A hL2A (fun m _ _ ↦ haA m) hZ1
    have h4 := hz.hEq 4 (Or.inr rfl) a he01 hw0 he12 hL0B hL0A hL2A (fun m _ _ ↦ haA m) hZ1
    rw [hf10, hg01_0, ha111_0, map_zero] at h3 h4
    have hfac1 : eval (a ∘ lowerInitSub 0) (A110 P) ^ 2 * eval (upperProf P a 2) (B111 P) *
        eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 2) (A011 P) * eval (a ∘ lowerInitSub 2) (B111 P) *
        (eval (upperProf P a 3) (f01 P) * eval (upperProf P a 4) (g10 P) -
          eval (upperProf P a 4) (f01 P) * eval (upperProf P a 3) (g10 P)) = 0 := by
      linear_combination - eval (a ∘ lowerInitSub 0) (A110 P) * eval (upperProf P a 2) (B111 P) *
        eval (a ∘ lowerInitSub 2) (A011 P) * (eval (upperProf P a 3) (g10 P) * h4 - eval (upperProf P a 4) (g10 P) * h3)
    have hfg := (mul_eq_zero.mp hfac1).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hL0A) (right_ne_zero_of_mul hcl2B)) hL2A)
        (right_ne_zero_of_mul hcl2A)) hL2B)
    rw [hf01_h_eq, hg10_h_eq] at hfg
    simp only [map_mul, eval_X,
      upperProf_eq_of_lt_eq P a 3 u3SubB w0V (by decide) (by decide),
      upperProf_eq_of_lt_eq P a 3 w03SubB e12V (by decide) (by decide),
      upperProf_of_lt P a 4 u3SubB (by decide), upperProf_of_lt P a 4 w03SubB (by decide)] at hfg
    have hfac2 : a w0V * a e12V * a ⟨Fin.insertNth 4 true u3SubB.1, by decide⟩ *
        a ⟨Fin.insertNth 4 true w03SubB.1, by decide⟩ *
        (eval (upperProf P a 3) f01_h * eval (upperProf P a 4) g10_h -
          eval (upperProf P a 4) f01_h * eval (upperProf P a 3) g10_h) = 0 := by linear_combination hfg
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac2).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hw0 he12) hu4u3) hu4w03))
  -- Steps (i)–(ii): `pairWronskian f01_h g10_h v = 0` for `v ∈ {bSubB, u0SubB, u2SubB, w02SubB}`!
  have hW_4vars : ∀ v ∈ ([bSubB, u0SubB, u2SubB, w02SubB] : List NonTop4), pairWronskian f01_h g10_h v = 0 := by
    -- First free `Z_4` in **(4B2-5a)** using `v_sw := lowerInitSub 4 u3SubB` + `poly_eq_zero_of_eval_zero_outside`!
    let v_sw : InitialVertex 4 := lowerInitSub 4 u3SubB
    have hv_sw_W : rename (lowerInitSub 4) (wronskianSub P u3SubB) ≠ 0 :=
      rename_lowerInitSub_ne_zero 4 (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hMA u3SubB)
    have h5a_z (a : InitialData 4 K) (hW : eval (a ∘ lowerInitSub 4) (wronskianSub P u3SubB) ≠ 0) (z : K) :
        eval (update (upperProf P a 1) (w3Sub 3) z) f01_h * eval (update (upperProf P a 2) (w3Sub 3) z) g10_h =
          eval (update (upperProf P a 2) (w3Sub 3) z) f01_h * eval (update (upperProf P a 1) (w3Sub 3) z) g10_h := by
      -- For `r ∈ {1, 2}` and `Q ∈ {f01_h, g10_h}`, `eval (update (upperProf P a r) y₃ z) Q = q0 + z * q1`
      -- where `q0 = eval (upperProf P a r) (ez y₃ Q)`, `q1 = eval (upperProf P a r) (pd y₃ Q)` are 100% direct!
      set f0_1 := eval (upperProf P a 1) (evalZeroVar (w3Sub 3) f01_h)
      set f1_1 := eval (upperProf P a 1) (pderiv (w3Sub 3) f01_h)
      set g0_1 := eval (upperProf P a 1) (evalZeroVar (w3Sub 3) g10_h)
      set g1_1 := eval (upperProf P a 1) (pderiv (w3Sub 3) g10_h)
      set f0_2 := eval (upperProf P a 2) (evalZeroVar (w3Sub 3) f01_h)
      set f1_2 := eval (upperProf P a 2) (pderiv (w3Sub 3) f01_h)
      set g0_2 := eval (upperProf P a 2) (evalZeroVar (w3Sub 3) g10_h)
      set g1_2 := eval (upperProf P a 2) (pderiv (w3Sub 3) g10_h)
      let Qz : Polynomial K :=
        (Polynomial.C f0_1 + Polynomial.C f1_1 * Polynomial.X) * (Polynomial.C g0_2 + Polynomial.C g1_2 * Polynomial.X) -
        (Polynomial.C f0_2 + Polynomial.C f1_2 * Polynomial.X) * (Polynomial.C g0_1 + Polynomial.C g1_1 * Polynomial.X)
      have hdir_ind (r : Fin 5) (hr : r = 1 ∨ r = 2) (Q : MvPolynomial NonTop4 K)
          (hQy : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w3Sub 3 ∉ Q.vars) (t : K) :
          eval (upperProf P (update a v_sw t) r) Q = eval (upperProf P a r) Q :=
        eval_upperProf_update_indep hMA r v_sw Q
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by rcases hr with rfl | rfl <;> decide) u hw)
          (fun m _ hmem ↦ by
            exfalso; rcases upSlot_mem_w3Sub r m with h0 | h1 | h2 | h3
            · exact hQy.1 (h0 ▸ hmem)
            · exact hQy.2.1 (h1 ▸ hmem)
            · exact hQy.2.2.1 (h2 ▸ hmem)
            · exact hQy.2.2.2 (h3 ▸ hmem)) a t
      set a0 := eval (a ∘ lowerInitSub 4) (evalZeroVar u3SubB (topASub P))
      set a1 := eval (a ∘ lowerInitSub 4) (pderiv u3SubB (topASub P))
      set b0 := eval (a ∘ lowerInitSub 4) (evalZeroVar u3SubB (topBSub P))
      set b1 := eval (a ∘ lowerInitSub 4) (pderiv u3SubB (topBSub P))
      have hdet : b1 * a0 - b0 * a1 ≠ 0 := by
        have hW_eq : eval (a ∘ lowerInitSub 4) (wronskianSub P u3SubB) = -(b1 * a0 - b0 * a1) := by
          have h1 : wronskianSub P u3SubB = -pairWronskian (topBSub P) (topASub P) u3SubB := by
            unfold wronskianSub pairWronskian; ring
          rw [h1, map_neg, pairWronskian_eq_pderiv_evalZeroVar (degreeOf_topBSub_le_one hMA u3SubB) (degreeOf_topASub_le_one hMA u3SubB)]
          simp only [map_sub, map_mul]; dsimp only [a0, a1, b0, b1]
        exact neg_ne_zero.mp (hW_eq ▸ hW)
      have hQz : Qz = 0 := by
        refine poly_eq_zero_of_eval_mobius_eq_zero Qz hdet fun t hda ↦ ?_
        set at_ := update a v_sw t
        have hat_A4_val : eval at_ (lowerA4 (polyFn P) 4) = a0 + a1 * t := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename,
            comp_update_lowerInitSub_eq 4 v_sw u3SubB rfl a t,
            eval_update_linear (degreeOf_topASub_le_one hMA u3SubB)]
          dsimp only [a0, a1]; ring
        have hat_B4_val : eval at_ (lowerB4 (polyFn P) 4) = b0 + b1 * t := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename,
            comp_update_lowerInitSub_eq 4 v_sw u3SubB rfl a t,
            eval_update_linear (degreeOf_topBSub_le_one hMA u3SubB)]
          dsimp only [b0, b1]; ring
        have hat_A4 : eval at_ (lowerA4 (polyFn P) 4) ≠ 0 := by rw [hat_A4_val]; exact hda
        have hZ4_t (r : Fin 5) (hr : r = 1 ∨ r = 2) : upperProf P at_ r (w3Sub 3) = -(b0 + b1 * t) / (a0 + a1 * t) := by
          have hup : upSlot r 4 = w3Sub 3 := by rcases hr with rfl | rfl <;> decide
          have hr4 : (4 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
          rw [← hup, upperProf_upSlot P at_ hr4]; unfold lowerZ; simp [hat_A4_val, hat_B4_val]
        have hev_t (r : Fin 5) (hr : r = 1 ∨ r = 2) (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
            (hQ012 : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars) :
            eval (upperProf P at_ r) Q = eval (upperProf P a r) (evalZeroVar (w3Sub 3) Q) +
              (-(b0 + b1 * t) / (a0 + a1 * t)) * eval (upperProf P a r) (pderiv (w3Sub 3) Q) := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 3))]
          simp only [map_add, map_mul, eval_X, hZ4_t r hr]
          dsimp only [at_]
          rw [hdir_ind r hr _ ⟨notMem_vars_ez_of_notMem _ _ _ hQ012.1, notMem_vars_ez_of_notMem _ _ _ hQ012.2.1,
                notMem_vars_ez_of_notMem _ _ _ hQ012.2.2, notMem_vars_evalZeroVar _ _⟩ t,
              hdir_ind r hr _ ⟨notMem_vars_pd_of_notMem _ _ _ hQ012.1, notMem_vars_pd_of_notMem _ _ _ hQ012.2.1,
                notMem_vars_pd_of_notMem _ _ _ hQ012.2.2, notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 3))⟩ t]; ring
        have h0 := h5a at_ hat_A4
        rw [hev_t 1 (Or.inl rfl) f01_h hf01_h_deg ⟨hf01_h_dead.1, hf01_h_dead.2.1, hf01_h_dead.2.2.1⟩,
          hev_t 2 (Or.inr rfl) g10_h hg10_h_deg ⟨hg10_h_dead.1, hg10_h_dead.2.1, hg10_h_dead.2.2.1⟩,
          hev_t 2 (Or.inr rfl) f01_h hf01_h_deg ⟨hf01_h_dead.1, hf01_h_dead.2.1, hf01_h_dead.2.2.1⟩,
          hev_t 1 (Or.inl rfl) g10_h hg10_h_deg ⟨hg10_h_dead.1, hg10_h_dead.2.1, hg10_h_dead.2.2.1⟩] at h0
        simp only [Qz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [f0_1, f1_1, g0_1, g1_1, f0_2, f1_2, g0_2, g1_2]; linear_combination h0
      have h0 := congrArg (fun p : Polynomial K ↦ p.eval z) hQz
      simp only [Qz, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X] at h0
      have hev_z (r : Fin 5) (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
          eval (update (upperProf P a r) (w3Sub 3) z) Q =
            eval (upperProf P a r) (evalZeroVar (w3Sub 3) Q) + z * eval (upperProf P a r) (pderiv (w3Sub 3) Q) :=
        eval_update_linear (hQd (w3Sub 3)) _ _
      rw [hev_z 1 f01_h hf01_h_deg, hev_z 2 g10_h hg10_h_deg, hev_z 2 f01_h hf01_h_deg, hev_z 1 g10_h hg10_h_deg]
      dsimp only [f0_1, f1_1, g0_1, g1_1, f0_2, f1_2, g0_2, g1_2] at h0
      exact sub_eq_zero.mp (by linear_combination h0)
    -- Now vary `ev = U₁.v` (absent from `U₂`!) for each `v ∈ {bSubB, u0SubB, u2SubB, w02SubB}`!
    intro v hv
    have hv_lt : Cube.weight (Fin.insertNth 1 true v.1) < 4 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> decide
    let ev : InitialVertex 4 := ⟨Fin.insertNth 1 true v.1, hv_lt⟩
    have hev_bit2 : ev.1 2 = false := by
      dsimp only [ev]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> decide
    -- Show `pairWronskian f01_h g10_h v = 0` via `eq_zero_of_eval_upperProf_zero` on `U_1`:
    let H := rename (lowerInitSub 4) (wronskianSub P u3SubB) * clearedUpperEval4 P 2 g10_h
    have hH : H ≠ 0 := mul_ne_zero hv_sw_W (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4)
      hg10_h_deg hg10_h_ne hg10_h_dead.1 hg10_h_dead.2.1 hg10_h_dead.2.2.1)
    refine eq_zero_of_eval_upperProf_zero hz.cand 1 (pairWronskian f01_h g10_h v) H hH fun a haH haA ↦ ?_
    simp only [H, map_mul, eval_rename, mul_ne_zero_iff] at haH
    obtain ⟨hW_a, hcl2⟩ := haH
    rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_h_deg hg10_h_dead.1 hg10_h_dead.2.1 hg10_h_dead.2.2.1 a (haA 4)] at hcl2
    have hg2_ne : eval (upperProf P a 2) g10_h ≠ 0 := right_ne_zero_of_mul hcl2
    -- Pick `t₂ ≠ a ev` where `rename (lowerInitSub 4) (wronskianSub P u3SubB)` is still nonzero at `update a ev t₂`:
    let q_t : Polynomial K := MvPolynomial.aeval (fun w ↦ if w = ev then Polynomial.X else Polynomial.C (a w))
      (rename (lowerInitSub 4) (wronskianSub P u3SubB))
    have hq_ev : ∀ t : K, q_t.eval t = eval (update a ev t ∘ lowerInitSub 4) (wronskianSub P u3SubB) := fun t ↦ by
      dsimp only [q_t]
      rw [← eval_rename, MvPolynomial.aeval_def]
      change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C _ _) = _
      rw [MvPolynomial.hom_eval₂]
      have hf : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := RingHom.ext fun x ↦ by simp
      have hg : (fun w ↦ (Polynomial.evalRingHom t) (if w = ev then Polynomial.X else Polynomial.C (a w))) =
          update a ev t := funext fun w ↦ by by_cases hw : w = ev <;> simp [hw]
      rw [hf, hg]; rfl
    have hq_ne : q_t ≠ 0 := fun h0 ↦ by
      have := hq_ev (a ev); rw [h0, Polynomial.eval_zero, update_eq_self] at this; exact hW_a this.symm
    let p_t : Polynomial K := (Polynomial.X - Polynomial.C (a ev)) * q_t
    obtain ⟨t₂, ht₂⟩ : ∃ t₂ : K, p_t.eval t₂ ≠ 0 := by
      by_contra hall; push Not at hall
      exact (mul_ne_zero (Polynomial.X_sub_C_ne_zero (a ev)) hq_ne)
        (Polynomial.funext fun x ↦ by rw [Polynomial.eval_zero]; exact hall x)
    simp only [p_t, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_ne_zero_iff] at ht₂
    have hne : a ev ≠ t₂ := Ne.symm (sub_ne_zero.mp ht₂.1)
    have hW_t2 : eval (update a ev t₂ ∘ lowerInitSub 4) (wronskianSub P u3SubB) ≠ 0 := by rw [← hq_ev t₂]; exact ht₂.2
    set z0 : K := upperProf P a 1 (w3Sub 3)
    have hz0_eq : upperProf P a 2 (w3Sub 3) = z0 := by
      dsimp only [z0]
      have h1 : upperProf P a 1 (w3Sub 3) = lowerZ P id a 4 := by
        rw [← show upSlot 1 4 = w3Sub 3 by decide]; exact upperProf_upSlot P a (by decide : (4 : Fin 5) ≠ 1)
      have h2 : upperProf P a 2 (w3Sub 3) = lowerZ P id a 4 := by
        rw [← show upSlot 2 4 = w3Sub 3 by decide]; exact upperProf_upSlot P a (by decide : (4 : Fin 5) ≠ 2)
      rw [h1, h2]
    have h1 := h5a_z a hW_a z0
    have h2 := h5a_z (update a ev t₂) hW_t2 z0
    -- For `Q ∈ {f01_h, g10_h}`: `update (upperProf P (update a ev t₂) 2) y₃ z0` agrees on `Q.vars` with `upperProf P a 2`!
    have hU2_eq (Q : MvPolynomial NonTop4 K) (hQ012 : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars) :
        eval (update (upperProf P (update a ev t₂) 2) (w3Sub 3) z0) Q = eval (upperProf P a 2) Q := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hu3 : u = w3Sub 3
      · subst hu3; rw [update_self, hz0_eq]
      · rw [Function.update_of_ne hu3]
        have hu_lt : Cube.weight (Fin.insertNth 2 true u.1) < 4 := by
          have hclosed : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
              Cube.weight (Fin.insertNth 2 true x.1) < 4 := by decide
          exact hclosed u (fun h ↦ hQ012.1 (h ▸ hu)) (fun h ↦ hQ012.2.1 (h ▸ hu)) (fun h ↦ hQ012.2.2 (h ▸ hu)) hu3
        rw [upperProf_of_lt P _ 2 u hu_lt, upperProf_of_lt P _ 2 u hu_lt]
        exact Function.update_of_ne (upper_dir_ne_of_bit_false hev_bit2 u hu_lt) t₂ a
    -- And on `U_1`: `update (upperProf P (update a ev t₂) 1) y₃ z0` agrees on `Q.vars` with `update (upperProf P a 1) v t₂`!
    have hU1_eq (Q : MvPolynomial NonTop4 K) (hQ012 : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars) :
        eval (update (upperProf P (update a ev t₂) 1) (w3Sub 3) z0) Q = eval (update (upperProf P a 1) v t₂) Q := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hu3 : u = w3Sub 3
      · subst hu3
        have hv_ne3 : w3Sub 3 ≠ v := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl | rfl | rfl <;> decide
        rw [update_self, Function.update_of_ne hv_ne3]
      · rw [Function.update_of_ne hu3]
        have hu_lt : Cube.weight (Fin.insertNth 1 true u.1) < 4 := by
          have hclosed : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
              Cube.weight (Fin.insertNth 1 true x.1) < 4 := by decide
          exact hclosed u (fun h ↦ hQ012.1 (h ▸ hu)) (fun h ↦ hQ012.2.1 (h ▸ hu)) (fun h ↦ hQ012.2.2 (h ▸ hu)) hu3
        rw [upperProf_of_lt P _ 1 u hu_lt]
        by_cases huv : u = v
        · subst huv; dsimp only [ev]; rw [update_self, update_self]
        · rw [Function.update_of_ne huv, upperProf_of_lt P a 1 u hu_lt]
          refine Function.update_of_ne (fun heq ↦ huv ?_) t₂ a
          exact Subtype.ext (insertNth_bool_injective 1 true (congrArg Subtype.val heq))
    have h1' : eval (upperProf P a 1) f01_h * eval (upperProf P a 2) g10_h =
        eval (upperProf P a 2) f01_h * eval (upperProf P a 1) g10_h := by
      rwa [show update (upperProf P a 1) (w3Sub 3) z0 = upperProf P a 1 from update_eq_self _ _,
        show update (upperProf P a 2) (w3Sub 3) z0 = upperProf P a 2 from by rw [← hz0_eq]; exact update_eq_self _ _] at h1
    rw [hU1_eq f01_h ⟨hf01_h_dead.1, hf01_h_dead.2.1, hf01_h_dead.2.2.1⟩,
      hU2_eq g10_h ⟨hg10_h_dead.1, hg10_h_dead.2.1, hg10_h_dead.2.2.1⟩,
      hU2_eq f01_h ⟨hf01_h_dead.1, hf01_h_dead.2.1, hf01_h_dead.2.2.1⟩,
      hU1_eq g10_h ⟨hg10_h_dead.1, hg10_h_dead.2.1, hg10_h_dead.2.2.1⟩] at h2
    have hself : update (upperProf P a 1) v (a ev) = upperProf P a 1 := by
      have hve : upperProf P a 1 v = a ev := upperProf_of_lt P a 1 v hv_lt
      rw [← hve, update_eq_self]
    have hcross : eval (update (upperProf P a 1) v (a ev)) f01_h * eval (update (upperProf P a 1) v t₂) g10_h =
        eval (update (upperProf P a 1) v t₂) f01_h * eval (update (upperProf P a 1) v (a ev)) g10_h := by
      rw [hself]
      have hfac : eval (upperProf P a 2) g10_h *
          (eval (upperProf P a 1) f01_h * eval (update (upperProf P a 1) v t₂) g10_h -
            eval (update (upperProf P a 1) v t₂) f01_h * eval (upperProf P a 1) g10_h) = 0 := by
        linear_combination eval (update (upperProf P a 1) v t₂) g10_h * h1' - eval (upperProf P a 1) g10_h * h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hg2_ne)
    exact eval_pairWronskian_eq_zero_of_two_points (hf01_h_deg v) (hg10_h_deg v) (upperProf P a 1) hne hcross
  -- Steps (iii)–(iv): Strip `{b, u₀, u₂, w₀₂}`, kill `W_{y₃}`, strip `y₃`, kill `{u₁, w₀₁, w₁₂}` → `f01 = C c * g10`!
  obtain ⟨fS, gS, hfSd, hgSd, hgSne, hfSsub, hgSsub, hSdead, hSrel⟩ :=
    exists_reduced_ratio_of_dead_vars hf01_h_deg hg10_h_deg hg10_h_ne [bSubB, u0SubB, u2SubB, w02SubB] hW_4vars
  have hS_vars (Q : MvPolynomial NonTop4 K) (hQsub : Q.vars ⊆ f01_h.vars ∨ Q.vars ⊆ g10_h.vars)
      (hQ4 : ∀ v ∈ ([bSubB, u0SubB, u2SubB, w02SubB] : List NonTop4), v ∉ Q.vars) :
      ∀ u ∈ Q.vars, u = u1SubB ∨ u = w01SubB ∨ u = w12SubB ∨ u = w3Sub 3 := fun u hu ↦ by
    have h7 : u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w3Sub 2 ∧ u ≠ w23SubB ∧ u ≠ w13SubB ∧ u ≠ u3SubB ∧ u ≠ w03SubB :=
      hQsub.elim
        (fun hs ↦ ⟨fun h ↦ hf01_h_dead.1 (hs (h ▸ hu)), fun h ↦ hf01_h_dead.2.1 (hs (h ▸ hu)),
          fun h ↦ hf01_h_dead.2.2.1 (hs (h ▸ hu)), fun h ↦ hf01_h_dead.2.2.2.1 (hs (h ▸ hu)),
          fun h ↦ hf01_h_dead.2.2.2.2.1 (hs (h ▸ hu)), fun h ↦ hf01_h_dead.2.2.2.2.2.1 (hs (h ▸ hu)),
          fun h ↦ hf01_h_dead.2.2.2.2.2.2 (hs (h ▸ hu))⟩)
        (fun hs ↦ ⟨fun h ↦ hg10_h_dead.1 (hs (h ▸ hu)), fun h ↦ hg10_h_dead.2.1 (hs (h ▸ hu)),
          fun h ↦ hg10_h_dead.2.2.1 (hs (h ▸ hu)), fun h ↦ hg10_h_dead.2.2.2.1 (hs (h ▸ hu)),
          fun h ↦ hg10_h_dead.2.2.2.2.1 (hs (h ▸ hu)), fun h ↦ hg10_h_dead.2.2.2.2.2.1 (hs (h ▸ hu)),
          fun h ↦ hg10_h_dead.2.2.2.2.2.2 (hs (h ▸ hu))⟩)
    have h4 : u ≠ bSubB ∧ u ≠ u0SubB ∧ u ≠ u2SubB ∧ u ≠ w02SubB :=
      ⟨fun h ↦ hQ4 bSubB (by simp) (h ▸ hu), fun h ↦ hQ4 u0SubB (by simp) (h ▸ hu),
       fun h ↦ hQ4 u2SubB (by simp) (h ▸ hu), fun h ↦ hQ4 w02SubB (by simp) (h ▸ hu)⟩
    have hclosed : ∀ x : NonTop4, x ∈ ([w3Sub 0, w3Sub 1, w3Sub 2, w23SubB, w13SubB, u3SubB, w03SubB,
        bSubB, u0SubB, u2SubB, w02SubB, u1SubB, w01SubB, w12SubB, w3Sub 3] : List NonTop4) := by decide
    have hmem := hclosed u
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact absurd h h7.1
    · exact absurd h h7.2.1
    · exact absurd h h7.2.2.1
    · exact absurd h h7.2.2.2.1
    · exact absurd h h7.2.2.2.2.1
    · exact absurd h h7.2.2.2.2.2.1
    · exact absurd h h7.2.2.2.2.2.2
    · exact absurd h h4.1
    · exact absurd h h4.2.1
    · exact absurd h h4.2.2.1
    · exact absurd h h4.2.2.2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hfS_only := hS_vars fS (Or.inl hfSsub) (fun v hv ↦ (hSdead v hv).1)
  have hgS_only := hS_vars gS (Or.inr hgSsub) (fun v hv ↦ (hSdead v hv).2)
  have h5b_S : ∀ a : InitialData 4 K, eval a (G5b * clearedUpperEval P 3 g10_h * clearedUpperEval P 4 g10_h) ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      eval (upperProf P a 3) fS * eval (upperProf P a 4) gS =
        eval (upperProf P a 4) fS * eval (upperProf P a 3) gS := by
    intro a haG haA
    simp only [map_mul, mul_ne_zero_iff] at haG
    obtain ⟨⟨haG5b, hcl3⟩, hcl4⟩ := haG
    rw [eval_clearedUpperEval 3 hg10_h_deg a (fun k _ ↦ haA k)] at hcl3
    rw [eval_clearedUpperEval 4 hg10_h_deg a (fun k _ ↦ haA k)] at hcl4
    have h0 := h5b a haG5b
    have hr3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hSrel
    have hr4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hSrel
    simp only [map_mul] at hr3 hr4
    have hfac : eval (upperProf P a 3) g10_h * eval (upperProf P a 4) g10_h *
        (eval (upperProf P a 3) fS * eval (upperProf P a 4) gS -
          eval (upperProf P a 4) fS * eval (upperProf P a 3) gS) = 0 := by
      linear_combination eval (upperProf P a 3) gS * eval (upperProf P a 4) gS * h0 -
        eval (upperProf P a 4) g10_h * eval (upperProf P a 4) gS * hr3 +
        eval (upperProf P a 3) g10_h * eval (upperProf P a 3) gS * hr4
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (right_ne_zero_of_mul hcl3) (right_ne_zero_of_mul hcl4)))
  let G5bS := G5b * clearedUpperEval P 3 g10_h * clearedUpperEval P 4 g10_h * clearedUpperEval P 4 gS
  have hG5bS : G5bS ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hG5b (clearedUpperEval_ne_zero hz.cand 3 hg10_h_deg hg10_h_ne))
    (clearedUpperEval_ne_zero hz.cand 4 hg10_h_deg hg10_h_ne)) (clearedUpperEval_ne_zero hz.cand 4 hgSd hgSne)
  -- Kill `W_{y₃}(fS, gS) = 0` via `v_sw = lowerInitSub 4 u3SubB` on `U_3`:
  have hWy3_S : pairWronskian fS gS (w3Sub 3) = 0 := by
    have hup : upSlot 3 4 = w3Sub 3 := by decide
    rw [← hup]
    refine pairWronskian_eq_zero_of_solo_solved_upper hz.cand 3 4 (by decide) (lowerInitSub 4 u3SubB) u3SubB rfl
      (hfSd _) (hgSd _)
      (fun u hu hw ↦ by
        intro hc; have hval := congrArg Subtype.val hc; dsimp only at hval
        rcases hfS_only u hu with rfl | rfl | rfl | rfl
        · exact absurd hval (by decide)
        · exact absurd hval (by decide)
        · exact absurd hval (by decide)
        · exact absurd hw (by decide))
      (fun u hu hw ↦ by
        intro hc; have hval := congrArg Subtype.val hc; dsimp only at hval
        rcases hgS_only u hu with rfl | rfl | rfl | rfl
        · exact absurd hval (by decide)
        · exact absurd hval (by decide)
        · exact absurd hval (by decide)
        · exact absurd hw (by decide))
      (fun m hm3 hm4 hmem ↦ by
        have hc := (by decide : ∀ k : Fin 5, k ≠ 3 → k ≠ 4 → upSlot 3 k ≠ u1SubB ∧ upSlot 3 k ≠ w01SubB ∧ upSlot 3 k ≠ w12SubB ∧ upSlot 3 k ≠ w3Sub 3) m hm3 hm4
        rcases hfS_only _ hmem with h1 | h2 | h3 | h4
        · exact absurd h1 hc.1
        · exact absurd h2 hc.2.1
        · exact absurd h3 hc.2.2.1
        · exact absurd h4 hc.2.2.2)
      (fun m hm3 hm4 hmem ↦ by
        have hc := (by decide : ∀ k : Fin 5, k ≠ 3 → k ≠ 4 → upSlot 3 k ≠ u1SubB ∧ upSlot 3 k ≠ w01SubB ∧ upSlot 3 k ≠ w12SubB ∧ upSlot 3 k ≠ w3Sub 3) m hm3 hm4
        rcases hgS_only _ hmem with h1 | h2 | h3 | h4
        · exact absurd h1 hc.1
        · exact absurd h2 hc.2.1
        · exact absurd h3 hc.2.2.1
        · exact absurd h4 hc.2.2.2)
      G5bS hG5bS
      (fun a ↦ eval (upperProf P a 4) gS) (fun a ↦ eval (upperProf P a 4) fS)
      (fun a haG haA ↦ by
        rw [map_mul] at haG; have hcl := right_ne_zero_of_mul haG
        rw [eval_clearedUpperEval 4 hgSd a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
      (fun a t ↦ eval_upperProf_update_indep hMA 4 (lowerInitSub 4 u3SubB) gS
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : (lowerInitSub 4 u3SubB).1 4 = false) u hw)
        (fun m hm4 hmem ↦ by
          by_cases hm3 : m = 3
          · subst hm3; decide
          · exfalso
            have hc := (by decide : ∀ k : Fin 5, k ≠ 4 → k ≠ 3 → upSlot 4 k ≠ u1SubB ∧ upSlot 4 k ≠ w01SubB ∧ upSlot 4 k ≠ w12SubB ∧ upSlot 4 k ≠ w3Sub 3) m hm4 hm3
            rcases hgS_only _ hmem with h1 | h2 | h3 | h4
            · exact hc.1 h1
            · exact hc.2.1 h2
            · exact hc.2.2.1 h3
            · exact hc.2.2.2 h4) a t)
      (fun a t ↦ eval_upperProf_update_indep hMA 4 (lowerInitSub 4 u3SubB) fS
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : (lowerInitSub 4 u3SubB).1 4 = false) u hw)
        (fun m hm4 hmem ↦ by
          by_cases hm3 : m = 3
          · subst hm3; decide
          · exfalso
            have hc := (by decide : ∀ k : Fin 5, k ≠ 4 → k ≠ 3 → upSlot 4 k ≠ u1SubB ∧ upSlot 4 k ≠ w01SubB ∧ upSlot 4 k ≠ w12SubB ∧ upSlot 4 k ≠ w3Sub 3) m hm4 hm3
            rcases hfS_only _ hmem with h1 | h2 | h3 | h4
            · exact hc.1 h1
            · exact hc.2.1 h2
            · exact hc.2.2.1 h3
            · exact hc.2.2.2 h4) a t)
      (fun a haG haA ↦ by rw [map_mul] at haG; linear_combination h5b_S a (left_ne_zero_of_mul haG) haA)
  -- Strip `y₃` from `(fS, gS)` → `(fT, gT)` on `{u₁, w₀₁, w₁₂}`, kill all Wronskians, deduce `f01 = C c * g10`!
  obtain ⟨fT, gT, hfTd, hgTd, hgTne, hfTsub, hgTsub, hTdead, hTrel⟩ :=
    exists_reduced_ratio_of_dead_vars hfSd hgSd hgSne [w3Sub 3]
      (fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact hWy3_S)
  have hfT_only : ∀ u ∈ fT.vars, u = u1SubB ∨ u = w01SubB ∨ u = w12SubB := fun u hu ↦ by
    rcases hfS_only u (hfTsub hu) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hu) (hTdead (w3Sub 3) (by simp)).1
  have hgT_only : ∀ u ∈ gT.vars, u = u1SubB ∨ u = w01SubB ∨ u = w12SubB := fun u hu ↦ by
    rcases hgS_only u (hgTsub hu) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact absurd (h ▸ hu) (hTdead (w3Sub 3) (by simp)).2
  have hWT_all : ∀ v : NonTop4, pairWronskian fT gT v = 0 := fun v ↦ by
    by_cases hv : v ∈ fT.vars ∨ v ∈ gT.vars
    · have hv3 : v = u1SubB ∨ v = w01SubB ∨ v = w12SubB := hv.elim (hfT_only v) (hgT_only v)
      have hv_lt : Cube.weight (Fin.insertNth 3 true v.1) < 4 := by rcases hv3 with rfl | rfl | rfl <;> decide
      let ev : InitialVertex 4 := ⟨Fin.insertNth 3 true v.1, hv_lt⟩
      have hev_bit4 : ev.1 4 = false := by dsimp only [ev]; rcases hv3 with rfl | rfl | rfl <;> decide
      let GT := G5bS * clearedUpperEval P 3 gS * clearedUpperEval P 4 gT
      have hGT : GT ≠ 0 := mul_ne_zero (mul_ne_zero hG5bS (clearedUpperEval_ne_zero hz.cand 3 hgSd hgSne))
        (clearedUpperEval_ne_zero hz.cand 4 hgTd hgTne)
      refine pairWronskian_eq_zero_of_solo_direct_upper hz.cand 3 ev v hv_lt rfl (hfTd v) (hgTd v)
        (fun m _ hmem ↦ by
          have hc := (by decide : ∀ k : Fin 5, upSlot 3 k ≠ u1SubB ∧ upSlot 3 k ≠ w01SubB ∧ upSlot 3 k ≠ w12SubB) m
          rcases hfT_only _ hmem with h1 | h2 | h3
          · exact absurd h1 hc.1
          · exact absurd h2 hc.2.1
          · exact absurd h3 hc.2.2)
        (fun m _ hmem ↦ by
          have hc := (by decide : ∀ k : Fin 5, upSlot 3 k ≠ u1SubB ∧ upSlot 3 k ≠ w01SubB ∧ upSlot 3 k ≠ w12SubB) m
          rcases hgT_only _ hmem with h1 | h2 | h3
          · exact absurd h1 hc.1
          · exact absurd h2 hc.2.1
          · exact absurd h3 hc.2.2)
        GT hGT
        (fun a ↦ eval (upperProf P a 4) gT) (fun a ↦ eval (upperProf P a 4) fT)
        (fun a haG haA ↦ by
          rw [map_mul] at haG; have hcl := right_ne_zero_of_mul haG
          rw [eval_clearedUpperEval 4 hgTd a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
        (fun a t ↦ eval_upperProf_update_indep hMA 4 ev gT
          (fun u _ hw ↦ upper_dir_ne_of_bit_false hev_bit4 u hw)
          (fun m _ hmem ↦ by
            have hc := (by decide : ∀ k : Fin 5, upSlot 4 k ≠ u1SubB ∧ upSlot 4 k ≠ w01SubB ∧ upSlot 4 k ≠ w12SubB) m
            rcases hgT_only _ hmem with h1 | h2 | h3
            · exact absurd h1 hc.1
            · exact absurd h2 hc.2.1
            · exact absurd h3 hc.2.2) a t)
        (fun a t ↦ eval_upperProf_update_indep hMA 4 ev fT
          (fun u _ hw ↦ upper_dir_ne_of_bit_false hev_bit4 u hw)
          (fun m _ hmem ↦ by
            have hc := (by decide : ∀ k : Fin 5, upSlot 4 k ≠ u1SubB ∧ upSlot 4 k ≠ w01SubB ∧ upSlot 4 k ≠ w12SubB) m
            rcases hfT_only _ hmem with h1 | h2 | h3
            · exact absurd h1 hc.1
            · exact absurd h2 hc.2.1
            · exact absurd h3 hc.2.2) a t)
        (fun a haG haA ↦ by
          have haG1 : eval a (G5b * clearedUpperEval P 3 g10_h * clearedUpperEval P 4 g10_h) ≠ 0 := by
            dsimp only [GT, G5bS] at haG
            rw [map_mul, map_mul, map_mul] at haG
            exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
          simp only [GT, G5bS, map_mul, mul_ne_zero_iff] at haG
          have h0 := h5b_S a haG1 haA
          have hcl4S := haG.1.1.2; rw [eval_clearedUpperEval 4 hgSd a (fun k _ ↦ haA k)] at hcl4S
          have hcl3S := haG.1.2; rw [eval_clearedUpperEval 3 hgSd a (fun k _ ↦ haA k)] at hcl3S
          have hr3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hTrel
          have hr4 := congrArg (MvPolynomial.eval (upperProf P a 4)) hTrel
          simp only [map_mul] at hr3 hr4
          have hfac : eval (upperProf P a 3) gS * eval (upperProf P a 4) gS *
              (eval (upperProf P a 3) fT * eval (upperProf P a 4) gT -
                eval (upperProf P a 3) gT * eval (upperProf P a 4) fT) = 0 := by
            linear_combination eval (upperProf P a 3) gT * eval (upperProf P a 4) gT * h0 -
              eval (upperProf P a 4) gS * eval (upperProf P a 4) gT * hr3 +
              eval (upperProf P a 3) gS * eval (upperProf P a 3) gT * hr4
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
            (mul_ne_zero (right_ne_zero_of_mul hcl3S) (right_ne_zero_of_mul hcl4S))))
    · push Not at hv; exact pairWronskian_eq_zero_of_notMem hv.1 hv.2
  obtain ⟨c, hcT⟩ := ratio_const_of_all_pairWronskian_zero hfTd hgTd hgTne hWT_all
  have hf01_h_eq_c : f01_h = C c * g10_h := by
    have hfS_eq : fS = C c * gS := by
      have hfac : gT * (fS - C c * gS) = 0 := by linear_combination hTrel + gS * hcT
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hgTne)
    have hfac : gS * (f01_h - C c * g10_h) = 0 := by linear_combination hSrel + g10_h * hfS_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hgSne)
  have hf01_eq_c : f01 P = C c * g10 P := by rw [hf01_h_eq, hg10_h_eq, hf01_h_eq_c]; ring
  have hc_ne : c ≠ 0 := fun h0 ↦ hf01_ne (by rw [hf01_eq_c, h0, map_zero, zero_mul])
  exact ⟨c, hc_ne, hf01_eq_c⟩

set_option maxHeartbeats 800000 in
/-- **Subcase `4B-2`, Step 4b:** Prove `g10(L₂) B2'(L₃) = B2'(L₂) g10(L₃)` and `w₀₃ ∣ f₁₁` from `(hEq₃')`. -/
private theorem subcase_4B2_step4b [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) {c : K} (hc_ne : c ≠ 0) (hf01_eq_c : f01 P = C c * g10 P) :
    (rename (lowerInitSub 2) (g10 P) * rename (lowerInitSub 3) (f01 P + X w13SubB * f11 P) =
      rename (lowerInitSub 2) (f01 P + X w13SubB * f11 P) * rename (lowerInitSub 3) (g10 P)) ∧
    evalZeroVar w03SubB (f11 P) = 0 := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  obtain ⟨ha111_0, _, hg01_0, _, hg10_w03, _, _, hA110_y2, _⟩ := hz.subcase_4B2_steps123 hf10 hg10
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2), notMem_vars_evalZeroVar _ _⟩
  have hf11_dead : w3Sub 0 ∉ (f11 P).vars ∧ w3Sub 1 ∉ (f11 P).vars ∧ w3Sub 2 ∉ (f11 P).vars ∧ w23SubB ∉ (f11 P).vars ∧ w13SubB ∉ (f11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.B111_deg w13SubB))⟩
  have hg10_dead : w3Sub 0 ∉ (g10 P).vars ∧ w3Sub 1 ∉ (g10 P).vars ∧ w3Sub 2 ∉ (g10 P).vars ∧ w23SubB ∉ (g10 P).vars ∧ w13SubB ∉ (g10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_evalZeroVar _ _,
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg w13SubB))⟩
  have hg11_dead : w3Sub 0 ∉ (g11 P).vars ∧ w3Sub 1 ∉ (g11 P).vars ∧ w3Sub 2 ∉ (g11 P).vars ∧ w23SubB ∉ (g11 P).vars ∧ w13SubB ∉ (g11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB))⟩
  set B2' := f01 P + X w13SubB * f11 P
  have hB111_eq : B111 P = X (w3Sub 2) * B2' := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hf10] at h1
    linear_combination h1
  have hB2'_ne : B2' ≠ 0 := fun h0 ↦ hz.B111_ne (by rw [hB111_eq, h0, mul_zero])
  have hB2'_pd : pderiv (w3Sub 2) (B111 P) = B2' := by
    rw [hB111_eq, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
        rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
        · exact hf01_dead.2.2.1 h1
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
          · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
          · exact hf11_dead.2.2.1 h4)]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
  have hB2'_deg : ∀ v, B2'.degreeOf v ≤ 1 := by rw [← hB2'_pd]; exact deg_le_one_pd hz.B111_deg _
  have hB2'_dead : w3Sub 0 ∉ B2'.vars ∧ w3Sub 1 ∉ B2'.vars ∧ w3Sub 2 ∉ B2'.vars ∧ w23SubB ∉ B2'.vars := by
    rw [← hB2'_pd]
    exact ⟨notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1,
      notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2⟩
  have hA011_eq : A011 P = X w13SubB * (g10 P + X (w3Sub 2) * g11 P) := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero,
      show evalZeroVar w13SubB (pderiv (w3Sub 2) (A011 P)) = g01 P from rfl, hg01_0] at h1
    linear_combination h1
  -- Cancel `A110(L₀) * g10(U₃)` from `hEq3_of_A34`:
  have hrel_cl :
      rename (lowerInitSub 2) (A011 P) * clearedUpperEval34 P 2 (B111 P) +
        C c * clearedUpperEval34 P 2 (A011 P) * rename (lowerInitSub 2) (B111 P) = 0 := by
    let G := lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 * rename (lowerInitSub 0) (A110 P) * clearedUpperEval4 P 3 (g10 P)
    have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 3) (hA_ne 4)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
      (clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10 hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1)
    refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b G = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [G, map_mul, eval_rename, mul_ne_zero_iff] at hb
      obtain ⟨⟨⟨hbA3, hbA4⟩, hL0A⟩, hcl3⟩ := hb
      rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4] at hcl3
      have h0 := hz.hEq3_of_A34 b hbA3 hbA4
      rw [hf10, hg01_0, ha111_0, hf01_eq_c, map_zero, map_mul, eval_C] at h0
      have hfac : eval (b ∘ lowerInitSub 0) (A110 P) * eval (upperProf P b 3) (g10 P) *
          (eval (b ∘ lowerInitSub 2) (A011 P) * eval (upperProf P b 2) (B111 P) +
            c * eval (upperProf P b 2) (A011 P) * eval (b ∘ lowerInitSub 2) (B111 P)) = 0 := by linear_combination h0
      have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hL0A (right_ne_zero_of_mul hcl3))
      simp only [map_add, map_mul, eval_C, eval_rename,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b hbA3 hbA4,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 b hbA3 hbA4]
      linear_combination eval b (lowerA4 (polyFn P) 3) * eval b (lowerA4 (polyFn P) 4) * h1
  -- Extract `[e23V^1 e03V^1]` and `[e23V^1 e03V^2]` at generic `a` with `A(L₄) ≠ 0`!
  have hcoeff (a : InitialData 4 K) (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
      (c * a e13V * a w13_3V * a w23_3V * eval (upperProf P a 2) (g10 P) *
        (eval (a ∘ lowerInitSub 2) B2' * eval (a ∘ lowerInitSub 3) (g10 P) -
          eval (a ∘ lowerInitSub 3) B2' * eval (a ∘ lowerInitSub 2) (g10 P)) = 0) ∧
      (c * eval (a ∘ lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P)) * eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 2) (g10 P) -
        a w13_3V * a w23_3V * a e13V * eval (a ∘ lowerInitSub 2) (g10 P) * eval (a ∘ lowerInitSub 3) B2' *
          eval (upperProf P a 2) (f11 P) = 0) := by
    -- Evaluate `hrel_cl` at `update (update a e23V p) e03V q`: divide by `p * q`, set `p = 0`, linear in `q`!
    have hezA011 : evalZeroVar (w3Sub 2) (A011 P) = X w13SubB * g10 P := by
      rw [hA011_eq]; simp [evalZeroVar_X_self, evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
        evalZeroVar_eq_self_of_notMem hg10_dead.2.2.1]
    have hpdA011 : pderiv (w3Sub 2) (A011 P) = X w13SubB * g11 P := by
      rw [hA011_eq, Derivation.leibniz, pderiv_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
        map_add, pderiv_eq_zero_of_notMem_vars hg10_dead.2.2.1, Derivation.leibniz, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars hg11_dead.2.2.1]
      simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
    have hclB2 : clearedUpperEval34 P 2 (B111 P) = -lowerB4 (polyFn P) 3 * clearedUpperEval4 P 2 B2' := by
      unfold clearedUpperEval34
      have hez : evalZeroVar (w3Sub 2) (B111 P) = 0 := by rw [hB111_eq]; simp [evalZeroVar_X_self]
      rw [hez, hB2'_pd]; have h0 : clearedUpperEval4 P 2 (0 : MvPolynomial NonTop4 K) = 0 := by simp [clearedUpperEval4]
      rw [h0, mul_zero, zero_sub, neg_mul]
    have hlin := lin_coeffs_eq_zero_outside
      (c * a e13V * a w13_3V * a w23_3V * eval (upperProf P a 2) (g10 P) *
        (eval (a ∘ lowerInitSub 2) B2' * eval (a ∘ lowerInitSub 3) (g10 P) -
          eval (a ∘ lowerInitSub 3) B2' * eval (a ∘ lowerInitSub 2) (g10 P)))
      (c * eval (a ∘ lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P)) * eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 2) (g10 P) -
        a w13_3V * a w23_3V * a e13V * eval (a ∘ lowerInitSub 2) (g10 P) * eval (a ∘ lowerInitSub 3) B2' *
          eval (upperProf P a 2) (f11 P))
      Polynomial.X Polynomial.X_ne_zero fun q hq ↦ by
        have hq0 : q ≠ 0 := by simpa using hq
        -- For fixed `q ≠ 0`, evaluate `hrel_cl` at `update (update a e03V q) e23V p`, cancel `p`, set `p = 0`!
        have hp_lin := lin_coeffs_eq_zero_outside
          (q * (c * a e13V * a w13_3V * a w23_3V * eval (upperProf P a 2) (g10 P) *
            (eval (a ∘ lowerInitSub 2) B2' * eval (a ∘ lowerInitSub 3) (g10 P) -
              eval (a ∘ lowerInitSub 3) B2' * eval (a ∘ lowerInitSub 2) (g10 P)) +
            (c * eval (a ∘ lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P)) * eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 2) (g10 P) -
              a w13_3V * a w23_3V * a e13V * eval (a ∘ lowerInitSub 2) (g10 P) * eval (a ∘ lowerInitSub 3) B2' *
                eval (upperProf P a 2) (f11 P)) * q))
          (q * (-(a w13_3V * eval (a ∘ lowerInitSub 2) (g11 P) * (a w23_3V * a e13V * eval (a ∘ lowerInitSub 3) B2') *
              (c * eval (upperProf P a 2) (g10 P) + q * eval (upperProf P a 2) (f11 P))) +
            c * ((a w23_3V * a e13V * a w13_3V * eval (a ∘ lowerInitSub 3) (g11 P) +
                q * eval (a ∘ lowerInitSub 3) (pderiv (w3Sub 2) (A1 P))) * eval (upperProf P a 2) (g10 P) -
              q * a w23_3V * a e13V * eval (a ∘ lowerInitSub 3) B2' * eval (upperProf P a 2) (g11 P)) *
              eval (a ∘ lowerInitSub 2) B2'))
          Polynomial.X Polynomial.X_ne_zero fun p hp ↦ by
            have hp0 : p ≠ 0 := by simpa using hp
            set apq := update (update a e03V q) e23V p
            have hapq_A4 : eval apq (lowerA4 (polyFn P) 4) ≠ 0 := by
              rw [lowerA4_eq_rename_topASub hMA, eval_rename]
              dsimp only [apq]
              rw [comp_update_lower_of_bit_true 4 (by decide : e23V.1 4 = true),
                comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
              simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA4
            have hA4_eq : eval apq (lowerA4 (polyFn P) 4) = eval a (lowerA4 (polyFn P) 4) := by
              rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
              dsimp only [apq]
              rw [comp_update_lower_of_bit_true 4 (by decide : e23V.1 4 = true),
                comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
            have h0 := congrArg (MvPolynomial.eval apq) hrel_cl
            rw [hclB2] at h0
            have hL2A : eval (apq ∘ lowerInitSub 2) (A011 P) =
                a w13_3V * (eval (a ∘ lowerInitSub 2) (g10 P) + p * eval (a ∘ lowerInitSub 2) (g11 P)) := by
              dsimp only [apq]
              rw [comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide) _ p,
                comp_update_lower_of_bit_true 2 (by decide : e03V.1 2 = true), hA011_eq,
                map_mul, map_add, map_mul, eval_X, eval_X, update_self,
                Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
                show (a ∘ lowerInitSub 2) w13SubB = a w13_3V from congrArg a (by decide),
                eval_update_of_notMem hg10_dead.2.2.1, eval_update_of_notMem hg11_dead.2.2.1]
            have hL2B : eval (apq ∘ lowerInitSub 2) (B111 P) = p * eval (a ∘ lowerInitSub 2) B2' := by
              dsimp only [apq]
              rw [comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide) _ p,
                comp_update_lower_of_bit_true 2 (by decide : e03V.1 2 = true), hB111_eq,
                map_mul, eval_X, update_self, eval_update_of_notMem hB2'_dead.2.2.1]
            have hL3_pq : apq ∘ lowerInitSub 3 = update (update (a ∘ lowerInitSub 3) (w3Sub 0) q) (w3Sub 2) p := by
              dsimp only [apq]
              rw [comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) _ p,
                comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) a q]
            have hB3_pq : eval apq (lowerB4 (polyFn P) 3) = p * q * a w23_3V * a e13V * eval (a ∘ lowerInitSub 3) B2' := by
              rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hL3_pq, hz.B_eq, hz.B1_eq, hB111_eq]
              simp only [map_mul, eval_X, update_self,
                Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
                Function.update_of_ne (by decide : w23SubB ≠ w3Sub 2),
                Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
                Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
                Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
                eval_update_of_notMem hB2'_dead.2.2.1, eval_update_of_notMem hB2'_dead.1,
                show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
                show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide)]; ring
            have hA3_pq : eval apq (lowerA4 (polyFn P) 3) =
                a w23_3V * a e13V * a w13_3V * (eval (a ∘ lowerInitSub 3) (g10 P) + p * eval (a ∘ lowerInitSub 3) (g11 P)) +
                q * (eval (a ∘ lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P)) + p * eval (a ∘ lowerInitSub 3) (pderiv (w3Sub 2) (A1 P))) := by
              rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL3_pq, hz.A_eq, hz.A0_eq, hA011_eq]
              have hA1_dec : eval (update (update (a ∘ lowerInitSub 3) (w3Sub 0) q) (w3Sub 2) p) (A1 P) =
                  eval (a ∘ lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P)) +
                    p * eval (a ∘ lowerInitSub 3) (pderiv (w3Sub 2) (A1 P)) := by
                rw [eval_update_linear (deg_le_one_pd (degreeOf_topASub_le_one hMA) _ _),
                  eval_update_of_notMem (notMem_vars_ez_of_notMem _ _ _
                    (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))),
                  eval_update_of_notMem (notMem_vars_pd_of_notMem _ _ _
                    (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))))]
              simp only [map_add, map_mul, eval_X, update_self, hA1_dec,
                Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
                Function.update_of_ne (by decide : w23SubB ≠ w3Sub 2),
                Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
                Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
                Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
                Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
                Function.update_of_ne (by decide : w13SubB ≠ w3Sub 0),
                eval_update_of_notMem hg10_dead.2.2.1, eval_update_of_notMem hg10_dead.1,
                eval_update_of_notMem hg11_dead.2.2.1, eval_update_of_notMem hg11_dead.1,
                show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
                show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide),
                show (a ∘ lowerInitSub 3) w13SubB = a w13_3V from congrArg a (by decide)]; ring
            have hU2_ind (Q : MvPolynomial NonTop4 K)
                (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w13SubB ∉ Q.vars) :
                eval (upperProf P apq 2) Q = eval (upperProf P a 2) Q := by
              dsimp only [apq]
              rw [eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true) hQ.1 hQ.2.1 hQ.2.2.1
                (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw) _ p]
              exact eval_upperProf_update_indep4 hMA (by decide) (by decide : e03V.1 4 = true) hQ.1 hQ.2.1 hQ.2.2.1
                (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hQ.2.2.2) a q
            have hU2_w13 : upperProf P apq 2 w13SubB = q := by
              rw [upperProf_eq_of_lt_eq P apq 2 w13SubB e03V (by decide) (by decide)]
              dsimp only [apq]
              rw [Function.update_of_ne (by decide : e03V ≠ e23V), update_self]
            have hcl2B2' : eval apq (clearedUpperEval4 P 2 B2') = eval a (lowerA4 (polyFn P) 4) *
                (c * eval (upperProf P a 2) (g10 P) + q * eval (upperProf P a 2) (f11 P)) := by
              rw [eval_clearedUpperEval4 (by decide) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 apq hapq_A4, hA4_eq]
              simp only [B2', hf01_eq_c, map_add, map_mul, eval_C, eval_X, hU2_w13,
                hU2_ind (g10 P) ⟨hg10_dead.1, hg10_dead.2.1, hg10_dead.2.2.1, hg10_dead.2.2.2.2⟩,
                hU2_ind (f11 P) ⟨hf11_dead.1, hf11_dead.2.1, hf11_dead.2.2.1, hf11_dead.2.2.2.2⟩]
            have hcl2A : eval apq (clearedUpperEval34 P 2 (A011 P)) = eval a (lowerA4 (polyFn P) 4) * q *
                (eval apq (lowerA4 (polyFn P) 3) * eval (upperProf P a 2) (g10 P) -
                  eval apq (lowerB4 (polyFn P) 3) * eval (upperProf P a 2) (g11 P)) := by
              unfold clearedUpperEval34
              rw [map_sub, map_mul, map_mul,
                eval_clearedUpperEval4 (by decide) (deg_le_one_ez hz.A011_deg _)
                  (notMem_vars_ez_of_notMem _ _ _ hz.A011_dead.1) (notMem_vars_ez_of_notMem _ _ _ hz.A011_dead.2.1)
                  (notMem_vars_evalZeroVar _ _) apq hapq_A4,
                eval_clearedUpperEval4 (by decide) (deg_le_one_pd hz.A011_deg _)
                  (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1) (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1)
                  (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))) apq hapq_A4,
                hA4_eq, hezA011, hpdA011]
              simp only [map_mul, eval_X, hU2_w13,
                hU2_ind (g10 P) ⟨hg10_dead.1, hg10_dead.2.1, hg10_dead.2.2.1, hg10_dead.2.2.2.2⟩,
                hU2_ind (g11 P) ⟨hg11_dead.1, hg11_dead.2.1, hg11_dead.2.2.1, hg11_dead.2.2.2.2⟩]; ring
            simp only [map_zero, map_add, map_mul, map_neg, eval_C, eval_rename, hL2A, hL2B, hcl2B2', hcl2A, hA3_pq, hB3_pq] at h0
            refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero haA4 hp0)
            linear_combination h0
        exact (mul_eq_zero.mp hp_lin.1).resolve_left hq0
    exact hlin
  -- From `(hcoeff a haA4).1`, deduce `g10(L₂) B2'(L₃) = B2'(L₂) g10(L₃)`!
  have hlow_eq : rename (lowerInitSub 2) (g10 P) * rename (lowerInitSub 3) B2' =
      rename (lowerInitSub 2) B2' * rename (lowerInitSub 3) (g10 P) := by
    let G := lowerA4 (polyFn P) 4 * X e13V * X w13_3V * X w23_3V * clearedUpperEval4 P 2 (g10 P)
    have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero e13V))
      (MvPolynomial.X_ne_zero w13_3V)) (MvPolynomial.X_ne_zero w23_3V))
      (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10 hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1)
    apply sub_eq_zero.mp
    refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b G = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [G, map_mul, eval_X, mul_ne_zero_iff] at hb
      obtain ⟨⟨⟨⟨hbA4, he13⟩, hw13⟩, hw23⟩, hcl2⟩ := hb
      rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4] at hcl2
      have h1 := (mul_eq_zero.mp (hcoeff b hbA4).1).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc_ne he13) hw13) hw23) (right_ne_zero_of_mul hcl2))
      simp only [map_sub, map_mul, eval_rename]; linear_combination -h1
  -- From `(hcoeff a haA4).2` + `y₂ ∣ A110` + `w₀₃ ∣ g10`, cancel `e13V` and set `e13V = 0` → `w₀₃ ∣ f₁₁`!
  have hf11_w03 : evalZeroVar w03SubB (f11 P) = 0 := by
    have hA1_y2_eq : evalZeroVar (w3Sub 2) (A1 P) =
        X (w3Sub 1) * (evalZeroVar (w3Sub 2) (A101 P) + X w23SubB * evalZeroVar (w3Sub 2) (A111 P)) := by
      rw [hz.A1_eq]
      simp only [map_add, map_mul, hA110_y2, mul_zero, zero_add,
        evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
        evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 2)]; ring
    let Gf11 := X w13_3V * X w23_3V * rename (lowerInitSub 2) (g10 P) * rename (lowerInitSub 3) B2'
    have hGf11 : evalZeroVar e13V Gf11 ≠ 0 := by
      simp only [Gf11, map_mul, evalZeroVar_X_of_ne (by decide : w13_3V ≠ e13V),
        evalZeroVar_X_of_ne (by decide : w23_3V ≠ e13V),
        evalZeroVar_rename_lower_of_bit_true (by decide : e13V.1 2 = true),
        evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 3 (w3Sub 1) = e13V) hB2'_dead.2.1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w13_3V) (MvPolynomial.X_ne_zero w23_3V))
        (rename_lowerInitSub_ne_zero 2 hg10)) (rename_lowerInitSub_ne_zero 3 hB2'_ne)
    -- First cancel `X e13V` from `(hcoeff).2` as a polynomial identity via `clearedUpperEval4`:
    set g10_w := pderiv w03SubB (g10 P)
    have hg10_w_eq : g10 P = X w03SubB * g10_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg10_deg w03SubB) hg10_w03
    have hg10_w_deg : ∀ v, g10_w.degreeOf v ≤ 1 := deg_le_one_pd hg10_deg _
    have hE_f11 :
        C c * X e13V * rename (lowerInitSub 3) (evalZeroVar (w3Sub 2) (A101 P) + X w23SubB * evalZeroVar (w3Sub 2) (A111 P)) *
          rename (lowerInitSub 2) B2' * clearedUpperEval4 P 2 g10_w -
        X w13_3V * X w23_3V * rename (lowerInitSub 2) (g10 P) * rename (lowerInitSub 3) B2' *
          clearedUpperEval4 P 2 (f11 P) = 0 := by
      let Ge := lowerA4 (polyFn P) 4 * X e13V
      have hGe : Ge ≠ 0 := mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero e13V)
      refine eq_zero_of_mul_eq_zero_right hGe (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b Ge = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [Ge, map_mul, eval_X, mul_ne_zero_iff] at hb
        obtain ⟨hbA4, hbe⟩ := hb
        have h0 := (hcoeff b hbA4).2
        rw [hA1_y2_eq, hg10_w_eq] at h0
        simp only [map_mul, eval_X, show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide),
          upperProf_eq_of_lt_eq P b 2 w03SubB e13V (by decide) (by decide)] at h0
        have hL2g : eval (b ∘ lowerInitSub 2) (g10 P) = (b ∘ lowerInitSub 2) w03SubB * eval (b ∘ lowerInitSub 2) g10_w := by
          rw [hg10_w_eq, map_mul, eval_X]
        have hfac : b e13V *
            (c * b e13V * eval (b ∘ lowerInitSub 3) (evalZeroVar (w3Sub 2) (A101 P) + X w23SubB * evalZeroVar (w3Sub 2) (A111 P)) *
              eval (b ∘ lowerInitSub 2) B2' * eval (upperProf P b 2) g10_w -
             b w13_3V * b w23_3V * eval (b ∘ lowerInitSub 2) (g10 P) * eval (b ∘ lowerInitSub 3) B2' *
              eval (upperProf P b 2) (f11 P)) = 0 := by rw [hL2g]; linear_combination h0
        have h1 := (mul_eq_zero.mp hfac).resolve_left hbe
        simp only [map_sub, map_mul, eval_C, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_w_deg
            (notMem_vars_pd_of_notMem _ _ _ hg10_dead.1) (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.1)
            (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.1) b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 b hbA4]
        linear_combination eval b (lowerA4 (polyFn P) 4) * h1
    refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (2 : Fin 5) ≠ 4)
      hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 (by decide : e13V.1 4 = true)
      w03SubB (by decide) (by decide) Gf11 hGf11 fun a hae haG haA4 ↦ ?_
    have hev := congrArg (MvPolynomial.eval a) hE_f11
    simp only [map_zero, map_sub, map_mul, eval_C, eval_X, eval_rename, hae, mul_zero, zero_mul, zero_sub, neg_eq_zero,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 a haA4] at hev
    simp only [Gf11, map_mul, eval_X, eval_rename] at haG
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left haG)).resolve_left haA4
  exact ⟨hlow_eq, hf11_w03⟩

set_option maxHeartbeats 800000 in
/-- **Subcase `4B-2`, Step 5 (part 1):** From `hlow_eq`, `w₀₃ ∣ f₁₁`, and `hz.hBs1`, prove
`rename u2ToU1Sub g10_h = 0`, `rename u2ToU1Sub (topBSub P) = 0`, and `pderiv u2SubB g10_h ≠ 0`. -/
private theorem subcase_4B2_step5_u2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) {c : K} (hc_ne : c ≠ 0) (hf01_eq_c : f01 P = C c * g10 P)
    (hlow_eq : rename (lowerInitSub 2) (g10 P) * rename (lowerInitSub 3) (f01 P + X w13SubB * f11 P) =
      rename (lowerInitSub 2) (f01 P + X w13SubB * f11 P) * rename (lowerInitSub 3) (g10 P))
    (hf11_w03 : evalZeroVar w03SubB (f11 P) = 0) :
    rename u2ToU1Sub (pderiv u3SubB (pderiv w03SubB (g10 P))) = 0 ∧
      rename u2ToU1Sub (topBSub P) = 0 ∧
      pderiv u2SubB (pderiv u3SubB (pderiv w03SubB (g10 P))) ≠ 0 := by
  obtain ⟨_, _, _, hg10_u3, hg10_w03, _, _, _, _⟩ := hz.subcase_4B2_steps123 hf10 hg10
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hf11_dead : w3Sub 0 ∉ (f11 P).vars ∧ w3Sub 1 ∉ (f11 P).vars ∧ w3Sub 2 ∉ (f11 P).vars ∧ w23SubB ∉ (f11 P).vars ∧ w13SubB ∉ (f11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.B111_deg w13SubB))⟩
  have hg10_dead : w3Sub 0 ∉ (g10 P).vars ∧ w3Sub 1 ∉ (g10 P).vars ∧ w3Sub 2 ∉ (g10 P).vars ∧ w23SubB ∉ (g10 P).vars ∧ w13SubB ∉ (g10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_evalZeroVar _ _,
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg w13SubB))⟩
  set B2' := f01 P + X w13SubB * f11 P
  have hB111_eq : B111 P = X (w3Sub 2) * B2' := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hf10] at h1
    linear_combination h1
  set g10_h := pderiv u3SubB (pderiv w03SubB (g10 P))
  have hg10_h_eq : g10 P = X w03SubB * (X u3SubB * g10_h) := by
    have h1 := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg10_deg w03SubB) hg10_w03
    have hez : evalZeroVar u3SubB (pderiv w03SubB (g10 P)) = 0 := by
      have h2 := congrArg (evalZeroVar u3SubB) h1
      rw [hg10_u3, map_mul, evalZeroVar_X_of_ne (by decide : w03SubB ≠ u3SubB)] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (MvPolynomial.X_ne_zero w03SubB)
    rw [h1, eq_X_mul_pderiv_of_evalZeroVar_eq_zero (deg_le_one_pd hg10_deg _ _) hez]
  have hg10_h_ne : g10_h ≠ 0 := fun h0 ↦ hg10 (by rw [hg10_h_eq, h0, mul_zero, mul_zero])
  have hg10_h_deg : ∀ v, g10_h.degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hg10_deg _) _
  have hg10_h_dead : w3Sub 0 ∉ g10_h.vars ∧ w3Sub 1 ∉ g10_h.vars ∧ w3Sub 2 ∉ g10_h.vars ∧
      w23SubB ∉ g10_h.vars ∧ w13SubB ∉ g10_h.vars ∧ u3SubB ∉ g10_h.vars ∧ w03SubB ∉ g10_h.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hg10_deg u3SubB)),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg10_deg w03SubB))⟩
  set f11_w := pderiv w03SubB (f11 P)
  have hf11_w_eq : f11 P = X w03SubB * f11_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf11_deg w03SubB) hf11_w03
  set f11_w0 := evalZeroVar u3SubB f11_w
  set f11_w1 := pderiv u3SubB f11_w
  have hf11_w_dec : f11_w = f11_w0 + X u3SubB * f11_w1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hf11_deg w03SubB u3SubB); linear_combination h1
  have hf11_w_deg : ∀ v, f11_w.degreeOf v ≤ 1 := deg_le_one_pd hf11_deg _
  have hf11_w0_deg : ∀ v, f11_w0.degreeOf v ≤ 1 := deg_le_one_ez hf11_w_deg _
  have hf11_w1_deg : ∀ v, f11_w1.degreeOf v ≤ 1 := deg_le_one_pd hf11_w_deg _
  have hf11_w0_dead : w23SubB ∉ f11_w0.vars ∧ w13SubB ∉ f11_w0.vars ∧ u3SubB ∉ f11_w0.vars ∧ w03SubB ∉ f11_w0.vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.2),
     notMem_vars_evalZeroVar _ _,
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hf11_deg w03SubB))⟩
  have hf11_w1_dead : w23SubB ∉ f11_w1.vars ∧ w13SubB ∉ f11_w1.vars ∧ u3SubB ∉ f11_w1.vars ∧ w03SubB ∉ f11_w1.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one (hf11_w_deg u3SubB),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hf11_deg w03SubB))⟩
  have hnotMem_rename {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (f : σ → τ)
      (Q : MvPolynomial σ K) (y : τ) (h : ∀ x ∈ Q.vars, f x ≠ y) : y ∉ (rename f Q).vars := by
    intro hy
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (vars_rename f Q hy)
    exact h x hx hfx
  -- Step 5.1: From `hlow_eq`, cancel `w03 * u3 * w13` (identical on `L_2` and `L_3`!), split on `u3_23`,
  -- and kill `W_v(f11_w0, g10_h) = W_v(f11_w1, g10_h) = 0` for `v ∈ {w12SubB, u2SubB}`!
  have hW_f11 : ∀ v ∈ ([w12SubB, u2SubB] : List NonTop4),
      pairWronskian f11_w0 g10_h v = 0 ∧ pairWronskian f11_w1 g10_h v = 0 := by
    have hlow2 : rename (lowerInitSub 2) g10_h * rename (lowerInitSub 3) f11_w =
        rename (lowerInitSub 2) f11_w * rename (lowerInitSub 3) g10_h := by
      have hB2'_fac : B2' = X w03SubB * (C c * X u3SubB * g10_h + X w13SubB * f11_w) := by
        dsimp only [B2']; rw [hf01_eq_c, hg10_h_eq, hf11_w_eq]; ring
      have h0 := hlow_eq; rw [hg10_h_eq, hB2'_fac] at h0
      simp only [map_mul, map_add, rename_C, rename_X] at h0
      have hw03_eq : lowerInitSub 2 w03SubB = lowerInitSub 3 w03SubB := by decide
      have hu3_eq : lowerInitSub 2 u3SubB = lowerInitSub 3 u3SubB := by decide
      have hw13_eq : lowerInitSub 2 w13SubB = lowerInitSub 3 w13SubB := by decide
      rw [← hw03_eq, ← hu3_eq, ← hw13_eq] at h0
      have hfac : X (lowerInitSub 2 w03SubB) * X (lowerInitSub 2 w03SubB) *
          X (lowerInitSub 2 u3SubB) * X (lowerInitSub 2 w13SubB) *
          (rename (lowerInitSub 2) g10_h * rename (lowerInitSub 3) f11_w -
           rename (lowerInitSub 2) f11_w * rename (lowerInitSub 3) g10_h) = 0 := by
        linear_combination h0
      have hne : (X (lowerInitSub 2 w03SubB) * X (lowerInitSub 2 w03SubB) *
          X (lowerInitSub 2 u3SubB) * X (lowerInitSub 2 w13SubB) : MvPolynomial (InitialVertex 4) K) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
          (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
    -- Split `hlow2` in the shared variable `u3_23 := lowerInitSub 2 u3SubB = lowerInitSub 3 u3SubB`!
    set u3_23 : InitialVertex 4 := lowerInitSub 2 u3SubB
    have hu3_3 : lowerInitSub 3 u3SubB = u3_23 := by decide
    have hu3_dead_L (m : Fin 5) (hm : lowerInitSub m u3SubB = u3_23) (Q : MvPolynomial NonTop4 K)
        (hQ : u3SubB ∉ Q.vars) : u3_23 ∉ (rename (lowerInitSub m) Q).vars :=
      hnotMem_rename (lowerInitSub m) Q u3_23 fun x hx (heq : lowerInitSub m x = u3_23) ↦
        hQ (lowerInitSub_injective m (heq.trans hm.symm) ▸ hx)
    have hlow_split :
        (rename (lowerInitSub 2) g10_h * rename (lowerInitSub 3) f11_w0 -
          rename (lowerInitSub 2) f11_w0 * rename (lowerInitSub 3) g10_h) +
        X u3_23 * (rename (lowerInitSub 2) g10_h * rename (lowerInitSub 3) f11_w1 -
          rename (lowerInitSub 2) f11_w1 * rename (lowerInitSub 3) g10_h) = 0 := by
      rw [hf11_w_dec, map_add, map_mul, rename_X, map_add, map_mul, rename_X, hu3_3] at hlow2
      linear_combination hlow2
    have hlow_w0 : rename (lowerInitSub 2) g10_h * rename (lowerInitSub 3) f11_w0 =
        rename (lowerInitSub 2) f11_w0 * rename (lowerInitSub 3) g10_h := by
      have h0 := congrArg (evalZeroVar u3_23) hlow_split
      simp only [map_zero, map_add, map_sub, map_mul, evalZeroVar_X_self, zero_mul, add_zero,
        evalZeroVar_eq_self_of_notMem (hu3_dead_L 2 rfl g10_h hg10_h_dead.2.2.2.2.2.1),
        evalZeroVar_eq_self_of_notMem (hu3_dead_L 3 hu3_3 g10_h hg10_h_dead.2.2.2.2.2.1),
        evalZeroVar_eq_self_of_notMem (hu3_dead_L 2 rfl f11_w0 hf11_w0_dead.2.2.1),
        evalZeroVar_eq_self_of_notMem (hu3_dead_L 3 hu3_3 f11_w0 hf11_w0_dead.2.2.1)] at h0
      exact sub_eq_zero.mp h0
    have hlow_w1 : rename (lowerInitSub 2) g10_h * rename (lowerInitSub 3) f11_w1 =
        rename (lowerInitSub 2) f11_w1 * rename (lowerInitSub 3) g10_h := by
      rw [hlow_w0, sub_self, zero_add] at hlow_split
      exact sub_eq_zero.mp ((mul_eq_zero.mp hlow_split).resolve_left (MvPolynomial.X_ne_zero u3_23))
    have hkill (Q : MvPolynomial NonTop4 K) (hQd : ∀ w, Q.degreeOf w ≤ 1)
        (hrel : rename (lowerInitSub 2) g10_h * rename (lowerInitSub 3) Q =
          rename (lowerInitSub 2) Q * rename (lowerInitSub 3) g10_h)
        (v : NonTop4) (hv : v = w12SubB ∨ v = u2SubB) : pairWronskian Q g10_h v = 0 := by
      have hbit3 : (lowerInitSub 2 v).1 3 = true := by rcases hv with rfl | rfl <;> decide
      refine pairWronskian_eq_zero_of_solo_direct_lower 2 v (hQd v) (hg10_h_deg v)
        (rename (lowerInitSub 3) g10_h) (rename_lowerInitSub_ne_zero 3 hg10_h_ne)
        (fun a ↦ eval (a ∘ lowerInitSub 3) g10_h) (fun a ↦ eval (a ∘ lowerInitSub 3) Q)
        (fun a haG ↦ by simpa [eval_rename] using haG)
        (fun a t ↦ by rw [comp_update_lower_of_bit_true 3 hbit3])
        (fun a t ↦ by rw [comp_update_lower_of_bit_true 3 hbit3])
        (fun a _ ↦ by
          have hev := congrArg (MvPolynomial.eval a) hrel
          simp only [map_mul, eval_rename] at hev; linear_combination -hev)
    intro v hv
    have hv' : v = w12SubB ∨ v = u2SubB := by simpa using hv
    exact ⟨hkill f11_w0 hf11_w0_deg hlow_w0 v hv', hkill f11_w1 hf11_w1_deg hlow_w1 v hv'⟩
  -- Step 5.2: Apply `hz.hBs1` (with explicit `by_cases hh : h = 0` split!) to get `rename u2ToU1Sub g10_h = 0`
  -- and `rename u2ToU1Sub (topBSub P) = 0`!
  have hren_pd_w12 (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf w12SubB ≤ 1) :
      pderiv w12SubB (rename u2ToU1Sub Q) = rename u2ToU1Sub (pderiv w12SubB Q) ∧
      (rename u2ToU1Sub Q).degreeOf w12SubB ≤ 1 := by
    have hdec : rename u2ToU1Sub Q =
        rename u2ToU1Sub (evalZeroVar w12SubB Q) + X w12SubB * rename u2ToU1Sub (pderiv w12SubB Q) := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar hQd
      have h2 := congrArg (rename u2ToU1Sub) h1
      simp only [map_add, map_mul, rename_X, show u2ToU1Sub w12SubB = w12SubB by decide] at h2
      linear_combination h2
    have hnot_ez : w12SubB ∉ (rename u2ToU1Sub (evalZeroVar w12SubB Q)).vars :=
      hnotMem_rename u2ToU1Sub _ w12SubB fun x hx (heq : u2ToU1Sub x = w12SubB) ↦
        notMem_vars_evalZeroVar w12SubB Q
          (((by decide : ∀ y : NonTop4, u2ToU1Sub y = w12SubB → y = w12SubB) x heq) ▸ hx)
    have hnot_pd : w12SubB ∉ (rename u2ToU1Sub (pderiv w12SubB Q)).vars :=
      hnotMem_rename u2ToU1Sub _ w12SubB fun x hx (heq : u2ToU1Sub x = w12SubB) ↦
        notMem_vars_pderiv_of_degreeOf_le_one hQd
          (((by decide : ∀ y : NonTop4, u2ToU1Sub y = w12SubB → y = w12SubB) x heq) ▸ hx)
    constructor
    · rw [hdec, map_add, pderiv_eq_zero_of_notMem_vars hnot_ez, zero_add, Derivation.leibniz,
        pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot_pd]
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
    · rw [hdec]
      exact (degreeOf_add_le w12SubB _ _).trans (max_le
        (by rw [degreeOf_eq_zero_of_notMem_vars hnot_ez]; exact Nat.zero_le 1)
        ((degreeOf_mul_le w12SubB _ _).trans (by
          rw [degreeOf_X_self, degreeOf_eq_zero_of_notMem_vars hnot_pd])))
  have hW_u2_w12 (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf w12SubB ≤ 1)
      (hW : pairWronskian Q g10_h w12SubB = 0) :
      pairWronskian (rename u2ToU1Sub Q) (rename u2ToU1Sub g10_h) w12SubB = 0 := by
    have h0 := congrArg (rename u2ToU1Sub) hW
    unfold pairWronskian at h0 ⊢
    rw [map_zero, map_sub, map_mul, map_mul, ← (hren_pd_w12 Q hQd).1, ← (hren_pd_w12 g10_h (hg10_h_deg w12SubB)).1] at h0
    exact h0
  -- Apply `hz.hBs1` (`rename s1Collapse4 (topBSub P) = 0`)!
  have hs1_eq : C c * X u1SubB * rename u2ToU1Sub g10_h +
      X w12SubB * (rename u2ToU1Sub f11_w0 + X u1SubB * rename u2ToU1Sub f11_w1) = 0 := by
    have h0 := hz.hBs1
    rw [hz.B_eq, hz.B1_eq, hB111_eq, show B2' = X w03SubB * (C c * X u3SubB * g10_h + X w13SubB * (f11_w0 + X u3SubB * f11_w1)) by
      dsimp only [B2']; rw [hf01_eq_c, hg10_h_eq, hf11_w_eq, hf11_w_dec]; ring] at h0
    simp only [map_mul, map_add, rename_C, rename_X,
      show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide,
      show s1Collapse4 w23SubB = w12SubB by decide,
      show s1Collapse4 (w3Sub 1) = w3Sub 1 by decide,
      show s1Collapse4 (w3Sub 2) = w3Sub 2 by decide,
      show s1Collapse4 w03SubB = w03SubB by decide,
      show s1Collapse4 u3SubB = u1SubB by decide,
      show s1Collapse4 w13SubB = w12SubB by decide,
      rename_s1Collapse4_eq_u2ToU1Sub hg10_h_dead.2.2.2.2.2.1 hg10_h_dead.2.2.2.2.1 hg10_h_dead.2.2.2.1,
      rename_s1Collapse4_eq_u2ToU1Sub hf11_w0_dead.2.2.1 hf11_w0_dead.2.1 hf11_w0_dead.1,
      rename_s1Collapse4_eq_u2ToU1Sub hf11_w1_dead.2.2.1 hf11_w1_dead.2.1 hf11_w1_dead.1] at h0
    have hfac : X (w3Sub 0) * X w12SubB * X (w3Sub 1) * X (w3Sub 2) * X w03SubB *
        (C c * X u1SubB * rename u2ToU1Sub g10_h +
          X w12SubB * (rename u2ToU1Sub f11_w0 + X u1SubB * rename u2ToU1Sub f11_w1)) = 0 := by
      linear_combination h0
    have hne : (X (w3Sub 0) * X w12SubB * X (w3Sub 1) * X (w3Sub 2) * X w03SubB : MvPolynomial NonTop4 K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
        (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)
    exact (mul_eq_zero.mp hfac).resolve_left hne
  have hg10_s1_w12 : evalZeroVar w12SubB (rename u2ToU1Sub g10_h) = 0 := by
    have h0 := congrArg (evalZeroVar w12SubB) hs1_eq
    simp only [map_zero, map_add, map_mul, evalZeroVar_C, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : u1SubB ≠ w12SubB)] at h0
    have hfac : (C c * X u1SubB) * evalZeroVar w12SubB (rename u2ToU1Sub g10_h) = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (C_ne_zero.mpr hc_ne) (MvPolynomial.X_ne_zero _))
  set h := pderiv w12SubB (rename u2ToU1Sub g10_h)
  have hg10_s1_eq : rename u2ToU1Sub g10_h = X w12SubB * h :=
    eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hren_pd_w12 g10_h (hg10_h_deg w12SubB)).2 hg10_s1_w12
  have hg10_u2 : rename u2ToU1Sub g10_h = 0 := by
    by_cases hh : h = 0
    · rw [hg10_s1_eq, hh, mul_zero]
    · exfalso
      have hnot_h : w12SubB ∉ h.vars := notMem_vars_pderiv_of_degreeOf_le_one (hren_pd_w12 g10_h (hg10_h_deg w12SubB)).2
      have hdiv_w12 (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf w12SubB ≤ 1)
          (hW : pairWronskian Q g10_h w12SubB = 0) :
          rename u2ToU1Sub Q = X w12SubB * pderiv w12SubB (rename u2ToU1Sub Q) := by
        have hWu := hW_u2_w12 Q hQd hW
        rw [hg10_s1_eq] at hWu
        have hez := congrArg (evalZeroVar w12SubB) hWu
        unfold pairWronskian at hez
        rw [Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot_h] at hez
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, map_zero, map_sub, map_mul,
          evalZeroVar_X_self, zero_mul, zero_sub, neg_eq_zero, evalZeroVar_eq_self_of_notMem hnot_h] at hez
        exact eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hren_pd_w12 Q hQd).2 ((mul_eq_zero.mp hez).resolve_right hh)
      have hf0_w12 := hdiv_w12 f11_w0 (hf11_w0_deg w12SubB) (hW_f11 w12SubB (by simp)).1
      have hf1_w12 := hdiv_w12 f11_w1 (hf11_w1_deg w12SubB) (hW_f11 w12SubB (by simp)).2
      rw [hg10_s1_eq, hf0_w12, hf1_w12] at hs1_eq
      have hfac : X w12SubB * (C c * X u1SubB * h + X w12SubB *
          (pderiv w12SubB (rename u2ToU1Sub f11_w0) + X u1SubB * pderiv w12SubB (rename u2ToU1Sub f11_w1))) = 0 := by
        linear_combination hs1_eq
      have h1 := (mul_eq_zero.mp hfac).resolve_left (MvPolynomial.X_ne_zero w12SubB)
      have h2 := congrArg (evalZeroVar w12SubB) h1
      simp only [map_zero, map_add, map_mul, evalZeroVar_C, evalZeroVar_X_self, zero_mul, add_zero,
        evalZeroVar_X_of_ne (by decide : u1SubB ≠ w12SubB), evalZeroVar_eq_self_of_notMem hnot_h] at h2
      have h3 : (C c * X u1SubB) * h = 0 := by linear_combination h2
      exact hh ((mul_eq_zero.mp h3).resolve_left (mul_ne_zero (C_ne_zero.mpr hc_ne) (MvPolynomial.X_ne_zero _)))
  have hg10_h_pd_ne : pderiv u2SubB g10_h ≠ 0 := by
    intro h0
    have hsub : g10_h = rename u2ToU1Sub g10_h + (X u2SubB - X u1SubB) * pderiv u2SubB g10_h := by
      apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro g
      have h1 := eval_update_linear (hg10_h_deg u2SubB) g (g u2SubB); rw [update_eq_self] at h1
      have h2 := eval_update_linear (hg10_h_deg u2SubB) g (g u1SubB)
      have hren : eval g (rename u2ToU1Sub g10_h) = eval (update g u2SubB (g u1SubB)) g10_h := by
        rw [eval_rename]; refine congrArg (fun f ↦ eval f g10_h) (funext fun u ↦ ?_)
        dsimp only [Function.comp, u2ToU1Sub]; by_cases hu : u = u2SubB <;> simp [hu]
      simp only [map_sub, map_add, map_mul, eval_X, hren]; linear_combination h1 - h2
    rw [hg10_u2, h0, mul_zero, add_zero] at hsub
    exact hg10_h_ne hsub
  have hf0_u2 : rename u2ToU1Sub f11_w0 = 0 := by
    have hW := (hW_f11 u2SubB (by simp)).1
    rw [pairWronskian_u2_of_rename_u2ToU1_eq_zero (hf11_w0_deg u2SubB) (hg10_h_deg u2SubB) hg10_u2, neg_eq_zero] at hW
    exact (mul_eq_zero.mp hW).resolve_left hg10_h_pd_ne
  have hf1_u2 : rename u2ToU1Sub f11_w1 = 0 := by
    have hW := (hW_f11 u2SubB (by simp)).2
    rw [pairWronskian_u2_of_rename_u2ToU1_eq_zero (hf11_w1_deg u2SubB) (hg10_h_deg u2SubB) hg10_u2, neg_eq_zero] at hW
    exact (mul_eq_zero.mp hW).resolve_left hg10_h_pd_ne
  have hB_u2 : rename u2ToU1Sub (topBSub P) = 0 := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq, show B2' = X w03SubB * (C c * X u3SubB * g10_h + X w13SubB * (f11_w0 + X u3SubB * f11_w1)) by
      dsimp only [B2']; rw [hf01_eq_c, hg10_h_eq, hf11_w_eq, hf11_w_dec]; ring]
    simp only [map_mul, map_add, hg10_u2, hf0_u2, hf1_u2, mul_zero, add_zero]
  exact ⟨hg10_u2, hB_u2, hg10_h_pd_ne⟩

set_option maxHeartbeats 800000 in
/-- **Subcase `4B-2`, Step 5 (part 2):** `u2ToU1` lower nonvanishing + 3-lower / 4-lower sweep on `U_4` → `False`. -/
private theorem subcase_4B2_step5_sweep [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) {c : K} (hc_ne : c ≠ 0) (hf01_eq_c : f01 P = C c * g10 P)
    (hf11_w03 : evalZeroVar w03SubB (f11 P) = 0)
    (hg10_u2 : rename u2ToU1Sub (pderiv u3SubB (pderiv w03SubB (g10 P))) = 0)
    (hB_u2 : rename u2ToU1Sub (topBSub P) = 0)
    (hg10_h_pd_ne : pderiv u2SubB (pderiv u3SubB (pderiv w03SubB (g10 P))) ≠ 0) : False := by
  have hMA := hz.cand.multiAffine
  obtain ⟨_, _, hg01_0, hg10_u3, hg10_w03, _, _, _, _⟩ := hz.subcase_4B2_steps123 hf10 hg10
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2), notMem_vars_evalZeroVar _ _⟩
  have hf11_dead : w3Sub 0 ∉ (f11 P).vars ∧ w3Sub 1 ∉ (f11 P).vars ∧ w3Sub 2 ∉ (f11 P).vars ∧ w23SubB ∉ (f11 P).vars ∧ w13SubB ∉ (f11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.B111_deg w13SubB))⟩
  have hg10_dead : w3Sub 0 ∉ (g10 P).vars ∧ w3Sub 1 ∉ (g10 P).vars ∧ w3Sub 2 ∉ (g10 P).vars ∧ w23SubB ∉ (g10 P).vars ∧ w13SubB ∉ (g10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_evalZeroVar _ _,
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg w13SubB))⟩
  have hg11_dead : w3Sub 0 ∉ (g11 P).vars ∧ w3Sub 1 ∉ (g11 P).vars ∧ w3Sub 2 ∉ (g11 P).vars ∧ w23SubB ∉ (g11 P).vars ∧ w13SubB ∉ (g11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB))⟩
  set B2' := f01 P + X w13SubB * f11 P
  have hB111_eq : B111 P = X (w3Sub 2) * B2' := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hf10] at h1
    linear_combination h1
  have hB2'_ne : B2' ≠ 0 := fun h0 ↦ hz.B111_ne (by rw [hB111_eq, h0, mul_zero])
  have hB2'_pd : pderiv (w3Sub 2) (B111 P) = B2' := by
    rw [hB111_eq, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
        rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
        · exact hf01_dead.2.2.1 h1
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
          · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
          · exact hf11_dead.2.2.1 h4)]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
  have hB2'_deg : ∀ v, B2'.degreeOf v ≤ 1 := by rw [← hB2'_pd]; exact deg_le_one_pd hz.B111_deg _
  have hB2'_dead : w3Sub 0 ∉ B2'.vars ∧ w3Sub 1 ∉ B2'.vars ∧ w3Sub 2 ∉ B2'.vars ∧ w23SubB ∉ B2'.vars := by
    rw [← hB2'_pd]
    exact ⟨notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1,
      notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2⟩
  have hA011_eq : A011 P = X w13SubB * (g10 P + X (w3Sub 2) * g11 P) := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero,
      show evalZeroVar w13SubB (pderiv (w3Sub 2) (A011 P)) = g01 P from rfl, hg01_0] at h1
    linear_combination h1
  set g10_h := pderiv u3SubB (pderiv w03SubB (g10 P))
  have hg10_h_eq : g10 P = X w03SubB * (X u3SubB * g10_h) := by
    have h1 := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg10_deg w03SubB) hg10_w03
    have hez : evalZeroVar u3SubB (pderiv w03SubB (g10 P)) = 0 := by
      have h2 := congrArg (evalZeroVar u3SubB) h1
      rw [hg10_u3, map_mul, evalZeroVar_X_of_ne (by decide : w03SubB ≠ u3SubB)] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left (MvPolynomial.X_ne_zero w03SubB)
    rw [h1, eq_X_mul_pderiv_of_evalZeroVar_eq_zero (deg_le_one_pd hg10_deg _ _) hez]
  have hg10_h_ne : g10_h ≠ 0 := fun h0 ↦ hg10 (by rw [hg10_h_eq, h0, mul_zero, mul_zero])
  have hg10_h_dead : w3Sub 0 ∉ g10_h.vars ∧ w3Sub 1 ∉ g10_h.vars ∧ w3Sub 2 ∉ g10_h.vars ∧
      w23SubB ∉ g10_h.vars ∧ w13SubB ∉ g10_h.vars ∧ u3SubB ∉ g10_h.vars ∧ w03SubB ∉ g10_h.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hg10_deg u3SubB)),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg10_deg w03SubB))⟩
  set f11_w := pderiv w03SubB (f11 P)
  have hf11_w_eq : f11 P = X w03SubB * f11_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf11_deg w03SubB) hf11_w03
  have hnotMem_rename {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (f : σ → τ)
      (Q : MvPolynomial σ K) (y : τ) (h : ∀ x ∈ Q.vars, f x ≠ y) : y ∉ (rename f Q).vars := by
    intro hy
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (vars_rename f Q hy)
    exact h x hx hfx
  -- Step 5.3: Nonvanishing of `A(L_m), B(L_m)` on `a ∘ u2ToU1Init`, `W_{u2}` on `L_3`, and `B(U_0)`!
  have hcomp_L_ne (m : Fin 5) (Q : MvPolynomial NonTop4 K) :
      (m = 1 ∨ m = 2 ∨ m = 4) → Q ≠ 0 → rename (u2ToU1Init ∘ lowerInitSub m) Q ≠ 0 := by
    intro hm hQ
    rcases hm with rfl | rfl | rfl
    · exact fun h0 ↦ hQ (MvPolynomial.rename_injective _ u2ToU1Init_comp_lowerInitSub_1_injective (by simpa using h0))
    · have hcomp : u2ToU1Init ∘ lowerInitSub 2 = lowerInitSub 2 := funext u2ToU1Init_comp_lowerInitSub_2
      rw [hcomp]; exact rename_lowerInitSub_ne_zero 2 hQ
    · have hcomp : u2ToU1Init ∘ lowerInitSub 4 = lowerInitSub 4 := funext u2ToU1Init_comp_lowerInitSub_4
      rw [hcomp]; exact rename_lowerInitSub_ne_zero 4 hQ
  have hren_L3_eq (Q : MvPolynomial NonTop4 K) :
      rename (u2ToU1Init ∘ lowerInitSub 3) Q = rename (lowerInitSub 3) (rename w23ToW13Sub Q) := by
    rw [rename_rename]; exact congrArg (fun f ↦ rename f Q) (funext u2ToU1Init_comp_lowerInitSub_3)
  have hren_L0_eq (Q : MvPolynomial NonTop4 K) :
      rename (u2ToU1Init ∘ lowerInitSub 0) Q = rename (lowerInitSub 0) (rename w13ToW03Sub Q) := by
    rw [rename_rename]; exact congrArg (fun f ↦ rename f Q) (funext u2ToU1Init_comp_lowerInitSub_0)
  have hren_w23_fix (Q : MvPolynomial NonTop4 K) (hQ : w23SubB ∉ Q.vars) : rename w23ToW13Sub Q = Q := by
    have h1 : rename w23ToW13Sub Q = rename id Q := rename_eq_of_eq_on_vars fun u hu ↦ by
      simp [w23ToW13Sub, show u ≠ w23SubB from fun h ↦ hQ (h ▸ hu)]
    simpa using h1
  have hren_w13_fix (Q : MvPolynomial NonTop4 K) (hQ : w13SubB ∉ Q.vars) : rename w13ToW03Sub Q = Q := by
    have h1 : rename w13ToW03Sub Q = rename id Q := rename_eq_of_eq_on_vars fun u hu ↦ by
      simp [w13ToW03Sub, show u ≠ w13SubB from fun h ↦ hQ (h ▸ hu)]
    simpa using h1
  have hL3A_ne : rename u2ToU1Init (lowerA4 (polyFn P) 3) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA, rename_rename, hren_L3_eq]
    refine rename_lowerInitSub_ne_zero 3 fun h0 ↦ ?_
    have h1 := congrArg (fun q ↦ evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 0) q)) h0
    simp only [hz.A_eq, hz.A0_eq, hA011_eq, map_zero, map_add, map_mul, rename_X,
      show w23ToW13Sub w23SubB = w13SubB by decide, show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide,
      show w23ToW13Sub w13SubB = w13SubB by decide, show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide,
      show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide, hren_w23_fix (g10 P) hg10_dead.2.2.2.1,
      evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
      evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
      evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
      evalZeroVar_eq_self_of_notMem hg10_dead.1, evalZeroVar_eq_self_of_notMem hg10_dead.2.2.1] at h1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w13SubB) (MvPolynomial.X_ne_zero (w3Sub 1)))
      (MvPolynomial.X_ne_zero w13SubB)) hg10 (by linear_combination h1)
  have hL3B_ne : rename u2ToU1Init (lowerB4 (polyFn P) 3) ≠ 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename, hren_L3_eq]
    refine rename_lowerInitSub_ne_zero 3 fun h0 ↦ ?_
    rw [hz.B_eq, hz.B1_eq, hB111_eq, show B2' = C c * g10 P + X w13SubB * f11 P by dsimp only [B2']; rw [hf01_eq_c]] at h0
    simp only [map_mul, map_add, rename_C, rename_X,
      show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide, show w23ToW13Sub w23SubB = w13SubB by decide,
      show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide, show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide,
      show w23ToW13Sub w13SubB = w13SubB by decide,
      hren_w23_fix (g10 P) hg10_dead.2.2.2.1, hren_w23_fix (f11 P) hf11_dead.2.2.2.1] at h0
    have hfac : X (w3Sub 0) * X w13SubB * X (w3Sub 1) * X (w3Sub 2) * (C c * g10 P + X w13SubB * f11 P) = 0 := by
      linear_combination h0
    have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
    have h2 := congrArg (evalZeroVar w13SubB) h1
    simp only [map_zero, map_add, map_mul, evalZeroVar_C, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_eq_self_of_notMem hg10_dead.2.2.2.2] at h2
    exact mul_ne_zero (C_ne_zero.mpr hc_ne) hg10 h2
  have hL0A_ne : rename u2ToU1Init (lowerA4 (polyFn P) 0) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA, rename_rename, hren_L0_eq]
    refine rename_lowerInitSub_ne_zero 0 fun h0 ↦ ?_
    have h1 := congrArg (fun q ↦ evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 0) q)) h0
    simp only [hz.A_eq, hz.A0_eq, hA011_eq, map_zero, map_add, map_mul, rename_X,
      show w13ToW03Sub w23SubB = w23SubB by decide, show w13ToW03Sub (w3Sub 1) = w3Sub 1 by decide,
      show w13ToW03Sub w13SubB = w03SubB by decide, show w13ToW03Sub (w3Sub 2) = w3Sub 2 by decide,
      show w13ToW03Sub (w3Sub 0) = w3Sub 0 by decide, hren_w13_fix (g10 P) hg10_dead.2.2.2.2,
      evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
      evalZeroVar_X_of_ne (by decide : w03SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 2), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
      evalZeroVar_X_of_ne (by decide : w03SubB ≠ w3Sub 2),
      evalZeroVar_eq_self_of_notMem hg10_dead.1, evalZeroVar_eq_self_of_notMem hg10_dead.2.2.1] at h1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w23SubB) (MvPolynomial.X_ne_zero (w3Sub 1)))
      (MvPolynomial.X_ne_zero w03SubB)) hg10 (by linear_combination h1)
  have hL0B_ne : rename u2ToU1Init (lowerB4 (polyFn P) 0) ≠ 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename, hren_L0_eq]
    refine rename_lowerInitSub_ne_zero 0 fun h0 ↦ ?_
    rw [hz.B_eq, hz.B1_eq, hB111_eq, show B2' = X w03SubB * (C c * X u3SubB * g10_h + X w13SubB * f11_w) by
      dsimp only [B2']; rw [hf01_eq_c, hg10_h_eq, hf11_w_eq]; ring] at h0
    simp only [map_mul, map_add, rename_C, rename_X,
      show w13ToW03Sub (w3Sub 0) = w3Sub 0 by decide, show w13ToW03Sub w23SubB = w23SubB by decide,
      show w13ToW03Sub (w3Sub 1) = w3Sub 1 by decide, show w13ToW03Sub (w3Sub 2) = w3Sub 2 by decide,
      show w13ToW03Sub w03SubB = w03SubB by decide, show w13ToW03Sub u3SubB = u3SubB by decide,
      show w13ToW03Sub w13SubB = w03SubB by decide,
      hren_w13_fix g10_h hg10_h_dead.2.2.2.2.1,
      hren_w13_fix f11_w (notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.2)] at h0
    have hfac : X (w3Sub 0) * X w23SubB * X (w3Sub 1) * X (w3Sub 2) * X w03SubB *
        (C c * X u3SubB * g10_h + X w03SubB * f11_w) = 0 := by linear_combination h0
    have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
      (MvPolynomial.X_ne_zero _))
    have h2 := congrArg (evalZeroVar w03SubB) h1
    simp only [map_zero, map_add, map_mul, evalZeroVar_C, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : u3SubB ≠ w03SubB),
      evalZeroVar_eq_self_of_notMem hg10_h_dead.2.2.2.2.2.2] at h2
    exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc_ne) (MvPolynomial.X_ne_zero u3SubB)) hg10_h_ne (by linear_combination h2)
  have hpdB_eq : pderiv u2SubB (topBSub P) =
      X (w3Sub 0) * X w23SubB * X (w3Sub 1) * X (w3Sub 2) * X w03SubB *
        (C c * X u3SubB * pderiv u2SubB g10_h + X w13SubB * pderiv u2SubB f11_w) := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq, show B2' = X w03SubB * (C c * X u3SubB * g10_h + X w13SubB * f11_w) by
      dsimp only [B2']; rw [hf01_eq_c, hg10_h_eq, hf11_w_eq]; ring]
    simp only [Derivation.leibniz, map_add, pderiv_C, smul_eq_mul,
      pderiv_X_of_ne (by decide : w3Sub 0 ≠ u2SubB), pderiv_X_of_ne (by decide : w23SubB ≠ u2SubB),
      pderiv_X_of_ne (by decide : w3Sub 1 ≠ u2SubB), pderiv_X_of_ne (by decide : w3Sub 2 ≠ u2SubB),
      pderiv_X_of_ne (by decide : w03SubB ≠ u2SubB), pderiv_X_of_ne (by decide : u3SubB ≠ u2SubB),
      pderiv_X_of_ne (by decide : w13SubB ≠ u2SubB)]; ring
  have hL3W_ne : rename (u2ToU1Init ∘ lowerInitSub 3) (wronskianSub P u2SubB) ≠ 0 := by
    rw [wronskianSub_u2_of_rename_u2ToU1_eq_zero hMA hB_u2, hren_L3_eq, map_neg, map_mul]
    refine rename_lowerInitSub_ne_zero 3 (neg_ne_zero.mpr (mul_ne_zero ?_ ?_))
    · intro h0
      rw [hpdB_eq] at h0
      simp only [map_mul, map_add, rename_C, rename_X,
        show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide, show w23ToW13Sub w23SubB = w13SubB by decide,
        show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide, show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide,
        show w23ToW13Sub w03SubB = w03SubB by decide, show w23ToW13Sub u3SubB = u3SubB by decide,
        show w23ToW13Sub w13SubB = w13SubB by decide,
        hren_w23_fix (pderiv u2SubB g10_h) (notMem_vars_pd_of_notMem _ _ _ hg10_h_dead.2.2.2.1),
        hren_w23_fix (pderiv u2SubB f11_w) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.1))] at h0
      have hfac : X (w3Sub 0) * X w13SubB * X (w3Sub 1) * X (w3Sub 2) * X w03SubB *
          (C c * X u3SubB * pderiv u2SubB g10_h + X w13SubB * pderiv u2SubB f11_w) = 0 := by linear_combination h0
      have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
        (MvPolynomial.X_ne_zero _))
      have h2 := congrArg (evalZeroVar w13SubB) h1
      simp only [map_zero, map_add, map_mul, evalZeroVar_C, evalZeroVar_X_self, zero_mul, add_zero,
        evalZeroVar_X_of_ne (by decide : u3SubB ≠ w13SubB),
        evalZeroVar_eq_self_of_notMem (notMem_vars_pd_of_notMem _ _ _ hg10_h_dead.2.2.2.2.1)] at h2
      exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc_ne) (MvPolynomial.X_ne_zero u3SubB)) hg10_h_pd_ne (by linear_combination h2)
    · intro h0
      have h1 := congrArg (rename s1Collapse4) h0
      rw [map_zero, rename_rename, rename_rename] at h1
      have hcomp : (s1Collapse4 ∘ w23ToW13Sub) ∘ u2ToU1Sub = s1Collapse4 := funext s1Collapse4_comp_w23ToW13_u2ToU1
      rw [hcomp] at h1; exact hz.hAs1 h1
  -- Common helper: `collapseUpperProf P u2ToU1Init a r = upperProf P (a ∘ u2ToU1Init) r`, and `B(U_4) = 0`, `A(U_4) = 0`!
  have hcol_eq (a : InitialData 4 K) (r : Fin 5) : collapseUpperProf P u2ToU1Init a r = upperProf P (a ∘ u2ToU1Init) r := by
    ext u; unfold upperProf; rw [collapseUpperProf_eq_sweepProf, collapseUpperProf_eq_sweepProf]
    unfold sweepProf lowerZ; split_ifs <;> rfl
  have hU4_ren (a : InitialData 4 K) (Q : MvPolynomial NonTop4 K) :
      eval (upperProf P (a ∘ u2ToU1Init) 4) Q = eval (upperProf P (a ∘ u2ToU1Init) 4) (rename u2ToU1Sub Q) := by
    rw [eval_rename]; refine congrArg (fun f ↦ eval f Q) (funext fun u ↦ ?_); dsimp only [Function.comp_apply]
    by_cases hu : u = u2SubB
    · subst hu; simp only [u2ToU1Sub, ite_true]
      rw [upperProf_eq_of_lt_eq P (a ∘ u2ToU1Init) 4 u2SubB w23_3V (by decide) (by decide),
        upperProf_eq_of_lt_eq P (a ∘ u2ToU1Init) 4 u1SubB w13_3V (by decide) (by decide)]
      simp [u2ToU1Init]
    · simp [u2ToU1Sub, hu]
  -- Nonzero polynomial `G_U0` guaranteeing `eval (upperProf P (a ∘ u2ToU1Init) 0) (topBSub P) ≠ 0` and all `A(L_m), B(L_m) ≠ 0`:
  let u0w23V : InitialVertex 4 := ⟨Fin.insertNth 0 true w23SubB.1, by decide⟩
  let G_base : MvPolynomial (InitialVertex 4) K :=
    rename u2ToU1Init (lowerA4 (polyFn P) 0) * rename u2ToU1Init (lowerA4 (polyFn P) 1) *
    rename u2ToU1Init (lowerA4 (polyFn P) 2) * rename u2ToU1Init (lowerA4 (polyFn P) 3) *
    rename u2ToU1Init (lowerA4 (polyFn P) 4) *
    rename u2ToU1Init (lowerB4 (polyFn P) 0) * rename u2ToU1Init (lowerB4 (polyFn P) 1) *
    rename u2ToU1Init (lowerB4 (polyFn P) 2) * rename u2ToU1Init (lowerB4 (polyFn P) 3) *
    X u0w23V * clearedUpperEval4 P 0 B2'
  have hG_base_ne : G_base ≠ 0 := by
    have hL1A : rename u2ToU1Init (lowerA4 (polyFn P) 1) ≠ 0 := by
      rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 1 _ (Or.inl rfl) (topASub_ne_zero_of_allDeg hz.cand)
    have hL2A : rename u2ToU1Init (lowerA4 (polyFn P) 2) ≠ 0 := by
      rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (topASub_ne_zero_of_allDeg hz.cand)
    have hL4A : rename u2ToU1Init (lowerA4 (polyFn P) 4) ≠ 0 := by
      rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 4 _ (Or.inr (Or.inr rfl)) (topASub_ne_zero_of_allDeg hz.cand)
    have hL1B : rename u2ToU1Init (lowerB4 (polyFn P) 1) ≠ 0 := by
      rw [lowerB4_eq_rename_topBSub hMA, rename_rename]; exact hcomp_L_ne 1 _ (Or.inl rfl) (topBSub_ne_zero_of_allDeg hz.cand)
    have hL2B : rename u2ToU1Init (lowerB4 (polyFn P) 2) ≠ 0 := by
      rw [lowerB4_eq_rename_topBSub hMA, rename_rename]; exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (topBSub_ne_zero_of_allDeg hz.cand)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hL0A_ne hL1A) hL2A) hL3A_ne) hL4A) hL0B_ne) hL1B) hL2B) hL3B_ne)
      (MvPolynomial.X_ne_zero _))
      (clearedUpperEval4_ne_zero hz.cand (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_ne hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1)
  have hA4_van (a : InitialData 4 K) (ha : eval a G_base ≠ 0) :
      eval (upperProf P (a ∘ u2ToU1Init) 4) (topASub P) = 0 ∧
        lowerZ P id (a ∘ u2ToU1Init) 0 ≠ 0 := by
    simp only [G_base, map_mul, eval_rename, eval_X, mul_ne_zero_iff] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hA2⟩, hA3⟩, hA4⟩, hB0⟩, hB1⟩, hB2⟩, hB3⟩, hw23⟩, hcl0⟩ := ha
    have haA : ∀ m : Fin 5, eval (a ∘ u2ToU1Init) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      fin_cases m
      · exact hA0
      · exact hA1
      · exact hA2
      · exact hA3
      · exact hA4
    have hZ_ne (m : Fin 5) (hBm : eval (a ∘ u2ToU1Init) (lowerB4 (polyFn P) m) ≠ 0) :
        lowerZ P id (a ∘ u2ToU1Init) m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hBm) (haA m)
    have hL4_eq : (a ∘ u2ToU1Init) ∘ lowerInitSub 4 = a ∘ lowerInitSub 4 := by
      ext u; exact congrArg a (u2ToU1Init_comp_lowerInitSub_4 u)
    have haA4_plain : eval a (lowerA4 (polyFn P) 4) ≠ 0 := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, ← hL4_eq]
      simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hA4
    rw [eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 a haA4_plain] at hcl0
    have hU0_B2'_eq : eval (upperProf P (a ∘ u2ToU1Init) 0) B2' = eval (upperProf P a 0) B2' := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hu3 : u = w3Sub 3
      · subst hu3
        rw [← show upSlot 0 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide), upperProf_upSlot P _ (by decide)]
        unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, hL4_eq]
      · have hw_lt : Cube.weight (Fin.insertNth 0 true u.1) < 4 := by
          have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
              Cube.weight (Fin.insertNth 0 true x.1) < 4 := by decide
          exact hc u (fun h ↦ hB2'_dead.1 (h ▸ hu)) (fun h ↦ hB2'_dead.2.1 (h ▸ hu)) (fun h ↦ hB2'_dead.2.2.1 (h ▸ hu)) hu3
        rw [upperProf_of_lt P _ 0 u hw_lt, upperProf_of_lt P _ 0 u hw_lt]
        exact congrArg a (u2ToU1Init_upper0_fix u hw_lt)
    have hBU0_ne : eval (upperProf P (a ∘ u2ToU1Init) 0) (topBSub P) ≠ 0 := by
      rw [hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [map_mul, eval_X,
        ← show upSlot 0 1 = w3Sub 0 by decide, ← show upSlot 0 2 = w3Sub 1 by decide,
        ← show upSlot 0 3 = w3Sub 2 by decide,
        upperProf_upSlot P _ (by decide : (1 : Fin 5) ≠ 0),
        upperProf_upSlot P _ (by decide : (2 : Fin 5) ≠ 0),
        upperProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 0),
        upperProf_eq_of_lt_eq P _ 0 w23SubB u0w23V (by decide) rfl, hU0_B2'_eq]
      have hu0_fix : (a ∘ u2ToU1Init) u0w23V = a u0w23V := congrArg a (u2ToU1Init_upper0_fix w23SubB (by decide))
      rw [hu0_fix]
      exact mul_ne_zero (hZ_ne 1 hB1)
        (mul_ne_zero (mul_ne_zero hw23 (hZ_ne 2 hB2)) (mul_ne_zero (hZ_ne 3 hB3) (right_ne_zero_of_mul hcl0)))
    have hBU4_0 : eval (upperProf P (a ∘ u2ToU1Init) 4) (topBSub P) = 0 := by
      rw [hU4_ren a (topBSub P), hB_u2, map_zero]
    have hcr := cross_upperProf hz.cand (a ∘ u2ToU1Init) 4 0 haA
    rw [hBU4_0, zero_mul] at hcr
    exact ⟨(mul_eq_zero.mp hcr.symm).resolve_left hBU0_ne, hZ_ne 0 hB0⟩
  -- Step 5.4: Split on `rename u2ToU1Sub (g11 P) = 0` (5a: 3-lower sweep on `A1 P`) vs `≠ 0` (5b: 4-lower sweep on `topASub P`)!
  have hcontra (hA_u2 : rename u2ToU1Sub (topASub P) = 0) : False := by
    have h0 := congrArg (rename s1Collapse4) hA_u2
    rw [map_zero, rename_rename, show s1Collapse4 ∘ u2ToU1Sub = s1Collapse4 from funext s1Collapse4_comp_u2ToU1Sub] at h0
    exact hz.hAs1 h0
  by_cases hg11_u2 : rename u2ToU1Sub (g11 P) = 0
  · -- **Sub-branch 5a (`rename u2ToU1Sub (g11 P) = 0`):** 3-lower sweep `k = ![2, 3, 1]` on `F = A1 P`!
    have hA0_u2 : rename u2ToU1Sub (A0 P) = 0 := by
      rw [hz.A0_eq, hA011_eq, hg10_h_eq]
      simp only [map_mul, map_add, hg10_u2, hg11_u2, mul_zero, add_zero]
    let k5a : Fin 3 → Fin 5 := ![2, 3, 1]
    let v5a : Fin 3 → InitialVertex 4 := ![e24V, lowerInitSub 3 u2SubB, e14V]
    have hM5a : G_base * (∏ j : Fin 3, rename u2ToU1Init (lowerA4 (polyFn P) (k5a j))) *
        (∏ j : Fin 3, lowerNC P u2ToU1Init (k5a j) (v5a j) (0 : K) (1 : K)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hG_base_ne ?_) ?_
      · rw [Finset.prod_ne_zero_iff]; intro j _
        fin_cases j
        · rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (topASub_ne_zero_of_allDeg hz.cand)
        · exact hL3A_ne
        · rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 1 _ (Or.inl rfl) (topASub_ne_zero_of_allDeg hz.cand)
      · rw [Finset.prod_ne_zero_iff]; intro j _
        fin_cases j
        · change lowerNC P u2ToU1Init 2 e24V (0 : K) (1 : K) ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 2 e24V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hz.cand.multiAffine (w3Sub 3))
        · change lowerNC P u2ToU1Init 3 (lowerInitSub 3 u2SubB) (0 : K) (1 : K) ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 3 (lowerInitSub 3 u2SubB) u2SubB (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hL3W_ne
        · change lowerNC P u2ToU1Init 1 e14V (0 : K) (1 : K) ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 1 e14V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hcomp_L_ne 1 _ (Or.inl rfl) (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hz.cand.multiAffine (w3Sub 3))
    have hA1_u2 : rename u2ToU1Sub (A1 P) = 0 :=
      rename_eq_zero_of_sweepN_collapse hMA u2ToU1Init 4 k5a (by decide) (by decide) v5a
        (by decide) (by decide) u2ToU1Sub u2ToU1Init_upper4_fac u2ToU1Init_upper4_fix
        G_base (fun _ ↦ 0) (fun _ ↦ 1) hM5a (A1 P)
        (fun m hm4 hmk g val ↦ by
          have hm0 : m = 0 := by
            have hc : ∀ x : Fin 5, x ≠ 4 → x ≠ 2 → x ≠ 3 → x ≠ 1 → x = 0 := by decide
            exact hc m hm4 (fun h ↦ hmk 0 h.symm) (fun h ↦ hmk 1 h.symm) (fun h ↦ hmk 2 h.symm)
          subst hm0
          rw [show upSlot 4 0 = w3Sub 0 by decide]
          exact eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) g val)
        (fun a haG _ ↦ by
          rw [hcol_eq a 4]
          obtain ⟨hAU4, hZ0⟩ := hA4_van a haG
          rw [hz.A_eq, map_add, map_mul, eval_X, hU4_ren a (A0 P), hA0_u2, map_zero, zero_add,
            ← show upSlot 4 0 = w3Sub 0 by decide, upperProf_upSlot P _ (by decide : (0 : Fin 5) ≠ 4)] at hAU4
          exact (mul_eq_zero.mp hAU4).resolve_left hZ0)
    exact hcontra (by rw [hz.A_eq, map_add, map_mul, hA0_u2, hA1_u2, mul_zero, add_zero])
  · -- **Sub-branch 5b (`rename u2ToU1Sub (g11 P) ≠ 0`):** 4-lower sweep `k = ![3, 0, 1, 2]` on `F = topASub P`!
    have hL0W_ne : rename (u2ToU1Init ∘ lowerInitSub 0) (wronskianSub P u2SubB) ≠ 0 := by
      rw [wronskianSub_u2_of_rename_u2ToU1_eq_zero hMA hB_u2, hren_L0_eq, map_neg, map_mul]
      refine rename_lowerInitSub_ne_zero 0 (neg_ne_zero.mpr (mul_ne_zero ?_ ?_))
      · intro h0
        rw [hpdB_eq] at h0
        simp only [map_mul, map_add, rename_C, rename_X,
          show w13ToW03Sub (w3Sub 0) = w3Sub 0 by decide, show w13ToW03Sub w23SubB = w23SubB by decide,
          show w13ToW03Sub (w3Sub 1) = w3Sub 1 by decide, show w13ToW03Sub (w3Sub 2) = w3Sub 2 by decide,
          show w13ToW03Sub w03SubB = w03SubB by decide, show w13ToW03Sub u3SubB = u3SubB by decide,
          show w13ToW03Sub w13SubB = w03SubB by decide,
          hren_w13_fix (pderiv u2SubB g10_h) (notMem_vars_pd_of_notMem _ _ _ hg10_h_dead.2.2.2.2.1),
          hren_w13_fix (pderiv u2SubB f11_w) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.2))] at h0
        have hfac : X (w3Sub 0) * X w23SubB * X (w3Sub 1) * X (w3Sub 2) * X w03SubB *
            (C c * X u3SubB * pderiv u2SubB g10_h + X w03SubB * pderiv u2SubB f11_w) = 0 := by linear_combination h0
        have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
          (MvPolynomial.X_ne_zero _))
        have h2 := congrArg (evalZeroVar w03SubB) h1
        simp only [map_zero, map_add, map_mul, evalZeroVar_C, evalZeroVar_X_self, zero_mul, add_zero,
          evalZeroVar_X_of_ne (by decide : u3SubB ≠ w03SubB),
          evalZeroVar_eq_self_of_notMem (notMem_vars_pd_of_notMem _ _ _ hg10_h_dead.2.2.2.2.2.2)] at h2
        exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hc_ne) (MvPolynomial.X_ne_zero u3SubB)) hg10_h_pd_ne (by linear_combination h2)
      · intro h0
        have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
        have hw13_g11_u2 : w13SubB ∉ (rename u2ToU1Sub (g11 P)).vars :=
          hnotMem_rename u2ToU1Sub _ w13SubB fun x hx (heq : u2ToU1Sub x = w13SubB) ↦
            hg11_dead.2.2.2.2 (((by decide : ∀ y : NonTop4, u2ToU1Sub y = w13SubB → y = w13SubB) x heq) ▸ hx)
        rw [hz.A_eq, hz.A0_eq, hA011_eq, hg10_h_eq] at h1
        simp only [map_zero, map_add, map_mul, rename_X, hg10_u2, mul_zero, zero_add,
          show u2ToU1Sub w23SubB = w23SubB by decide, show u2ToU1Sub (w3Sub 1) = w3Sub 1 by decide,
          show u2ToU1Sub w13SubB = w13SubB by decide, show u2ToU1Sub (w3Sub 2) = w3Sub 2 by decide,
          show u2ToU1Sub (w3Sub 0) = w3Sub 0 by decide,
          show w13ToW03Sub w23SubB = w23SubB by decide, show w13ToW03Sub (w3Sub 1) = w3Sub 1 by decide,
          show w13ToW03Sub w13SubB = w03SubB by decide, show w13ToW03Sub (w3Sub 2) = w3Sub 2 by decide,
          show w13ToW03Sub (w3Sub 0) = w3Sub 0 by decide,
          hren_w13_fix (rename u2ToU1Sub (g11 P)) hw13_g11_u2,
          evalZeroVar_X_self, zero_mul, add_zero,
          evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
          evalZeroVar_X_of_ne (by decide : w03SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
          evalZeroVar_eq_self_of_notMem (hnotMem_rename u2ToU1Sub _ (w3Sub 0) fun x hx (heq : u2ToU1Sub x = w3Sub 0) ↦
            hg11_dead.1 (((by decide : ∀ y : NonTop4, u2ToU1Sub y = w3Sub 0 → y = w3Sub 0) x heq) ▸ hx))] at h1
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w23SubB) (MvPolynomial.X_ne_zero (w3Sub 1)))
          (MvPolynomial.X_ne_zero w03SubB)) (MvPolynomial.X_ne_zero (w3Sub 2))) hg11_u2 (by linear_combination h1)
    let k5b : Fin 4 → Fin 5 := ![3, 0, 1, 2]
    let v5b : Fin 4 → InitialVertex 4 := ![lowerInitSub 3 u2SubB, lowerInitSub 0 u2SubB, e14V, e24V]
    have hM5b : G_base * (∏ j : Fin 4, rename u2ToU1Init (lowerA4 (polyFn P) (k5b j))) *
        (∏ j : Fin 4, lowerNC P u2ToU1Init (k5b j) (v5b j) (0 : K) (1 : K)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hG_base_ne ?_) ?_
      · rw [Finset.prod_ne_zero_iff]; intro j _
        fin_cases j
        · exact hL3A_ne
        · exact hL0A_ne
        · rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 1 _ (Or.inl rfl) (topASub_ne_zero_of_allDeg hz.cand)
        · rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (topASub_ne_zero_of_allDeg hz.cand)
      · rw [Finset.prod_ne_zero_iff]; intro j _
        fin_cases j
        · change lowerNC P u2ToU1Init 3 (lowerInitSub 3 u2SubB) (0 : K) (1 : K) ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 3 (lowerInitSub 3 u2SubB) u2SubB (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hL3W_ne
        · change lowerNC P u2ToU1Init 0 (lowerInitSub 0 u2SubB) (0 : K) (1 : K) ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 0 (lowerInitSub 0 u2SubB) u2SubB (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hL0W_ne
        · change lowerNC P u2ToU1Init 1 e14V (0 : K) (1 : K) ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 1 e14V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hcomp_L_ne 1 _ (Or.inl rfl) (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hz.cand.multiAffine (w3Sub 3))
        · change lowerNC P u2ToU1Init 2 e24V (0 : K) (1 : K) ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 2 e24V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hz.cand.multiAffine (w3Sub 3))
    exact hcontra (rename_eq_zero_of_sweepN_collapse hMA u2ToU1Init 4 k5b (by decide) (by decide) v5b
      (by decide) (by decide) u2ToU1Sub u2ToU1Init_upper4_fac u2ToU1Init_upper4_fix
      G_base (fun _ ↦ 0) (fun _ ↦ 1) hM5b (topASub P)
      (fun m hm4 hmk _ _ ↦ by
        exfalso
        have hc : ∀ x : Fin 5, x ≠ 4 → x ≠ 3 → x ≠ 0 → x ≠ 1 → x ≠ 2 → False := by decide
        exact hc m hm4 (fun h ↦ hmk 0 h.symm) (fun h ↦ hmk 1 h.symm) (fun h ↦ hmk 2 h.symm) (fun h ↦ hmk 3 h.symm))
      (fun a haG _ ↦ by rw [hcol_eq a 4]; exact (hA4_van a haG).1))

/-- **Subcase `4B-2` complete (`f₁₀ = 0, g₁₀ ≠ 0 → False`):** Steps 4 and 5, using `subcase_4B2_steps123`. -/
theorem subcase_4B2_kill [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) : False := by
  obtain ⟨c, hc_ne, hf01_eq_c⟩ := hz.subcase_4B2_step4a hf10 hg10
  obtain ⟨hlow_eq, hf11_w03⟩ := hz.subcase_4B2_step4b hf10 hg10 hc_ne hf01_eq_c
  obtain ⟨hg10_u2, hB_u2, hg10_h_pd_ne⟩ := hz.subcase_4B2_step5_u2 hf10 hg10 hc_ne hf01_eq_c hlow_eq hf11_w03
  exact hz.subcase_4B2_step5_sweep hf10 hg10 hc_ne hf01_eq_c hf11_w03 hg10_u2 hB_u2 hg10_h_pd_ne

/-- **Subcase `4B-2` summary:** Under `AllZeroHyp P`, we have `g₁₀ = 0` (alongside `f₁₀ = 0`). -/
theorem g10_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    g10 P = 0 := by
  by_contra hg10
  exact hz.subcase_4B2_kill hz.f10_eq_zero hg10

/-- **Subcase `4B-4a/b`:** With `f₁₀ = g₁₀ = 0`, we have `W_{w₁₃}(B', A') = 0`, equivalently
`B' * g₀₁ = A' * f₀₁`, where `A011 = y₂ * A'` and `B111 = y₂ * B'`. -/
theorem B'_mul_g01_eq_A'_mul_f01 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    pderiv (w3Sub 2) (B111 P) * g01 P = pderiv (w3Sub 2) (A011 P) * f01 P ∧
      pairWronskian (pderiv (w3Sub 2) (B111 P)) (pderiv (w3Sub 2) (A011 P)) w13SubB = 0 := by
  have hMA := hz.cand.multiAffine
  have hf10 := hz.f10_eq_zero
  have hg10 := hz.g10_eq_zero
  set A' := pderiv (w3Sub 2) (A011 P)
  set B' := pderiv (w3Sub 2) (B111 P)
  have hA011_eq : A011 P = X (w3Sub 2) * A' := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (A011 P)) = g10 P from rfl, hg10] at h1
    have h2 : A' = g01 P + X w13SubB * g11 P := by
      have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.A011_deg (w3Sub 2) w13SubB)
      change A' = X w13SubB * g11 P + g01 P at hd; linear_combination hd
    rw [h2]; linear_combination h1
  have hB111_eq : B111 P = X (w3Sub 2) * B' := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hf10] at h1
    have h2 : B' = f01 P + X w13SubB * f11 P := by
      have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.B111_deg (w3Sub 2) w13SubB)
      change B' = X w13SubB * f11 P + f01 P at hd; linear_combination hd
    rw [h2]; linear_combination h1
  have hA'_ne : A' ≠ 0 := fun h0 ↦ hz.A011_ne (by rw [hA011_eq, h0, mul_zero])
  have hB'_ne : B' ≠ 0 := fun h0 ↦ hz.B111_ne (by rw [hB111_eq, h0, mul_zero])
  have hA'_deg : ∀ v, A'.degreeOf v ≤ 1 := deg_le_one_pd hz.A011_deg _
  have hB'_deg : ∀ v, B'.degreeOf v ≤ 1 := deg_le_one_pd hz.B111_deg _
  have hA'_dead : w3Sub 0 ∉ A'.vars ∧ w3Sub 1 ∉ A'.vars ∧ w3Sub 2 ∉ A'.vars ∧ w23SubB ∉ A'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2⟩
  have hB'_dead : w3Sub 0 ∉ B'.vars ∧ w3Sub 1 ∉ B'.vars ∧ w3Sub 2 ∉ B'.vars ∧ w23SubB ∉ B'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2⟩
  -- Apply `pairWronskian_eq_zero_of_solo_direct_upper` on `U_1` with `e03V = U_1.w13`!
  -- From `AZ1_of_A34`, cancel `y₂` on `L_0, L_1, U_0, U_1`!
  let G := lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 * lowerB4 (polyFn P) 3 *
    X e03V * X e13V * rename (lowerInitSub 0) B' * rename (lowerInitSub 1) A' * clearedUpperEval4 P 0 A'
  have hG : G ≠ 0 := by
    have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
    have hB3_ne : lowerB4 (polyFn P) 3 ≠ 0 := by
      rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero 3 (topBSub_ne_zero_of_allDeg hz.cand)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hA_ne 3) (hA_ne 4)) hB3_ne) (MvPolynomial.X_ne_zero e03V)) (MvPolynomial.X_ne_zero e13V))
      (rename_lowerInitSub_ne_zero 0 hB'_ne)) (rename_lowerInitSub_ne_zero 1 hA'_ne))
      (clearedUpperEval4_ne_zero hz.cand (by decide : (0 : Fin 5) ≠ 4) hA'_deg hA'_ne hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1)
  have hW : pairWronskian B' A' w13SubB = 0 := by
    refine pairWronskian_eq_zero_of_solo_direct_upper hz.cand 1 e03V w13SubB (by decide) (by decide)
      (hB'_deg w13SubB) (hA'_deg w13SubB)
      (fun m hm1 hmem ↦ by
        by_cases hm4 : m = 4
        · subst hm4; decide
        · exfalso
          rcases upSlot_mem_012 1 m hm1 hm4 with h0 | h1 | h2
          · exact hB'_dead.1 (h0 ▸ hmem)
          · exact hB'_dead.2.1 (h1 ▸ hmem)
          · exact hB'_dead.2.2.1 (h2 ▸ hmem))
      (fun m hm1 hmem ↦ by
        by_cases hm4 : m = 4
        · subst hm4; decide
        · exfalso
          rcases upSlot_mem_012 1 m hm1 hm4 with h0 | h1 | h2
          · exact hA'_dead.1 (h0 ▸ hmem)
          · exact hA'_dead.2.1 (h1 ▸ hmem)
          · exact hA'_dead.2.2.1 (h2 ▸ hmem))
      G hG
      (fun a ↦ eval (a ∘ lowerInitSub 0) B' * eval (a ∘ lowerInitSub 1) A' * eval (upperProf P a 0) A')
      (fun a ↦ eval (a ∘ lowerInitSub 1) B' * eval (a ∘ lowerInitSub 0) A' * eval (upperProf P a 0) B')
      (fun a haG haA ↦ by
        simp only [G, map_mul, eval_rename, mul_ne_zero_iff] at haG
        obtain ⟨⟨⟨_, hL0B⟩, hL1A⟩, hcl0⟩ := haG
        rw [eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hA'_deg hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1 a (haA 4)] at hcl0
        exact mul_ne_zero (mul_ne_zero hL0B hL1A) (right_ne_zero_of_mul hcl0))
      (fun a t ↦ by
        have hL0B : eval (update a e03V t ∘ lowerInitSub 0) B' = eval (a ∘ lowerInitSub 0) B' := by
          rw [comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide), eval_update_of_notMem hB'_dead.2.2.1]
        have hL1A : eval (update a e03V t ∘ lowerInitSub 1) A' = eval (a ∘ lowerInitSub 1) A' := by
          rw [comp_update_lower_of_bit_true 1 (by decide : e03V.1 1 = true)]
        have hU0A : eval (upperProf P (update a e03V t) 0) A' = eval (upperProf P a 0) A' :=
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e03V.1 4 = true) hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) a t
        rw [hL0B, hL1A, hU0A])
      (fun a t ↦ by
        have hL1B : eval (update a e03V t ∘ lowerInitSub 1) B' = eval (a ∘ lowerInitSub 1) B' := by
          rw [comp_update_lower_of_bit_true 1 (by decide : e03V.1 1 = true)]
        have hL0A : eval (update a e03V t ∘ lowerInitSub 0) A' = eval (a ∘ lowerInitSub 0) A' := by
          rw [comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide), eval_update_of_notMem hA'_dead.2.2.1]
        have hU0B : eval (upperProf P (update a e03V t) 0) B' = eval (upperProf P a 0) B' :=
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e03V.1 4 = true) hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) a t
        rw [hL1B, hL0A, hU0B])
      (fun a haG haA ↦ by
        simp only [G, map_mul, eval_X, mul_ne_zero_iff] at haG
        obtain ⟨⟨⟨⟨⟨⟨⟨haA3, haA4⟩, haB3⟩, hae03⟩, hae13⟩, _⟩, _⟩, _⟩ := haG
        have h0 := hz.AZ1_of_A34 a haA3 haA4
        rw [hA011_eq, hB111_eq] at h0
        have hu0 : upperProf P a 0 (w3Sub 2) = lowerZ P id a 3 := by
          rw [← show upSlot 0 3 = w3Sub 2 by decide]; exact upperProf_upSlot P a (by decide : (3 : Fin 5) ≠ 0)
        have hu1 : upperProf P a 1 (w3Sub 2) = lowerZ P id a 3 := by
          rw [← show upSlot 1 3 = w3Sub 2 by decide]; exact upperProf_upSlot P a (by decide : (3 : Fin 5) ≠ 1)
        simp only [map_mul, eval_X,
          show (a ∘ lowerInitSub 0) (w3Sub 2) = a e03V from congrArg a (by decide),
          show (a ∘ lowerInitSub 1) (w3Sub 2) = a e13V from congrArg a (by decide),
          hu0, hu1] at h0
        have hZ3_ne : lowerZ P id a 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr haB3) haA3
        have hfac : (a e03V * a e13V * lowerZ P id a 3 * lowerZ P id a 3) *
            (eval (upperProf P a 1) B' * (eval (a ∘ lowerInitSub 0) B' * eval (a ∘ lowerInitSub 1) A' * eval (upperProf P a 0) A') -
             eval (upperProf P a 1) A' * (eval (a ∘ lowerInitSub 1) B' * eval (a ∘ lowerInitSub 0) A' * eval (upperProf P a 0) B')) = 0 := by
          linear_combination -h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hae03 hae13) hZ3_ne) hZ3_ne)))
  have hrel : B' * g01 P = A' * f01 P := by
    have hB'd : B' = f01 P + X w13SubB * f11 P := by
      have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.B111_deg (w3Sub 2) w13SubB)
      change B' = X w13SubB * f11 P + f01 P at hd; linear_combination hd
    have hA'd : A' = g01 P + X w13SubB * g11 P := by
      have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.A011_deg (w3Sub 2) w13SubB)
      change A' = X w13SubB * g11 P + g01 P at hd; linear_combination hd
    have hW' := hW
    rw [pairWronskian_eq_pderiv_evalZeroVar (hB'_deg w13SubB) (hA'_deg w13SubB)] at hW'
    change f11 P * g01 P - f01 P * g11 P = 0 at hW'
    rw [hB'd, hA'd]; linear_combination X w13SubB * hW'
  exact ⟨hrel, hW⟩

/-- **Subcase `4B-4a/b` kill:** `f₀₁ = 0 ↔ g₀₁ = 0`. -/
theorem f01_eq_zero_iff_g01_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    f01 P = 0 ↔ g01 P = 0 := by
  have hrel := hz.B'_mul_g01_eq_A'_mul_f01.1
  have hA'_ne : pderiv (w3Sub 2) (A011 P) ≠ 0 := fun h0 ↦ hz.A011_ne (by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (A011 P)) = g10 P from rfl, hz.g10_eq_zero] at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.A011_deg (w3Sub 2) w13SubB)
    change pderiv (w3Sub 2) (A011 P) = X w13SubB * g11 P + g01 P at h2
    rw [h0] at h2; linear_combination h1 - X (w3Sub 2) * h2)
  have hB'_ne : pderiv (w3Sub 2) (B111 P) ≠ 0 := fun h0 ↦ hz.B111_ne (by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hz.f10_eq_zero] at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.B111_deg (w3Sub 2) w13SubB)
    change pderiv (w3Sub 2) (B111 P) = X w13SubB * f11 P + f01 P at h2
    rw [h0] at h2; linear_combination h1 - X (w3Sub 2) * h2)
  constructor
  · intro hf0; rw [hf0, mul_zero] at hrel; exact (mul_eq_zero.mp hrel).resolve_left hB'_ne
  · intro hg0; rw [hg0, mul_zero] at hrel; exact (mul_eq_zero.mp hrel.symm).resolve_left hA'_ne

end AllZeroHyp

end BranchIIbStep1B2

end
end IntegrableSystems.BHCC.GlobalO1LevelInf
