module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep1A2

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 1C (`Step1A3`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of:
1. Global cleared identities `hEq3_of_A34`, `AZ1_of_A34`, `AZ2_cleared`;
2. Subcase `4B-1` (`g₁₀ = 0 ∧ f₁₀ ≠ 0 → False`);
3. Export `AllZeroHyp.f10_eq_zero` (`f₁₀ = 0`, combining `4B-1` and `4B-3`).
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

section BranchIIbStep1A3

variable {K : Type*} [Field K]

namespace AllZeroHyp

/-! ## 3. Cleared Global Identities (`hEq3`, `AZ1`, `AZ2`) and Subcase `4B-1` (`g₁₀ = 0, f₁₀ ≠ 0`) -/

/-- `(hEq_3)` holds at EVERY `a` where `eval a (lowerA4 3) ≠ 0` and `eval a (lowerA4 4) ≠ 0`. -/
theorem hEq3_of_A34 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (a : InitialData 4 K)
    (haA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0) (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
    eval (upperProf P a 2) (B111 P) *
      (eval (a ∘ lowerInitSub 0) (A110 P) *
        (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
          eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a 3) (g01 P)) -
       eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 0) (B111 P) *
        eval (upperProf P a 3) (a111_0 P)) =
    eval (upperProf P a 2) (A011 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
      (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (f10 P) -
        eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a 3) (f01 P)) := by
  have hMA := hz.cand.multiAffine
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hf10_deg : ∀ v, (f10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A111_deg _) _
  have hg10_012 : w3Sub 0 ∉ (g10 P).vars ∧ w3Sub 1 ∉ (g10 P).vars ∧ w3Sub 2 ∉ (g10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1), notMem_vars_evalZeroVar _ _⟩
  have hg01_012 : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2)))⟩
  have hf10_012 : w3Sub 0 ∉ (f10 P).vars ∧ w3Sub 1 ∉ (f10 P).vars ∧ w3Sub 2 ∉ (f10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1), notMem_vars_evalZeroVar _ _⟩
  have hf01_012 : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)))⟩
  have ha111_012 : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)⟩
  let E : MvPolynomial (InitialVertex 4) K :=
    clearedUpperEval34 P 2 (B111 P) *
      (rename (lowerInitSub 0) (A110 P) *
        (rename (lowerInitSub 2) (A011 P) * clearedUpperEval4 P 3 (g10 P) -
          rename (lowerInitSub 2) (B111 P) * clearedUpperEval4 P 3 (g01 P)) -
       rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 0) (B111 P) *
        clearedUpperEval4 P 3 (a111_0 P)) -
    clearedUpperEval34 P 2 (A011 P) * rename (lowerInitSub 0) (A110 P) *
      (rename (lowerInitSub 2) (A011 P) * clearedUpperEval4 P 3 (f10 P) -
        rename (lowerInitSub 2) (B111 P) * clearedUpperEval4 P 3 (f01 P))
  have hE_zero : E = 0 := by
    have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
    have hB1_ne : lowerB4 (polyFn P) 1 ≠ 0 := by
      rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero 1 (topBSub_ne_zero_of_allDeg hz.cand)
    let Gopen : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 1 *
        X e01V * X w0V * X e12V * rename (lowerInitSub 0) (B111 P) *
        rename (lowerInitSub 0) (A110 P) * rename (lowerInitSub 2) (A011 P)
    have hGopen : Gopen ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) hB1_ne)
        (MvPolynomial.X_ne_zero e01V)) (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e12V))
        (rename_lowerInitSub_ne_zero 0 hz.B111_ne)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
        (rename_lowerInitSub_ne_zero 2 hz.A011_ne)
    refine eq_zero_of_mul_eq_zero_right hGopen (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hbG : eval b Gopen = 0
    · rw [map_mul, hbG, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [Gopen, map_mul, map_prod, eval_X, eval_rename] at hbG
      have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG))))))))
          m (Finset.mem_univ m)
      have hbB1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG))))))
      have hbe01 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul hbG)))))
      have hbw0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul hbG))))
      have hbe12 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG)))
      have hbL0B := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG))
      have hbL0A := right_ne_zero_of_mul (left_ne_zero_of_mul hbG)
      have hbL2A := right_ne_zero_of_mul hbG
      have hZ1 : lowerZ P id b 1 ≠ 0 := by
        rw [lowerZ_id_eq hMA]; exact div_ne_zero (neg_ne_zero.mpr (by simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hbB1))
          (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA 1)
      have h0 := hz.hEq 3 (Or.inl rfl) b hbe01 hbw0 hbe12 hbL0B hbL0A hbL2A (fun m _ _ ↦ hbA m) hZ1
      simp only [E, map_sub, map_mul, eval_rename,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b (hbA 3) (hbA 4),
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 b (hbA 3) (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_012.1 hg10_012.2.1 hg10_012.2.2 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) ha111_deg ha111_012.1 ha111_012.2.1 ha111_012.2.2 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2 b (hbA 4)]
      linear_combination eval b (lowerA4 (polyFn P) 3) * (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h0
  have hev := congrArg (MvPolynomial.eval a) hE_zero
  simp only [E, map_zero, map_sub, map_mul, eval_rename,
    eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
      hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a haA3 haA4,
    eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
      hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 a haA3 haA4,
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_012.1 hg10_012.2.1 hg10_012.2.2 a haA4,
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2 a haA4,
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) ha111_deg ha111_012.1 ha111_012.2.1 ha111_012.2.2 a haA4,
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2 a haA4,
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2 a haA4] at hev
  have hfac : eval a (lowerA4 (polyFn P) 3) * (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
      (eval (upperProf P a 2) (B111 P) *
        (eval (a ∘ lowerInitSub 0) (A110 P) *
          (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
            eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a 3) (g01 P)) -
         eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 0) (B111 P) *
          eval (upperProf P a 3) (a111_0 P)) -
       eval (upperProf P a 2) (A011 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
        (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (f10 P) -
          eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a 3) (f01 P))) = 0 := by
    linear_combination hev
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haA3 (pow_ne_zero 2 haA4)))

/-- `(AZ1)` holds at EVERY `a` where `eval a (lowerA4 3) ≠ 0` and `eval a (lowerA4 4) ≠ 0`. -/
theorem AZ1_of_A34 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (a : InitialData 4 K)
    (haA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0) (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
    eval (a ∘ lowerInitSub 1) (B111 P) * eval (a ∘ lowerInitSub 0) (A011 P) *
        eval (upperProf P a 0) (B111 P) * eval (upperProf P a 1) (A011 P) =
      eval (a ∘ lowerInitSub 0) (B111 P) * eval (a ∘ lowerInitSub 1) (A011 P) *
        eval (upperProf P a 0) (A011 P) * eval (upperProf P a 1) (B111 P) := by
  have hMA := hz.cand.multiAffine
  let E : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 1) (B111 P) * rename (lowerInitSub 0) (A011 P) *
      clearedUpperEval34 P 0 (B111 P) * clearedUpperEval34 P 1 (A011 P) -
    rename (lowerInitSub 0) (B111 P) * rename (lowerInitSub 1) (A011 P) *
      clearedUpperEval34 P 0 (A011 P) * clearedUpperEval34 P 1 (B111 P)
  have hE_zero : E = 0 := by
    have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
    have hB2_ne : lowerB4 (polyFn P) 2 ≠ 0 := by
      rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero 2 (topBSub_ne_zero_of_allDeg hz.cand)
    let Gopen : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 2 *
        X w0V * X e02V * X e12V * rename (lowerInitSub 0) (A011 P) * rename (lowerInitSub 1) (A011 P)
    have hGopen : Gopen ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) hB2_ne)
        (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e02V)) (MvPolynomial.X_ne_zero e12V))
        (rename_lowerInitSub_ne_zero 0 hz.A011_ne)) (rename_lowerInitSub_ne_zero 1 hz.A011_ne)
    refine eq_zero_of_mul_eq_zero_right hGopen (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hbG : eval b Gopen = 0
    · rw [map_mul, hbG, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [Gopen, map_mul, map_prod, eval_X, eval_rename] at hbG
      have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG))))))) m (Finset.mem_univ m)
      have hbB2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG)))))
      have hbw0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG))))
      have hbe02 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG)))
      have hbe12 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG))
      have hbL0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbG)
      have hbL1 := right_ne_zero_of_mul hbG
      have hZ2 : lowerZ P id b 2 ≠ 0 := by
        rw [lowerZ_id_eq hMA]; exact div_ne_zero (neg_ne_zero.mpr (by simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hbB2))
          (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA 2)
      have h0 := hz.AZ1 b hbL0 hbL1 hbw0 hbe02 hbe12 (fun m _ _ ↦ hbA m) hZ2
      simp only [E, map_sub, map_mul, eval_rename,
        eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
          hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b (hbA 3) (hbA 4),
        eval_clearedUpperEval34 (by decide : (1 : Fin 5) ≠ 3) (by decide : (1 : Fin 5) ≠ 4)
          hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 b (hbA 3) (hbA 4),
        eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
          hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 b (hbA 3) (hbA 4),
        eval_clearedUpperEval34 (by decide : (1 : Fin 5) ≠ 3) (by decide : (1 : Fin 5) ≠ 4)
          hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b (hbA 3) (hbA 4)]
      linear_combination (eval b (lowerA4 (polyFn P) 3) * eval b (lowerA4 (polyFn P) 4)) ^ 2 * h0
  have hev := congrArg (MvPolynomial.eval a) hE_zero
  simp only [E, map_zero, map_sub, map_mul, eval_rename,
    eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
      hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a haA3 haA4,
    eval_clearedUpperEval34 (by decide : (1 : Fin 5) ≠ 3) (by decide : (1 : Fin 5) ≠ 4)
      hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 a haA3 haA4,
    eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
      hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 a haA3 haA4,
    eval_clearedUpperEval34 (by decide : (1 : Fin 5) ≠ 3) (by decide : (1 : Fin 5) ≠ 4)
      hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a haA3 haA4] at hev
  have hfac : (eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4)) ^ 2 *
      (eval (a ∘ lowerInitSub 1) (B111 P) * eval (a ∘ lowerInitSub 0) (A011 P) *
        eval (upperProf P a 0) (B111 P) * eval (upperProf P a 1) (A011 P) -
       eval (a ∘ lowerInitSub 0) (B111 P) * eval (a ∘ lowerInitSub 1) (A011 P) *
        eval (upperProf P a 0) (A011 P) * eval (upperProf P a 1) (B111 P)) = 0 := by
    linear_combination hev
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (mul_ne_zero haA3 haA4)))

/-- `(AZ2)` holds as a global cleared identity in `MvPolynomial (InitialVertex 4) K`. -/
theorem AZ2_cleared [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    rename (lowerInitSub 2) (B111 P) * rename (lowerInitSub 0) (A110 P) *
      clearedUpperEval34 P 0 (B111 P) * clearedUpperEval34 P 2 (A011 P) =
    rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 0) (B111 P) *
      clearedUpperEval34 P 0 (A110 P) * clearedUpperEval34 P 2 (B111 P) := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB1_ne : lowerB4 (polyFn P) 1 ≠ 0 := by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero 1 (topBSub_ne_zero_of_allDeg hz.cand)
  let Gopen : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 1 *
      X e01V * X w0V * X e12V * rename (lowerInitSub 0) (A110 P) * rename (lowerInitSub 2) (A011 P)
  have hGopen : Gopen ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) hB1_ne)
      (MvPolynomial.X_ne_zero e01V)) (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e12V))
      (rename_lowerInitSub_ne_zero 0 hz.A110_ne)) (rename_lowerInitSub_ne_zero 2 hz.A011_ne)
  apply sub_eq_zero.mp
  refine eq_zero_of_mul_eq_zero_right hGopen (funext_zero_of_eval_zero fun b ↦ ?_)
  by_cases hbG : eval b Gopen = 0
  · rw [map_mul, hbG, mul_zero]
  · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
    simp only [Gopen, map_mul, map_prod, eval_X, eval_rename] at hbG
    have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG))))))) m (Finset.mem_univ m)
    have hbB1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG)))))
    have hbe01 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG))))
    have hbw0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG)))
    have hbe12 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbG))
    have hbL0 := right_ne_zero_of_mul (left_ne_zero_of_mul hbG)
    have hbL2 := right_ne_zero_of_mul hbG
    have hZ1 : lowerZ P id b 1 ≠ 0 := by
      rw [lowerZ_id_eq hMA]; exact div_ne_zero (neg_ne_zero.mpr (by simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hbB1))
        (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA 1)
    have h0 := hz.AZ2 b hbe01 hbw0 hbe12 hbL0 hbL2 (fun m _ _ ↦ hbA m) hZ1
    simp only [map_sub, map_mul, eval_rename,
      eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
        hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b (hbA 3) (hbA 4),
      eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
        hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 b (hbA 3) (hbA 4),
      eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
        hz.A110_deg hz.A110_dead.1 hz.A110_dead.2.1 b (hbA 3) (hbA 4),
      eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
        hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b (hbA 3) (hbA 4)]
    linear_combination (eval b (lowerA4 (polyFn P) 3) * eval b (lowerA4 (polyFn P) 4)) ^ 2 * h0

set_option maxHeartbeats 2400000 in
/-- **Subcase `4B-1`:** `g₁₀ = 0` and `f₁₀ ≠ 0` is impossible (`docs/conjectures/o1-leaf-beta-branch-iib-2b2.md`, §4.3). -/
theorem subcase_4B1_kill [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hg10 : g10 P = 0) (hf10 : f10 P ≠ 0) : False := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hAy2_ne : evalZeroVar (w3Sub 2) (topASub P) ≠ 0 :=
    fun h0 ↦ hf10 (hz.f10_eq_zero_of_y2_dvd_A h0)
  have hA1_deg : ∀ v, (A1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) _
  have hf10_deg : ∀ v, (f10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg11_deg : ∀ v, (g11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.A011_deg _) _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A111_deg _) _
  have hf10_012 : w3Sub 0 ∉ (f10 P).vars ∧ w3Sub 1 ∉ (f10 P).vars ∧ w3Sub 2 ∉ (f10 P).vars ∧ w13SubB ∉ (f10 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_evalZeroVar _ _,
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg w13SubB))⟩
  have hf01_012 : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_evalZeroVar _ _⟩
  have hf11_012 : w3Sub 0 ∉ (f11 P).vars ∧ w3Sub 1 ∉ (f11 P).vars ∧ w3Sub 2 ∉ (f11 P).vars ∧ w13SubB ∉ (f11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.B111_deg w13SubB))⟩
  have hg01_012 : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_evalZeroVar _ _⟩
  have hg11_012 : w3Sub 0 ∉ (g11 P).vars ∧ w3Sub 1 ∉ (g11 P).vars ∧ w3Sub 2 ∉ (g11 P).vars ∧ w13SubB ∉ (g11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB))⟩
  have ha111_012 : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)⟩
  set A' := g01 P + X w13SubB * g11 P
  have hA011_eq : A011 P = X (w3Sub 2) * A' := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    change A011 P = g00 P + X w13SubB * g10 P + X (w3Sub 2) * g01 P + X w13SubB * X (w3Sub 2) * g11 P at h1
    rw [hz.g00_eq_zero, hg10] at h1; linear_combination h1
  have hA'ne : A' ≠ 0 := fun h0 ↦ hz.A011_ne (by rw [hA011_eq, h0, mul_zero])
  have hA'_deg : ∀ v, A'.degreeOf v ≤ 1 := by
    have hpd : pderiv (w3Sub 2) (A011 P) = A' := by
      rw [hA011_eq, Derivation.leibniz, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
          rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
          · exact hg01_012.2.2.1 h1
          · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
            · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
            · exact hg11_012.2.2.1 h4), smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
    rw [← hpd]; exact deg_le_one_pd hz.A011_deg _
  have hA'_012 : w3Sub 0 ∉ A'.vars ∧ w3Sub 1 ∉ A'.vars ∧ w3Sub 2 ∉ A'.vars := by
    have hpd : pderiv (w3Sub 2) (A011 P) = A' := by
      rw [hA011_eq, Derivation.leibniz, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
          rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
          · exact hg01_012.2.2.1 h1
          · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
            · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
            · exact hg11_012.2.2.1 h4), smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
    rw [← hpd]
    exact ⟨notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1,
      notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))⟩
  have hB111_eq : B111 P = X w13SubB * f10 P + X (w3Sub 2) * (f01 P + X w13SubB * f11 P) := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    change B111 P = f00 P + X w13SubB * f10 P + X (w3Sub 2) * f01 P + X w13SubB * X (w3Sub 2) * f11 P at h1
    rw [hz.f00_eq_zero] at h1; linear_combination h1
  have hA0_y2 : evalZeroVar (w3Sub 2) (A0 P) = 0 := by
    rw [hz.A0_eq, hA011_eq]; simp [evalZeroVar_X_self]
  have hA_y2_eq : evalZeroVar (w3Sub 2) (topASub P) = X (w3Sub 0) * evalZeroVar (w3Sub 2) (A1 P) := by
    rw [hz.A_eq, map_add, map_mul, hA0_y2, zero_add, evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 2)]
  have hA1y2_ne : evalZeroVar (w3Sub 2) (A1 P) ≠ 0 :=
    fun h0 ↦ hAy2_ne (by rw [hA_y2_eq, h0, mul_zero])
  have hB_y2_eq : evalZeroVar (w3Sub 2) (topBSub P) =
      X (w3Sub 0) * X w23SubB * X (w3Sub 1) * X w13SubB * f10 P := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq]
    simp only [map_add, map_mul, evalZeroVar_X_self,
      evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 2),
      evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
      evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
      zero_mul, add_zero, evalZeroVar_eq_self_of_notMem hf10_012.2.2.1]; ring
  -- **(4B1-1):** `(hEq_3)` evaluated at `e23V = 0` (when `eval a' (lowerA4 3) ≠ 0`, `eval a' (lowerA4 4) ≠ 0`):
  have h4B1_1 : ∀ a : InitialData 4 K, a e23V = 0 →
      eval a (lowerA4 (polyFn P) 3) ≠ 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (upperProf P a 2) (B111 P) * eval (upperProf P a 3) (g01 P) =
        eval (upperProf P a 2) (A011 P) * eval (upperProf P a 3) (f01 P) := by
    -- Clear `lowerA4 3 * lowerA4 4^2` first via `(hEq_3)` so we don't need `A110(L₀) * B111(L₂) ≠ 0` pointwise!
    have hE1 : evalZeroVar e23V
        (clearedUpperEval34 P 2 (B111 P) * clearedUpperEval4 P 3 (g01 P) -
          clearedUpperEval34 P 2 (A011 P) * clearedUpperEval4 P 3 (f01 P)) = 0 := by
      let G1 : MvPolynomial (InitialVertex 4) K :=
        rename (lowerInitSub 0) (A110 P) * X w13_3V * rename (lowerInitSub 2) (f10 P) *
          rename (lowerInitSub 3) (evalZeroVar (w3Sub 2) (topASub P)) * lowerA4 (polyFn P) 4
      have hG1 : evalZeroVar e23V G1 ≠ 0 := by
        simp only [G1, map_mul,
          evalZeroVar_rename_lower_of_bit_true (by decide : e23V.1 0 = true),
          evalZeroVar_X_of_ne (by decide : w13_3V ≠ e23V),
          evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 2 (w3Sub 2) = e23V) hf10_012.2.2.1,
          evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 3 (w3Sub 2) = e23V) (notMem_vars_evalZeroVar _ _),
          lowerA4_eq_rename_topASub hMA,
          evalZeroVar_rename_lower_of_bit_true (by decide : e23V.1 4 = true)]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (rename_lowerInitSub_ne_zero 0 hz.A110_ne) (MvPolynomial.X_ne_zero w13_3V))
          (rename_lowerInitSub_ne_zero 2 hf10)) (rename_lowerInitSub_ne_zero 3 hAy2_ne))
          (rename_lowerInitSub_ne_zero 4 (topASub_ne_zero_of_allDeg hz.cand))
      refine eq_zero_of_mul_eq_zero_right hG1 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b (evalZeroVar e23V G1) = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        rw [eval_evalZeroVar] at hb ⊢
        set a := update b e23V 0
        have hae23 : a e23V = 0 := update_self e23V 0 b
        simp only [G1, map_mul, eval_X, eval_rename] at hb
        have haL0A : eval (a ∘ lowerInitSub 0) (A110 P) ≠ 0 :=
          left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)))
        have haw13 : a w13_3V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)))
        have haL2f10 : eval (a ∘ lowerInitSub 2) (f10 P) ≠ 0 :=
          right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))
        have haA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename]
          have h3 : a ∘ lowerInitSub 3 = update (a ∘ lowerInitSub 3) (w3Sub 2) 0 := by
            ext u; by_cases hu : u = w3Sub 2
            · subst hu; simp [show lowerInitSub 3 (w3Sub 2) = e23V by decide, hae23]
            · simp [hu]
          rw [h3, ← eval_evalZeroVar]
          exact right_ne_zero_of_mul (left_ne_zero_of_mul hb)
        have haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0 := right_ne_zero_of_mul hb
        have hL2y2 : (a ∘ lowerInitSub 2) (w3Sub 2) = 0 := by
          change a (lowerInitSub 2 (w3Sub 2)) = 0
          rw [show lowerInitSub 2 (w3Sub 2) = e23V by decide]; exact hae23
        have hL2A011 : eval (a ∘ lowerInitSub 2) (A011 P) = 0 := by
          rw [hA011_eq, map_mul, eval_X, hL2y2, zero_mul]
        have hL2B111 : eval (a ∘ lowerInitSub 2) (B111 P) ≠ 0 := by
          rw [hB111_eq, map_add, map_mul, map_mul, eval_X, eval_X, hL2y2, zero_mul, add_zero]
          have hw2 : (a ∘ lowerInitSub 2) w13SubB = a w13_3V := congrArg a (by decide)
          rw [hw2]; exact mul_ne_zero haw13 haL2f10
        have h0 := hz.hEq3_of_A34 a haA3 haA4
        rw [hg10, map_zero, hL2A011] at h0
        have hfac : eval (a ∘ lowerInitSub 0) (A110 P) * eval (a ∘ lowerInitSub 2) (B111 P) *
            (eval (upperProf P a 2) (B111 P) * eval (upperProf P a 3) (g01 P) -
              eval (upperProf P a 2) (A011 P) * eval (upperProf P a 3) (f01 P)) = 0 := by
          linear_combination -h0
        have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haL0A hL2B111))
        simp only [map_sub, map_mul,
          eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
            hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a haA3 haA4,
          eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
            hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 a haA3 haA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4]
        linear_combination eval a (lowerA4 (polyFn P) 3) * (eval a (lowerA4 (polyFn P) 4)) ^ 2 * h1
    intro a hae23 haA3 haA4
    have hev := congrArg (MvPolynomial.eval a) hE1
    rw [map_zero, eval_evalZeroVar,
      show update a e23V 0 = a from by ext x; by_cases hx : x = e23V <;> simp [hx, hae23]] at hev
    simp only [map_sub, map_mul,
      eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
        hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a haA3 haA4,
      eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
        hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 a haA3 haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4] at hev
    have hfac : eval a (lowerA4 (polyFn P) 3) * (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
        (eval (upperProf P a 2) (B111 P) * eval (upperProf P a 3) (g01 P) -
          eval (upperProf P a 2) (A011 P) * eval (upperProf P a 3) (f01 P)) = 0 := by
      linear_combination hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haA3 (pow_ne_zero 2 haA4)))
  -- **Step 1: Prove `g01 P ≠ 0`.**
  have hg01_ne : g01 P ≠ 0 := by
    intro hg01_0
    have hg11_ne : g11 P ≠ 0 := fun h0 ↦ hA'ne (by simp [A', hg01_0, h0])
    have hA011_m : A011 P = X (w3Sub 2) * (X w13SubB * g11 P) := by rw [hA011_eq]; simp [A', hg01_0]
    have hf01_0 : f01 P = 0 := by
      let Gf : MvPolynomial (InitialVertex 4) K :=
        X e03V * X w23_3V * X e13V * X w13_3V * rename (lowerInitSub 3) (f10 P) *
          rename (lowerInitSub 3) (evalZeroVar (w3Sub 2) (topASub P)) * clearedUpperEval4 P 2 (g11 P)
      have hGf : evalZeroVar e23V Gf ≠ 0 := by
        simp only [Gf, map_mul,
          evalZeroVar_X_of_ne (by decide : e03V ≠ e23V),
          evalZeroVar_X_of_ne (by decide : w23_3V ≠ e23V),
          evalZeroVar_X_of_ne (by decide : e13V ≠ e23V),
          evalZeroVar_X_of_ne (by decide : w13_3V ≠ e23V),
          evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 3 (w3Sub 2) = e23V) hf10_012.2.2.1,
          evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 3 (w3Sub 2) = e23V) (notMem_vars_evalZeroVar _ _)]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero e03V) (MvPolynomial.X_ne_zero w23_3V))
          (MvPolynomial.X_ne_zero e13V)) (MvPolynomial.X_ne_zero w13_3V))
          (rename_lowerInitSub_ne_zero 3 hf10)) (rename_lowerInitSub_ne_zero 3 hAy2_ne))
          (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hg11_deg hg11_ne
            hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 (by decide : e23V.1 4 = true)
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw))
      refine eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (3 : Fin 5) ≠ 4)
        hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 (by decide : e23V.1 4 = true)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw) Gf hGf fun a hae23 haG haA4 ↦ ?_
      simp only [Gf, map_mul, eval_X, eval_rename] at haG
      have he03 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
      have hw23 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
      have he13 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
      have hw13 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
      have hL3f10 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      have haA3 : eval a (lowerA4 (polyFn P) 3) ≠ 0 := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename]
        have h3 : a ∘ lowerInitSub 3 = update (a ∘ lowerInitSub 3) (w3Sub 2) 0 := by
          ext u; by_cases hu : u = w3Sub 2
          · subst hu; simp [show lowerInitSub 3 (w3Sub 2) = e23V by decide, hae23]
          · simp [hu]
        rw [h3, ← eval_evalZeroVar]; exact right_ne_zero_of_mul (left_ne_zero_of_mul haG)
      have hU2g11 : eval (upperProf P a 2) (g11 P) ≠ 0 := by
        have hcl := right_ne_zero_of_mul haG
        rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg11_deg hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 a haA4] at hcl
        exact right_ne_zero_of_mul hcl
      have hB3_ne : eval a (lowerB4 (polyFn P) 3) ≠ 0 := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename]
        have h3 : a ∘ lowerInitSub 3 = update (a ∘ lowerInitSub 3) (w3Sub 2) 0 := by
          ext u; by_cases hu : u = w3Sub 2
          · subst hu; simp [show lowerInitSub 3 (w3Sub 2) = e23V by decide, hae23]
          · simp [hu]
        rw [h3, ← eval_evalZeroVar, hB_y2_eq]
        simp only [map_mul, eval_X,
          show (a ∘ lowerInitSub 3) (w3Sub 0) = a e03V from congrArg a (by decide),
          show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
          show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide),
          show (a ∘ lowerInitSub 3) w13SubB = a w13_3V from congrArg a (by decide)]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero he03 hw23) he13) hw13) hL3f10
      have hU2A011 : eval (upperProf P a 2) (A011 P) ≠ 0 := by
        rw [hA011_m, map_mul, map_mul, eval_X, eval_X,
          upperProf_eq_of_lt_eq P a 2 w13SubB e03V (by decide) (by decide)]
        have hy2 : upperProf P a 2 (w3Sub 2) = -eval a (lowerB4 (polyFn P) 3) / eval a (lowerA4 (polyFn P) 3) := by
          rw [← show upSlot 2 3 = w3Sub 2 by decide, upperProf_upSlot P a (by decide)]; unfold lowerZ; simp
        rw [hy2]; exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hB3_ne) haA3) (mul_ne_zero he03 hU2g11)
      have h0 := h4B1_1 a hae23 haA3 haA4
      rw [hg01_0, map_zero, mul_zero] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hU2A011
    -- Plug `g10 = g01 = f01 = 0` into `hEq3_of_A34`: `- B111(U₂) B111(L₀) a111_0(U₃) = A011(U₂) A110(L₀) f10(U₃)`
    have hrel0 : ∀ a : InitialData 4 K, eval (a ∘ lowerInitSub 2) (A011 P) ≠ 0 →
        eval a (lowerA4 (polyFn P) 3) ≠ 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
        eval (upperProf P a 2) (B111 P) * (eval (a ∘ lowerInitSub 0) (B111 P) * eval (upperProf P a 3) (a111_0 P)) +
          eval (upperProf P a 2) (A011 P) * (eval (a ∘ lowerInitSub 0) (A110 P) * eval (upperProf P a 3) (f10 P)) = 0 := by
      intro a hL2A haA3 haA4
      have h0 := hz.hEq3_of_A34 a haA3 haA4
      rw [hg10, hg01_0, hf01_0, map_zero] at h0
      have hfac : eval (a ∘ lowerInitSub 2) (A011 P) *
          (eval (upperProf P a 2) (B111 P) * (eval (a ∘ lowerInitSub 0) (B111 P) * eval (upperProf P a 3) (a111_0 P)) +
            eval (upperProf P a 2) (A011 P) * (eval (a ∘ lowerInitSub 0) (A110 P) * eval (upperProf P a 3) (f10 P))) = 0 := by
        linear_combination -h0
      exact (mul_eq_zero.mp hfac).resolve_left hL2A
    have ha111_ne : a111_0 P ≠ 0 := by
      intro h0
      let G0 : MvPolynomial (InitialVertex 4) K :=
        lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 * rename (lowerInitSub 2) (A011 P) *
          rename (lowerInitSub 0) (A110 P) * clearedUpperEval34 P 2 (A011 P) * clearedUpperEval4 P 3 (f10 P)
      have hG0 : G0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 3) (hA_ne 4))
          (rename_lowerInitSub_ne_zero 2 hz.A011_ne)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
          (clearedUpperEval34_ne_zero hz.cand (by decide) (by decide) hz.A011_deg hz.A011_ne hz.A011_dead.1 hz.A011_dead.2.1))
          (clearedUpperEval4_ne_zero hz.cand (by decide) hf10_deg hf10 hf10_012.1 hf10_012.2.1 hf10_012.2.2.1)
      obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hG0
      simp only [G0, map_mul, eval_rename, mul_ne_zero_iff] at ha
      obtain ⟨⟨⟨⟨⟨haA3, haA4⟩, hL2A⟩, hL0A⟩, hcl2⟩, hcl3⟩ := ha
      rw [eval_clearedUpperEval34 (by decide) (by decide) hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 a haA3 haA4] at hcl2
      rw [eval_clearedUpperEval4 (by decide) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 a haA4] at hcl3
      have h1 := hrel0 a hL2A haA3 haA4
      rw [h0, map_zero, mul_zero, mul_zero, zero_add] at h1
      exact mul_ne_zero (right_ne_zero_of_mul hcl2) (mul_ne_zero hL0A (right_ne_zero_of_mul hcl3)) h1
    -- Kill `W_{y₂}(B111, A011) = 0` by varying `e23V = L₃.y₂` (`U₂.y₂ = Z₃` solo)!
    have hWy2 : pairWronskian (B111 P) (A011 P) (w3Sub 2) = 0 := by
      have hup : upSlot 2 3 = w3Sub 2 := by decide
      rw [← hup]
      refine pairWronskian_eq_zero_of_solo_solved_upper hz.cand 2 3 (by decide) e23V (w3Sub 2) (by decide)
        (hz.B111_deg _) (hz.A011_deg _)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw)
        (fun m hm2 hm3 hmem ↦ by
          have hm : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
          rcases hm with rfl | rfl | rfl
          · exact absurd hmem (by simpa [show upSlot 2 0 = w3Sub 0 by decide] using hz.B111_dead.1)
          · exact absurd hmem (by simpa [show upSlot 2 1 = w3Sub 1 by decide] using hz.B111_dead.2.1)
          · decide)
        (fun m hm2 hm3 hmem ↦ by
          have hm : m = 0 ∨ m = 1 ∨ m = 4 := by fin_cases m <;> simp_all
          rcases hm with rfl | rfl | rfl
          · exact absurd hmem (by simpa [show upSlot 2 0 = w3Sub 0 by decide] using hz.A011_dead.1)
          · exact absurd hmem (by simpa [show upSlot 2 1 = w3Sub 1 by decide] using hz.A011_dead.2.1)
          · decide)
        (rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 0) (B111 P) * clearedUpperEval4 P 3 (a111_0 P))
        (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 2 hz.A011_ne) (rename_lowerInitSub_ne_zero 0 hz.B111_ne))
          (clearedUpperEval4_ne_zero hz.cand (by decide) ha111_deg ha111_ne ha111_012.1 ha111_012.2.1 ha111_012.2.2))
        (fun a ↦ -(eval (a ∘ lowerInitSub 0) (B111 P) * eval (upperProf P a 3) (a111_0 P)))
        (fun a ↦ eval (a ∘ lowerInitSub 0) (A110 P) * eval (upperProf P a 3) (f10 P))
        (fun a haG haA ↦ by
          simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
          rw [eval_clearedUpperEval4 (by decide) ha111_deg ha111_012.1 ha111_012.2.1 ha111_012.2.2 a (haA 4)] at haG
          exact neg_ne_zero.mpr (mul_ne_zero haG.1.2 (right_ne_zero_of_mul haG.2)))
        (fun a t ↦ by
          rw [comp_update_lower_of_bit_true 0 (by decide : e23V.1 0 = true),
            eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
              ha111_012.1 ha111_012.2.1 ha111_012.2.2
              (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw)])
        (fun a t ↦ by
          rw [comp_update_lower_of_bit_true 0 (by decide : e23V.1 0 = true),
            eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
              hf10_012.1 hf10_012.2.1 hf10_012.2.2.1
              (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw)])
        (fun a haG haA ↦ by
          simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
          linear_combination -hrel0 a haG.1.1 (haA 3) (haA 4))
    have hWeq := pairWronskian_eq_pderiv_evalZeroVar (hz.B111_deg (w3Sub 2)) (hz.A011_deg (w3Sub 2))
    rw [hWy2] at hWeq
    have hezA : evalZeroVar (w3Sub 2) (A011 P) = 0 := by rw [hA011_m]; simp [evalZeroVar_X_self]
    have hpdA : pderiv (w3Sub 2) (A011 P) = X w13SubB * g11 P := by
      rw [hA011_m, Derivation.leibniz, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
          rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
          · exact absurd (by simpa using h1) (by decide : w3Sub 2 ≠ w13SubB)
          · exact hg11_012.2.2.1 h2), smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
    have hezB : evalZeroVar (w3Sub 2) (B111 P) = X w13SubB * f10 P := by
      rw [hB111_eq]; simp [evalZeroVar_X_self, evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
        evalZeroVar_eq_self_of_notMem hf10_012.2.2.1]
    rw [hezA, hpdA, hezB, mul_zero, zero_sub] at hWeq
    have hprod0 : X w13SubB * f10 P * (X w13SubB * g11 P) = 0 := neg_eq_zero.mp hWeq.symm
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w13SubB) hf10)
      (mul_ne_zero (MvPolynomial.X_ne_zero w13SubB) hg11_ne) hprod0
  -- **Step 2: Prove `a111_0 P = 0`.**
  have ha111_0_zero : a111_0 P = 0 := by
    by_contra ha111_ne
    have hs1_poly :
        rename (lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P)) *
          clearedUpperEval4 P 2 (f10 P) * clearedUpperEval4 P 3 (g01 P) =
        X w23_3V * X e13V * X w13_3V * rename (lowerInitSub 3) (f10 P) *
          (clearedUpperEval4 P 2 (f11 P) * clearedUpperEval4 P 3 (g01 P) -
            clearedUpperEval4 P 2 (g11 P) * clearedUpperEval4 P 3 (f01 P)) := by
      let Gs : MvPolynomial (InitialVertex 4) K :=
        lowerA4 (polyFn P) 4 * rename (lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P))
      have hGs : Gs ≠ 0 := mul_ne_zero (hA_ne 4) (rename_lowerInitSub_ne_zero 3 hA1y2_ne)
      apply sub_eq_zero.mp
      refine eq_zero_of_mul_eq_zero_right hGs (funext_zero_of_eval_zero fun a ↦ ?_)
      by_cases haG : eval a Gs = 0
      · rw [map_mul, haG, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [Gs, map_mul, eval_rename, mul_ne_zero_iff] at haG
        obtain ⟨haA4, hA1_3⟩ := haG
        set a0 := update a e23V 0
        have ha0_A4 : eval a0 (lowerA4 (polyFn P) 4) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e23V.1 4 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA4
        have hA1_a0 : eval (a0 ∘ lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P)) =
            eval (a ∘ lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P)) := by
          rw [comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) a 0,
            eval_update_of_notMem (notMem_vars_evalZeroVar _ _)]
        set D3 := eval (a ∘ lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P))
        set N3 := a w23_3V * a e13V * a w13_3V * eval (a ∘ lowerInitSub 3) (f10 P)
        set z30 := -N3 / D3
        have hU2_ind (Q : MvPolynomial NonTop4 K) (hQ012 : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars)
            (hQw : w13SubB ∉ Q.vars) (s : K) :
            eval (upperProf P (update a0 e03V s) 2) Q = eval (upperProf P a 2) Q := by
          rw [eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
            hQ012.1 hQ012.2.1 hQ012.2.2
            (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hQw) a0 s]
          exact eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e23V.1 4 = true)
            hQ012.1 hQ012.2.1 hQ012.2.2
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw) a 0
        have hU3_ind (Q : MvPolynomial NonTop4 K) (hQ012 : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars) (s : K) :
            eval (upperProf P (update a0 e03V s) 3) Q = eval (upperProf P a 3) Q := by
          rw [eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
            hQ012.1 hQ012.2.1 hQ012.2.2
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw) a0 s]
          exact eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e23V.1 4 = true)
            hQ012.1 hQ012.2.1 hQ012.2.2
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw) a 0
        have hlin := lin_coeffs_eq_zero_outside
          (z30 * eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g01 P) -
            z30 * eval (upperProf P a 2) (g01 P) * eval (upperProf P a 3) (f01 P))
          ((eval (upperProf P a 2) (f10 P) + z30 * eval (upperProf P a 2) (f11 P)) * eval (upperProf P a 3) (g01 P) -
            z30 * eval (upperProf P a 2) (g11 P) * eval (upperProf P a 3) (f01 P))
          Polynomial.X Polynomial.X_ne_zero fun s hs ↦ by
            have hs0 : s ≠ 0 := by simpa using hs
            set as := update a0 e03V s
            have has_e23 : as e23V = 0 := by
              dsimp only [as]; rw [Function.update_of_ne (by decide : e23V ≠ e03V)]; exact update_self e23V 0 a
            have has_A4 : eval as (lowerA4 (polyFn P) 4) ≠ 0 := by
              rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
              simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using ha0_A4
            have hL3_as : as ∘ lowerInitSub 3 = update (update (a ∘ lowerInitSub 3) (w3Sub 2) 0) (w3Sub 0) s := by
              rw [comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) a0 s,
                comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) a 0]
            have has_A3_val : eval as (lowerA4 (polyFn P) 3) = s * D3 := by
              rw [lowerA4_eq_rename_topASub hMA, eval_rename, hL3_as,
                show update (update (a ∘ lowerInitSub 3) (w3Sub 2) 0) (w3Sub 0) s =
                  update (update (a ∘ lowerInitSub 3) (w3Sub 0) s) (w3Sub 2) 0 from
                  Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 0) _ _ _,
                ← eval_evalZeroVar, hA_y2_eq, map_mul, eval_X, update_self,
                eval_update_of_notMem (notMem_vars_ez_of_notMem _ _ _
                  (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))))]
            have has_A3 : eval as (lowerA4 (polyFn P) 3) ≠ 0 := by rw [has_A3_val]; exact mul_ne_zero hs0 hA1_3
            have has_B3_val : eval as (lowerB4 (polyFn P) 3) = s * N3 := by
              rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hL3_as,
                show update (update (a ∘ lowerInitSub 3) (w3Sub 2) 0) (w3Sub 0) s =
                  update (update (a ∘ lowerInitSub 3) (w3Sub 0) s) (w3Sub 2) 0 from
                  Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 0) _ _ _,
                ← eval_evalZeroVar, hB_y2_eq]
              simp only [map_mul, eval_X, update_self,
                Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
                Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
                Function.update_of_ne (by decide : w13SubB ≠ w3Sub 0),
                eval_update_of_notMem hf10_012.1,
                show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
                show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide),
                show (a ∘ lowerInitSub 3) w13SubB = a w13_3V from congrArg a (by decide)]
              dsimp only [N3]; ring
            have hZ3_as : upperProf P as 2 (w3Sub 2) = z30 := by
              rw [← show upSlot 2 3 = w3Sub 2 by decide, upperProf_upSlot P as (by decide)]
              unfold lowerZ; simp only [Function.comp_id, has_A3_val, has_B3_val]
              dsimp only [z30]; field_simp [hs0, hA1_3]
            have hw13_as : upperProf P as 2 w13SubB = s := by
              rw [upperProf_eq_of_lt_eq P as 2 w13SubB e03V (by decide) (by decide)]
              dsimp only [as]; exact update_self e03V s a0
            have h0 := h4B1_1 as has_e23 has_A3 has_A4
            rw [hB111_eq, hA011_eq] at h0
            simp only [A', map_add, map_mul, eval_X, hw13_as, hZ3_as] at h0
            dsimp only [as] at h0
            simp only [
              hU2_ind (f10 P) ⟨hf10_012.1, hf10_012.2.1, hf10_012.2.2.1⟩ hf10_012.2.2.2 s,
              hU2_ind (f01 P) ⟨hf01_012.1, hf01_012.2.1, hf01_012.2.2.1⟩ hf01_012.2.2.2 s,
              hU2_ind (f11 P) ⟨hf11_012.1, hf11_012.2.1, hf11_012.2.2.1⟩ hf11_012.2.2.2 s,
              hU2_ind (g01 P) ⟨hg01_012.1, hg01_012.2.1, hg01_012.2.2.1⟩ hg01_012.2.2.2 s,
              hU2_ind (g11 P) ⟨hg11_012.1, hg11_012.2.1, hg11_012.2.2.1⟩ hg11_012.2.2.2 s,
              hU3_ind (g01 P) ⟨hg01_012.1, hg01_012.2.1, hg01_012.2.2.1⟩ s,
              hU3_ind (f01 P) ⟨hf01_012.1, hf01_012.2.1, hf01_012.2.2.1⟩ s] at h0
            linear_combination h0
        have hs1 := hlin.2
        have hD3z : D3 * z30 = -N3 := mul_div_cancel₀ _ hA1_3
        have hcleared : D3 * eval (upperProf P a 2) (f10 P) * eval (upperProf P a 3) (g01 P) =
            N3 * (eval (upperProf P a 2) (f11 P) * eval (upperProf P a 3) (g01 P) -
              eval (upperProf P a 2) (g11 P) * eval (upperProf P a 3) (f01 P)) := by
          linear_combination D3 * hs1 - (eval (upperProf P a 2) (f11 P) * eval (upperProf P a 3) (g01 P) -
            eval (upperProf P a 2) (g11 P) * eval (upperProf P a 3) (f01 P)) * hD3z
        simp only [map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 a haA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_012.1 hf11_012.2.1 hf11_012.2.2.1 a haA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg11_deg hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 a haA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4]
        dsimp only [D3, N3] at hcleared
        linear_combination (eval a (lowerA4 (polyFn P) 4)) ^ 2 * hcleared
    -- Apply `evalZeroVar w13_3V` to `hs1_poly`: RHS vanishes, LHS is nonzero!
    have h0 := congrArg (evalZeroVar w13_3V) hs1_poly
    have hA1_ez : evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A1 P)) = X w23SubB * X (w3Sub 1) * a111_0 P := by
      obtain ⟨h101, h110⟩ := hz.caseB_a101_a110_zero
      rw [hz.A1_eq]
      simp only [map_add, map_mul,
        evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 2),
        evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
        evalZeroVar_X_of_ne (by decide : w23SubB ≠ w13SubB),
        evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w13SubB)]
      change X w23SubB * a110_0 P + X (w3Sub 1) * a101_0 P + X w23SubB * X (w3Sub 1) * a111_0 P = _
      rw [h110, h101]; ring
    have hL3_ez : evalZeroVar w13_3V (rename (lowerInitSub 3) (evalZeroVar (w3Sub 2) (A1 P))) =
        rename (lowerInitSub 3) (X w23SubB * X (w3Sub 1) * a111_0 P) := by
      rw [← hA1_ez]; apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro a
      simp only [map_sub, eval_evalZeroVar, eval_rename,
        comp_update_lowerInitSub_eq 3 w13_3V w13SubB (by decide) a 0]; ring
    simp only [map_mul, evalZeroVar_X_self, mul_zero, zero_mul, hL3_ez] at h0
    rw [← map_mul, ← map_mul] at h0
    have hLHS_ne : rename (lowerInitSub 3) (X w23SubB * X (w3Sub 1) * a111_0 P) *
        evalZeroVar w13_3V (clearedUpperEval4 P 2 (f10 P)) *
        evalZeroVar w13_3V (clearedUpperEval4 P 3 (g01 P)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero 3 (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w23SubB)
          (MvPolynomial.X_ne_zero (w3Sub 1))) ha111_ne))
        (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf10_deg hf10
          hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 (by decide : w13_3V.1 4 = true)
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w13_3V.1 2 = false) u hw)))
        (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_ne
          hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 (by decide : w13_3V.1 4 = true)
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w13_3V.1 3 = false) u hw))
    exact hLHS_ne h0
  -- **Step 3: Derive `(4B1-2)`, `(4B1-3)`, `(4B1-4)`, `(4B1-5)`, and `u₃, w₀₃ ∣ f₁₀, g₀₁, f₀₁`.**
  have h4B1_2 : ∀ a : InitialData 4 K,
      eval a (lowerA4 (polyFn P) 3) ≠ 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (a ∘ lowerInitSub 2) (B111 P) *
        (eval (upperProf P a 2) (A011 P) * eval (upperProf P a 3) (f01 P) -
          eval (upperProf P a 2) (B111 P) * eval (upperProf P a 3) (g01 P)) =
      eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 2) (A011 P) * eval (upperProf P a 3) (f10 P) := by
    have hE2 :
        rename (lowerInitSub 2) (B111 P) *
          (clearedUpperEval34 P 2 (A011 P) * clearedUpperEval4 P 3 (f01 P) -
            clearedUpperEval34 P 2 (B111 P) * clearedUpperEval4 P 3 (g01 P)) -
        rename (lowerInitSub 2) (A011 P) * clearedUpperEval34 P 2 (A011 P) * clearedUpperEval4 P 3 (f10 P) = 0 := by
      let G2 := lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 * rename (lowerInitSub 0) (A110 P)
      have hG2 : G2 ≠ 0 := mul_ne_zero (mul_ne_zero (hA_ne 3) (hA_ne 4)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne)
      refine eq_zero_of_mul_eq_zero_right hG2 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G2 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G2, map_mul, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨hbA3, hbA4⟩, hbL0A⟩ := hb
        have h0 := hz.hEq3_of_A34 b hbA3 hbA4
        rw [hg10, ha111_0_zero, map_zero] at h0
        have hfac : eval (b ∘ lowerInitSub 0) (A110 P) *
            (eval (b ∘ lowerInitSub 2) (B111 P) *
              (eval (upperProf P b 2) (A011 P) * eval (upperProf P b 3) (f01 P) -
                eval (upperProf P b 2) (B111 P) * eval (upperProf P b 3) (g01 P)) -
             eval (b ∘ lowerInitSub 2) (A011 P) * eval (upperProf P b 2) (A011 P) * eval (upperProf P b 3) (f10 P)) = 0 := by
          linear_combination h0
        have h1 := (mul_eq_zero.mp hfac).resolve_left hbL0A
        simp only [map_sub, map_mul, eval_rename,
          eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
            hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 b hbA3 hbA4,
          eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
            hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b hbA3 hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 b hbA4]
        linear_combination eval b (lowerA4 (polyFn P) 3) * (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
    intro a haA3 haA4
    have hev := congrArg (MvPolynomial.eval a) hE2
    simp only [map_zero, map_sub, map_mul, eval_rename,
      eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
        hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 a haA3 haA4,
      eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
        hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a haA3 haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 a haA4] at hev
    have hfac : eval a (lowerA4 (polyFn P) 3) * (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
        (eval (a ∘ lowerInitSub 2) (B111 P) *
          (eval (upperProf P a 2) (A011 P) * eval (upperProf P a 3) (f01 P) -
            eval (upperProf P a 2) (B111 P) * eval (upperProf P a 3) (g01 P)) -
         eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 2) (A011 P) * eval (upperProf P a 3) (f10 P)) = 0 := by
      linear_combination hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haA3 (pow_ne_zero 2 haA4)))
  -- Expand `(4B1-2)` in `t = e03V = L₃.y₀ = U₂.w₁₃` to obtain `(4B1-3)` and `(4B1-4)` globally for `A(L₄) ≠ 0`!
  have h4B1_34 :
      (∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
        eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) *
            eval (upperProf P a 3) (f10 P) * eval (upperProf P a 2) (g01 P) -
          eval (a ∘ lowerInitSub 3) (A011 P) * eval (a ∘ lowerInitSub 2) (B111 P) *
            eval (upperProf P a 2) (f10 P) * eval (upperProf P a 3) (g01 P) +
          eval (a ∘ lowerInitSub 2) (B111 P) * eval (a ∘ lowerInitSub 3) (B111 P) *
            (eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g01 P) -
              eval (upperProf P a 3) (f01 P) * eval (upperProf P a 2) (g01 P)) = 0) ∧
      (∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
        eval (a ∘ lowerInitSub 3) (A1 P) * eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g01 P) -
          eval (a ∘ lowerInitSub 3) (A0 P) * eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g11 P) +
          eval (a ∘ lowerInitSub 3) (B1 P) *
            (eval (upperProf P a 2) (f01 P) * eval (upperProf P a 2) (g11 P) -
              eval (upperProf P a 2) (f11 P) * eval (upperProf P a 2) (g01 P)) = 0) := by
    have hpt (a : InitialData 4 K) (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0)
        (hA0_3 : eval (a ∘ lowerInitSub 3) (A0 P) ≠ 0) :
        (eval (a ∘ lowerInitSub 2) (B111 P) *
          (-eval (a ∘ lowerInitSub 3) (B1 P) * eval (upperProf P a 2) (g01 P) * eval (upperProf P a 3) (f01 P) -
            (eval (a ∘ lowerInitSub 3) (A0 P) * eval (upperProf P a 2) (f10 P) -
              eval (a ∘ lowerInitSub 3) (B1 P) * eval (upperProf P a 2) (f01 P)) * eval (upperProf P a 3) (g01 P)) -
         eval (a ∘ lowerInitSub 2) (A011 P) * (-eval (a ∘ lowerInitSub 3) (B1 P) * eval (upperProf P a 2) (g01 P)) *
          eval (upperProf P a 3) (f10 P) = 0) ∧
        (eval (a ∘ lowerInitSub 2) (B111 P) *
          (-eval (a ∘ lowerInitSub 3) (B1 P) * eval (upperProf P a 2) (g11 P) * eval (upperProf P a 3) (f01 P) -
            (eval (a ∘ lowerInitSub 3) (A1 P) * eval (upperProf P a 2) (f10 P) -
              eval (a ∘ lowerInitSub 3) (B1 P) * eval (upperProf P a 2) (f11 P)) * eval (upperProf P a 3) (g01 P)) -
         eval (a ∘ lowerInitSub 2) (A011 P) * (-eval (a ∘ lowerInitSub 3) (B1 P) * eval (upperProf P a 2) (g11 P)) *
          eval (upperProf P a 3) (f10 P) = 0) := by
      set a03 := eval (a ∘ lowerInitSub 3) (A0 P)
      set a13 := eval (a ∘ lowerInitSub 3) (A1 P)
      set b13 := eval (a ∘ lowerInitSub 3) (B1 P)
      let qt : Polynomial K := Polynomial.X * (Polynomial.C a03 + Polynomial.C a13 * Polynomial.X)
      have hqt : qt ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hA0_3)
      have hlin := lin_coeffs_eq_zero_outside
        (eval (a ∘ lowerInitSub 2) (B111 P) *
          (-b13 * eval (upperProf P a 2) (g01 P) * eval (upperProf P a 3) (f01 P) -
            (a03 * eval (upperProf P a 2) (f10 P) - b13 * eval (upperProf P a 2) (f01 P)) * eval (upperProf P a 3) (g01 P)) -
         eval (a ∘ lowerInitSub 2) (A011 P) * (-b13 * eval (upperProf P a 2) (g01 P)) * eval (upperProf P a 3) (f10 P))
        (eval (a ∘ lowerInitSub 2) (B111 P) *
          (-b13 * eval (upperProf P a 2) (g11 P) * eval (upperProf P a 3) (f01 P) -
            (a13 * eval (upperProf P a 2) (f10 P) - b13 * eval (upperProf P a 2) (f11 P)) * eval (upperProf P a 3) (g01 P)) -
         eval (a ∘ lowerInitSub 2) (A011 P) * (-b13 * eval (upperProf P a 2) (g11 P)) * eval (upperProf P a 3) (f10 P))
        qt hqt fun t ht ↦ by
          simp only [qt, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_ne_zero_iff] at ht
          obtain ⟨ht0, hd3⟩ := ht
          set at_ := update a e03V t
          have hat_A4 : eval at_ (lowerA4 (polyFn P) 4) ≠ 0 := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA4
          have hat_A3_val : eval at_ (lowerA4 (polyFn P) 3) = a03 + a13 * t := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename,
              comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) a t, hz.A_eq,
              map_add, map_mul, eval_X, update_self,
              eval_update_of_notMem (notMem_vars_evalZeroVar _ _),
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))]
            dsimp only [a03, a13]; ring
          have hat_A3 : eval at_ (lowerA4 (polyFn P) 3) ≠ 0 := by rw [hat_A3_val]; exact hd3
          have hat_B3_val : eval at_ (lowerB4 (polyFn P) 3) = t * b13 := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename,
              comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) a t, hz.B_eq,
              map_mul, eval_X, update_self,
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))]
          set z3t := -(t * b13) / (a03 + a13 * t)
          have hZ3_t : upperProf P at_ 2 (w3Sub 2) = z3t := by
            rw [← show upSlot 2 3 = w3Sub 2 by decide, upperProf_upSlot P at_ (by decide)]
            unfold lowerZ; simp only [Function.comp_id, hat_A3_val, hat_B3_val]; rfl
          have hw13_t : upperProf P at_ 2 w13SubB = t := by
            rw [upperProf_eq_of_lt_eq P at_ 2 w13SubB e03V (by decide) (by decide)]
            dsimp only [at_]; exact update_self e03V t a
          have hinv : (a03 + a13 * t) * z3t = -(t * b13) := mul_div_cancel₀ _ hd3
          have h0 := h4B1_2 at_ hat_A3 hat_A4
          have hU2A : eval (upperProf P at_ 2) (A011 P) =
              z3t * (eval (upperProf P at_ 2) (g01 P) + t * eval (upperProf P at_ 2) (g11 P)) := by
            rw [hA011_eq]; simp only [A', map_add, map_mul, eval_X, hw13_t, hZ3_t]
          have hU2B : eval (upperProf P at_ 2) (B111 P) =
              t * eval (upperProf P at_ 2) (f10 P) +
                z3t * (eval (upperProf P at_ 2) (f01 P) + t * eval (upperProf P at_ 2) (f11 P)) := by
            rw [hB111_eq]; simp only [map_add, map_mul, eval_X, hw13_t, hZ3_t]
          rw [comp_update_lower_of_bit_true 2 (by decide : e03V.1 2 = true), hU2A, hU2B] at h0
          dsimp only [at_] at h0
          simp only [
            eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf10_012.2.2.2) a t,
            eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf01_012.2.2.2) a t,
            eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hf11_012.1 hf11_012.2.1 hf11_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf11_012.2.2.2) a t,
            eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg01_012.2.2.2) a t,
            eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg11_012.2.2.2) a t,
            eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw) a t,
            eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw) a t,
            eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw) a t] at h0
          -- Clear `(a03 + a13 * t)` and cancel `t ≠ 0`!
          generalize z3t = z at h0 hinv
          have hfac : t *
              ((eval (a ∘ lowerInitSub 2) (B111 P) *
                (-b13 * eval (upperProf P a 2) (g01 P) * eval (upperProf P a 3) (f01 P) -
                  (a03 * eval (upperProf P a 2) (f10 P) - b13 * eval (upperProf P a 2) (f01 P)) * eval (upperProf P a 3) (g01 P)) -
                eval (a ∘ lowerInitSub 2) (A011 P) * (-b13 * eval (upperProf P a 2) (g01 P)) * eval (upperProf P a 3) (f10 P)) +
               (eval (a ∘ lowerInitSub 2) (B111 P) *
                (-b13 * eval (upperProf P a 2) (g11 P) * eval (upperProf P a 3) (f01 P) -
                  (a13 * eval (upperProf P a 2) (f10 P) - b13 * eval (upperProf P a 2) (f11 P)) * eval (upperProf P a 3) (g01 P)) -
                eval (a ∘ lowerInitSub 2) (A011 P) * (-b13 * eval (upperProf P a 2) (g11 P)) * eval (upperProf P a 3) (f10 P)) * t) = 0 := by
            linear_combination (a03 + a13 * t) * h0 -
              eval (a ∘ lowerInitSub 2) (B111 P) *
                ((eval (upperProf P a 2) (g01 P) + t * eval (upperProf P a 2) (g11 P)) * eval (upperProf P a 3) (f01 P) -
                  (eval (upperProf P a 2) (f01 P) + t * eval (upperProf P a 2) (f11 P)) * eval (upperProf P a 3) (g01 P)) * hinv +
              eval (a ∘ lowerInitSub 2) (A011 P) *
                (eval (upperProf P a 2) (g01 P) + t * eval (upperProf P a 2) (g11 P)) * eval (upperProf P a 3) (f10 P) * hinv
          exact (mul_eq_zero.mp hfac).resolve_left ht0
      exact hlin
    -- Promote `(4B1-3)` and `(4B1-4)` to global polynomial identities via `clearedUpperEval4`:
    have hE3 :
        rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 3) (B111 P) *
            clearedUpperEval4 P 3 (f10 P) * clearedUpperEval4 P 2 (g01 P) -
          rename (lowerInitSub 3) (A011 P) * rename (lowerInitSub 2) (B111 P) *
            clearedUpperEval4 P 2 (f10 P) * clearedUpperEval4 P 3 (g01 P) +
          rename (lowerInitSub 2) (B111 P) * rename (lowerInitSub 3) (B111 P) *
            (clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g01 P) -
              clearedUpperEval4 P 3 (f01 P) * clearedUpperEval4 P 2 (g01 P)) = 0 := by
      let G3 := lowerA4 (polyFn P) 4 * rename (lowerInitSub 3) (A0 P) * X w23_3V * X e13V
      have hG3 : G3 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 4) (rename_lowerInitSub_ne_zero 3 hz.hA0ne))
        (MvPolynomial.X_ne_zero w23_3V)) (MvPolynomial.X_ne_zero e13V)
      refine eq_zero_of_mul_eq_zero_right hG3 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G3 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G3, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨hbA4, hbA0⟩, hbw⟩, hbe⟩ := hb
        have h1 := (hpt b hbA4 hbA0).1
        rw [hz.A0_eq, hz.B1_eq] at h1
        simp only [map_mul, eval_X,
          show (b ∘ lowerInitSub 3) w23SubB = b w23_3V from congrArg b (by decide),
          show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide)] at h1
        have hfac : b w23_3V * b e13V *
            (eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 3) (B111 P) *
                eval (upperProf P b 3) (f10 P) * eval (upperProf P b 2) (g01 P) -
              eval (b ∘ lowerInitSub 3) (A011 P) * eval (b ∘ lowerInitSub 2) (B111 P) *
                eval (upperProf P b 2) (f10 P) * eval (upperProf P b 3) (g01 P) +
              eval (b ∘ lowerInitSub 2) (B111 P) * eval (b ∘ lowerInitSub 3) (B111 P) *
                (eval (upperProf P b 2) (f01 P) * eval (upperProf P b 3) (g01 P) -
                  eval (upperProf P b 3) (f01 P) * eval (upperProf P b 2) (g01 P))) = 0 := by
          linear_combination h1
        have h2 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hbw hbe)
        simp only [map_add, map_sub, map_mul, eval_rename,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h2
    have hE4 :
        rename (lowerInitSub 3) (A1 P) * clearedUpperEval4 P 2 (f10 P) * clearedUpperEval4 P 2 (g01 P) -
          rename (lowerInitSub 3) (A0 P) * clearedUpperEval4 P 2 (f10 P) * clearedUpperEval4 P 2 (g11 P) +
          rename (lowerInitSub 3) (B1 P) *
            (clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 2 (g11 P) -
              clearedUpperEval4 P 2 (f11 P) * clearedUpperEval4 P 2 (g01 P)) = 0 := by
      let G4 := lowerA4 (polyFn P) 4 * rename (lowerInitSub 3) (A0 P) *
        rename (lowerInitSub 2) (B111 P) * clearedUpperEval4 P 3 (g01 P)
      have hG4 : G4 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 4) (rename_lowerInitSub_ne_zero 3 hz.hA0ne))
        (rename_lowerInitSub_ne_zero 2 hz.B111_ne))
        (clearedUpperEval4_ne_zero hz.cand (by decide) hg01_deg hg01_ne hg01_012.1 hg01_012.2.1 hg01_012.2.2.1)
      refine eq_zero_of_mul_eq_zero_right hG4 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G4 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G4, map_mul, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨hbA4, hbA0⟩, hbL2B⟩, hcl3⟩ := hb
        rw [eval_clearedUpperEval4 (by decide) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 b hbA4] at hcl3
        obtain ⟨hc1, hc2⟩ := hpt b hbA4 hbA0
        have hfac : eval (b ∘ lowerInitSub 2) (B111 P) * eval (upperProf P b 3) (g01 P) *
            (eval (b ∘ lowerInitSub 3) (A1 P) * eval (upperProf P b 2) (f10 P) * eval (upperProf P b 2) (g01 P) -
              eval (b ∘ lowerInitSub 3) (A0 P) * eval (upperProf P b 2) (f10 P) * eval (upperProf P b 2) (g11 P) +
              eval (b ∘ lowerInitSub 3) (B1 P) *
                (eval (upperProf P b 2) (f01 P) * eval (upperProf P b 2) (g11 P) -
                  eval (upperProf P b 2) (f11 P) * eval (upperProf P b 2) (g01 P))) = 0 := by
          linear_combination -eval (upperProf P b 2) (g01 P) * hc2 + eval (upperProf P b 2) (g11 P) * hc1
        have h2 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hbL2B (right_ne_zero_of_mul hcl3))
        simp only [map_add, map_sub, map_mul, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg11_deg hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_012.1 hf11_012.2.1 hf11_012.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h2
    refine ⟨fun a haA4 ↦ ?_, fun a haA4 ↦ ?_⟩
    · have hev := congrArg (MvPolynomial.eval a) hE3
      simp only [map_zero, map_add, map_sub, map_mul, eval_rename,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4] at hev
      have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
          (eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) *
              eval (upperProf P a 3) (f10 P) * eval (upperProf P a 2) (g01 P) -
            eval (a ∘ lowerInitSub 3) (A011 P) * eval (a ∘ lowerInitSub 2) (B111 P) *
              eval (upperProf P a 2) (f10 P) * eval (upperProf P a 3) (g01 P) +
            eval (a ∘ lowerInitSub 2) (B111 P) * eval (a ∘ lowerInitSub 3) (B111 P) *
              (eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g01 P) -
                eval (upperProf P a 3) (f01 P) * eval (upperProf P a 2) (g01 P))) = 0 := by
        linear_combination hev
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4)
    · have hev := congrArg (MvPolynomial.eval a) hE4
      simp only [map_zero, map_add, map_sub, map_mul, eval_rename,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg11_deg hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_012.1 hf11_012.2.1 hf11_012.2.2.1 a haA4] at hev
      have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
          (eval (a ∘ lowerInitSub 3) (A1 P) * eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g01 P) -
            eval (a ∘ lowerInitSub 3) (A0 P) * eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g11 P) +
            eval (a ∘ lowerInitSub 3) (B1 P) *
              (eval (upperProf P a 2) (f01 P) * eval (upperProf P a 2) (g11 P) -
                eval (upperProf P a 2) (f11 P) * eval (upperProf P a 2) (g01 P))) = 0 := by
        linear_combination hev
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4)
  obtain ⟨h4B1_3, h4B1_4⟩ := h4B1_34
  -- Evaluate `(4B1-3)` at `e23V = 0` → `f01(U₂) g01(U₃) = f01(U₃) g01(U₂)` and `(4B1-5)`!
  have hf01_g01_eq : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g01 P) =
        eval (upperProf P a 3) (f01 P) * eval (upperProf P a 2) (g01 P) := by
    have hEfg : clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g01 P) -
        clearedUpperEval4 P 3 (f01 P) * clearedUpperEval4 P 2 (g01 P) = 0 := by
      let Gfg := lowerA4 (polyFn P) 4 * X w13_3V * rename (lowerInitSub 2) (f10 P) * rename (lowerInitSub 3) (f10 P)
      have hGfg : Gfg ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero w13_3V))
        (rename_lowerInitSub_ne_zero 2 hf10)) (rename_lowerInitSub_ne_zero 3 hf10)
      refine eq_zero_of_mul_eq_zero_right hGfg (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b Gfg = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [Gfg, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨hbA4, hbw13⟩, hL2f⟩, hL3f⟩ := hb
        set a0 := update b e23V 0
        have ha0_A4 : eval a0 (lowerA4 (polyFn P) 4) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e23V.1 4 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA4
        have h0 := h4B1_3 a0 ha0_A4
        have hL2y : (a0 ∘ lowerInitSub 2) (w3Sub 2) = 0 := by
          rw [show (a0 ∘ lowerInitSub 2) (w3Sub 2) = a0 e23V from congrArg a0 (by decide)]; exact update_self e23V 0 b
        have hL3y : (a0 ∘ lowerInitSub 3) (w3Sub 2) = 0 := by
          rw [show (a0 ∘ lowerInitSub 3) (w3Sub 2) = a0 e23V from congrArg a0 (by decide)]; exact update_self e23V 0 b
        have hA011_2 : eval (a0 ∘ lowerInitSub 2) (A011 P) = 0 := by rw [hA011_eq, map_mul, eval_X, hL2y, zero_mul]
        have hA011_3 : eval (a0 ∘ lowerInitSub 3) (A011 P) = 0 := by rw [hA011_eq, map_mul, eval_X, hL3y, zero_mul]
        have hB111_2 : eval (a0 ∘ lowerInitSub 2) (B111 P) ≠ 0 := by
          rw [hB111_eq, map_add, map_mul, map_mul, eval_X, eval_X, hL2y, zero_mul, add_zero,
            show (a0 ∘ lowerInitSub 2) w13SubB = a0 w13_3V from congrArg a0 (by decide)]
          dsimp only [a0]
          rw [Function.update_of_ne (by decide : w13_3V ≠ e23V),
            comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide) b 0, eval_update_of_notMem hf10_012.2.2.1]
          exact mul_ne_zero hbw13 hL2f
        have hB111_3 : eval (a0 ∘ lowerInitSub 3) (B111 P) ≠ 0 := by
          rw [hB111_eq, map_add, map_mul, map_mul, eval_X, eval_X, hL3y, zero_mul, add_zero,
            show (a0 ∘ lowerInitSub 3) w13SubB = a0 w13_3V from congrArg a0 (by decide)]
          dsimp only [a0]
          rw [Function.update_of_ne (by decide : w13_3V ≠ e23V),
            comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) b 0, eval_update_of_notMem hf10_012.2.2.1]
          exact mul_ne_zero hbw13 hL3f
        simp only [hA011_2, hA011_3, zero_mul, mul_zero, sub_self, zero_add] at h0
        have h1 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hB111_2 hB111_3)
        rw [eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw) b 0,
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw) b 0,
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw) b 0,
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw) b 0] at h1
        simp only [map_sub, map_mul,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
    intro a haA4
    have hev := congrArg (MvPolynomial.eval a) hEfg
    simp only [map_zero, map_sub, map_mul,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4] at hev
    have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
        (eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g01 P) -
          eval (upperProf P a 3) (f01 P) * eval (upperProf P a 2) (g01 P)) = 0 := by linear_combination hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4))
  have h4B1_5 : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) *
          eval (upperProf P a 3) (f10 P) * eval (upperProf P a 2) (g01 P) =
        eval (a ∘ lowerInitSub 3) (A011 P) * eval (a ∘ lowerInitSub 2) (B111 P) *
          eval (upperProf P a 2) (f10 P) * eval (upperProf P a 3) (g01 P) := fun a haA4 ↦ by
    have h0 := h4B1_3 a haA4; have h1 := hf01_g01_eq a haA4
    linear_combination h0 - eval (a ∘ lowerInitSub 2) (B111 P) * eval (a ∘ lowerInitSub 3) (B111 P) * h1
  -- Divisibility by `u₃` and `w₀₃` (for `f₁₀, g₀₁, f₀₁`):
  have hdiv_u3_w03 :
      evalZeroVar u3SubB (f10 P) = 0 ∧ evalZeroVar u3SubB (g01 P) = 0 ∧ evalZeroVar u3SubB (f01 P) = 0 ∧
      evalZeroVar w03SubB (f10 P) = 0 ∧ evalZeroVar w03SubB (g01 P) = 0 ∧ evalZeroVar w03SubB (f01 P) = 0 := by
    -- Helper: given `v ∈ {u3SubB, w03SubB}` with `w = U₂.v` (`w23_3V` or `e13V`), deduce `v ∣ f10, g01, f01`!
    have hstep (v : NonTop4) (w : InitialVertex 4) (hv_lt : Cube.weight (Fin.insertNth 2 true v.1) < 4)
        (hw_eq : (⟨Fin.insertNth 2 true v.1, hv_lt⟩ : InitialVertex 4) = w)
        (hw2 : w.1 2 = true) (hw3 : w.1 3 = false) (hw4 : w.1 4 = true)
        (hwL3 : ∃ u3 : NonTop4, lowerInitSub 3 u3 = w ∧ u3 ∈ ({w23SubB, w3Sub 1} : Finset NonTop4))
        (hprod : ∀ a : InitialData 4 K, a w = 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
          (w = w23_3V → a e13V ≠ 0 → eval (a ∘ lowerInitSub 3) (A101 P) ≠ 0 →
            eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g01 P) = 0) ∧
          (w = e13V → a w23_3V ≠ 0 → eval (a ∘ lowerInitSub 3) (A110 P) ≠ 0 →
            eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g01 P) = 0))
        (hw_cases : w = w23_3V ∨ w = e13V) :
        evalZeroVar v (f10 P) = 0 ∧ evalZeroVar v (g01 P) = 0 ∧ evalZeroVar v (f01 P) = 0 := by
      obtain ⟨u3, hu3_eq, hu3_mem⟩ := hwL3
      have hu3_dead : u3 ∉ (A011 P).vars ∧ u3 ∉ (B111 P).vars ∧ u3 ∉ (A101 P).vars ∧ u3 ∉ (A110 P).vars := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu3_mem
        rcases hu3_mem with rfl | rfl
        · exact ⟨hz.A011_dead.2.2, hz.B111_dead.2.2, hz.A101_dead.2.2, hz.A110_dead.2.2⟩
        · exact ⟨hz.A011_dead.2.1, hz.B111_dead.2.1, hz.A101_dead.2.1, hz.A110_dead.2.1⟩
      -- First: `v ∣ f10 ∨ v ∣ g01`!
      have hor : evalZeroVar v (f10 P) = 0 ∨ evalZeroVar v (g01 P) = 0 := by
        by_cases hf : evalZeroVar v (f10 P) = 0
        · exact Or.inl hf
        · right
          let Gv : MvPolynomial (InitialVertex 4) K :=
            (if w = w23_3V then X e13V * rename (lowerInitSub 3) (A101 P)
              else X w23_3V * rename (lowerInitSub 3) (A110 P)) *
              clearedUpperEval4 P 2 (evalZeroVar v (f10 P))
          have hGv : evalZeroVar w Gv ≠ 0 := by
            have hcl_ne : evalZeroVar w (clearedUpperEval4 P 2 (evalZeroVar v (f10 P))) ≠ 0 :=
              evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4)
                (deg_le_one_ez hf10_deg _) hf
                (notMem_vars_ez_of_notMem _ _ _ hf10_012.1) (notMem_vars_ez_of_notMem _ _ _ hf10_012.2.1)
                (notMem_vars_ez_of_notMem _ _ _ hf10_012.2.2.1) hw4
                (upper_dir_ne_of_notMem hw_eq (notMem_vars_evalZeroVar _ _))
            rw [map_mul]; refine mul_ne_zero ?_ hcl_ne
            rcases hw_cases with rfl | rfl
            · simp only [↓reduceIte, map_mul, evalZeroVar_X_of_ne (by decide : e13V ≠ w23_3V),
                evalZeroVar_rename_lower_of_notMem hu3_eq hu3_dead.2.2.1]
              exact mul_ne_zero (MvPolynomial.X_ne_zero e13V) (rename_lowerInitSub_ne_zero 3 hz.A101_ne)
            · simp only [show (e13V = w23_3V) = False by decide, ↓reduceIte, map_mul,
                evalZeroVar_X_of_ne (by decide : w23_3V ≠ e13V),
                evalZeroVar_rename_lower_of_notMem hu3_eq hu3_dead.2.2.2]
              exact mul_ne_zero (MvPolynomial.X_ne_zero w23_3V) (rename_lowerInitSub_ne_zero 3 hz.A110_ne)
          refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (2 : Fin 5) ≠ 4)
            hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 hw4 v hv_lt hw_eq Gv hGv fun a haw haG haA4 ↦ ?_
          rw [map_mul] at haG
          have hcl := right_ne_zero_of_mul haG
          rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) (deg_le_one_ez hf10_deg _)
            (notMem_vars_ez_of_notMem _ _ _ hf10_012.1) (notMem_vars_ez_of_notMem _ _ _ hf10_012.2.1)
            (notMem_vars_ez_of_notMem _ _ _ hf10_012.2.2.1) a haA4] at hcl
          have hf10_ne_a : eval (upperProf P a 2) (f10 P) ≠ 0 := by
            have hv0 : upperProf P a 2 v = 0 := by
              rw [upperProf_eq_of_lt_eq P a 2 v w hv_lt hw_eq]; exact haw
            have heq : eval (upperProf P a 2) (f10 P) = eval (upperProf P a 2) (evalZeroVar v (f10 P)) := by
              conv_rhs => rw [eval_evalZeroVar, show update (upperProf P a 2) v 0 = upperProf P a 2 from by
                ext x; by_cases hx : x = v <;> simp [hx, hv0]]
            rw [heq]; exact right_ne_zero_of_mul hcl
          have hmul0 : eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g01 P) = 0 := by
            have hL := left_ne_zero_of_mul haG
            rcases hw_cases with rfl | rfl
            · simp only [↓reduceIte, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at hL
              exact (hprod a haw haA4).1 rfl hL.1 hL.2
            · simp only [show (e13V = w23_3V) = False by decide, ↓reduceIte, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at hL
              exact (hprod a haw haA4).2 rfl hL.1 hL.2
          exact (mul_eq_zero.mp hmul0).resolve_left hf10_ne_a
      -- Use `(4B1-5)` at `w = 0` to prove `v ∣ f10 ↔ v ∣ g01`:
      have hG5_f : evalZeroVar w (rename (lowerInitSub 3) (A011 P) * rename (lowerInitSub 2) (B111 P) *
          clearedUpperEval4 P 3 (g01 P)) ≠ 0 := by
        simp only [map_mul, evalZeroVar_rename_lower_of_notMem hu3_eq hu3_dead.1,
          evalZeroVar_rename_lower_of_bit_true hw2]
        exact mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 3 hz.A011_ne) (rename_lowerInitSub_ne_zero 2 hz.B111_ne))
          (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_ne
            hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 hw4 (fun u _ hw ↦ upper_dir_ne_of_bit_false hw3 u hw))
      have hG5_g : evalZeroVar w (rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 3) (B111 P) *
          clearedUpperEval4 P 3 (f10 P)) ≠ 0 := by
        simp only [map_mul, evalZeroVar_rename_lower_of_bit_true hw2,
          evalZeroVar_rename_lower_of_notMem hu3_eq hu3_dead.2.1]
        exact mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 2 hz.A011_ne) (rename_lowerInitSub_ne_zero 3 hz.B111_ne))
          (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hf10_deg hf10
            hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 hw4 (fun u _ hw ↦ upper_dir_ne_of_bit_false hw3 u hw))
      have hfg_both : evalZeroVar v (f10 P) = 0 ∧ evalZeroVar v (g01 P) = 0 := by
        rcases hor with hf | hg
        · refine ⟨hf, evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (2 : Fin 5) ≠ 4)
            hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 hw4 v hv_lt hw_eq _ hG5_g fun a haw haG haA4 ↦ ?_⟩
          simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
          rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 a haA4] at haG
          have h0 := h4B1_5 a haA4
          have hv0 : upperProf P a 2 v = 0 := by rw [upperProf_eq_of_lt_eq P a 2 v w hv_lt hw_eq]; exact haw
          have hf0 : eval (upperProf P a 2) (f10 P) = 0 := by
            rw [eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf10_deg v) hf, map_mul, eval_X, hv0, zero_mul]
          rw [hf0, mul_zero, zero_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero haG.1.1 haG.1.2) (right_ne_zero_of_mul haG.2))
        · refine ⟨evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (2 : Fin 5) ≠ 4)
            hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 hw4 v hv_lt hw_eq _ hG5_f fun a haw haG haA4 ↦ ?_, hg⟩
          simp only [map_mul, eval_rename, mul_ne_zero_iff] at haG
          rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4] at haG
          have h0 := h4B1_5 a haA4
          have hv0 : upperProf P a 2 v = 0 := by rw [upperProf_eq_of_lt_eq P a 2 v w hv_lt hw_eq]; exact haw
          have hg0 : eval (upperProf P a 2) (g01 P) = 0 := by
            rw [eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg01_deg v) hg, map_mul, eval_X, hv0, zero_mul]
          rw [hg0, mul_zero] at h0
          have hfac : eval (a ∘ lowerInitSub 3) (A011 P) * eval (a ∘ lowerInitSub 2) (B111 P) *
              eval (upperProf P a 3) (g01 P) * eval (upperProf P a 2) (f10 P) = 0 := by linear_combination -h0
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero haG.1.1 haG.1.2) (right_ne_zero_of_mul haG.2))
      -- Finally `v ∣ f01` from `hf01_g01_eq` at `w = 0`:
      have hf01_v : evalZeroVar v (f01 P) = 0 := by
        refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (2 : Fin 5) ≠ 4)
          hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 hw4 v hv_lt hw_eq (clearedUpperEval4 P 3 (g01 P))
          (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_ne
            hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 hw4 (fun u _ hw ↦ upper_dir_ne_of_bit_false hw3 u hw))
          fun a haw haG haA4 ↦ ?_
        rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4] at haG
        have h0 := hf01_g01_eq a haA4
        have hv0 : upperProf P a 2 v = 0 := by rw [upperProf_eq_of_lt_eq P a 2 v w hv_lt hw_eq]; exact haw
        have hg0 : eval (upperProf P a 2) (g01 P) = 0 := by
          rw [eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg01_deg v) hfg_both.2, map_mul, eval_X, hv0, zero_mul]
        rw [hg0, mul_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_right (right_ne_zero_of_mul haG)
      exact ⟨hfg_both.1, hfg_both.2, hf01_v⟩
    have h4B1_4_prod : ∀ w : InitialVertex 4, ∀ a : InitialData 4 K, a w = 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
        (w = w23_3V → a e13V ≠ 0 → eval (a ∘ lowerInitSub 3) (A101 P) ≠ 0 →
          eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g01 P) = 0) ∧
        (w = e13V → a w23_3V ≠ 0 → eval (a ∘ lowerInitSub 3) (A110 P) ≠ 0 →
          eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g01 P) = 0) := by
      intro w a haw haA4
      have h0 := h4B1_4 a haA4
      rw [hz.A1_eq, hz.A0_eq, hz.B1_eq] at h0
      simp only [map_add, map_mul, eval_X,
        show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide)] at h0
      refine ⟨fun hEq he13 hA101 ↦ ?_, fun hEq hw23 hA110 ↦ ?_⟩
      · subst hEq; rw [haw] at h0
        have hfac : a e13V * eval (a ∘ lowerInitSub 3) (A101 P) *
            (eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g01 P)) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero he13 hA101)
      · subst hEq; rw [haw] at h0
        have hfac : a w23_3V * eval (a ∘ lowerInitSub 3) (A110 P) *
            (eval (upperProf P a 2) (f10 P) * eval (upperProf P a 2) (g01 P)) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hw23 hA110)
    have hu3 := hstep u3SubB w23_3V (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨w23SubB, by decide, by simp⟩ (h4B1_4_prod w23_3V) (Or.inl rfl)
    have hw03 := hstep w03SubB e13V (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨w3Sub 1, by decide, by simp⟩ (h4B1_4_prod e13V) (Or.inr rfl)
    exact ⟨hu3.1, hu3.2.1, hu3.2.2, hw03.1, hw03.2.1, hw03.2.2⟩
  obtain ⟨hf10_u3, hg01_u3, hf01_u3, hf10_w03, hg01_w03, hf01_w03⟩ := hdiv_u3_w03
  -- **Step 4: Derive `(4B1-6)` from `AZ1_of_A34`, then prove `f01 = 0` and `w03 ∣ g11`.**
  have h4B1_6 : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (a ∘ lowerInitSub 3) (A011 P) * eval (a ∘ lowerInitSub 1) (B111 P) *
        eval (a ∘ lowerInitSub 0) A' * a e13V * eval (upperProf P a 0) (f10 P) * eval (upperProf P a 1) (g01 P) =
      a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) (A011 P) *
        eval (upperProf P a 0) A' *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P)) := by
    have hE6 :
        rename (lowerInitSub 3) (A011 P) * rename (lowerInitSub 1) (B111 P) *
          rename (lowerInitSub 0) A' * X e13V * clearedUpperEval4 P 0 (f10 P) * clearedUpperEval4 P 1 (g01 P) -
        X w23_3V * rename (lowerInitSub 0) (f10 P) * rename (lowerInitSub 1) (A011 P) *
          clearedUpperEval4 P 0 A' *
          (rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 1 (f10 P) -
            rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 1 (f01 P)) = 0 := by
      let G6 := lowerA4 (polyFn P) 4 * rename (lowerInitSub 3) (A0 P) *
        rename (lowerInitSub 3) (B1 P) * X w23_3V * X e13V
      have hG6 : G6 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 4)
        (rename_lowerInitSub_ne_zero 3 hz.hA0ne))
        (rename_lowerInitSub_ne_zero 3 fun h0 ↦ hz.B111_ne (by
          have h1 := hz.B1_eq; rw [h0] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (MvPolynomial.X_ne_zero w23SubB) (MvPolynomial.X_ne_zero (w3Sub 1))))))
        (MvPolynomial.X_ne_zero w23_3V)) (MvPolynomial.X_ne_zero e13V)
      refine eq_zero_of_mul_eq_zero_right hG6 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G6 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G6, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨⟨hbA4, hbA0⟩, hbB1⟩, hbw⟩, hbe⟩ := hb
        set a03 := eval (b ∘ lowerInitSub 3) (A0 P)
        set a13 := eval (b ∘ lowerInitSub 3) (A1 P)
        set b13 := eval (b ∘ lowerInitSub 3) (B1 P)
        set d3p : Polynomial K := Polynomial.C a03 + Polynomial.C a13 * Polynomial.X
        set bL0p : Polynomial K := Polynomial.C (b w23_3V * eval (b ∘ lowerInitSub 0) (f10 P)) +
          Polynomial.X * Polynomial.C (eval (b ∘ lowerInitSub 0) (f01 P + X w13SubB * f11 P))
        set bU0p : Polynomial K := d3p * Polynomial.C (b e13V * eval (upperProf P b 0) (f10 P)) -
          Polynomial.X * Polynomial.C (b13 * eval (upperProf P b 0) (f01 P + X w13SubB * f11 P))
        set aU1p : Polynomial K := -Polynomial.C (b13 * eval (upperProf P b 1) (g01 P)) -
          Polynomial.X * Polynomial.C (b13 * eval (upperProf P b 1) (g11 P))
        set aU0p : Polynomial K := -Polynomial.C (b13 * eval (upperProf P b 0) A')
        set bU1p : Polynomial K := d3p * Polynomial.C (eval (upperProf P b 1) (f10 P)) -
          Polynomial.C (b13 * eval (upperProf P b 1) (f01 P)) -
          Polynomial.X * Polynomial.C (b13 * eval (upperProf P b 1) (f11 P))
        -- After clearing `d3p^2` from `AZ1_of_A34` at `update b e03V t`, every term has `t^2`:
        let Qt : Polynomial K :=
          Polynomial.C (eval (b ∘ lowerInitSub 1) (B111 P) * eval (b ∘ lowerInitSub 0) A') * bU0p * aU1p -
          bL0p * Polynomial.C (eval (b ∘ lowerInitSub 1) (A011 P)) * aU0p * bU1p
        have hQt_zero : Qt = 0 := by
          refine poly_eq_zero_of_eval_zero_outside Qt (Polynomial.X * d3p)
            (mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hbA0)) fun t ht ↦ ?_
          simp only [d3p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_ne_zero_iff] at ht
          obtain ⟨ht0, hd3⟩ := ht
          set bt := update b e03V t
          have hbt_A4 : eval bt (lowerA4 (polyFn P) 4) ≠ 0 := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA4
          have hbt_A3_val : eval bt (lowerA4 (polyFn P) 3) = a03 + a13 * t := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename,
              comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) b t, hz.A_eq,
              map_add, map_mul, eval_X, update_self,
              eval_update_of_notMem (notMem_vars_evalZeroVar _ _),
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))]
            dsimp only [a03, a13]; ring
          have hbt_A3 : eval bt (lowerA4 (polyFn P) 3) ≠ 0 := by rw [hbt_A3_val]; exact hd3
          have hbt_B3_val : eval bt (lowerB4 (polyFn P) 3) = t * b13 := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename,
              comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) b t, hz.B_eq,
              map_mul, eval_X, update_self,
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))]
          set z3t := -(t * b13) / (a03 + a13 * t)
          have hinv : (a03 + a13 * t) * z3t = -(t * b13) := mul_div_cancel₀ _ hd3
          have hU0_y2 : upperProf P bt 0 (w3Sub 2) = z3t := by
            rw [← show upSlot 0 3 = w3Sub 2 by decide, upperProf_upSlot P bt (by decide)]
            unfold lowerZ; simp only [Function.comp_id, hbt_A3_val, hbt_B3_val]; rfl
          have hU1_y2 : upperProf P bt 1 (w3Sub 2) = z3t := by
            rw [← show upSlot 1 3 = w3Sub 2 by decide, upperProf_upSlot P bt (by decide)]
            unfold lowerZ; simp only [Function.comp_id, hbt_A3_val, hbt_B3_val]; rfl
          have hU0_w13 : upperProf P bt 0 w13SubB = b e13V := by
            rw [upperProf_eq_of_lt_eq P bt 0 w13SubB e13V (by decide) (by decide)]
            dsimp only [bt]; exact Function.update_of_ne (by decide : e13V ≠ e03V) t b
          have hU1_w13 : upperProf P bt 1 w13SubB = t := by
            rw [upperProf_eq_of_lt_eq P bt 1 w13SubB e03V (by decide) (by decide)]
            dsimp only [bt]; exact update_self e03V t b
          have h0 := hz.AZ1_of_A34 bt hbt_A3 hbt_A4
          rw [comp_update_lower_of_bit_true 1 (by decide : e03V.1 1 = true)] at h0
          have hL0_A011 : eval (bt ∘ lowerInitSub 0) (A011 P) = t * eval (b ∘ lowerInitSub 0) A' := by
            rw [comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide) b t, hA011_eq,
              map_mul, eval_X, update_self, eval_update_of_notMem hA'_012.2.2]
          have hL0_B111 : eval (bt ∘ lowerInitSub 0) (B111 P) = bL0p.eval t := by
            rw [comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide) b t, hB111_eq,
              map_add, map_mul, map_mul, eval_X, eval_X, update_self,
              Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
              show (b ∘ lowerInitSub 0) w13SubB = b w23_3V from congrArg b (by decide),
              eval_update_of_notMem hf10_012.2.2.1,
              eval_update_of_notMem (fun hm ↦ by
                rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
                · exact hf01_012.2.2.1 h1
                · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
                  · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
                  · exact hf11_012.2.2.1 h4)]
            simp only [bL0p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          have hU0_B111 : (a03 + a13 * t) * eval (upperProf P bt 0) (B111 P) = bU0p.eval t := by
            rw [hB111_eq, map_add, map_mul, map_mul, eval_X, eval_X, hU0_w13, hU0_y2,
              eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) b t,
              eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                (fun hm ↦ by rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
                             · exact hf01_012.1 h1
                             · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
                               · exact absurd (by simpa using h3) (by decide : w3Sub 0 ≠ w13SubB)
                               · exact hf11_012.1 h4)
                (fun hm ↦ by rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
                             · exact hf01_012.2.1 h1
                             · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
                               · exact absurd (by simpa using h3) (by decide : w3Sub 1 ≠ w13SubB)
                               · exact hf11_012.2.1 h4)
                (fun hm ↦ by rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
                             · exact hf01_012.2.2.1 h1
                             · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
                               · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
                               · exact hf11_012.2.2.1 h4)
                (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) b t]
            simp only [bU0p, d3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination eval (upperProf P b 0) (f01 P + X w13SubB * f11 P) * hinv
          have hU0_A011 : (a03 + a13 * t) * eval (upperProf P bt 0) (A011 P) = t * aU0p.eval t := by
            rw [hA011_eq, map_mul, eval_X, hU0_y2,
              eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hA'_012.1 hA'_012.2.1 hA'_012.2.2
                (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) b t]
            simp only [aU0p, Polynomial.eval_neg, Polynomial.eval_C]
            linear_combination eval (upperProf P b 0) A' * hinv
          have hU1_A011 : (a03 + a13 * t) * eval (upperProf P bt 1) (A011 P) = t * aU1p.eval t := by
            rw [hA011_eq]; simp only [A', map_add, map_mul, eval_X, hU1_y2, hU1_w13]
            dsimp only [bt]
            simp only [
              eval_upperProf_update_indep4 hMA (by decide : (1 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg01_012.2.2.2) b t,
              eval_upperProf_update_indep4 hMA (by decide : (1 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg11_012.2.2.2) b t]
            simp only [aU1p, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination (eval (upperProf P b 1) (g01 P) + t * eval (upperProf P b 1) (g11 P)) * hinv
          have hU1_B111 : (a03 + a13 * t) * eval (upperProf P bt 1) (B111 P) = t * bU1p.eval t := by
            rw [hB111_eq]; simp only [map_add, map_mul, eval_X, hU1_y2, hU1_w13]
            dsimp only [bt]
            simp only [
              eval_upperProf_update_indep4 hMA (by decide : (1 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf10_012.2.2.2) b t,
              eval_upperProf_update_indep4 hMA (by decide : (1 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf01_012.2.2.2) b t,
              eval_upperProf_update_indep4 hMA (by decide : (1 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf11_012.1 hf11_012.2.1 hf11_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf11_012.2.2.2) b t]
            simp only [bU1p, d3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination (eval (upperProf P b 1) (f01 P) + t * eval (upperProf P b 1) (f11 P)) * hinv
          rw [hL0_A011, hL0_B111] at h0
          have hfac : t ^ 2 * Qt.eval t = 0 := by
            simp only [Qt, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
            linear_combination (a03 + a13 * t) ^ 2 * h0 -
              t * eval (b ∘ lowerInitSub 1) (B111 P) * eval (b ∘ lowerInitSub 0) A' *
                ((a03 + a13 * t) * eval (upperProf P bt 1) (A011 P)) * hU0_B111 -
              t * eval (b ∘ lowerInitSub 1) (B111 P) * eval (b ∘ lowerInitSub 0) A' * bU0p.eval t * hU1_A011 +
              bL0p.eval t * eval (b ∘ lowerInitSub 1) (A011 P) *
                ((a03 + a13 * t) * eval (upperProf P bt 1) (B111 P)) * hU0_A011 +
              bL0p.eval t * eval (b ∘ lowerInitSub 1) (A011 P) * (t * aU0p.eval t) * hU1_B111
          exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ht0)
        have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hQt_zero
        simp only [Qt, d3p, bL0p, bU0p, aU1p, aU0p, bU1p, Polynomial.eval_zero, Polynomial.eval_sub,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
          mul_zero, zero_mul, add_zero, sub_zero] at h0
        have hfac1 : b13 * (a03 * eval (b ∘ lowerInitSub 1) (B111 P) * eval (b ∘ lowerInitSub 0) A' *
              b e13V * eval (upperProf P b 0) (f10 P) * eval (upperProf P b 1) (g01 P) -
            b w23_3V * eval (b ∘ lowerInitSub 0) (f10 P) * eval (b ∘ lowerInitSub 1) (A011 P) *
              eval (upperProf P b 0) A' *
              (a03 * eval (upperProf P b 1) (f10 P) - b13 * eval (upperProf P b 1) (f01 P))) = 0 := by
          linear_combination -h0
        have h1 := (mul_eq_zero.mp hfac1).resolve_left hbB1
        dsimp only [a03, b13] at h1
        rw [hz.A0_eq, hz.B1_eq] at h1
        simp only [map_mul, eval_X,
          show (b ∘ lowerInitSub 3) w23SubB = b w23_3V from congrArg b (by decide),
          show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide)] at h1
        have hfac2 : b w23_3V * b e13V *
            (eval (b ∘ lowerInitSub 3) (A011 P) * eval (b ∘ lowerInitSub 1) (B111 P) *
              eval (b ∘ lowerInitSub 0) A' * b e13V * eval (upperProf P b 0) (f10 P) * eval (upperProf P b 1) (g01 P) -
             b w23_3V * eval (b ∘ lowerInitSub 0) (f10 P) * eval (b ∘ lowerInitSub 1) (A011 P) *
              eval (upperProf P b 0) A' *
              (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 1) (f10 P) -
                eval (b ∘ lowerInitSub 3) (B111 P) * eval (upperProf P b 1) (f01 P))) = 0 := by
          linear_combination h1
        have h2 := (mul_eq_zero.mp hfac2).resolve_left (mul_ne_zero hbw hbe)
        simp only [map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hA'_deg hA'_012.1 hA'_012.2.1 hA'_012.2.2 b hbA4,
          eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h2
    intro a haA4
    have hev := congrArg (MvPolynomial.eval a) hE6
    simp only [map_zero, map_sub, map_mul, eval_X, eval_rename,
      eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hA'_deg hA'_012.1 hA'_012.2.1 hA'_012.2.2 a haA4,
      eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf01_deg hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 a haA4] at hev
    have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (a ∘ lowerInitSub 1) (B111 P) *
          eval (a ∘ lowerInitSub 0) A' * a e13V * eval (upperProf P a 0) (f10 P) * eval (upperProf P a 1) (g01 P) -
         a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) (A011 P) *
          eval (upperProf P a 0) A' *
          (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
            eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P))) = 0 := by
      linear_combination hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4))
  -- Expand `(4B1-6)` in `s = e13V = L₁.y₂ = U₀.w₁₃`, cancelling `s`!
  have h4B1_6_s01 : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      (a w23_3V * eval (a ∘ lowerInitSub 3) (A011 P) * eval (a ∘ lowerInitSub 1) (f10 P) *
        eval (a ∘ lowerInitSub 0) A' * eval (upperProf P a 0) (f10 P) * eval (upperProf P a 1) (g01 P) =
       a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) A' *
        eval (upperProf P a 0) (g01 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P))) ∧
      (eval (a ∘ lowerInitSub 3) (A011 P) *
        (eval (a ∘ lowerInitSub 1) (f01 P) + a w23_3V * eval (a ∘ lowerInitSub 1) (f11 P)) *
        eval (a ∘ lowerInitSub 0) A' * eval (upperProf P a 0) (f10 P) * eval (upperProf P a 1) (g01 P) =
       a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) A' *
        eval (upperProf P a 0) (g11 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P))) := by
    intro a haA4
    have hlin := lin_coeffs_eq_zero_outside
      (a w23_3V * eval (a ∘ lowerInitSub 3) (A011 P) * eval (a ∘ lowerInitSub 1) (f10 P) *
        eval (a ∘ lowerInitSub 0) A' * eval (upperProf P a 0) (f10 P) * eval (upperProf P a 1) (g01 P) -
       a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) A' *
        eval (upperProf P a 0) (g01 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P)))
      (eval (a ∘ lowerInitSub 3) (A011 P) *
        (eval (a ∘ lowerInitSub 1) (f01 P) + a w23_3V * eval (a ∘ lowerInitSub 1) (f11 P)) *
        eval (a ∘ lowerInitSub 0) A' * eval (upperProf P a 0) (f10 P) * eval (upperProf P a 1) (g01 P) -
       a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) A' *
        eval (upperProf P a 0) (g11 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P)))
      Polynomial.X Polynomial.X_ne_zero fun s hs ↦ by
        have hs0 : s ≠ 0 := by simpa using hs
        set as := update a e13V s
        have has_A4 : eval as (lowerA4 (polyFn P) 4) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e13V.1 4 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA4
        have h0 := h4B1_6 as has_A4
        dsimp only [as] at h0
        rw [update_self, Function.update_of_ne (by decide : w23_3V ≠ e13V),
          comp_update_lower_of_bit_true 0 (by decide : e13V.1 0 = true)] at h0
        change eval (as ∘ lowerInitSub 3) (A011 P) * eval (as ∘ lowerInitSub 1) (B111 P) *
            eval (a ∘ lowerInitSub 0) A' * s * eval (upperProf P as 0) (f10 P) * eval (upperProf P as 1) (g01 P) =
          a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P) * eval (as ∘ lowerInitSub 1) (A011 P) *
            eval (upperProf P as 0) A' *
            (eval (as ∘ lowerInitSub 3) (A011 P) * eval (upperProf P as 1) (f10 P) -
              eval (as ∘ lowerInitSub 3) (B111 P) * eval (upperProf P as 1) (f01 P)) at h0
        have hL3A : eval (as ∘ lowerInitSub 3) (A011 P) = eval (a ∘ lowerInitSub 3) (A011 P) := by
          rw [comp_update_lowerInitSub_eq 3 e13V (w3Sub 1) (by decide) a s, eval_update_of_notMem hz.A011_dead.2.1]
        have hL3B : eval (as ∘ lowerInitSub 3) (B111 P) = eval (a ∘ lowerInitSub 3) (B111 P) := by
          rw [comp_update_lowerInitSub_eq 3 e13V (w3Sub 1) (by decide) a s, eval_update_of_notMem hz.B111_dead.2.1]
        have hL1A : eval (as ∘ lowerInitSub 1) (A011 P) = s * eval (a ∘ lowerInitSub 1) A' := by
          rw [comp_update_lowerInitSub_eq 1 e13V (w3Sub 2) (by decide) a s, hA011_eq,
            map_mul, eval_X, update_self, eval_update_of_notMem hA'_012.2.2]
        have hL1B : eval (as ∘ lowerInitSub 1) (B111 P) =
            a w23_3V * eval (a ∘ lowerInitSub 1) (f10 P) +
              s * (eval (a ∘ lowerInitSub 1) (f01 P) + a w23_3V * eval (a ∘ lowerInitSub 1) (f11 P)) := by
          rw [comp_update_lowerInitSub_eq 1 e13V (w3Sub 2) (by decide) a s, hB111_eq,
            map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, update_self,
            Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
            show (a ∘ lowerInitSub 1) w13SubB = a w23_3V from congrArg a (by decide),
            eval_update_of_notMem hf10_012.2.2.1, eval_update_of_notMem hf01_012.2.2.1, eval_update_of_notMem hf11_012.2.2.1]
        have hU0A' : eval (upperProf P as 0) A' =
            eval (upperProf P a 0) (g01 P) + s * eval (upperProf P a 0) (g11 P) := by
          simp only [A', map_add, map_mul, eval_X,
            upperProf_eq_of_lt_eq P as 0 w13SubB e13V (by decide) (by decide),
            show as e13V = s from update_self e13V s a]
          dsimp only [as]
          rw [
            eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e13V.1 4 = true)
              hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg01_012.2.2.2) a s,
            eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e13V.1 4 = true)
              hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg11_012.2.2.2) a s]
        rw [hL3A, hL3B, hL1A, hL1B, hU0A',
          eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e13V.1 4 = true)
            hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf10_012.2.2.2) a s,
          eval_upperProf_update_indep4 hMA (by decide : (1 : Fin 5) ≠ 4) (by decide : e13V.1 4 = true)
            hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e13V.1 1 = false) u hw) a s,
          eval_upperProf_update_indep4 hMA (by decide : (1 : Fin 5) ≠ 4) (by decide : e13V.1 4 = true)
            hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e13V.1 1 = false) u hw) a s,
          eval_upperProf_update_indep4 hMA (by decide : (1 : Fin 5) ≠ 4) (by decide : e13V.1 4 = true)
            hf01_012.1 hf01_012.2.1 hf01_012.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e13V.1 1 = false) u hw) a s] at h0
        have hfac : s *
            ((a w23_3V * eval (a ∘ lowerInitSub 3) (A011 P) * eval (a ∘ lowerInitSub 1) (f10 P) *
                eval (a ∘ lowerInitSub 0) A' * eval (upperProf P a 0) (f10 P) * eval (upperProf P a 1) (g01 P) -
              a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) A' *
                eval (upperProf P a 0) (g01 P) *
                (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
                  eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P))) +
             (eval (a ∘ lowerInitSub 3) (A011 P) *
                (eval (a ∘ lowerInitSub 1) (f01 P) + a w23_3V * eval (a ∘ lowerInitSub 1) (f11 P)) *
                eval (a ∘ lowerInitSub 0) A' * eval (upperProf P a 0) (f10 P) * eval (upperProf P a 1) (g01 P) -
              a w23_3V * eval (a ∘ lowerInitSub 0) (f10 P) * eval (a ∘ lowerInitSub 1) A' *
                eval (upperProf P a 0) (g11 P) *
                (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 1) (f10 P) -
                  eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 1) (f01 P))) * s) = 0 := by
          linear_combination h0
        exact (mul_eq_zero.mp hfac).resolve_left hs0
    exact ⟨sub_eq_zero.mp hlin.1, sub_eq_zero.mp hlin.2⟩
  -- Deduce `f01 P = 0`:
  set f10_w := pderiv w03SubB (f10 P)
  set g01_w := pderiv w03SubB (g01 P)
  set f01_w := pderiv w03SubB (f01 P)
  have hf10_w_eq : f10 P = X w03SubB * f10_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf10_deg w03SubB) hf10_w03
  have hg01_w_eq : g01 P = X w03SubB * g01_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg01_deg w03SubB) hg01_w03
  have hf01_w_eq : f01 P = X w03SubB * f01_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf01_deg w03SubB) hf01_w03
  have hg01_w_ne : g01_w ≠ 0 := fun h0 ↦ hg01_ne (by rw [hg01_w_eq, h0, mul_zero])
  have hf01_zero : f01 P = 0 := by
    have hf01_w_zero : f01_w = 0 := by
      -- First cancel `w23_3V * e23V^2` from `(h4B1_6_s01).1` globally for `A(L₄) ≠ 0`, then set `e23V = 0`!
      have hg01_w_deg : ∀ v, g01_w.degreeOf v ≤ 1 := deg_le_one_pd hg01_deg _
      have hf10_w_deg : ∀ v, f10_w.degreeOf v ≤ 1 := deg_le_one_pd hf10_deg _
      have hf01_w_deg : ∀ v, f01_w.degreeOf v ≤ 1 := deg_le_one_pd hf01_deg _
      have h012_w :
          (w3Sub 0 ∉ f10_w.vars ∧ w3Sub 1 ∉ f10_w.vars ∧ w3Sub 2 ∉ f10_w.vars ∧ w03SubB ∉ f10_w.vars) ∧
          (w3Sub 0 ∉ g01_w.vars ∧ w3Sub 1 ∉ g01_w.vars ∧ w3Sub 2 ∉ g01_w.vars ∧ w03SubB ∉ g01_w.vars) ∧
          (w3Sub 0 ∉ f01_w.vars ∧ w3Sub 1 ∉ f01_w.vars ∧ w3Sub 2 ∉ f01_w.vars ∧ w03SubB ∉ f01_w.vars) :=
        ⟨⟨notMem_vars_pd_of_notMem _ _ _ hf10_012.1, notMem_vars_pd_of_notMem _ _ _ hf10_012.2.1,
          notMem_vars_pd_of_notMem _ _ _ hf10_012.2.2.1, notMem_vars_pderiv_of_degreeOf_le_one (hf10_deg w03SubB)⟩,
         ⟨notMem_vars_pd_of_notMem _ _ _ hg01_012.1, notMem_vars_pd_of_notMem _ _ _ hg01_012.2.1,
          notMem_vars_pd_of_notMem _ _ _ hg01_012.2.2.1, notMem_vars_pderiv_of_degreeOf_le_one (hg01_deg w03SubB)⟩,
         ⟨notMem_vars_pd_of_notMem _ _ _ hf01_012.1, notMem_vars_pd_of_notMem _ _ _ hf01_012.2.1,
          notMem_vars_pd_of_notMem _ _ _ hf01_012.2.2.1, notMem_vars_pderiv_of_degreeOf_le_one (hf01_deg w03SubB)⟩⟩
      have hE_f01 :
          rename (lowerInitSub 3) (A011 P) * rename (lowerInitSub 1) (f10 P) * rename (lowerInitSub 0) A' *
            clearedUpperEval4 P 0 f10_w * clearedUpperEval4 P 1 g01_w -
          rename (lowerInitSub 0) (f10 P) * rename (lowerInitSub 1) A' * clearedUpperEval4 P 0 g01_w *
            (rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 1 f10_w -
              rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 1 f01_w) = 0 := by
        let Gw := lowerA4 (polyFn P) 4 * X w23_3V * X e23V
        have hGw : Gw ≠ 0 := mul_ne_zero (mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero w23_3V)) (MvPolynomial.X_ne_zero e23V)
        refine eq_zero_of_mul_eq_zero_right hGw (funext_zero_of_eval_zero fun b ↦ ?_)
        by_cases hb : eval b Gw = 0
        · rw [map_mul, hb, mul_zero]
        · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
          simp only [Gw, map_mul, eval_X, mul_ne_zero_iff] at hb
          obtain ⟨⟨hbA4, hbw⟩, hbe23⟩ := hb
          have h0 := (h4B1_6_s01 b hbA4).1
          rw [hf10_w_eq, hg01_w_eq, hf01_w_eq] at h0
          simp only [map_mul, eval_X,
            upperProf_eq_of_lt_eq P b 0 w03SubB e23V (by decide) (by decide),
            upperProf_eq_of_lt_eq P b 1 w03SubB e23V (by decide) (by decide)] at h0
          have hfac : b w23_3V * b e23V ^ 2 *
              (eval (b ∘ lowerInitSub 3) (A011 P) * eval (b ∘ lowerInitSub 1) (f10 P) * eval (b ∘ lowerInitSub 0) A' *
                eval (upperProf P b 0) f10_w * eval (upperProf P b 1) g01_w -
               eval (b ∘ lowerInitSub 0) (f10 P) * eval (b ∘ lowerInitSub 1) A' * eval (upperProf P b 0) g01_w *
                (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 1) f10_w -
                  eval (b ∘ lowerInitSub 3) (B111 P) * eval (upperProf P b 1) f01_w)) = 0 := by
            -- restore `f10 P` on lower faces `L₀, L₁`:
            have hL0f : eval (b ∘ lowerInitSub 0) (f10 P) = (b ∘ lowerInitSub 0) w03SubB * eval (b ∘ lowerInitSub 0) f10_w := by
              rw [hf10_w_eq, map_mul, eval_X]
            have hL1f : eval (b ∘ lowerInitSub 1) (f10 P) = (b ∘ lowerInitSub 1) w03SubB * eval (b ∘ lowerInitSub 1) f10_w := by
              rw [hf10_w_eq, map_mul, eval_X]
            rw [hL0f, hL1f]; linear_combination h0
          have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hbw (pow_ne_zero 2 hbe23))
          simp only [map_sub, map_mul, eval_rename,
            eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hf10_w_deg h012_w.1.1 h012_w.1.2.1 h012_w.1.2.2.1 b hbA4,
            eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hg01_w_deg h012_w.2.1.1 h012_w.2.1.2.1 h012_w.2.1.2.2.1 b hbA4,
            eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hg01_w_deg h012_w.2.1.1 h012_w.2.1.2.1 h012_w.2.1.2.2.1 b hbA4,
            eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf10_w_deg h012_w.1.1 h012_w.1.2.1 h012_w.1.2.2.1 b hbA4,
            eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf01_w_deg h012_w.2.2.1 h012_w.2.2.2.1 h012_w.2.2.2.2.1 b hbA4]
          linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
      -- Evaluate `hE_f01` at `e23V = 0` → `f01_w = 0`!
      let Gf01 : MvPolynomial (InitialVertex 4) K :=
        rename (lowerInitSub 0) (f10 P) * rename (lowerInitSub 1) A' *
          clearedUpperEval4 P 0 g01_w * X w13_3V * rename (lowerInitSub 3) (f10 P)
      have hGf01 : evalZeroVar e23V Gf01 ≠ 0 := by
        simp only [Gf01, map_mul,
          evalZeroVar_rename_lower_of_bit_true (by decide : e23V.1 0 = true),
          evalZeroVar_rename_lower_of_bit_true (by decide : e23V.1 1 = true),
          evalZeroVar_X_of_ne (by decide : w13_3V ≠ e23V),
          evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 3 (w3Sub 2) = e23V) hf10_012.2.2.1]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (rename_lowerInitSub_ne_zero 0 hf10) (rename_lowerInitSub_ne_zero 1 hA'ne))
          (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (0 : Fin 5) ≠ 4) hg01_w_deg hg01_w_ne
            h012_w.2.1.1 h012_w.2.1.2.1 h012_w.2.1.2.2.1 (by decide : e23V.1 4 = true)
            (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide) h012_w.2.1.2.2.2)))
          (MvPolynomial.X_ne_zero w13_3V)) (rename_lowerInitSub_ne_zero 3 hf10)
      refine eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (1 : Fin 5) ≠ 4)
        h012_w.2.2.1 h012_w.2.2.2.1 h012_w.2.2.2.2.1 (by decide : e23V.1 4 = true)
        (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide) h012_w.2.2.2.2.2) Gf01 hGf01
        fun a hae23 haG haA4 ↦ ?_
      simp only [Gf01, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at haG
      obtain ⟨⟨⟨⟨hL0f, hL1A'⟩, hcl0⟩, hw13⟩, hL3f⟩ := haG
      rw [eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hg01_w_deg h012_w.2.1.1 h012_w.2.1.2.1 h012_w.2.1.2.2.1 a haA4] at hcl0
      have hev := congrArg (MvPolynomial.eval a) hE_f01
      have hL3y : (a ∘ lowerInitSub 3) (w3Sub 2) = 0 := by
        rw [show (a ∘ lowerInitSub 3) (w3Sub 2) = a e23V from congrArg a (by decide)]; exact hae23
      have hL3A0 : eval (a ∘ lowerInitSub 3) (A011 P) = 0 := by rw [hA011_eq, map_mul, eval_X, hL3y, zero_mul]
      have hL3B : eval (a ∘ lowerInitSub 3) (B111 P) = a w13_3V * eval (a ∘ lowerInitSub 3) (f10 P) := by
        rw [hB111_eq, map_add, map_mul, map_mul, eval_X, eval_X, hL3y, zero_mul, add_zero,
          show (a ∘ lowerInitSub 3) w13SubB = a w13_3V from congrArg a (by decide)]
      simp only [map_zero, map_sub, map_mul, eval_rename, hL3A0, hL3B,
        eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hg01_w_deg h012_w.2.1.1 h012_w.2.1.2.1 h012_w.2.1.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf01_w_deg h012_w.2.2.1 h012_w.2.2.2.1 h012_w.2.2.2.2.1 a haA4] at hev
      have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 * eval (a ∘ lowerInitSub 0) (f10 P) *
          eval (a ∘ lowerInitSub 1) A' * eval (upperProf P a 0) g01_w *
          (a w13_3V * eval (a ∘ lowerInitSub 3) (f10 P)) * eval (upperProf P a 1) f01_w = 0 := by
        linear_combination hev
      exact (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 haA4) hL0f) hL1A')
          (right_ne_zero_of_mul hcl0)) (mul_ne_zero hw13 hL3f))
    rw [hf01_w_eq, hf01_w_zero, mul_zero]
  -- Deduce `w03 ∣ g11` by combining `h4B1_6_s01.1` and `h4B1_6_s01.2` with `f01 = 0`:
  have hg11_w03 : evalZeroVar w03SubB (g11 P) = 0 := by
    have hfg11 : rename (lowerInitSub 1) (f11 P) * clearedUpperEval4 P 0 (g01 P) -
        rename (lowerInitSub 1) (f10 P) * clearedUpperEval4 P 0 (g11 P) = 0 := by
      let G11 := lowerA4 (polyFn P) 4 * X w23_3V * rename (lowerInitSub 3) (A011 P) *
        rename (lowerInitSub 0) (f10 P) * rename (lowerInitSub 1) A' * clearedUpperEval4 P 1 (f10 P)
      have hG11 : G11 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 4)
        (MvPolynomial.X_ne_zero w23_3V)) (rename_lowerInitSub_ne_zero 3 hz.A011_ne))
        (rename_lowerInitSub_ne_zero 0 hf10)) (rename_lowerInitSub_ne_zero 1 hA'ne))
        (clearedUpperEval4_ne_zero hz.cand (by decide : (1 : Fin 5) ≠ 4) hf10_deg hf10 hf10_012.1 hf10_012.2.1 hf10_012.2.2.1)
      refine eq_zero_of_mul_eq_zero_right hG11 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G11 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G11, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨⟨⟨hbA4, hbw⟩, hL3A⟩, hL0f⟩, hL1A'⟩, hcl1⟩ := hb
        rw [eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) hf10_deg hf10_012.1 hf10_012.2.1 hf10_012.2.2.1 b hbA4] at hcl1
        obtain ⟨hs0, hs1⟩ := h4B1_6_s01 b hbA4
        simp only [hf01_zero, map_zero, zero_add, mul_zero, sub_zero] at hs0 hs1
        have hfac : b w23_3V * eval (b ∘ lowerInitSub 3) (A011 P) * eval (b ∘ lowerInitSub 0) (f10 P) *
            eval (b ∘ lowerInitSub 1) A' * eval (upperProf P b 1) (f10 P) *
            (eval (b ∘ lowerInitSub 1) (f11 P) * eval (upperProf P b 0) (g01 P) -
              eval (b ∘ lowerInitSub 1) (f10 P) * eval (upperProf P b 0) (g11 P)) = 0 := by
          linear_combination eval (b ∘ lowerInitSub 1) (f10 P) * hs1 - eval (b ∘ lowerInitSub 1) (f11 P) * hs0
        have h1 := (mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hbw hL3A) hL0f) hL1A') (right_ne_zero_of_mul hcl1))
        simp only [map_sub, map_mul, eval_rename,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hg11_deg hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 b hbA4]
        linear_combination eval b (lowerA4 (polyFn P) 4) * h1
    refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (0 : Fin 5) ≠ 4)
      hg11_deg hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 (by decide : e23V.1 4 = true)
      w03SubB (by decide) (by decide) (rename (lowerInitSub 1) (f10 P))
      (by rw [evalZeroVar_rename_lower_of_bit_true (by decide : e23V.1 1 = true)]; exact rename_lowerInitSub_ne_zero 1 hf10)
      fun a hae23 haG haA4 ↦ ?_
    rw [eval_rename] at haG
    have hev := congrArg (MvPolynomial.eval a) hfg11
    simp only [map_zero, map_sub, map_mul, eval_rename,
      eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hg01_deg hg01_012.1 hg01_012.2.1 hg01_012.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hg11_deg hg11_012.1 hg11_012.2.1 hg11_012.2.2.1 a haA4] at hev
    have hg01_0 : eval (upperProf P a 0) (g01 P) = 0 := by
      rw [hg01_w_eq, map_mul, eval_X, upperProf_eq_of_lt_eq P a 0 w03SubB e23V (by decide) (by decide), hae23, zero_mul]
    rw [hg01_0, mul_zero, mul_zero, zero_sub, neg_eq_zero] at hev
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left haG)).resolve_left haA4
  -- **Step 5: Strip `{y₂, w₀₃}` from `(A110, B111)` via `(4B1-4)` and kill via `AZ2_cleared` at `e23V = 0`!**
  set f10_h := pderiv u3SubB f10_w
  set g01_h := pderiv u3SubB g01_w
  set g11_w := pderiv w03SubB (g11 P)
  have hf10_h_eq : f10 P = X w03SubB * (X u3SubB * f10_h) := by
    have hez : evalZeroVar u3SubB f10_w = 0 := by
      have h1 := congrArg (evalZeroVar u3SubB) hf10_w_eq
      rw [hf10_u3, map_mul, evalZeroVar_X_of_ne (by decide : w03SubB ≠ u3SubB)] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (MvPolynomial.X_ne_zero w03SubB)
    rw [hf10_w_eq]; congr 1; exact eq_X_mul_pderiv_of_evalZeroVar_eq_zero (deg_le_one_pd hf10_deg _ _) hez
  have hg01_h_eq : g01 P = X w03SubB * (X u3SubB * g01_h) := by
    have hez : evalZeroVar u3SubB g01_w = 0 := by
      have h1 := congrArg (evalZeroVar u3SubB) hg01_w_eq
      rw [hg01_u3, map_mul, evalZeroVar_X_of_ne (by decide : w03SubB ≠ u3SubB)] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (MvPolynomial.X_ne_zero w03SubB)
    rw [hg01_w_eq]; congr 1; exact eq_X_mul_pderiv_of_evalZeroVar_eq_zero (deg_le_one_pd hg01_deg _ _) hez
  have hg11_w_eq : g11 P = X w03SubB * g11_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg11_deg w03SubB) hg11_w03
  have hf10_h_ne : f10_h ≠ 0 := fun h0 ↦ hf10 (by rw [hf10_h_eq, h0, mul_zero, mul_zero])
  have hg01_h_ne : g01_h ≠ 0 := fun h0 ↦ hg01_ne (by rw [hg01_h_eq, h0, mul_zero, mul_zero])
  have hf10_h_deg : ∀ v, f10_h.degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hf10_deg _) _
  have hg01_h_deg : ∀ v, g01_h.degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hg01_deg _) _
  have hg11_w_deg : ∀ v, g11_w.degreeOf v ≤ 1 := deg_le_one_pd hg11_deg _
  have hf10_h_dead : w3Sub 0 ∉ f10_h.vars ∧ w3Sub 1 ∉ f10_h.vars ∧ w3Sub 2 ∉ f10_h.vars ∧
      u3SubB ∉ f10_h.vars ∧ w03SubB ∉ f10_h.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf10_012.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf10_012.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hf10_012.2.2.1),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hf10_deg u3SubB)),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hf10_deg w03SubB))⟩
  have hg01_h_dead : w3Sub 0 ∉ g01_h.vars ∧ w3Sub 1 ∉ g01_h.vars ∧ w3Sub 2 ∉ g01_h.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg01_012.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg01_012.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hg01_012.2.2.1)⟩
  set f11w := evalZeroVar w03SubB (f11 P)
  have hf11w_deg : ∀ v, f11w.degreeOf v ≤ 1 := deg_le_one_ez hf11_deg _
  have hf11w_dead : w3Sub 0 ∉ f11w.vars ∧ w3Sub 1 ∉ f11w.vars ∧ w3Sub 2 ∉ f11w.vars ∧ w03SubB ∉ f11w.vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hf11_012.1, notMem_vars_ez_of_notMem _ _ _ hf11_012.2.1,
     notMem_vars_ez_of_notMem _ _ _ hf11_012.2.2.1, notMem_vars_evalZeroVar _ _⟩
  -- Cancel `w23_3V^2 * e13V^2 * g01_h(U₂)` from `(4B1-4)` (with `f01 = 0`), then set `e13V = 0`!
  have h5_e13 :
      X w23_3V * rename (lowerInitSub 3) (A110 P) * clearedUpperEval4 P 2 f10_h -
        rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 2 f11w = 0 := by
    have hE5_raw :
        X w23_3V * rename (lowerInitSub 3) (A110 P) * clearedUpperEval4 P 2 f10_h * clearedUpperEval4 P 2 g01_h +
        X e13V * rename (lowerInitSub 3) (A101 P) * clearedUpperEval4 P 2 f10_h * clearedUpperEval4 P 2 g01_h +
        X w23_3V * X e13V * rename (lowerInitSub 3) (A111 P) * clearedUpperEval4 P 2 f10_h * clearedUpperEval4 P 2 g01_h -
        X e13V * rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 2 f10_h * clearedUpperEval4 P 2 g11_w -
        rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 2 (f11 P) * clearedUpperEval4 P 2 g01_h = 0 := by
      let G5 := lowerA4 (polyFn P) 4 * X w23_3V * X e13V
      have hG5 : G5 ≠ 0 := mul_ne_zero (mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero w23_3V)) (MvPolynomial.X_ne_zero e13V)
      refine eq_zero_of_mul_eq_zero_right hG5 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G5 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G5, map_mul, eval_X, mul_ne_zero_iff] at hb
        obtain ⟨⟨hbA4, hbw⟩, hbe⟩ := hb
        have h0 := h4B1_4 b hbA4
        rw [hz.A1_eq, hz.A0_eq, hz.B1_eq, hf01_zero, hf10_h_eq, hg01_h_eq, hg11_w_eq] at h0
        simp only [map_add, map_mul, map_zero, zero_mul, zero_sub, eval_X,
          show (b ∘ lowerInitSub 3) w23SubB = b w23_3V from congrArg b (by decide),
          show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide),
          upperProf_eq_of_lt_eq P b 2 u3SubB w23_3V (by decide) (by decide),
          upperProf_eq_of_lt_eq P b 2 w03SubB e13V (by decide) (by decide)] at h0
        have hfac : b w23_3V ^ 2 * b e13V ^ 2 *
            (b w23_3V * eval (b ∘ lowerInitSub 3) (A110 P) * eval (upperProf P b 2) f10_h * eval (upperProf P b 2) g01_h +
             b e13V * eval (b ∘ lowerInitSub 3) (A101 P) * eval (upperProf P b 2) f10_h * eval (upperProf P b 2) g01_h +
             b w23_3V * b e13V * eval (b ∘ lowerInitSub 3) (A111 P) * eval (upperProf P b 2) f10_h * eval (upperProf P b 2) g01_h -
             b e13V * eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) f10_h * eval (upperProf P b 2) g11_w -
             eval (b ∘ lowerInitSub 3) (B111 P) * eval (upperProf P b 2) (f11 P) * eval (upperProf P b 2) g01_h) = 0 := by
          linear_combination h0
        have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (pow_ne_zero 2 hbw) (pow_ne_zero 2 hbe))
        simp only [map_add, map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_h_deg hf10_h_dead.1 hf10_h_dead.2.1 hf10_h_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_h_deg hg01_h_dead.1 hg01_h_dead.2.1 hg01_h_dead.2.2 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg11_w_deg
            (notMem_vars_pd_of_notMem _ _ _ hg11_012.1) (notMem_vars_pd_of_notMem _ _ _ hg11_012.2.1)
            (notMem_vars_pd_of_notMem _ _ _ hg11_012.2.2.1) b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_012.1 hf11_012.2.1 hf11_012.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
    -- Specialize `e13V = 0` in `hE5_raw` and cancel `clearedUpperEval4 P 2 g01_h`:
    let Gg := lowerA4 (polyFn P) 4 * clearedUpperEval4 P 2 g01_h
    have hGg : evalZeroVar e13V Gg ≠ 0 := by
      rw [map_mul, lowerA4_eq_rename_topASub hMA, evalZeroVar_rename_lower_of_bit_true (by decide : e13V.1 4 = true)]
      exact mul_ne_zero (rename_lowerInitSub_ne_zero 4 (topASub_ne_zero_of_allDeg hz.cand))
        (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hg01_h_deg hg01_h_ne
          hg01_h_dead.1 hg01_h_dead.2.1 hg01_h_dead.2.2 (by decide : e13V.1 4 = true)
          (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide)
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hg01_deg w03SubB)))))
    refine eq_zero_of_mul_eq_zero_right hGg (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b (evalZeroVar e13V Gg) = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      set a0 := update b e13V 0
      rw [eval_evalZeroVar] at hb
      simp only [Gg, map_mul, mul_ne_zero_iff] at hb
      obtain ⟨ha0A4, hclg⟩ := hb
      have hbA4 : eval b (lowerA4 (polyFn P) 4) ≠ 0 := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e13V.1 4 = true)] at ha0A4
        simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using ha0A4
      have hev := congrArg (MvPolynomial.eval a0) hE5_raw
      have ha0_e13 : a0 e13V = 0 := update_self e13V 0 b
      simp only [map_zero, map_add, map_sub, map_mul, eval_X, ha0_e13, zero_mul, mul_zero, add_zero, sub_zero] at hev
      have hfac : eval a0 (clearedUpperEval4 P 2 g01_h) *
          (a0 w23_3V * eval a0 (rename (lowerInitSub 3) (A110 P)) * eval a0 (clearedUpperEval4 P 2 f10_h) -
            eval a0 (rename (lowerInitSub 3) (B111 P)) * eval a0 (clearedUpperEval4 P 2 (f11 P))) = 0 := by
        linear_combination hev
      have h1 := (mul_eq_zero.mp hfac).resolve_left hclg
      -- Now transport every factor from `a0 = update b e13V 0` back to `b`:
      have hw : a0 w23_3V = b w23_3V := Function.update_of_ne (by decide : w23_3V ≠ e13V) 0 b
      have hA110_3 : eval a0 (rename (lowerInitSub 3) (A110 P)) = eval b (rename (lowerInitSub 3) (A110 P)) := by
        rw [eval_rename, eval_rename, comp_update_lowerInitSub_eq 3 e13V (w3Sub 1) (by decide) b 0,
          eval_update_of_notMem hz.A110_dead.2.1]
      have hB111_3 : eval a0 (rename (lowerInitSub 3) (B111 P)) = eval b (rename (lowerInitSub 3) (B111 P)) := by
        rw [eval_rename, eval_rename, comp_update_lowerInitSub_eq 3 e13V (w3Sub 1) (by decide) b 0,
          eval_update_of_notMem hz.B111_dead.2.1]
      have hf10h_2 : eval a0 (clearedUpperEval4 P 2 f10_h) = eval b (clearedUpperEval4 P 2 f10_h) := by
        rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_h_deg hf10_h_dead.1 hf10_h_dead.2.1 hf10_h_dead.2.2.1 a0 ha0A4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_h_deg hf10_h_dead.1 hf10_h_dead.2.1 hf10_h_dead.2.2.1 b hbA4,
          lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e13V.1 4 = true),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA,
          eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e13V.1 4 = true)
            hf10_h_dead.1 hf10_h_dead.2.1 hf10_h_dead.2.2.1
            (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide) hf10_h_dead.2.2.2.2) b 0]
      have hf11_2 : eval a0 (clearedUpperEval4 P 2 (f11 P)) = eval b (clearedUpperEval4 P 2 f11w) := by
        rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_012.1 hf11_012.2.1 hf11_012.2.2.1 a0 ha0A4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11w_deg hf11w_dead.1 hf11w_dead.2.1 hf11w_dead.2.2.1 b hbA4,
          lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e13V.1 4 = true),
          ← eval_rename, ← lowerA4_eq_rename_topASub hMA]
        congr 1
        have hw0 : upperProf P a0 2 w03SubB = 0 := by
          rw [upperProf_eq_of_lt_eq P a0 2 w03SubB e13V (by decide) (by decide)]; exact ha0_e13
        have h1' : eval (upperProf P a0 2) (f11 P) = eval (upperProf P a0 2) f11w := by
          rw [eval_evalZeroVar, show update (upperProf P a0 2) w03SubB 0 = upperProf P a0 2 from by
            ext x; by_cases hx : x = w03SubB <;> simp [hx, hw0]]
        rw [h1']
        exact eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e13V.1 4 = true)
          hf11w_dead.1 hf11w_dead.2.1 hf11w_dead.2.2.1
          (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide) hf11w_dead.2.2.2) b 0
      rw [hw, hA110_3, hB111_3, hf10h_2, hf11_2] at h1
      simpa only [map_sub, map_mul, eval_X] using h1
  -- Set `w23_3V = 0` in `h5_e13` → `u3 ∣ f11w`, then cancel `w23_3V`!
  have hf11w_u3 : evalZeroVar u3SubB f11w = 0 := by
    refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (2 : Fin 5) ≠ 4)
      hf11w_deg hf11w_dead.1 hf11w_dead.2.1 hf11w_dead.2.2.1 (by decide : w23_3V.1 4 = true)
      u3SubB (by decide) (by decide) (rename (lowerInitSub 3) (B111 P))
      (by rw [evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 3 w23SubB = w23_3V) hz.B111_dead.2.2]
          exact rename_lowerInitSub_ne_zero 3 hz.B111_ne) fun a haw haB haA4 ↦ ?_
    have hev := congrArg (MvPolynomial.eval a) h5_e13
    simp only [map_zero, map_sub, map_mul, eval_X, haw, zero_mul, zero_sub, neg_eq_zero,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11w_deg hf11w_dead.1 hf11w_dead.2.1 hf11w_dead.2.2.1 a haA4] at hev
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left haB)).resolve_left haA4
  set f11wu := pderiv u3SubB f11w
  have hf11w_eq : f11w = X u3SubB * f11wu := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf11w_deg u3SubB) hf11w_u3
  have hf11wu_deg : ∀ v, f11wu.degreeOf v ≤ 1 := deg_le_one_pd hf11w_deg _
  have hf11wu_dead : w3Sub 0 ∉ f11wu.vars ∧ w3Sub 1 ∉ f11wu.vars ∧ w3Sub 2 ∉ f11wu.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hf11w_dead.1, notMem_vars_pd_of_notMem _ _ _ hf11w_dead.2.1,
     notMem_vars_pd_of_notMem _ _ _ hf11w_dead.2.2.1⟩
  have h5_rel : ∀ a : InitialData 4 K, a w23_3V ≠ 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (a ∘ lowerInitSub 3) (A110 P) * eval (upperProf P a 2) f10_h =
        eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) f11wu := fun a haw haA4 ↦ by
    have hev := congrArg (MvPolynomial.eval a) h5_e13
    simp only [map_zero, map_sub, map_mul, eval_X, eval_rename,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_h_deg hf10_h_dead.1 hf10_h_dead.2.1 hf10_h_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11w_deg hf11w_dead.1 hf11w_dead.2.1 hf11w_dead.2.2.1 a haA4] at hev
    rw [hf11w_eq, map_mul, eval_X, upperProf_eq_of_lt_eq P a 2 u3SubB w23_3V (by decide) (by decide)] at hev
    have hfac : a w23_3V * eval a (lowerA4 (polyFn P) 4) *
        (eval (a ∘ lowerInitSub 3) (A110 P) * eval (upperProf P a 2) f10_h -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) f11wu) = 0 := by
      linear_combination hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haw haA4))
  -- Kill `W_{y₂}(A110, B111) = 0` (via `e23V = L₃.y₂`) and `W_{w₀₃}(A110, B111) = 0` (via `w3V = L₃.w₀₃`):
  have hW_kill (v : NonTop4) (w : InitialVertex 4) (hwv : lowerInitSub 3 v = w)
      (hw2 : w.1 2 = false) (hw4 : w.1 4 = true) :
      pairWronskian (A110 P) (B111 P) v = 0 :=
    pairWronskian_eq_zero_of_solo_direct_lower 3 v (hz.A110_deg v) (hz.B111_deg v)
      (lowerA4 (polyFn P) 4 * X w23_3V * clearedUpperEval4 P 2 f10_h)
      (mul_ne_zero (mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero w23_3V))
        (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf10_h_deg hf10_h_ne
          hf10_h_dead.1 hf10_h_dead.2.1 hf10_h_dead.2.2.1))
      (fun a ↦ eval (upperProf P a 2) f10_h) (fun a ↦ eval (upperProf P a 2) f11wu)
      (fun a haG ↦ by
        simp only [map_mul, eval_X, mul_ne_zero_iff] at haG
        rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf10_h_deg hf10_h_dead.1 hf10_h_dead.2.1 hf10_h_dead.2.2.1 a haG.1.1] at haG
        exact right_ne_zero_of_mul haG.2)
      (fun a t ↦ by
        rw [hwv]
        exact eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) hw4
          hf10_h_dead.1 hf10_h_dead.2.1 hf10_h_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false hw2 u hw) a t)
      (fun a t ↦ by
        rw [hwv]
        exact eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) hw4
          hf11wu_dead.1 hf11wu_dead.2.1 hf11wu_dead.2.2 (fun u _ hw ↦ upper_dir_ne_of_bit_false hw2 u hw) a t)
      (fun a haG ↦ by
        simp only [map_mul, eval_X, mul_ne_zero_iff] at haG
        exact h5_rel a haG.1.2 haG.1.1)
  have hWy2_AB : pairWronskian (A110 P) (B111 P) (w3Sub 2) = 0 :=
    hW_kill (w3Sub 2) e23V (by decide) (by decide) (by decide)
  have hWw03_AB : pairWronskian (A110 P) (B111 P) w03SubB = 0 :=
    hW_kill w03SubB w3V (by decide) (by decide) (by decide)
  -- Strip `[w3Sub 2, w03SubB]` from `(A110 P, B111 P)`: `A110 P * Q₁ = B111 P * P₁`!
  obtain ⟨P₁, Q₁, hP₁d, hQ₁d, hQ₁ne, hP₁sub, hQ₁sub, hPQ_dead, hPQ_rel⟩ :=
    exists_reduced_ratio_of_dead_vars hz.A110_deg hz.B111_deg hz.B111_ne [w3Sub 2, w03SubB]
      (fun v hv ↦ by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; rcases hv with rfl | rfl <;> assumption)
  have hP₁ne : P₁ ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hPQ_rel; exact mul_ne_zero hz.A110_ne hQ₁ne hPQ_rel
  have hP₁_012w : w3Sub 0 ∉ P₁.vars ∧ w3Sub 1 ∉ P₁.vars ∧ w3Sub 2 ∉ P₁.vars ∧ w03SubB ∉ P₁.vars :=
    ⟨fun hm ↦ hz.A110_dead.1 (hP₁sub hm), fun hm ↦ hz.A110_dead.2.1 (hP₁sub hm),
     (hPQ_dead (w3Sub 2) (by simp)).1, (hPQ_dead w03SubB (by simp)).1⟩
  have hQ₁_012w : w3Sub 0 ∉ Q₁.vars ∧ w3Sub 1 ∉ Q₁.vars ∧ w3Sub 2 ∉ Q₁.vars ∧ w03SubB ∉ Q₁.vars :=
    ⟨fun hm ↦ hz.B111_dead.1 (hQ₁sub hm), fun hm ↦ hz.B111_dead.2.1 (hQ₁sub hm),
     (hPQ_dead (w3Sub 2) (by simp)).2, (hPQ_dead w03SubB (by simp)).2⟩
  -- Substitute into `AZ2_cleared` and cancel `rename (lowerInitSub 0) (A110 P) * clearedUpperEval34 P 0 (B111 P)`!
  have hAZ2_sub :
      rename (lowerInitSub 2) (B111 P) * rename (lowerInitSub 0) P₁ *
        clearedUpperEval4 P 0 Q₁ * clearedUpperEval34 P 2 (A011 P) =
      rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 0) Q₁ *
        clearedUpperEval4 P 0 P₁ * clearedUpperEval34 P 2 (B111 P) := by
    let Gaz := lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 *
      rename (lowerInitSub 0) (A110 P) * clearedUpperEval34 P 0 (B111 P)
    have hGaz : Gaz ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 3) (hA_ne 4))
      (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
      (clearedUpperEval34_ne_zero hz.cand (by decide) (by decide) hz.B111_deg hz.B111_ne hz.B111_dead.1 hz.B111_dead.2.1)
    apply sub_eq_zero.mp
    refine eq_zero_of_mul_eq_zero_right hGaz (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b Gaz = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [Gaz, map_mul, eval_rename, mul_ne_zero_iff] at hb
      obtain ⟨⟨⟨hbA3, hbA4⟩, hL0A⟩, hcl0B⟩ := hb
      rw [eval_clearedUpperEval34 (by decide) (by decide) hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b hbA3 hbA4] at hcl0B
      have hU0B := right_ne_zero_of_mul hcl0B
      have h0 := congrArg (MvPolynomial.eval b) hz.AZ2_cleared
      have hrL0 := congrArg (MvPolynomial.eval (b ∘ lowerInitSub 0)) hPQ_rel
      have hrU0 := congrArg (MvPolynomial.eval (upperProf P b 0)) hPQ_rel
      simp only [map_mul, eval_rename,
        eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
          hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b hbA3 hbA4,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 b hbA3 hbA4,
        eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4)
          hz.A110_deg hz.A110_dead.1 hz.A110_dead.2.1 b hbA3 hbA4,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b hbA3 hbA4] at h0 hrL0 hrU0
      have hfac : (eval b (lowerA4 (polyFn P) 3) * eval b (lowerA4 (polyFn P) 4)) ^ 2 *
          eval (b ∘ lowerInitSub 0) (A110 P) * eval (upperProf P b 0) (B111 P) *
          (eval (b ∘ lowerInitSub 2) (B111 P) * eval (b ∘ lowerInitSub 0) P₁ *
            eval (upperProf P b 0) Q₁ * eval (upperProf P b 2) (A011 P) -
           eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) Q₁ *
            eval (upperProf P b 0) P₁ * eval (upperProf P b 2) (B111 P)) = 0 := by
        linear_combination eval (b ∘ lowerInitSub 0) P₁ * eval (upperProf P b 0) Q₁ * h0 +
          (eval b (lowerA4 (polyFn P) 3) * eval b (lowerA4 (polyFn P) 4)) ^ 2 *
            eval (b ∘ lowerInitSub 2) (A011 P) * eval (upperProf P b 2) (B111 P) *
            (-eval (upperProf P b 0) (A110 P) * eval (upperProf P b 0) Q₁ * hrL0 +
             eval (b ∘ lowerInitSub 0) (A110 P) * eval (b ∘ lowerInitSub 0) Q₁ * hrU0)
      have h1 := (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero hbA3 hbA4)) hL0A) hU0B)
      simp only [map_sub, map_mul, eval_rename,
        eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hQ₁d hQ₁_012w.1 hQ₁_012w.2.1 hQ₁_012w.2.2.1 b hbA4,
        eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hP₁d hP₁_012w.1 hP₁_012w.2.1 hP₁_012w.2.2.1 b hbA4,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 b hbA3 hbA4,
        eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4)
          hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b hbA3 hbA4]
      linear_combination eval b (lowerA4 (polyFn P) 3) * (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
  -- Specialize `hAZ2_sub` at `e23V = 0` → RHS = `0`, LHS ≠ `0`, contradiction!
  have hfin := congrArg (evalZeroVar e23V) hAZ2_sub
  -- On RHS, `evalZeroVar e23V (rename (lowerInitSub 2) (A011 P)) = 0`!
  have hRHS0 : evalZeroVar e23V (rename (lowerInitSub 2) (A011 P)) = 0 := by
    apply funext_zero_of_eval_zero; intro a
    rw [eval_evalZeroVar, eval_rename, comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide) a 0,
      hA011_eq, map_mul, eval_X, update_self, zero_mul]
  -- On LHS, rewrite each of the 4 factors at `e23V = 0` and show all 4 are nonzero!
  have hL2B_ez : evalZeroVar e23V (rename (lowerInitSub 2) (B111 P)) =
      X w13_3V * rename (lowerInitSub 2) (f10 P) := by
    apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro a
    rw [map_sub, eval_evalZeroVar, eval_rename, comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide) a 0,
      hB111_eq, map_add, map_mul, map_mul, eval_X, eval_X, update_self, zero_mul, add_zero,
      Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
      show (a ∘ lowerInitSub 2) w13SubB = a w13_3V from congrArg a (by decide),
      eval_update_of_notMem hf10_012.2.2.1, map_mul, eval_X, eval_rename, sub_self]
  have hU2A011_ez : evalZeroVar e23V (clearedUpperEval34 P 2 (A011 P)) =
      -(X e03V * X w23_3V * X e13V * X w13_3V * rename (lowerInitSub 3) (f10 P)) *
        evalZeroVar e23V (clearedUpperEval4 P 2 A') := by
    have hezA : evalZeroVar (w3Sub 2) (A011 P) = 0 := by rw [hA011_eq]; simp [evalZeroVar_X_self]
    have hpdA : pderiv (w3Sub 2) (A011 P) = A' := by
      rw [hA011_eq, Derivation.leibniz, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars hA'_012.2.2, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, mul_one]
    have hclA : clearedUpperEval34 P 2 (A011 P) = -lowerB4 (polyFn P) 3 * clearedUpperEval4 P 2 A' :=
      clearedUpperEval34_of_evalZeroVar_eq_zero hezA hpdA
    have hez_nm : ∀ x y : MvPolynomial (InitialVertex 4) K,
        evalZeroVar e23V (-x * y) = -(evalZeroVar e23V x) * evalZeroVar e23V y := fun x y ↦ by
      rw [map_mul, map_neg]
    rw [hclA, hez_nm]
    have hB3_ez : evalZeroVar e23V (lowerB4 (polyFn P) 3) =
        X e03V * X w23_3V * X e13V * X w13_3V * rename (lowerInitSub 3) (f10 P) := by
      apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro a
      rw [map_sub, eval_evalZeroVar, lowerB4_eq_rename_topBSub hMA, eval_rename,
        comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) a 0, ← eval_evalZeroVar, hB_y2_eq]
      simp only [map_mul, eval_X, eval_rename,
        show (a ∘ lowerInitSub 3) (w3Sub 0) = a e03V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) w13SubB = a w13_3V from congrArg a (by decide), sub_self]
    rw [hB3_ez]
  simp only [map_mul, hRHS0, zero_mul, hL2B_ez,
    evalZeroVar_rename_lower_of_bit_true (by decide : e23V.1 0 = true), hU2A011_ez] at hfin
  have hLHS_ne :
      X w13_3V * rename (lowerInitSub 2) (f10 P) * rename (lowerInitSub 0) P₁ *
        evalZeroVar e23V (clearedUpperEval4 P 0 Q₁) *
        (-(X e03V * X w23_3V * X e13V * X w13_3V * rename (lowerInitSub 3) (f10 P)) *
          evalZeroVar e23V (clearedUpperEval4 P 2 A')) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (MvPolynomial.X_ne_zero w13_3V) (rename_lowerInitSub_ne_zero 2 hf10))
      (rename_lowerInitSub_ne_zero 0 hP₁ne))
      (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (0 : Fin 5) ≠ 4) hQ₁d hQ₁ne
        hQ₁_012w.1 hQ₁_012w.2.1 hQ₁_012w.2.2.1 (by decide : e23V.1 4 = true)
        (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide) hQ₁_012w.2.2.2)))
      (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero e03V) (MvPolynomial.X_ne_zero w23_3V))
        (MvPolynomial.X_ne_zero e13V)) (MvPolynomial.X_ne_zero w13_3V))
        (rename_lowerInitSub_ne_zero 3 hf10)))
        (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hA'_deg hA'ne
          hA'_012.1 hA'_012.2.1 hA'_012.2.2 (by decide : e23V.1 4 = true)
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw)))
  exact hLHS_ne hfin

theorem f10_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : f10 P = 0 := by
  by_contra hf10
  by_cases hg10 : g10 P = 0
  · exact hz.subcase_4B1_kill hg10 hf10
  · exact hz.subcase_4B3_kill hf10 hg10

end AllZeroHyp

end BranchIIbStep1A3

end
end IntegrableSystems.BHCC.GlobalO1LevelInf
