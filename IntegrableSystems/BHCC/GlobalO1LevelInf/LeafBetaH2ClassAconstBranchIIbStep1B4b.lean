module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep1B4a

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 2E (`Step1B4b`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of **Subcase `4B-4d` Step 3**, completing
**Step 1** with **`AllZeroHyp.not_all_zero`** (`AllZeroHyp P → False`).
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

section BranchIIbStep1B4b

variable {K : Type*} [Field K]

/-- Collapse `(u₂, u₃) ↦ u₁` on `NonTop4` (fixing all other 13 vertices). -/
def u23ToU1Sub (u : NonTop4) : NonTop4 :=
  if u = u2SubB ∨ u = u3SubB then u1SubB else u

/-- Collapse `(U₄.u₂, U₄.u₃) = (w23_3V, w0V) ↦ U₄.u₁ = w13_3V` on `InitialVertex 4`. -/
def u23ToU1Init (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w23_3V ∨ w = w0V then w13_3V else w

/-- Collapse `(w₁₃, w₂₃) ↦ w₀₃` on `NonTop4` (induced on `L₀` by `u23ToU1Init`). -/
def w13w23ToW03Sub (u : NonTop4) : NonTop4 :=
  if u = w13SubB ∨ u = w23SubB then w03SubB else u

theorem s1Collapse4_comp_u23ToU1Sub :
    ∀ u : NonTop4, s1Collapse4 (u23ToU1Sub u) = s1Collapse4 u := by decide

theorem u23ToU1Init_comp_lowerInitSub_0 :
    ∀ u : NonTop4, u23ToU1Init (lowerInitSub 0 u) = lowerInitSub 0 (w13w23ToW03Sub u) := by decide

/-- Injective embedding of `NonTop4` into `InitialVertex 4` through which `u23ToU1Init ∘ lowerInitSub 1` factors. -/
def u23L1Map (u : NonTop4) : InitialVertex 4 :=
  if u = w13SubB then w13_3V else lowerInitSub 1 u

theorem u23L1Map_inj : Injective u23L1Map := by decide

theorem u23ToU1Init_comp_lowerInitSub_1 :
    ∀ u : NonTop4, u23ToU1Init (lowerInitSub 1 u) = u23L1Map (w23ToW13Sub u) := by decide

theorem u23ToU1Init_comp_lowerInitSub_2 :
    ∀ u : NonTop4, u23ToU1Init (lowerInitSub 2 u) = lowerInitSub 2 (w23ToW13Sub u) := by decide

theorem u23ToU1Init_comp_lowerInitSub_3 :
    ∀ u : NonTop4, u23ToU1Init (lowerInitSub 3 u) = lowerInitSub 3 (w23ToW13Sub u) := by decide

theorem u23ToU1Init_comp_lowerInitSub_4 :
    ∀ u : NonTop4, u23ToU1Init (lowerInitSub 4 u) = lowerInitSub 4 u := by decide

theorem u23ToU1Init_upper4_fac :
    ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth 4 true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth 4 true u'.1) < 4),
      u23ToU1Init ⟨Fin.insertNth 4 true u.1, hw⟩ = u23ToU1Init ⟨Fin.insertNth 4 true u'.1, hw'⟩ →
        u23ToU1Sub u = u23ToU1Sub u' := by decide

theorem u23ToU1Init_upper4_fix :
    ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth 4 true u.1) < 4 → u23ToU1Sub u = u := by decide

theorem u23ToU1Init_upper0_fix :
    ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth 0 true u.1) < 4),
      u23ToU1Init ⟨Fin.insertNth 0 true u.1, hw⟩ = ⟨Fin.insertNth 0 true u.1, hw⟩ := by decide

namespace AllZeroHyp

set_option maxHeartbeats 2400000 in
/-- **Step 1 Complete (`not_all_zero`):** `AllZeroHyp P` is impossible — at least one of
`A₀,₁₀, A₀,₀₁, B₁,₁₀, B₁,₀₁` must be nonzero! -/
theorem not_all_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) : False := by
  have hMA := hz.cand.multiAffine
  obtain ⟨hA011_eq, hB111_eq, hg11_ne, hf11_ne⟩ := hz.A011_B111_eq_4B4d
  have hWy3_w23 := hz.w23ToW13_W_y3_ne_zero
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg11_deg : ∀ v, (g11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.A011_deg _) _
  have hf11_dead : w3Sub 0 ∉ (f11 P).vars ∧ w3Sub 1 ∉ (f11 P).vars ∧ w3Sub 2 ∉ (f11 P).vars ∧ w23SubB ∉ (f11 P).vars ∧ w13SubB ∉ (f11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.B111_deg w13SubB))⟩
  have hg11_dead : w3Sub 0 ∉ (g11 P).vars ∧ w3Sub 1 ∉ (g11 P).vars ∧ w3Sub 2 ∉ (g11 P).vars ∧ w23SubB ∉ (g11 P).vars ∧ w13SubB ∉ (g11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB))⟩
  have hnotMem_rename {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (f : σ → τ)
      (Q : MvPolynomial σ K) (y : τ) (h : ∀ x ∈ Q.vars, f x ≠ y) : y ∉ (rename f Q).vars := by
    intro hy; obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (vars_rename f Q hy); exact h x hx hfx
  have hren_w23_fix (Q : MvPolynomial NonTop4 K) (hQ : w23SubB ∉ Q.vars) : rename w23ToW13Sub Q = Q := by
    simpa using (rename_eq_of_eq_on_vars (f := Q) (g₁ := w23ToW13Sub) (g₂ := id) fun u hu ↦ by
      simp [w23ToW13Sub, show u ≠ w23SubB from fun h ↦ hQ (h ▸ hu)])
  have hren_g0_fix (Q : MvPolynomial NonTop4 K) (hQ13 : w13SubB ∉ Q.vars) (hQ23 : w23SubB ∉ Q.vars) :
      rename w13w23ToW03Sub Q = Q := by
    simpa using (rename_eq_of_eq_on_vars (f := Q) (g₁ := w13w23ToW03Sub) (g₂ := id) fun u hu ↦ by
      simp [w13w23ToW03Sub, show u ≠ w13SubB from fun h ↦ hQ13 (h ▸ hu), show u ≠ w23SubB from fun h ↦ hQ23 (h ▸ hu)])
  -- From `hz.hBs1`, deduce `rename u23ToU1Sub (f11 P) = 0` and `rename u23ToU1Sub (topBSub P) = 0`!
  have hf11_u23 : rename u23ToU1Sub (f11 P) = 0 := by
    have h0 := hz.hBs1; rw [hz.B_eq, hz.B1_eq, hB111_eq] at h0
    simp only [map_mul, rename_X, show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide,
      show s1Collapse4 w23SubB = w12SubB by decide, show s1Collapse4 (w3Sub 1) = w3Sub 1 by decide,
      show s1Collapse4 w13SubB = w12SubB by decide, show s1Collapse4 (w3Sub 2) = w3Sub 2 by decide] at h0
    have hs1 : rename s1Collapse4 (f11 P) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero _))).resolve_left
        (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)))).resolve_left
        (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
    have heq : rename u23ToU1Sub (f11 P) = rename s1Collapse4 (f11 P) :=
      rename_eq_of_eq_on_vars fun u hu ↦ by
        have hc : ∀ x : NonTop4, x ≠ w13SubB → x ≠ w23SubB → u23ToU1Sub x = s1Collapse4 x := by decide
        exact hc u (fun h ↦ hf11_dead.2.2.2.2 (h ▸ hu)) (fun h ↦ hf11_dead.2.2.2.1 (h ▸ hu))
    rwa [heq]
  have hB_u23 : rename u23ToU1Sub (topBSub P) = 0 := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq]; simp only [map_mul, hf11_u23, mul_zero]
  -- Nonvanishing of `A(L_m), B(L_m)` on `u23ToU1Init` for all `m : Fin 5`!
  have hren_L1 (Q : MvPolynomial NonTop4 K) :
      rename (u23ToU1Init ∘ lowerInitSub 1) Q = rename u23L1Map (rename w23ToW13Sub Q) := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f Q) (funext u23ToU1Init_comp_lowerInitSub_1)
  have hren_L23 (m : Fin 5) (hm : m = 2 ∨ m = 3) (Q : MvPolynomial NonTop4 K) :
      rename (u23ToU1Init ∘ lowerInitSub m) Q = rename (lowerInitSub m) (rename w23ToW13Sub Q) := by
    rw [rename_rename]
    refine congrArg (fun f ↦ rename f Q) (funext fun u ↦ ?_)
    rcases hm with rfl | rfl
    · exact u23ToU1Init_comp_lowerInitSub_2 u
    · exact u23ToU1Init_comp_lowerInitSub_3 u
  have hren_L0 (Q : MvPolynomial NonTop4 K) :
      rename (u23ToU1Init ∘ lowerInitSub 0) Q = rename (lowerInitSub 0) (rename w13w23ToW03Sub Q) := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f Q) (funext u23ToU1Init_comp_lowerInitSub_0)
  have hren_L4 (Q : MvPolynomial NonTop4 K) :
      rename (u23ToU1Init ∘ lowerInitSub 4) Q = rename (lowerInitSub 4) Q :=
    congrArg (fun f ↦ rename f Q) (funext u23ToU1Init_comp_lowerInitSub_4)
  have hL1_ne {Q : MvPolynomial NonTop4 K} (hQ : Q ≠ 0) : rename u23L1Map Q ≠ 0 :=
    fun h0 ↦ hQ (MvPolynomial.rename_injective _ u23L1Map_inj (by rwa [map_zero]))
  have hw23_A_ne : rename w23ToW13Sub (topASub P) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
    rw [hz.A_eq, hz.A0_eq, hA011_eq] at h1
    simp only [map_zero, map_add, map_mul, rename_X, show w23ToW13Sub w23SubB = w13SubB by decide,
      show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide, show w23ToW13Sub w13SubB = w13SubB by decide,
      show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide, show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide,
      hren_w23_fix (g11 P) hg11_dead.2.2.2.1, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
      evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), evalZeroVar_eq_self_of_notMem hg11_dead.1] at h1
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hg11_ne) h1
  have hw23_B_ne : rename w23ToW13Sub (topBSub P) ≠ 0 := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq]; simp only [map_mul, rename_X,
      show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide, show w23ToW13Sub w23SubB = w13SubB by decide,
      show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide, show w23ToW13Sub w13SubB = w13SubB by decide,
      show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide, hren_w23_fix (f11 P) hf11_dead.2.2.2.1]
    exact mul_ne_zero (MvPolynomial.X_ne_zero _)
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
        (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hf11_ne))
  have hg0_A_ne : rename w13w23ToW03Sub (topASub P) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
    rw [hz.A_eq, hz.A0_eq, hA011_eq] at h1
    simp only [map_zero, map_add, map_mul, rename_X, show w13w23ToW03Sub w23SubB = w03SubB by decide,
      show w13w23ToW03Sub (w3Sub 1) = w3Sub 1 by decide, show w13w23ToW03Sub w13SubB = w03SubB by decide,
      show w13w23ToW03Sub (w3Sub 2) = w3Sub 2 by decide, show w13w23ToW03Sub (w3Sub 0) = w3Sub 0 by decide,
      hren_g0_fix (g11 P) hg11_dead.2.2.2.2 hg11_dead.2.2.2.1, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : w03SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
      evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), evalZeroVar_eq_self_of_notMem hg11_dead.1] at h1
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hg11_ne) h1
  have hg0_B_ne : rename w13w23ToW03Sub (topBSub P) ≠ 0 := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq]; simp only [map_mul, rename_X,
      show w13w23ToW03Sub (w3Sub 0) = w3Sub 0 by decide, show w13w23ToW03Sub w23SubB = w03SubB by decide,
      show w13w23ToW03Sub (w3Sub 1) = w3Sub 1 by decide, show w13w23ToW03Sub w13SubB = w03SubB by decide,
      show w13w23ToW03Sub (w3Sub 2) = w3Sub 2 by decide, hren_g0_fix (f11 P) hf11_dead.2.2.2.2 hf11_dead.2.2.2.1]
    exact mul_ne_zero (MvPolynomial.X_ne_zero _)
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
        (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hf11_ne))
  have hLmA_ne (m : Fin 5) : rename u23ToU1Init (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA, rename_rename]
    rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
    · rw [hren_L0]; exact rename_lowerInitSub_ne_zero 0 hg0_A_ne
    · rw [hren_L1]; exact hL1_ne hw23_A_ne
    · rw [hren_L23 2 (Or.inl rfl)]; exact rename_lowerInitSub_ne_zero 2 hw23_A_ne
    · rw [hren_L23 3 (Or.inr rfl)]; exact rename_lowerInitSub_ne_zero 3 hw23_A_ne
    · rw [hren_L4]; exact rename_lowerInitSub_ne_zero 4 (topASub_ne_zero_of_allDeg hz.cand)
  have hLmB_ne (m : Fin 5) : rename u23ToU1Init (lowerB4 (polyFn P) m) ≠ 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
    · rw [hren_L0]; exact rename_lowerInitSub_ne_zero 0 hg0_B_ne
    · rw [hren_L1]; exact hL1_ne hw23_B_ne
    · rw [hren_L23 2 (Or.inl rfl)]; exact rename_lowerInitSub_ne_zero 2 hw23_B_ne
    · rw [hren_L23 3 (Or.inr rfl)]; exact rename_lowerInitSub_ne_zero 3 hw23_B_ne
    · rw [hren_L4]; exact rename_lowerInitSub_ne_zero 4 (topBSub_ne_zero_of_allDeg hz.cand)
  -- `collapseUpperProf` = `upperProf (a ∘ u23ToU1Init)`, and `B(U_4) = 0`, `B(U_0) ≠ 0` → `A(U_4) = 0`!
  have hcol_eq (a : InitialData 4 K) (r : Fin 5) : collapseUpperProf P u23ToU1Init a r = upperProf P (a ∘ u23ToU1Init) r := by
    ext u; rw [collapseUpperProf_eq_sweepProf, upperProf, collapseUpperProf_eq_sweepProf]
    unfold sweepProf; split_ifs
    · rfl
    · unfold lowerZ; simp only [Function.comp_id]
  have hU4_ren (a : InitialData 4 K) (Q : MvPolynomial NonTop4 K) :
      eval (upperProf P (a ∘ u23ToU1Init) 4) Q = eval (upperProf P (a ∘ u23ToU1Init) 4) (rename u23ToU1Sub Q) := by
    rw [eval_rename]; refine eval_eq_of_eq_on_vars fun u _ ↦ ?_; dsimp only [Function.comp_apply]
    by_cases hu : u = u2SubB ∨ u = u3SubB
    · rcases hu with rfl | rfl
      · simp only [u23ToU1Sub, true_or, ↓reduceIte]
        rw [upperProf_eq_of_lt_eq P (a ∘ u23ToU1Init) 4 u2SubB w23_3V (by decide) (by decide),
          upperProf_eq_of_lt_eq P (a ∘ u23ToU1Init) 4 u1SubB w13_3V (by decide) (by decide)]
        simp [u23ToU1Init]
      · simp only [u23ToU1Sub, or_true, ↓reduceIte]
        rw [upperProf_eq_of_lt_eq P (a ∘ u23ToU1Init) 4 u3SubB w0V (by decide) (by decide),
          upperProf_eq_of_lt_eq P (a ∘ u23ToU1Init) 4 u1SubB w13_3V (by decide) (by decide)]
        simp [u23ToU1Init]
    · simp [u23ToU1Sub, hu]
  let u0w23V : InitialVertex 4 := ⟨Fin.insertNth 0 true w23SubB.1, by decide⟩
  let u0w13V : InitialVertex 4 := ⟨Fin.insertNth 0 true w13SubB.1, by decide⟩
  let G_base : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, rename u23ToU1Init (lowerA4 (polyFn P) m)) *
    rename u23ToU1Init (lowerB4 (polyFn P) 0) * rename u23ToU1Init (lowerB4 (polyFn P) 1) *
    rename u23ToU1Init (lowerB4 (polyFn P) 2) * rename u23ToU1Init (lowerB4 (polyFn P) 3) *
    X u0w23V * X u0w13V * clearedUpperEval4 P 0 (f11 P)
  have hG_base_ne : G_base ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hLmA_ne m) (hLmB_ne 0)) (hLmB_ne 1)) (hLmB_ne 2)) (hLmB_ne 3))
      (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
      (clearedUpperEval4_ne_zero hz.cand (by decide : (0 : Fin 5) ≠ 4) hf11_deg hf11_ne hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1)
  have hA4_van (a : InitialData 4 K) (ha : eval a G_base ≠ 0) :
      eval (upperProf P (a ∘ u23ToU1Init) 4) (topASub P) = 0 ∧ lowerZ P id (a ∘ u23ToU1Init) 0 ≠ 0 := by
    simp only [G_base, map_mul, map_prod, eval_rename, eval_X, mul_ne_zero_iff] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨hprod, hB0⟩, hB1⟩, hB2⟩, hB3⟩, hw23⟩, hw13⟩, hcl0⟩ := ha
    have haA : ∀ m : Fin 5, eval (a ∘ u23ToU1Init) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
      (Finset.prod_ne_zero_iff.mp hprod) m (Finset.mem_univ m)
    have hZ_ne (m : Fin 5) (hBm : eval (a ∘ u23ToU1Init) (lowerB4 (polyFn P) m) ≠ 0) : lowerZ P id (a ∘ u23ToU1Init) m ≠ 0 := by
      unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hBm) (haA m)
    have hL4_eq : (a ∘ u23ToU1Init) ∘ lowerInitSub 4 = a ∘ lowerInitSub 4 :=
      funext fun u ↦ congrArg a (u23ToU1Init_comp_lowerInitSub_4 u)
    have haA4_plain : eval a (lowerA4 (polyFn P) 4) ≠ 0 := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, ← hL4_eq]
      simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 4
    rw [eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 a haA4_plain] at hcl0
    have hU0_f11_eq : eval (upperProf P (a ∘ u23ToU1Init) 0) (f11 P) = eval (upperProf P a 0) (f11 P) := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hu3 : u = w3Sub 3
      · subst hu3; rw [← show upSlot 0 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide), upperProf_upSlot P _ (by decide)]
        unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, hL4_eq]
      · have hw_lt : Cube.weight (Fin.insertNth 0 true u.1) < 4 := by
          have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
              Cube.weight (Fin.insertNth 0 true x.1) < 4 := by decide
          exact hc u (fun h ↦ hf11_dead.1 (h ▸ hu)) (fun h ↦ hf11_dead.2.1 (h ▸ hu)) (fun h ↦ hf11_dead.2.2.1 (h ▸ hu)) hu3
        rw [upperProf_of_lt P _ 0 u hw_lt, upperProf_of_lt P _ 0 u hw_lt]
        exact congrArg a (u23ToU1Init_upper0_fix u hw_lt)
    have hBU0_ne : eval (upperProf P (a ∘ u23ToU1Init) 0) (topBSub P) ≠ 0 := by
      rw [hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [map_mul, eval_X, ← show upSlot 0 1 = w3Sub 0 by decide, ← show upSlot 0 2 = w3Sub 1 by decide,
        ← show upSlot 0 3 = w3Sub 2 by decide, upperProf_upSlot P _ (by decide : (1 : Fin 5) ≠ 0),
        upperProf_upSlot P _ (by decide : (2 : Fin 5) ≠ 0), upperProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 0),
        upperProf_eq_of_lt_eq P _ 0 w23SubB u0w23V (by decide) rfl,
        upperProf_eq_of_lt_eq P _ 0 w13SubB u0w13V (by decide) rfl, hU0_f11_eq]
      rw [show (a ∘ u23ToU1Init) u0w23V = a u0w23V from congrArg a (u23ToU1Init_upper0_fix w23SubB (by decide)),
        show (a ∘ u23ToU1Init) u0w13V = a u0w13V from congrArg a (u23ToU1Init_upper0_fix w13SubB (by decide))]
      exact mul_ne_zero (hZ_ne 1 hB1)
        (mul_ne_zero (mul_ne_zero hw23 (hZ_ne 2 hB2))
          (mul_ne_zero (mul_ne_zero hw13 (hZ_ne 3 hB3)) (right_ne_zero_of_mul hcl0)))
    have hBU4_0 : eval (upperProf P (a ∘ u23ToU1Init) 4) (topBSub P) = 0 := by rw [hU4_ren a (topBSub P), hB_u23, map_zero]
    have hcr := cross_upperProf hz.cand (a ∘ u23ToU1Init) 4 0 haA
    rw [hBU4_0, zero_mul] at hcr
    exact ⟨(mul_eq_zero.mp hcr.symm).resolve_left hBU0_ne, hZ_ne 0 hB0⟩
  have hcontra (hA_u23 : rename u23ToU1Sub (topASub P) = 0) : False := by
    have h0 := congrArg (rename s1Collapse4) hA_u23
    rw [map_zero, rename_rename, show s1Collapse4 ∘ u23ToU1Sub = s1Collapse4 from funext s1Collapse4_comp_u23ToU1Sub] at h0
    exact hz.hAs1 h0
  -- Split on `rename u23ToU1Sub (g11 P) = 0` (3-lower sweep on `A1 P`) vs `≠ 0` (4-lower sweep on `topASub P`)!
  by_cases hg11_u23 : rename u23ToU1Sub (g11 P) = 0
  · -- **Sub-branch 3a (`rename u23ToU1Sub (g11 P) = 0`):** 3-lower sweep `k = ![1, 2, 3]` on `F = A1 P`!
    have hA0_u23 : rename u23ToU1Sub (A0 P) = 0 := by rw [hz.A0_eq, hA011_eq]; simp only [map_mul, hg11_u23, mul_zero]
    let k3a : Fin 3 → Fin 5 := ![1, 2, 3]
    let v3a : Fin 3 → InitialVertex 4 := ![e14V, e24V, e34V]
    have hM3a : G_base * (∏ j : Fin 3, rename u23ToU1Init (lowerA4 (polyFn P) (k3a j))) *
        (∏ j : Fin 3, lowerNC P u23ToU1Init (k3a j) (v3a j) (0 : K) (1 : K)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hG_base_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hLmA_ne (k3a j))) ?_
      rw [Finset.prod_ne_zero_iff]; intro j _; fin_cases j
      · change lowerNC P u23ToU1Init 1 e14V 0 1 ≠ 0
        rw [lowerNC_eq hMA u23ToU1Init 1 e14V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul, hren_L1]
        exact hL1_ne hWy3_w23
      · change lowerNC P u23ToU1Init 2 e24V 0 1 ≠ 0
        rw [lowerNC_eq hMA u23ToU1Init 2 e24V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul, hren_L23 2 (Or.inl rfl)]
        exact rename_lowerInitSub_ne_zero 2 hWy3_w23
      · change lowerNC P u23ToU1Init 3 e34V 0 1 ≠ 0
        rw [lowerNC_eq hMA u23ToU1Init 3 e34V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul, hren_L23 3 (Or.inr rfl)]
        exact rename_lowerInitSub_ne_zero 3 hWy3_w23
    have hA1_u23 : rename u23ToU1Sub (A1 P) = 0 :=
      rename_eq_zero_of_sweepN_collapse hMA u23ToU1Init 4 k3a (by decide) (by decide) v3a
        (by decide) (by decide) u23ToU1Sub u23ToU1Init_upper4_fac u23ToU1Init_upper4_fix
        G_base (fun _ ↦ 0) (fun _ ↦ 1) hM3a (A1 P)
        (fun m hm4 hmk g val ↦ by
          have hm0 : m = 0 := by
            have hc : ∀ x : Fin 5, x ≠ 4 → x ≠ 1 → x ≠ 2 → x ≠ 3 → x = 0 := by decide
            exact hc m hm4 (fun h ↦ hmk 0 h.symm) (fun h ↦ hmk 1 h.symm) (fun h ↦ hmk 2 h.symm)
          subst hm0; rw [show upSlot 4 0 = w3Sub 0 by decide]
          exact eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) g val)
        (fun a haG _ ↦ by
          rw [hcol_eq a 4]; obtain ⟨hAU4, hZ0⟩ := hA4_van a haG
          rw [hz.A_eq, map_add, map_mul, eval_X, hU4_ren a (A0 P), hA0_u23, map_zero, zero_add,
            ← show upSlot 4 0 = w3Sub 0 by decide, upperProf_upSlot P _ (by decide : (0 : Fin 5) ≠ 4)] at hAU4
          exact (mul_eq_zero.mp hAU4).resolve_left hZ0)
    exact hcontra (by rw [hz.A_eq, map_add, map_mul, hA0_u23, hA1_u23, mul_zero, add_zero])
  · -- **Sub-branch 3b (`rename u23ToU1Sub (g11 P) ≠ 0`):** Pick `s₀ ∈ {u₁, u₂}` with `W_{s₀}(g11, f11) ≠ 0`,
    -- run 4-lower sweep `k = ![0, 1, 2, 3]` with `v = ![lowerInitSub 0 s₀, e14V, e24V, e34V]` on `F = topASub P`!
    have hWs0 : pairWronskian (g11 P) (f11 P) u1SubB ≠ 0 ∨ pairWronskian (g11 P) (f11 P) u2SubB ≠ 0 := by
      by_contra hboth; push Not at hboth
      obtain ⟨hW1, hW2⟩ := hboth
      let u3ToU1 : NonTop4 → NonTop4 := fun u ↦ if u = u3SubB then u1SubB else u
      have hdeg_ren (f : NonTop4 → NonTop4) (v : NonTop4) (hfix : f v = v) (hpre : ∀ x, f x = v → x = v)
          (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf v ≤ 1) :
          (rename f Q).degreeOf v ≤ 1 ∧ pderiv v (rename f Q) = rename f (pderiv v Q) := by
        have hdec := congrArg (rename f) (eq_X_mul_pderiv_add_evalZeroVar hQd)
        rw [map_add, map_mul, rename_X, hfix] at hdec
        have hnot_ez : v ∉ (rename f (evalZeroVar v Q)).vars :=
          hnotMem_rename f _ v fun x hx heq ↦ notMem_vars_evalZeroVar v Q (hpre x heq ▸ hx)
        have hnot_pd : v ∉ (rename f (pderiv v Q)).vars :=
          hnotMem_rename f _ v fun x hx heq ↦ notMem_vars_pderiv_of_degreeOf_le_one hQd (hpre x heq ▸ hx)
        refine ⟨?_, ?_⟩
        · rw [hdec]
          exact (degreeOf_add_le v _ _).trans (max_le
            ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_X_self, degreeOf_eq_zero_of_notMem_vars hnot_pd]))
            (by rw [degreeOf_eq_zero_of_notMem_vars hnot_ez]; exact Nat.zero_le 1))
        · rw [hdec, map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot_pd,
            pderiv_eq_zero_of_notMem_vars hnot_ez]
          simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
      have hW2_u3 : pairWronskian (rename u3ToU1 (g11 P)) (rename u3ToU1 (f11 P)) u2SubB = 0 := by
        have h0 := congrArg (rename u3ToU1) hW2
        have hg2 := hdeg_ren u3ToU1 u2SubB (by decide) (by decide) (g11 P) (hg11_deg u2SubB)
        have hf2 := hdeg_ren u3ToU1 u2SubB (by decide) (by decide) (f11 P) (hf11_deg u2SubB)
        unfold pairWronskian at h0 ⊢; rw [map_zero, map_sub, map_mul, map_mul, ← hg2.2, ← hf2.2] at h0; exact h0
      have hcomp23 : u2ToU1Sub ∘ u3ToU1 = u23ToU1Sub :=
        funext (by decide : ∀ u : NonTop4, u2ToU1Sub (u3ToU1 u) = u23ToU1Sub u)
      have hf_u23 : rename u2ToU1Sub (rename u3ToU1 (f11 P)) = 0 := by rw [rename_rename, hcomp23]; exact hf11_u23
      rw [pairWronskian_u2_of_rename_u2ToU1_eq_zero
        (hdeg_ren u3ToU1 u2SubB (by decide) (by decide) (g11 P) (hg11_deg u2SubB)).1
        (hdeg_ren u3ToU1 u2SubB (by decide) (by decide) (f11 P) (hf11_deg u2SubB)).1 hf_u23,
        neg_eq_zero, rename_rename, hcomp23] at hW2_u3
      have hpd2 : pderiv u2SubB (rename u3ToU1 (f11 P)) = 0 := (mul_eq_zero.mp hW2_u3).resolve_right hg11_u23
      have hf_u3 : rename u3ToU1 (f11 P) = 0 := by
        have hsub : rename u3ToU1 (f11 P) = rename u2ToU1Sub (rename u3ToU1 (f11 P)) +
            (X u2SubB - X u1SubB) * pderiv u2SubB (rename u3ToU1 (f11 P)) := by
          apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro g
          have hd := (hdeg_ren u3ToU1 u2SubB (by decide) (by decide) (f11 P) (hf11_deg u2SubB)).1
          have h1 := eval_update_linear hd g (g u2SubB); rw [update_eq_self] at h1
          have h2 := eval_update_linear hd g (g u1SubB)
          have hren : eval g (rename u2ToU1Sub (rename u3ToU1 (f11 P))) = eval (update g u2SubB (g u1SubB)) (rename u3ToU1 (f11 P)) := by
            rw [eval_rename]
            exact eval_eq_of_eq_on_vars fun u _ ↦ by
              dsimp only [Function.comp_apply]; by_cases hu : u = u2SubB <;> simp [u2ToU1Sub, hu]
          simp only [map_sub, map_add, map_mul, eval_X, hren]; linear_combination h1 - h2
        rw [hf_u23, hpd2, mul_zero, add_zero] at hsub; exact hsub
      let u1ToU3 : NonTop4 → NonTop4 := fun u ↦ if u = u1SubB then u3SubB else u
      have hf_u1 : rename u1ToU3 (f11 P) = 0 := by
        refine funext_zero_of_eval_zero fun g ↦ ?_
        have h0 := congrArg (MvPolynomial.eval (update g u1SubB (g u3SubB))) hf_u3
        rw [map_zero, eval_rename] at h0
        rw [eval_rename, ← h0]
        refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
        dsimp only [Function.comp_apply]
        by_cases hu1 : u = u1SubB
        · subst hu1; simp [u1ToU3, u3ToU1]
        · by_cases hu3 : u = u3SubB
          · subst hu3; simp [u1ToU3, u3ToU1]
          · simp [u1ToU3, u3ToU1, hu1, hu3]
      have hsub1 (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf u1SubB ≤ 1) :
          Q = rename u1ToU3 Q + (X u1SubB - X u3SubB) * pderiv u1SubB Q := by
        apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro g
        have h1 := eval_update_linear hQd g (g u1SubB); rw [update_eq_self] at h1
        have h2 := eval_update_linear hQd g (g u3SubB)
        have hren : eval g (rename u1ToU3 Q) = eval (update g u1SubB (g u3SubB)) Q := by
          rw [eval_rename]
          exact eval_eq_of_eq_on_vars fun u _ ↦ by
            dsimp only [Function.comp_apply]; by_cases hu : u = u1SubB <;> simp [u1ToU3, hu]
        simp only [map_sub, map_add, map_mul, eval_X, hren]; linear_combination h1 - h2
      have hf_pd1_ne : pderiv u1SubB (f11 P) ≠ 0 := fun h0 ↦ hf11_ne (by
        have h := hsub1 (f11 P) (hf11_deg u1SubB); rwa [hf_u1, h0, mul_zero, add_zero] at h)
      have hW1_fac : -(pderiv u1SubB (f11 P) * rename u1ToU3 (g11 P)) = 0 := by
        have hg := hsub1 (g11 P) (hg11_deg u1SubB)
        have hf := hsub1 (f11 P) (hf11_deg u1SubB); rw [hf_u1, zero_add] at hf
        unfold pairWronskian at hW1
        linear_combination hW1 + pderiv u1SubB (f11 P) * hg - pderiv u1SubB (g11 P) * hf
      have hg_u1 : rename u1ToU3 (g11 P) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hW1_fac)).resolve_left hf_pd1_ne
      have h0 := congrArg (rename u23ToU1Sub) hg_u1
      rw [map_zero, rename_rename, show u23ToU1Sub ∘ u1ToU3 = u23ToU1Sub from funext (by decide : ∀ u : NonTop4, u23ToU1Sub (u1ToU3 u) = u23ToU1Sub u)] at h0
      exact hg11_u23 h0
    obtain ⟨s0, hs0, hWs0_ne⟩ : ∃ s0 : NonTop4, (s0 = u1SubB ∨ s0 = u2SubB) ∧ pairWronskian (g11 P) (f11 P) s0 ≠ 0 :=
      hWs0.elim (fun h ↦ ⟨u1SubB, Or.inl rfl, h⟩) (fun h ↦ ⟨u2SubB, Or.inr rfl, h⟩)
    -- Show `rename w13w23ToW03Sub (wronskianSub P s0) ≠ 0` by checking its `[y₀¹]` coefficient!
    have hL0W_ne : rename (u23ToU1Init ∘ lowerInitSub 0) (wronskianSub P s0) ≠ 0 := by
      rw [hren_L0]; refine rename_lowerInitSub_ne_zero 0 fun h0 ↦ ?_
      have hne_s : s0 ≠ w03SubB ∧ s0 ≠ w13SubB ∧ s0 ≠ w23SubB ∧ s0 ≠ w3Sub 0 ∧ s0 ≠ w3Sub 1 ∧ s0 ≠ w3Sub 2 := by
        rcases hs0 with rfl | rfl <;> decide
      have hpre : ∀ x : NonTop4, w13w23ToW03Sub x = s0 → x = s0 := by
        rcases hs0 with rfl | rfl <;> decide
      have hren_pd (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf s0 ≤ 1) :
          pderiv s0 (rename w13w23ToW03Sub Q) = rename w13w23ToW03Sub (pderiv s0 Q) := by
        have hdec := congrArg (rename w13w23ToW03Sub) (eq_X_mul_pderiv_add_evalZeroVar hQd)
        rw [map_add, map_mul, rename_X, show w13w23ToW03Sub s0 = s0 by rcases hs0 with rfl | rfl <;> decide] at hdec
        have hnot_ez : s0 ∉ (rename w13w23ToW03Sub (evalZeroVar s0 Q)).vars :=
          hnotMem_rename w13w23ToW03Sub _ s0 fun x hx heq ↦ notMem_vars_evalZeroVar s0 Q (hpre x heq ▸ hx)
        have hnot_pd : s0 ∉ (rename w13w23ToW03Sub (pderiv s0 Q)).vars :=
          hnotMem_rename w13w23ToW03Sub _ s0 fun x hx heq ↦ notMem_vars_pderiv_of_degreeOf_le_one hQd (hpre x heq ▸ hx)
        rw [hdec, map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot_pd,
          pderiv_eq_zero_of_notMem_vars hnot_ez]
        simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
      have hpw : pairWronskian (rename w13w23ToW03Sub (topASub P)) (rename w13w23ToW03Sub (topBSub P)) s0 = 0 := by
        have h1 : wronskianSub P s0 = pairWronskian (topASub P) (topBSub P) s0 := by unfold wronskianSub pairWronskian; ring
        rw [h1] at h0
        unfold pairWronskian at h0 ⊢
        rw [map_sub, map_mul, map_mul, ← hren_pd (topASub P) (degreeOf_topASub_le_one hMA s0),
          ← hren_pd (topBSub P) (degreeOf_topBSub_le_one hMA s0)] at h0
        exact h0
      rw [hz.A_eq, hz.A0_eq, hA011_eq, hz.B_eq, hz.B1_eq, hB111_eq] at hpw
      simp only [map_add, map_mul, rename_X, show w13w23ToW03Sub (w3Sub 0) = w3Sub 0 by decide,
        show w13w23ToW03Sub w23SubB = w03SubB by decide, show w13w23ToW03Sub (w3Sub 1) = w3Sub 1 by decide,
        show w13w23ToW03Sub w13SubB = w03SubB by decide, show w13w23ToW03Sub (w3Sub 2) = w3Sub 2 by decide,
        hren_g0_fix (g11 P) hg11_dead.2.2.2.2 hg11_dead.2.2.2.1,
        hren_g0_fix (f11 P) hf11_dead.2.2.2.2 hf11_dead.2.2.2.1] at hpw
      have hfac : X (w3Sub 0) * (X w03SubB ^ 4 * X (w3Sub 1) ^ 2 * X (w3Sub 2) ^ 2 * pairWronskian (g11 P) (f11 P) s0 +
          X (w3Sub 0) * X w03SubB ^ 2 * X (w3Sub 1) * X (w3Sub 2) * pairWronskian (rename w13w23ToW03Sub (A1 P)) (f11 P) s0) = 0 := by
        unfold pairWronskian at hpw ⊢
        simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne hne_s.2.2.2.1.symm, pderiv_X_of_ne hne_s.1.symm,
          pderiv_X_of_ne hne_s.2.2.2.2.1.symm, pderiv_X_of_ne hne_s.2.2.2.2.2.symm, mul_zero, add_zero] at hpw ⊢
        linear_combination hpw
      have h1 := (mul_eq_zero.mp hfac).resolve_left (MvPolynomial.X_ne_zero _)
      have h2 := congrArg (evalZeroVar (w3Sub 0)) h1
      have hnot0 : w3Sub 0 ∉ (pairWronskian (g11 P) (f11 P) s0).vars := by
        unfold pairWronskian; intro hm
        rcases Finset.mem_union.mp (vars_sub_subset _ hm) with h | h
        · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
          · exact notMem_vars_pd_of_notMem _ _ _ hg11_dead.1 h'
          · exact hf11_dead.1 h'
        · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
          · exact hg11_dead.1 h'
          · exact notMem_vars_pd_of_notMem _ _ _ hf11_dead.1 h'
      simp only [map_zero, map_add, map_mul, map_pow, evalZeroVar_X_self, zero_mul, add_zero,
        evalZeroVar_X_of_ne (by decide : w03SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), evalZeroVar_eq_self_of_notMem hnot0] at h2
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (MvPolynomial.X_ne_zero _)) (pow_ne_zero 2 (MvPolynomial.X_ne_zero _)))
        (pow_ne_zero 2 (MvPolynomial.X_ne_zero _)) ((mul_eq_zero.mp h2).resolve_right hWs0_ne)
    let k3b : Fin 4 → Fin 5 := ![0, 1, 2, 3]
    let v3b : Fin 4 → InitialVertex 4 := ![lowerInitSub 0 s0, e14V, e24V, e34V]
    have hM3b : G_base * (∏ j : Fin 4, rename u23ToU1Init (lowerA4 (polyFn P) (k3b j))) *
        (∏ j : Fin 4, lowerNC P u23ToU1Init (k3b j) (v3b j) (0 : K) (1 : K)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hG_base_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hLmA_ne (k3b j))) ?_
      rw [Finset.prod_ne_zero_iff]; intro j _; fin_cases j
      · change lowerNC P u23ToU1Init 0 (lowerInitSub 0 s0) 0 1 ≠ 0
        rw [lowerNC_eq hMA u23ToU1Init 0 (lowerInitSub 0 s0) s0 (by rcases hs0 with rfl | rfl <;> decide) 0 1, sub_zero, map_one, one_mul]
        exact hL0W_ne
      · change lowerNC P u23ToU1Init 1 e14V 0 1 ≠ 0
        rw [lowerNC_eq hMA u23ToU1Init 1 e14V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul, hren_L1]
        exact hL1_ne hWy3_w23
      · change lowerNC P u23ToU1Init 2 e24V 0 1 ≠ 0
        rw [lowerNC_eq hMA u23ToU1Init 2 e24V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul, hren_L23 2 (Or.inl rfl)]
        exact rename_lowerInitSub_ne_zero 2 hWy3_w23
      · change lowerNC P u23ToU1Init 3 e34V 0 1 ≠ 0
        rw [lowerNC_eq hMA u23ToU1Init 3 e34V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul, hren_L23 3 (Or.inr rfl)]
        exact rename_lowerInitSub_ne_zero 3 hWy3_w23
    exact hcontra (rename_eq_zero_of_sweepN_collapse hMA u23ToU1Init 4 k3b (by decide) (by decide) v3b
      (by rcases hs0 with rfl | rfl <;> decide) (by rcases hs0 with rfl | rfl <;> decide)
      u23ToU1Sub u23ToU1Init_upper4_fac u23ToU1Init_upper4_fix
      G_base (fun _ ↦ 0) (fun _ ↦ 1) hM3b (topASub P)
      (fun m hm4 hmk _ _ ↦ by
        exfalso; have hc : ∀ x : Fin 5, x ≠ 4 → x ≠ 0 → x ≠ 1 → x ≠ 2 → x ≠ 3 → False := by decide
        exact hc m hm4 (fun h ↦ hmk 0 h.symm) (fun h ↦ hmk 1 h.symm) (fun h ↦ hmk 2 h.symm) (fun h ↦ hmk 3 h.symm))
      (fun a haG _ ↦ by rw [hcol_eq a 4]; exact (hA4_van a haG).1))

end AllZeroHyp

end BranchIIbStep1B4b

end
end IntegrableSystems.BHCC.GlobalO1LevelInf