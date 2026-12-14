module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep1A3

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 2A (`Step1B1`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of:
1. Subcase `4B-2` (`f₁₀ = 0, g₁₀ ≠ 0 → False`), yielding `AllZeroHyp.g10_eq_zero`;
2. Subcase `4B-4a/b`: `W_{w₁₃}(B', A') = 0`, i.e., `B' * g₀₁ = A' * f₀₁` and `f₀₁ = 0 ↔ g₀₁ = 0`.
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

section BranchIIbStep1B1

variable {K : Type*} [Field K]

/-! ## 1. Collapse Maps for `4B-2` Step 5 (`u₂ ↦ u₁`) and `hEq` / `H_r` Helpers -/

/-- `u₂ ↦ u₁` collapse on `NonTop4` (fixing all other 14 vertices). -/
def u2ToU1Sub (u : NonTop4) : NonTop4 :=
  if u = u2SubB then u1SubB else u

/-- Collapse `φ : U₄.u₂ = w23_3V ↦ U₄.u₁ = w13_3V` on `InitialVertex 4` (fixing all other 25 vertices). -/
def u2ToU1Init (v : InitialVertex 4) : InitialVertex 4 :=
  if v = w23_3V then w13_3V else v

/-- `w₂₃ ↦ w₁₃` collapse on `NonTop4` (induced on `L₃` by `u2ToU1Init`). -/
def w23ToW13Sub (u : NonTop4) : NonTop4 :=
  if u = w23SubB then w13SubB else u

/-- `w₁₃ ↦ w₀₃` collapse on `NonTop4` (induced on `L₀` by `u2ToU1Init`). -/
def w13ToW03Sub (u : NonTop4) : NonTop4 :=
  if u = w13SubB then w03SubB else u

/-- `s₁` collapse factors through `u2ToU1Sub` and `w23ToW13Sub ∘ u2ToU1Sub`. -/
theorem s1Collapse4_comp_u2ToU1Sub : ∀ u : NonTop4, s1Collapse4 (u2ToU1Sub u) = s1Collapse4 u := by
  decide

theorem s1Collapse4_comp_w23ToW13_u2ToU1 :
    ∀ u : NonTop4, s1Collapse4 (w23ToW13Sub (u2ToU1Sub u)) = s1Collapse4 u := by
  decide

theorem u2ToU1Init_comp_lowerInitSub_1_injective :
    Function.Injective (u2ToU1Init ∘ lowerInitSub 1) := by
  intro u v h
  dsimp only [Function.comp, u2ToU1Init] at h
  split_ifs at h with hu hv hv
  · exact lowerInitSub_injective 1 (hu.trans hv.symm)
  · exfalso; have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 1) h
    have h1 : w13_3V.1 1 = true := by decide
    have h2 : (lowerInitSub 1 v).1 1 = false := by
      simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)]
    rw [h1, h2] at hb; cases hb
  · exfalso; have hb := congrArg (fun w : InitialVertex 4 ↦ w.1 1) h
    have h1 : w13_3V.1 1 = true := by decide
    have h2 : (lowerInitSub 1 u).1 1 = false := by
      simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)]
    rw [h1, h2] at hb; cases hb
  · exact lowerInitSub_injective 1 h

theorem u2ToU1Init_comp_lowerInitSub_2 :
    ∀ u : NonTop4, u2ToU1Init (lowerInitSub 2 u) = lowerInitSub 2 u := by decide

theorem u2ToU1Init_comp_lowerInitSub_4 :
    ∀ u : NonTop4, u2ToU1Init (lowerInitSub 4 u) = lowerInitSub 4 u := by decide

theorem u2ToU1Init_comp_lowerInitSub_3 :
    ∀ u : NonTop4, u2ToU1Init (lowerInitSub 3 u) = lowerInitSub 3 (w23ToW13Sub u) := by decide

theorem u2ToU1Init_comp_lowerInitSub_0 :
    ∀ u : NonTop4, u2ToU1Init (lowerInitSub 0 u) = lowerInitSub 0 (w13ToW03Sub u) := by decide

theorem u2ToU1Init_upper4_fac :
    ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth 4 true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth 4 true u'.1) < 4),
      u2ToU1Init ⟨Fin.insertNth 4 true u.1, hw⟩ = u2ToU1Init ⟨Fin.insertNth 4 true u'.1, hw'⟩ →
        u2ToU1Sub u = u2ToU1Sub u' := by decide

theorem u2ToU1Init_upper4_fix :
    ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth 4 true u.1) < 4 → u2ToU1Sub u = u := by decide

theorem u2ToU1Init_upper0_fix :
    ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth 0 true u.1) < 4),
      u2ToU1Init ⟨Fin.insertNth 0 true u.1, hw⟩ = ⟨Fin.insertNth 0 true u.1, hw⟩ := by decide

/-- Exact algebraic identity: if `rename u2ToU1Sub B = 0` and `A, B` have degree `≤ 1` in `u₂`,
then `pairWronskian A B u₂ = -(pderiv u₂ B * rename u2ToU1Sub A)`. -/
theorem pairWronskian_u2_of_rename_u2ToU1_eq_zero [Infinite K]
    {A B : MvPolynomial NonTop4 K} (hAd : A.degreeOf u2SubB ≤ 1) (hBd : B.degreeOf u2SubB ≤ 1)
    (hB0 : rename u2ToU1Sub B = 0) :
    pairWronskian A B u2SubB = -(pderiv u2SubB B * rename u2ToU1Sub A) := by
  have hsub (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf u2SubB ≤ 1) :
      Q = rename u2ToU1Sub Q + (X u2SubB - X u1SubB) * pderiv u2SubB Q := by
    apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro g
    have h1 := eval_update_linear hQd g (g u2SubB)
    rw [update_eq_self] at h1
    have h2 := eval_update_linear hQd g (g u1SubB)
    have hren : eval g (rename u2ToU1Sub Q) = eval (update g u2SubB (g u1SubB)) Q := by
      rw [eval_rename]
      refine congrArg (fun f ↦ eval f Q) (funext fun u ↦ ?_)
      dsimp only [Function.comp, u2ToU1Sub]
      by_cases hu : u = u2SubB <;> simp [hu]
    simp only [map_sub, map_add, map_mul, eval_X, hren]
    linear_combination h1 - h2
  have hA := hsub A hAd
  have hB := hsub B hBd
  rw [hB0, zero_add] at hB
  unfold pairWronskian
  linear_combination pderiv u2SubB A * hB - pderiv u2SubB B * hA

/-- Same algebraic identity for `wronskianSub P u2SubB = pairWronskian (topASub P) (topBSub P) u2SubB`. -/
theorem wronskianSub_u2_of_rename_u2ToU1_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hB0 : rename u2ToU1Sub (topBSub P) = 0) :
    wronskianSub P u2SubB = -(pderiv u2SubB (topBSub P) * rename u2ToU1Sub (topASub P)) := by
  have hAd := degreeOf_topASub_le_one hMA u2SubB
  have hBd := degreeOf_topBSub_le_one hMA u2SubB
  exact pairWronskian_u2_of_rename_u2ToU1_eq_zero hAd hBd hB0

namespace AllZeroHyp

/-- Helper `B2' := f01 P + X w13SubB * f11 P` for Subcase `4B-2` (`f10 P = 0`). -/
private abbrev B2'4B2 (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  f01 P + X w13SubB * f11 P

/-- Helper `clU3 P Q`: cleared upper eval on `U₃` clearing `lowerA4 2` and `lowerA4 4`. -/
private abbrev clU3_4B2 (P : MvPolynomial (Vertex 4) K) (Q : MvPolynomial NonTop4 K) :
    MvPolynomial (InitialVertex 4) K :=
  lowerA4 (polyFn P) 2 * clearedUpperEval4 P 3 (evalZeroVar (w3Sub 2) Q) -
    lowerB4 (polyFn P) 2 * clearedUpperEval4 P 3 (pderiv (w3Sub 2) Q)

private theorem eval_clU3_4B2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (_hz : AllZeroHyp P)
    (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (a : InitialData 4 K)
    (haA2 : eval a (lowerA4 (polyFn P) 2) ≠ 0) (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
    eval a (clU3_4B2 P Q) = eval a (lowerA4 (polyFn P) 2) * eval a (lowerA4 (polyFn P) 4) * eval (upperProf P a 3) Q := by
  have hZ2 : upperProf P a 3 (w3Sub 2) = -eval a (lowerB4 (polyFn P) 2) / eval a (lowerA4 (polyFn P) 2) := by
    rw [← show upSlot 3 2 = w3Sub 2 by decide, upperProf_upSlot P a (by decide)]; unfold lowerZ; simp
  have hdec : eval (upperProf P a 3) Q = eval (upperProf P a 3) (evalZeroVar (w3Sub 2) Q) +
      upperProf P a 3 (w3Sub 2) * eval (upperProf P a 3) (pderiv (w3Sub 2) Q) := by
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 2))]
    simp only [map_add, map_mul, eval_X]; ring
  dsimp only [clU3_4B2]
  rw [map_sub, map_mul, map_mul,
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez hQd _)
      (notMem_vars_ez_of_notMem _ _ _ hQ0) (notMem_vars_ez_of_notMem _ _ _ hQ1) (notMem_vars_evalZeroVar _ _) a haA4,
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_pd hQd _)
      (notMem_vars_pd_of_notMem _ _ _ hQ0) (notMem_vars_pd_of_notMem _ _ _ hQ1)
      (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))) a haA4, hdec, hZ2]
  field_simp [haA2]; ring

private theorem subcase_4B2_step1_lin [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0)
    (r : Fin 5) (hr : r = 1 ∨ r = 2) (a : InitialData 4 K)
    (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
    (hZ1 : lowerZ P id a 1 ≠ 0) (hZ2 : lowerZ P id a 2 ≠ 0)
    (he01 : a e01V ≠ 0) (hw0 : a w0V ≠ 0) (he02 : a e02V ≠ 0) (hw23_3 : a w23_3V ≠ 0) (he13 : a e13V ≠ 0)
    (hL0B2' : eval (a ∘ lowerInitSub 0) (B2'4B2 P) ≠ 0) (hL3A0 : eval (a ∘ lowerInitSub 3) (A011 P) ≠ 0)
    (hd00 : a w0V * a e02V * a w23_3V * eval (a ∘ lowerInitSub 0) (g10 P) +
      a e01V * eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 2) (A1 P)) ≠ 0) :
    (a w0V * a e02V * a w23_3V * eval (a ∘ lowerInitSub 0) (g10 P) +
      a e01V * eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 2) (A1 P))) *
      (eval (upperProf P a 3) (B111 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a r) (g10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (g01 P)) +
        eval (upperProf P a 3) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (f01 P)) =
    a e01V * a w0V * a e02V * eval (a ∘ lowerInitSub 0) (B2'4B2 P) *
      eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 3) (B111 P) * eval (upperProf P a r) (a111_0 P) := by
  have hMA := hz.cand.multiAffine
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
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
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  have hg11_dead : w3Sub 0 ∉ (g11 P).vars ∧ w3Sub 1 ∉ (g11 P).vars ∧ w3Sub 2 ∉ (g11 P).vars ∧ w23SubB ∉ (g11 P).vars ∧ w13SubB ∉ (g11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB))⟩
  have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧ w23SubB ∉ (a111_0 P).vars ∧ w13SubB ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  set B2' := B2'4B2 P
  have hB111_eq : B111 P = X (w3Sub 2) * B2' := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hf10] at h1
    dsimp only [B2', B2'4B2, B2'4B2]; linear_combination h1
  have hB2'_pd : pderiv (w3Sub 2) (B111 P) = B2' := by
    rw [hB111_eq, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
        rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
        · exact hf01_dead.2.2.1 h1
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
          · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
          · exact hf11_dead.2.2.1 h4)]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
  have hB2'_dead : w3Sub 0 ∉ B2'.vars ∧ w3Sub 1 ∉ B2'.vars ∧ w3Sub 2 ∉ B2'.vars ∧ w23SubB ∉ B2'.vars := by
    rw [← hB2'_pd]
    exact ⟨notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1,
      notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2⟩
  have hA011_eq : A011 P = X w13SubB * g10 P + X (w3Sub 2) * (g01 P + X w13SubB * g11 P) := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero] at h1
    linear_combination h1
  let Wr : K := if r = 1 then a e02V else a e01V
  let Y1r : K := if r = 1 then lowerZ P id a 2 else lowerZ P id a 1
  let z1 : K := lowerZ P id a 1
  have hWr : Wr ≠ 0 := by
    rcases hr with rfl | rfl
    · simpa [Wr] using he02
    · simpa [Wr] using he01
  have hY1r : Y1r ≠ 0 := by
    rcases hr with rfl | rfl
    · simpa [Y1r] using hZ2
    · simpa [Y1r] using hZ1
  set d00 := a w0V * a e02V * a w23_3V * eval (a ∘ lowerInitSub 0) (g10 P) +
    a e01V * eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 2) (A1 P))
  set d01 := eval (a ∘ lowerInitSub 0) (pderiv (w3Sub 2) (topASub P))
  set n0 := a e01V * a w0V * a e02V * eval (a ∘ lowerInitSub 0) B2'
  set d30 := a w23_3V * a e13V * eval (a ∘ lowerInitSub 3) (A011 P)
  set d31 := eval (a ∘ lowerInitSub 3) (A1 P)
  set n3 := a w23_3V * a e13V * eval (a ∘ lowerInitSub 3) (B111 P)
  have hd30 : d30 ≠ 0 := mul_ne_zero (mul_ne_zero hw23_3 he13) hL3A0
  have hn0 : n0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero he01 hw0) he02) hL0B2'
  set d0p : Polynomial K := Polynomial.C d00 + Polynomial.C d01 * Polynomial.X
  set d3p : Polynomial K := Polynomial.C d30 + Polynomial.C d31 * Polynomial.X
  set qt : Polynomial K := Polynomial.X * d0p * d3p
  have hqt : qt ≠ 0 := mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hd00))
    (poly_C_add_C_mul_X_ne_zero hd30)
  -- `Ur` independence under `e03V` (for `{y₀, y₁, y₂, w₁₃}`-free `Q`, `r ∈ {1, 2}`):
  have hUr_ind (Q : MvPolynomial NonTop4 K)
      (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w13SubB ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e03V t) r) Q = eval (upperProf P a r) Q := by
    have hr4 : r ≠ 4 := by rcases hr with rfl | rfl <;> decide
    have hlt : Cube.weight (Fin.insertNth r true w13SubB.1) < 4 := by rcases hr with rfl | rfl <;> decide
    have heq : (⟨Fin.insertNth r true w13SubB.1, hlt⟩ : InitialVertex 4) = e03V :=
      Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)
    exact eval_upperProf_update_indep4 hMA hr4 (by decide : e03V.1 4 = true) hQ.1 hQ.2.1 hQ.2.2.1
      (upper_dir_ne_of_notMem heq hQ.2.2.2) a t
  have hU3_ind (Q : MvPolynomial NonTop4 K) (hQ0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e03V t) 3) Q = eval (upperProf P a 3) Q := by
    refine eval_upperProf_update_indep hMA 3 e03V Q
      (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw)
      (fun m hm hmem ↦ by
        by_cases hm0 : m = 0
        · exact absurd (hm0 ▸ hmem) (by simpa [show upSlot 3 0 = w3Sub 0 by decide] using hQ0)
        · have hclosed : ∀ k : Fin 5, k ≠ 3 → k ≠ 0 → e03V.1 k = true := by decide
          exact hclosed m hm hm0) a t
  -- Build polynomial `Qt` = cleared `(B(U_r) A(U_3) - B(U_3) A(U_r)) / (Z₀(t) * t)`!
  -- Wait: let's write the `t`-polynomials for `A110(U_r), A101(U_r), A111(U_r)` explicitly (cleared by `d3p`):
  set a110_10 := evalZeroVar (w3Sub 2) (pderiv w13SubB (A110 P))
  set a110_01 := evalZeroVar w13SubB (pderiv (w3Sub 2) (A110 P))
  set a110_11 := pderiv w13SubB (pderiv (w3Sub 2) (A110 P))
  set a101_10 := evalZeroVar (w3Sub 2) (pderiv w13SubB (A101 P))
  set a101_01 := evalZeroVar w13SubB (pderiv (w3Sub 2) (A101 P))
  set a101_11 := pderiv w13SubB (pderiv (w3Sub 2) (A101 P))
  set a111_10 := evalZeroVar (w3Sub 2) (pderiv w13SubB (A111 P))
  set a111_01 := evalZeroVar w13SubB (pderiv (w3Sub 2) (A111 P))
  set a111_11 := pderiv w13SubB (pderiv (w3Sub 2) (A111 P))
  have hdead4 (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) :
      (w3Sub 0 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧ w3Sub 1 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars ∧ w13SubB ∉ (evalZeroVar (w3Sub 2) (pderiv w13SubB Q)).vars) ∧
      (w3Sub 0 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧ w3Sub 1 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars ∧ w13SubB ∉ (evalZeroVar w13SubB (pderiv (w3Sub 2) Q)).vars) ∧
      (w3Sub 0 ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars ∧ w3Sub 1 ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars ∧
        w3Sub 2 ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars ∧ w13SubB ∉ (pderiv w13SubB (pderiv (w3Sub 2) Q)).vars) :=
    ⟨⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQ0),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQ1),
      notMem_vars_evalZeroVar _ _,
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd w13SubB))⟩,
     ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQ0),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQ1),
      notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_evalZeroVar _ _⟩,
     ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQ0),
      notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQ1),
      notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 2))),
      notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hQd w13SubB))⟩⟩
  have hd110 := hdead4 (A110 P) hz.A110_deg hz.A110_dead.1 hz.A110_dead.2.1
  have hd101 := hdead4 (A101 P) hz.A101_deg hz.A101_dead.1 hz.A101_dead.2.1
  have hd111 := hdead4 (A111 P) hz.A111_deg hz.A111_dead.1 hz.A111_dead.2.1
  set cB111r : Polynomial K := -Polynomial.C n3 * (Polynomial.C (eval (upperProf P a r) (f01 P)) +
    Polynomial.X * Polynomial.C (eval (upperProf P a r) (f11 P)))
  set cA011r : Polynomial K := d3p * Polynomial.C (eval (upperProf P a r) (g10 P)) -
    Polynomial.C n3 * (Polynomial.C (eval (upperProf P a r) (g01 P)) +
      Polynomial.X * Polynomial.C (eval (upperProf P a r) (g11 P)))
  set cA1r : Polynomial K :=
    Polynomial.C (Wr * Y1r) * d3p * Polynomial.C (eval (upperProf P a r) (a111_0 P)) +
    Polynomial.X * (
      Polynomial.C Wr * (d3p * Polynomial.C (eval (upperProf P a r) a110_10) -
        Polynomial.C n3 * (Polynomial.C (eval (upperProf P a r) a110_01) + Polynomial.X * Polynomial.C (eval (upperProf P a r) a110_11))) +
      Polynomial.C Y1r * (d3p * Polynomial.C (eval (upperProf P a r) a101_10) -
        Polynomial.C n3 * (Polynomial.C (eval (upperProf P a r) a101_01) + Polynomial.X * Polynomial.C (eval (upperProf P a r) a101_11))) +
      Polynomial.C (Wr * Y1r) * (d3p * Polynomial.C (eval (upperProf P a r) a111_10) -
        Polynomial.C n3 * (Polynomial.C (eval (upperProf P a r) a111_01) + Polynomial.X * Polynomial.C (eval (upperProf P a r) a111_11))))
  let Qt : Polynomial K :=
    Polynomial.C (Wr * Y1r) * cB111r *
      (d0p * Polynomial.C (a e01V * z1 * eval (upperProf P a 3) (A011 P)) -
        Polynomial.X * Polynomial.C (n0 * eval (upperProf P a 3) (A1 P))) -
    Polynomial.C (a e01V * z1 * eval (upperProf P a 3) (B111 P)) *
      (Polynomial.C (Wr * Y1r) * d0p * cA011r - Polynomial.C n0 * cA1r)
  have hQt_zero : Qt = 0 := poly_eq_zero_of_eval_zero_outside Qt qt hqt fun t ht ↦ by
    simp only [qt, d0p, d3p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_ne_zero_iff] at ht
    obtain ⟨⟨ht0, hd0⟩, hd3⟩ := ht
    set at_ := update a e03V t
    have hat_A0_val : eval at_ (lowerA4 (polyFn P) 0) = d00 + d01 * t := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename,
        comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide) a t,
        eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 2))]
      have hezA : evalZeroVar (w3Sub 2) (topASub P) =
          X w23SubB * X (w3Sub 1) * X w13SubB * g10 P + X (w3Sub 0) * evalZeroVar (w3Sub 2) (A1 P) := by
        rw [hz.A_eq, hz.A0_eq, hA011_eq]
        simp only [map_add, map_mul, evalZeroVar_X_self,
          evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 2),
          evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
          evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
          evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
          zero_mul, add_zero, evalZeroVar_eq_self_of_notMem hg10_dead.2.2.1]; ring
      rw [hezA]; simp only [map_add, map_mul, eval_X,
        show (a ∘ lowerInitSub 0) w23SubB = a w0V from congrArg a (by decide),
        show (a ∘ lowerInitSub 0) (w3Sub 1) = a e02V from congrArg a (by decide),
        show (a ∘ lowerInitSub 0) w13SubB = a w23_3V from congrArg a (by decide),
        show (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V from congrArg a (by decide)]
      dsimp only [d00, d01]; ring
    have hat_B0_val : eval at_ (lowerB4 (polyFn P) 0) = t * n0 := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename,
        comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide) a t, hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 2),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
        eval_update_of_notMem hB2'_dead.2.2.1,
        show (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V from congrArg a (by decide),
        show (a ∘ lowerInitSub 0) w23SubB = a w0V from congrArg a (by decide),
        show (a ∘ lowerInitSub 0) (w3Sub 1) = a e02V from congrArg a (by decide)]
      dsimp only [n0]; ring
    have hat_A3_val : eval at_ (lowerA4 (polyFn P) 3) = d30 + d31 * t := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename,
        comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) a t, hz.A_eq, hz.A0_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        eval_update_of_notMem hz.A011_dead.1,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide)]
      dsimp only [d30, d31]; ring
    have hat_B3_val : eval at_ (lowerB4 (polyFn P) 3) = t * n3 := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename,
        comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) a t, hz.B_eq, hz.B1_eq]
      simp only [map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        eval_update_of_notMem hz.B111_dead.1,
        show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide)]
      dsimp only [n3]
    have hat_A : ∀ m : Fin 5, eval at_ (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      by_cases hm0 : m = 0
      · subst hm0; rw [hat_A0_val]; exact hd0
      · by_cases hm3 : m = 3
        · subst hm3; rw [hat_A3_val]; exact hd3
        · rw [lowerA4_eq_rename_topASub hMA, eval_rename,
            comp_update_lower_of_bit_true m ((by decide : ∀ k : Fin 5, k ≠ 0 → k ≠ 3 → e03V.1 k = true) m hm0 hm3)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA m
    set z0t := -(t * n0) / (d00 + d01 * t)
    set z3t := -(t * n3) / (d30 + d31 * t)
    have hinv0 : (d00 + d01 * t) * z0t = -(t * n0) := mul_div_cancel₀ _ hd0
    have hinv3 : (d30 + d31 * t) * z3t = -(t * n3) := mul_div_cancel₀ _ hd3
    have hz0t_ne : z0t ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht0 hn0)) hd0
    have hZ0_eq : lowerZ P id at_ 0 = z0t := by unfold lowerZ; simp [hat_A0_val, hat_B0_val, z0t]
    have hZ3_eq : lowerZ P id at_ 3 = z3t := by unfold lowerZ; simp [hat_A3_val, hat_B3_val, z3t]
    have hZ1_eq : lowerZ P id at_ 1 = lowerZ P id a 1 := by
      rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, comp_update_lower_of_bit_true 1 (by decide : e03V.1 1 = true)]
    have hZ2_eq : lowerZ P id at_ 2 = lowerZ P id a 2 := by
      rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, comp_update_lower_of_bit_true 2 (by decide : e03V.1 2 = true)]
    have hcr := cross_upperProf hz.cand at_ r 3 hat_A
    -- Evaluate `topBSub, topASub` at `U_3(at_)` and `U_r(at_)`:
    have hU3_y0 : upperProf P at_ 3 (w3Sub 0) = z0t := by
      rw [← hZ0_eq, ← show upSlot 3 0 = w3Sub 0 by decide]; exact upperProf_upSlot P at_ (by decide)
    have hU3_y1 : upperProf P at_ 3 (w3Sub 1) = z1 := by
      dsimp only [z1]; rw [← hZ1_eq, ← show upSlot 3 1 = w3Sub 1 by decide]; exact upperProf_upSlot P at_ (by decide)
    have hU3_w23 : upperProf P at_ 3 w23SubB = a e01V := by
      rw [upperProf_eq_of_lt_eq P at_ 3 w23SubB e01V (by decide) (by decide)]
      dsimp only [at_]; rw [Function.update_of_ne (by decide : e01V ≠ e03V)]
    have hUr_y0 : upperProf P at_ r (w3Sub 0) = z0t := by
      have hup : upSlot r 0 = w3Sub 0 := by rcases hr with rfl | rfl <;> decide
      have hr0 : (0 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
      rw [← hZ0_eq, ← hup]; exact upperProf_upSlot P at_ hr0
    have hUr_y2 : upperProf P at_ r (w3Sub 2) = z3t := by
      have hup : upSlot r 3 = w3Sub 2 := by rcases hr with rfl | rfl <;> decide
      have hr3 : (3 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
      rw [← hZ3_eq, ← hup]; exact upperProf_upSlot P at_ hr3
    have hUr_w13 : upperProf P at_ r w13SubB = t := by
      have hlt : Cube.weight (Fin.insertNth r true w13SubB.1) < 4 := by rcases hr with rfl | rfl <;> decide
      have heq : (⟨Fin.insertNth r true w13SubB.1, hlt⟩ : InitialVertex 4) = e03V :=
        Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)
      rw [upperProf_of_lt P at_ r w13SubB hlt, heq]; dsimp only [at_]; rw [update_self]
    have hUr_w23 : upperProf P at_ r w23SubB = Wr := by
      rcases hr with rfl | rfl
      · simp only [Wr, ↓reduceIte]
        rw [upperProf_eq_of_lt_eq P at_ 1 w23SubB e02V (by decide) (by decide)]
        dsimp only [at_]; rw [Function.update_of_ne (by decide : e02V ≠ e03V)]
      · simp only [Wr, show (2 : Fin 5) = 1 ↔ False by decide, ↓reduceIte]
        rw [upperProf_eq_of_lt_eq P at_ 2 w23SubB e01V (by decide) (by decide)]
        dsimp only [at_]; rw [Function.update_of_ne (by decide : e01V ≠ e03V)]
    have hUr_y1 : upperProf P at_ r (w3Sub 1) = Y1r := by
      rcases hr with rfl | rfl
      · simp only [Y1r, ↓reduceIte]; rw [← hZ2_eq, ← show upSlot 1 2 = w3Sub 1 by decide]; exact upperProf_upSlot P at_ (by decide)
      · simp only [Y1r, show (2 : Fin 5) = 1 ↔ False by decide, ↓reduceIte]
        rw [← hZ1_eq, ← show upSlot 2 1 = w3Sub 1 by decide]; exact upperProf_upSlot P at_ (by decide)
    have hBU3 : eval (upperProf P at_ 3) (topBSub P) = z0t * (a e01V * z1 * eval (upperProf P a 3) (B111 P)) := by
      rw [hz.B_eq, hz.B1_eq]; simp only [map_mul, eval_X, hU3_y0, hU3_w23, hU3_y1]
      dsimp only [at_]; rw [hU3_ind (B111 P) hz.B111_dead.1 t]
    have hAU3 : eval (upperProf P at_ 3) (topASub P) =
        a e01V * z1 * eval (upperProf P a 3) (A011 P) + z0t * eval (upperProf P a 3) (A1 P) := by
      rw [hz.A_eq, hz.A0_eq]; simp only [map_add, map_mul, eval_X, hU3_y0, hU3_w23, hU3_y1]
      dsimp only [at_]
      rw [hU3_ind (A011 P) hz.A011_dead.1 t,
        hU3_ind (A1 P) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) t]
    have hcl_B111r : (d30 + d31 * t) * eval (upperProf P at_ r) (B111 P) = t * cB111r.eval t := by
      rw [hB111_eq]; simp only [B2', B2'4B2, map_add, map_mul, eval_X, hUr_y2, hUr_w13,
        cB111r, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [at_]
      rw [hUr_ind (f01 P) ⟨hf01_dead.1, hf01_dead.2.1, hf01_dead.2.2.1, hf01_dead.2.2.2.2⟩ t,
        hUr_ind (f11 P) ⟨hf11_dead.1, hf11_dead.2.1, hf11_dead.2.2.1, hf11_dead.2.2.2.2⟩ t]
      linear_combination (eval (upperProf P a r) (f01 P) + t * eval (upperProf P a r) (f11 P)) * hinv3
    have hcl_A011r : (d30 + d31 * t) * eval (upperProf P at_ r) (A011 P) = t * cA011r.eval t := by
      rw [hA011_eq]; simp only [map_add, map_mul, eval_X, hUr_y2, hUr_w13,
        cA011r, d3p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [at_]
      rw [hUr_ind (g10 P) ⟨hg10_dead.1, hg10_dead.2.1, hg10_dead.2.2.1, hg10_dead.2.2.2.2⟩ t,
        hUr_ind (g01 P) ⟨hg01_dead.1, hg01_dead.2.1, hg01_dead.2.2.1, hg01_dead.2.2.2.2⟩ t,
        hUr_ind (g11 P) ⟨hg11_dead.1, hg11_dead.2.1, hg11_dead.2.2.1, hg11_dead.2.2.2.2⟩ t]
      linear_combination (eval (upperProf P a r) (g01 P) + t * eval (upperProf P a r) (g11 P)) * hinv3
    have hcl_A1r : (d30 + d31 * t) * eval (upperProf P at_ r) (A1 P) = cA1r.eval t := by
      rw [hz.A1_eq, map_add, map_add, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X, hUr_w23, hUr_y1]
      have h110 : eval (upperProf P at_ r) (A110 P) = t * eval (upperProf P a r) a110_10 +
          z3t * (eval (upperProf P a r) a110_01 + t * eval (upperProf P a r) a110_11) := by
        conv_lhs => rw [decomp_w13_y2 (A110 P) hz.A110_deg,
          show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A110 P)) = a110_0 P from rfl, ha110_0, zero_add]
        simp only [map_add, map_mul, eval_X, hUr_w13, hUr_y2]
        dsimp only [at_]
        rw [show evalZeroVar (w3Sub 2) (pderiv w13SubB (A110 P)) = a110_10 from rfl,
          show evalZeroVar w13SubB (pderiv (w3Sub 2) (A110 P)) = a110_01 from rfl,
          show pderiv w13SubB (pderiv (w3Sub 2) (A110 P)) = a110_11 from rfl,
          hUr_ind a110_10 hd110.1 t, hUr_ind a110_01 hd110.2.1 t, hUr_ind a110_11 hd110.2.2 t]; ring
      have h101 : eval (upperProf P at_ r) (A101 P) = t * eval (upperProf P a r) a101_10 +
          z3t * (eval (upperProf P a r) a101_01 + t * eval (upperProf P a r) a101_11) := by
        conv_lhs => rw [decomp_w13_y2 (A101 P) hz.A101_deg,
          show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A101 P)) = a101_0 P from rfl, ha101_0, zero_add]
        simp only [map_add, map_mul, eval_X, hUr_w13, hUr_y2]
        dsimp only [at_]
        rw [show evalZeroVar (w3Sub 2) (pderiv w13SubB (A101 P)) = a101_10 from rfl,
          show evalZeroVar w13SubB (pderiv (w3Sub 2) (A101 P)) = a101_01 from rfl,
          show pderiv w13SubB (pderiv (w3Sub 2) (A101 P)) = a101_11 from rfl,
          hUr_ind a101_10 hd101.1 t, hUr_ind a101_01 hd101.2.1 t, hUr_ind a101_11 hd101.2.2 t]; ring
      have h111 : eval (upperProf P at_ r) (A111 P) = eval (upperProf P a r) (a111_0 P) +
          t * eval (upperProf P a r) a111_10 +
          z3t * (eval (upperProf P a r) a111_01 + t * eval (upperProf P a r) a111_11) := by
        conv_lhs => rw [decomp_w13_y2 (A111 P) hz.A111_deg]
        simp only [map_add, map_mul, eval_X, hUr_w13, hUr_y2]
        dsimp only [at_]
        rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A111 P)) = a111_0 P from rfl,
          show evalZeroVar (w3Sub 2) (pderiv w13SubB (A111 P)) = a111_10 from rfl,
          show evalZeroVar w13SubB (pderiv (w3Sub 2) (A111 P)) = a111_01 from rfl,
          show pderiv w13SubB (pderiv (w3Sub 2) (A111 P)) = a111_11 from rfl,
          hUr_ind (a111_0 P) ⟨ha111_dead.1, ha111_dead.2.1, ha111_dead.2.2.1, ha111_dead.2.2.2.2⟩ t,
          hUr_ind a111_10 hd111.1 t, hUr_ind a111_01 hd111.2.1 t, hUr_ind a111_11 hd111.2.2 t]; ring
      rw [h110, h101, h111]
      simp only [cA1r, d3p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (Wr * (eval (upperProf P a r) a110_01 + t * eval (upperProf P a r) a110_11) +
        Y1r * (eval (upperProf P a r) a101_01 + t * eval (upperProf P a r) a101_11) +
        Wr * Y1r * (eval (upperProf P a r) a111_01 + t * eval (upperProf P a r) a111_11)) * hinv3
    have hBUr : eval (upperProf P at_ r) (topBSub P) = z0t * (Wr * Y1r * eval (upperProf P at_ r) (B111 P)) := by
      rw [hz.B_eq, hz.B1_eq]; simp only [map_mul, eval_X, hUr_y0, hUr_w23, hUr_y1]
    have hAUr : eval (upperProf P at_ r) (topASub P) =
        Wr * Y1r * eval (upperProf P at_ r) (A011 P) + z0t * eval (upperProf P at_ r) (A1 P) := by
      rw [hz.A_eq, hz.A0_eq]; simp only [map_add, map_mul, eval_X, hUr_y0, hUr_w23, hUr_y1]
    rw [hBUr, hAU3, hBU3, hAUr] at hcr
    have hcr1 : Wr * Y1r * eval (upperProf P at_ r) (B111 P) *
        (a e01V * z1 * eval (upperProf P a 3) (A011 P) + z0t * eval (upperProf P a 3) (A1 P)) =
        a e01V * z1 * eval (upperProf P a 3) (B111 P) *
        (Wr * Y1r * eval (upperProf P at_ r) (A011 P) + z0t * eval (upperProf P at_ r) (A1 P)) := by
      have hfac : z0t * (Wr * Y1r * eval (upperProf P at_ r) (B111 P) *
          (a e01V * z1 * eval (upperProf P a 3) (A011 P) + z0t * eval (upperProf P a 3) (A1 P)) -
          a e01V * z1 * eval (upperProf P a 3) (B111 P) *
          (Wr * Y1r * eval (upperProf P at_ r) (A011 P) + z0t * eval (upperProf P at_ r) (A1 P))) = 0 := by
        linear_combination hcr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hz0t_ne)
    have hfac : t * Qt.eval t = 0 := by
      simp only [Qt, d0p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (d00 + d01 * t) * (d30 + d31 * t) * hcr1 -
        Wr * Y1r * ((d00 + d01 * t) * (a e01V * z1 * eval (upperProf P a 3) (A011 P) + z0t * eval (upperProf P a 3) (A1 P))) * hcl_B111r -
        Wr * Y1r * (t * cB111r.eval t) * eval (upperProf P a 3) (A1 P) * hinv0 +
        a e01V * z1 * eval (upperProf P a 3) (B111 P) * (Wr * Y1r * (d00 + d01 * t)) * hcl_A011r +
        a e01V * z1 * eval (upperProf P a 3) (B111 P) * ((d30 + d31 * t) * eval (upperProf P at_ r) (A1 P)) * hinv0 -
        a e01V * z1 * eval (upperProf P a 3) (B111 P) * (t * n0) * hcl_A1r
    exact (mul_eq_zero.mp hfac).resolve_left ht0
  have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hQt_zero
  simp only [Qt, d0p, d3p, cB111r, cA011r, cA1r, Polynomial.eval_zero, Polynomial.eval_sub,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, zero_mul, add_zero, sub_zero] at h0
  have hfac : Wr * Y1r * a e01V * z1 * (a w23_3V * a e13V) *
      (d00 * (eval (upperProf P a 3) (B111 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a r) (g10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (g01 P)) +
        eval (upperProf P a 3) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (f01 P)) -
      n0 * eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 3) (B111 P) * eval (upperProf P a r) (a111_0 P)) = 0 := by
    dsimp only [d30, n3] at h0; linear_combination -h0
  have hres := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hWr hY1r) he01) hZ1) (mul_ne_zero hw23_3 he13)))
  dsimp only [d00, n0] at hres; exact hres

private theorem subcase_4B2_step1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) :
    (∀ r : Fin 5, r = 1 ∨ r = 2 → ∀ a : InitialData 4 K,
      eval a (lowerA4 (polyFn P) 2) ≠ 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (upperProf P a 3) (B111 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a r) (g10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (g01 P)) +
        eval (upperProf P a 3) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (f01 P) = 0) ∧
    a111_0 P = 0 ∧ f01 P ≠ 0 := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg11_deg : ∀ v, (g11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.A011_deg _) _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A111_deg _) _
  have hA1_deg : ∀ v, (A1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) _
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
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
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  have hg11_dead : w3Sub 0 ∉ (g11 P).vars ∧ w3Sub 1 ∉ (g11 P).vars ∧ w3Sub 2 ∉ (g11 P).vars ∧ w23SubB ∉ (g11 P).vars ∧ w13SubB ∉ (g11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB))⟩
  have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧ w23SubB ∉ (a111_0 P).vars ∧ w13SubB ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  set B2' := B2'4B2 P
  have hB111_eq : B111 P = X (w3Sub 2) * B2' := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hf10] at h1
    dsimp only [B2', B2'4B2, B2'4B2]; linear_combination h1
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
  have hA011_eq : A011 P = X w13SubB * g10 P + X (w3Sub 2) * (g01 P + X w13SubB * g11 P) := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero] at h1
    linear_combination h1
  let clU3 := clU3_4B2 P
  have heval_clU3 := eval_clU3_4B2 hz
  have hStep1_lin := subcase_4B2_step1_lin hz hf10
  -- Now vary `s = e01V` in `hStep1_lin` to get `H_r = 0` (`r = 1, 2`) and `a111_0 = 0`!
  have hHr_and_a111 :
      (∀ r : Fin 5, r = 1 ∨ r = 2 → ∀ a : InitialData 4 K,
        eval a (lowerA4 (polyFn P) 2) ≠ 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
        eval (upperProf P a 3) (B111 P) *
          (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a r) (g10 P) -
            eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (g01 P)) +
          eval (upperProf P a 3) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (f01 P) = 0) ∧
      a111_0 P = 0 := by
    have hHr_open (r : Fin 5) (hr : r = 1 ∨ r = 2) :
        clU3 (B111 P) *
          (rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P r (g10 P) -
            rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P r (g01 P)) +
          clU3 (A011 P) * rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P r (f01 P) = 0 ∧
        a111_0 P = 0 := by
      have hr4 : r ≠ 4 := by rcases hr with rfl | rfl <;> decide
      let Gr : MvPolynomial (InitialVertex 4) K :=
        (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 1 * lowerB4 (polyFn P) 2 *
          X w0V * X e02V * X w23_3V * X e13V *
          rename (lowerInitSub 0) (g10 P) * rename (lowerInitSub 0) B2' *
          rename (lowerInitSub 0) (A0 P) * rename (lowerInitSub 1) (A0 P) * rename (lowerInitSub 1) (B1 P) *
          rename (lowerInitSub 3) (A011 P) * clU3 (B111 P)
      have hclB3_ne : clU3 (B111 P) ≠ 0 := by
        intro h0; apply hz.B111_ne
        refine eq_zero_of_eval_upperProf_zero hz.cand 3 (B111 P) 1 one_ne_zero fun a _ haA ↦ ?_
        have hev := congrArg (MvPolynomial.eval a) h0
        rw [map_zero, heval_clU3 (B111 P) hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a (haA 2) (haA 4)] at hev
        exact (mul_eq_zero.mp hev).resolve_left (mul_ne_zero (haA 2) (haA 4))
      have hB1_ne : B1 P ≠ 0 := fun h0 ↦ hz.B111_ne (by
        have h1 := hz.B1_eq; rw [h0] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (MvPolynomial.X_ne_zero w23SubB) (MvPolynomial.X_ne_zero (w3Sub 1))))
      have hGr : Gr ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (hB_ne 1)) (hB_ne 2))
            (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e02V))
            (MvPolynomial.X_ne_zero w23_3V)) (MvPolynomial.X_ne_zero e13V))
            (rename_lowerInitSub_ne_zero 0 hg10)) (rename_lowerInitSub_ne_zero 0 hB2'_ne))
            (rename_lowerInitSub_ne_zero 0 hz.hA0ne)) (rename_lowerInitSub_ne_zero 1 hz.hA0ne))
            (rename_lowerInitSub_ne_zero 1 hB1_ne)) (rename_lowerInitSub_ne_zero 3 hz.A011_ne)) hclB3_ne
      have hboth (a : InitialData 4 K) (haG : eval a Gr ≠ 0) :
          (eval (upperProf P a 3) (B111 P) *
            (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a r) (g10 P) -
              eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (g01 P)) +
            eval (upperProf P a 3) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (f01 P) = 0) ∧
          eval (upperProf P a r) (a111_0 P) = 0 := by
        simp only [Gr, map_mul, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at haG
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haA', hB1⟩, hB2⟩, hw0⟩, he02⟩, hw23_3⟩, he13⟩, hL0g10⟩, hL0B2'⟩, hL0A0⟩, hL1A0⟩, hL1B1⟩, hL3A0⟩, hclB3⟩ := haG
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp haA') m (Finset.mem_univ m)
        rw [heval_clU3 (B111 P) hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a (haA 2) (haA 4)] at hclB3
        have hU3B := right_ne_zero_of_mul hclB3
        have hZ2 : lowerZ P id a 2 ≠ 0 := by
          rw [lowerZ_id_eq hMA]; exact div_ne_zero (neg_ne_zero.mpr (by simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hB2))
            (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 2)
        -- Vary `s = e01V`!
        set c0 := a w0V * a e02V * a w23_3V * eval (a ∘ lowerInitSub 0) (g10 P)
        set c1 := eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 2) (A1 P))
        have hc0 : c0 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hw0 he02) hw23_3) hL0g10
        set Hr_a := eval (upperProf P a 3) (B111 P) *
          (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a r) (g10 P) -
            eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (g01 P)) +
          eval (upperProf P a 3) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (f01 P)
        set qs : Polynomial K := Polynomial.X *
          (Polynomial.C (eval (a ∘ lowerInitSub 0) (A0 P)) + Polynomial.C (eval (a ∘ lowerInitSub 0) (A1 P)) * Polynomial.X) *
          (Polynomial.C (eval (a ∘ lowerInitSub 1) (A0 P)) + Polynomial.C (eval (a ∘ lowerInitSub 1) (A1 P)) * Polynomial.X) *
          (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X)
        have hqs : qs ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
          (poly_C_add_C_mul_X_ne_zero hL0A0)) (poly_C_add_C_mul_X_ne_zero hL1A0)) (poly_C_add_C_mul_X_ne_zero hc0)
        have hUr_e01 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w23SubB ∉ Q.vars) (s : K) :
            eval (upperProf P (update a e01V s) r) Q = eval (upperProf P a r) Q := by
          rcases hr with rfl | rfl
          · exact eval_upperProf_update_indep4 hMA (by decide : (1 : Fin 5) ≠ 4) (by decide : e01V.1 4 = true)
              hQ.1 hQ.2.1 hQ.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e01V.1 1 = false) u hw) a s
          · exact eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e01V.1 4 = true)
              hQ.1 hQ.2.1 hQ.2.2.1 (upper_dir_ne_of_notMem (v := w23SubB) (hv_lt := by decide) (by decide) hQ.2.2.2) a s
        have hU3_e01 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) (s : K) :
            eval (upperProf P (update a e01V s) 3) Q = eval (upperProf P a 3) Q := by
          refine eval_upperProf_update_indep hMA 3 e01V Q
            (upper_dir_ne_of_notMem (v := w23SubB) (hv_lt := by decide) (by decide) hQ.2.2)
            (fun m hm hmem ↦ by
              have hm0 : m ≠ 0 := fun h' ↦ hQ.1 (by rw [← show upSlot 3 0 = w3Sub 0 by decide, ← h']; exact hmem)
              have hm1 : m ≠ 1 := fun h' ↦ hQ.2.1 (by rw [← show upSlot 3 1 = w3Sub 1 by decide, ← h']; exact hmem)
              exact (by decide : ∀ k : Fin 5, k ≠ 3 → k ≠ 0 → k ≠ 1 → e01V.1 k = true) m hm hm0 hm1) a s
        have hlin := lin_coeffs_eq_zero_outside
          (c0 * Hr_a)
          (c1 * Hr_a - a w0V * a e02V * eval (a ∘ lowerInitSub 0) B2' *
            eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 3) (B111 P) * eval (upperProf P a r) (a111_0 P))
          qs hqs fun s hs ↦ by
            simp only [qs, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_ne_zero_iff] at hs
            obtain ⟨⟨⟨hs0, hd0s⟩, hd1s⟩, hdc⟩ := hs
            set as := update a e01V s
            have has_A : ∀ m : Fin 5, eval as (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
              by_cases hm0 : m = 0
              · subst hm0; rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                  comp_update_lowerInitSub_eq 0 e01V (w3Sub 0) (by decide) a s, hz.A_eq, map_add, map_mul, eval_X, update_self,
                  eval_update_of_notMem (notMem_vars_evalZeroVar _ _),
                  eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))]
                convert hd0s using 1; ring
              · by_cases hm1 : m = 1
                · subst hm1; rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                    comp_update_lowerInitSub_eq 1 e01V (w3Sub 0) (by decide) a s, hz.A_eq, map_add, map_mul, eval_X, update_self,
                    eval_update_of_notMem (notMem_vars_evalZeroVar _ _),
                    eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))]
                  convert hd1s using 1; ring
                · rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                    comp_update_lower_of_bit_true m ((by decide : ∀ k : Fin 5, k ≠ 0 → k ≠ 1 → e01V.1 k = true) m hm0 hm1)]
                  simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA m
            have has_Z1 : lowerZ P id as 1 ≠ 0 := by
              rw [lowerZ_id_eq hMA]; refine div_ne_zero (neg_ne_zero.mpr ?_)
                (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using has_A 1)
              rw [comp_update_lowerInitSub_eq 1 e01V (w3Sub 0) (by decide) a s, hz.B_eq, map_mul, eval_X, update_self,
                eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))]
              exact mul_ne_zero hs0 hL1B1
            have has_Z2 : lowerZ P id as 2 ≠ 0 := by
              rw [lowerZ_id_eq hMA, comp_update_lower_of_bit_true 2 (by decide : e01V.1 2 = true), ← lowerZ_id_eq hMA]; exact hZ2
            have hL0g10_s : eval (as ∘ lowerInitSub 0) (g10 P) = eval (a ∘ lowerInitSub 0) (g10 P) := by
              rw [comp_update_lowerInitSub_eq 0 e01V (w3Sub 0) (by decide) a s, eval_update_of_notMem hg10_dead.1]
            have hL0B2'_s : eval (as ∘ lowerInitSub 0) B2' = eval (a ∘ lowerInitSub 0) B2' := by
              rw [comp_update_lowerInitSub_eq 0 e01V (w3Sub 0) (by decide) a s, eval_update_of_notMem hB2'_dead.1]
            have hL0A1_s : eval (as ∘ lowerInitSub 0) (evalZeroVar (w3Sub 2) (A1 P)) =
                eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 2) (A1 P)) := by
              rw [comp_update_lowerInitSub_eq 0 e01V (w3Sub 0) (by decide) a s,
                eval_update_of_notMem (notMem_vars_ez_of_notMem _ _ _
                  (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))))]
            have h0 := hStep1_lin r hr as has_A has_Z1 has_Z2
              (by simp [as, hs0])
              (by dsimp only [as]; rw [Function.update_of_ne (by decide : w0V ≠ e01V)]; exact hw0)
              (by dsimp only [as]; rw [Function.update_of_ne (by decide : e02V ≠ e01V)]; exact he02)
              (by dsimp only [as]; rw [Function.update_of_ne (by decide : w23_3V ≠ e01V)]; exact hw23_3)
              (by dsimp only [as]; rw [Function.update_of_ne (by decide : e13V ≠ e01V)]; exact he13)
              (by rwa [hL0B2'_s])
              (by rw [comp_update_lower_of_bit_true 3 (by decide : e01V.1 3 = true)]; exact hL3A0)
              (by simp only [as, update_self, Function.update_of_ne (by decide : w0V ≠ e01V),
                    Function.update_of_ne (by decide : e02V ≠ e01V), Function.update_of_ne (by decide : w23_3V ≠ e01V),
                    hL0g10_s, hL0A1_s]; convert hdc using 1; dsimp only [c0, c1]; ring)
            rw [show B2'4B2 P = B2' from rfl, hL0B2'_s] at h0
            simp only [as, update_self, Function.update_of_ne (by decide : w0V ≠ e01V),
              Function.update_of_ne (by decide : e02V ≠ e01V), Function.update_of_ne (by decide : w23_3V ≠ e01V),
              hL0g10_s, hL0A1_s, comp_update_lower_of_bit_true 3 (by decide : e01V.1 3 = true),
              hU3_e01 (B111 P) hz.B111_dead s, hU3_e01 (A011 P) hz.A011_dead s,
              hUr_e01 (g10 P) ⟨hg10_dead.1, hg10_dead.2.1, hg10_dead.2.2.1, hg10_dead.2.2.2.1⟩ s,
              hUr_e01 (g01 P) ⟨hg01_dead.1, hg01_dead.2.1, hg01_dead.2.2.1, hg01_dead.2.2.2.1⟩ s,
              hUr_e01 (f01 P) ⟨hf01_dead.1, hf01_dead.2.1, hf01_dead.2.2.1, hf01_dead.2.2.2.1⟩ s,
              hUr_e01 (a111_0 P) ⟨ha111_dead.1, ha111_dead.2.1, ha111_dead.2.2.1, ha111_dead.2.2.2.1⟩ s] at h0
            dsimp only [c0, c1, Hr_a]; linear_combination h0
        have hHr0 : Hr_a = 0 := (mul_eq_zero.mp hlin.1).resolve_left hc0
        have ha111_0' := hlin.2; rw [hHr0, mul_zero, zero_sub, neg_eq_zero] at ha111_0'
        exact ⟨hHr0, (mul_eq_zero.mp ha111_0').resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hw0 he02) hL0B2') hL3A0) hU3B)⟩
      refine ⟨eq_zero_of_mul_eq_zero_right hGr (funext_zero_of_eval_zero fun a ↦ ?_),
        eq_zero_of_eval_upperProf_zero hz.cand r (a111_0 P) Gr hGr fun a haG _ ↦ (hboth a haG).2⟩
      by_cases ha : eval a Gr = 0
      · rw [map_mul, ha, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := by
          simp only [Gr, map_mul, map_prod, mul_ne_zero_iff] at ha
          exact fun m ↦ (Finset.prod_ne_zero_iff.mp ha.1.1.1.1.1.1.1.1.1.1.1.1.1) m (Finset.mem_univ m)
        simp only [clU3, map_add, map_sub, map_mul, eval_rename,
          heval_clU3 (B111 P) hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a (haA 2) (haA 4),
          heval_clU3 (A011 P) hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 a (haA 2) (haA 4),
          eval_clearedUpperEval4 hr4 hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a (haA 4),
          eval_clearedUpperEval4 hr4 hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a (haA 4),
          eval_clearedUpperEval4 hr4 hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a (haA 4)]
        linear_combination eval a (lowerA4 (polyFn P) 2) * (eval a (lowerA4 (polyFn P) 4)) ^ 2 * (hboth a ha).1
    refine ⟨fun r hr a haA2 haA4 ↦ ?_, (hHr_open 1 (Or.inl rfl)).2⟩
    have hr4 : r ≠ 4 := by rcases hr with rfl | rfl <;> decide
    have hev := congrArg (MvPolynomial.eval a) (hHr_open r hr).1
    simp only [clU3, map_zero, map_add, map_sub, map_mul, eval_rename,
      heval_clU3 (B111 P) hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a haA2 haA4,
      heval_clU3 (A011 P) hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 a haA2 haA4,
      eval_clearedUpperEval4 hr4 hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 hr4 hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 hr4 hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4] at hev
    have hfac : eval a (lowerA4 (polyFn P) 2) * (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
        (eval (upperProf P a 3) (B111 P) *
          (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a r) (g10 P) -
            eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (g01 P)) +
          eval (upperProf P a 3) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (f01 P)) = 0 := by
      linear_combination hev
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haA2 (pow_ne_zero 2 haA4))
  obtain ⟨hHr, ha111_0⟩ := hHr_and_a111
  -- Prove `f01 P ≠ 0` (evaluate `H_2 = 0` at `e23V = 0`!):
  have hf01_ne : f01 P ≠ 0 := by
    intro hf01_0
    have hE0 : rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 2 (g10 P) -
        rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 2 (g01 P) = 0 := by
      let G0 := lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 4 * clU3 (B111 P)
      have hclB3_ne : clU3 (B111 P) ≠ 0 := by
        intro h0; apply hz.B111_ne
        refine eq_zero_of_eval_upperProf_zero hz.cand 3 (B111 P) 1 one_ne_zero fun a _ haA ↦ ?_
        have hev := congrArg (MvPolynomial.eval a) h0
        rw [map_zero, heval_clU3 (B111 P) hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 a (haA 2) (haA 4)] at hev
        exact (mul_eq_zero.mp hev).resolve_left (mul_ne_zero (haA 2) (haA 4))
      have hG0 : G0 ≠ 0 := mul_ne_zero (mul_ne_zero (hA_ne 2) (hA_ne 4)) hclB3_ne
      refine eq_zero_of_mul_eq_zero_right hG0 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G0 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G0, map_mul, mul_ne_zero_iff] at hb
        obtain ⟨⟨hbA2, hbA4⟩, hcl3⟩ := hb
        rw [heval_clU3 (B111 P) hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b hbA2 hbA4] at hcl3
        have h0 := hHr 2 (Or.inr rfl) b hbA2 hbA4
        rw [hf01_0, map_zero, mul_zero, add_zero] at h0
        have h1 := (mul_eq_zero.mp h0).resolve_left (right_ne_zero_of_mul hcl3)
        simp only [map_sub, map_mul, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4]
        linear_combination eval b (lowerA4 (polyFn P) 4) * h1
    have hez := congrArg (evalZeroVar e23V) hE0
    have hL3B0 : evalZeroVar e23V (rename (lowerInitSub 3) (B111 P)) = 0 := by
      apply funext_zero_of_eval_zero; intro a
      rw [eval_evalZeroVar, eval_rename, comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) a 0,
        hB111_eq, map_mul, eval_X, update_self, zero_mul]
    have hL3A0 : evalZeroVar e23V (rename (lowerInitSub 3) (A011 P)) = X w13_3V * rename (lowerInitSub 3) (g10 P) := by
      apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro a
      rw [map_sub, eval_evalZeroVar, eval_rename, comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) a 0,
        hA011_eq, map_add, map_mul, map_mul, eval_X, eval_X, update_self, zero_mul, add_zero,
        Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
        show (a ∘ lowerInitSub 3) w13SubB = a w13_3V from congrArg a (by decide),
        eval_update_of_notMem hg10_dead.2.2.1, map_mul, eval_X, eval_rename, sub_self]
    simp only [map_zero, map_sub, map_mul, hL3B0, hL3A0, zero_mul, sub_zero] at hez
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w13_3V) (rename_lowerInitSub_ne_zero 3 hg10))
      (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10
        hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (by decide : e23V.1 4 = true)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw)) hez
  exact ⟨hHr, ha111_0, hf01_ne⟩

private theorem subcase_4B2_step2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) (hf01_ne : f01 P ≠ 0)
    (hHr : ∀ r : Fin 5, r = 1 ∨ r = 2 → ∀ a : InitialData 4 K,
      eval a (lowerA4 (polyFn P) 2) ≠ 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (upperProf P a 3) (B111 P) *
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a r) (g10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (g01 P)) +
        eval (upperProf P a 3) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (f01 P) = 0) :
    (∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (a ∘ lowerInitSub 3) (B2'4B2 P) * eval (upperProf P a 2) (f01 P) *
        (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
          a e23V * eval (a ∘ lowerInitSub 2) (B2'4B2 P) * eval (upperProf P a 3) (g01 P)) =
      (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 2) (g10 P) -
        a e23V * eval (a ∘ lowerInitSub 3) (B2'4B2 P) * eval (upperProf P a 2) (g01 P)) *
        (eval (a ∘ lowerInitSub 2) (B2'4B2 P) * eval (upperProf P a 3) (f01 P))) ∧
    evalZeroVar u3SubB (g10 P) = 0 ∧ evalZeroVar w03SubB (g10 P) = 0 ∧
    evalZeroVar u3SubB (f01 P) = 0 ∧ evalZeroVar w03SubB (f01 P) = 0 ∧
    evalZeroVar u3SubB (g01 P) = 0 ∧ evalZeroVar w03SubB (g01 P) = 0 := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg11_deg : ∀ v, (g11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.A011_deg _) _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A111_deg _) _
  have hA1_deg : ∀ v, (A1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) _
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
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
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  have hg11_dead : w3Sub 0 ∉ (g11 P).vars ∧ w3Sub 1 ∉ (g11 P).vars ∧ w3Sub 2 ∉ (g11 P).vars ∧ w23SubB ∉ (g11 P).vars ∧ w13SubB ∉ (g11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB))⟩
  have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧ w23SubB ∉ (a111_0 P).vars ∧ w13SubB ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  set B2' := B2'4B2 P
  have hB111_eq : B111 P = X (w3Sub 2) * B2' := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hf10] at h1
    dsimp only [B2', B2'4B2, B2'4B2]; linear_combination h1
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
  have hA011_eq : A011 P = X w13SubB * g10 P + X (w3Sub 2) * (g01 P + X w13SubB * g11 P) := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero] at h1
    linear_combination h1
  -- **Step 2: Expand `H_2 = 0` in `s = e02V = L₂.y₀ = U₃.w₁₃` → `(4B2-2)`, `(4B2-3)`, and `u₃, w₀₃ ∣ g₁₀, f₀₁, g₀₁`!**
  have h4B2_23 :
      (∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
        eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (f01 P) *
          (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
            eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a 3) (g01 P)) =
        (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 2) (g10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (g01 P)) *
          (eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a 3) (f01 P))) ∧
      (∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
        eval (a ∘ lowerInitSub 2) (A1 P) * (-eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (f01 P)) *
          eval (upperProf P a 3) (g10 P) +
        a w0V * a e12V * eval (a ∘ lowerInitSub 2) (B111 P) *
          ((eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 2) (g10 P) -
              eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (g01 P)) * eval (upperProf P a 3) (f11 P) -
            (-eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (f01 P)) * eval (upperProf P a 3) (g11 P)) = 0) := by
    have hpt (a : InitialData 4 K) (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0)
        (hA0_2 : eval (a ∘ lowerInitSub 2) (A0 P) ≠ 0) :
        let Kd := eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 2) (g10 P) -
          eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (g01 P)
        let Kn := -eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (f01 P)
        (-eval (a ∘ lowerInitSub 2) (B1 P) * eval (upperProf P a 3) (f01 P) * Kd -
          (eval (a ∘ lowerInitSub 2) (A0 P) * eval (upperProf P a 3) (g10 P) -
            eval (a ∘ lowerInitSub 2) (B1 P) * eval (upperProf P a 3) (g01 P)) * Kn = 0) ∧
        (-eval (a ∘ lowerInitSub 2) (B1 P) * eval (upperProf P a 3) (f11 P) * Kd -
          (eval (a ∘ lowerInitSub 2) (A1 P) * eval (upperProf P a 3) (g10 P) -
            eval (a ∘ lowerInitSub 2) (B1 P) * eval (upperProf P a 3) (g11 P)) * Kn = 0) := by
      intro Kd Kn
      set a02 := eval (a ∘ lowerInitSub 2) (A0 P)
      set a12 := eval (a ∘ lowerInitSub 2) (A1 P)
      set b12 := eval (a ∘ lowerInitSub 2) (B1 P)
      let qs : Polynomial K := Polynomial.X * (Polynomial.C a02 + Polynomial.C a12 * Polynomial.X)
      have hqs : qs ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (poly_C_add_C_mul_X_ne_zero hA0_2)
      refine lin_coeffs_eq_zero_outside
        (-b12 * eval (upperProf P a 3) (f01 P) * Kd -
          (a02 * eval (upperProf P a 3) (g10 P) - b12 * eval (upperProf P a 3) (g01 P)) * Kn)
        (-b12 * eval (upperProf P a 3) (f11 P) * Kd -
          (a12 * eval (upperProf P a 3) (g10 P) - b12 * eval (upperProf P a 3) (g11 P)) * Kn)
        qs hqs fun s hs ↦ by
          simp only [qs, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, mul_ne_zero_iff] at hs
          obtain ⟨hs0, hd2⟩ := hs
          set as := update a e02V s
          have has_A4 : eval as (lowerA4 (polyFn P) 4) ≠ 0 := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e02V.1 4 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA4
          have has_A2_val : eval as (lowerA4 (polyFn P) 2) = a02 + a12 * s := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename,
              comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) (by decide) a s, hz.A_eq, map_add, map_mul, eval_X, update_self,
              eval_update_of_notMem (notMem_vars_evalZeroVar _ _),
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0)))]
            dsimp only [a02, a12]; ring
          have has_A2 : eval as (lowerA4 (polyFn P) 2) ≠ 0 := by rw [has_A2_val]; exact hd2
          have has_B2_val : eval as (lowerB4 (polyFn P) 2) = s * b12 := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename,
              comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) (by decide) a s, hz.B_eq, map_mul, eval_X, update_self,
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0)))]
          set z2s := -(s * b12) / (a02 + a12 * s)
          have hinv : (a02 + a12 * s) * z2s = -(s * b12) := mul_div_cancel₀ _ hd2
          have hU3_y2 : upperProf P as 3 (w3Sub 2) = z2s := by
            rw [← show upSlot 3 2 = w3Sub 2 by decide, upperProf_upSlot P as (by decide)]
            unfold lowerZ; simp only [Function.comp_id, has_A2_val, has_B2_val]; rfl
          have hU3_w13 : upperProf P as 3 w13SubB = s := by
            rw [upperProf_eq_of_lt_eq P as 3 w13SubB e02V (by decide) (by decide)]; dsimp only [as]; rw [update_self]
          have hU3B : eval (upperProf P as 3) (B111 P) =
              z2s * (eval (upperProf P a 3) (f01 P) + s * eval (upperProf P a 3) (f11 P)) := by
            rw [hB111_eq]; simp only [B2', B2'4B2, map_add, map_mul, eval_X, hU3_y2, hU3_w13]
            dsimp only [as]
            rw [eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e02V.1 4 = true)
                  hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf01_dead.2.2.2.2) a s,
                eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e02V.1 4 = true)
                  hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf11_dead.2.2.2.2) a s]
          have hU3A : eval (upperProf P as 3) (A011 P) =
              s * eval (upperProf P a 3) (g10 P) + z2s * (eval (upperProf P a 3) (g01 P) + s * eval (upperProf P a 3) (g11 P)) := by
            rw [hA011_eq]; simp only [map_add, map_mul, eval_X, hU3_y2, hU3_w13]
            dsimp only [as]
            rw [eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e02V.1 4 = true)
                  hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg10_dead.2.2.2.2) a s,
                eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e02V.1 4 = true)
                  hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg01_dead.2.2.2.2) a s,
                eval_upperProf_update_indep4 hMA (by decide : (3 : Fin 5) ≠ 4) (by decide : e02V.1 4 = true)
                  hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg11_dead.2.2.2.2) a s]
          have h0 := hHr 2 (Or.inr rfl) as has_A2 has_A4
          rw [hU3B, hU3A] at h0
          dsimp only [as] at h0
          rw [comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true),
            eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e02V.1 4 = true)
              hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e02V.1 2 = false) u hw) a s,
            eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e02V.1 4 = true)
              hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e02V.1 2 = false) u hw) a s,
            eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e02V.1 4 = true)
              hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e02V.1 2 = false) u hw) a s] at h0
          have hfac : s *
              ((-b12 * eval (upperProf P a 3) (f01 P) * Kd -
                (a02 * eval (upperProf P a 3) (g10 P) - b12 * eval (upperProf P a 3) (g01 P)) * Kn) +
               (-b12 * eval (upperProf P a 3) (f11 P) * Kd -
                (a12 * eval (upperProf P a 3) (g10 P) - b12 * eval (upperProf P a 3) (g11 P)) * Kn) * s) = 0 := by
            dsimp only [Kd, Kn]
            linear_combination (a02 + a12 * s) * h0 -
              ((eval (upperProf P a 3) (f01 P) + s * eval (upperProf P a 3) (f11 P)) * Kd -
                (eval (upperProf P a 3) (g01 P) + s * eval (upperProf P a 3) (g11 P)) * Kn) * hinv
          exact (mul_eq_zero.mp hfac).resolve_left hs0
    -- Clear `lowerA4 4` in both `(4B2-2)` and `(4B2-3)`!
    let Kd_p : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 2 (g10 P) -
        rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 2 (g01 P)
    let Kn_p : MvPolynomial (InitialVertex 4) K :=
      -rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 2 (f01 P)
    let G23 := lowerA4 (polyFn P) 4 * rename (lowerInitSub 2) (A0 P) * X w0V * X e12V
    have hG23 : G23 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 4) (rename_lowerInitSub_ne_zero 2 hz.hA0ne))
      (MvPolynomial.X_ne_zero w0V)) (MvPolynomial.X_ne_zero e12V)
    have hE22 :
        rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 2 (f01 P) *
          (rename (lowerInitSub 2) (A011 P) * clearedUpperEval4 P 3 (g10 P) -
            rename (lowerInitSub 2) (B111 P) * clearedUpperEval4 P 3 (g01 P)) -
        Kd_p * (rename (lowerInitSub 2) (B111 P) * clearedUpperEval4 P 3 (f01 P)) = 0 := by
      refine eq_zero_of_mul_eq_zero_right hG23 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G23 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G23, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨hbA4, hbA0⟩, hbw0⟩, hbe12⟩ := hb
        have h1 := (hpt b hbA4 hbA0).1
        rw [hz.A0_eq, hz.B1_eq] at h1
        simp only [map_mul, eval_X,
          show (b ∘ lowerInitSub 2) w23SubB = b w0V from congrArg b (by decide),
          show (b ∘ lowerInitSub 2) (w3Sub 1) = b e12V from congrArg b (by decide)] at h1
        have hfac : b w0V * b e12V *
            (eval (b ∘ lowerInitSub 3) (B111 P) * eval (upperProf P b 2) (f01 P) *
              (eval (b ∘ lowerInitSub 2) (A011 P) * eval (upperProf P b 3) (g10 P) -
                eval (b ∘ lowerInitSub 2) (B111 P) * eval (upperProf P b 3) (g01 P)) -
             (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P) -
               eval (b ∘ lowerInitSub 3) (B111 P) * eval (upperProf P b 2) (g01 P)) *
              (eval (b ∘ lowerInitSub 2) (B111 P) * eval (upperProf P b 3) (f01 P))) = 0 := by
          linear_combination h1
        have h2 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hbw0 hbe12)
        simp only [Kd_p, map_sub, map_mul, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h2
    have hE23 :
        rename (lowerInitSub 2) (A1 P) * Kn_p * clearedUpperEval4 P 3 (g10 P) +
        X w0V * X e12V * rename (lowerInitSub 2) (B111 P) *
          (Kd_p * clearedUpperEval4 P 3 (f11 P) - Kn_p * clearedUpperEval4 P 3 (g11 P)) = 0 := by
      refine eq_zero_of_mul_eq_zero_right hG23 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G23 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G23, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨hbA4, hbA0⟩, _⟩, _⟩ := hb
        have h1 := (hpt b hbA4 hbA0).2
        rw [hz.B1_eq] at h1
        simp only [map_mul, eval_X,
          show (b ∘ lowerInitSub 2) w23SubB = b w0V from congrArg b (by decide),
          show (b ∘ lowerInitSub 2) (w3Sub 1) = b e12V from congrArg b (by decide)] at h1
        simp only [Kd_p, Kn_p, map_add, map_sub, map_mul, map_neg, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg11_deg hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 b hbA4]
        linear_combination -(eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
    refine ⟨fun a haA4 ↦ ?_, fun a haA4 ↦ ?_⟩
    · have hev := congrArg (MvPolynomial.eval a) hE22
      simp only [Kd_p, map_zero, map_sub, map_mul, eval_rename,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4] at hev
      have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
          (eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (f01 P) *
            (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
              eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a 3) (g01 P)) -
           (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 2) (g10 P) -
             eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (g01 P)) *
            (eval (a ∘ lowerInitSub 2) (B111 P) * eval (upperProf P a 3) (f01 P))) = 0 := by linear_combination hev
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4))
    · have hev := congrArg (MvPolynomial.eval a) hE23
      simp only [Kd_p, Kn_p, map_zero, map_add, map_sub, map_mul, map_neg, eval_X, eval_rename,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 a haA4,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg11_deg hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 a haA4] at hev
      have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
          (eval (a ∘ lowerInitSub 2) (A1 P) * (-eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (f01 P)) *
            eval (upperProf P a 3) (g10 P) +
           a w0V * a e12V * eval (a ∘ lowerInitSub 2) (B111 P) *
            ((eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 2) (g10 P) -
                eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (g01 P)) * eval (upperProf P a 3) (f11 P) -
              (-eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a 2) (f01 P)) * eval (upperProf P a 3) (g11 P))) = 0 := by
        linear_combination hev
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4)
  obtain ⟨h4B2_2, h4B2_3⟩ := h4B2_23
  -- Divisibility `u₃, w₀₃ ∣ g₁₀, f₀₁, g₀₁`:
  have hg10_u3 : evalZeroVar u3SubB (g10 P) = 0 := by
    let G := X e12V * rename (lowerInitSub 2) (A101 P) * rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 2 (f01 P)
    have hG : evalZeroVar w0V G ≠ 0 := by
      simp only [G, map_mul, evalZeroVar_X_of_ne (by decide : e12V ≠ w0V),
        evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 2 w23SubB = w0V) hz.A101_dead.2.2,
        evalZeroVar_rename_lower_of_bit_true (by decide : w0V.1 3 = true)]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero e12V)
        (rename_lowerInitSub_ne_zero 2 hz.A101_ne)) (rename_lowerInitSub_ne_zero 3 hz.B111_ne))
        (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_ne
          hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (by decide : w0V.1 4 = true)
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w0V.1 2 = false) u hw))
    refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (3 : Fin 5) ≠ 4)
      hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (by decide : w0V.1 4 = true)
      u3SubB (by decide) (by decide) G hG fun a haw haG haA4 ↦ ?_
    simp only [G, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨he12, hA101⟩, hL3B⟩, hcl2⟩ := haG
    rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4] at hcl2
    have h0 := h4B2_3 a haA4
    rw [hz.A1_eq] at h0
    simp only [map_add, map_mul, eval_X,
      show (a ∘ lowerInitSub 2) w23SubB = a w0V from congrArg a (by decide),
      show (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V from congrArg a (by decide), haw, zero_mul, add_zero, zero_add] at h0
    have hfac : -(a e12V * eval (a ∘ lowerInitSub 2) (A101 P) * eval (a ∘ lowerInitSub 3) (B111 P) *
        eval (upperProf P a 2) (f01 P)) * eval (upperProf P a 3) (g10 P) = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero he12 hA101) hL3B)
      (right_ne_zero_of_mul hcl2)))
  have hg10_w03 : evalZeroVar w03SubB (g10 P) = 0 := by
    let G := X w0V * rename (lowerInitSub 2) (A110 P) * rename (lowerInitSub 3) (B111 P) * clearedUpperEval4 P 2 (f01 P)
    have hG : evalZeroVar e12V G ≠ 0 := by
      simp only [G, map_mul, evalZeroVar_X_of_ne (by decide : w0V ≠ e12V),
        evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 2 (w3Sub 1) = e12V) hz.A110_dead.2.1,
        evalZeroVar_rename_lower_of_bit_true (by decide : e12V.1 3 = true)]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w0V)
        (rename_lowerInitSub_ne_zero 2 hz.A110_ne)) (rename_lowerInitSub_ne_zero 3 hz.B111_ne))
        (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_ne
          hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (by decide : e12V.1 4 = true)
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e12V.1 2 = false) u hw))
    refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (3 : Fin 5) ≠ 4)
      hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (by decide : e12V.1 4 = true)
      w03SubB (by decide) (by decide) G hG fun a hae haG haA4 ↦ ?_
    simp only [G, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨hw0, hA110⟩, hL3B⟩, hcl2⟩ := haG
    rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4] at hcl2
    have h0 := h4B2_3 a haA4
    rw [hz.A1_eq] at h0
    simp only [map_add, map_mul, eval_X,
      show (a ∘ lowerInitSub 2) w23SubB = a w0V from congrArg a (by decide),
      show (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V from congrArg a (by decide), hae, zero_mul, mul_zero, add_zero] at h0
    have hfac : -(a w0V * eval (a ∘ lowerInitSub 2) (A110 P) * eval (a ∘ lowerInitSub 3) (B111 P) *
        eval (upperProf P a 2) (f01 P)) * eval (upperProf P a 3) (g10 P) = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hw0 hA110) hL3B)
      (right_ne_zero_of_mul hcl2)))
  -- Cancel `e23V` from `(4B2-2)` → `(4B2-2')`, then `u₃, w₀₃ ∣ f₀₁, g₀₁`:
  have h4B2_2' : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (a ∘ lowerInitSub 3) B2' * eval (upperProf P a 2) (f01 P) *
        (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
          a e23V * eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 3) (g01 P)) =
      (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 2) (g10 P) -
        a e23V * eval (a ∘ lowerInitSub 3) B2' * eval (upperProf P a 2) (g01 P)) *
        (eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 3) (f01 P)) := by
    have hE2' :
        rename (lowerInitSub 3) B2' * clearedUpperEval4 P 2 (f01 P) *
          (rename (lowerInitSub 2) (A011 P) * clearedUpperEval4 P 3 (g10 P) -
            X e23V * rename (lowerInitSub 2) B2' * clearedUpperEval4 P 3 (g01 P)) -
        (rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 2 (g10 P) -
          X e23V * rename (lowerInitSub 3) B2' * clearedUpperEval4 P 2 (g01 P)) *
          (rename (lowerInitSub 2) B2' * clearedUpperEval4 P 3 (f01 P)) = 0 := by
      let Ge := lowerA4 (polyFn P) 4 * X e23V
      have hGe : Ge ≠ 0 := mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero e23V)
      refine eq_zero_of_mul_eq_zero_right hGe (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b Ge = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [Ge, map_mul, eval_X, mul_ne_zero_iff] at hb
        obtain ⟨hbA4, hbe⟩ := hb
        have h0 := h4B2_2 b hbA4
        rw [hB111_eq] at h0
        simp only [map_mul, eval_X,
          show (b ∘ lowerInitSub 2) (w3Sub 2) = b e23V from congrArg b (by decide),
          show (b ∘ lowerInitSub 3) (w3Sub 2) = b e23V from congrArg b (by decide)] at h0
        have hfac : b e23V *
            (eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 2) (f01 P) *
              (eval (b ∘ lowerInitSub 2) (A011 P) * eval (upperProf P b 3) (g10 P) -
                b e23V * eval (b ∘ lowerInitSub 2) B2' * eval (upperProf P b 3) (g01 P)) -
             (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P) -
               b e23V * eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 2) (g01 P)) *
              (eval (b ∘ lowerInitSub 2) B2' * eval (upperProf P b 3) (f01 P))) = 0 := by linear_combination h0
        have h1 := (mul_eq_zero.mp hfac).resolve_left hbe
        simp only [map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
    intro a haA4
    have hev := congrArg (MvPolynomial.eval a) hE2'
    simp only [map_zero, map_sub, map_mul, eval_X, eval_rename,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4] at hev
    have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
        (eval (a ∘ lowerInitSub 3) B2' * eval (upperProf P a 2) (f01 P) *
          (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
            a e23V * eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 3) (g01 P)) -
         (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 2) (g10 P) -
           a e23V * eval (a ∘ lowerInitSub 3) B2' * eval (upperProf P a 2) (g01 P)) *
          (eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 3) (f01 P))) = 0 := by linear_combination hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4))
  -- Evaluate `(4B2-2')` at `e23V = 0` → `B2'(L₃) g10(L₂) f01(U₂) g10(U₃) = B2'(L₂) g10(L₃) g10(U₂) f01(U₃)`!
  have h4B2_e23_0 : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (a ∘ lowerInitSub 3) B2' * eval (a ∘ lowerInitSub 2) (g10 P) *
        eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g10 P) =
      eval (a ∘ lowerInitSub 2) B2' * eval (a ∘ lowerInitSub 3) (g10 P) *
        eval (upperProf P a 2) (g10 P) * eval (upperProf P a 3) (f01 P) := by
    have hE0 :
        rename (lowerInitSub 3) B2' * rename (lowerInitSub 2) (g10 P) *
          clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g10 P) -
        rename (lowerInitSub 2) B2' * rename (lowerInitSub 3) (g10 P) *
          clearedUpperEval4 P 2 (g10 P) * clearedUpperEval4 P 3 (f01 P) = 0 := by
      let Gw := lowerA4 (polyFn P) 4 * X w13_3V
      have hGw : Gw ≠ 0 := mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero w13_3V)
      refine eq_zero_of_mul_eq_zero_right hGw (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b Gw = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [Gw, map_mul, eval_X, mul_ne_zero_iff] at hb
        obtain ⟨hbA4, hbw13⟩ := hb
        set a0 := update b e23V 0
        have ha0_A4 : eval a0 (lowerA4 (polyFn P) 4) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e23V.1 4 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA4
        have h0 := h4B2_2' a0 ha0_A4
        have hL2A : eval (a0 ∘ lowerInitSub 2) (A011 P) = b w13_3V * eval (b ∘ lowerInitSub 2) (g10 P) := by
          rw [comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide) b 0, hA011_eq,
            map_add, map_mul, map_mul, eval_X, eval_X, update_self, zero_mul, add_zero,
            Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
            show (b ∘ lowerInitSub 2) w13SubB = b w13_3V from congrArg b (by decide),
            eval_update_of_notMem hg10_dead.2.2.1]
        have hL3A : eval (a0 ∘ lowerInitSub 3) (A011 P) = b w13_3V * eval (b ∘ lowerInitSub 3) (g10 P) := by
          rw [comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) b 0, hA011_eq,
            map_add, map_mul, map_mul, eval_X, eval_X, update_self, zero_mul, add_zero,
            Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
            show (b ∘ lowerInitSub 3) w13SubB = b w13_3V from congrArg b (by decide),
            eval_update_of_notMem hg10_dead.2.2.1]
        rw [hL2A, hL3A] at h0
        dsimp only [a0] at h0
        rw [update_self,
          comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide) b 0, eval_update_of_notMem hB2'_dead.2.2.1,
          comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) b 0, eval_update_of_notMem hB2'_dead.2.2.1,
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw) b 0,
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw) b 0,
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw) b 0,
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw) b 0] at h0
        have hfac : b w13_3V *
            (eval (b ∘ lowerInitSub 3) B2' * eval (b ∘ lowerInitSub 2) (g10 P) *
              eval (upperProf P b 2) (f01 P) * eval (upperProf P b 3) (g10 P) -
             eval (b ∘ lowerInitSub 2) B2' * eval (b ∘ lowerInitSub 3) (g10 P) *
              eval (upperProf P b 2) (g10 P) * eval (upperProf P b 3) (f01 P)) = 0 := by linear_combination h0
        have h1 := (mul_eq_zero.mp hfac).resolve_left hbw13
        simp only [map_sub, map_mul, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
    intro a haA4
    have hev := congrArg (MvPolynomial.eval a) hE0
    simp only [map_zero, map_sub, map_mul, eval_rename,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4] at hev
    have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
        (eval (a ∘ lowerInitSub 3) B2' * eval (a ∘ lowerInitSub 2) (g10 P) *
          eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g10 P) -
         eval (a ∘ lowerInitSub 2) B2' * eval (a ∘ lowerInitSub 3) (g10 P) *
          eval (upperProf P a 2) (g10 P) * eval (upperProf P a 3) (f01 P)) = 0 := by linear_combination hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4))
  -- Deduce `u₃, w₀₃ ∣ f₀₁, g₀₁`:
  have hdiv_fg : evalZeroVar u3SubB (f01 P) = 0 ∧ evalZeroVar w03SubB (f01 P) = 0 ∧
      evalZeroVar u3SubB (g01 P) = 0 ∧ evalZeroVar w03SubB (g01 P) = 0 := by
    have hstep (v : NonTop4) (w : InitialVertex 4) (hv_lt : Cube.weight (Fin.insertNth 3 true v.1) < 4)
        (hw_eq : (⟨Fin.insertNth 3 true v.1, hv_lt⟩ : InitialVertex 4) = w)
        (hw2 : w.1 2 = false) (hw3 : w.1 3 = true) (hw4 : w.1 4 = true)
        (hw_ne_e23 : w ≠ e23V)
        (hu2 : ∃ u : NonTop4, lowerInitSub 2 u = w ∧ u ∉ B2'.vars)
        (hg10_v : evalZeroVar v (g10 P) = 0) :
        evalZeroVar v (f01 P) = 0 ∧ evalZeroVar v (g01 P) = 0 := by
      obtain ⟨u, hu_eq, hu_dead⟩ := hu2
      have hf01_v : evalZeroVar v (f01 P) = 0 := by
        let Gf := rename (lowerInitSub 2) B2' * rename (lowerInitSub 3) (g10 P) * clearedUpperEval4 P 2 (g10 P)
        have hGf : evalZeroVar w Gf ≠ 0 := by
          simp only [Gf, map_mul, evalZeroVar_rename_lower_of_notMem hu_eq hu_dead,
            evalZeroVar_rename_lower_of_bit_true hw3]
          exact mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 2 hB2'_ne) (rename_lowerInitSub_ne_zero 3 hg10))
            (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10
              hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 hw4 (fun x _ hx ↦ upper_dir_ne_of_bit_false hw2 x hx))
        refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (3 : Fin 5) ≠ 4)
          hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 hw4 v hv_lt hw_eq Gf hGf fun a haw haG haA4 ↦ ?_
        simp only [Gf, map_mul, eval_rename, mul_ne_zero_iff] at haG
        obtain ⟨⟨hL2B', hL3g⟩, hcl2⟩ := haG
        rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4] at hcl2
        have h0 := h4B2_e23_0 a haA4
        have hv0 : upperProf P a 3 v = 0 := by rw [upperProf_eq_of_lt_eq P a 3 v w hv_lt hw_eq]; exact haw
        have hg0 : eval (upperProf P a 3) (g10 P) = 0 := by
          rw [eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg10_deg v) hg10_v, map_mul, eval_X, hv0, zero_mul]
        rw [hg0, mul_zero] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero (mul_ne_zero hL2B' hL3g) (right_ne_zero_of_mul hcl2))
      have hg01_v : evalZeroVar v (g01 P) = 0 := by
        let Gg := X e23V * rename (lowerInitSub 3) B2' * rename (lowerInitSub 2) B2' * clearedUpperEval4 P 2 (f01 P)
        have hGg : evalZeroVar w Gg ≠ 0 := by
          simp only [Gg, map_mul, evalZeroVar_X_of_ne hw_ne_e23.symm,
            evalZeroVar_rename_lower_of_bit_true hw3, evalZeroVar_rename_lower_of_notMem hu_eq hu_dead]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero e23V)
            (rename_lowerInitSub_ne_zero 3 hB2'_ne)) (rename_lowerInitSub_ne_zero 2 hB2'_ne))
            (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_ne
              hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 hw4 (fun x _ hx ↦ upper_dir_ne_of_bit_false hw2 x hx))
        refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (3 : Fin 5) ≠ 4)
          hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 hw4 v hv_lt hw_eq Gg hGg fun a haw haG haA4 ↦ ?_
        simp only [Gg, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at haG
        obtain ⟨⟨⟨he23, hL3B'⟩, hL2B'⟩, hcl2⟩ := haG
        rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4] at hcl2
        have h0 := h4B2_2' a haA4
        have hv0 : upperProf P a 3 v = 0 := by rw [upperProf_eq_of_lt_eq P a 3 v w hv_lt hw_eq]; exact haw
        have hg0 : eval (upperProf P a 3) (g10 P) = 0 := by
          rw [eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg10_deg v) hg10_v, map_mul, eval_X, hv0, zero_mul]
        have hf0 : eval (upperProf P a 3) (f01 P) = 0 := by
          rw [eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf01_deg v) hf01_v, map_mul, eval_X, hv0, zero_mul]
        rw [hg0, hf0, mul_zero, zero_sub, mul_zero] at h0
        have hfac : -(a e23V * eval (a ∘ lowerInitSub 3) B2' * eval (a ∘ lowerInitSub 2) B2' *
            eval (upperProf P a 2) (f01 P)) * eval (upperProf P a 3) (g01 P) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero he23 hL3B') hL2B')
          (right_ne_zero_of_mul hcl2)))
      exact ⟨hf01_v, hg01_v⟩
    have hu := hstep u3SubB w0V (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨w23SubB, by decide, hB2'_dead.2.2.2⟩ hg10_u3
    have hw := hstep w03SubB e12V (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      ⟨w3Sub 1, by decide, hB2'_dead.2.1⟩ hg10_w03
    exact ⟨hu.1, hw.1, hu.2, hw.2⟩
  obtain ⟨hf01_u3, hf01_w03, hg01_u3, hg01_w03⟩ := hdiv_fg
  exact ⟨h4B2_2', hg10_u3, hg10_w03, hf01_u3, hf01_w03, hg01_u3, hg01_w03⟩

private theorem subcase_4B2_step3a [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) (hf01_ne : f01 P ≠ 0)
    (hg10_w03 : evalZeroVar w03SubB (g10 P) = 0) (hg01_w03 : evalZeroVar w03SubB (g01 P) = 0)
    (hf01_w03 : evalZeroVar w03SubB (f01 P) = 0) :
    (X e23V * rename (lowerInitSub 2) (B2'4B2 P) * rename (lowerInitSub 0) (A110 P) *
        clearedUpperEval4 P 0 (B2'4B2 P) * clearedUpperEval34 P 2 (A011 P) =
      rename (lowerInitSub 2) (A011 P) * X e03V * rename (lowerInitSub 0) (B2'4B2 P) *
        clearedUpperEval34 P 0 (A110 P) * clearedUpperEval4 P 2 (B2'4B2 P)) ∧
    evalZeroVar (w3Sub 2) (A110 P) = 0 := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg11_deg : ∀ v, (g11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.A011_deg _) _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A111_deg _) _
  have hA1_deg : ∀ v, (A1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) _
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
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
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  have hg11_dead : w3Sub 0 ∉ (g11 P).vars ∧ w3Sub 1 ∉ (g11 P).vars ∧ w3Sub 2 ∉ (g11 P).vars ∧ w23SubB ∉ (g11 P).vars ∧ w13SubB ∉ (g11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB))⟩
  have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧ w23SubB ∉ (a111_0 P).vars ∧ w13SubB ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  set B2' := B2'4B2 P
  have hB111_eq : B111 P = X (w3Sub 2) * B2' := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hf10] at h1
    dsimp only [B2', B2'4B2, B2'4B2]; linear_combination h1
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
  have hA011_eq : A011 P = X w13SubB * g10 P + X (w3Sub 2) * (g01 P + X w13SubB * g11 P) := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero] at h1
    linear_combination h1
  -- **Step 3: Prove `y₂ ∣ A₁,₁₀` (`evalZeroVar (w3Sub 2) (A110 P) = 0`) and `g01 P = 0`!**
  -- First cancel `-lowerB4 3` from `AZ2_cleared` → **(4B2-4)**!
  have h4B2_4 :
      X e23V * rename (lowerInitSub 2) B2' * rename (lowerInitSub 0) (A110 P) *
        clearedUpperEval4 P 0 B2' * clearedUpperEval34 P 2 (A011 P) =
      rename (lowerInitSub 2) (A011 P) * X e03V * rename (lowerInitSub 0) B2' *
        clearedUpperEval34 P 0 (A110 P) * clearedUpperEval4 P 2 B2' := by
    have hclB (r : Fin 5) : clearedUpperEval34 P r (B111 P) = -lowerB4 (polyFn P) 3 * clearedUpperEval4 P r B2' := by
      unfold clearedUpperEval34
      have hez : evalZeroVar (w3Sub 2) (B111 P) = 0 := by rw [hB111_eq]; simp [evalZeroVar_X_self]
      rw [hez, hB2'_pd]
      have h0 : clearedUpperEval4 P r (0 : MvPolynomial NonTop4 K) = 0 := by simp [clearedUpperEval4]
      rw [h0, mul_zero, zero_sub, neg_mul]
    have hL2B : rename (lowerInitSub 2) (B111 P) = X e23V * rename (lowerInitSub 2) B2' := by
      rw [hB111_eq, map_mul, rename_X, show lowerInitSub 2 (w3Sub 2) = e23V by decide]
    have hL0B : rename (lowerInitSub 0) (B111 P) = X e03V * rename (lowerInitSub 0) B2' := by
      rw [hB111_eq, map_mul, rename_X, show lowerInitSub 0 (w3Sub 2) = e03V by decide]
    have h0 := hz.AZ2_cleared
    rw [hclB 0, hclB 2, hL2B, hL0B] at h0
    have hfac : lowerB4 (polyFn P) 3 *
        (X e23V * rename (lowerInitSub 2) B2' * rename (lowerInitSub 0) (A110 P) *
          clearedUpperEval4 P 0 B2' * clearedUpperEval34 P 2 (A011 P) -
         rename (lowerInitSub 2) (A011 P) * X e03V * rename (lowerInitSub 0) B2' *
          clearedUpperEval34 P 0 (A110 P) * clearedUpperEval4 P 2 B2') = 0 := by linear_combination -h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (hB_ne 3))
  -- Expand `(4B2-4)` in `t = e03V = L₀.y₂ = L₃.y₀ = U₂.w₁₃` to prove `a110_10 = 0`, i.e., `y₂ ∣ A110`!
  set a110_10 := evalZeroVar (w3Sub 2) (pderiv w13SubB (A110 P))
  set A110' := pderiv (w3Sub 2) (A110 P)
  have hA110_eq : A110 P = X w13SubB * a110_10 + X (w3Sub 2) * A110' := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hz.A110_deg (w3Sub 2))
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 2) w13SubB (A110 P)).trans (hz.A110_deg w13SubB))
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A110 P)) = a110_0 P from rfl, ha110_0, add_zero,
      ← evalZeroVar_pderiv (by decide : w3Sub 2 ≠ w13SubB) (hz.A110_deg w13SubB)] at h2
    rw [h2] at h1; linear_combination h1
  have ha110_10_deg : ∀ v, a110_10.degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _
  have ha110_10_dead : w3Sub 0 ∉ a110_10.vars ∧ w3Sub 1 ∉ a110_10.vars ∧ w3Sub 2 ∉ a110_10.vars ∧ w13SubB ∉ a110_10.vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1),
     notMem_vars_evalZeroVar _ _,
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg w13SubB))⟩
  have hA110'_deg : ∀ v, A110'.degreeOf v ≤ 1 := deg_le_one_pd hz.A110_deg _
  have hA110'_dead : w3Sub 0 ∉ A110'.vars ∧ w3Sub 1 ∉ A110'.vars ∧ w3Sub 2 ∉ A110'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2))⟩
  have hA110_y2 : evalZeroVar (w3Sub 2) (A110 P) = 0 := by
    suffices h10 : a110_10 = 0 by
      rw [hA110_eq, h10, mul_zero, zero_add]; simp [evalZeroVar_X_self]
    -- Extract `[e03V^1]` of `h4B2_4`!
    have hO1 :
        X e23V * rename (lowerInitSub 2) B2' * X w23_3V * rename (lowerInitSub 0) a110_10 *
          clearedUpperEval4 P 0 B2' *
          (rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 2 (g10 P) -
            X e23V * rename (lowerInitSub 3) B2' * clearedUpperEval4 P 2 (g01 P)) =
        rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 3) (A011 P) * rename (lowerInitSub 0) B2' *
          X e13V * clearedUpperEval4 P 0 a110_10 * clearedUpperEval4 P 2 (f01 P) := by
      let Go := lowerA4 (polyFn P) 4 * X w23_3V * X e13V
      have hGo : Go ≠ 0 := mul_ne_zero (mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero w23_3V)) (MvPolynomial.X_ne_zero e13V)
      apply sub_eq_zero.mp
      refine eq_zero_of_mul_eq_zero_right hGo (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b Go = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [Go, map_mul, eval_X, mul_ne_zero_iff] at hb
        obtain ⟨⟨hbA4, hbw⟩, hbe⟩ := hb
        -- Evaluate `h4B2_4` at `update b e03V t` (which is a polynomial in `t` with factor `t`!) and extract `[t^1]`!
        have hqt_zero : ∀ t : K,
            (t * (b e23V * eval (b ∘ lowerInitSub 2) B2' *
              (b w23_3V * eval (b ∘ lowerInitSub 0) a110_10 + t * eval (b ∘ lowerInitSub 0) A110') *
              eval (upperProf P b 0) B2' *
              (b w23_3V * b e13V *
                ((eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P) -
                  b e23V * eval (b ∘ lowerInitSub 3) B2' * (eval (upperProf P b 2) (g01 P) + t * eval (upperProf P b 2) (g11 P)))) +
               t * eval (b ∘ lowerInitSub 3) (A1 P) * eval (upperProf P b 2) (g10 P)) -
             eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) B2' *
              ((b w23_3V * b e13V * eval (b ∘ lowerInitSub 3) (A011 P) + t * eval (b ∘ lowerInitSub 3) (A1 P)) *
                  (b e13V * eval (upperProf P b 0) a110_10) -
                t * b w23_3V * b e13V * b e23V * eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 0) A110') *
              (eval (upperProf P b 2) (f01 P) + t * eval (upperProf P b 2) (f11 P)))) = 0 := fun t ↦ by
          set bt := update b e03V t
          have hbt_A4 : eval bt (lowerA4 (polyFn P) 4) ≠ 0 := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA4
          have h0 := congrArg (MvPolynomial.eval bt) h4B2_4
          -- Expand `clearedUpperEval34 P 2 (A011 P)` and `clearedUpperEval34 P 0 (A110 P)` at `bt` directly from definition!
          have hezA011 : evalZeroVar (w3Sub 2) (A011 P) = X w13SubB * g10 P := by
            rw [hA011_eq]; simp [evalZeroVar_X_self, evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
              evalZeroVar_eq_self_of_notMem hg10_dead.2.2.1]
          have hpdA011 : pderiv (w3Sub 2) (A011 P) = g01 P + X w13SubB * g11 P := by
            rw [hA011_eq, map_add, pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
              rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
              · exact absurd (by simpa using h1) (by decide : w3Sub 2 ≠ w13SubB)
              · exact hg10_dead.2.2.1 h2), zero_add, Derivation.leibniz, pderiv_X_self,
              pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
                rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
                · exact hg01_dead.2.2.1 h1
                · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
                  · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
                  · exact hg11_dead.2.2.1 h4)]
            simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
          have hezA110 : evalZeroVar (w3Sub 2) (A110 P) = X w13SubB * a110_10 := by
            rw [hA110_eq]; simp [evalZeroVar_X_self, evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
              evalZeroVar_eq_self_of_notMem ha110_10_dead.2.2.1]
          have hA3_t : eval bt (lowerA4 (polyFn P) 3) =
              b w23_3V * b e13V * eval (b ∘ lowerInitSub 3) (A011 P) + t * eval (b ∘ lowerInitSub 3) (A1 P) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename,
              comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) b t, hz.A_eq, hz.A0_eq]
            simp only [map_add, map_mul, eval_X, update_self,
              Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
              Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
              eval_update_of_notMem hz.A011_dead.1,
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
              show (b ∘ lowerInitSub 3) w23SubB = b w23_3V from congrArg b (by decide),
              show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide)]
          have hB3_t : eval bt (lowerB4 (polyFn P) 3) =
              t * b w23_3V * b e13V * b e23V * eval (b ∘ lowerInitSub 3) B2' := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename,
              comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) b t, hz.B_eq, hz.B1_eq, hB111_eq]
            simp only [map_mul, eval_X, update_self,
              Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
              Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
              Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
              eval_update_of_notMem hB2'_dead.1,
              show (b ∘ lowerInitSub 3) w23SubB = b w23_3V from congrArg b (by decide),
              show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide),
              show (b ∘ lowerInitSub 3) (w3Sub 2) = b e23V from congrArg b (by decide)]; ring
          have hA4_eq : eval bt (lowerA4 (polyFn P) 4) = eval b (lowerA4 (polyFn P) 4) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            dsimp only [bt]; rw [comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
          have hcl2A : eval bt (clearedUpperEval34 P 2 (A011 P)) = eval b (lowerA4 (polyFn P) 4) *
              (t * (b w23_3V * b e13V *
                (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P) -
                  b e23V * eval (b ∘ lowerInitSub 3) B2' * (eval (upperProf P b 2) (g01 P) + t * eval (upperProf P b 2) (g11 P))) +
                t * eval (b ∘ lowerInitSub 3) (A1 P) * eval (upperProf P b 2) (g10 P))) := by
            unfold clearedUpperEval34
            rw [map_sub, map_mul, map_mul, hA3_t, hB3_t,
              eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) (deg_le_one_ez hz.A011_deg _)
                (notMem_vars_ez_of_notMem _ _ _ hz.A011_dead.1) (notMem_vars_ez_of_notMem _ _ _ hz.A011_dead.2.1)
                (notMem_vars_evalZeroVar _ _) bt hbt_A4,
              eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) (deg_le_one_pd hz.A011_deg _)
                (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1) (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1)
                (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))) bt hbt_A4,
              hA4_eq, hezA011, hpdA011]
            simp only [map_add, map_mul, eval_X, upperProf_eq_of_lt_eq P bt 2 w13SubB e03V (by decide) (by decide), bt, update_self,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg10_dead.2.2.2.2) b t,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg01_dead.2.2.2.2) b t,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg11_dead.2.2.2.2) b t]
            ring
          have hcl0A : eval bt (clearedUpperEval34 P 0 (A110 P)) = eval b (lowerA4 (polyFn P) 4) *
              ((b w23_3V * b e13V * eval (b ∘ lowerInitSub 3) (A011 P) + t * eval (b ∘ lowerInitSub 3) (A1 P)) *
                (b e13V * eval (upperProf P b 0) a110_10) -
               t * b w23_3V * b e13V * b e23V * eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 0) A110') := by
            unfold clearedUpperEval34
            rw [map_sub, map_mul, map_mul, hA3_t, hB3_t,
              eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) (deg_le_one_ez hz.A110_deg _)
                (notMem_vars_ez_of_notMem _ _ _ hz.A110_dead.1) (notMem_vars_ez_of_notMem _ _ _ hz.A110_dead.2.1)
                (notMem_vars_evalZeroVar _ _) bt hbt_A4,
              eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) (deg_le_one_pd hz.A110_deg _)
                (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1) (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1)
                (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2))) bt hbt_A4,
              hA4_eq, hezA110, show pderiv (w3Sub 2) (A110 P) = A110' from rfl]
            simp only [map_mul, eval_X, upperProf_eq_of_lt_eq P bt 0 w13SubB e13V (by decide) (by decide), bt,
              Function.update_of_ne (by decide : e13V ≠ e03V),
              eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                ha110_10_dead.1 ha110_10_dead.2.1 ha110_10_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) b t,
              eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hA110'_dead.1 hA110'_dead.2.1 hA110'_dead.2.2 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) b t]
            ring
          simp only [map_mul, eval_X, eval_rename, bt, update_self, Function.update_of_ne (by decide : e23V ≠ e03V),
            comp_update_lower_of_bit_true 2 (by decide : e03V.1 2 = true), hcl2A, hcl0A,
            eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 bt hbt_A4,
            eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 bt hbt_A4,
            hA4_eq,
            eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) b t] at h0
          have hL0A110 : eval (bt ∘ lowerInitSub 0) (A110 P) =
              b w23_3V * eval (b ∘ lowerInitSub 0) a110_10 + t * eval (b ∘ lowerInitSub 0) A110' := by
            rw [comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide) b t, hA110_eq,
              map_add, map_mul, map_mul, eval_X, eval_X, update_self,
              Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
              show (b ∘ lowerInitSub 0) w13SubB = b w23_3V from congrArg b (by decide),
              eval_update_of_notMem ha110_10_dead.2.2.1, eval_update_of_notMem hA110'_dead.2.2]
          have hL0B2' : eval (bt ∘ lowerInitSub 0) B2' = eval (b ∘ lowerInitSub 0) B2' := by
            rw [comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide) b t, eval_update_of_notMem hB2'_dead.2.2.1]
          have hU2B2' : eval (upperProf P bt 2) B2' = eval (upperProf P b 2) (f01 P) + t * eval (upperProf P b 2) (f11 P) := by
            simp only [B2', B2'4B2, map_add, map_mul, eval_X,
              upperProf_eq_of_lt_eq P bt 2 w13SubB e03V (by decide) (by decide), bt, update_self,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf01_dead.2.2.2.2) b t,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf11_dead.2.2.2.2) b t]
          rw [hL0A110, hL0B2', hU2B2'] at h0
          have hfac : (eval b (lowerA4 (polyFn P) 4)) ^ 2 *
              (t * (b e23V * eval (b ∘ lowerInitSub 2) B2' *
                (b w23_3V * eval (b ∘ lowerInitSub 0) a110_10 + t * eval (b ∘ lowerInitSub 0) A110') *
                eval (upperProf P b 0) B2' *
                (b w23_3V * b e13V *
                  ((eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P) -
                    b e23V * eval (b ∘ lowerInitSub 3) B2' * (eval (upperProf P b 2) (g01 P) + t * eval (upperProf P b 2) (g11 P)))) +
                 t * eval (b ∘ lowerInitSub 3) (A1 P) * eval (upperProf P b 2) (g10 P)) -
               eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) B2' *
                ((b w23_3V * b e13V * eval (b ∘ lowerInitSub 3) (A011 P) + t * eval (b ∘ lowerInitSub 3) (A1 P)) *
                    (b e13V * eval (upperProf P b 0) a110_10) -
                  t * b w23_3V * b e13V * b e23V * eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 0) A110') *
                (eval (upperProf P b 2) (f01 P) + t * eval (upperProf P b 2) (f11 P)))) = 0 := by linear_combination h0
          exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hbA4)
        -- Cancel `t` on `{t ≠ 0}` and evaluate at `t = 0`!
        let P_inner : Polynomial K :=
          Polynomial.C (b e23V * eval (b ∘ lowerInitSub 2) B2') *
            (Polynomial.C (b w23_3V * eval (b ∘ lowerInitSub 0) a110_10) + Polynomial.X * Polynomial.C (eval (b ∘ lowerInitSub 0) A110')) *
            Polynomial.C (eval (upperProf P b 0) B2') *
            (Polynomial.C (b w23_3V * b e13V) *
              (Polynomial.C (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P)) -
                Polynomial.C (b e23V * eval (b ∘ lowerInitSub 3) B2') *
                  (Polynomial.C (eval (upperProf P b 2) (g01 P)) + Polynomial.X * Polynomial.C (eval (upperProf P b 2) (g11 P)))) +
              Polynomial.X * Polynomial.C (eval (b ∘ lowerInitSub 3) (A1 P) * eval (upperProf P b 2) (g10 P))) -
          Polynomial.C (eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) B2') *
            ((Polynomial.C (b w23_3V * b e13V * eval (b ∘ lowerInitSub 3) (A011 P)) + Polynomial.X * Polynomial.C (eval (b ∘ lowerInitSub 3) (A1 P))) *
                Polynomial.C (b e13V * eval (upperProf P b 0) a110_10) -
              Polynomial.X * Polynomial.C (b w23_3V * b e13V * b e23V * eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 0) A110')) *
            (Polynomial.C (eval (upperProf P b 2) (f01 P)) + Polynomial.X * Polynomial.C (eval (upperProf P b 2) (f11 P)))
        have hP0 : P_inner = 0 := poly_eq_zero_of_eval_zero_outside P_inner Polynomial.X Polynomial.X_ne_zero fun t ht ↦ by
          have ht0 : t ≠ 0 := by simpa using ht
          have h1 := (mul_eq_zero.mp (hqt_zero t)).resolve_left ht0
          simp only [P_inner, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination h1
        have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP0
        simp only [P_inner, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero, sub_zero] at h0
        have hfac : b w23_3V * b e13V *
            (b e23V * eval (b ∘ lowerInitSub 2) B2' * b w23_3V * eval (b ∘ lowerInitSub 0) a110_10 *
              eval (upperProf P b 0) B2' *
              (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P) -
                b e23V * eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 2) (g01 P)) -
             eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 3) (A011 P) * eval (b ∘ lowerInitSub 0) B2' *
              b e13V * eval (upperProf P b 0) a110_10 * eval (upperProf P b 2) (f01 P)) = 0 := by linear_combination h0
        have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hbw hbe)
        simp only [map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) ha110_10_deg ha110_10_dead.1 ha110_10_dead.2.1 ha110_10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
    -- Write `g10 = w03 * g10_w`, `g01 = w03 * g01_w`, `f01 = w03 * f01_w`, cancel `e13V = U₂.w₀₃`, set `e13V = 0`!
    set g10_w := pderiv w03SubB (g10 P)
    set g01_w := pderiv w03SubB (g01 P)
    set f01_w := pderiv w03SubB (f01 P)
    have hg10_w_eq : g10 P = X w03SubB * g10_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg10_deg w03SubB) hg10_w03
    have hg01_w_eq : g01 P = X w03SubB * g01_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg01_deg w03SubB) hg01_w03
    have hf01_w_eq : f01 P = X w03SubB * f01_w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf01_deg w03SubB) hf01_w03
    have hg10_w_ne : g10_w ≠ 0 := fun h0 ↦ hg10 (by rw [hg10_w_eq, h0, mul_zero])
    have hg10_w_deg : ∀ v, g10_w.degreeOf v ≤ 1 := deg_le_one_pd hg10_deg _
    have hg01_w_deg : ∀ v, g01_w.degreeOf v ≤ 1 := deg_le_one_pd hg01_deg _
    have hf01_w_deg : ∀ v, f01_w.degreeOf v ≤ 1 := deg_le_one_pd hf01_deg _
    have hO1_div :
        X e23V * rename (lowerInitSub 2) B2' * X w23_3V * rename (lowerInitSub 0) a110_10 *
          clearedUpperEval4 P 0 B2' *
          (rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 2 g10_w -
            X e23V * rename (lowerInitSub 3) B2' * clearedUpperEval4 P 2 g01_w) =
        X e13V * (rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 3) (A011 P) * rename (lowerInitSub 0) B2' *
          clearedUpperEval4 P 0 a110_10 * clearedUpperEval4 P 2 f01_w) := by
      let Ge := lowerA4 (polyFn P) 4 * X e13V
      have hGe : Ge ≠ 0 := mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero e13V)
      apply sub_eq_zero.mp
      refine eq_zero_of_mul_eq_zero_right hGe (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b Ge = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [Ge, map_mul, eval_X, mul_ne_zero_iff] at hb
        obtain ⟨hbA4, hbe⟩ := hb
        have h0 := congrArg (MvPolynomial.eval b) hO1
        simp only [map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) ha110_10_deg ha110_10_dead.1 ha110_10_dead.2.1 ha110_10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_w_deg
            (notMem_vars_pd_of_notMem _ _ _ hg10_dead.1) (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.1)
            (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.1) b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_w_deg
            (notMem_vars_pd_of_notMem _ _ _ hg01_dead.1) (notMem_vars_pd_of_notMem _ _ _ hg01_dead.2.1)
            (notMem_vars_pd_of_notMem _ _ _ hg01_dead.2.2.1) b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_w_deg
            (notMem_vars_pd_of_notMem _ _ _ hf01_dead.1) (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.1)
            (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.1) b hbA4] at h0 ⊢
        rw [hg10_w_eq, hg01_w_eq, hf01_w_eq] at h0
        simp only [map_mul, eval_X, upperProf_eq_of_lt_eq P b 2 w03SubB e13V (by decide) (by decide)] at h0
        have hfac : b e13V *
            (b e23V * eval (b ∘ lowerInitSub 2) B2' * b w23_3V * eval (b ∘ lowerInitSub 0) a110_10 *
              (eval b (lowerA4 (polyFn P) 4) * eval (upperProf P b 0) B2') *
              (eval (b ∘ lowerInitSub 3) (A011 P) * (eval b (lowerA4 (polyFn P) 4) * eval (upperProf P b 2) g10_w) -
                b e23V * eval (b ∘ lowerInitSub 3) B2' * (eval b (lowerA4 (polyFn P) 4) * eval (upperProf P b 2) g01_w)) -
             b e13V * (eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 3) (A011 P) *
              eval (b ∘ lowerInitSub 0) B2' *
              (eval b (lowerA4 (polyFn P) 4) * eval (upperProf P b 0) a110_10) *
              (eval b (lowerA4 (polyFn P) 4) * eval (upperProf P b 2) f01_w))) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp hfac).resolve_left hbe
    -- Set `e13V = 0` in `hO1_div` (and notice `K_den_w|_{e13=0} ≠ 0` by evaluating at `e23V = 0` too!):
    have h0 := congrArg (evalZeroVar e13V) hO1_div
    simp only [map_mul, evalZeroVar_X_self, zero_mul,
      evalZeroVar_X_of_ne (by decide : e23V ≠ e13V),
      evalZeroVar_X_of_ne (by decide : w23_3V ≠ e13V),
      evalZeroVar_rename_lower_of_bit_true (by decide : e13V.1 0 = true),
      evalZeroVar_rename_lower_of_bit_true (by decide : e13V.1 2 = true)] at h0
    -- Show every factor other than `rename (lowerInitSub 0) a110_10` is nonzero!
    have hKdw_ne : evalZeroVar e13V (rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 2 g10_w -
        X e23V * rename (lowerInitSub 3) B2' * clearedUpperEval4 P 2 g01_w) ≠ 0 := by
      intro hK0
      have hK0' := congrArg (evalZeroVar e23V) hK0
      simp only [map_zero, map_sub, map_mul,
        evalZeroVar_X_of_ne (by decide : e23V ≠ e13V), evalZeroVar_X_self, zero_mul, sub_zero] at hK0'
      -- Evaluate at `a` where `a e23V = 0, a e13V = 0`: `A011(L₃) = w13_3V * g10(L₃) ≠ 0` and `g10_w(U₂) ≠ 0`!
      have hL3_ez : evalZeroVar e23V (evalZeroVar e13V (rename (lowerInitSub 3) (A011 P))) =
          X w13_3V * rename (lowerInitSub 3) (g10 P) := by
        rw [evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 3 (w3Sub 1) = e13V) hz.A011_dead.2.1]
        apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro a
        rw [map_sub, eval_evalZeroVar, eval_rename, comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide) a 0,
          hA011_eq, map_add, map_mul, map_mul, eval_X, eval_X, update_self, zero_mul, add_zero,
          Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
          show (a ∘ lowerInitSub 3) w13SubB = a w13_3V from congrArg a (by decide),
          eval_update_of_notMem hg10_dead.2.2.1, map_mul, eval_X, eval_rename, sub_self]
      have hg10w_ne2 : evalZeroVar e23V (evalZeroVar e13V (clearedUpperEval4 P 2 g10_w)) ≠ 0 := by
        intro hz0; apply hg10_w_ne
        refine eq_zero_of_eval_upperProf_zero hz.cand 2 g10_w 1 one_ne_zero fun a _ haA ↦ ?_
        have h1 := congrArg (MvPolynomial.eval a) hz0
        rw [map_zero, eval_evalZeroVar, eval_evalZeroVar] at h1
        set a00 := update (update a e23V 0) e13V 0
        have ha00_A4 : eval a00 (lowerA4 (polyFn P) 4) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename,
            comp_update_lower_of_bit_true 4 (by decide : e13V.1 4 = true),
            comp_update_lower_of_bit_true 4 (by decide : e23V.1 4 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 4
        rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_w_deg
          (notMem_vars_pd_of_notMem _ _ _ hg10_dead.1) (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.1)
          (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.1) a00 ha00_A4] at h1
        have h2 := (mul_eq_zero.mp h1).resolve_left ha00_A4
        rw [eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e13V.1 4 = true)
            (notMem_vars_pd_of_notMem _ _ _ hg10_dead.1) (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.1)
            (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.1)
            (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide)
              (notMem_vars_pderiv_of_degreeOf_le_one (hg10_deg w03SubB))) (update a e23V 0) 0,
          eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e23V.1 4 = true)
            (notMem_vars_pd_of_notMem _ _ _ hg10_dead.1) (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.1)
            (notMem_vars_pd_of_notMem _ _ _ hg10_dead.2.2.1)
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 2 = false) u hw) a 0] at h2
        exact h2
      rw [hL3_ez] at hK0'
      exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w13_3V) (rename_lowerInitSub_ne_zero 3 hg10)) hg10w_ne2 hK0'
    have hU0B2'_ne : evalZeroVar e13V (clearedUpperEval4 P 0 B2') ≠ 0 := by
      intro hB0; apply hf01_ne
      refine eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (0 : Fin 5) ≠ 4)
        hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (by decide : e13V.1 4 = true)
        (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf01_dead.2.2.2.2)
        1 (by rw [map_one]; exact one_ne_zero) fun a hae _ haA4 ↦ ?_
      have h1 := congrArg (MvPolynomial.eval a) hB0
      rw [map_zero, eval_evalZeroVar,
        show update a e13V 0 = a from by ext x; by_cases hx : x = e13V <;> simp [hx, hae],
        eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 a haA4] at h1
      have h2 := (mul_eq_zero.mp h1).resolve_left haA4
      simp only [B2', B2'4B2, map_add, map_mul, eval_X,
        upperProf_eq_of_lt_eq P a 0 w13SubB e13V (by decide) (by decide), hae, zero_mul, add_zero] at h2
      exact h2
    have hren0 : rename (lowerInitSub 0) a110_10 = 0 := by
      have h1 := (mul_eq_zero.mp h0).resolve_right hKdw_ne
      have h2 := (mul_eq_zero.mp h1).resolve_right hU0B2'_ne
      exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero e23V)
        (rename_lowerInitSub_ne_zero 2 hB2'_ne)) (MvPolynomial.X_ne_zero w23_3V))
    exact MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (hren0.trans (map_zero _).symm)
  exact ⟨h4B2_4, hA110_y2⟩

private theorem subcase_4B2_step3b [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) (hf01_ne : f01 P ≠ 0)
    (hf01_w03 : evalZeroVar w03SubB (f01 P) = 0)
    (h4B2_2' : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (a ∘ lowerInitSub 3) (B2'4B2 P) * eval (upperProf P a 2) (f01 P) *
        (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
          a e23V * eval (a ∘ lowerInitSub 2) (B2'4B2 P) * eval (upperProf P a 3) (g01 P)) =
      (eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a 2) (g10 P) -
        a e23V * eval (a ∘ lowerInitSub 3) (B2'4B2 P) * eval (upperProf P a 2) (g01 P)) *
        (eval (a ∘ lowerInitSub 2) (B2'4B2 P) * eval (upperProf P a 3) (f01 P)))
    (h4B2_4 :
      X e23V * rename (lowerInitSub 2) (B2'4B2 P) * rename (lowerInitSub 0) (A110 P) *
        clearedUpperEval4 P 0 (B2'4B2 P) * clearedUpperEval34 P 2 (A011 P) =
      rename (lowerInitSub 2) (A011 P) * X e03V * rename (lowerInitSub 0) (B2'4B2 P) *
        clearedUpperEval34 P 0 (A110 P) * clearedUpperEval4 P 2 (B2'4B2 P))
    (hA110_y2 : evalZeroVar (w3Sub 2) (A110 P) = 0) :
    g01 P = 0 := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg10_deg : ∀ v, (g10 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hg11_deg : ∀ v, (g11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.A011_deg _) _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A111_deg _) _
  have hA1_deg : ∀ v, (A1 P).degreeOf v ≤ 1 := deg_le_one_pd (degreeOf_topASub_le_one hMA) _
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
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
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  have hg11_dead : w3Sub 0 ∉ (g11 P).vars ∧ w3Sub 1 ∉ (g11 P).vars ∧ w3Sub 2 ∉ (g11 P).vars ∧ w23SubB ∉ (g11 P).vars ∧ w13SubB ∉ (g11 P).vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))),
     notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A011_deg w13SubB))⟩
  have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧ w23SubB ∉ (a111_0 P).vars ∧ w13SubB ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  set B2' := B2'4B2 P
  have hB111_eq : B111 P = X (w3Sub 2) * B2' := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hf10] at h1
    dsimp only [B2', B2'4B2, B2'4B2]; linear_combination h1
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
  have hA011_eq : A011 P = X w13SubB * g10 P + X (w3Sub 2) * (g01 P + X w13SubB * g11 P) := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero] at h1
    linear_combination h1
  set A110' := pderiv (w3Sub 2) (A110 P)
  have hA110'_deg : ∀ v, A110'.degreeOf v ≤ 1 := deg_le_one_pd hz.A110_deg _
  have hA110'_dead : w3Sub 0 ∉ A110'.vars ∧ w3Sub 1 ∉ A110'.vars ∧ w3Sub 2 ∉ A110'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2))⟩
  -- Substitute `A110 = X (w3Sub 2) * A110'` back into `h4B2_4`, derive `(†)`, and kill `g01 = 0`!
  have hA110_fac : A110 P = X (w3Sub 2) * A110' := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hz.A110_deg (w3Sub 2)) hA110_y2
  have hA110'_ne : A110' ≠ 0 := fun h0 ↦ hz.A110_ne (by rw [hA110_fac, h0, mul_zero])
  have hdag : ∀ a : InitialData 4 K, eval a (lowerA4 (polyFn P) 4) ≠ 0 →
      eval (a ∘ lowerInitSub 0) A110' * eval (upperProf P a 0) B2' *
        (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
          a e23V * eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 3) (g01 P)) +
      eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 0) B2' *
        eval (upperProf P a 0) A110' * eval (upperProf P a 3) (f01 P) = 0 := by
    -- First cancel `X e03V * (-lowerB4 3)` from `h4B2_4` and take `[e03V^1]`, then combine with `h4B2_2'`!
    have hstep3_1 :
        rename (lowerInitSub 0) A110' * rename (lowerInitSub 2) B2' * clearedUpperEval4 P 0 B2' *
          (rename (lowerInitSub 3) (A011 P) * clearedUpperEval4 P 2 (g10 P) -
            X e23V * rename (lowerInitSub 3) B2' * clearedUpperEval4 P 2 (g01 P)) +
        rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 0) B2' * clearedUpperEval4 P 0 A110' *
          rename (lowerInitSub 3) B2' * clearedUpperEval4 P 2 (f01 P) = 0 := by
      have hcl0A110 : clearedUpperEval34 P 0 (A110 P) = -lowerB4 (polyFn P) 3 * clearedUpperEval4 P 0 A110' := by
        unfold clearedUpperEval34
        rw [hA110_y2]; have h0 : clearedUpperEval4 P 0 (0 : MvPolynomial NonTop4 K) = 0 := by simp [clearedUpperEval4]
        rw [h0, mul_zero, zero_sub, neg_mul]
      have hL0A110 : rename (lowerInitSub 0) (A110 P) = X e03V * rename (lowerInitSub 0) A110' := by
        rw [hA110_fac, map_mul, rename_X, show lowerInitSub 0 (w3Sub 2) = e03V by decide]
      have h4_red :
          X e23V * rename (lowerInitSub 2) B2' * rename (lowerInitSub 0) A110' *
            clearedUpperEval4 P 0 B2' * clearedUpperEval34 P 2 (A011 P) =
          -rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 0) B2' *
            lowerB4 (polyFn P) 3 * clearedUpperEval4 P 0 A110' * clearedUpperEval4 P 2 B2' := by
        have h0 := h4B2_4; rw [hcl0A110, hL0A110] at h0
        have hfac : X e03V *
            (X e23V * rename (lowerInitSub 2) B2' * rename (lowerInitSub 0) A110' *
              clearedUpperEval4 P 0 B2' * clearedUpperEval34 P 2 (A011 P) +
             rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 0) B2' *
              lowerB4 (polyFn P) 3 * clearedUpperEval4 P 0 A110' * clearedUpperEval4 P 2 B2') = 0 := by
          linear_combination h0
        have h1 := (mul_eq_zero.mp hfac).resolve_left (MvPolynomial.X_ne_zero e03V)
        linear_combination h1
      let Gs := lowerA4 (polyFn P) 4 * X w23_3V * X e13V * X e23V
      have hGs : Gs ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 4) (MvPolynomial.X_ne_zero w23_3V))
        (MvPolynomial.X_ne_zero e13V)) (MvPolynomial.X_ne_zero e23V)
      refine eq_zero_of_mul_eq_zero_right hGs (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b Gs = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [Gs, map_mul, eval_X, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨hbA4, hbw⟩, hbe13⟩, hbe23⟩ := hb
        -- Evaluate `h4_red` at `update b e03V t` (which is linear/quadratic in `t` with factor `t`!) and extract `[t^1]`!
        have hezA011 : evalZeroVar (w3Sub 2) (A011 P) = X w13SubB * g10 P := by
          rw [hA011_eq]; simp [evalZeroVar_X_self, evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
            evalZeroVar_eq_self_of_notMem hg10_dead.2.2.1]
        have hpdA011 : pderiv (w3Sub 2) (A011 P) = g01 P + X w13SubB * g11 P := by
          rw [hA011_eq, map_add, pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
            rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
            · exact absurd (by simpa using h1) (by decide : w3Sub 2 ≠ w13SubB)
            · exact hg10_dead.2.2.1 h2), zero_add, Derivation.leibniz, pderiv_X_self,
            pderiv_eq_zero_of_notMem_vars (fun hm ↦ by
              rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
              · exact hg01_dead.2.2.1 h1
              · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
                · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
                · exact hg11_dead.2.2.1 h4)]
          simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
        let Pt : Polynomial K :=
          Polynomial.C (b e23V * eval (b ∘ lowerInitSub 2) B2' * eval (b ∘ lowerInitSub 0) A110' * eval (upperProf P b 0) B2') *
            (Polynomial.C (b w23_3V * b e13V) *
              (Polynomial.C (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P)) -
                Polynomial.C (b e23V * eval (b ∘ lowerInitSub 3) B2') *
                  (Polynomial.C (eval (upperProf P b 2) (g01 P)) + Polynomial.X * Polynomial.C (eval (upperProf P b 2) (g11 P)))) +
              Polynomial.X * Polynomial.C (eval (b ∘ lowerInitSub 3) (A1 P) * eval (upperProf P b 2) (g10 P))) +
          Polynomial.C (eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) B2' *
            (b w23_3V * b e13V * b e23V * eval (b ∘ lowerInitSub 3) B2') * eval (upperProf P b 0) A110') *
            (Polynomial.C (eval (upperProf P b 2) (f01 P)) + Polynomial.X * Polynomial.C (eval (upperProf P b 2) (f11 P)))
        have hPt : Pt = 0 := poly_eq_zero_of_eval_zero_outside Pt Polynomial.X Polynomial.X_ne_zero fun t ht ↦ by
          have ht0 : t ≠ 0 := by simpa using ht
          set bt := update b e03V t
          have hbt_A4 : eval bt (lowerA4 (polyFn P) 4) ≠ 0 := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA4
          have hA4_eq : eval bt (lowerA4 (polyFn P) 4) = eval b (lowerA4 (polyFn P) 4) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            dsimp only [bt]; rw [comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
          have hA3_t : eval bt (lowerA4 (polyFn P) 3) =
              b w23_3V * b e13V * eval (b ∘ lowerInitSub 3) (A011 P) + t * eval (b ∘ lowerInitSub 3) (A1 P) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename,
              comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) b t, hz.A_eq, hz.A0_eq]
            simp only [map_add, map_mul, eval_X, update_self,
              Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
              Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
              eval_update_of_notMem hz.A011_dead.1,
              eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
              show (b ∘ lowerInitSub 3) w23SubB = b w23_3V from congrArg b (by decide),
              show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide)]
          have hB3_t : eval bt (lowerB4 (polyFn P) 3) =
              t * (b w23_3V * b e13V * b e23V * eval (b ∘ lowerInitSub 3) B2') := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename,
              comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide) b t, hz.B_eq, hz.B1_eq, hB111_eq]
            simp only [map_mul, eval_X, update_self,
              Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0),
              Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
              Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
              eval_update_of_notMem hB2'_dead.1,
              show (b ∘ lowerInitSub 3) w23SubB = b w23_3V from congrArg b (by decide),
              show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide),
              show (b ∘ lowerInitSub 3) (w3Sub 2) = b e23V from congrArg b (by decide)]; ring
          have hcl2A : eval bt (clearedUpperEval34 P 2 (A011 P)) = eval b (lowerA4 (polyFn P) 4) *
              (t * (b w23_3V * b e13V *
                (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P) -
                  b e23V * eval (b ∘ lowerInitSub 3) B2' * (eval (upperProf P b 2) (g01 P) + t * eval (upperProf P b 2) (g11 P))) +
                t * eval (b ∘ lowerInitSub 3) (A1 P) * eval (upperProf P b 2) (g10 P))) := by
            unfold clearedUpperEval34
            rw [map_sub, map_mul, map_mul, hA3_t, hB3_t,
              eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) (deg_le_one_ez hz.A011_deg _)
                (notMem_vars_ez_of_notMem _ _ _ hz.A011_dead.1) (notMem_vars_ez_of_notMem _ _ _ hz.A011_dead.2.1)
                (notMem_vars_evalZeroVar _ _) bt hbt_A4,
              eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) (deg_le_one_pd hz.A011_deg _)
                (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1) (notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1)
                (notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2))) bt hbt_A4,
              hA4_eq, hezA011, hpdA011]
            simp only [map_add, map_mul, eval_X, upperProf_eq_of_lt_eq P bt 2 w13SubB e03V (by decide) (by decide), bt, update_self,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg10_dead.2.2.2.2) b t,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg01_dead.2.2.2.2) b t,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg11_dead.2.2.2.2) b t]
            ring
          have h0 := congrArg (MvPolynomial.eval bt) h4_red
          simp only [map_mul, map_neg, eval_X, eval_rename, bt, Function.update_of_ne (by decide : e23V ≠ e03V),
            comp_update_lower_of_bit_true 2 (by decide : e03V.1 2 = true), hcl2A, hB3_t,
            eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 bt hbt_A4,
            eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hA110'_deg hA110'_dead.1 hA110'_dead.2.1 hA110'_dead.2.2 bt hbt_A4,
            eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 bt hbt_A4,
            hA4_eq,
            comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide) b t,
            eval_update_of_notMem hA110'_dead.2.2, eval_update_of_notMem hB2'_dead.2.2.1,
            eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) b t,
            eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
              hA110'_dead.1 hA110'_dead.2.1 hA110'_dead.2.2 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 0 = false) u hw) b t] at h0
          have hU2B2' : eval (upperProf P bt 2) B2' = eval (upperProf P b 2) (f01 P) + t * eval (upperProf P b 2) (f11 P) := by
            simp only [B2', B2'4B2, map_add, map_mul, eval_X,
              upperProf_eq_of_lt_eq P bt 2 w13SubB e03V (by decide) (by decide), bt, update_self,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf01_dead.2.2.2.2) b t,
              eval_upperProf_update_indep4 hMA (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf11_dead.2.2.2.2) b t]
          rw [hU2B2'] at h0
          have hfac : t * (eval b (lowerA4 (polyFn P) 4)) ^ 2 * Pt.eval t = 0 := by
            simp only [Pt, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            linear_combination h0
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ht0 (pow_ne_zero 2 hbA4))
        have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hPt
        simp only [Pt, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero] at h0
        have hfac : b w23_3V * b e13V * b e23V *
            (eval (b ∘ lowerInitSub 0) A110' * eval (b ∘ lowerInitSub 2) B2' * eval (upperProf P b 0) B2' *
              (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P) -
                b e23V * eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 2) (g01 P)) +
             eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) B2' * eval (upperProf P b 0) A110' *
              eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 2) (f01 P)) = 0 := by linear_combination h0
        have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hbw hbe13) hbe23)
        simp only [map_add, map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hA110'_deg hA110'_dead.1 hA110'_dead.2.1 hA110'_dead.2.2 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h1
    -- Combine `hstep3_1` with `h4B2_2'` to eliminate `(L₃, U₂)` and cancel `B2'(L₂) * B2'(L₃) * f01(U₂)` → `(†)`!
    have hEdag :
        rename (lowerInitSub 0) A110' * clearedUpperEval4 P 0 B2' *
          (rename (lowerInitSub 2) (A011 P) * clearedUpperEval4 P 3 (g10 P) -
            X e23V * rename (lowerInitSub 2) B2' * clearedUpperEval4 P 3 (g01 P)) +
        rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 0) B2' *
          clearedUpperEval4 P 0 A110' * clearedUpperEval4 P 3 (f01 P) = 0 := by
      let Gd := lowerA4 (polyFn P) 4 * rename (lowerInitSub 2) B2' * rename (lowerInitSub 3) B2' * clearedUpperEval4 P 2 (f01 P)
      have hGd : Gd ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (hA_ne 4) (rename_lowerInitSub_ne_zero 2 hB2'_ne))
        (rename_lowerInitSub_ne_zero 3 hB2'_ne))
        (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_ne hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1)
      refine eq_zero_of_mul_eq_zero_right hGd (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b Gd = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [Gd, map_mul, eval_rename, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨hbA4, hL2B'⟩, hL3B'⟩, hcl2⟩ := hb
        rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4] at hcl2
        have h1 := congrArg (MvPolynomial.eval b) hstep3_1
        simp only [map_zero, map_add, map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hA110'_deg hA110'_dead.1 hA110'_dead.2.1 hA110'_dead.2.2 b hbA4,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4] at h1
        have h1' : eval (b ∘ lowerInitSub 0) A110' * eval (b ∘ lowerInitSub 2) B2' * eval (upperProf P b 0) B2' *
              (eval (b ∘ lowerInitSub 3) (A011 P) * eval (upperProf P b 2) (g10 P) -
                b e23V * eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 2) (g01 P)) +
            eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) B2' * eval (upperProf P b 0) A110' *
              eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 2) (f01 P) = 0 := by
          refine ((mul_eq_zero (a := (eval b (lowerA4 (polyFn P) 4)) ^ 2)).mp ?_).resolve_left (pow_ne_zero 2 hbA4)
          linear_combination h1
        have h2 := h4B2_2' b hbA4
        have hfac : eval (b ∘ lowerInitSub 2) B2' * eval (b ∘ lowerInitSub 3) B2' * eval (upperProf P b 2) (f01 P) *
            (eval (b ∘ lowerInitSub 0) A110' * eval (upperProf P b 0) B2' *
              (eval (b ∘ lowerInitSub 2) (A011 P) * eval (upperProf P b 3) (g10 P) -
                b e23V * eval (b ∘ lowerInitSub 2) B2' * eval (upperProf P b 3) (g01 P)) +
             eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) B2' *
              eval (upperProf P b 0) A110' * eval (upperProf P b 3) (f01 P)) = 0 := by
          linear_combination eval (b ∘ lowerInitSub 2) B2' * eval (upperProf P b 3) (f01 P) * h1' +
            eval (b ∘ lowerInitSub 0) A110' * eval (b ∘ lowerInitSub 2) B2' * eval (upperProf P b 0) B2' * h2
        have h3 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hL2B' hL3B') (right_ne_zero_of_mul hcl2))
        simp only [map_add, map_sub, map_mul, eval_X, eval_rename,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hbA4,
          eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hA110'_deg hA110'_dead.1 hA110'_dead.2.1 hA110'_dead.2.2 b hbA4,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hbA4]
        linear_combination (eval b (lowerA4 (polyFn P) 4)) ^ 2 * h3
    intro a haA4
    have hev := congrArg (MvPolynomial.eval a) hEdag
    simp only [map_zero, map_add, map_sub, map_mul, eval_X, eval_rename,
      eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB2'_deg hB2'_dead.1 hB2'_dead.2.1 hB2'_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg10_deg hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a haA4,
      eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hA110'_deg hA110'_dead.1 hA110'_dead.2.1 hA110'_dead.2.2 a haA4,
      eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a haA4] at hev
    have hfac : (eval a (lowerA4 (polyFn P) 4)) ^ 2 *
        (eval (a ∘ lowerInitSub 0) A110' * eval (upperProf P a 0) B2' *
          (eval (a ∘ lowerInitSub 2) (A011 P) * eval (upperProf P a 3) (g10 P) -
            a e23V * eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 3) (g01 P)) +
         eval (a ∘ lowerInitSub 2) (A011 P) * eval (a ∘ lowerInitSub 0) B2' *
          eval (upperProf P a 0) A110' * eval (upperProf P a 3) (f01 P)) = 0 := by linear_combination hev
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 haA4)
  -- Expand `(†)` quadratically in `t = e23V = L₂.y₂ = U₀.w₀₃` and set `e13V = 0` → **`g01 P = 0`**!
  have hg01_zero : g01 P = 0 := by
    set B0_p := evalZeroVar w03SubB B2'
    set B1_p := pderiv w03SubB B2'
    set C0_p := evalZeroVar w03SubB A110'
    set C1_p := pderiv w03SubB A110'
    set Ap_p := g01 P + X w13SubB * g11 P
    have hB0_eq : B0_p = X w13SubB * evalZeroVar w03SubB (f11 P) := by
      dsimp only [B0_p, B2', B2'4B2]; rw [map_add, map_mul, hf01_w03, zero_add, evalZeroVar_X_of_ne (by decide : w13SubB ≠ w03SubB)]
    have hB1_ez13 : evalZeroVar w13SubB B1_p = pderiv w03SubB (f01 P) := by
      dsimp only [B1_p, B2', B2'4B2]
      rw [map_add, map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w13SubB ≠ w03SubB)]
      simp only [smul_eq_mul, mul_zero, add_zero, map_mul, evalZeroVar_X_self, zero_mul,
        evalZeroVar_eq_self_of_notMem (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.2.2)]
    have hf01w_ne : pderiv w03SubB (f01 P) ≠ 0 := fun h0 ↦ hf01_ne (by
      rw [eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf01_deg w03SubB) hf01_w03, h0, mul_zero])
    -- At every `a` with `A(L₄) ≠ 0`, `w13_3V ≠ 0`, `g10(L₂) ≠ 0`, `quad_coeffs_eq_zero_outside` gives
    -- `A110'(L₀) * B2'(L₂) * g01(U₃) * (B1(U₀) * gL2 - B0(U₀) * Ap(L₂)) = 0`!
    let Gg01 : MvPolynomial (InitialVertex 4) K :=
      X w13_3V * rename (lowerInitSub 2) (g10 P) * rename (lowerInitSub 0) A110' *
        rename (lowerInitSub 2) B2' * clearedUpperEval4 P 0 (pderiv w03SubB (f01 P))
    have hGg01 : evalZeroVar e13V Gg01 ≠ 0 := by
      simp only [Gg01, map_mul, evalZeroVar_X_of_ne (by decide : w13_3V ≠ e13V),
        evalZeroVar_rename_lower_of_bit_true (by decide : e13V.1 2 = true),
        evalZeroVar_rename_lower_of_bit_true (by decide : e13V.1 0 = true)]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero w13_3V)
        (rename_lowerInitSub_ne_zero 2 hg10)) (rename_lowerInitSub_ne_zero 0 hA110'_ne))
        (rename_lowerInitSub_ne_zero 2 hB2'_ne))
        (evalZeroVar_clearedUpperEval4_ne_zero hz.cand (by decide : (0 : Fin 5) ≠ 4)
          (deg_le_one_pd hf01_deg _) hf01w_ne
          (notMem_vars_pd_of_notMem _ _ _ hf01_dead.1) (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.1)
          (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.1) (by decide : e13V.1 4 = true)
          (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide)
            (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.2.2)))
    refine eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (3 : Fin 5) ≠ 4)
      hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 (by decide : e13V.1 4 = true)
      (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e13V.1 3 = false) u hw) Gg01 hGg01
      fun a hae13 haG haA4 ↦ ?_
    simp only [Gg01, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨⟨hw13, hL2g⟩, hL0A'⟩, hL2B'⟩, hcl0f⟩ := haG
    rw [eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) (deg_le_one_pd hf01_deg _)
      (notMem_vars_pd_of_notMem _ _ _ hf01_dead.1) (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.1)
      (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.1) a haA4] at hcl0f
    set gL2 := a w13_3V * eval (a ∘ lowerInitSub 2) (g10 P)
    set ApL2 := eval (a ∘ lowerInitSub 2) Ap_p
    set B0 := eval (upperProf P a 0) B0_p
    set B1 := eval (upperProf P a 0) B1_p
    set C0 := eval (upperProf P a 0) C0_p
    set C1 := eval (upperProf P a 0) C1_p
    have hq := quad_coeffs_eq_zero_outside
      (gL2 * (eval (a ∘ lowerInitSub 0) A110' * B0 * eval (upperProf P a 3) (g10 P) +
        eval (a ∘ lowerInitSub 0) B2' * C0 * eval (upperProf P a 3) (f01 P)))
      (ApL2 * (eval (a ∘ lowerInitSub 0) A110' * B0 * eval (upperProf P a 3) (g10 P) +
        eval (a ∘ lowerInitSub 0) B2' * C0 * eval (upperProf P a 3) (f01 P)) +
       gL2 * (eval (a ∘ lowerInitSub 0) A110' * B1 * eval (upperProf P a 3) (g10 P) +
        eval (a ∘ lowerInitSub 0) B2' * C1 * eval (upperProf P a 3) (f01 P)) -
       eval (a ∘ lowerInitSub 0) A110' * B0 * eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 3) (g01 P))
      (ApL2 * (eval (a ∘ lowerInitSub 0) A110' * B1 * eval (upperProf P a 3) (g10 P) +
        eval (a ∘ lowerInitSub 0) B2' * C1 * eval (upperProf P a 3) (f01 P)) -
       eval (a ∘ lowerInitSub 0) A110' * B1 * eval (a ∘ lowerInitSub 2) B2' * eval (upperProf P a 3) (g01 P))
      1 one_ne_zero fun t _ ↦ by
        set at_ := update a e23V t
        have hat_A4 : eval at_ (lowerA4 (polyFn P) 4) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e23V.1 4 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA4
        have h0 := hdag at_ hat_A4
        dsimp only [at_] at h0; rw [update_self, comp_update_lower_of_bit_true 0 (by decide : e23V.1 0 = true)] at h0
        have hL2A : eval (at_ ∘ lowerInitSub 2) (A011 P) = gL2 + t * ApL2 := by
          rw [comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide) a t, hA011_eq,
            map_add, map_mul, map_mul, eval_X, eval_X, update_self,
            Function.update_of_ne (by decide : w13SubB ≠ w3Sub 2),
            show (a ∘ lowerInitSub 2) w13SubB = a w13_3V from congrArg a (by decide),
            eval_update_of_notMem hg10_dead.2.2.1,
            eval_update_of_notMem (fun hm ↦ by
              rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
              · exact hg01_dead.2.2.1 h1
              · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h4
                · exact absurd (by simpa using h3) (by decide : w3Sub 2 ≠ w13SubB)
                · exact hg11_dead.2.2.1 h4)]
        have hL2B : eval (at_ ∘ lowerInitSub 2) B2' = eval (a ∘ lowerInitSub 2) B2' := by
          rw [comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide) a t, eval_update_of_notMem hB2'_dead.2.2.1]
        have hU0_B2' : eval (upperProf P at_ 0) B2' = B0 + t * B1 := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hB2'_deg w03SubB)]
          simp only [map_add, map_mul, eval_X, upperProf_eq_of_lt_eq P at_ 0 w03SubB e23V (by decide) (by decide), at_, update_self,
            eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e23V.1 4 = true)
              (notMem_vars_ez_of_notMem _ _ _ hB2'_dead.1) (notMem_vars_ez_of_notMem _ _ _ hB2'_dead.2.1)
              (notMem_vars_ez_of_notMem _ _ _ hB2'_dead.2.2.1)
              (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide) (notMem_vars_evalZeroVar _ _)) a t,
            eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e23V.1 4 = true)
              (notMem_vars_pd_of_notMem _ _ _ hB2'_dead.1) (notMem_vars_pd_of_notMem _ _ _ hB2'_dead.2.1)
              (notMem_vars_pd_of_notMem _ _ _ hB2'_dead.2.2.1)
              (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide)
                (notMem_vars_pderiv_of_degreeOf_le_one (hB2'_deg w03SubB))) a t]
          dsimp only [B0, B1, B0_p, B1_p]; ring
        have hU0_A' : eval (upperProf P at_ 0) A110' = C0 + t * C1 := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hA110'_deg w03SubB)]
          simp only [map_add, map_mul, eval_X, upperProf_eq_of_lt_eq P at_ 0 w03SubB e23V (by decide) (by decide), at_, update_self,
            eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e23V.1 4 = true)
              (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.1) (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.1)
              (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.2)
              (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide) (notMem_vars_evalZeroVar _ _)) a t,
            eval_upperProf_update_indep4 hMA (by decide : (0 : Fin 5) ≠ 4) (by decide : e23V.1 4 = true)
              (notMem_vars_pd_of_notMem _ _ _ hA110'_dead.1) (notMem_vars_pd_of_notMem _ _ _ hA110'_dead.2.1)
              (notMem_vars_pd_of_notMem _ _ _ hA110'_dead.2.2)
              (upper_dir_ne_of_notMem (v := w03SubB) (hv_lt := by decide) (by decide)
                (notMem_vars_pderiv_of_degreeOf_le_one (hA110'_deg w03SubB))) a t]
          dsimp only [C0, C1, C0_p, C1_p]; ring
        rw [hL2A, hL2B, hU0_B2', hU0_A',
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hg10_dead.1 hg10_dead.2.1 hg10_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw) a t,
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw) a t,
          eval_upperProf_update_indep4 hMA (by decide) (by decide : e23V.1 4 = true)
            hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e23V.1 3 = false) u hw) a t] at h0
        linear_combination h0
    have hE0 := (mul_eq_zero.mp hq.1).resolve_left (mul_ne_zero hw13 hL2g)
    have hq1 := hq.2.1; rw [hE0, mul_zero, zero_add] at hq1
    have hcomb : eval (a ∘ lowerInitSub 0) A110' * eval (a ∘ lowerInitSub 2) B2' *
        eval (upperProf P a 3) (g01 P) * (B1 * gL2 - B0 * ApL2) = 0 := by
      linear_combination ApL2 * hq1 - gL2 * hq.2.2
    have hB0_0 : B0 = 0 := by
      dsimp only [B0]; rw [hB0_eq, map_mul, eval_X, upperProf_eq_of_lt_eq P a 0 w13SubB e13V (by decide) (by decide), hae13, zero_mul]
    have hB1_val : B1 = eval (upperProf P a 0) (pderiv w03SubB (f01 P)) := by
      dsimp only [B1]; rw [← hB1_ez13, eval_evalZeroVar]
      refine congrArg (fun f ↦ eval f B1_p) (funext fun u ↦ ?_); by_cases hu : u = w13SubB
      · subst hu; rw [update_self, upperProf_eq_of_lt_eq P a 0 w13SubB e13V (by decide) (by decide), hae13]
      · simp [hu]
    rw [hB0_0, zero_mul, sub_zero, hB1_val] at hcomb
    have hfac : (eval (a ∘ lowerInitSub 0) A110' * eval (a ∘ lowerInitSub 2) B2' *
        eval (upperProf P a 0) (pderiv w03SubB (f01 P)) * gL2) * eval (upperProf P a 3) (g01 P) = 0 := by
      linear_combination hcomb
    exact (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hL0A' hL2B') (right_ne_zero_of_mul hcl0f)) (mul_ne_zero hw13 hL2g))
  exact hg01_zero

/-- **Subcase `4B-2` Steps 1–3 (`f₁₀ = 0, g₁₀ ≠ 0`):**
Proves `a₁₁₁,₀ = 0`, `f₀₁ ≠ 0`, `u₃, w₀₃ ∣ g₁₀, f₀₁`, `y₂ ∣ A₁,₁₀`, `g₀₁ = 0`, and `H_r = 0` (`r = 1, 2`). -/
theorem subcase_4B2_steps123 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf10 : f10 P = 0) (hg10 : g10 P ≠ 0) :
    a111_0 P = 0 ∧ f01 P ≠ 0 ∧ g01 P = 0 ∧
      evalZeroVar u3SubB (g10 P) = 0 ∧ evalZeroVar w03SubB (g10 P) = 0 ∧
      evalZeroVar u3SubB (f01 P) = 0 ∧ evalZeroVar w03SubB (f01 P) = 0 ∧
      evalZeroVar (w3Sub 2) (A110 P) = 0 ∧
      (∀ r : Fin 5, r = 1 ∨ r = 2 → ∀ a : InitialData 4 K,
        eval a (lowerA4 (polyFn P) 2) ≠ 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
        eval (upperProf P a 3) (B111 P) * eval (a ∘ lowerInitSub 3) (A011 P) * eval (upperProf P a r) (g10 P) +
          eval (upperProf P a 3) (A011 P) * eval (a ∘ lowerInitSub 3) (B111 P) * eval (upperProf P a r) (f01 P) = 0) := by
  obtain ⟨hHr, ha111_0, hf01_ne⟩ := subcase_4B2_step1 hz hf10 hg10
  obtain ⟨h4B2_2', hg10_u3, hg10_w03, hf01_u3, hf01_w03, _, hg01_w03⟩ :=
    subcase_4B2_step2 hz hf10 hg10 hf01_ne hHr
  obtain ⟨h4B2_4, hA110_y2⟩ := subcase_4B2_step3a hz hf10 hg10 hf01_ne hg10_w03 hg01_w03 hf01_w03
  have hg01_zero := subcase_4B2_step3b hz hf10 hg10 hf01_ne hf01_w03 h4B2_2' h4B2_4 hA110_y2
  refine ⟨ha111_0, hf01_ne, hg01_zero, hg10_u3, hg10_w03, hf01_u3, hf01_w03, hA110_y2, fun r hr a haA2 haA4 ↦ ?_⟩
  have h0 := hHr r hr a haA2 haA4
  rw [hg01_zero, map_zero, mul_zero, sub_zero] at h0
  linear_combination h0

end AllZeroHyp

end BranchIIbStep1B1

end
end IntegrableSystems.BHCC.GlobalO1LevelInf
