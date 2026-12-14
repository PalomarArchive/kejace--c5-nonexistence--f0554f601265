module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep1B3

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 2D (`Step1B4a`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of **Subcase `4B-4d` Steps 1–2**:
1. `AllZeroHyp.a111_0_eq_zero`: with `f₁₀ = g₁₀ = f₀₁ = g₀₁ = 0`, we have `a₁₁₁,₀ = 0`;
2. `AllZeroHyp.not_rename_u2ToU1_f11`: shared `u₂ ↦ u₁` triangular sweep kill for both Case 2a and Case 2b(ii);
3. `AllZeroHyp.Q1_1_cleared`: the `[e₀₂³]` identity `(Q1-1)`;
4. `AllZeroHyp.w23ToW13_W_y3_ne_zero`: `rename w23ToW13Sub (wronskianSub P (w3Sub 3)) ≠ 0`.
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

section BranchIIbStep1B4a

variable {K : Type*} [Field K]

/-- Direct-coordinate embedding of a `{y₀, y₁, y₂, y₃}`-free polynomial into upper face `r`. -/
def upperDirectEval (r : Fin 5) (Q : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  aeval (fun u : NonTop4 ↦
    if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
      (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K)
    else 0) Q

theorem eval_upperDirectEval {P : MvPolynomial (Vertex 4) K} (r : Fin 5) {Q : MvPolynomial NonTop4 K}
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars) (hQ3 : w3Sub 3 ∉ Q.vars)
    (a : InitialData 4 K) :
    eval a (upperDirectEval r Q) = eval (upperProf P a r) Q := by
  unfold upperDirectEval
  rw [eval_aeval_eq]
  refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
  have hw : Cube.weight (Fin.insertNth r true u.1) < 4 := by
    have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
        Cube.weight (Fin.insertNth r true x.1) < 4 := by fin_cases r <;> decide
    exact hc u (fun h ↦ hQ0 (h ▸ hu)) (fun h ↦ hQ1 (h ▸ hu)) (fun h ↦ hQ2 (h ▸ hu)) (fun h ↦ hQ3 (h ▸ hu))
  simp only [hw, ↓reduceDIte, eval_X, upperProf_of_lt P a r u hw]

theorem upperDirectEval_ne_zero [Infinite K] (r : Fin 5) {Q : MvPolynomial NonTop4 K} (hQne : Q ≠ 0)
    (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars) (hQ3 : w3Sub 3 ∉ Q.vars) :
    upperDirectEval r Q ≠ 0 := by
  intro h0
  obtain ⟨g, hg⟩ : ∃ g : NonTop4 → K, eval g Q ≠ 0 := by
    by_contra hall; push Not at hall; exact hQne (funext_zero_of_eval_zero hall)
  -- Define `a : InitialData 4 K` placing `g u` at `⟨insertNth r true u.1, hw⟩` (injective on `{u | hw}`!):
  have hrm_ne : ∀ (r : Fin 5) (x : InitialVertex 4), x.1 r = true → Fin.removeNth r x.1 ≠ top4V := by decide
  let a : InitialData 4 K := fun w ↦
    if h : w.1 r = true then g ⟨Fin.removeNth r w.1, hrm_ne r w h⟩ else 0
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, upperDirectEval, eval_aeval_eq] at hev
  apply hg
  rw [← hev]
  refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
  have hw : Cube.weight (Fin.insertNth r true u.1) < 4 := by
    have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
        Cube.weight (Fin.insertNth r true x.1) < 4 := by fin_cases r <;> decide
    exact hc u (fun h ↦ hQ0 (h ▸ hu)) (fun h ↦ hQ1 (h ▸ hu)) (fun h ↦ hQ2 (h ▸ hu)) (fun h ↦ hQ3 (h ▸ hu))
  simp only [hw, ↓reduceDIte, eval_X, a]
  have hbit : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4).1 r = true := by
    dsimp only; exact Fin.insertNth_apply_same (α := fun _ ↦ Bool) r true u.1
  rw [dif_pos hbit]
  congr 1; exact Subtype.ext (by simp)

/-- If `F, G` have degree `≤ 1` in `v` and `pairWronskian F G v = 0`, then
`F * evalZeroVar v G = G * evalZeroVar v F`. -/
theorem mul_evalZeroVar_eq_of_pairWronskian_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F G : MvPolynomial σ K} {v : σ}
    (hFd : F.degreeOf v ≤ 1) (hGd : G.degreeOf v ≤ 1) (hW : pairWronskian F G v = 0) :
    F * evalZeroVar v G = G * evalZeroVar v F := by
  unfold pairWronskian at hW
  have hFd_eq := eq_X_mul_pderiv_add_evalZeroVar hFd
  have hGd_eq := eq_X_mul_pderiv_add_evalZeroVar hGd
  linear_combination X v * hW - F * hGd_eq + G * hFd_eq

/-- Collapse `w₁₂ ↦ w₀₂` on `NonTop4` (induced on `L₀` by `v_A ↦ v_B`). -/
def w12ToW02Sub (u : NonTop4) : NonTop4 :=
  if u = w12SubB then w02SubB else u

/-- Collapse `v_A = (0,0,1,1,0) ↦ v_B = (0,1,0,1,0)` on `InitialVertex 4`. -/
def vAToVBInit (w : InitialVertex 4) : InitialVertex 4 :=
  if w = vAV then vBV else w

/-- Collapse `e₁₄ ↦ e₂₄` on `InitialVertex 4` (for `(AZ2-4d')` step 3). -/
def e14ToE24Init (w : InitialVertex 4) : InitialVertex 4 :=
  if w = e14V then e24V else w

theorem vAToVBInit_comp_lowerInitSub_0 :
    ∀ u : NonTop4, vAToVBInit (lowerInitSub 0 u) = lowerInitSub 0 (w12ToW02Sub u) := by decide

theorem vAToVBInit_comp_lowerInitSub_4 :
    ∀ u : NonTop4, vAToVBInit (lowerInitSub 4 u) = lowerInitSub 4 (w23ToW13Sub u) := by decide

theorem vAToVBInit_lower1_inj : Injective (vAToVBInit ∘ lowerInitSub 1) := by decide

theorem vAToVBInit_lower2_inj : Injective (vAToVBInit ∘ lowerInitSub 2) := by decide

namespace AllZeroHyp

/-- **Subcase `4B-4d` preamble:** With `f₁₀ = g₁₀ = f₀₁ = g₀₁ = 0`, we have `A011 = w₁₃ y₂ g₁₁`,
`B111 = w₁₃ y₂ f₁₁`, `g₁₁ ≠ 0`, `f₁₁ ≠ 0`, and `a₁₁₁,₀ = 0`. -/
theorem a111_0_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    a111_0 P = 0 := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  let G := clearedUpperEval P 2 (B111 P) * rename (lowerInitSub 2) (A011 P) * rename (lowerInitSub 0) (B111 P)
  have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (clearedUpperEval_ne_zero hz.cand 2 hz.B111_deg hz.B111_ne)
    (rename_lowerInitSub_ne_zero 2 hz.A011_ne)) (rename_lowerInitSub_ne_zero 0 hz.B111_ne)
  refine eq_zero_of_eval_upperProf_zero hz.cand 3 (a111_0 P) G hG fun a haG haA ↦ ?_
  simp only [G, map_mul, eval_rename, mul_ne_zero_iff] at haG
  obtain ⟨⟨hcl2B, hL2A⟩, hL0B⟩ := haG
  rw [eval_clearedUpperEval 2 hz.B111_deg a (fun k _ ↦ haA k)] at hcl2B
  have h0 := hz.hEq3_of_A34 a (haA 3) (haA 4)
  rw [hz.f10_eq_zero, hz.g10_eq_zero, hz.f01_eq_zero, hz.g01_eq_zero] at h0
  simp only [map_zero, mul_zero, sub_zero, zero_sub, mul_neg, neg_eq_zero] at h0
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (right_ne_zero_of_mul hcl2B))).resolve_left
    (mul_ne_zero hL2A hL0B)

/-- Helper decompositions under `AllZeroHyp P` (since `f00 = g00 = f10 = g10 = f01 = g01 = 0`). -/
theorem A011_B111_eq_4B4d [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    A011 P = X w13SubB * X (w3Sub 2) * g11 P ∧ B111 P = X w13SubB * X (w3Sub 2) * f11 P ∧
      g11 P ≠ 0 ∧ f11 P ≠ 0 := by
  have hA : A011 P = X w13SubB * X (w3Sub 2) * g11 P := by
    have h1 := decomp_w13_y2 (A011 P) hz.A011_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (A011 P)) = g00 P from rfl, hz.g00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (A011 P)) = g10 P from rfl, hz.g10_eq_zero,
      show evalZeroVar w13SubB (pderiv (w3Sub 2) (A011 P)) = g01 P from rfl, hz.g01_eq_zero] at h1
    linear_combination h1
  have hB : B111 P = X w13SubB * X (w3Sub 2) * f11 P := by
    have h1 := decomp_w13_y2 (B111 P) hz.B111_deg
    rw [show evalZeroVar w13SubB (evalZeroVar (w3Sub 2) (B111 P)) = f00 P from rfl, hz.f00_eq_zero,
      show evalZeroVar (w3Sub 2) (pderiv w13SubB (B111 P)) = f10 P from rfl, hz.f10_eq_zero,
      show evalZeroVar w13SubB (pderiv (w3Sub 2) (B111 P)) = f01 P from rfl, hz.f01_eq_zero] at h1
    linear_combination h1
  exact ⟨hA, hB, fun h0 ↦ hz.A011_ne (by rw [hA, h0, mul_zero]), fun h0 ↦ hz.B111_ne (by rw [hB, h0, mul_zero])⟩

set_option maxHeartbeats 1600000 in
/-- **Shared `u₂ ↦ u₁` triangular sweep kill for Subcase `4B-4d` (Case 2a and Case 2b(ii)):**
Under `AllZeroHyp P`, we CANNOT have `rename u2ToU1Sub (f11 P) = 0`. -/
theorem not_rename_u2ToU1_f11 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf11_u2 : rename u2ToU1Sub (f11 P) = 0) : False := by
  have hMA := hz.cand.multiAffine
  obtain ⟨hA011_eq, hB111_eq, hg11_ne, hf11_ne⟩ := hz.A011_B111_eq_4B4d
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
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
  have hB_u2 : rename u2ToU1Sub (topBSub P) = 0 := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq]; simp only [map_mul, hf11_u2, mul_zero]
  have hf11_pd_ne : pderiv u2SubB (f11 P) ≠ 0 := by
    intro h0
    have hsub : f11 P = rename u2ToU1Sub (f11 P) + (X u2SubB - X u1SubB) * pderiv u2SubB (f11 P) := by
      apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro g
      have h1 := eval_update_linear (hf11_deg u2SubB) g (g u2SubB); rw [update_eq_self] at h1
      have h2 := eval_update_linear (hf11_deg u2SubB) g (g u1SubB)
      have hren : eval g (rename u2ToU1Sub (f11 P)) = eval (update g u2SubB (g u1SubB)) (f11 P) := by
        rw [eval_rename]
        exact eval_eq_of_eq_on_vars fun u _ ↦ by
          dsimp only [Function.comp_apply]; by_cases hu : u = u2SubB <;> simp [u2ToU1Sub, hu]
      simp only [map_sub, map_add, map_mul, eval_X, hren]; linear_combination h1 - h2
    rw [hf11_u2, h0, mul_zero, add_zero] at hsub; exact hf11_ne hsub
  have hpdB_eq : pderiv u2SubB (topBSub P) =
      X (w3Sub 0) * X w23SubB * X (w3Sub 1) * X w13SubB * X (w3Sub 2) * pderiv u2SubB (f11 P) := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq]
    simp only [Derivation.leibniz,
      pderiv_X_of_ne (by decide : w3Sub 0 ≠ u2SubB), pderiv_X_of_ne (by decide : w23SubB ≠ u2SubB),
      pderiv_X_of_ne (by decide : w3Sub 1 ≠ u2SubB), pderiv_X_of_ne (by decide : w13SubB ≠ u2SubB),
      pderiv_X_of_ne (by decide : w3Sub 2 ≠ u2SubB)]; ring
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
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f Q) (funext u2ToU1Init_comp_lowerInitSub_3)
  have hren_L0_eq (Q : MvPolynomial NonTop4 K) :
      rename (u2ToU1Init ∘ lowerInitSub 0) Q = rename (lowerInitSub 0) (rename w13ToW03Sub Q) := by
    rw [rename_rename]
    exact congrArg (fun f ↦ rename f Q) (funext u2ToU1Init_comp_lowerInitSub_0)
  have hren_w23_fix (Q : MvPolynomial NonTop4 K) (hQ : w23SubB ∉ Q.vars) : rename w23ToW13Sub Q = Q := by
    simpa using (rename_eq_of_eq_on_vars (f := Q) (g₁ := w23ToW13Sub) (g₂ := id) fun u hu ↦ by
      simp [w23ToW13Sub, show u ≠ w23SubB from fun h ↦ hQ (h ▸ hu)])
  have hren_w13_fix (Q : MvPolynomial NonTop4 K) (hQ : w13SubB ∉ Q.vars) : rename w13ToW03Sub Q = Q := by
    simpa using (rename_eq_of_eq_on_vars (f := Q) (g₁ := w13ToW03Sub) (g₂ := id) fun u hu ↦ by
      simp [w13ToW03Sub, show u ≠ w13SubB from fun h ↦ hQ (h ▸ hu)])
  have hnotMem_rename {σ τ : Type} [DecidableEq σ] [DecidableEq τ] (f : σ → τ)
      (Q : MvPolynomial σ K) (y : τ) (h : ∀ x ∈ Q.vars, f x ≠ y) : y ∉ (rename f Q).vars := by
    intro hy; obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp (vars_rename f Q hy); exact h x hx hfx
  have hL3A_ne : rename u2ToU1Init (lowerA4 (polyFn P) 3) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA, rename_rename, hren_L3_eq]
    refine rename_lowerInitSub_ne_zero 3 fun h0 ↦ ?_
    have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
    rw [hz.A_eq, hz.A0_eq, hA011_eq] at h1
    simp only [map_zero, map_add, map_mul, rename_X,
      show w23ToW13Sub w23SubB = w13SubB by decide, show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide,
      show w23ToW13Sub w13SubB = w13SubB by decide, show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide,
      show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide, hren_w23_fix (g11 P) hg11_dead.2.2.2.1,
      evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
      evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), evalZeroVar_eq_self_of_notMem hg11_dead.1] at h1
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hg11_ne) h1
  have hL3B_ne : rename u2ToU1Init (lowerB4 (polyFn P) 3) ≠ 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename, hren_L3_eq, hz.B_eq, hz.B1_eq, hB111_eq]
    refine rename_lowerInitSub_ne_zero 3 ?_
    simp only [map_mul, rename_X, show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide, show w23ToW13Sub w23SubB = w13SubB by decide,
      show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide, show w23ToW13Sub w13SubB = w13SubB by decide,
      show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide, hren_w23_fix (f11 P) hf11_dead.2.2.2.1]
    exact mul_ne_zero (MvPolynomial.X_ne_zero _)
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
        (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hf11_ne))
  have hL0A_ne : rename u2ToU1Init (lowerA4 (polyFn P) 0) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA, rename_rename, hren_L0_eq]
    refine rename_lowerInitSub_ne_zero 0 fun h0 ↦ ?_
    have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
    rw [hz.A_eq, hz.A0_eq, hA011_eq] at h1
    simp only [map_zero, map_add, map_mul, rename_X,
      show w13ToW03Sub w23SubB = w23SubB by decide, show w13ToW03Sub (w3Sub 1) = w3Sub 1 by decide,
      show w13ToW03Sub w13SubB = w03SubB by decide, show w13ToW03Sub (w3Sub 2) = w3Sub 2 by decide,
      show w13ToW03Sub (w3Sub 0) = w3Sub 0 by decide, hren_w13_fix (g11 P) hg11_dead.2.2.2.2,
      evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
      evalZeroVar_X_of_ne (by decide : w03SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
      evalZeroVar_eq_self_of_notMem hg11_dead.1] at h1
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hg11_ne) h1
  have hL0B_ne : rename u2ToU1Init (lowerB4 (polyFn P) 0) ≠ 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename, hren_L0_eq, hz.B_eq, hz.B1_eq, hB111_eq]
    refine rename_lowerInitSub_ne_zero 0 ?_
    simp only [map_mul, rename_X, show w13ToW03Sub (w3Sub 0) = w3Sub 0 by decide, show w13ToW03Sub w23SubB = w23SubB by decide,
      show w13ToW03Sub (w3Sub 1) = w3Sub 1 by decide, show w13ToW03Sub w13SubB = w03SubB by decide,
      show w13ToW03Sub (w3Sub 2) = w3Sub 2 by decide, hren_w13_fix (f11 P) hf11_dead.2.2.2.2]
    exact mul_ne_zero (MvPolynomial.X_ne_zero _)
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
        (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hf11_ne))
  have hL3W_ne : rename (u2ToU1Init ∘ lowerInitSub 3) (wronskianSub P u2SubB) ≠ 0 := by
    rw [wronskianSub_u2_of_rename_u2ToU1_eq_zero hMA hB_u2, hren_L3_eq, map_neg, map_mul]
    refine rename_lowerInitSub_ne_zero 3 (neg_ne_zero.mpr (mul_ne_zero ?_ ?_))
    · rw [hpdB_eq]; simp only [map_mul, rename_X, show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide,
        show w23ToW13Sub w23SubB = w13SubB by decide, show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide,
        show w23ToW13Sub w13SubB = w13SubB by decide, show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide,
        hren_w23_fix (pderiv u2SubB (f11 P)) (notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.1)]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
        (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) hf11_pd_ne
    · intro h0; have h1 := congrArg (rename s1Collapse4) h0
      rw [map_zero, rename_rename, rename_rename,
        show (s1Collapse4 ∘ w23ToW13Sub) ∘ u2ToU1Sub = s1Collapse4 from funext s1Collapse4_comp_w23ToW13_u2ToU1] at h1
      exact hz.hAs1 h1
  have hcol_eq (a : InitialData 4 K) (r : Fin 5) : collapseUpperProf P u2ToU1Init a r = upperProf P (a ∘ u2ToU1Init) r := by
    ext u; rw [collapseUpperProf_eq_sweepProf, upperProf, collapseUpperProf_eq_sweepProf]
    unfold sweepProf; split_ifs
    · rfl
    · unfold lowerZ; simp only [Function.comp_id, eval_rename]
  have hU4_ren (a : InitialData 4 K) (Q : MvPolynomial NonTop4 K) :
      eval (upperProf P (a ∘ u2ToU1Init) 4) Q = eval (upperProf P (a ∘ u2ToU1Init) 4) (rename u2ToU1Sub Q) := by
    rw [eval_rename]; refine eval_eq_of_eq_on_vars fun u _ ↦ ?_; dsimp only [Function.comp_apply]
    by_cases hu : u = u2SubB
    · subst hu; simp only [u2ToU1Sub, ↓reduceIte]
      rw [upperProf_eq_of_lt_eq P (a ∘ u2ToU1Init) 4 u2SubB w23_3V (by decide) (by decide),
        upperProf_eq_of_lt_eq P (a ∘ u2ToU1Init) 4 u1SubB w13_3V (by decide) (by decide)]
      simp [u2ToU1Init]
    · simp [u2ToU1Sub, hu]
  let u0w23V : InitialVertex 4 := ⟨Fin.insertNth 0 true w23SubB.1, by decide⟩
  let u0w13V : InitialVertex 4 := ⟨Fin.insertNth 0 true w13SubB.1, by decide⟩
  let G_base : MvPolynomial (InitialVertex 4) K :=
    rename u2ToU1Init (lowerA4 (polyFn P) 0) * rename u2ToU1Init (lowerA4 (polyFn P) 1) *
    rename u2ToU1Init (lowerA4 (polyFn P) 2) * rename u2ToU1Init (lowerA4 (polyFn P) 3) *
    rename u2ToU1Init (lowerA4 (polyFn P) 4) *
    rename u2ToU1Init (lowerB4 (polyFn P) 0) * rename u2ToU1Init (lowerB4 (polyFn P) 1) *
    rename u2ToU1Init (lowerB4 (polyFn P) 2) * rename u2ToU1Init (lowerB4 (polyFn P) 3) *
    X u0w23V * X u0w13V * clearedUpperEval4 P 0 (f11 P)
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
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hL0A_ne hL1A) hL2A) hL3A_ne) hL4A) hL0B_ne) hL1B) hL2B) hL3B_ne)
      (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
      (clearedUpperEval4_ne_zero hz.cand (by decide : (0 : Fin 5) ≠ 4) hf11_deg hf11_ne hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1)
  have hA4_van (a : InitialData 4 K) (ha : eval a G_base ≠ 0) :
      eval (upperProf P (a ∘ u2ToU1Init) 4) (topASub P) = 0 ∧ lowerZ P id (a ∘ u2ToU1Init) 0 ≠ 0 := by
    simp only [G_base, map_mul, eval_rename, eval_X, mul_ne_zero_iff] at ha
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hA2⟩, hA3⟩, hA4⟩, hB0⟩, hB1⟩, hB2⟩, hB3⟩, hw23⟩, hw13⟩, hcl0⟩ := ha
    have haA : ∀ m : Fin 5, eval (a ∘ u2ToU1Init) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
      · exact hA0
      · exact hA1
      · exact hA2
      · exact hA3
      · exact hA4
    have hZ_ne (m : Fin 5) (hBm : eval (a ∘ u2ToU1Init) (lowerB4 (polyFn P) m) ≠ 0) : lowerZ P id (a ∘ u2ToU1Init) m ≠ 0 := by
      unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hBm) (haA m)
    have hL4_eq : (a ∘ u2ToU1Init) ∘ lowerInitSub 4 = a ∘ lowerInitSub 4 :=
      funext fun u ↦ congrArg a (u2ToU1Init_comp_lowerInitSub_4 u)
    have haA4_plain : eval a (lowerA4 (polyFn P) 4) ≠ 0 := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, ← hL4_eq]; simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hA4
    rw [eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 a haA4_plain] at hcl0
    have hU0_f11_eq : eval (upperProf P (a ∘ u2ToU1Init) 0) (f11 P) = eval (upperProf P a 0) (f11 P) := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hu3 : u = w3Sub 3
      · subst hu3
        rw [← show upSlot 0 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide), upperProf_upSlot P _ (by decide)]
        unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, hL4_eq]
      · have hw_lt : Cube.weight (Fin.insertNth 0 true u.1) < 4 := by
          have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
              Cube.weight (Fin.insertNth 0 true x.1) < 4 := by decide
          exact hc u (fun h ↦ hf11_dead.1 (h ▸ hu)) (fun h ↦ hf11_dead.2.1 (h ▸ hu)) (fun h ↦ hf11_dead.2.2.1 (h ▸ hu)) hu3
        rw [upperProf_of_lt P _ 0 u hw_lt, upperProf_of_lt P _ 0 u hw_lt]
        exact congrArg a (u2ToU1Init_upper0_fix u hw_lt)
    have hBU0_ne : eval (upperProf P (a ∘ u2ToU1Init) 0) (topBSub P) ≠ 0 := by
      rw [hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [map_mul, eval_X, ← show upSlot 0 1 = w3Sub 0 by decide, ← show upSlot 0 2 = w3Sub 1 by decide,
        ← show upSlot 0 3 = w3Sub 2 by decide, upperProf_upSlot P _ (by decide : (1 : Fin 5) ≠ 0),
        upperProf_upSlot P _ (by decide : (2 : Fin 5) ≠ 0), upperProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 0),
        upperProf_eq_of_lt_eq P _ 0 w23SubB u0w23V (by decide) rfl,
        upperProf_eq_of_lt_eq P _ 0 w13SubB u0w13V (by decide) rfl, hU0_f11_eq]
      rw [show (a ∘ u2ToU1Init) u0w23V = a u0w23V from congrArg a (u2ToU1Init_upper0_fix w23SubB (by decide)),
        show (a ∘ u2ToU1Init) u0w13V = a u0w13V from congrArg a (u2ToU1Init_upper0_fix w13SubB (by decide))]
      exact mul_ne_zero (hZ_ne 1 hB1)
        (mul_ne_zero (mul_ne_zero hw23 (hZ_ne 2 hB2))
          (mul_ne_zero (mul_ne_zero hw13 (hZ_ne 3 hB3)) (right_ne_zero_of_mul hcl0)))
    have hBU4_0 : eval (upperProf P (a ∘ u2ToU1Init) 4) (topBSub P) = 0 := by rw [hU4_ren a (topBSub P), hB_u2, map_zero]
    have hcr := cross_upperProf hz.cand (a ∘ u2ToU1Init) 4 0 haA
    rw [hBU4_0, zero_mul] at hcr
    exact ⟨(mul_eq_zero.mp hcr.symm).resolve_left hBU0_ne, hZ_ne 0 hB0⟩
  have hcontra (hA_u2 : rename u2ToU1Sub (topASub P) = 0) : False := by
    have h0 := congrArg (rename s1Collapse4) hA_u2
    rw [map_zero, rename_rename, show s1Collapse4 ∘ u2ToU1Sub = s1Collapse4 from funext s1Collapse4_comp_u2ToU1Sub] at h0
    exact hz.hAs1 h0
  by_cases hg11_u2 : rename u2ToU1Sub (g11 P) = 0
  · have hA0_u2 : rename u2ToU1Sub (A0 P) = 0 := by rw [hz.A0_eq, hA011_eq]; simp only [map_mul, hg11_u2, mul_zero]
    let k5a : Fin 3 → Fin 5 := ![2, 3, 1]
    let v5a : Fin 3 → InitialVertex 4 := ![e24V, lowerInitSub 3 u2SubB, e14V]
    have hM5a : G_base * (∏ j : Fin 3, rename u2ToU1Init (lowerA4 (polyFn P) (k5a j))) *
        (∏ j : Fin 3, lowerNC P u2ToU1Init (k5a j) (v5a j) (0 : K) (1 : K)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hG_base_ne ?_) ?_
      · rw [Finset.prod_ne_zero_iff]; intro j _; fin_cases j
        · rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (topASub_ne_zero_of_allDeg hz.cand)
        · exact hL3A_ne
        · rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 1 _ (Or.inl rfl) (topASub_ne_zero_of_allDeg hz.cand)
      · rw [Finset.prod_ne_zero_iff]; intro j _; fin_cases j
        · change lowerNC P u2ToU1Init 2 e24V 0 1 ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 2 e24V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hMA (w3Sub 3))
        · change lowerNC P u2ToU1Init 3 (lowerInitSub 3 u2SubB) 0 1 ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 3 (lowerInitSub 3 u2SubB) u2SubB (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hL3W_ne
        · change lowerNC P u2ToU1Init 1 e14V 0 1 ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 1 e14V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hcomp_L_ne 1 _ (Or.inl rfl) (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hMA (w3Sub 3))
    have hA1_u2 : rename u2ToU1Sub (A1 P) = 0 :=
      rename_eq_zero_of_sweepN_collapse hMA u2ToU1Init 4 k5a (by decide) (by decide) v5a
        (by decide) (by decide) u2ToU1Sub u2ToU1Init_upper4_fac u2ToU1Init_upper4_fix
        G_base (fun _ ↦ 0) (fun _ ↦ 1) hM5a (A1 P)
        (fun m hm4 hmk g val ↦ by
          have hm0 : m = 0 := by
            have hc : ∀ x : Fin 5, x ≠ 4 → x ≠ 2 → x ≠ 3 → x ≠ 1 → x = 0 := by decide
            exact hc m hm4 (fun h ↦ hmk 0 h.symm) (fun h ↦ hmk 1 h.symm) (fun h ↦ hmk 2 h.symm)
          subst hm0; rw [show upSlot 4 0 = w3Sub 0 by decide]
          exact eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) g val)
        (fun a haG _ ↦ by
          rw [hcol_eq a 4]; obtain ⟨hAU4, hZ0⟩ := hA4_van a haG
          rw [hz.A_eq, map_add, map_mul, eval_X, hU4_ren a (A0 P), hA0_u2, map_zero, zero_add,
            ← show upSlot 4 0 = w3Sub 0 by decide, upperProf_upSlot P _ (by decide : (0 : Fin 5) ≠ 4)] at hAU4
          exact (mul_eq_zero.mp hAU4).resolve_left hZ0)
    exact hcontra (by rw [hz.A_eq, map_add, map_mul, hA0_u2, hA1_u2, mul_zero, add_zero])
  · have hL0W_ne : rename (u2ToU1Init ∘ lowerInitSub 0) (wronskianSub P u2SubB) ≠ 0 := by
      rw [wronskianSub_u2_of_rename_u2ToU1_eq_zero hMA hB_u2, hren_L0_eq, map_neg, map_mul]
      refine rename_lowerInitSub_ne_zero 0 (neg_ne_zero.mpr (mul_ne_zero ?_ ?_))
      · rw [hpdB_eq]; simp only [map_mul, rename_X, show w13ToW03Sub (w3Sub 0) = w3Sub 0 by decide,
          show w13ToW03Sub w23SubB = w23SubB by decide, show w13ToW03Sub (w3Sub 1) = w3Sub 1 by decide,
          show w13ToW03Sub w13SubB = w03SubB by decide, show w13ToW03Sub (w3Sub 2) = w3Sub 2 by decide,
          hren_w13_fix (pderiv u2SubB (f11 P)) (notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.2)]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
          (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) hf11_pd_ne
      · intro h0; have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
        have hw13_g11_u2 : w13SubB ∉ (rename u2ToU1Sub (g11 P)).vars :=
          hnotMem_rename u2ToU1Sub _ w13SubB fun x hx heq ↦
            hg11_dead.2.2.2.2 (((by decide : ∀ y : NonTop4, u2ToU1Sub y = w13SubB → y = w13SubB) x heq) ▸ hx)
        rw [hz.A_eq, hz.A0_eq, hA011_eq] at h1
        simp only [map_zero, map_add, map_mul, rename_X,
          show u2ToU1Sub w23SubB = w23SubB by decide, show u2ToU1Sub (w3Sub 1) = w3Sub 1 by decide,
          show u2ToU1Sub w13SubB = w13SubB by decide, show u2ToU1Sub (w3Sub 2) = w3Sub 2 by decide,
          show u2ToU1Sub (w3Sub 0) = w3Sub 0 by decide,
          show w13ToW03Sub w23SubB = w23SubB by decide, show w13ToW03Sub (w3Sub 1) = w3Sub 1 by decide,
          show w13ToW03Sub w13SubB = w03SubB by decide, show w13ToW03Sub (w3Sub 2) = w3Sub 2 by decide,
          show w13ToW03Sub (w3Sub 0) = w3Sub 0 by decide,
          hren_w13_fix (rename u2ToU1Sub (g11 P)) hw13_g11_u2, evalZeroVar_X_self, zero_mul, add_zero,
          evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
          evalZeroVar_X_of_ne (by decide : w03SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
          evalZeroVar_eq_self_of_notMem (hnotMem_rename u2ToU1Sub _ (w3Sub 0) fun x hx heq ↦
            hg11_dead.1 (((by decide : ∀ y : NonTop4, u2ToU1Sub y = w3Sub 0 → y = w3Sub 0) x heq) ▸ hx))] at h1
        exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
          (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) hg11_u2) h1
    let k5b : Fin 4 → Fin 5 := ![3, 0, 1, 2]
    let v5b : Fin 4 → InitialVertex 4 := ![lowerInitSub 3 u2SubB, lowerInitSub 0 u2SubB, e14V, e24V]
    have hM5b : G_base * (∏ j : Fin 4, rename u2ToU1Init (lowerA4 (polyFn P) (k5b j))) *
        (∏ j : Fin 4, lowerNC P u2ToU1Init (k5b j) (v5b j) (0 : K) (1 : K)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero hG_base_ne ?_) ?_
      · rw [Finset.prod_ne_zero_iff]; intro j _; fin_cases j
        · exact hL3A_ne
        · exact hL0A_ne
        · rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 1 _ (Or.inl rfl) (topASub_ne_zero_of_allDeg hz.cand)
        · rw [lowerA4_eq_rename_topASub hMA, rename_rename]; exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (topASub_ne_zero_of_allDeg hz.cand)
      · rw [Finset.prod_ne_zero_iff]; intro j _; fin_cases j
        · change lowerNC P u2ToU1Init 3 (lowerInitSub 3 u2SubB) 0 1 ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 3 (lowerInitSub 3 u2SubB) u2SubB (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hL3W_ne
        · change lowerNC P u2ToU1Init 0 (lowerInitSub 0 u2SubB) 0 1 ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 0 (lowerInitSub 0 u2SubB) u2SubB (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hL0W_ne
        · change lowerNC P u2ToU1Init 1 e14V 0 1 ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 1 e14V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hcomp_L_ne 1 _ (Or.inl rfl) (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hMA (w3Sub 3))
        · change lowerNC P u2ToU1Init 2 e24V 0 1 ≠ 0
          rw [lowerNC_eq hMA u2ToU1Init 2 e24V (w3Sub 3) (by decide) 0 1, sub_zero, map_one, one_mul]
          exact hcomp_L_ne 2 _ (Or.inr (Or.inl rfl)) (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hMA (w3Sub 3))
    exact hcontra (rename_eq_zero_of_sweepN_collapse hMA u2ToU1Init 4 k5b (by decide) (by decide) v5b
      (by decide) (by decide) u2ToU1Sub u2ToU1Init_upper4_fac u2ToU1Init_upper4_fix
      G_base (fun _ ↦ 0) (fun _ ↦ 1) hM5b (topASub P)
      (fun m hm4 hmk _ _ ↦ by
        exfalso; have hc : ∀ x : Fin 5, x ≠ 4 → x ≠ 3 → x ≠ 0 → x ≠ 1 → x ≠ 2 → False := by decide
        exact hc m hm4 (fun h ↦ hmk 0 h.symm) (fun h ↦ hmk 1 h.symm) (fun h ↦ hmk 2 h.symm) (fun h ↦ hmk 3 h.symm))
      (fun a haG _ ↦ by rw [hcol_eq a 4]; exact (hA4_van a haG).1))

set_option maxHeartbeats 2400000 in
/-- **Subcase `4B-4d` Step 1 (`(Q1-1)`):** Extracts `[e₀₂³]` of `B(U₂) A(U₃) - B(U₃) A(U₂) = 0`. -/
theorem Q1_1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
    eval (a ∘ lowerInitSub 0) (A110 P) * lowerZ P id a 1 * a e01V * eval (a ∘ lowerInitSub 2) (f11 P) *
      (eval (upperProf P a 3) (f11 P) * eval (upperProf P a 2) (g11 P) -
        eval (upperProf P a 2) (f11 P) * eval (upperProf P a 3) (g11 P)) +
    a e03V * a w23_3V * eval (a ∘ lowerInitSub 0) (f11 P) * eval (upperProf P a 2) (f11 P) *
      (eval (a ∘ lowerInitSub 2) (f11 P) *
        (a e01V * eval (upperProf P a 3) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A110 P))) +
          lowerZ P id a 1 * eval (upperProf P a 3) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A101 P))) +
          a e01V * lowerZ P id a 1 * eval (upperProf P a 3) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A111 P)))) -
       eval (a ∘ lowerInitSub 2) (g11 P) *
        (a e01V * eval (upperProf P a 3) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A110 P))) +
          lowerZ P id a 1 * eval (upperProf P a 3) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A101 P))) +
          a e01V * lowerZ P id a 1 * eval (upperProf P a 3) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A111 P))))) = 0 := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  obtain ⟨hA011_eq, hB111_eq, hg11_ne, hf11_ne⟩ := hz.A011_B111_eq_4B4d
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
  have ha111_0 := hz.a111_0_eq_zero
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
  -- Prove the `[e02V^3]` expansion at generic `b`, then lift via `clearedUpperEval4 P 2/3` and `lowerA4 1` to ALL `a`!
  have hcoeff3 (b : InitialData 4 K) (hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0) :
      -(b w23_3V * b w13_3V * lowerZ P id b 1 * lowerZ P id b 3 * (b e01V)^3 * (b e03V)^2 * b e12V * b e23V *
        eval (b ∘ lowerInitSub 0) (f11 P) * (b w0V)^3) *
      (eval (b ∘ lowerInitSub 0) (A110 P) * lowerZ P id b 1 * b e01V * eval (b ∘ lowerInitSub 2) (f11 P) *
        (eval (upperProf P b 3) (f11 P) * eval (upperProf P b 2) (g11 P) -
          eval (upperProf P b 2) (f11 P) * eval (upperProf P b 3) (g11 P)) +
       b e03V * b w23_3V * eval (b ∘ lowerInitSub 0) (f11 P) * eval (upperProf P b 2) (f11 P) *
        (eval (b ∘ lowerInitSub 2) (f11 P) *
          (b e01V * eval (upperProf P b 3) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A110 P))) +
            lowerZ P id b 1 * eval (upperProf P b 3) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A101 P))) +
            b e01V * lowerZ P id b 1 * eval (upperProf P b 3) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A111 P)))) -
         eval (b ∘ lowerInitSub 2) (g11 P) *
          (b e01V * eval (upperProf P b 3) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A110 P))) +
            lowerZ P id b 1 * eval (upperProf P b 3) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A101 P))) +
            b e01V * lowerZ P id b 1 * eval (upperProf P b 3) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A111 P)))))) = 0 := by
    have hdec_A (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
        (h00 : evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q) = 0) :
        Q = X w13SubB * evalZeroVar (w3Sub 2) (pderiv w13SubB Q) +
          X (w3Sub 2) * evalZeroVar w13SubB (pderiv (w3Sub 2) Q) +
          X w13SubB * X (w3Sub 2) * pderiv w13SubB (pderiv (w3Sub 2) Q) := by
      have h1 := decomp_w13_y2 Q hQd; rw [h00, zero_add] at h1; exact h1
    set z1 := lowerZ P id b 1
    set z3 := lowerZ P id b 3
    set g11_0 := eval (b ∘ lowerInitSub 0) (g11 P)
    set f11_0 := eval (b ∘ lowerInitSub 0) (f11 P)
    set A110_0 := eval (b ∘ lowerInitSub 0) (A110 P)
    set A101_0 := eval (b ∘ lowerInitSub 0) (A101 P)
    set A111_0 := eval (b ∘ lowerInitSub 0) (A111 P)
    set g11_2 := eval (b ∘ lowerInitSub 2) (g11 P)
    set f11_2 := eval (b ∘ lowerInitSub 2) (f11 P)
    set A1_2 := eval (b ∘ lowerInitSub 2) (A1 P)
    set g11_U2 := eval (upperProf P b 2) (g11 P)
    set f11_U2 := eval (upperProf P b 2) (f11 P)
    set A1_U2 := eval (upperProf P b 2) (A1 P)
    set g11_U3 := eval (upperProf P b 3) (g11 P)
    set f11_U3 := eval (upperProf P b 3) (f11 P)
    set a110_10 := eval (upperProf P b 3) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A110 P)))
    set a110_01 := eval (upperProf P b 3) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A110 P)))
    set a110_11 := eval (upperProf P b 3) (pderiv w13SubB (pderiv (w3Sub 2) (A110 P)))
    set a101_10 := eval (upperProf P b 3) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A101 P)))
    set a101_01 := eval (upperProf P b 3) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A101 P)))
    set a101_11 := eval (upperProf P b 3) (pderiv w13SubB (pderiv (w3Sub 2) (A101 P)))
    set a111_10 := eval (upperProf P b 3) (evalZeroVar (w3Sub 2) (pderiv w13SubB (A111 P)))
    set a111_01 := eval (upperProf P b 3) (evalZeroVar w13SubB (pderiv (w3Sub 2) (A111 P)))
    set a111_11 := eval (upperProf P b 3) (pderiv w13SubB (pderiv (w3Sub 2) (A111 P)))
    let pAL0 : Polynomial K := Polynomial.C (b e01V * b w0V * A110_0) +
      Polynomial.C (b w0V * b w23_3V * b e03V * g11_0 + b e01V * (A101_0 + b w0V * A111_0)) * Polynomial.X
    let pBL0 : Polynomial K := Polynomial.C (b e01V * b w0V * b w23_3V * b e03V * f11_0) * Polynomial.X
    let pAL2 : Polynomial K := Polynomial.C (b w0V * b e12V * b w13_3V * b e23V * g11_2) + Polynomial.C A1_2 * Polynomial.X
    let pBL2 : Polynomial K := Polynomial.C (b w0V * b e12V * b w13_3V * b e23V * f11_2) * Polynomial.X
    let pBU2 : Polynomial K := -pBL0 * Polynomial.C (b e01V * z1 * b e03V * z3 * f11_U2)
    let pAU2 : Polynomial K := pAL0 * Polynomial.C (b e01V * z1 * b e03V * z3 * g11_U2) - pBL0 * Polynomial.C A1_U2
    let pBU3 : Polynomial K := pBL0 * pBL2 * Polynomial.C (b e01V * z1 * f11_U3) * Polynomial.X
    let pAU3 : Polynomial K := -pAL0 * pBL2 * Polynomial.C (b e01V * z1 * g11_U3) * Polynomial.X -
      pBL0 * pAL2 * Polynomial.C (b e01V * a110_10 + z1 * a101_10 + b e01V * z1 * a111_10) * Polynomial.X +
      pBL0 * pBL2 * (Polynomial.C (b e01V * a110_01 + z1 * a101_01 + b e01V * z1 * a111_01) +
        Polynomial.C (b e01V * a110_11 + z1 * a101_11 + b e01V * z1 * a111_11) * Polynomial.X)
    let P_t : Polynomial K := pBU2 * pAU3 - pBU3 * pAU2
    have hAL0_ev (t : K) : eval (update b e02V t) (lowerA4 (polyFn P) 0) = pAL0.eval t := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 0 e02V (w3Sub 1) (by decide),
        hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq]
      simp only [pAL0, map_add, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1), Function.update_of_ne (by decide : w13SubB ≠ w3Sub 1),
        Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1), Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
        eval_update_of_notMem hg11_dead.2.1, eval_update_of_notMem hz.A110_dead.2.1,
        eval_update_of_notMem hz.A101_dead.2.1, eval_update_of_notMem hz.A111_dead.2.1,
        show (b ∘ lowerInitSub 0) (w3Sub 0) = b e01V from congrArg b (by decide),
        show (b ∘ lowerInitSub 0) w23SubB = b w0V from congrArg b (by decide),
        show (b ∘ lowerInitSub 0) w13SubB = b w23_3V from congrArg b (by decide),
        show (b ∘ lowerInitSub 0) (w3Sub 2) = b e03V from congrArg b (by decide),
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [g11_0, A110_0, A101_0, A111_0]; ring
    have hBL0_ev (t : K) : eval (update b e02V t) (lowerB4 (polyFn P) 0) = pBL0.eval t := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq 0 e02V (w3Sub 1) (by decide),
        hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [pBL0, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1),
        Function.update_of_ne (by decide : w13SubB ≠ w3Sub 1), Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
        eval_update_of_notMem hf11_dead.2.1,
        show (b ∘ lowerInitSub 0) (w3Sub 0) = b e01V from congrArg b (by decide),
        show (b ∘ lowerInitSub 0) w23SubB = b w0V from congrArg b (by decide),
        show (b ∘ lowerInitSub 0) w13SubB = b w23_3V from congrArg b (by decide),
        show (b ∘ lowerInitSub 0) (w3Sub 2) = b e03V from congrArg b (by decide),
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [f11_0]; ring
    have hAL2_ev (t : K) : eval (update b e02V t) (lowerA4 (polyFn P) 2) = pAL2.eval t := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) (by decide),
        hz.A_eq, hz.A0_eq, hA011_eq]
      simp only [pAL2, map_add, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        Function.update_of_ne (by decide : w13SubB ≠ w3Sub 0), Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
        eval_update_of_notMem hg11_dead.1,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        show (b ∘ lowerInitSub 2) w23SubB = b w0V from congrArg b (by decide),
        show (b ∘ lowerInitSub 2) (w3Sub 1) = b e12V from congrArg b (by decide),
        show (b ∘ lowerInitSub 2) w13SubB = b w13_3V from congrArg b (by decide),
        show (b ∘ lowerInitSub 2) (w3Sub 2) = b e23V from congrArg b (by decide),
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [g11_2, A1_2]; ring
    have hBL2_ev (t : K) : eval (update b e02V t) (lowerB4 (polyFn P) 2) = pBL2.eval t := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) (by decide),
        hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [pBL2, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        Function.update_of_ne (by decide : w13SubB ≠ w3Sub 0), Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
        eval_update_of_notMem hf11_dead.1,
        show (b ∘ lowerInitSub 2) w23SubB = b w0V from congrArg b (by decide),
        show (b ∘ lowerInitSub 2) (w3Sub 1) = b e12V from congrArg b (by decide),
        show (b ∘ lowerInitSub 2) w13SubB = b w13_3V from congrArg b (by decide),
        show (b ∘ lowerInitSub 2) (w3Sub 2) = b e23V from congrArg b (by decide),
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [f11_2]; ring
    have hQ_ne : pAL0 * pAL2 ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun p : Polynomial K ↦ p.eval (b e02V)) h0
      rw [Polynomial.eval_mul, Polynomial.eval_zero, ← hAL0_ev, ← hAL2_ev, update_eq_self] at hev
      exact mul_ne_zero (hbA 0) (hbA 2) hev
    have hP0 : P_t = 0 := poly_eq_zero_of_eval_zero_outside_poly P_t (pAL0 * pAL2) hQ_ne fun t ht ↦ by
      rw [Polynomial.eval_mul] at ht
      have ht0 : pAL0.eval t ≠ 0 := left_ne_zero_of_mul ht
      have ht2 : pAL2.eval t ≠ 0 := right_ne_zero_of_mul ht
      let bt : InitialData 4 K := update b e02V t
      have hbt_A : ∀ m : Fin 5, eval bt (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
        rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
        · dsimp only [bt]; rwa [hAL0_ev]
        · dsimp only [bt]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 1 (by decide : e02V.1 1 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA 1
        · dsimp only [bt]; rwa [hAL2_ev]
        · dsimp only [bt]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA 3
        · dsimp only [bt]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e02V.1 4 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA 4
      have hZ1_t : lowerZ P id bt 1 = z1 := by
        dsimp only [bt, z1]; unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
          eval_rename, comp_update_lower_of_bit_true 1 (by decide : e02V.1 1 = true)]
      have hZ3_t : lowerZ P id bt 3 = z3 := by
        dsimp only [bt, z3]; unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
          eval_rename, comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true)]
      have hZ0_t : lowerZ P id bt 0 = -pBL0.eval t / pAL0.eval t := by
        dsimp only [bt]; unfold lowerZ; simp only [Function.comp_id, hAL0_ev, hBL0_ev]
      have hZ2_t : lowerZ P id bt 2 = -pBL2.eval t / pAL2.eval t := by
        dsimp only [bt]; unfold lowerZ; simp only [Function.comp_id, hAL2_ev, hBL2_ev]
      have hU2_ind (Q : MvPolynomial NonTop4 K) (hQ0 : w3Sub 0 ∉ Q.vars) : eval (upperProf P bt 2) Q = eval (upperProf P b 2) Q :=
        eval_upperProf_update_indep hMA 2 e02V Q
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e02V.1 2 = false) u hw)
          (fun m hm2 hmem ↦ by
            by_cases hm0 : m = 0
            · subst hm0; exfalso; exact hQ0 ((show upSlot 2 0 = w3Sub 0 by decide) ▸ hmem)
            · exact (by decide : ∀ k : Fin 5, k ≠ 2 → k ≠ 0 → e02V.1 k = true) m hm2 hm0) b t
      have hU3_ind (Q : MvPolynomial NonTop4 K)
          (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w13SubB ∉ Q.vars) :
          eval (upperProf P bt 3) Q = eval (upperProf P b 3) Q :=
        eval_upperProf_update_indep4 hMA (by decide) (by decide : e02V.1 4 = true) hQ.1 hQ.2.1 hQ.2.2.1
          (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hQ.2.2.2) b t
      have hU2_w23 : upperProf P bt 2 w23SubB = b e01V := by
        dsimp only [bt]; rw [upperProf_eq_of_lt_eq P _ 2 w23SubB e01V (by decide) (by decide), Function.update_of_ne (by decide : e01V ≠ e02V)]
      have hU2_w13 : upperProf P bt 2 w13SubB = b e03V := by
        dsimp only [bt]; rw [upperProf_eq_of_lt_eq P _ 2 w13SubB e03V (by decide) (by decide), Function.update_of_ne (by decide : e03V ≠ e02V)]
      have hU3_w23 : upperProf P bt 3 w23SubB = b e01V := by
        dsimp only [bt]; rw [upperProf_eq_of_lt_eq P _ 3 w23SubB e01V (by decide) (by decide), Function.update_of_ne (by decide : e01V ≠ e02V)]
      have hU3_w13 : upperProf P bt 3 w13SubB = t := by
        dsimp only [bt]; rw [upperProf_eq_of_lt_eq P _ 3 w13SubB e02V (by decide) (by decide), update_self]
      have hcr := cross_upperProf hz.cand bt 2 3 hbt_A
      have hBU2_v : eval (upperProf P bt 2) (topBSub P) = pBU2.eval t / pAL0.eval t := by
        rw [hz.B_eq, hz.B1_eq, hB111_eq]
        simp only [map_mul, eval_X, ← show upSlot 2 0 = w3Sub 0 by decide, ← show upSlot 2 1 = w3Sub 1 by decide,
          ← show upSlot 2 3 = w3Sub 2 by decide, upperProf_upSlot P bt (by decide : (0 : Fin 5) ≠ 2),
          upperProf_upSlot P bt (by decide : (1 : Fin 5) ≠ 2), upperProf_upSlot P bt (by decide : (3 : Fin 5) ≠ 2),
          hZ0_t, hZ1_t, hZ3_t, hU2_w23, hU2_w13, hU2_ind (f11 P) hf11_dead.1,
          pBU2, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
        dsimp only [f11_U2]; field_simp [ht0]
      have hAU2_v : eval (upperProf P bt 2) (topASub P) = pAU2.eval t / pAL0.eval t := by
        rw [hz.A_eq, hz.A0_eq, hA011_eq]
        simp only [map_add, map_mul, eval_X,
          show upperProf P bt 2 (w3Sub 0) = lowerZ P id bt 0 by
            rw [← show upSlot 2 0 = w3Sub 0 by decide]; exact upperProf_upSlot P bt (by decide),
          show upperProf P bt 2 (w3Sub 1) = lowerZ P id bt 1 by
            rw [← show upSlot 2 1 = w3Sub 1 by decide]; exact upperProf_upSlot P bt (by decide),
          show upperProf P bt 2 (w3Sub 2) = lowerZ P id bt 3 by
            rw [← show upSlot 2 3 = w3Sub 2 by decide]; exact upperProf_upSlot P bt (by decide),
          hZ0_t, hZ1_t, hZ3_t, hU2_w23, hU2_w13, hU2_ind (g11 P) hg11_dead.1,
          hU2_ind (A1 P) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
          pAU2, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        dsimp only [g11_U2, A1_U2]; field_simp [ht0]; ring
      have hBU3_v : eval (upperProf P bt 3) (topBSub P) = pBU3.eval t / (pAL0.eval t * pAL2.eval t) := by
        rw [hz.B_eq, hz.B1_eq, hB111_eq]
        simp only [map_mul, eval_X, ← show upSlot 3 0 = w3Sub 0 by decide, ← show upSlot 3 1 = w3Sub 1 by decide,
          ← show upSlot 3 2 = w3Sub 2 by decide, upperProf_upSlot P bt (by decide : (0 : Fin 5) ≠ 3),
          upperProf_upSlot P bt (by decide : (1 : Fin 5) ≠ 3), upperProf_upSlot P bt (by decide : (2 : Fin 5) ≠ 3),
          hZ0_t, hZ1_t, hZ2_t, hU3_w23, hU3_w13,
          hU3_ind (f11 P) ⟨hf11_dead.1, hf11_dead.2.1, hf11_dead.2.2.1, hf11_dead.2.2.2.2⟩,
          pBU3, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [f11_U3]; field_simp [ht0, ht2]
      have hAU3_v : eval (upperProf P bt 3) (topASub P) = pAU3.eval t / (pAL0.eval t * pAL2.eval t) := by
        rw [hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq,
          hdec_A (A110 P) hz.A110_deg ha110_0, hdec_A (A101 P) hz.A101_deg ha101_0, hdec_A (A111 P) hz.A111_deg ha111_0]
        simp only [map_add, map_mul, eval_X,
          show upperProf P bt 3 (w3Sub 0) = lowerZ P id bt 0 by
            rw [← show upSlot 3 0 = w3Sub 0 by decide]; exact upperProf_upSlot P bt (by decide),
          show upperProf P bt 3 (w3Sub 1) = lowerZ P id bt 1 by
            rw [← show upSlot 3 1 = w3Sub 1 by decide]; exact upperProf_upSlot P bt (by decide),
          show upperProf P bt 3 (w3Sub 2) = lowerZ P id bt 2 by
            rw [← show upSlot 3 2 = w3Sub 2 by decide]; exact upperProf_upSlot P bt (by decide),
          hZ0_t, hZ1_t, hZ2_t, hU3_w23, hU3_w13,
          hU3_ind (g11 P) ⟨hg11_dead.1, hg11_dead.2.1, hg11_dead.2.2.1, hg11_dead.2.2.2.2⟩,
          hU3_ind _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1),
            notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1),
            notMem_vars_evalZeroVar _ _, notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg w13SubB))⟩,
          hU3_ind _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1),
            notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1),
            notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2))),
            notMem_vars_evalZeroVar _ _⟩,
          hU3_ind _ ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2))),
            notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A110_deg w13SubB))⟩,
          hU3_ind _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1),
            notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1),
            notMem_vars_evalZeroVar _ _, notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg w13SubB))⟩,
          hU3_ind _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1),
            notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1),
            notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2))),
            notMem_vars_evalZeroVar _ _⟩,
          hU3_ind _ ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2))),
            notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A101_deg w13SubB))⟩,
          hU3_ind _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1),
            notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1),
            notMem_vars_evalZeroVar _ _, notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg w13SubB))⟩,
          hU3_ind _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1),
            notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1),
            notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2))),
            notMem_vars_evalZeroVar _ _⟩,
          hU3_ind _ ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2))),
            notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A111_deg w13SubB))⟩,
          pAU3, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
          Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [g11_U3, a110_10, a110_01, a110_11, a101_10, a101_01, a101_11, a111_10, a111_01, a111_11]
        field_simp [ht0, ht2]; ring
      rw [hBU2_v, hAU3_v, hBU3_v, hAU2_v] at hcr
      have h1 : P_t.eval t / (pAL0.eval t ^ 2 * pAL2.eval t) = 0 := by
        simp only [P_t, Polynomial.eval_sub, Polynomial.eval_mul]; field_simp [ht0, ht2] at hcr ⊢; linear_combination hcr
      exact (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero (pow_ne_zero 2 ht0) ht2)
    have hc3 := congrArg (fun p : Polynomial K ↦ p.coeff 3) hP0
    simp [P_t, pBU2, pAU3, pBU3, pAU2, pAL0, pBL0, pAL2, pBL2,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_neg, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ] at hc3
    dsimp only [z1, z3, f11_0, A110_0, g11_2, f11_2, g11_U2, f11_U2, g11_U3, f11_U3,
      a110_10, a110_01, a101_10, a101_01, a111_10, a111_01] at hc3
    linear_combination hc3
  -- Clear `A(L_1) * A(L_4)^2` and cancel the prefactor on a Zariski-open locus, then evaluate at `a`!
  let Rpoly : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) (A110 P) * (-lowerB4 (polyFn P) 1) * X e01V * rename (lowerInitSub 2) (f11 P) *
      (clearedUpperEval4 P 3 (f11 P) * clearedUpperEval4 P 2 (g11 P) -
        clearedUpperEval4 P 2 (f11 P) * clearedUpperEval4 P 3 (g11 P)) +
    X e03V * X w23_3V * rename (lowerInitSub 0) (f11 P) * clearedUpperEval4 P 2 (f11 P) *
      (rename (lowerInitSub 2) (f11 P) *
        (lowerA4 (polyFn P) 1 * X e01V * clearedUpperEval4 P 3 (evalZeroVar w13SubB (pderiv (w3Sub 2) (A110 P))) +
          (-lowerB4 (polyFn P) 1) * clearedUpperEval4 P 3 (evalZeroVar w13SubB (pderiv (w3Sub 2) (A101 P))) +
          X e01V * (-lowerB4 (polyFn P) 1) * clearedUpperEval4 P 3 (evalZeroVar w13SubB (pderiv (w3Sub 2) (A111 P)))) -
       rename (lowerInitSub 2) (g11 P) *
        (lowerA4 (polyFn P) 1 * X e01V * clearedUpperEval4 P 3 (evalZeroVar (w3Sub 2) (pderiv w13SubB (A110 P))) +
          (-lowerB4 (polyFn P) 1) * clearedUpperEval4 P 3 (evalZeroVar (w3Sub 2) (pderiv w13SubB (A101 P))) +
          X e01V * (-lowerB4 (polyFn P) 1) * clearedUpperEval4 P 3 (evalZeroVar (w3Sub 2) (pderiv w13SubB (A111 P)))))
  have hR0 : Rpoly = 0 := by
    let G := (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 1 * lowerB4 (polyFn P) 3 *
      X w23_3V * X w13_3V * X e01V * X e03V * X e12V * X e23V * X w0V * rename (lowerInitSub 0) (f11 P)
    have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (hB_ne 1)) (hB_ne 3))
      (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
      (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (rename_lowerInitSub_ne_zero 0 hf11_ne)
    refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b G = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [G, map_mul, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprod, hbB1⟩, hbB3⟩, hbw23⟩, hbw13⟩, hbe01⟩, hbe03⟩, hbe12⟩, hbe23⟩, hbw0⟩, hbf0⟩ := hb
      have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hprod) m (Finset.mem_univ m)
      have hZ1 : lowerZ P id b 1 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hbB1) (hbA 1)
      have hZ3 : lowerZ P id b 3 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hbB3) (hbA 3)
      have h0 := hcoeff3 b hbA
      have hpre : -(b w23_3V * b w13_3V * lowerZ P id b 1 * lowerZ P id b 3 * (b e01V)^3 * (b e03V)^2 * b e12V * b e23V *
          eval (b ∘ lowerInitSub 0) (f11 P) * (b w0V)^3) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (mul_ne_zero hbw23 hbw13) hZ1) hZ3) (pow_ne_zero 3 hbe01)) (pow_ne_zero 2 hbe03)) hbe12) hbe23) hbf0)
          (pow_ne_zero 3 hbw0))
      have h1 := (mul_eq_zero.mp h0).resolve_left hpre
      have hZ1_eq : eval b (lowerA4 (polyFn P) 1) * lowerZ P id b 1 = -eval b (lowerB4 (polyFn P) 1) := by
        unfold lowerZ; simp only [Function.comp_id]; exact mul_div_cancel₀ _ (hbA 1)
      simp only [Rpoly, map_add, map_sub, map_mul, map_neg, eval_X, eval_rename,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg11_deg hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg11_deg hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _)
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)))) b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _)
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2)))) b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _)
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)))) b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _)
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1))
          (notMem_vars_evalZeroVar _ _) b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _)
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1))
          (notMem_vars_evalZeroVar _ _) b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _)
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1))
          (notMem_vars_evalZeroVar _ _) b (hbA 4)]
      rw [← hZ1_eq]
      linear_combination eval b (lowerA4 (polyFn P) 1) * eval b (lowerA4 (polyFn P) 4) ^ 2 * h1
  have hev := congrArg (MvPolynomial.eval a) hR0
  have hZ1_eq : eval a (lowerA4 (polyFn P) 1) * lowerZ P id a 1 = -eval a (lowerB4 (polyFn P) 1) := by
    unfold lowerZ; simp only [Function.comp_id]; exact mul_div_cancel₀ _ (haA 1)
  simp only [Rpoly, map_zero, map_add, map_sub, map_mul, map_neg, eval_X, eval_rename,
    eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 a (haA 4),
    eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg11_deg hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 a (haA 4),
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 a (haA 4),
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg11_deg hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 a (haA 4),
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _)
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1))
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1))
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)))) a (haA 4),
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _)
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1))
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1))
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2)))) a (haA 4),
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _)
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1))
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1))
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)))) a (haA 4),
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _)
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1))
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1))
      (notMem_vars_evalZeroVar _ _) a (haA 4),
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _)
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1))
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1))
      (notMem_vars_evalZeroVar _ _) a (haA 4),
    eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _)
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1))
      (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1))
      (notMem_vars_evalZeroVar _ _) a (haA 4)] at hev
  rw [← hZ1_eq] at hev
  refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (haA 1) (pow_ne_zero 2 (haA 4)))
  linear_combination hev

set_option maxHeartbeats 3200000 in
/-- **Subcase `4B-4d` Step 2:** `rename w23ToW13Sub (wronskianSub P (w3Sub 3)) ≠ 0`. -/
theorem w23ToW13_W_y3_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    rename w23ToW13Sub (wronskianSub P (w3Sub 3)) ≠ 0 := by
  intro hW_ren
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  obtain ⟨hA011_eq, hB111_eq, hg11_ne, hf11_ne⟩ := hz.A011_B111_eq_4B4d
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
  have ha111_0 := hz.a111_0_eq_zero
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
  -- Helper: `rename w23ToW13Sub` commutes with `pderiv v` for `v ∉ {w13SubB, w23SubB}` (when deg ≤ 1)!
  have hren_pd (v : NonTop4) (hv13 : v ≠ w13SubB) (hv23 : v ≠ w23SubB) (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf v ≤ 1) :
      pderiv v (rename w23ToW13Sub Q) = rename w23ToW13Sub (pderiv v Q) := by
    have hpre : ∀ x : NonTop4, w23ToW13Sub x = v → x = v := fun x hx ↦ by
      by_cases h23 : x = w23SubB
      · subst h23; simp [w23ToW13Sub] at hx; exact absurd hx.symm hv13
      · simpa [w23ToW13Sub, h23] using hx
    have hdec := congrArg (rename w23ToW13Sub) (eq_X_mul_pderiv_add_evalZeroVar hQd)
    rw [map_add, map_mul, rename_X, show w23ToW13Sub v = v by simp [w23ToW13Sub, hv23]] at hdec
    have hnot_ez : v ∉ (rename w23ToW13Sub (evalZeroVar v Q)).vars :=
      hnotMem_rename w23ToW13Sub _ v fun x hx heq ↦ notMem_vars_evalZeroVar v Q (hpre x heq ▸ hx)
    have hnot_pd : v ∉ (rename w23ToW13Sub (pderiv v Q)).vars :=
      hnotMem_rename w23ToW13Sub _ v fun x hx heq ↦ notMem_vars_pderiv_of_degreeOf_le_one hQd (hpre x heq ▸ hx)
    rw [hdec, map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hnot_pd,
      pderiv_eq_zero_of_notMem_vars hnot_ez]
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one]
  -- Extract all component `W_{y₃}` vanishings from `hW_ren` (characteristic-free!):
  set a110_10 := evalZeroVar (w3Sub 2) (pderiv w13SubB (A110 P))
  set a110_01 := evalZeroVar w13SubB (pderiv (w3Sub 2) (A110 P))
  set a110_11 := pderiv w13SubB (pderiv (w3Sub 2) (A110 P))
  set a101_10 := evalZeroVar (w3Sub 2) (pderiv w13SubB (A101 P))
  set a101_01 := evalZeroVar w13SubB (pderiv (w3Sub 2) (A101 P))
  set a101_11 := pderiv w13SubB (pderiv (w3Sub 2) (A101 P))
  set a111_10 := evalZeroVar (w3Sub 2) (pderiv w13SubB (A111 P))
  set a111_01 := evalZeroVar w13SubB (pderiv (w3Sub 2) (A111 P))
  set a111_11 := pderiv w13SubB (pderiv (w3Sub 2) (A111 P))
  have hdec_A (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
      (h00 : evalZeroVar w13SubB (evalZeroVar (w3Sub 2) Q) = 0) :
      Q = X w13SubB * evalZeroVar (w3Sub 2) (pderiv w13SubB Q) +
        X (w3Sub 2) * evalZeroVar w13SubB (pderiv (w3Sub 2) Q) +
        X w13SubB * X (w3Sub 2) * pderiv w13SubB (pderiv (w3Sub 2) Q) := by
    have h1 := decomp_w13_y2 Q hQd; rw [h00, zero_add] at h1; exact h1
  have hA110_d : A110 P = X w13SubB * a110_10 + X (w3Sub 2) * a110_01 + X w13SubB * X (w3Sub 2) * a110_11 :=
    hdec_A (A110 P) hz.A110_deg ha110_0
  have hA101_d : A101 P = X w13SubB * a101_10 + X (w3Sub 2) * a101_01 + X w13SubB * X (w3Sub 2) * a101_11 :=
    hdec_A (A101 P) hz.A101_deg ha101_0
  have hA111_d : A111 P = X w13SubB * a111_10 + X (w3Sub 2) * a111_01 + X w13SubB * X (w3Sub 2) * a111_11 :=
    hdec_A (A111 P) hz.A111_deg ha111_0
  have hW_comps :
      pairWronskian (g11 P) (f11 P) (w3Sub 3) = 0 ∧
      pairWronskian a110_10 (f11 P) (w3Sub 3) = 0 ∧ pairWronskian a110_01 (f11 P) (w3Sub 3) = 0 ∧
      pairWronskian a110_11 (f11 P) (w3Sub 3) = 0 ∧ pairWronskian a101_10 (f11 P) (w3Sub 3) = 0 ∧
      pairWronskian a101_01 (f11 P) (w3Sub 3) = 0 ∧ pairWronskian a111_10 (f11 P) (w3Sub 3) = 0 ∧
      pairWronskian a111_11 (f11 P) (w3Sub 3) = 0 ∧ pairWronskian (a101_11 + a111_01) (f11 P) (w3Sub 3) = 0 := by
    have hW_pw : pairWronskian (rename w23ToW13Sub (topASub P)) (rename w23ToW13Sub (topBSub P)) (w3Sub 3) = 0 := by
      have h1 : wronskianSub P (w3Sub 3) = pairWronskian (topASub P) (topBSub P) (w3Sub 3) := by
        unfold wronskianSub pairWronskian; ring
      rw [h1] at hW_ren
      unfold pairWronskian at hW_ren ⊢
      rw [map_sub, map_mul, map_mul, ← hren_pd (w3Sub 3) (by decide) (by decide) (topASub P) (degreeOf_topASub_le_one hMA _),
        ← hren_pd (w3Sub 3) (by decide) (by decide) (topBSub P) (degreeOf_topBSub_le_one hMA _)] at hW_ren
      exact hW_ren
    have hB_t : rename w23ToW13Sub (topBSub P) = X (w3Sub 0) * X w13SubB ^ 2 * X (w3Sub 1) * X (w3Sub 2) * f11 P := by
      rw [hz.B_eq, hz.B1_eq, hB111_eq]; simp only [map_mul, rename_X,
        show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide, show w23ToW13Sub w23SubB = w13SubB by decide,
        show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide, show w23ToW13Sub w13SubB = w13SubB by decide,
        show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide, hren_w23_fix (f11 P) hf11_dead.2.2.2.1]; ring
    have hA_t : rename w23ToW13Sub (topASub P) = X w13SubB ^ 2 * X (w3Sub 1) * X (w3Sub 2) * g11 P + X (w3Sub 0) * rename w23ToW13Sub (A1 P) := by
      rw [hz.A_eq, hz.A0_eq, hA011_eq]; simp only [map_add, map_mul, rename_X,
        show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide, show w23ToW13Sub w23SubB = w13SubB by decide,
        show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide, show w23ToW13Sub w13SubB = w13SubB by decide,
        show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide, hren_w23_fix (g11 P) hg11_dead.2.2.2.1]; ring
    rw [hA_t, hB_t] at hW_pw
    have hW_exp : X (w3Sub 0) * X w13SubB ^ 2 * X (w3Sub 1) * X (w3Sub 2) *
        (X w13SubB ^ 2 * X (w3Sub 1) * X (w3Sub 2) * pairWronskian (g11 P) (f11 P) (w3Sub 3) +
          X (w3Sub 0) * pairWronskian (rename w23ToW13Sub (A1 P)) (f11 P) (w3Sub 3)) = 0 := by
      unfold pairWronskian at hW_pw ⊢
      simp only [map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
        pderiv_X_of_ne (by decide : w13SubB ≠ w3Sub 3), pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
        pderiv_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), sq] at hW_pw ⊢
      linear_combination hW_pw
    have h1 := (mul_eq_zero.mp hW_exp).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (MvPolynomial.X_ne_zero _) (pow_ne_zero 2 (MvPolynomial.X_ne_zero _))) (MvPolynomial.X_ne_zero _))
      (MvPolynomial.X_ne_zero _))
    have hWg_f : pairWronskian (g11 P) (f11 P) (w3Sub 3) = 0 := by
      have h0 := congrArg (evalZeroVar (w3Sub 0)) h1
      have hnot0 : w3Sub 0 ∉ (pairWronskian (g11 P) (f11 P) (w3Sub 3)).vars := by
        unfold pairWronskian; intro hm
        rcases Finset.mem_union.mp (vars_sub_subset _ hm) with h | h
        · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
          · exact notMem_vars_pd_of_notMem _ _ _ hg11_dead.1 h'
          · exact hf11_dead.1 h'
        · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
          · exact hg11_dead.1 h'
          · exact notMem_vars_pd_of_notMem _ _ _ hf11_dead.1 h'
      simp only [map_zero, map_add, map_mul, map_pow, evalZeroVar_X_self, zero_mul, add_zero,
        evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), evalZeroVar_eq_self_of_notMem hnot0] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (MvPolynomial.X_ne_zero _))
        (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
    rw [hWg_f, mul_zero, zero_add] at h1
    have hWA1 : pairWronskian (rename w23ToW13Sub (A1 P)) (f11 P) (w3Sub 3) = 0 :=
      (mul_eq_zero.mp h1).resolve_left (MvPolynomial.X_ne_zero _)
    have hA1_ren : rename w23ToW13Sub (A1 P) =
        (X w13SubB ^ 2 * a110_10 + X (w3Sub 2) * (X w13SubB * a110_01 + X w13SubB ^ 2 * a110_11)) +
        X (w3Sub 1) * ((X w13SubB * a101_10 + X w13SubB ^ 2 * a111_10) +
          X (w3Sub 2) * (a101_01 + X w13SubB * (a101_11 + a111_01) + X w13SubB ^ 2 * a111_11)) := by
      rw [hz.A1_eq, hA110_d, hA101_d, hA111_d]
      simp only [map_add, map_mul, rename_X, show w23ToW13Sub w23SubB = w13SubB by decide,
        show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide, show w23ToW13Sub w13SubB = w13SubB by decide,
        show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide,
        hren_w23_fix a110_10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.2)),
        hren_w23_fix a110_01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.2)),
        hren_w23_fix a110_11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.2)),
        hren_w23_fix a101_10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.2)),
        hren_w23_fix a101_01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.2)),
        hren_w23_fix a101_11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.2)),
        hren_w23_fix a111_10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.2)),
        hren_w23_fix a111_01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.2)),
        hren_w23_fix a111_11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.2))]; ring
    rw [hA1_ren] at hWA1
    -- Split `hWA1` by `(y₁, y₂, w₁₃)` using `evalZeroVar` and `X`-cancellation (characteristic-free!):
    have hW_free (Q : MvPolynomial NonTop4 K) (v : NonTop4) (hvQ : v ∉ Q.vars) (hvf : v ∉ (f11 P).vars) :
        v ∉ (pairWronskian Q (f11 P) (w3Sub 3)).vars := by
      unfold pairWronskian; intro hm
      rcases Finset.mem_union.mp (vars_sub_subset _ hm) with h | h
      · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
        · exact notMem_vars_pd_of_notMem _ _ _ hvQ h'
        · exact hvf h'
      · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
        · exact hvQ h'
        · exact notMem_vars_pd_of_notMem _ _ _ hvf h'
    have hsplit2 {P0 P1 : MvPolynomial NonTop4 K} {v : NonTop4} (h0 : v ∉ P0.vars) (h1 : v ∉ P1.vars)
        (heq : P0 + X v * P1 = 0) : P0 = 0 ∧ P1 = 0 := by
      have hp0 : P0 = 0 := by
        have h := congrArg (evalZeroVar v) heq
        simpa [evalZeroVar_X_self, evalZeroVar_eq_self_of_notMem h0] using h
      rw [hp0, zero_add] at heq
      exact ⟨hp0, (mul_eq_zero.mp heq).resolve_left (MvPolynomial.X_ne_zero v)⟩
    have hsplit3 {P0 P1 P2 : MvPolynomial NonTop4 K} {v : NonTop4} (h0 : v ∉ P0.vars) (h1 : v ∉ P1.vars) (h2 : v ∉ P2.vars)
        (heq : P0 + X v * P1 + X v ^ 2 * P2 = 0) : P0 = 0 ∧ P1 = 0 ∧ P2 = 0 := by
      have hp0 : P0 = 0 := by
        have h := congrArg (evalZeroVar v) heq
        simpa [evalZeroVar_X_self, evalZeroVar_eq_self_of_notMem h0] using h
      rw [hp0, zero_add] at heq
      have h12 : P1 + X v * P2 = 0 := (mul_eq_zero.mp (by linear_combination heq : X v * (P1 + X v * P2) = 0)).resolve_left (MvPolynomial.X_ne_zero v)
      exact ⟨hp0, hsplit2 h1 h2 h12⟩
    have hWA1_exp :
        (X w13SubB ^ 2 * pairWronskian a110_10 (f11 P) (w3Sub 3) +
          X (w3Sub 2) * (X w13SubB * pairWronskian a110_01 (f11 P) (w3Sub 3) +
            X w13SubB ^ 2 * pairWronskian a110_11 (f11 P) (w3Sub 3))) +
        X (w3Sub 1) * ((X w13SubB * pairWronskian a101_10 (f11 P) (w3Sub 3) +
            X w13SubB ^ 2 * pairWronskian a111_10 (f11 P) (w3Sub 3)) +
          X (w3Sub 2) * (pairWronskian a101_01 (f11 P) (w3Sub 3) +
            X w13SubB * pairWronskian (a101_11 + a111_01) (f11 P) (w3Sub 3) +
            X w13SubB ^ 2 * pairWronskian a111_11 (f11 P) (w3Sub 3))) = 0 := by
      unfold pairWronskian at hWA1 ⊢
      simp only [map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w13SubB ≠ w3Sub 3),
        pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), pderiv_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), sq] at hWA1 ⊢
      linear_combination hWA1
    -- Helper: `v ∉ (a_ij).vars` for all 9 coefficients (`v ∈ {y₁, y₂, w₁₃}`):
    have ha_y1 : w3Sub 1 ∉ a110_10.vars ∧ w3Sub 1 ∉ a110_01.vars ∧ w3Sub 1 ∉ a110_11.vars ∧
        w3Sub 1 ∉ a101_10.vars ∧ w3Sub 1 ∉ a101_01.vars ∧ w3Sub 1 ∉ (a101_11 + a111_01).vars ∧
        w3Sub 1 ∉ a111_10.vars ∧ w3Sub 1 ∉ a111_11.vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1),
       notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1),
       fun h ↦ (Finset.mem_union.mp (vars_add_subset _ _ h)).elim
         (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1))
         (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1)),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1),
       notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1)⟩
    have ha_y2 : w3Sub 2 ∉ a110_10.vars ∧ w3Sub 2 ∉ a110_01.vars ∧ w3Sub 2 ∉ a110_11.vars ∧
        w3Sub 2 ∉ a101_10.vars ∧ w3Sub 2 ∉ a101_01.vars ∧ w3Sub 2 ∉ (a101_11 + a111_01).vars ∧
        w3Sub 2 ∉ a111_10.vars ∧ w3Sub 2 ∉ a111_11.vars :=
      ⟨notMem_vars_evalZeroVar _ _,
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2))),
       notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2))),
       notMem_vars_evalZeroVar _ _,
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2))),
       fun h ↦ (Finset.mem_union.mp (vars_add_subset _ _ h)).elim
         (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2))))
         (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)))),
       notMem_vars_evalZeroVar _ _,
       notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)))⟩
    have ha_w13 : w13SubB ∉ a110_10.vars ∧ w13SubB ∉ a110_01.vars ∧ w13SubB ∉ a110_11.vars ∧
        w13SubB ∉ a101_10.vars ∧ w13SubB ∉ a101_01.vars ∧ w13SubB ∉ (a101_11 + a111_01).vars ∧
        w13SubB ∉ a111_10.vars ∧ w13SubB ∉ a111_11.vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg w13SubB)),
       notMem_vars_evalZeroVar _ _,
       notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A110_deg w13SubB)),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg w13SubB)),
       notMem_vars_evalZeroVar _ _,
       fun h ↦ (Finset.mem_union.mp (vars_add_subset _ _ h)).elim
         (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A101_deg w13SubB)))
         (notMem_vars_evalZeroVar _ _),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg w13SubB)),
       notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A111_deg w13SubB))⟩
    have hnot_comb {R1 R2 : MvPolynomial NonTop4 K} {v : NonTop4} (h1 : v ∉ R1.vars) (h2 : v ∉ R2.vars) :
        v ∉ (R1 + R2).vars ∧ v ∉ (R1 * R2).vars :=
      ⟨fun h ↦ (Finset.mem_union.mp (vars_add_subset _ _ h)).elim h1 h2,
       fun h ↦ (Finset.mem_union.mp (vars_mul _ _ h)).elim h1 h2⟩
    have hnotX {u v : NonTop4} (hne : v ≠ u) : v ∉ (X u : MvPolynomial NonTop4 K).vars := by simp [hne]
    have hnotX2 {u v : NonTop4} (hne : v ≠ u) : v ∉ (X u ^ 2 : MvPolynomial NonTop4 K).vars := by
      rw [sq]; exact (hnot_comb (hnotX hne) (hnotX hne)).2
    have ⟨hy1_0, hy1_1⟩ := hsplit2
      ((hnot_comb (hnot_comb (hnotX2 (by decide)) (hW_free _ _ ha_y1.1 hf11_dead.2.1)).2
        (hnot_comb (hnotX (by decide)) (hnot_comb (hnot_comb (hnotX (by decide)) (hW_free _ _ ha_y1.2.1 hf11_dead.2.1)).2
          (hnot_comb (hnotX2 (by decide)) (hW_free _ _ ha_y1.2.2.1 hf11_dead.2.1)).2).1).2).1)
      ((hnot_comb (hnot_comb (hnot_comb (hnotX (by decide)) (hW_free _ _ ha_y1.2.2.2.1 hf11_dead.2.1)).2
          (hnot_comb (hnotX2 (by decide)) (hW_free _ _ ha_y1.2.2.2.2.2.2.1 hf11_dead.2.1)).2).1
        (hnot_comb (hnotX (by decide)) (hnot_comb (hnot_comb (hW_free _ _ ha_y1.2.2.2.2.1 hf11_dead.2.1)
          (hnot_comb (hnotX (by decide)) (hW_free _ _ ha_y1.2.2.2.2.2.1 hf11_dead.2.1)).2).1
          (hnot_comb (hnotX2 (by decide)) (hW_free _ _ ha_y1.2.2.2.2.2.2.2 hf11_dead.2.1)).2).1).2).1)
      hWA1_exp
    have ⟨h00, h01⟩ := hsplit2
      (hnot_comb (hnotX2 (by decide)) (hW_free _ _ ha_y2.1 hf11_dead.2.2.1)).2
      ((hnot_comb (hnot_comb (hnotX (by decide)) (hW_free _ _ ha_y2.2.1 hf11_dead.2.2.1)).2
        (hnot_comb (hnotX2 (by decide)) (hW_free _ _ ha_y2.2.2.1 hf11_dead.2.2.1)).2).1)
      hy1_0
    have ⟨h10, h11⟩ := hsplit2
      ((hnot_comb (hnot_comb (hnotX (by decide)) (hW_free _ _ ha_y2.2.2.2.1 hf11_dead.2.2.1)).2
        (hnot_comb (hnotX2 (by decide)) (hW_free _ _ ha_y2.2.2.2.2.2.2.1 hf11_dead.2.2.1)).2).1)
      ((hnot_comb (hnot_comb (hW_free _ _ ha_y2.2.2.2.2.1 hf11_dead.2.2.1)
        (hnot_comb (hnotX (by decide)) (hW_free _ _ ha_y2.2.2.2.2.2.1 hf11_dead.2.2.1)).2).1
        (hnot_comb (hnotX2 (by decide)) (hW_free _ _ ha_y2.2.2.2.2.2.2.2 hf11_dead.2.2.1)).2).1)
      hy1_1
    have hWa110_10 : pairWronskian a110_10 (f11 P) (w3Sub 3) = 0 :=
      (mul_eq_zero.mp h00).resolve_left (pow_ne_zero 2 (MvPolynomial.X_ne_zero _))
    have ⟨hWa110_01, hWa110_11⟩ := hsplit2 (hW_free _ _ ha_w13.2.1 hf11_dead.2.2.2.2)
      (hW_free _ _ ha_w13.2.2.1 hf11_dead.2.2.2.2)
      ((mul_eq_zero.mp (by linear_combination h01 : X w13SubB * (pairWronskian a110_01 (f11 P) (w3Sub 3) +
        X w13SubB * pairWronskian a110_11 (f11 P) (w3Sub 3)) = 0)).resolve_left (MvPolynomial.X_ne_zero _))
    have ⟨hWa101_10, hWa111_10⟩ := hsplit2 (hW_free _ _ ha_w13.2.2.2.1 hf11_dead.2.2.2.2)
      (hW_free _ _ ha_w13.2.2.2.2.2.2.1 hf11_dead.2.2.2.2)
      ((mul_eq_zero.mp (by linear_combination h10 : X w13SubB * (pairWronskian a101_10 (f11 P) (w3Sub 3) +
        X w13SubB * pairWronskian a111_10 (f11 P) (w3Sub 3)) = 0)).resolve_left (MvPolynomial.X_ne_zero _))
    have ⟨hWa101_01, hWsum, hWa111_11⟩ := hsplit3 (hW_free _ _ ha_w13.2.2.2.2.1 hf11_dead.2.2.2.2)
      (hW_free _ _ ha_w13.2.2.2.2.2.1 hf11_dead.2.2.2.2) (hW_free _ _ ha_w13.2.2.2.2.2.2.2 hf11_dead.2.2.2.2) h11
    exact ⟨hWg_f, hWa110_10, hWa110_01, hWa110_11, hWa101_10, hWa101_01, hWa111_10, hWa111_11, hWsum⟩
  obtain ⟨hWg_f, hWa110_10, hWa110_01, hWa110_11, hWa101_10, hWa101_01, hWa111_10, hWa111_11, hWsum⟩ := hW_comps
  -- Split on **Case 2a (`y₃ ∣ f₁₁`)** vs **Case 2b (`y₃ ∤ f₁₁`)**!
  by_cases hy3_f11 : evalZeroVar (w3Sub 3) (f11 P) = 0
  · -- **Case 2a (`y₃ ∣ f₁₁`):** `[e34V^1]` of `B(U_3)A(U_4) - B(U_4)A(U_3) = 0`, apply `rename u2ToU1Init` → `rename u2ToU1Sub f11 = 0`, contradict `not_rename_u2ToU1_f11`!
    set f' := pderiv (w3Sub 3) (f11 P)
    have hf11_y3 : f11 P = X (w3Sub 3) * f' := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf11_deg (w3Sub 3)) hy3_f11
    have hf'_ne : f' ≠ 0 := fun h0 ↦ hf11_ne (by rw [hf11_y3, h0, mul_zero])
    have hy3_dvd (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf (w3Sub 3) ≤ 1) (hW : pairWronskian Q (f11 P) (w3Sub 3) = 0) :
        evalZeroVar (w3Sub 3) Q = 0 :=
      evalZeroVar_eq_zero_of_pairWronskian_zero_right hQd (hf11_deg (w3Sub 3)) hf11_ne hy3_f11 hW
    have hy3_g11 := hy3_dvd (g11 P) (hg11_deg _) hWg_f
    have hy3_110_10 := hy3_dvd a110_10 (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _ _) hWa110_10
    have hy3_110_01 := hy3_dvd a110_01 (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _ _) hWa110_01
    have hy3_110_11 := hy3_dvd a110_11 (deg_le_one_pd (deg_le_one_pd hz.A110_deg _) _ _) hWa110_11
    have hy3_101_10 := hy3_dvd a101_10 (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _ _) hWa101_10
    have hy3_101_01 := hy3_dvd a101_01 (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _ _) hWa101_01
    have hy3_111_10 := hy3_dvd a111_10 (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _ _) hWa111_10
    have hy3_111_11 := hy3_dvd a111_11 (deg_le_one_pd (deg_le_one_pd hz.A111_deg _) _ _) hWa111_11
    have hy3_sum : evalZeroVar (w3Sub 3) (a101_11 + a111_01) = 0 :=
      hy3_dvd (a101_11 + a111_01) ((degreeOf_add_le _ _ _).trans (max_le
        (deg_le_one_pd (deg_le_one_pd hz.A101_deg _) _ _) (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _ _))) hWsum
    set h := evalZeroVar (w3Sub 3) a101_11
    have hA1_y3 : evalZeroVar (w3Sub 3) (A1 P) = X (w3Sub 1) * X (w3Sub 2) * (X w13SubB - X w23SubB) * h := by
      have hsum' : evalZeroVar (w3Sub 3) a111_01 = -h := eq_neg_of_add_eq_zero_right (by simpa [h] using hy3_sum)
      rw [hz.A1_eq, hA110_d, hA101_d, hA111_d]
      simp only [map_add, map_mul, evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 3),
        evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 3), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
        evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 3),
        hy3_110_10, hy3_110_01, hy3_110_11, hy3_101_10, hy3_101_01, hy3_111_10, hy3_111_11, hsum']
      dsimp only [h]; ring
    have hh_ne : h ≠ 0 := fun hh0 ↦ by
      have hA_y3 : evalZeroVar (w3Sub 3) (topASub P) = 0 := by
        rw [hz.A_eq, hz.A0_eq, hA011_eq, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, hy3_g11, hA1_y3, hh0]; ring
      have hB_y3 : evalZeroVar (w3Sub 3) (topBSub P) = 0 := by
        rw [hz.B_eq, hz.B1_eq, hB111_eq, map_mul, map_mul, map_mul, map_mul, map_mul, hy3_f11]; ring
      exact not_X_dvd_of_allDeg hz.cand (w3Sub 3) (Q₁ := pderiv (w3Sub 3) (topASub P)) (Q₂ := pderiv (w3Sub 3) (topBSub P))
        (eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topASub_le_one hMA (w3Sub 3)) hA_y3)
        (eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topBSub_le_one hMA (w3Sub 3)) hB_y3)
    have hf'_dead : w3Sub 0 ∉ f'.vars ∧ w3Sub 1 ∉ f'.vars ∧ w3Sub 2 ∉ f'.vars ∧ w3Sub 3 ∉ f'.vars ∧ w23SubB ∉ f'.vars ∧ w13SubB ∉ f'.vars :=
      ⟨notMem_vars_pd_of_notMem _ _ _ hf11_dead.1, notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.1,
       notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.1, notMem_vars_pderiv_of_degreeOf_le_one (hf11_deg (w3Sub 3)),
       notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.1, notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.2.2⟩
    have hh_dead : w3Sub 0 ∉ h.vars ∧ w3Sub 1 ∉ h.vars ∧ w3Sub 2 ∉ h.vars ∧ w3Sub 3 ∉ h.vars ∧ w23SubB ∉ h.vars ∧ w13SubB ∉ h.vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1)),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1)),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2)))),
       notMem_vars_evalZeroVar _ _,
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.2)),
       notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hz.A101_deg w13SubB)))⟩
    have hg11_y3_eq : g11 P = X (w3Sub 3) * pderiv (w3Sub 3) (g11 P) :=
      eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg11_deg (w3Sub 3)) hy3_g11
    have hA1_dec : A1 P = X (w3Sub 1) * X (w3Sub 2) * (X w13SubB - X w23SubB) * h + X (w3Sub 3) * pderiv (w3Sub 3) (A1 P) := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd (degreeOf_topASub_le_one hMA) (w3Sub 0) (w3Sub 3))
      rw [hA1_y3] at h1; linear_combination h1
    -- Extract `[e34V^1]` of `B(U_3) A(U_4) - B(U_4) A(U_3) = 0` → pure polynomial identity!
    have h2a_poly :
        X (lowerInitSub 4 w23SubB) * X (lowerInitSub 4 w13SubB) * rename (lowerInitSub 4) f' *
          (X w13_3V - X w23_3V) * rename (lowerInitSub 3) h * upperDirectEval 3 f' * upperDirectEval 4 h =
        X w23_3V * X w13_3V * rename (lowerInitSub 3) f' *
          (X (lowerInitSub 4 w13SubB) - X (lowerInitSub 4 w23SubB)) * rename (lowerInitSub 4) h *
          upperDirectEval 4 f' * upperDirectEval 3 h := by
      have he34_lin (b : InitialData 4 K) (hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0) :
          -(lowerZ P id b 0)^2 * (lowerZ P id b 1)^2 * (lowerZ P id b 2)^2 * b e01V * b e02V * b e03V * b e04V *
            b e13V * b e14V * b e23V * b e24V * (b e01V - b e02V) *
            (b w23_3V * b w13_3V * eval (b ∘ lowerInitSub 3) f' *
              (b (lowerInitSub 4 w13SubB) - b (lowerInitSub 4 w23SubB)) * eval (b ∘ lowerInitSub 4) h *
              eval (upperProf P b 4) f' * eval (upperProf P b 3) h -
             b (lowerInitSub 4 w23SubB) * b (lowerInitSub 4 w13SubB) * eval (b ∘ lowerInitSub 4) f' *
              (b w13_3V - b w23_3V) * eval (b ∘ lowerInitSub 3) h *
              eval (upperProf P b 3) f' * eval (upperProf P b 4) h) = 0 := by
        set z0 := lowerZ P id b 0; set z1 := lowerZ P id b 1; set z2 := lowerZ P id b 2
        set fp_3 := eval (b ∘ lowerInitSub 3) f'; set h_3 := eval (b ∘ lowerInitSub 3) h
        set g11_3p := eval (b ∘ lowerInitSub 3) (pderiv (w3Sub 3) (g11 P))
        set A1_3p := eval (b ∘ lowerInitSub 3) (pderiv (w3Sub 3) (A1 P))
        set fp_4 := eval (b ∘ lowerInitSub 4) f'; set h_4 := eval (b ∘ lowerInitSub 4) h
        set g11_4p := eval (b ∘ lowerInitSub 4) (pderiv (w3Sub 3) (g11 P))
        set A1_4p := eval (b ∘ lowerInitSub 4) (pderiv (w3Sub 3) (A1 P))
        set fp_U3 := eval (upperProf P b 3) f'; set h_U3 := eval (upperProf P b 3) h
        set g11_U3p := eval (upperProf P b 3) (pderiv (w3Sub 3) (g11 P))
        set A1_U3p := eval (upperProf P b 3) (pderiv (w3Sub 3) (A1 P))
        set fp_U4 := eval (upperProf P b 4) f'; set h_U4 := eval (upperProf P b 4) h
        set g11_U4p := eval (upperProf P b 4) (pderiv (w3Sub 3) (g11 P))
        set A1_U4p := eval (upperProf P b 4) (pderiv (w3Sub 3) (A1 P))
        let pAL3 : Polynomial K := Polynomial.C (b e03V * b e13V * b e23V * (b w13_3V - b w23_3V) * h_3) +
          Polynomial.C (b w23_3V * b e13V * b w13_3V * b e23V * g11_3p + b e03V * A1_3p) * Polynomial.X
        let pBL3 : Polynomial K := Polynomial.C (b e03V * b w23_3V * b e13V * b w13_3V * b e23V * fp_3) * Polynomial.X
        let pAL4 : Polynomial K := Polynomial.C (b e04V * b e14V * b e24V * (b (lowerInitSub 4 w13SubB) - b (lowerInitSub 4 w23SubB)) * h_4) +
          Polynomial.C (b (lowerInitSub 4 w23SubB) * b e14V * b (lowerInitSub 4 w13SubB) * b e24V * g11_4p + b e04V * A1_4p) * Polynomial.X
        let pBL4 : Polynomial K := Polynomial.C (b e04V * b (lowerInitSub 4 w23SubB) * b e14V * b (lowerInitSub 4 w13SubB) * b e24V * fp_4) * Polynomial.X
        let pBU3 : Polynomial K := -pBL4 * Polynomial.C (z0 * b e01V * z1 * b e02V * z2 * fp_U3)
        let pAU4 : Polynomial K := pAL3 * Polynomial.C (z0 * z1 * z2 * (b e02V - b e01V) * h_U4) -
          pBL3 * Polynomial.C (b e01V * z1 * b e02V * z2 * g11_U4p + z0 * A1_U4p)
        let pBU4 : Polynomial K := -pBL3 * Polynomial.C (z0 * b e01V * z1 * b e02V * z2 * fp_U4)
        let pAU3 : Polynomial K := pAL4 * Polynomial.C (z0 * z1 * z2 * (b e02V - b e01V) * h_U3) -
          pBL4 * Polynomial.C (b e01V * z1 * b e02V * z2 * g11_U3p + z0 * A1_U3p)
        let P_s : Polynomial K := pBU3 * pAU4 - pBU4 * pAU3
        have hAL3_ev (s : K) : eval (update b e34V s) (lowerA4 (polyFn P) 3) = pAL3.eval s := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e34V (w3Sub 3) (by decide),
            hz.A_eq, hz.A0_eq, hA011_eq, hg11_y3_eq, hA1_dec]
          simp only [pAL3, map_add, map_sub, map_mul, eval_X, update_self,
            Function.update_of_ne (by decide : w23SubB ≠ w3Sub 3), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
            Function.update_of_ne (by decide : w13SubB ≠ w3Sub 3), Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3),
            Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
            eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hg11_deg (w3Sub 3))),
            eval_update_of_notMem hh_dead.2.2.2.1,
            eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (deg_le_one_pd (degreeOf_topASub_le_one hMA) (w3Sub 0) (w3Sub 3))),
            show (b ∘ lowerInitSub 3) (w3Sub 0) = b e03V from congrArg b (by decide),
            show (b ∘ lowerInitSub 3) w23SubB = b w23_3V from congrArg b (by decide),
            show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide),
            show (b ∘ lowerInitSub 3) w13SubB = b w13_3V from congrArg b (by decide),
            show (b ∘ lowerInitSub 3) (w3Sub 2) = b e23V from congrArg b (by decide),
            Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          dsimp only [h_3, g11_3p, A1_3p]; ring
        have hBL3_ev (s : K) : eval (update b e34V s) (lowerB4 (polyFn P) 3) = pBL3.eval s := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e34V (w3Sub 3) (by decide),
            hz.B_eq, hz.B1_eq, hB111_eq, hf11_y3]
          simp only [pBL3, map_mul, eval_X, update_self,
            Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3), Function.update_of_ne (by decide : w23SubB ≠ w3Sub 3),
            Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), Function.update_of_ne (by decide : w13SubB ≠ w3Sub 3),
            Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), eval_update_of_notMem hf'_dead.2.2.2.1,
            show (b ∘ lowerInitSub 3) (w3Sub 0) = b e03V from congrArg b (by decide),
            show (b ∘ lowerInitSub 3) w23SubB = b w23_3V from congrArg b (by decide),
            show (b ∘ lowerInitSub 3) (w3Sub 1) = b e13V from congrArg b (by decide),
            show (b ∘ lowerInitSub 3) w13SubB = b w13_3V from congrArg b (by decide),
            show (b ∘ lowerInitSub 3) (w3Sub 2) = b e23V from congrArg b (by decide),
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          dsimp only [fp_3]; ring
        have hAL4_ev (s : K) : eval (update b e34V s) (lowerA4 (polyFn P) 4) = pAL4.eval s := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 4 e34V (w3Sub 3) (by decide),
            hz.A_eq, hz.A0_eq, hA011_eq, hg11_y3_eq, hA1_dec]
          simp only [pAL4, map_add, map_sub, map_mul, eval_X, update_self,
            Function.update_of_ne (by decide : w23SubB ≠ w3Sub 3), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
            Function.update_of_ne (by decide : w13SubB ≠ w3Sub 3), Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3),
            Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
            eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hg11_deg (w3Sub 3))),
            eval_update_of_notMem hh_dead.2.2.2.1,
            eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (deg_le_one_pd (degreeOf_topASub_le_one hMA) (w3Sub 0) (w3Sub 3))),
            show (b ∘ lowerInitSub 4) (w3Sub 0) = b e04V from congrArg b (by decide),
            show (b ∘ lowerInitSub 4) (w3Sub 1) = b e14V from congrArg b (by decide),
            show (b ∘ lowerInitSub 4) (w3Sub 2) = b e24V from congrArg b (by decide),
            Function.comp_apply, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          dsimp only [h_4, g11_4p, A1_4p]; ring
        have hBL4_ev (s : K) : eval (update b e34V s) (lowerB4 (polyFn P) 4) = pBL4.eval s := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq 4 e34V (w3Sub 3) (by decide),
            hz.B_eq, hz.B1_eq, hB111_eq, hf11_y3]
          simp only [pBL4, map_mul, eval_X, update_self,
            Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3), Function.update_of_ne (by decide : w23SubB ≠ w3Sub 3),
            Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), Function.update_of_ne (by decide : w13SubB ≠ w3Sub 3),
            Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), eval_update_of_notMem hf'_dead.2.2.2.1,
            show (b ∘ lowerInitSub 4) (w3Sub 0) = b e04V from congrArg b (by decide),
            show (b ∘ lowerInitSub 4) (w3Sub 1) = b e14V from congrArg b (by decide),
            show (b ∘ lowerInitSub 4) (w3Sub 2) = b e24V from congrArg b (by decide),
            Function.comp_apply, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          dsimp only [fp_4]; ring
        have hQ_ne : pAL3 * pAL4 ≠ 0 := fun h0 ↦ by
          have hev := congrArg (fun p : Polynomial K ↦ p.eval (b e34V)) h0
          rw [Polynomial.eval_mul, Polynomial.eval_zero, ← hAL3_ev, ← hAL4_ev, update_eq_self] at hev
          exact mul_ne_zero (hbA 3) (hbA 4) hev
        have hP0 : P_s = 0 := poly_eq_zero_of_eval_zero_outside_poly P_s (pAL3 * pAL4) hQ_ne fun s hs ↦ by
          rw [Polynomial.eval_mul] at hs
          have hs3 : pAL3.eval s ≠ 0 := left_ne_zero_of_mul hs
          have hs4 : pAL4.eval s ≠ 0 := right_ne_zero_of_mul hs
          let bs : InitialData 4 K := update b e34V s
          have hbs_A : ∀ m : Fin 5, eval bs (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
            rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
            · dsimp only [bs]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 0 (by decide : e34V.1 0 = true)]
              simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA 0
            · dsimp only [bs]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 1 (by decide : e34V.1 1 = true)]
              simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA 1
            · dsimp only [bs]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 2 (by decide : e34V.1 2 = true)]
              simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hbA 2
            · dsimp only [bs]; rwa [hAL3_ev]
            · dsimp only [bs]; rwa [hAL4_ev]
          have hZ012 (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2) : lowerZ P id bs m = lowerZ P id b m := by
            have hbit : e34V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
            dsimp only [bs]; unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename,
              comp_update_lower_of_bit_true m hbit]
          have hZ3_s : lowerZ P id bs 3 = -pBL3.eval s / pAL3.eval s := by
            dsimp only [bs]; unfold lowerZ; simp only [Function.comp_id, hAL3_ev, hBL3_ev]
          have hZ4_s : lowerZ P id bs 4 = -pBL4.eval s / pAL4.eval s := by
            dsimp only [bs]; unfold lowerZ; simp only [Function.comp_id, hAL4_ev, hBL4_ev]
          have hU_ind (r : Fin 5) (hr : r = 3 ∨ r = 4) (Q : MvPolynomial NonTop4 K) (hQ3 : w3Sub 3 ∉ Q.vars) :
              eval (upperProf P bs r) Q = eval (upperProf P b r) Q :=
            eval_upperProf_update_indep hMA r e34V Q
              (fun u _ hw ↦ upper_dir_ne_of_bit_false (by rcases hr with rfl | rfl <;> decide) u hw)
              (fun m hmr hmem ↦ by
                have hbit : ∀ k : Fin 5, k ≠ r → k ≠ (if r = 3 then 4 else 3) → e34V.1 k = true := by
                  rcases hr with rfl | rfl <;> decide
                by_cases hm' : m = (if r = 3 then 4 else 3)
                · subst hm'; exfalso; exact hQ3 ((show upSlot r (if r = 3 then 4 else 3) = w3Sub 3 by
                    rcases hr with rfl | rfl <;> decide) ▸ hmem)
                · exact hbit m hmr hm') b s
          have hU_w23 (r : Fin 5) (hr : r = 3 ∨ r = 4) : upperProf P bs r w23SubB = b e01V := by
            dsimp only [bs]; rw [upperProf_eq_of_lt_eq P _ r w23SubB e01V (by rcases hr with rfl | rfl <;> decide)
              (Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)),
              Function.update_of_ne (by decide : e01V ≠ e34V)]
          have hU_w13 (r : Fin 5) (hr : r = 3 ∨ r = 4) : upperProf P bs r w13SubB = b e02V := by
            dsimp only [bs]; rw [upperProf_eq_of_lt_eq P _ r w13SubB e02V (by rcases hr with rfl | rfl <;> decide)
              (Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)),
              Function.update_of_ne (by decide : e02V ≠ e34V)]
          have hcr := cross_upperProf hz.cand bs 3 4 hbs_A
          have hBU3_v : eval (upperProf P bs 3) (topBSub P) = pBU3.eval s / pAL4.eval s := by
            rw [hz.B_eq, hz.B1_eq, hB111_eq, hf11_y3]
            simp only [map_mul, eval_X, ← show upSlot 3 0 = w3Sub 0 by decide, ← show upSlot 3 1 = w3Sub 1 by decide,
              ← show upSlot 3 2 = w3Sub 2 by decide, ← show upSlot 3 4 = w3Sub 3 by decide,
              upperProf_upSlot P bs (by decide : (0 : Fin 5) ≠ 3), upperProf_upSlot P bs (by decide : (1 : Fin 5) ≠ 3),
              upperProf_upSlot P bs (by decide : (2 : Fin 5) ≠ 3), upperProf_upSlot P bs (by decide : (4 : Fin 5) ≠ 3),
              hZ012 0 (Or.inl rfl), hZ012 1 (Or.inr (Or.inl rfl)), hZ012 2 (Or.inr (Or.inr rfl)), hZ4_s,
              hU_w23 3 (Or.inl rfl), hU_w13 3 (Or.inl rfl), hU_ind 3 (Or.inl rfl) f' hf'_dead.2.2.2.1,
              pBU3, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
            dsimp only [z0, z1, z2, fp_U3]; field_simp [hs4]
          have hBU4_v : eval (upperProf P bs 4) (topBSub P) = pBU4.eval s / pAL3.eval s := by
            rw [hz.B_eq, hz.B1_eq, hB111_eq, hf11_y3]
            simp only [map_mul, eval_X, ← show upSlot 4 0 = w3Sub 0 by decide, ← show upSlot 4 1 = w3Sub 1 by decide,
              ← show upSlot 4 2 = w3Sub 2 by decide, ← show upSlot 4 3 = w3Sub 3 by decide,
              upperProf_upSlot P bs (by decide : (0 : Fin 5) ≠ 4), upperProf_upSlot P bs (by decide : (1 : Fin 5) ≠ 4),
              upperProf_upSlot P bs (by decide : (2 : Fin 5) ≠ 4), upperProf_upSlot P bs (by decide : (3 : Fin 5) ≠ 4),
              hZ012 0 (Or.inl rfl), hZ012 1 (Or.inr (Or.inl rfl)), hZ012 2 (Or.inr (Or.inr rfl)), hZ3_s,
              hU_w23 4 (Or.inr rfl), hU_w13 4 (Or.inr rfl), hU_ind 4 (Or.inr rfl) f' hf'_dead.2.2.2.1,
              pBU4, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
            dsimp only [z0, z1, z2, fp_U4]; field_simp [hs3]
          have hAU4_v : eval (upperProf P bs 4) (topASub P) = pAU4.eval s / pAL3.eval s := by
            rw [hz.A_eq, hz.A0_eq, hA011_eq, hg11_y3_eq, hA1_dec]
            simp only [map_add, map_sub, map_mul, eval_X,
              show upperProf P bs 4 (w3Sub 0) = lowerZ P id bs 0 by
                rw [← show upSlot 4 0 = w3Sub 0 by decide]; exact upperProf_upSlot P bs (by decide),
              show upperProf P bs 4 (w3Sub 1) = lowerZ P id bs 1 by
                rw [← show upSlot 4 1 = w3Sub 1 by decide]; exact upperProf_upSlot P bs (by decide),
              show upperProf P bs 4 (w3Sub 2) = lowerZ P id bs 2 by
                rw [← show upSlot 4 2 = w3Sub 2 by decide]; exact upperProf_upSlot P bs (by decide),
              show upperProf P bs 4 (w3Sub 3) = lowerZ P id bs 3 by
                rw [← show upSlot 4 3 = w3Sub 3 by decide]; exact upperProf_upSlot P bs (by decide),
              hZ012 0 (Or.inl rfl), hZ012 1 (Or.inr (Or.inl rfl)), hZ012 2 (Or.inr (Or.inr rfl)), hZ3_s,
              hU_w23 4 (Or.inr rfl), hU_w13 4 (Or.inr rfl), hU_ind 4 (Or.inr rfl) h hh_dead.2.2.2.1,
              hU_ind 4 (Or.inr rfl) (pderiv (w3Sub 3) (g11 P)) (notMem_vars_pderiv_of_degreeOf_le_one (hg11_deg (w3Sub 3))),
              hU_ind 4 (Or.inr rfl) (pderiv (w3Sub 3) (A1 P)) (notMem_vars_pderiv_of_degreeOf_le_one (deg_le_one_pd (degreeOf_topASub_le_one hMA) (w3Sub 0) (w3Sub 3))),
              pAU4, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
            dsimp only [z0, z1, z2, h_U4, g11_U4p, A1_U4p]; field_simp [hs3]; ring
          have hAU3_v : eval (upperProf P bs 3) (topASub P) = pAU3.eval s / pAL4.eval s := by
            rw [hz.A_eq, hz.A0_eq, hA011_eq, hg11_y3_eq, hA1_dec]
            simp only [map_add, map_sub, map_mul, eval_X,
              show upperProf P bs 3 (w3Sub 0) = lowerZ P id bs 0 by
                rw [← show upSlot 3 0 = w3Sub 0 by decide]; exact upperProf_upSlot P bs (by decide),
              show upperProf P bs 3 (w3Sub 1) = lowerZ P id bs 1 by
                rw [← show upSlot 3 1 = w3Sub 1 by decide]; exact upperProf_upSlot P bs (by decide),
              show upperProf P bs 3 (w3Sub 2) = lowerZ P id bs 2 by
                rw [← show upSlot 3 2 = w3Sub 2 by decide]; exact upperProf_upSlot P bs (by decide),
              show upperProf P bs 3 (w3Sub 3) = lowerZ P id bs 4 by
                rw [← show upSlot 3 4 = w3Sub 3 by decide]; exact upperProf_upSlot P bs (by decide),
              hZ012 0 (Or.inl rfl), hZ012 1 (Or.inr (Or.inl rfl)), hZ012 2 (Or.inr (Or.inr rfl)), hZ4_s,
              hU_w23 3 (Or.inl rfl), hU_w13 3 (Or.inl rfl), hU_ind 3 (Or.inl rfl) h hh_dead.2.2.2.1,
              hU_ind 3 (Or.inl rfl) (pderiv (w3Sub 3) (g11 P)) (notMem_vars_pderiv_of_degreeOf_le_one (hg11_deg (w3Sub 3))),
              hU_ind 3 (Or.inl rfl) (pderiv (w3Sub 3) (A1 P)) (notMem_vars_pderiv_of_degreeOf_le_one (deg_le_one_pd (degreeOf_topASub_le_one hMA) (w3Sub 0) (w3Sub 3))),
              pAU3, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
            dsimp only [z0, z1, z2, h_U3, g11_U3p, A1_U3p]; field_simp [hs4]; ring
          rw [hBU3_v, hAU4_v, hBU4_v, hAU3_v] at hcr
          have h1 : P_s.eval s / (pAL3.eval s * pAL4.eval s) = 0 := by
            simp only [P_s, Polynomial.eval_sub, Polynomial.eval_mul]; field_simp [hs3, hs4] at hcr ⊢; linear_combination hcr
          exact (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero hs3 hs4)
        have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hP0
        simp [P_s, pBU3, pAU4, pBU4, pAU3, pAL3, pBL3, pAL4, pBL4,
          Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_add, Polynomial.coeff_sub,
          Polynomial.coeff_neg, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ] at hc1
        dsimp only [z0, z1, z2, fp_3, h_3, fp_4, h_4, fp_U3, h_U3, fp_U4, h_U4] at hc1
        linear_combination hc1
      apply sub_eq_zero.mp
      let G := (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 0 * lowerB4 (polyFn P) 1 * lowerB4 (polyFn P) 2 *
        X e01V * X e02V * X e03V * X e04V * X e13V * X e14V * X e23V * X e24V * (X e01V - X e02V)
      have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
          (hB_ne 0)) (hB_ne 1)) (hB_ne 2)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
          (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
          (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
        (sub_ne_zero.mpr (by intro h0; have := congrArg (eval (update (fun _ ↦ (0 : K)) e01V 1)) h0; simp [show e02V ≠ e01V by decide] at this))
      refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [G, map_mul, map_sub, map_prod, eval_X, mul_ne_zero_iff] at hb
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprod, hbB0⟩, hbB1⟩, hbB2⟩, he01⟩, he02⟩, he03⟩, he04⟩, he13⟩, he14⟩, he23⟩, he24⟩, hdiff⟩ := hb
        have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hprod) m (Finset.mem_univ m)
        have hZ (m : Fin 5) (hBm : eval b (lowerB4 (polyFn P) m) ≠ 0) : lowerZ P id b m ≠ 0 := by
          unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hBm) (hbA m)
        have h0 := he34_lin b hbA
        have hpre : -(lowerZ P id b 0)^2 * (lowerZ P id b 1)^2 * (lowerZ P id b 2)^2 * b e01V * b e02V * b e03V * b e04V *
            b e13V * b e14V * b e23V * b e24V * (b e01V - b e02V) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (hZ 0 hbB0)))
              (pow_ne_zero 2 (hZ 1 hbB1))) (pow_ne_zero 2 (hZ 2 hbB2))) he01) he02) he03) he04) he13) he14) he23) he24) hdiff
        have h1 := (mul_eq_zero.mp h0).resolve_left hpre
        simp only [map_sub, map_mul, eval_X, eval_rename,
          eval_upperDirectEval (P := P) 3 hf'_dead.1 hf'_dead.2.1 hf'_dead.2.2.1 hf'_dead.2.2.2.1 b,
          eval_upperDirectEval (P := P) 4 hf'_dead.1 hf'_dead.2.1 hf'_dead.2.2.1 hf'_dead.2.2.2.1 b,
          eval_upperDirectEval (P := P) 3 hh_dead.1 hh_dead.2.1 hh_dead.2.2.1 hh_dead.2.2.2.1 b,
          eval_upperDirectEval (P := P) 4 hh_dead.1 hh_dead.2.1 hh_dead.2.2.1 hh_dead.2.2.2.1 b]
        linear_combination -h1
    -- Apply `rename u2ToU1Init` to `h2a_poly` → `rename u2ToU1Sub f' = 0` → `rename u2ToU1Sub (f11 P) = 0` → `not_rename_u2ToU1_f11`!
    have hren0 := congrArg (rename u2ToU1Init) h2a_poly
    have hU3_fix (Q : MvPolynomial NonTop4 K) (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars) (hQ3 : w3Sub 3 ∉ Q.vars) :
        rename u2ToU1Init (upperDirectEval 3 Q) = upperDirectEval 3 Q := by
      refine MvPolynomial.funext fun g ↦ ?_
      rw [eval_rename, eval_upperDirectEval (P := P) 3 hQ0 hQ1 hQ2 hQ3, eval_upperDirectEval (P := P) 3 hQ0 hQ1 hQ2 hQ3]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hw : Cube.weight (Fin.insertNth 3 true u.1) < 4 := by
        have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
            Cube.weight (Fin.insertNth 3 true x.1) < 4 := by decide
        exact hc u (fun h ↦ hQ0 (h ▸ hu)) (fun h ↦ hQ1 (h ▸ hu)) (fun h ↦ hQ2 (h ▸ hu)) (fun h ↦ hQ3 (h ▸ hu))
      rw [upperProf_of_lt P _ 3 u hw, upperProf_of_lt P _ 3 u hw]
      exact congrArg g (show u2ToU1Init ⟨Fin.insertNth 3 true u.1, hw⟩ = ⟨Fin.insertNth 3 true u.1, hw⟩ by
        simp [u2ToU1Init, upper_dir_ne_of_bit_false (by decide : w23_3V.1 3 = false) u hw])
    have hU4_ren_f' : rename u2ToU1Init (upperDirectEval 4 f') = upperDirectEval 4 (rename u2ToU1Sub f') := by
      refine MvPolynomial.funext fun g ↦ ?_
      have hnot_u2 (j : Fin 4) : w3Sub j ∉ (rename u2ToU1Sub f').vars :=
        hnotMem_rename u2ToU1Sub f' (w3Sub j) fun x hx heq ↦ by
          have hxj : x = w3Sub j := by
            have hc : ∀ y : NonTop4, ∀ k : Fin 4, u2ToU1Sub y = w3Sub k → y = w3Sub k := by decide
            exact hc x j heq
          fin_cases j
          · exact hf'_dead.1 (hxj ▸ hx)
          · exact hf'_dead.2.1 (hxj ▸ hx)
          · exact hf'_dead.2.2.1 (hxj ▸ hx)
          · exact hf'_dead.2.2.2.1 (hxj ▸ hx)
      rw [eval_rename, eval_upperDirectEval (P := P) 4 hf'_dead.1 hf'_dead.2.1 hf'_dead.2.2.1 hf'_dead.2.2.2.1,
        eval_upperDirectEval (P := P) 4 (hnot_u2 0) (hnot_u2 1) (hnot_u2 2) (hnot_u2 3), eval_rename]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hw : Cube.weight (Fin.insertNth 4 true u.1) < 4 := by
        have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
            Cube.weight (Fin.insertNth 4 true x.1) < 4 := by decide
        exact hc u (fun h ↦ hf'_dead.1 (h ▸ hu)) (fun h ↦ hf'_dead.2.1 (h ▸ hu)) (fun h ↦ hf'_dead.2.2.1 (h ▸ hu)) (fun h ↦ hf'_dead.2.2.2.1 (h ▸ hu))
      have hw' : Cube.weight (Fin.insertNth 4 true (u2ToU1Sub u).1) < 4 := by
        have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
            Cube.weight (Fin.insertNth 4 true (u2ToU1Sub x).1) < 4 := by decide
        exact hc u (fun h ↦ hf'_dead.1 (h ▸ hu)) (fun h ↦ hf'_dead.2.1 (h ▸ hu)) (fun h ↦ hf'_dead.2.2.1 (h ▸ hu)) (fun h ↦ hf'_dead.2.2.2.1 (h ▸ hu))
      dsimp only [Function.comp_apply]
      rw [upperProf_of_lt P _ 4 u hw, upperProf_of_lt P _ 4 (u2ToU1Sub u) hw']
      have hmap : u2ToU1Init ⟨Fin.insertNth 4 true u.1, hw⟩ = ⟨Fin.insertNth 4 true (u2ToU1Sub u).1, hw'⟩ := by
        by_cases hu2 : u = u2SubB
        · subst hu2
          exact (by decide : ∀ h1 h2, u2ToU1Init ⟨Fin.insertNth 4 true u2SubB.1, h1⟩ = ⟨Fin.insertNth 4 true (u2ToU1Sub u2SubB).1, h2⟩) hw hw'
        · have hne : (⟨Fin.insertNth 4 true u.1, hw⟩ : InitialVertex 4) ≠ w23_3V := fun heq ↦ hu2 (by
            have h' : (⟨Fin.insertNth 4 true u.1, hw⟩ : InitialVertex 4) = ⟨Fin.insertNth 4 true u2SubB.1, by decide⟩ :=
              heq.trans (Subtype.ext (by dsimp only; decide))
            exact Subtype.ext (insertNth_bool_injective 4 true (congrArg Subtype.val h')))
          simp [u2ToU1Init, u2ToU1Sub, hne, hu2]
      exact congrArg g hmap
    have hL3_f' : rename u2ToU1Init (rename (lowerInitSub 3) f') = rename (lowerInitSub 3) f' := by
      rw [rename_rename, show u2ToU1Init ∘ lowerInitSub 3 = lowerInitSub 3 ∘ w23ToW13Sub from funext u2ToU1Init_comp_lowerInitSub_3,
        ← rename_rename, hren_w23_fix f' hf'_dead.2.2.2.2.1]
    have hL4_fix (Q : MvPolynomial NonTop4 K) : rename u2ToU1Init (rename (lowerInitSub 4) Q) = rename (lowerInitSub 4) Q := by
      rw [rename_rename, show u2ToU1Init ∘ lowerInitSub 4 = lowerInitSub 4 from funext u2ToU1Init_comp_lowerInitSub_4]
    simp only [map_mul, map_sub, rename_X, show u2ToU1Init w13_3V = w13_3V by decide,
      show u2ToU1Init w23_3V = w13_3V by decide, show u2ToU1Init (lowerInitSub 4 w13SubB) = lowerInitSub 4 w13SubB by decide,
      show u2ToU1Init (lowerInitSub 4 w23SubB) = lowerInitSub 4 w23SubB by decide,
      sub_self, mul_zero, zero_mul, hL3_f', hL4_fix, hU3_fix h hh_dead.1 hh_dead.2.1 hh_dead.2.2.1 hh_dead.2.2.2.1,
      hU4_ren_f'] at hren0
    have hdiff4_ne : (X (lowerInitSub 4 w13SubB) - X (lowerInitSub 4 w23SubB) : MvPolynomial (InitialVertex 4) K) ≠ 0 := fun h0 ↦ by
      have := congrArg (eval (update (fun _ ↦ (0 : K)) (lowerInitSub 4 w13SubB) 1)) h0
      simp [show lowerInitSub 4 w23SubB ≠ lowerInitSub 4 w13SubB by decide] at this
    have hU4_0 : upperDirectEval 4 (rename u2ToU1Sub f') = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hren0.symm).resolve_right
        (upperDirectEval_ne_zero 3 hh_ne hh_dead.1 hh_dead.2.1 hh_dead.2.2.1 hh_dead.2.2.2.1))).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
          (rename_lowerInitSub_ne_zero 3 hf'_ne)) hdiff4_ne) (rename_lowerInitSub_ne_zero 4 hh_ne))
    have hf'_u2 : rename u2ToU1Sub f' = 0 := by
      by_contra hne
      have hnot_u2 (j : Fin 4) : w3Sub j ∉ (rename u2ToU1Sub f').vars :=
        hnotMem_rename u2ToU1Sub f' (w3Sub j) fun x hx heq ↦ by
          have hxj : x = w3Sub j := (by decide : ∀ y : NonTop4, ∀ k : Fin 4, u2ToU1Sub y = w3Sub k → y = w3Sub k) x j heq
          fin_cases j
          · exact hf'_dead.1 (hxj ▸ hx)
          · exact hf'_dead.2.1 (hxj ▸ hx)
          · exact hf'_dead.2.2.1 (hxj ▸ hx)
          · exact hf'_dead.2.2.2.1 (hxj ▸ hx)
      exact upperDirectEval_ne_zero 4 hne (hnot_u2 0) (hnot_u2 1) (hnot_u2 2) (hnot_u2 3) hU4_0
    exact hz.not_rename_u2ToU1_f11 (by rw [hf11_y3, map_mul, hf'_u2, mul_zero])
  · -- **Case 2b (`y₃ ∤ f₁₁`):** First prove `W_{w₀₁}(g₁₁, f₁₁) = 0`, then `W_{y₃}(a₁₁₁,₀₁, f₁₁) = 0` → `W_{y₃}(A, B) = 0`!
    set f0 := evalZeroVar (w3Sub 3) (f11 P)
    set g0 := evalZeroVar (w3Sub 3) (g11 P)
    have hf0_ne : f0 ≠ 0 := hy3_f11
    have hgf0_rel : g11 P * f0 = f11 P * g0 := mul_evalZeroVar_eq_of_pairWronskian_zero (hg11_deg _) (hf11_deg _) hWg_f
    have hg0_ne : g0 ≠ 0 := fun h0 ↦ mul_ne_zero hg11_ne hf0_ne (by rw [hgf0_rel, h0, mul_zero])
    have hf0_deg : ∀ v, f0.degreeOf v ≤ 1 := deg_le_one_ez hf11_deg _
    have hg0_deg : ∀ v, g0.degreeOf v ≤ 1 := deg_le_one_ez hg11_deg _
    have hf0_dead : w3Sub 0 ∉ f0.vars ∧ w3Sub 1 ∉ f0.vars ∧ w3Sub 2 ∉ f0.vars ∧ w3Sub 3 ∉ f0.vars ∧ w23SubB ∉ f0.vars ∧ w13SubB ∉ f0.vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ hf11_dead.1, notMem_vars_ez_of_notMem _ _ _ hf11_dead.2.1,
       notMem_vars_ez_of_notMem _ _ _ hf11_dead.2.2.1, notMem_vars_evalZeroVar _ _,
       notMem_vars_ez_of_notMem _ _ _ hf11_dead.2.2.2.1, notMem_vars_ez_of_notMem _ _ _ hf11_dead.2.2.2.2⟩
    have hg0_dead : w3Sub 0 ∉ g0.vars ∧ w3Sub 1 ∉ g0.vars ∧ w3Sub 2 ∉ g0.vars ∧ w3Sub 3 ∉ g0.vars ∧ w23SubB ∉ g0.vars ∧ w13SubB ∉ g0.vars :=
      ⟨notMem_vars_ez_of_notMem _ _ _ hg11_dead.1, notMem_vars_ez_of_notMem _ _ _ hg11_dead.2.1,
       notMem_vars_ez_of_notMem _ _ _ hg11_dead.2.2.1, notMem_vars_evalZeroVar _ _,
       notMem_vars_ez_of_notMem _ _ _ hg11_dead.2.2.2.1, notMem_vars_ez_of_notMem _ _ _ hg11_dead.2.2.2.2⟩
    have hW_w01_of_g0f0 (hW0 : pairWronskian g0 f0 w01SubB = 0) : pairWronskian (g11 P) (f11 P) w01SubB = 0 := by
      -- Exact identity `f0^2 * W_{w01}(g11, f11) = f11^2 * W_{w01}(g0, f0)`:
      have hpd := congrArg (pderiv w01SubB) hgf0_rel
      simp only [Derivation.leibniz] at hpd
      have hfac : f0 ^ 2 * pairWronskian (g11 P) (f11 P) w01SubB = f11 P ^ 2 * pairWronskian g0 f0 w01SubB := by
        unfold pairWronskian; linear_combination f11 P * f0 * hpd - (f11 P * pderiv w01SubB f0 + f0 * pderiv w01SubB (f11 P)) * hgf0_rel
      rw [hW0, mul_zero] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hf0_ne)
    -- Prove `W_{w₀₁}(g₁₁, f₁₁) = 0` by splitting on `a110_10 ≠ 0` vs `a110_10 = 0`!
    have hW_w01 : pairWronskian (g11 P) (f11 P) w01SubB = 0 := by
      by_cases ha110_10_ne : a110_10 ≠ 0
      · -- **Subcase 2b(i) (`a110_10 ≠ 0`):** Set `e03V = 0` in `Q1_1` → `f11(U_3) g11(U_2) = f11(U_2) g11(U_3)` → `g0(U_2) f0(U_3) = f0(U_2) g0(U_3)` → `W_{w01}(g0, f0) = 0`!
        have hfg0_23 : upperDirectEval 3 f0 * upperDirectEval 2 g0 = upperDirectEval 2 f0 * upperDirectEval 3 g0 := by
          -- First get `evalZeroVar e03V (cleared Q1-1) = 0` → `f0(U_3) g0(U_2) = f0(U_2) g0(U_3)` on `{e03V = 0}` (and since `e03V` is dead in `f0, g0` on `U_2, U_3`, it holds unconditionally!)
          have hez_A110_ne : evalZeroVar (w3Sub 2) (A110 P) ≠ 0 := by
            rw [hA110_d]
            simp only [map_add, map_mul, evalZeroVar_X_self, evalZeroVar_X_of_ne (by decide : w13SubB ≠ w3Sub 2),
              zero_mul, mul_zero, add_zero, evalZeroVar_eq_self_of_notMem (Q := a110_10) (notMem_vars_evalZeroVar _ _)]
            exact mul_ne_zero (MvPolynomial.X_ne_zero w13SubB) ha110_10_ne
          have hA_y2_ne : evalZeroVar (w3Sub 2) (topASub P) ≠ 0 := by
            rw [hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq]
            simp only [map_add, map_mul, evalZeroVar_X_self, zero_mul, mul_zero, zero_add,
              evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 2),
              evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2)]
            intro h0
            have h1 := congrArg (evalZeroVar (w3Sub 1)) ((mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero _))
            simp only [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, mul_zero, add_zero,
              evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 1),
              evalZeroVar_eq_self_of_notMem (notMem_vars_ez_of_notMem _ _ _ hz.A110_dead.2.1)] at h1
            exact mul_ne_zero (MvPolynomial.X_ne_zero _) hez_A110_ne h1
          have hA_y0_ne : evalZeroVar (w3Sub 0) (topASub P) ≠ 0 := hz.hA0ne
          let G2b1 := lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 * lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 *
            lowerB4 (polyFn P) 1 * X e01V * rename (lowerInitSub 0) (A110 P) * rename (lowerInitSub 2) (f11 P) *
            clearedUpperEval4 P 2 (f11 P) * clearedUpperEval4 P 3 (f11 P)
          have hG2b1 : evalZeroVar e03V G2b1 ≠ 0 := by
            have hez_ren (m : Fin 5) (v : NonTop4) (hmv : lowerInitSub m v = e03V) (Q : MvPolynomial NonTop4 K) :
                evalZeroVar e03V (rename (lowerInitSub m) Q) = rename (lowerInitSub m) (evalZeroVar v Q) := by
              refine MvPolynomial.funext fun g ↦ ?_
              rw [eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar, comp_update_lowerInitSub_eq m e03V v hmv.symm]
            simp only [G2b1, map_mul, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
              hez_ren 0 (w3Sub 2) (by decide), hez_ren 3 (w3Sub 0) (by decide),
              evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 1 = true),
              evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 2 = true),
              evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 4 = true),
              evalZeroVar_X_of_ne (by decide : e01V ≠ e03V),
              evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1
                (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf11_dead.2.2.2.2) hMA,
              evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (3 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
                hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1
                (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw) hMA]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hA_y2_ne)
                (rename_lowerInitSub_ne_zero 1 (topASub_ne_zero_of_allDeg hz.cand)))
                (rename_lowerInitSub_ne_zero 2 (topASub_ne_zero_of_allDeg hz.cand)))
                (rename_lowerInitSub_ne_zero 3 hA_y0_ne)) (rename_lowerInitSub_ne_zero 4 (topASub_ne_zero_of_allDeg hz.cand)))
                (rename_lowerInitSub_ne_zero 1 (topBSub_ne_zero_of_allDeg hz.cand))) (MvPolynomial.X_ne_zero _))
                (rename_lowerInitSub_ne_zero 0 hez_A110_ne)) (rename_lowerInitSub_ne_zero 2 hf11_ne))
                (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_ne hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1))
                (clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_ne hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1)
          have h0 : evalZeroVar e03V (upperDirectEval 3 f0 * upperDirectEval 2 g0 - upperDirectEval 2 f0 * upperDirectEval 3 g0) = 0 := by
            refine evalZeroVar_eq_zero_of_eval_zero_on_hyperplane e03V hG2b1 fun a hae haG ↦ ?_
            simp only [G2b1, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at haG
            obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hA2⟩, hA3⟩, hA4⟩, hB1⟩, he01⟩, hL0A⟩, hL2f⟩, hcl2⟩, hcl3⟩ := haG
            have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
              fin_cases m
              · exact hA0
              · exact hA1
              · exact hA2
              · exact hA3
              · exact hA4
            rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 a hA4] at hcl2
            rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 a hA4] at hcl3
            have hZ1 : lowerZ P id a 1 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hB1) hA1
            have hq := hz.Q1_1 a haA
            rw [hae, zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at hq
            have hfg := (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero hL0A hZ1) he01) hL2f)
            have hr2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hgf0_rel
            have hr3 := congrArg (MvPolynomial.eval (upperProf P a 3)) hgf0_rel
            simp only [map_mul] at hr2 hr3
            have hfac : eval (upperProf P a 2) (f11 P) * eval (upperProf P a 3) (f11 P) *
                (eval (upperProf P a 3) f0 * eval (upperProf P a 2) g0 - eval (upperProf P a 2) f0 * eval (upperProf P a 3) g0) = 0 := by
              linear_combination eval (upperProf P a 2) f0 * eval (upperProf P a 3) f0 * hfg -
                eval (upperProf P a 3) (f11 P) * eval (upperProf P a 3) f0 * hr2 +
                eval (upperProf P a 2) (f11 P) * eval (upperProf P a 2) f0 * hr3
            have hres := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (right_ne_zero_of_mul hcl2) (right_ne_zero_of_mul hcl3))
            simp only [map_sub, map_mul,
              eval_upperDirectEval (P := P) 3 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1 a,
              eval_upperDirectEval (P := P) 2 hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1 a,
              eval_upperDirectEval (P := P) 2 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1 a,
              eval_upperDirectEval (P := P) 3 hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1 a]
            exact hres
          -- Notice `e03V` is DEAD in `upperDirectEval 2/3 (f0/g0)` (`e03V = U_2.w13` with `w13 ∉ f0, g0`, and `e03V.1 3 = false`), so `evalZeroVar e03V` is the identity!
          have he03_fix (r : Fin 5) (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w3Sub 3 ∉ Q.vars)
              (hdir : ∀ u ∈ Q.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4, (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e03V) :
              evalZeroVar e03V (upperDirectEval r Q) = upperDirectEval r Q := by
            refine MvPolynomial.funext fun g ↦ ?_
            rw [eval_evalZeroVar, eval_upperDirectEval (P := P) r hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2,
              eval_upperDirectEval (P := P) r hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2]
            refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
            have hw : Cube.weight (Fin.insertNth r true u.1) < 4 := by
              have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                  Cube.weight (Fin.insertNth r true x.1) < 4 := by fin_cases r <;> decide
              exact hc u (fun h ↦ hQ.1 (h ▸ hu)) (fun h ↦ hQ.2.1 (h ▸ hu)) (fun h ↦ hQ.2.2.1 (h ▸ hu)) (fun h ↦ hQ.2.2.2 (h ▸ hu))
            rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
            exact Function.update_of_ne (hdir u hu hw) 0 g
          rw [map_sub, map_mul, map_mul,
            he03_fix 3 f0 ⟨hf0_dead.1, hf0_dead.2.1, hf0_dead.2.2.1, hf0_dead.2.2.2.1⟩ (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw),
            he03_fix 2 g0 ⟨hg0_dead.1, hg0_dead.2.1, hg0_dead.2.2.1, hg0_dead.2.2.2.1⟩ (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg0_dead.2.2.2.2.2),
            he03_fix 2 f0 ⟨hf0_dead.1, hf0_dead.2.1, hf0_dead.2.2.1, hf0_dead.2.2.2.1⟩ (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf0_dead.2.2.2.2.2),
            he03_fix 3 g0 ⟨hg0_dead.1, hg0_dead.2.1, hg0_dead.2.2.1, hg0_dead.2.2.2.1⟩ (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw)] at h0
          exact sub_eq_zero.mp h0
        -- Vary `e34V = U_2.w01` (absent from `U_3` direct coords!) in `hfg0_23` → `W_{w01}(g0, f0) = 0`!
        refine hW_w01_of_g0f0 ?_
        refine pairWronskian_eq_zero_of_solo_direct_upper hz.cand 2 e34V w01SubB (by decide) (by decide) (hg0_deg _) (hf0_deg _)
          (fun m _ hmem ↦ by
            exfalso; rcases upSlot_mem_w3Sub 2 m with h0 | h1 | h2 | h3
            · exact hg0_dead.1 (h0 ▸ hmem)
            · exact hg0_dead.2.1 (h1 ▸ hmem)
            · exact hg0_dead.2.2.1 (h2 ▸ hmem)
            · exact hg0_dead.2.2.2.1 (h3 ▸ hmem))
          (fun m _ hmem ↦ by
            exfalso; rcases upSlot_mem_w3Sub 2 m with h0 | h1 | h2 | h3
            · exact hf0_dead.1 (h0 ▸ hmem)
            · exact hf0_dead.2.1 (h1 ▸ hmem)
            · exact hf0_dead.2.2.1 (h2 ▸ hmem)
            · exact hf0_dead.2.2.2.1 (h3 ▸ hmem))
          (upperDirectEval 3 f0) (upperDirectEval_ne_zero 3 hf0_ne hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1)
          (fun a ↦ eval (upperProf P a 3) f0) (fun a ↦ eval (upperProf P a 3) g0)
          (fun a haG _ ↦ by rwa [eval_upperDirectEval (P := P) 3 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1] at haG)
          (fun a t ↦ eval_upperProf_update_indep hMA 3 e34V f0
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e34V.1 3 = false) u hw)
            (fun m _ hmem ↦ by
              exfalso; rcases upSlot_mem_w3Sub 3 m with h0 | h1 | h2 | h3
              · exact hf0_dead.1 (h0 ▸ hmem)
              · exact hf0_dead.2.1 (h1 ▸ hmem)
              · exact hf0_dead.2.2.1 (h2 ▸ hmem)
              · exact hf0_dead.2.2.2.1 (h3 ▸ hmem)) a t)
          (fun a t ↦ eval_upperProf_update_indep hMA 3 e34V g0
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e34V.1 3 = false) u hw)
            (fun m _ hmem ↦ by
              exfalso; rcases upSlot_mem_w3Sub 3 m with h0 | h1 | h2 | h3
              · exact hg0_dead.1 (h0 ▸ hmem)
              · exact hg0_dead.2.1 (h1 ▸ hmem)
              · exact hg0_dead.2.2.1 (h2 ▸ hmem)
              · exact hg0_dead.2.2.2.1 (h3 ▸ hmem)) a t)
          (fun a _ _ ↦ by
            have h0 := congrArg (MvPolynomial.eval a) hfg0_23
            simp only [map_mul,
              eval_upperDirectEval (P := P) 3 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1 a,
              eval_upperDirectEval (P := P) 2 hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1 a,
              eval_upperDirectEval (P := P) 2 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1 a,
              eval_upperDirectEval (P := P) 3 hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1 a] at h0
            linear_combination h0)
      · -- **Subcase 2b(ii) (`a110_10 = 0`, i.e., `y₂ ∣ A₁,₁₀`):** Steps 1–4 (`v_A = v_B` specialization)!
        push Not at ha110_10_ne
        set A110' := pderiv (w3Sub 2) (A110 P)
        have hA110_eq : A110 P = X (w3Sub 2) * A110' := by
          have h1 := hA110_d; rw [ha110_10_ne, mul_zero, zero_add] at h1
          have h2 : A110' = a110_01 + X w13SubB * a110_11 := by
            have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.A110_deg (w3Sub 2) w13SubB)
            change A110' = X w13SubB * a110_11 + a110_01 at hd; linear_combination hd
          rw [h2]; linear_combination h1
        have hA110'_ne : A110' ≠ 0 := fun h0 ↦ hz.A110_ne (by rw [hA110_eq, h0, mul_zero])
        have hA110'_deg : ∀ v, A110'.degreeOf v ≤ 1 := deg_le_one_pd hz.A110_deg _
        have hA110'_dead : w3Sub 0 ∉ A110'.vars ∧ w3Sub 1 ∉ A110'.vars ∧ w3Sub 2 ∉ A110'.vars ∧ w23SubB ∉ A110'.vars :=
          ⟨notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1,
           notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.2⟩
        have hW_A110' : pairWronskian A110' (f11 P) (w3Sub 3) = 0 := by
          have h2 : A110' = a110_01 + X w13SubB * a110_11 := by
            have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.A110_deg (w3Sub 2) w13SubB)
            change A110' = X w13SubB * a110_11 + a110_01 at hd; linear_combination hd
          rw [h2]; unfold pairWronskian at hWa110_01 hWa110_11 ⊢
          simp only [map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w13SubB ≠ w3Sub 3)]
          linear_combination hWa110_01 + X w13SubB * hWa110_11
        set A0' := evalZeroVar (w3Sub 3) A110'
        have hA0'_rel : A110' * f0 = f11 P * A0' := mul_evalZeroVar_eq_of_pairWronskian_zero (hA110'_deg _) (hf11_deg _) hW_A110'
        have hA0'_ne : A0' ≠ 0 := fun h0 ↦ mul_ne_zero hA110'_ne hf0_ne (by rw [hA0'_rel, h0, mul_zero])
        have hA0'_deg : ∀ v, A0'.degreeOf v ≤ 1 := deg_le_one_ez hA110'_deg _
        have hA0'_dead : w3Sub 0 ∉ A0'.vars ∧ w3Sub 1 ∉ A0'.vars ∧ w3Sub 2 ∉ A0'.vars ∧ w3Sub 3 ∉ A0'.vars ∧ w23SubB ∉ A0'.vars :=
          ⟨notMem_vars_ez_of_notMem _ _ _ hA110'_dead.1, notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.1,
           notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.2.1, notMem_vars_evalZeroVar _ _,
           notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.2.2⟩
        -- Step 1: `rename u2ToU1Sub (f11 P) ≠ 0` by `not_rename_u2ToU1_f11`!
        have hf11_nu2 : rename u2ToU1Sub (f11 P) ≠ 0 := hz.not_rename_u2ToU1_f11
        -- Step 2: At least one of `rename w23ToW13Sub (wronskianSub P u1SubB)` or `rename w23ToW13Sub (wronskianSub P u2SubB)` is nonzero!
        have hW_u12 : rename w23ToW13Sub (wronskianSub P u1SubB) ≠ 0 ∨ rename w23ToW13Sub (wronskianSub P u2SubB) ≠ 0 := by
          by_contra hboth; push Not at hboth
          obtain ⟨hWu1, hWu2⟩ := hboth
          set At := rename w23ToW13Sub (topASub P)
          set Bt := rename w23ToW13Sub (topBSub P)
          have hBt_eq : Bt = X (w3Sub 0) * X w13SubB ^ 2 * X (w3Sub 1) * X (w3Sub 2) * f11 P := by
            dsimp only [Bt]; rw [hz.B_eq, hz.B1_eq, hB111_eq]
            simp only [map_mul, rename_X, show w23ToW13Sub (w3Sub 0) = w3Sub 0 by decide,
              show w23ToW13Sub w23SubB = w13SubB by decide, show w23ToW13Sub (w3Sub 1) = w3Sub 1 by decide,
              show w23ToW13Sub w13SubB = w13SubB by decide, show w23ToW13Sub (w3Sub 2) = w3Sub 2 by decide,
              hren_w23_fix (f11 P) hf11_dead.2.2.2.1]; ring
          have hW_pw (v : NonTop4) (hv13 : v ≠ w13SubB) (hv23 : v ≠ w23SubB) (hWv : rename w23ToW13Sub (wronskianSub P v) = 0) :
              pairWronskian At Bt v = 0 := by
            have h1 : wronskianSub P v = pairWronskian (topASub P) (topBSub P) v := by unfold wronskianSub pairWronskian; ring
            rw [h1] at hWv
            unfold pairWronskian at hWv ⊢
            rw [map_sub, map_mul, map_mul, ← hren_pd v hv13 hv23 (topASub P) (degreeOf_topASub_le_one hMA v),
              ← hren_pd v hv13 hv23 (topBSub P) (degreeOf_topBSub_le_one hMA v)] at hWv
            exact hWv
          have hW1 := hW_pw u1SubB (by decide) (by decide) hWu1
          have hW2 := hW_pw u2SubB (by decide) (by decide) hWu2
          -- `u3 ↦ u1` collapse on `NonTop4`:
          let u3ToU1 : NonTop4 → NonTop4 := fun u ↦ if u = u3SubB then u1SubB else u
          have hs1_f11 : rename s1Collapse4 (f11 P) = 0 := by
            have h0 := hz.hBs1; rw [hz.B_eq, hz.B1_eq, hB111_eq] at h0
            simp only [map_mul, rename_X, show s1Collapse4 (w3Sub 0) = w3Sub 0 by decide,
              show s1Collapse4 w23SubB = w12SubB by decide, show s1Collapse4 (w3Sub 1) = w3Sub 1 by decide,
              show s1Collapse4 w13SubB = w12SubB by decide, show s1Collapse4 (w3Sub 2) = w3Sub 2 by decide] at h0
            exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (MvPolynomial.X_ne_zero _))).resolve_left
              (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)))).resolve_left
              (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
          have hf11_u23 : rename u2ToU1Sub (rename u3ToU1 (f11 P)) = 0 := by
            rw [rename_rename]
            have heq : rename (u2ToU1Sub ∘ u3ToU1) (f11 P) = rename s1Collapse4 (f11 P) :=
              rename_eq_of_eq_on_vars fun u hu ↦ by
                have hc : ∀ x : NonTop4, x ≠ w13SubB → x ≠ w23SubB → u2ToU1Sub (u3ToU1 x) = s1Collapse4 x := by decide
                exact hc u (fun h ↦ hf11_dead.2.2.2.2 (h ▸ hu)) (fun h ↦ hf11_dead.2.2.2.1 (h ▸ hu))
            rw [heq]; exact hs1_f11
          have hBt_u23 : rename u2ToU1Sub (rename u3ToU1 Bt) = 0 := by
            rw [hBt_eq]; simp only [map_mul, hf11_u23, mul_zero]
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
          have hAt_deg (v : NonTop4) (hv13 : v ≠ w13SubB) (hv23 : v ≠ w23SubB) : At.degreeOf v ≤ 1 :=
            (hdeg_ren w23ToW13Sub v (by simp [w23ToW13Sub, hv23]) (fun x hx ↦ by
              by_cases h23 : x = w23SubB
              · subst h23; simp [w23ToW13Sub] at hx; exact absurd hx.symm hv13
              · simpa [w23ToW13Sub, h23] using hx) (topASub P) (degreeOf_topASub_le_one hMA v)).1
          have hBt_deg (v : NonTop4) (hv13 : v ≠ w13SubB) (hv23 : v ≠ w23SubB) : Bt.degreeOf v ≤ 1 :=
            (hdeg_ren w23ToW13Sub v (by simp [w23ToW13Sub, hv23]) (fun x hx ↦ by
              by_cases h23 : x = w23SubB
              · subst h23; simp [w23ToW13Sub] at hx; exact absurd hx.symm hv13
              · simpa [w23ToW13Sub, h23] using hx) (topBSub P) (degreeOf_topBSub_le_one hMA v)).1
          have hW2_u3 : pairWronskian (rename u3ToU1 At) (rename u3ToU1 Bt) u2SubB = 0 := by
            have h0 := congrArg (rename u3ToU1) hW2
            have hA2 := hdeg_ren u3ToU1 u2SubB (by decide) (by decide) At (hAt_deg u2SubB (by decide) (by decide))
            have hB2 := hdeg_ren u3ToU1 u2SubB (by decide) (by decide) Bt (hBt_deg u2SubB (by decide) (by decide))
            unfold pairWronskian at h0 ⊢; rw [map_zero, map_sub, map_mul, map_mul, ← hA2.2, ← hB2.2] at h0; exact h0
          rw [pairWronskian_u2_of_rename_u2ToU1_eq_zero
            (hdeg_ren u3ToU1 u2SubB (by decide) (by decide) At (hAt_deg u2SubB (by decide) (by decide))).1
            (hdeg_ren u3ToU1 u2SubB (by decide) (by decide) Bt (hBt_deg u2SubB (by decide) (by decide))).1 hBt_u23,
            neg_eq_zero] at hW2_u3
          have hAt_u23_ne : rename u2ToU1Sub (rename u3ToU1 At) ≠ 0 := fun h0 ↦ by
            have h1 := congrArg (rename s1Collapse4) h0
            rw [map_zero, rename_rename, rename_rename, rename_rename] at h1
            have hcomp : ((s1Collapse4 ∘ u2ToU1Sub) ∘ u3ToU1) ∘ w23ToW13Sub = s1Collapse4 :=
              funext (by decide : ∀ u : NonTop4, s1Collapse4 (u2ToU1Sub (u3ToU1 (w23ToW13Sub u))) = s1Collapse4 u)
            rw [hcomp] at h1; exact hz.hAs1 h1
          have hBt_u3_pd0 : pderiv u2SubB (rename u3ToU1 Bt) = 0 := (mul_eq_zero.mp hW2_u3).resolve_right hAt_u23_ne
          have hBt_u3 : rename u3ToU1 Bt = 0 := by
            have hsub : rename u3ToU1 Bt = rename u2ToU1Sub (rename u3ToU1 Bt) +
                (X u2SubB - X u1SubB) * pderiv u2SubB (rename u3ToU1 Bt) := by
              apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro g
              have hd := (hdeg_ren u3ToU1 u2SubB (by decide) (by decide) Bt (hBt_deg u2SubB (by decide) (by decide))).1
              have h1 := eval_update_linear hd g (g u2SubB); rw [update_eq_self] at h1
              have h2 := eval_update_linear hd g (g u1SubB)
              have hren : eval g (rename u2ToU1Sub (rename u3ToU1 Bt)) = eval (update g u2SubB (g u1SubB)) (rename u3ToU1 Bt) := by
                rw [eval_rename]
                exact eval_eq_of_eq_on_vars fun u _ ↦ by
                  dsimp only [Function.comp_apply]; by_cases hu : u = u2SubB <;> simp [u2ToU1Sub, hu]
              simp only [map_sub, map_add, map_mul, eval_X, hren]; linear_combination h1 - h2
            rw [hBt_u23, hBt_u3_pd0, mul_zero, add_zero] at hsub; exact hsub
          let u1ToU3 : NonTop4 → NonTop4 := fun u ↦ if u = u1SubB then u3SubB else u
          have hBt_u1 : rename u1ToU3 Bt = 0 := by
            refine funext_zero_of_eval_zero fun g ↦ ?_
            have h0 := congrArg (MvPolynomial.eval (update g u1SubB (g u3SubB))) hBt_u3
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
          have hW1_fac : -(pderiv u1SubB Bt * rename u1ToU3 At) = 0 := by
            have hA := hsub1 At (hAt_deg u1SubB (by decide) (by decide))
            have hB := hsub1 Bt (hBt_deg u1SubB (by decide) (by decide))
            rw [hBt_u1, zero_add] at hB
            unfold pairWronskian at hW1
            linear_combination hW1 + pderiv u1SubB Bt * hA - pderiv u1SubB At * hB
          have hAt_u1_ne : rename u1ToU3 At ≠ 0 := fun h0 ↦ by
            let swap13 : NonTop4 → NonTop4 := fun u ↦ if u = u1SubB then u3SubB else if u = u3SubB then u1SubB else u
            have h1 := congrArg (rename (swap13 ∘ s1Collapse4)) h0
            rw [map_zero, rename_rename, rename_rename] at h1
            have hcomp : ((swap13 ∘ s1Collapse4) ∘ u1ToU3) ∘ w23ToW13Sub = swap13 ∘ s1Collapse4 :=
              funext (by decide : ∀ u : NonTop4, swap13 (s1Collapse4 (u1ToU3 (w23ToW13Sub u))) = swap13 (s1Collapse4 u))
            rw [hcomp, ← rename_rename] at h1
            have h2 := congrArg (rename swap13) h1
            rw [map_zero, rename_rename, show swap13 ∘ swap13 = id from funext (by decide : ∀ u : NonTop4, swap13 (swap13 u) = u), rename_id] at h2
            exact hz.hAs1 h2
          have hBt_pd1 : pderiv u1SubB Bt = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hW1_fac)).resolve_right hAt_u1_ne
          have hBt_0 : Bt = 0 := by
            have hB := hsub1 Bt (hBt_deg u1SubB (by decide) (by decide)); rwa [hBt_u1, hBt_pd1, mul_zero, add_zero] at hB
          rw [hBt_eq] at hBt_0
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (pow_ne_zero 2 (MvPolynomial.X_ne_zero _)))
            (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) hf11_ne hBt_0
        -- Step 3: From `hz.AZ2_cleared`, derive `(AZ2-4d')` and prove `rename w12ToW02Sub A0' = 0 → rename w12ToW02Sub f0 = 0`!
        have hAZ2_imp : rename w12ToW02Sub A0' = 0 → rename w12ToW02Sub f0 = 0 := by
          intro hA0'_w
          have hAZ2_4d :
              rename (lowerInitSub 2) f0 * rename (lowerInitSub 0) A0' * X e13V * upperDirectEval 0 f0 * upperDirectEval 2 g0 =
              rename (lowerInitSub 2) g0 * X w23_3V * rename (lowerInitSub 0) f0 * upperDirectEval 0 A0' * upperDirectEval 2 f0 := by
            apply sub_eq_zero.mp
            let G := (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 3 *
              X w13_3V * X e23V * X e03V * rename (lowerInitSub 2) (f11 P) * rename (lowerInitSub 0) (f11 P) *
              clearedUpperEval4 P 0 (f11 P) * clearedUpperEval4 P 2 (f11 P)
            have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (hB_ne 3)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
              (MvPolynomial.X_ne_zero _)) (rename_lowerInitSub_ne_zero 2 hf11_ne)) (rename_lowerInitSub_ne_zero 0 hf11_ne))
              (clearedUpperEval4_ne_zero hz.cand (by decide : (0 : Fin 5) ≠ 4) hf11_deg hf11_ne hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1))
              (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_ne hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1)
            refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
            by_cases hb : eval b G = 0
            · rw [map_mul, hb, mul_zero]
            · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
              simp only [G, map_mul, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at hb
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨hprod, hbB3⟩, hbw13⟩, hbe23⟩, hbe03⟩, hbL2f⟩, hbL0f⟩, hbcl0⟩, hbcl2⟩ := hb
              have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hprod) m (Finset.mem_univ m)
              rw [eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 b (hbA 4)] at hbcl0
              rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 b (hbA 4)] at hbcl2
              have hZ3 : lowerZ P id b 3 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hbB3) (hbA 3)
              have h0 := congrArg (MvPolynomial.eval b) hz.AZ2_cleared
              simp only [map_mul, eval_rename,
                eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4) hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b (hbA 3) (hbA 4),
                eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4) hz.A011_deg hz.A011_dead.1 hz.A011_dead.2.1 b (hbA 3) (hbA 4),
                eval_clearedUpperEval34 (by decide : (0 : Fin 5) ≠ 3) (by decide : (0 : Fin 5) ≠ 4) hz.A110_deg hz.A110_dead.1 hz.A110_dead.2.1 b (hbA 3) (hbA 4),
                eval_clearedUpperEval34 (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4) hz.B111_deg hz.B111_dead.1 hz.B111_dead.2.1 b (hbA 3) (hbA 4)] at h0
              rw [hA011_eq, hB111_eq, hA110_eq] at h0
              simp only [map_mul, eval_X,
                show (b ∘ lowerInitSub 2) w13SubB = b w13_3V from congrArg b (by decide),
                show (b ∘ lowerInitSub 2) (w3Sub 2) = b e23V from congrArg b (by decide),
                show (b ∘ lowerInitSub 0) w13SubB = b w23_3V from congrArg b (by decide),
                show (b ∘ lowerInitSub 0) (w3Sub 2) = b e03V from congrArg b (by decide),
                upperProf_eq_of_lt_eq P b 0 w13SubB e13V (by decide) (by decide),
                upperProf_eq_of_lt_eq P b 2 w13SubB e03V (by decide) (by decide),
                show upperProf P b 0 (w3Sub 2) = lowerZ P id b 3 by
                  rw [← show upSlot 0 3 = w3Sub 2 by decide]; exact upperProf_upSlot P b (by decide),
                show upperProf P b 2 (w3Sub 2) = lowerZ P id b 3 by
                  rw [← show upSlot 2 3 = w3Sub 2 by decide]; exact upperProf_upSlot P b (by decide)] at h0
              have hrL2 := congrArg (MvPolynomial.eval (b ∘ lowerInitSub 2)) hgf0_rel
              have hrL0 := congrArg (MvPolynomial.eval (b ∘ lowerInitSub 0)) hA0'_rel
              have hrU0 := congrArg (MvPolynomial.eval (upperProf P b 0)) hA0'_rel
              have hrU2 := congrArg (MvPolynomial.eval (upperProf P b 2)) hgf0_rel
              simp only [map_mul] at hrL2 hrL0 hrU0 hrU2
              have hfac : (eval b (lowerA4 (polyFn P) 3) * eval b (lowerA4 (polyFn P) 4)) ^ 2 *
                  b w13_3V * b e23V * b e03V ^ 2 * lowerZ P id b 3 ^ 2 *
                  eval (b ∘ lowerInitSub 2) (f11 P) * eval (b ∘ lowerInitSub 0) (f11 P) *
                  eval (upperProf P b 0) (f11 P) * eval (upperProf P b 2) (f11 P) *
                  (eval (b ∘ lowerInitSub 2) f0 * eval (b ∘ lowerInitSub 0) A0' * b e13V * eval (upperProf P b 0) f0 * eval (upperProf P b 2) g0 -
                   eval (b ∘ lowerInitSub 2) g0 * b w23_3V * eval (b ∘ lowerInitSub 0) f0 * eval (upperProf P b 0) A0' * eval (upperProf P b 2) f0) = 0 := by
                linear_combination eval (b ∘ lowerInitSub 2) f0 * eval (b ∘ lowerInitSub 0) f0 * eval (upperProf P b 0) f0 * eval (upperProf P b 2) f0 * h0 -
                  (eval b (lowerA4 (polyFn P) 3) * eval b (lowerA4 (polyFn P) 4)) ^ 2 * b w13_3V * b e23V * b e03V ^ 2 * lowerZ P id b 3 ^ 2 *
                    eval (b ∘ lowerInitSub 2) (f11 P) * eval (upperProf P b 0) (f11 P) * eval (b ∘ lowerInitSub 2) f0 * eval (upperProf P b 0) f0 *
                    (eval (upperProf P b 2) (g11 P) * eval (upperProf P b 2) f0 * b e13V * hrL0 +
                     eval (b ∘ lowerInitSub 0) (f11 P) * eval (b ∘ lowerInitSub 0) A0' * b e13V * hrU2) +
                  (eval b (lowerA4 (polyFn P) 3) * eval b (lowerA4 (polyFn P) 4)) ^ 2 * b w13_3V * b e23V * b e03V ^ 2 * lowerZ P id b 3 ^ 2 *
                    eval (b ∘ lowerInitSub 0) (f11 P) * eval (upperProf P b 2) (f11 P) * eval (b ∘ lowerInitSub 0) f0 * eval (upperProf P b 2) f0 *
                    (eval (upperProf P b 0) A110' * eval (upperProf P b 0) f0 * b w23_3V * hrL2 +
                     eval (b ∘ lowerInitSub 2) (f11 P) * eval (b ∘ lowerInitSub 2) g0 * b w23_3V * hrU0)
              have hres := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (hbA 3) (hbA 4))) hbw13) hbe23)
                (pow_ne_zero 2 hbe03)) (pow_ne_zero 2 hZ3)) hbL2f) hbL0f) (right_ne_zero_of_mul hbcl0)) (right_ne_zero_of_mul hbcl2))
              simp only [map_sub, map_mul, eval_rename, eval_X,
                eval_upperDirectEval (P := P) 0 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1 b,
                eval_upperDirectEval (P := P) 2 hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1 b,
                eval_upperDirectEval (P := P) 0 hA0'_dead.1 hA0'_dead.2.1 hA0'_dead.2.2.1 hA0'_dead.2.2.2.1 b,
                eval_upperDirectEval (P := P) 2 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1 b]
              exact hres
          -- Apply `rename e14ToE24Init` to `hAZ2_4d`!
          have h0 := congrArg (rename e14ToE24Init) hAZ2_4d
          have hU0_ren (Q : MvPolynomial NonTop4 K) (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars)
              (hQ2 : w3Sub 2 ∉ Q.vars) (hQ3 : w3Sub 3 ∉ Q.vars) :
              rename e14ToE24Init (upperDirectEval 0 Q) = upperDirectEval 0 (rename w12ToW02Sub Q) := by
            have hnot_w (j : Fin 4) : w3Sub j ∉ (rename w12ToW02Sub Q).vars :=
              hnotMem_rename w12ToW02Sub Q (w3Sub j) fun x hx heq ↦ by
                have hxj : x = w3Sub j := (by decide : ∀ y : NonTop4, ∀ k : Fin 4, w12ToW02Sub y = w3Sub k → y = w3Sub k) x j heq
                fin_cases j
                · exact hQ0 (hxj ▸ hx)
                · exact hQ1 (hxj ▸ hx)
                · exact hQ2 (hxj ▸ hx)
                · exact hQ3 (hxj ▸ hx)
            refine MvPolynomial.funext fun g ↦ ?_
            rw [eval_rename, eval_upperDirectEval (P := P) 0 hQ0 hQ1 hQ2 hQ3,
              eval_upperDirectEval (P := P) 0 (hnot_w 0) (hnot_w 1) (hnot_w 2) (hnot_w 3), eval_rename]
            refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
            have hw : Cube.weight (Fin.insertNth 0 true u.1) < 4 := by
              have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                  Cube.weight (Fin.insertNth 0 true x.1) < 4 := by decide
              exact hc u (fun h ↦ hQ0 (h ▸ hu)) (fun h ↦ hQ1 (h ▸ hu)) (fun h ↦ hQ2 (h ▸ hu)) (fun h ↦ hQ3 (h ▸ hu))
            have hw' : Cube.weight (Fin.insertNth 0 true (w12ToW02Sub u).1) < 4 := by
              have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                  Cube.weight (Fin.insertNth 0 true (w12ToW02Sub x).1) < 4 := by decide
              exact hc u (fun h ↦ hQ0 (h ▸ hu)) (fun h ↦ hQ1 (h ▸ hu)) (fun h ↦ hQ2 (h ▸ hu)) (fun h ↦ hQ3 (h ▸ hu))
            dsimp only [Function.comp_apply]
            rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 (w12ToW02Sub u) hw']
            have hmap : e14ToE24Init ⟨Fin.insertNth 0 true u.1, hw⟩ = ⟨Fin.insertNth 0 true (w12ToW02Sub u).1, hw'⟩ := by
              by_cases huw : u = w12SubB
              · subst huw
                exact (by decide : ∀ h1 h2, e14ToE24Init ⟨Fin.insertNth 0 true w12SubB.1, h1⟩ = ⟨Fin.insertNth 0 true (w12ToW02Sub w12SubB).1, h2⟩) hw hw'
              · have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e14V := fun heq ↦ huw (by
                  have h' : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) = ⟨Fin.insertNth 0 true w12SubB.1, by decide⟩ :=
                    heq.trans (Subtype.ext (by dsimp only; decide))
                  exact Subtype.ext (insertNth_bool_injective 0 true (congrArg Subtype.val h')))
                simp only [e14ToE24Init, w12ToW02Sub, hne, huw, ↓reduceIte]
            exact congrArg g hmap
          have hL_fix (m : Fin 5) (hm : m = 0 ∨ m = 2) (Q : MvPolynomial NonTop4 K) :
              rename e14ToE24Init (rename (lowerInitSub m) Q) = rename (lowerInitSub m) Q := by
            rw [rename_rename]
            have hc : e14ToE24Init ∘ lowerInitSub m = lowerInitSub m :=
              funext fun u ↦ (by rcases hm with rfl | rfl <;> decide : ∀ x : NonTop4, e14ToE24Init (lowerInitSub m x) = lowerInitSub m x) u
            rw [hc]
          have hU2_g0_ne : rename e14ToE24Init (upperDirectEval 2 g0) ≠ 0 := by
            intro hz0
            -- `e14ToE24Init` is INJECTIVE on `U_2` direct coords (since `e24V.1 2 = false`, absent from `U_2` direct!), so undo with `e24V ↦ e14V`!
            let back : InitialVertex 4 → InitialVertex 4 := fun w ↦ if w = e24V then e14V else w
            have h1 := congrArg (rename back) hz0
            rw [map_zero, rename_rename] at h1
            have heq : rename (back ∘ e14ToE24Init) (upperDirectEval 2 g0) = upperDirectEval 2 g0 := by
              refine MvPolynomial.funext fun g ↦ ?_
              rw [eval_rename, eval_upperDirectEval (P := P) 2 hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1,
                eval_upperDirectEval (P := P) 2 hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1]
              refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
              have hw : Cube.weight (Fin.insertNth 2 true u.1) < 4 := by
                have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                    Cube.weight (Fin.insertNth 2 true x.1) < 4 := by decide
                exact hc u (fun h ↦ hg0_dead.1 (h ▸ hu)) (fun h ↦ hg0_dead.2.1 (h ▸ hu)) (fun h ↦ hg0_dead.2.2.1 (h ▸ hu)) (fun h ↦ hg0_dead.2.2.2.1 (h ▸ hu))
              rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
              have hne24 : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e24V :=
                upper_dir_ne_of_bit_false (by decide : e24V.1 2 = false) u hw
              by_cases h14 : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) = e14V
              · simp [back, e14ToE24Init, h14]
              · simp [back, e14ToE24Init, h14, hne24]
            rw [heq] at h1
            exact upperDirectEval_ne_zero 2 hg0_ne hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1 h1
          simp only [map_mul, rename_X, show e14ToE24Init e13V = e13V by decide,
            hL_fix 0 (Or.inl rfl), hL_fix 2 (Or.inr rfl),
            hU0_ren f0 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1,
            hU0_ren A0' hA0'_dead.1 hA0'_dead.2.1 hA0'_dead.2.2.1 hA0'_dead.2.2.2.1,
            hA0'_w, show upperDirectEval 0 (0 : MvPolynomial NonTop4 K) = 0 by simp [upperDirectEval],
            mul_zero, zero_mul] at h0
          have hU0_f0_0 : upperDirectEval 0 (rename w12ToW02Sub f0) = 0 :=
            (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hU2_g0_ne)).resolve_left
              (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 2 hf0_ne) (rename_lowerInitSub_ne_zero 0 hA0'_ne))
                (MvPolynomial.X_ne_zero _))
          by_contra hne
          have hnot_w (j : Fin 4) : w3Sub j ∉ (rename w12ToW02Sub f0).vars :=
            hnotMem_rename w12ToW02Sub f0 (w3Sub j) fun x hx heq ↦ by
              have hxj : x = w3Sub j := (by decide : ∀ y : NonTop4, ∀ k : Fin 4, w12ToW02Sub y = w3Sub k → y = w3Sub k) x j heq
              fin_cases j
              · exact hf0_dead.1 (hxj ▸ hx)
              · exact hf0_dead.2.1 (hxj ▸ hx)
              · exact hf0_dead.2.2.1 (hxj ▸ hx)
              · exact hf0_dead.2.2.2.1 (hxj ▸ hx)
          exact upperDirectEval_ne_zero 0 hne (hnot_w 0) (hnot_w 1) (hnot_w 2) (hnot_w 3) hU0_f0_0
        -- Step 4: Specialize `v_A = v_B` (`vAToVBInit`) in `(Q1-1'')`, vary `e34V = U_2.w01` (fixing `Z_4` via `hW_ren`!) → `W_{w01}(g0, f0) = 0`!
        obtain ⟨tA0, tf0, htA0_ne, htA0_w_ne, hA0_fac⟩ :
            ∃ (tA0 tf0 : MvPolynomial NonTop4 K), tA0 ≠ 0 ∧ rename w12ToW02Sub tA0 ≠ 0 ∧
              (A0' = tA0 ∧ f0 = tf0 ∨ A0' = (X w12SubB - X w02SubB) * tA0 ∧ f0 = (X w12SubB - X w02SubB) * tf0) := by
          by_cases hw : rename w12ToW02Sub A0' = 0
          · have hfw := hAZ2_imp hw
            have hsub (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf w12SubB ≤ 1) (hQw : rename w12ToW02Sub Q = 0) :
                Q = (X w12SubB - X w02SubB) * pderiv w12SubB Q := by
              apply sub_eq_zero.mp; apply funext_zero_of_eval_zero; intro g
              have h1 := eval_update_linear hQd g (g w12SubB); rw [update_eq_self] at h1
              have h2 := eval_update_linear hQd g (g w02SubB)
              have hren : eval g (rename w12ToW02Sub Q) = eval (update g w12SubB (g w02SubB)) Q := by
                rw [eval_rename]
                exact eval_eq_of_eq_on_vars fun u _ ↦ by
                  dsimp only [Function.comp_apply]; by_cases hu : u = w12SubB <;> simp [w12ToW02Sub, hu]
              rw [hQw, map_zero] at hren; simp only [map_sub, map_mul, eval_X]; linear_combination h1 - h2 + hren.symm
            have hA_eq := hsub A0' (hA0'_deg w12SubB) hw
            have hf_eq := hsub f0 (hf0_deg w12SubB) hfw
            have hpdA_ne : pderiv w12SubB A0' ≠ 0 := fun h0 ↦ hA0'_ne (by rw [hA_eq, h0, mul_zero])
            have hpdA_fix : rename w12ToW02Sub (pderiv w12SubB A0') = pderiv w12SubB A0' := by
              simpa using (rename_eq_of_eq_on_vars (f := pderiv w12SubB A0') (g₁ := w12ToW02Sub) (g₂ := id) fun u hu ↦ by
                simp [w12ToW02Sub, show u ≠ w12SubB from fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA0'_deg w12SubB) (h ▸ hu)])
            exact ⟨pderiv w12SubB A0', pderiv w12SubB f0, hpdA_ne, by rwa [hpdA_fix], Or.inr ⟨hA_eq, hf_eq⟩⟩
          · exact ⟨A0', f0, hA0'_ne, hw, Or.inl ⟨rfl, rfl⟩⟩
        -- Prove cleared `(Q1-1'')` with `(tA0, tf0)`!
        have hQ1_pp :
            rename (lowerInitSub 0) tA0 * (-lowerB4 (polyFn P) 1) * X e01V * rename (lowerInitSub 2) (f11 P) *
              (clearedUpperEval4 P 3 (f11 P) * upperDirectEval 2 g0 - upperDirectEval 2 f0 * clearedUpperEval4 P 3 (g11 P)) +
            X w23_3V * rename (lowerInitSub 0) tf0 * upperDirectEval 2 f0 *
              (rename (lowerInitSub 2) (f11 P) *
                (lowerA4 (polyFn P) 1 * X e01V * clearedUpperEval4 P 3 a110_01 +
                  (-lowerB4 (polyFn P) 1) * clearedUpperEval4 P 3 a101_01 +
                  X e01V * (-lowerB4 (polyFn P) 1) * clearedUpperEval4 P 3 a111_01) -
               rename (lowerInitSub 2) (g11 P) *
                ((-lowerB4 (polyFn P) 1) * clearedUpperEval4 P 3 a101_10 +
                  X e01V * (-lowerB4 (polyFn P) 1) * clearedUpperEval4 P 3 a111_10)) = 0 := by
          let G := (∏ m : Fin 5, lowerA4 (polyFn P) m) * X e03V * rename (lowerInitSub 0) (f11 P) *
            clearedUpperEval4 P 2 (f11 P) * (X vAV - X vBV)
          have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (MvPolynomial.X_ne_zero _))
            (rename_lowerInitSub_ne_zero 0 hf11_ne))
            (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_ne hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1))
            (sub_ne_zero.mpr (by intro h0; have := congrArg (eval (update (fun _ ↦ (0 : K)) vAV 1)) h0; simp [show vBV ≠ vAV by decide] at this))
          refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
          by_cases hb : eval b G = 0
          · rw [map_mul, hb, mul_zero]
          · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
            simp only [G, map_mul, map_sub, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at hb
            obtain ⟨⟨⟨⟨hprod, hbe03⟩, hbL0f⟩, hbcl2⟩, hdiff⟩ := hb
            have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp hprod) m (Finset.mem_univ m)
            rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 b (hbA 4)] at hbcl2
            have hq := hz.Q1_1 b hbA
            change eval (b ∘ lowerInitSub 0) (A110 P) * lowerZ P id b 1 * b e01V * eval (b ∘ lowerInitSub 2) (f11 P) *
                (eval (upperProf P b 3) (f11 P) * eval (upperProf P b 2) (g11 P) -
                  eval (upperProf P b 2) (f11 P) * eval (upperProf P b 3) (g11 P)) +
              b e03V * b w23_3V * eval (b ∘ lowerInitSub 0) (f11 P) * eval (upperProf P b 2) (f11 P) *
                (eval (b ∘ lowerInitSub 2) (f11 P) *
                  (b e01V * eval (upperProf P b 3) a110_01 +
                    lowerZ P id b 1 * eval (upperProf P b 3) a101_01 +
                    b e01V * lowerZ P id b 1 * eval (upperProf P b 3) a111_01) -
                 eval (b ∘ lowerInitSub 2) (g11 P) *
                  (b e01V * eval (upperProf P b 3) a110_10 +
                    lowerZ P id b 1 * eval (upperProf P b 3) a101_10 +
                    b e01V * lowerZ P id b 1 * eval (upperProf P b 3) a111_10)) = 0 at hq
            rw [hA110_eq, ha110_10_ne, map_zero, mul_zero, zero_add] at hq
            have hL0A : eval (b ∘ lowerInitSub 0) (X (w3Sub 2) * A110') = b e03V * eval (b ∘ lowerInitSub 0) A110' := by
              rw [map_mul, eval_X, show (b ∘ lowerInitSub 0) (w3Sub 2) = b e03V from congrArg b (by decide)]
            rw [hL0A] at hq
            have hrL0 := congrArg (MvPolynomial.eval (b ∘ lowerInitSub 0)) hA0'_rel
            have hrU2 := congrArg (MvPolynomial.eval (upperProf P b 2)) hgf0_rel
            simp only [map_mul] at hrL0 hrU2
            have hfac1 : b e03V * eval (b ∘ lowerInitSub 0) (f11 P) * eval (upperProf P b 2) (f11 P) *
                (eval (b ∘ lowerInitSub 0) A0' * lowerZ P id b 1 * b e01V * eval (b ∘ lowerInitSub 2) (f11 P) *
                  (eval (upperProf P b 3) (f11 P) * eval (upperProf P b 2) g0 - eval (upperProf P b 2) f0 * eval (upperProf P b 3) (g11 P)) +
                 b w23_3V * eval (b ∘ lowerInitSub 0) f0 * eval (upperProf P b 2) f0 *
                  (eval (b ∘ lowerInitSub 2) (f11 P) * (b e01V * eval (upperProf P b 3) a110_01 + lowerZ P id b 1 * eval (upperProf P b 3) a101_01 +
                    b e01V * lowerZ P id b 1 * eval (upperProf P b 3) a111_01) -
                   eval (b ∘ lowerInitSub 2) (g11 P) * (lowerZ P id b 1 * eval (upperProf P b 3) a101_10 +
                    b e01V * lowerZ P id b 1 * eval (upperProf P b 3) a111_10))) = 0 := by
              linear_combination eval (b ∘ lowerInitSub 0) f0 * eval (upperProf P b 2) f0 * hq -
                b e03V * lowerZ P id b 1 * b e01V * eval (b ∘ lowerInitSub 2) (f11 P) *
                  (eval (upperProf P b 2) f0 * (eval (upperProf P b 3) (f11 P) * eval (upperProf P b 2) (g11 P) -
                    eval (upperProf P b 2) (f11 P) * eval (upperProf P b 3) (g11 P)) * hrL0 +
                   eval (b ∘ lowerInitSub 0) (f11 P) * eval (b ∘ lowerInitSub 0) A0' * eval (upperProf P b 3) (f11 P) * hrU2)
            have h1 := (mul_eq_zero.mp hfac1).resolve_left (mul_ne_zero (mul_ne_zero hbe03 hbL0f) (right_ne_zero_of_mul hbcl2))
            have h2 : eval (b ∘ lowerInitSub 0) tA0 * lowerZ P id b 1 * b e01V * eval (b ∘ lowerInitSub 2) (f11 P) *
                (eval (upperProf P b 3) (f11 P) * eval (upperProf P b 2) g0 - eval (upperProf P b 2) f0 * eval (upperProf P b 3) (g11 P)) +
              b w23_3V * eval (b ∘ lowerInitSub 0) tf0 * eval (upperProf P b 2) f0 *
                (eval (b ∘ lowerInitSub 2) (f11 P) * (b e01V * eval (upperProf P b 3) a110_01 + lowerZ P id b 1 * eval (upperProf P b 3) a101_01 +
                  b e01V * lowerZ P id b 1 * eval (upperProf P b 3) a111_01) -
                 eval (b ∘ lowerInitSub 2) (g11 P) * (lowerZ P id b 1 * eval (upperProf P b 3) a101_10 +
                  b e01V * lowerZ P id b 1 * eval (upperProf P b 3) a111_10)) = 0 := by
              rcases hA0_fac with ⟨rfl, rfl⟩ | ⟨hA, hf⟩
              · exact h1
              · have hA_ev : eval (b ∘ lowerInitSub 0) A0' = (b vAV - b vBV) * eval (b ∘ lowerInitSub 0) tA0 := by
                  rw [hA]; simp only [map_mul, map_sub, eval_X, show (b ∘ lowerInitSub 0) w12SubB = b vAV from congrArg b (by decide),
                    show (b ∘ lowerInitSub 0) w02SubB = b vBV from congrArg b (by decide)]
                have hf_ev : eval (b ∘ lowerInitSub 0) f0 = (b vAV - b vBV) * eval (b ∘ lowerInitSub 0) tf0 := by
                  rw [hf]; simp only [map_mul, map_sub, eval_X, show (b ∘ lowerInitSub 0) w12SubB = b vAV from congrArg b (by decide),
                    show (b ∘ lowerInitSub 0) w02SubB = b vBV from congrArg b (by decide)]
                rw [hA_ev, hf_ev] at h1
                refine (mul_eq_zero.mp ?_).resolve_left hdiff
                linear_combination h1
            have hZ1_eq : eval b (lowerA4 (polyFn P) 1) * lowerZ P id b 1 = -eval b (lowerB4 (polyFn P) 1) := by
              unfold lowerZ; simp only [Function.comp_id]; exact mul_div_cancel₀ _ (hbA 1)
            simp only [map_add, map_sub, map_mul, map_neg, eval_X, eval_rename,
              eval_upperDirectEval (P := P) 2 hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1 b,
              eval_upperDirectEval (P := P) 2 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1 b,
              eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 b (hbA 4),
              eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg11_deg hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 b (hbA 4),
              eval_clearedUpperEval4 (Q := a110_01) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _)
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)))) b (hbA 4),
              eval_clearedUpperEval4 (Q := a101_01) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _)
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2)))) b (hbA 4),
              eval_clearedUpperEval4 (Q := a111_01) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _)
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)))) b (hbA 4),
              eval_clearedUpperEval4 (Q := a101_10) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _)
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1))
                (notMem_vars_evalZeroVar _ _) b (hbA 4),
              eval_clearedUpperEval4 (Q := a111_10) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _)
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1))
                (notMem_vars_evalZeroVar _ _) b (hbA 4)]
            rw [← hZ1_eq]
            linear_combination eval b (lowerA4 (polyFn P) 1) * eval b (lowerA4 (polyFn P) 4) * h2
        -- Prove `rename vAToVBInit (clearedUpperEval4 P 3 (f11 P)) ≠ 0` using `hW_u12` + `hf11_nu2`!
        have hL4A_vA_ne : rename vAToVBInit (lowerA4 (polyFn P) 4) ≠ 0 := by
          rw [lowerA4_eq_rename_topASub hMA, rename_rename,
            show vAToVBInit ∘ lowerInitSub 4 = lowerInitSub 4 ∘ w23ToW13Sub from funext vAToVBInit_comp_lowerInitSub_4, ← rename_rename]
          refine rename_lowerInitSub_ne_zero 4 fun h0 ↦ ?_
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
        have hf11_U3_vA_ne : rename vAToVBInit (clearedUpperEval4 P 3 (f11 P)) ≠ 0 := by
          intro hcl0
          obtain ⟨s, hs, hWs⟩ : ∃ s : NonTop4, (s = u1SubB ∨ s = u2SubB) ∧ rename w23ToW13Sub (wronskianSub P s) ≠ 0 :=
            hW_u12.elim (fun h ↦ ⟨u1SubB, Or.inl rfl, h⟩) (fun h ↦ ⟨u2SubB, Or.inr rfl, h⟩)
          set vs : InitialVertex 4 := lowerInitSub 4 s
          have hvs_bit3 : vs.1 3 = false := by rcases hs with rfl | rfl <;> decide
          have hvs_fix : ∀ w : InitialVertex 4, vAToVBInit w = vs ↔ w = vs := by rcases hs with rfl | rfl <;> decide
          have hW_L4_ne : rename (vAToVBInit ∘ lowerInitSub 4) (wronskianSub P s) ≠ 0 := by
            rw [show vAToVBInit ∘ lowerInitSub 4 = lowerInitSub 4 ∘ w23ToW13Sub from funext vAToVBInit_comp_lowerInitSub_4, ← rename_rename]
            exact rename_lowerInitSub_ne_zero 4 hWs
          -- On any `a` with `W_s(L_4)(a ∘ vAToVBInit) ≠ 0`, varying `vs` moves `Z_4` infinitely while fixing `U_3(a ∘ vAToVBInit)` direct coords,
          -- forcing `evalZeroVar (w3Sub 3) (f11 P)` and `pderiv (w3Sub 3) (f11 P)` to vanish on `U_3(a ∘ vAToVBInit)` → `rename u2ToU1Sub (f11 P) = 0`!
          have hcomp_upd (a : InitialData 4 K) (t : K) :
              (update a vs t ∘ vAToVBInit) ∘ lowerInitSub 4 = update (a ∘ vAToVBInit ∘ lowerInitSub 4) s t := by
            ext u; dsimp only [Function.comp_apply]
            by_cases hu : u = s
            · rw [hu, update_self, show vAToVBInit (lowerInitSub 4 s) = vs from (hvs_fix _).mpr rfl, update_self]
            · rw [Function.update_of_ne hu]
              refine Function.update_of_ne (fun heq ↦ hu ?_) t a
              exact lowerInitSub_injective 4 ((hvs_fix _).mp heq)
          have hf11_parts_0 (R : MvPolynomial NonTop4 K) (hR : R = evalZeroVar (w3Sub 3) (f11 P) ∨ R = pderiv (w3Sub 3) (f11 P)) :
              rename vAToVBInit (upperDirectEval 3 R) = 0 := by
            have hR_dead : w3Sub 0 ∉ R.vars ∧ w3Sub 1 ∉ R.vars ∧ w3Sub 2 ∉ R.vars ∧ w3Sub 3 ∉ R.vars :=
              hR.elim (fun h ↦ h ▸ ⟨hf0_dead.1, hf0_dead.2.1, hf0_dead.2.2.1, hf0_dead.2.2.2.1⟩)
                (fun h ↦ h ▸ ⟨notMem_vars_pd_of_notMem _ _ _ hf11_dead.1, notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.1,
                  notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.1, notMem_vars_pderiv_of_degreeOf_le_one (hf11_deg (w3Sub 3))⟩)
            refine eq_zero_of_mul_eq_zero_right hW_L4_ne (funext_zero_of_eval_zero fun a ↦ ?_)
            by_cases haW : eval a (rename (vAToVBInit ∘ lowerInitSub 4) (wronskianSub P s)) = 0
            · rw [map_mul, haW, mul_zero]
            · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
              set a0 := eval (a ∘ vAToVBInit ∘ lowerInitSub 4) (evalZeroVar s (topASub P))
              set a1 := eval (a ∘ vAToVBInit ∘ lowerInitSub 4) (pderiv s (topASub P))
              set b0 := eval (a ∘ vAToVBInit ∘ lowerInitSub 4) (evalZeroVar s (topBSub P))
              set b1 := eval (a ∘ vAToVBInit ∘ lowerInitSub 4) (pderiv s (topBSub P))
              have hdet : b1 * a0 - b0 * a1 ≠ 0 := by
                have hWeq : eval a (rename (vAToVBInit ∘ lowerInitSub 4) (wronskianSub P s)) = -(b1 * a0 - b0 * a1) := by
                  rw [eval_rename, show wronskianSub P s = -pairWronskian (topBSub P) (topASub P) s by unfold wronskianSub pairWronskian; ring,
                    map_neg, pairWronskian_eq_pderiv_evalZeroVar (degreeOf_topBSub_le_one hMA s) (degreeOf_topASub_le_one hMA s)]
                  simp only [map_sub, map_mul]; dsimp only [a0, a1, b0, b1]
                exact neg_ne_zero.mp (hWeq ▸ haW)
              set c0 := eval (upperProf P (a ∘ vAToVBInit) 3) (evalZeroVar (w3Sub 3) (f11 P))
              set c1 := eval (upperProf P (a ∘ vAToVBInit) 3) (pderiv (w3Sub 3) (f11 P))
              let Qz : Polynomial K := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X
              have hQz0 : Qz = 0 := poly_eq_zero_of_eval_mobius_eq_zero Qz hdet fun t hda ↦ by
                let at_ : InitialData 4 K := update a vs t
                have hA4_v : eval (at_ ∘ vAToVBInit) (lowerA4 (polyFn P) 4) = a0 + a1 * t := by
                  dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp_upd a t,
                    eval_update_linear (degreeOf_topASub_le_one hMA s)]; dsimp only [a0, a1]; ring
                have hB4_v : eval (at_ ∘ vAToVBInit) (lowerB4 (polyFn P) 4) = b0 + b1 * t := by
                  dsimp only [at_]; rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp_upd a t,
                    eval_update_linear (degreeOf_topBSub_le_one hMA s)]; dsimp only [b0, b1]; ring
                have hA4_ne' : eval (at_ ∘ vAToVBInit) (lowerA4 (polyFn P) 4) ≠ 0 := by rw [hA4_v]; exact hda
                have h0 := congrArg (MvPolynomial.eval at_) hcl0
                rw [map_zero, eval_rename,
                  eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 (at_ ∘ vAToVBInit) hA4_ne'] at h0
                have hf_0 := (mul_eq_zero.mp h0).resolve_left hA4_ne'
                have hZ4 : upperProf P (at_ ∘ vAToVBInit) 3 (w3Sub 3) = -(b0 + b1 * t) / (a0 + a1 * t) := by
                  rw [← show upSlot 3 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide)]; unfold lowerZ; simp [hA4_v, hB4_v]
                have hdir_fix (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w3Sub 3 ∉ Q.vars) :
                    eval (upperProf P (at_ ∘ vAToVBInit) 3) Q = eval (upperProf P (a ∘ vAToVBInit) 3) Q := by
                  refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
                  have hw : Cube.weight (Fin.insertNth 3 true u.1) < 4 := by
                    have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                        Cube.weight (Fin.insertNth 3 true x.1) < 4 := by decide
                    exact hc u (fun h ↦ hQ.1 (h ▸ hu)) (fun h ↦ hQ.2.1 (h ▸ hu)) (fun h ↦ hQ.2.2.1 (h ▸ hu)) (fun h ↦ hQ.2.2.2 (h ▸ hu))
                  rw [upperProf_of_lt P _ 3 u hw, upperProf_of_lt P _ 3 u hw, Function.comp_apply, Function.comp_apply]
                  exact Function.update_of_ne (fun heq ↦ upper_dir_ne_of_bit_false hvs_bit3 u hw ((hvs_fix _).mp heq)) t a
                conv_lhs at hf_0 => rw [eq_X_mul_pderiv_add_evalZeroVar (hf11_deg (w3Sub 3))]
                rw [map_add, map_mul, eval_X, hZ4,
                  hdir_fix _ ⟨hf0_dead.1, hf0_dead.2.1, hf0_dead.2.2.1, hf0_dead.2.2.2.1⟩,
                  hdir_fix _ ⟨notMem_vars_pd_of_notMem _ _ _ hf11_dead.1, notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.1,
                    notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.1, notMem_vars_pderiv_of_degreeOf_le_one (hf11_deg (w3Sub 3))⟩] at hf_0
                simp only [Qz, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
                dsimp only [c0, c1]; linear_combination hf_0
              rw [eval_rename, eval_upperDirectEval (P := P) 3 hR_dead.1 hR_dead.2.1 hR_dead.2.2.1 hR_dead.2.2.2]
              rcases hR with rfl | rfl
              · have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) hQz0; simpa [Qz, c0] using hc0
              · have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hQz0; simpa [Qz, c1] using hc1
          have hren_u2 (R : MvPolynomial NonTop4 K) (hR : R = evalZeroVar (w3Sub 3) (f11 P) ∨ R = pderiv (w3Sub 3) (f11 P)) :
              rename u2ToU1Sub R = 0 := by
            have hR_dead : w3Sub 0 ∉ R.vars ∧ w3Sub 1 ∉ R.vars ∧ w3Sub 2 ∉ R.vars ∧ w3Sub 3 ∉ R.vars :=
              hR.elim (fun h ↦ h ▸ ⟨hf0_dead.1, hf0_dead.2.1, hf0_dead.2.2.1, hf0_dead.2.2.2.1⟩)
                (fun h ↦ h ▸ ⟨notMem_vars_pd_of_notMem _ _ _ hf11_dead.1, notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.1,
                  notMem_vars_pd_of_notMem _ _ _ hf11_dead.2.2.1, notMem_vars_pderiv_of_degreeOf_le_one (hf11_deg (w3Sub 3))⟩)
            have h0 := hf11_parts_0 R hR
            have heq : rename vAToVBInit (upperDirectEval 3 R) = upperDirectEval 3 (rename u2ToU1Sub R) := by
              have hnot_u2 (j : Fin 4) : w3Sub j ∉ (rename u2ToU1Sub R).vars :=
                hnotMem_rename u2ToU1Sub R (w3Sub j) fun x hx heq ↦ by
                  have hxj : x = w3Sub j := (by decide : ∀ y : NonTop4, ∀ k : Fin 4, u2ToU1Sub y = w3Sub k → y = w3Sub k) x j heq
                  fin_cases j
                  · exact hR_dead.1 (hxj ▸ hx)
                  · exact hR_dead.2.1 (hxj ▸ hx)
                  · exact hR_dead.2.2.1 (hxj ▸ hx)
                  · exact hR_dead.2.2.2 (hxj ▸ hx)
              refine MvPolynomial.funext fun g ↦ ?_
              rw [eval_rename, eval_upperDirectEval (P := P) 3 hR_dead.1 hR_dead.2.1 hR_dead.2.2.1 hR_dead.2.2.2,
                eval_upperDirectEval (P := P) 3 (hnot_u2 0) (hnot_u2 1) (hnot_u2 2) (hnot_u2 3), eval_rename]
              refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
              have hw : Cube.weight (Fin.insertNth 3 true u.1) < 4 := by
                have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                    Cube.weight (Fin.insertNth 3 true x.1) < 4 := by decide
                exact hc u (fun h ↦ hR_dead.1 (h ▸ hu)) (fun h ↦ hR_dead.2.1 (h ▸ hu)) (fun h ↦ hR_dead.2.2.1 (h ▸ hu)) (fun h ↦ hR_dead.2.2.2 (h ▸ hu))
              have hw' : Cube.weight (Fin.insertNth 3 true (u2ToU1Sub u).1) < 4 := by
                have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                    Cube.weight (Fin.insertNth 3 true (u2ToU1Sub x).1) < 4 := by decide
                exact hc u (fun h ↦ hR_dead.1 (h ▸ hu)) (fun h ↦ hR_dead.2.1 (h ▸ hu)) (fun h ↦ hR_dead.2.2.1 (h ▸ hu)) (fun h ↦ hR_dead.2.2.2 (h ▸ hu))
              dsimp only [Function.comp_apply]
              rw [upperProf_of_lt P _ 3 u hw, upperProf_of_lt P _ 3 (u2ToU1Sub u) hw']
              have hmap : vAToVBInit ⟨Fin.insertNth 3 true u.1, hw⟩ = ⟨Fin.insertNth 3 true (u2ToU1Sub u).1, hw'⟩ := by
                by_cases hu2 : u = u2SubB
                · subst hu2
                  exact (by decide : ∀ h1 h2, vAToVBInit ⟨Fin.insertNth 3 true u2SubB.1, h1⟩ = ⟨Fin.insertNth 3 true (u2ToU1Sub u2SubB).1, h2⟩) hw hw'
                · have hne : (⟨Fin.insertNth 3 true u.1, hw⟩ : InitialVertex 4) ≠ vAV := fun heq ↦ hu2 (by
                    have h' : (⟨Fin.insertNth 3 true u.1, hw⟩ : InitialVertex 4) = ⟨Fin.insertNth 3 true u2SubB.1, by decide⟩ :=
                      heq.trans (Subtype.ext (by dsimp only; decide))
                    exact Subtype.ext (insertNth_bool_injective 3 true (congrArg Subtype.val h')))
                  simp [vAToVBInit, u2ToU1Sub, hne, hu2]
              exact congrArg g hmap
            rw [heq] at h0
            by_contra hne
            have hnot_u2 (j : Fin 4) : w3Sub j ∉ (rename u2ToU1Sub R).vars :=
              hnotMem_rename u2ToU1Sub R (w3Sub j) fun x hx heq ↦ by
                have hxj : x = w3Sub j := (by decide : ∀ y : NonTop4, ∀ k : Fin 4, u2ToU1Sub y = w3Sub k → y = w3Sub k) x j heq
                fin_cases j
                · exact hR_dead.1 (hxj ▸ hx)
                · exact hR_dead.2.1 (hxj ▸ hx)
                · exact hR_dead.2.2.1 (hxj ▸ hx)
                · exact hR_dead.2.2.2 (hxj ▸ hx)
            exact upperDirectEval_ne_zero 3 hne (hnot_u2 0) (hnot_u2 1) (hnot_u2 2) (hnot_u2 3) h0
          apply hf11_nu2
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hf11_deg (w3Sub 3))]
          rw [map_add, map_mul, hren_u2 _ (Or.inl rfl), hren_u2 _ (Or.inr rfl), mul_zero, add_zero]
        -- Now prove `W_{w01}(g0, f0) = 0` by varying `e34V = U_2.w01` in `rename vAToVBInit hQ1_pp`!
        refine hW_w01_of_g0f0 ?_
        have hQ1_vA := congrArg (rename vAToVBInit) hQ1_pp
        rw [map_zero] at hQ1_vA
        -- Nonzero open-locus polynomial `GvA` ensuring `C(a) ≠ 0` and `A(L_4)(a ∘ vAToVBInit) ≠ 0`!
        let GvA : MvPolynomial (InitialVertex 4) K :=
          rename vAToVBInit (lowerA4 (polyFn P) 4) * rename vAToVBInit (lowerB4 (polyFn P) 1) *
          X e01V * rename vAToVBInit (rename (lowerInitSub 0) tA0) *
          rename vAToVBInit (rename (lowerInitSub 2) (f11 P)) *
          rename vAToVBInit (clearedUpperEval4 P 3 (f11 P))
        have hGvA : GvA ≠ 0 := by
          have hL1B : rename vAToVBInit (lowerB4 (polyFn P) 1) ≠ 0 := by
            rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
            exact fun h0 ↦ topBSub_ne_zero_of_allDeg hz.cand (MvPolynomial.rename_injective _ vAToVBInit_lower1_inj (by rwa [map_zero]))
          have hL0tA : rename vAToVBInit (rename (lowerInitSub 0) tA0) ≠ 0 := by
            rw [rename_rename, show vAToVBInit ∘ lowerInitSub 0 = lowerInitSub 0 ∘ w12ToW02Sub from funext vAToVBInit_comp_lowerInitSub_0,
              ← rename_rename]
            exact rename_lowerInitSub_ne_zero 0 htA0_w_ne
          have hL2f : rename vAToVBInit (rename (lowerInitSub 2) (f11 P)) ≠ 0 := by
            rw [rename_rename]
            exact fun h0 ↦ hf11_ne (MvPolynomial.rename_injective _ vAToVBInit_lower2_inj (by rwa [map_zero]))
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hL4A_vA_ne hL1B)
            (MvPolynomial.X_ne_zero _)) hL0tA) hL2f) hf11_U3_vA_ne
        -- Show `rename vAToVBInit (upperDirectEval 2 (pairWronskian g0 f0 w01SubB)) = 0`, then undo `vAToVBInit` on `U_2`!
        have hW0_U2_vA : rename vAToVBInit (upperDirectEval 2 (pairWronskian g0 f0 w01SubB)) = 0 := by
          refine eq_zero_of_mul_eq_zero_right hGvA (funext_zero_of_eval_zero fun a ↦ ?_)
          by_cases ha : eval a GvA = 0
          · rw [map_mul, ha, mul_zero]
          · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
            -- Pick `t₂ ≠ a e34V` with `eval (update a e34V t₂ ∘ vAToVBInit) (lowerA4 4) ≠ 0`!
            let qA4 : Polynomial K := MvPolynomial.aeval (fun w ↦ if w = e34V then Polynomial.X else Polynomial.C (a w))
              (rename vAToVBInit (lowerA4 (polyFn P) 4))
            have hqA4_ev (t : K) : qA4.eval t = eval (update a e34V t ∘ vAToVBInit) (lowerA4 (polyFn P) 4) := by
              rw [← eval_rename]; exact eval_aeval_update a e34V t _
            have hA4_a : eval (a ∘ vAToVBInit) (lowerA4 (polyFn P) 4) ≠ 0 := by
              simp only [GvA, map_mul, eval_rename, mul_ne_zero_iff] at ha; exact ha.1.1.1.1.1
            have hqA4_ne : qA4 ≠ 0 := fun h0 ↦ by
              have := hqA4_ev (a e34V); rw [h0, Polynomial.eval_zero, update_eq_self] at this; exact hA4_a this.symm
            obtain ⟨t₂, ht₂⟩ : ∃ t₂ : K, ((Polynomial.X - Polynomial.C (a e34V)) * qA4).eval t₂ ≠ 0 := by
              by_contra hall; push Not at hall
              exact (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hqA4_ne) (Polynomial.funext fun x ↦ by rw [Polynomial.eval_zero]; exact hall x)
            simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_ne_zero_iff] at ht₂
            have hne_t : a e34V ≠ t₂ := Ne.symm (sub_ne_zero.mp ht₂.1)
            have hA4_t2 : eval (update a e34V t₂ ∘ vAToVBInit) (lowerA4 (polyFn P) 4) ≠ 0 := by rw [← hqA4_ev]; exact ht₂.2
            -- `Z_4` is CONSTANT between `a ∘ vAToVBInit` and `update a e34V t₂ ∘ vAToVBInit` by `hW_ren`!
            have hZ4_const : lowerZ P id (update a e34V t₂ ∘ vAToVBInit) 4 = lowerZ P id (a ∘ vAToVBInit) 4 := by
              have hcomp : (update a e34V t₂ ∘ vAToVBInit) ∘ lowerInitSub 4 = update (a ∘ vAToVBInit ∘ lowerInitSub 4) (w3Sub 3) t₂ := by
                ext u; dsimp only [Function.comp_apply]
                by_cases hu : u = w3Sub 3
                · subst hu; rw [update_self, show vAToVBInit (lowerInitSub 4 (w3Sub 3)) = e34V by decide, update_self]
                · rw [Function.update_of_ne hu]
                  refine Function.update_of_ne (fun heq ↦ hu ?_) t₂ a
                  have hc : ∀ x : NonTop4, vAToVBInit (lowerInitSub 4 x) = e34V → x = w3Sub 3 := by decide
                  exact hc u heq
              set g := a ∘ vAToVBInit ∘ lowerInitSub 4
              have hW_g : eval g (wronskianSub P (w3Sub 3)) = 0 := by
                have h0 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 4)) hW_ren
                rw [map_zero, eval_rename] at h0
                rw [← h0]
                exact eval_eq_of_eq_on_vars fun u _ ↦ by
                  dsimp only [g, Function.comp_apply]; exact congrArg a (vAToVBInit_comp_lowerInitSub_4 u)
              have hA_d := degreeOf_topASub_le_one hMA (w3Sub 3)
              have hB_d := degreeOf_topBSub_le_one hMA (w3Sub 3)
              have hcross : eval (update g (w3Sub 3) t₂) (topBSub P) * eval g (topASub P) =
                  eval g (topBSub P) * eval (update g (w3Sub 3) t₂) (topASub P) := by
                have hA1 := eval_update_linear hA_d g t₂; have hA0 := eval_update_linear hA_d g (g (w3Sub 3)); rw [update_eq_self] at hA0
                have hB1 := eval_update_linear hB_d g t₂; have hB0 := eval_update_linear hB_d g (g (w3Sub 3)); rw [update_eq_self] at hB0
                have hW_exp : eval g (wronskianSub P (w3Sub 3)) = -(eval g (pderiv (w3Sub 3) (topBSub P)) * eval g (evalZeroVar (w3Sub 3) (topASub P)) -
                    eval g (evalZeroVar (w3Sub 3) (topBSub P)) * eval g (pderiv (w3Sub 3) (topASub P))) := by
                  rw [show wronskianSub P (w3Sub 3) = -pairWronskian (topBSub P) (topASub P) (w3Sub 3) by unfold wronskianSub pairWronskian; ring,
                    map_neg, pairWronskian_eq_pderiv_evalZeroVar hB_d hA_d]; simp only [map_sub, map_mul]
                rw [hW_exp, neg_eq_zero] at hW_g
                rw [hA1, hA0, hB1, hB0]; linear_combination (t₂ - g (w3Sub 3)) * hW_g
              unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
                eval_rename, hcomp, Function.comp_assoc]
              have hAg : eval g (topASub P) ≠ 0 := by
                simpa [lowerA4_eq_rename_topASub hMA, eval_rename, g, Function.comp_assoc] using hA4_a
              have hAt : eval (update g (w3Sub 3) t₂) (topASub P) ≠ 0 := by
                simpa [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp] using hA4_t2
              change -eval (update g (w3Sub 3) t₂) (topBSub P) / eval (update g (w3Sub 3) t₂) (topASub P) =
                -eval g (topBSub P) / eval g (topASub P)
              field_simp [hAg, hAt]; linear_combination -hcross
            -- Every `U_3` polynomial and every `L_0, L_1, L_2` polynomial is invariant under `update a e34V t₂ ∘ vAToVBInit`!
            have hL_inv (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2) :
                update a e34V t₂ ∘ vAToVBInit ∘ lowerInitSub m = a ∘ vAToVBInit ∘ lowerInitSub m := by
              ext u; dsimp only [Function.comp_apply]
              refine Function.update_of_ne ?_ t₂ a
              have hc : ∀ x : NonTop4, vAToVBInit (lowerInitSub m x) ≠ e34V := by rcases hm with rfl | rfl | rfl <;> decide
              exact hc u
            have hU3_inv (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars) :
                eval (upperProf P (update a e34V t₂ ∘ vAToVBInit) 3) Q = eval (upperProf P (a ∘ vAToVBInit) 3) Q := by
              refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
              by_cases hu3 : u = w3Sub 3
              · subst hu3; rw [← show upSlot 3 4 = w3Sub 3 by decide, upperProf_upSlot P _ (by decide), upperProf_upSlot P _ (by decide), hZ4_const]
              · have hw : Cube.weight (Fin.insertNth 3 true u.1) < 4 := by
                  have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                      Cube.weight (Fin.insertNth 3 true x.1) < 4 := by decide
                  exact hc u (fun h ↦ hQ.1 (h ▸ hu)) (fun h ↦ hQ.2.1 (h ▸ hu)) (fun h ↦ hQ.2.2 (h ▸ hu)) hu3
                rw [upperProf_of_lt P _ 3 u hw, upperProf_of_lt P _ 3 u hw, Function.comp_apply, Function.comp_apply]
                refine Function.update_of_ne ?_ t₂ a
                have hc : ∀ (x : NonTop4) (hx : Cube.weight (Fin.insertNth 3 true x.1) < 4), vAToVBInit ⟨Fin.insertNth 3 true x.1, hx⟩ ≠ e34V := by decide
                exact hc u hw
            have hU2_upd (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w3Sub 3 ∉ Q.vars) :
                eval (upperProf P (update a e34V t₂ ∘ vAToVBInit) 2) Q = eval (update (upperProf P (a ∘ vAToVBInit) 2) w01SubB t₂) Q := by
              refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
              have hw : Cube.weight (Fin.insertNth 2 true u.1) < 4 := by
                have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                    Cube.weight (Fin.insertNth 2 true x.1) < 4 := by decide
                exact hc u (fun h ↦ hQ.1 (h ▸ hu)) (fun h ↦ hQ.2.1 (h ▸ hu)) (fun h ↦ hQ.2.2.1 (h ▸ hu)) (fun h ↦ hQ.2.2.2 (h ▸ hu))
              rw [upperProf_of_lt P _ 2 u hw, Function.comp_apply]
              by_cases huw : u = w01SubB
              · subst huw
                have hmap : vAToVBInit ⟨Fin.insertNth 2 true w01SubB.1, hw⟩ = e34V :=
                  (by decide : ∀ h, vAToVBInit ⟨Fin.insertNth 2 true w01SubB.1, h⟩ = e34V) hw
                rw [update_self, hmap, update_self]
              · rw [Function.update_of_ne huw, upperProf_of_lt P _ 2 u hw, Function.comp_apply]
                refine Function.update_of_ne (fun heq ↦ huw ?_) t₂ a
                have hc : ∀ (x : NonTop4) (hx : Cube.weight (Fin.insertNth 2 true x.1) < 4), vAToVBInit ⟨Fin.insertNth 2 true x.1, hx⟩ = e34V → x = w01SubB := by decide
                exact hc u hw heq
            -- Evaluate `hQ1_vA` at `a` and at `update a e34V t₂`, divide by `A(L_4)`, and apply `eval_pairWronskian_eq_zero_of_two_points`!
            have heval_Q1 (x : InitialData 4 K) (hxA4 : eval (x ∘ vAToVBInit) (lowerA4 (polyFn P) 4) ≠ 0) :
                eval (upperProf P (x ∘ vAToVBInit) 2) g0 *
                  (eval (x ∘ vAToVBInit ∘ lowerInitSub 0) tA0 * (-eval (x ∘ vAToVBInit) (lowerB4 (polyFn P) 1)) * (x ∘ vAToVBInit) e01V *
                    eval (x ∘ vAToVBInit ∘ lowerInitSub 2) (f11 P) * eval (upperProf P (x ∘ vAToVBInit) 3) (f11 P)) =
                eval (upperProf P (x ∘ vAToVBInit) 2) f0 *
                  (eval (x ∘ vAToVBInit ∘ lowerInitSub 0) tA0 * (-eval (x ∘ vAToVBInit) (lowerB4 (polyFn P) 1)) * (x ∘ vAToVBInit) e01V *
                    eval (x ∘ vAToVBInit ∘ lowerInitSub 2) (f11 P) * eval (upperProf P (x ∘ vAToVBInit) 3) (g11 P) -
                   (x ∘ vAToVBInit) w23_3V * eval (x ∘ vAToVBInit ∘ lowerInitSub 0) tf0 *
                    (eval (x ∘ vAToVBInit ∘ lowerInitSub 2) (f11 P) *
                      (eval (x ∘ vAToVBInit) (lowerA4 (polyFn P) 1) * (x ∘ vAToVBInit) e01V * eval (upperProf P (x ∘ vAToVBInit) 3) a110_01 +
                       (-eval (x ∘ vAToVBInit) (lowerB4 (polyFn P) 1)) * eval (upperProf P (x ∘ vAToVBInit) 3) a101_01 +
                       (x ∘ vAToVBInit) e01V * (-eval (x ∘ vAToVBInit) (lowerB4 (polyFn P) 1)) * eval (upperProf P (x ∘ vAToVBInit) 3) a111_01) -
                     eval (x ∘ vAToVBInit ∘ lowerInitSub 2) (g11 P) *
                      ((-eval (x ∘ vAToVBInit) (lowerB4 (polyFn P) 1)) * eval (upperProf P (x ∘ vAToVBInit) 3) a101_10 +
                       (x ∘ vAToVBInit) e01V * (-eval (x ∘ vAToVBInit) (lowerB4 (polyFn P) 1)) * eval (upperProf P (x ∘ vAToVBInit) 3) a111_10))) := by
              have h0 := congrArg (MvPolynomial.eval x) hQ1_vA
              rw [map_zero, eval_rename] at h0
              simp only [map_add, map_sub, map_mul, map_neg, eval_X, eval_rename,
                eval_upperDirectEval (P := P) 2 hg0_dead.1 hg0_dead.2.1 hg0_dead.2.2.1 hg0_dead.2.2.2.1 (x ∘ vAToVBInit),
                eval_upperDirectEval (P := P) 2 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1 (x ∘ vAToVBInit),
                eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 (x ∘ vAToVBInit) hxA4,
                eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg11_deg hg11_dead.1 hg11_dead.2.1 hg11_dead.2.2.1 (x ∘ vAToVBInit) hxA4,
                eval_clearedUpperEval4 (Q := a110_01) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _)
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1))
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1))
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)))) (x ∘ vAToVBInit) hxA4,
                eval_clearedUpperEval4 (Q := a101_01) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _)
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1))
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1))
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2)))) (x ∘ vAToVBInit) hxA4,
                eval_clearedUpperEval4 (Q := a111_01) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _)
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1))
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1))
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)))) (x ∘ vAToVBInit) hxA4,
                eval_clearedUpperEval4 (Q := a101_10) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _)
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1))
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1))
                  (notMem_vars_evalZeroVar _ _) (x ∘ vAToVBInit) hxA4,
                eval_clearedUpperEval4 (Q := a111_10) (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _)
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1))
                  (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1))
                  (notMem_vars_evalZeroVar _ _) (x ∘ vAToVBInit) hxA4] at h0
              simp only [Function.comp_assoc] at h0
              refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hxA4)
              linear_combination h0
            have h1 := heval_Q1 a hA4_a
            have h2 := heval_Q1 (update a e34V t₂) hA4_t2
            -- Rewrite `h2` using `hL_inv`, `hU3_inv`, `hU2_upd`!
            have hA1_inv : eval (update a e34V t₂ ∘ vAToVBInit) (lowerA4 (polyFn P) 1) = eval (a ∘ vAToVBInit) (lowerA4 (polyFn P) 1) := by
              rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename, Function.comp_assoc, Function.comp_assoc, hL_inv 1 (Or.inr (Or.inl rfl))]
            have hB1_inv : eval (update a e34V t₂ ∘ vAToVBInit) (lowerB4 (polyFn P) 1) = eval (a ∘ vAToVBInit) (lowerB4 (polyFn P) 1) := by
              rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename, Function.comp_assoc, Function.comp_assoc, hL_inv 1 (Or.inr (Or.inl rfl))]
            have he01_inv : (update a e34V t₂ ∘ vAToVBInit) e01V = (a ∘ vAToVBInit) e01V := by
              dsimp only [Function.comp_apply]; exact Function.update_of_ne (by decide : vAToVBInit e01V ≠ e34V) t₂ a
            have hw23_inv : (update a e34V t₂ ∘ vAToVBInit) w23_3V = (a ∘ vAToVBInit) w23_3V := by
              dsimp only [Function.comp_apply]; exact Function.update_of_ne (by decide : vAToVBInit w23_3V ≠ e34V) t₂ a
            rw [hL_inv 0 (Or.inl rfl), hL_inv 2 (Or.inr (Or.inr rfl)), hA1_inv, hB1_inv, he01_inv, hw23_inv,
              hU2_upd g0 ⟨hg0_dead.1, hg0_dead.2.1, hg0_dead.2.2.1, hg0_dead.2.2.2.1⟩,
              hU2_upd f0 ⟨hf0_dead.1, hf0_dead.2.1, hf0_dead.2.2.1, hf0_dead.2.2.2.1⟩,
              hU3_inv (f11 P) ⟨hf11_dead.1, hf11_dead.2.1, hf11_dead.2.2.1⟩,
              hU3_inv (g11 P) ⟨hg11_dead.1, hg11_dead.2.1, hg11_dead.2.2.1⟩,
              hU3_inv a110_01 ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)))⟩,
              hU3_inv a101_01 ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2)))⟩,
              hU3_inv a111_01 ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)))⟩,
              hU3_inv a101_10 ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1), notMem_vars_evalZeroVar _ _⟩,
              hU3_inv a111_10 ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1),
                notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1), notMem_vars_evalZeroVar _ _⟩] at h2
            have hC_ne : eval (a ∘ vAToVBInit ∘ lowerInitSub 0) tA0 * (-eval (a ∘ vAToVBInit) (lowerB4 (polyFn P) 1)) *
                (a ∘ vAToVBInit) e01V * eval (a ∘ vAToVBInit ∘ lowerInitSub 2) (f11 P) * eval (upperProf P (a ∘ vAToVBInit) 3) (f11 P) ≠ 0 := by
              simp only [GvA, map_mul, eval_rename, eval_X, mul_ne_zero_iff] at ha
              obtain ⟨⟨⟨⟨⟨hA4', hB1'⟩, he01'⟩, htA'⟩, hf2'⟩, hcl3'⟩ := ha
              rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 (a ∘ vAToVBInit) hA4'] at hcl3'
              have he01_v : (a ∘ vAToVBInit) e01V = a e01V := congrArg a (by decide : vAToVBInit e01V = e01V)
              rw [he01_v]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero htA' (neg_ne_zero.mpr hB1')) he01') hf2') (right_ne_zero_of_mul hcl3')
            have hself : update (upperProf P (a ∘ vAToVBInit) 2) w01SubB (a e34V) = upperProf P (a ∘ vAToVBInit) 2 := by
              rw [← show upperProf P (a ∘ vAToVBInit) 2 w01SubB = a e34V by
                rw [upperProf_eq_of_lt_eq P (a ∘ vAToVBInit) 2 w01SubB e34V (by decide) (by decide)]; exact congrArg a (by decide),
                update_eq_self]
            have hcross : eval (update (upperProf P (a ∘ vAToVBInit) 2) w01SubB (a e34V)) g0 *
                eval (update (upperProf P (a ∘ vAToVBInit) 2) w01SubB t₂) f0 =
                eval (update (upperProf P (a ∘ vAToVBInit) 2) w01SubB t₂) g0 *
                eval (update (upperProf P (a ∘ vAToVBInit) 2) w01SubB (a e34V)) f0 := by
              rw [hself]
              have hfac : (eval (a ∘ vAToVBInit ∘ lowerInitSub 0) tA0 * (-eval (a ∘ vAToVBInit) (lowerB4 (polyFn P) 1)) *
                  (a ∘ vAToVBInit) e01V * eval (a ∘ vAToVBInit ∘ lowerInitSub 2) (f11 P) * eval (upperProf P (a ∘ vAToVBInit) 3) (f11 P)) *
                  (eval (upperProf P (a ∘ vAToVBInit) 2) g0 * eval (update (upperProf P (a ∘ vAToVBInit) 2) w01SubB t₂) f0 -
                   eval (update (upperProf P (a ∘ vAToVBInit) 2) w01SubB t₂) g0 * eval (upperProf P (a ∘ vAToVBInit) 2) f0) = 0 := by
                linear_combination eval (update (upperProf P (a ∘ vAToVBInit) 2) w01SubB t₂) f0 * h1 -
                  eval (upperProf P (a ∘ vAToVBInit) 2) f0 * h2
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hC_ne)
            have hW_free (j : Fin 4) : w3Sub j ∉ (pairWronskian g0 f0 w01SubB).vars := by
              unfold pairWronskian; intro hm
              have hdg : w3Sub j ∉ g0.vars := by fin_cases j <;> simp [hg0_dead]
              have hdf : w3Sub j ∉ f0.vars := by fin_cases j <;> simp [hf0_dead]
              rcases Finset.mem_union.mp (vars_sub_subset _ hm) with h | h
              · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
                · exact notMem_vars_pd_of_notMem _ _ _ hdg h'
                · exact hdf h'
              · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
                · exact hdg h'
                · exact notMem_vars_pd_of_notMem _ _ _ hdf h'
            rw [eval_rename, eval_upperDirectEval (P := P) 2 (hW_free 0) (hW_free 1) (hW_free 2) (hW_free 3)]
            exact eval_pairWronskian_eq_zero_of_two_points (hg0_deg w01SubB) (hf0_deg w01SubB) (upperProf P (a ∘ vAToVBInit) 2) hne_t hcross
        -- Undo `vAToVBInit` on `U_2` direct coords (injective since `vBV.1 2 = false`!) → `pairWronskian g0 f0 w01SubB = 0`!
        let back : InitialVertex 4 → InitialVertex 4 := fun w ↦ if w = vBV then vAV else w
        have hW_free (j : Fin 4) : w3Sub j ∉ (pairWronskian g0 f0 w01SubB).vars := by
          unfold pairWronskian; intro hm
          have hdg : w3Sub j ∉ g0.vars := by fin_cases j <;> simp [hg0_dead]
          have hdf : w3Sub j ∉ f0.vars := by fin_cases j <;> simp [hf0_dead]
          rcases Finset.mem_union.mp (vars_sub_subset _ hm) with h | h
          · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
            · exact notMem_vars_pd_of_notMem _ _ _ hdg h'
            · exact hdf h'
          · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
            · exact hdg h'
            · exact notMem_vars_pd_of_notMem _ _ _ hdf h'
        have h1 := congrArg (rename back) hW0_U2_vA
        rw [map_zero, rename_rename] at h1
        have hback_eq : rename (back ∘ vAToVBInit) (upperDirectEval 2 (pairWronskian g0 f0 w01SubB)) =
            upperDirectEval 2 (pairWronskian g0 f0 w01SubB) := by
          refine MvPolynomial.funext fun g ↦ ?_
          rw [eval_rename, eval_upperDirectEval (P := P) 2 (hW_free 0) (hW_free 1) (hW_free 2) (hW_free 3),
            eval_upperDirectEval (P := P) 2 (hW_free 0) (hW_free 1) (hW_free 2) (hW_free 3)]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hw : Cube.weight (Fin.insertNth 2 true u.1) < 4 := by
            have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                Cube.weight (Fin.insertNth 2 true x.1) < 4 := by decide
            exact hc u (fun h ↦ hW_free 0 (h ▸ hu)) (fun h ↦ hW_free 1 (h ▸ hu)) (fun h ↦ hW_free 2 (h ▸ hu)) (fun h ↦ hW_free 3 (h ▸ hu))
          rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
          have hneB : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ vBV :=
            upper_dir_ne_of_bit_false (by decide : vBV.1 2 = false) u hw
          by_cases hA : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) = vAV
          · simp [back, vAToVBInit, hA]
          · simp [back, vAToVBInit, hA, hneB]
        rw [hback_eq] at h1
        by_contra hne
        exact upperDirectEval_ne_zero 2 hne (hW_free 0) (hW_free 1) (hW_free 2) (hW_free 3) h1
    -- **Unified closing of Case 2b:** From `W_{y₃}(g₁₁, f₁₁) = W_{w₀₁}(g₁₁, f₁₁) = 0`, vary `e34V = L₄.y₃ = U₂.w₀₁`
    -- in `(Q1-1)` on the unrestricted locus → `W_{y₃}(a₁₁₁,₀₁, f₁₁) = 0` → `W_{y₃}(A, B) = 0`, contradicting (K4)!
    obtain ⟨gS, fS, hgSd, hfSd, hfSne, hgSsub, hfSsub, hSdead, hSrel⟩ :=
      exists_reduced_ratio_of_dead_vars hg11_deg hf11_deg hf11_ne [w3Sub 3, w01SubB]
        (fun v hv ↦ by rcases (by simpa using hv : v = w3Sub 3 ∨ v = w01SubB) with rfl | rfl; exact hWg_f; exact hW_w01)
    have hfS_dead : w3Sub 0 ∉ fS.vars ∧ w3Sub 1 ∉ fS.vars ∧ w3Sub 2 ∉ fS.vars ∧ w3Sub 3 ∉ fS.vars ∧ w01SubB ∉ fS.vars :=
      ⟨fun h ↦ hf11_dead.1 (hfSsub h), fun h ↦ hf11_dead.2.1 (hfSsub h), fun h ↦ hf11_dead.2.2.1 (hfSsub h),
       (hSdead (w3Sub 3) (by simp)).2, (hSdead w01SubB (by simp)).2⟩
    have hgS_dead : w3Sub 0 ∉ gS.vars ∧ w3Sub 1 ∉ gS.vars ∧ w3Sub 2 ∉ gS.vars ∧ w3Sub 3 ∉ gS.vars ∧ w01SubB ∉ gS.vars :=
      ⟨fun h ↦ hg11_dead.1 (hgSsub h), fun h ↦ hg11_dead.2.1 (hgSsub h), fun h ↦ hg11_dead.2.2.1 (hgSsub h),
       (hSdead (w3Sub 3) (by simp)).1, (hSdead w01SubB (by simp)).1⟩
    have hWa111_01 : pairWronskian a111_01 (f11 P) (w3Sub 3) = 0 := by
      have hrel_y3 (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf (w3Sub 3) ≤ 1) (hW : pairWronskian Q (f11 P) (w3Sub 3) = 0) :
          Q * f0 = f11 P * evalZeroVar (w3Sub 3) Q := mul_evalZeroVar_eq_of_pairWronskian_zero hQd (hf11_deg _) hW
      have ha111_01_deg : ∀ v, a111_01.degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _
      have ha111_01_dead : w3Sub 0 ∉ a111_01.vars ∧ w3Sub 1 ∉ a111_01.vars ∧ w3Sub 2 ∉ a111_01.vars :=
        ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1),
         notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1),
         notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)))⟩
      let Gcl := X e03V * X w23_3V * X e01V * lowerB4 (polyFn P) 1 * rename (lowerInitSub 0) (f11 P) *
        rename (lowerInitSub 2) (f11 P) * upperDirectEval 2 fS * upperDirectEval 3 f0 * clearedUpperEval4 P 2 (f11 P)
      have hGcl : Gcl ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (hB_ne 1))
        (rename_lowerInitSub_ne_zero 0 hf11_ne)) (rename_lowerInitSub_ne_zero 2 hf11_ne))
        (upperDirectEval_ne_zero 2 hfSne hfS_dead.1 hfS_dead.2.1 hfS_dead.2.2.1 hfS_dead.2.2.2.1))
        (upperDirectEval_ne_zero 3 hf0_ne hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1))
        (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_ne hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1)
      have hU3_ind_e34 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w3Sub 3 ∉ Q.vars) (a : InitialData 4 K) (t : K) :
          eval (upperProf P (update a e34V t) 3) Q = eval (upperProf P a 3) Q :=
        eval_upperProf_update_indep hMA 3 e34V Q
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e34V.1 3 = false) u hw)
          (fun m _ hmem ↦ by
            exfalso; rcases upSlot_mem_w3Sub 3 m with h0 | h1 | h2 | h3
            · exact hQ.1 (h0 ▸ hmem)
            · exact hQ.2.1 (h1 ▸ hmem)
            · exact hQ.2.2.1 (h2 ▸ hmem)
            · exact hQ.2.2.2 (h3 ▸ hmem)) a t
      have hU2_ind_e34 (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w3Sub 3 ∉ Q.vars ∧ w01SubB ∉ Q.vars) (a : InitialData 4 K) (t : K) :
          eval (upperProf P (update a e34V t) 2) Q = eval (upperProf P a 2) Q :=
        eval_upperProf_update_indep hMA 2 e34V Q
          (upper_dir_ne_of_notMem (v := w01SubB) (hv_lt := by decide) (by decide) hQ.2.2.2.2)
          (fun m _ hmem ↦ by
            exfalso; rcases upSlot_mem_w3Sub 2 m with h0 | h1 | h2 | h3
            · exact hQ.1 (h0 ▸ hmem)
            · exact hQ.2.1 (h1 ▸ hmem)
            · exact hQ.2.2.1 (h2 ▸ hmem)
            · exact hQ.2.2.2.1 (h3 ▸ hmem)) a t
      rw [← show upSlot 3 4 = w3Sub 3 by decide]
      refine pairWronskian_eq_zero_of_solo_solved_upper hz.cand 3 4 (by decide) e34V (w3Sub 3) (by decide)
        (ha111_01_deg _) (hf11_deg _)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e34V.1 3 = false) u hw)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e34V.1 3 = false) u hw)
        (fun m hm3 hm4 hmem ↦ by
          exfalso; rcases upSlot_mem_012 3 m hm3 hm4 with h0 | h1 | h2
          · exact ha111_01_dead.1 (h0 ▸ hmem)
          · exact ha111_01_dead.2.1 (h1 ▸ hmem)
          · exact ha111_01_dead.2.2 (h2 ▸ hmem))
        (fun m hm3 hm4 hmem ↦ by
          exfalso; rcases upSlot_mem_012 3 m hm3 hm4 with h0 | h1 | h2
          · exact hf11_dead.1 (h0 ▸ hmem)
          · exact hf11_dead.2.1 (h1 ▸ hmem)
          · exact hf11_dead.2.2.1 (h2 ▸ hmem))
        Gcl hGcl
        (fun a ↦ a e03V * a w23_3V * eval (a ∘ lowerInitSub 0) (f11 P) * eval (a ∘ lowerInitSub 2) (f11 P) *
          a e01V * lowerZ P id a 1 * eval (upperProf P a 2) fS * eval (upperProf P a 3) f0)
        (fun a ↦ -(eval (a ∘ lowerInitSub 0) (A110 P) * lowerZ P id a 1 * a e01V * eval (a ∘ lowerInitSub 2) (f11 P) *
            (eval (upperProf P a 2) gS * eval (upperProf P a 3) f0 - eval (upperProf P a 2) fS * eval (upperProf P a 3) g0) +
          a e03V * a w23_3V * eval (a ∘ lowerInitSub 0) (f11 P) * eval (upperProf P a 2) fS *
            (eval (a ∘ lowerInitSub 2) (f11 P) * (a e01V * eval (upperProf P a 3) (evalZeroVar (w3Sub 3) a110_01) +
              lowerZ P id a 1 * eval (upperProf P a 3) (evalZeroVar (w3Sub 3) a101_01)) -
             eval (a ∘ lowerInitSub 2) (g11 P) * (a e01V * eval (upperProf P a 3) (evalZeroVar (w3Sub 3) a110_10) +
              lowerZ P id a 1 * eval (upperProf P a 3) (evalZeroVar (w3Sub 3) a101_10) +
              a e01V * lowerZ P id a 1 * eval (upperProf P a 3) (evalZeroVar (w3Sub 3) a111_10)))))
        (fun a haG haA ↦ by
          simp only [Gcl, map_mul, eval_X, eval_rename, mul_ne_zero_iff] at haG
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨he03, hw23⟩, he01⟩, hB1⟩, hf0L⟩, hf2L⟩, hfS2⟩, hf03⟩, _⟩ := haG
          rw [eval_upperDirectEval (P := P) 2 hfS_dead.1 hfS_dead.2.1 hfS_dead.2.2.1 hfS_dead.2.2.2.1] at hfS2
          rw [eval_upperDirectEval (P := P) 3 hf0_dead.1 hf0_dead.2.1 hf0_dead.2.2.1 hf0_dead.2.2.2.1] at hf03
          have hZ1 : lowerZ P id a 1 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hB1) (haA 1)
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero he03 hw23) hf0L) hf2L) he01) hZ1) hfS2) hf03)
        (fun a t ↦ by
          have hZ1 : lowerZ P id (update a e34V t) 1 = lowerZ P id a 1 := by
            unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename,
              comp_update_lower_of_bit_true 1 (by decide : e34V.1 1 = true)]
          rw [Function.update_of_ne (by decide : e03V ≠ e34V), Function.update_of_ne (by decide : w23_3V ≠ e34V),
            Function.update_of_ne (by decide : e01V ≠ e34V), hZ1,
            comp_update_lower_of_bit_true 0 (by decide : e34V.1 0 = true),
            comp_update_lower_of_bit_true 2 (by decide : e34V.1 2 = true),
            hU2_ind_e34 fS hfS_dead, hU3_ind_e34 f0 ⟨hf0_dead.1, hf0_dead.2.1, hf0_dead.2.2.1, hf0_dead.2.2.2.1⟩])
        (fun a t ↦ by
          have hZ1 : lowerZ P id (update a e34V t) 1 = lowerZ P id a 1 := by
            unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename,
              comp_update_lower_of_bit_true 1 (by decide : e34V.1 1 = true)]
          rw [Function.update_of_ne (by decide : e03V ≠ e34V), Function.update_of_ne (by decide : w23_3V ≠ e34V),
            Function.update_of_ne (by decide : e01V ≠ e34V), hZ1,
            comp_update_lower_of_bit_true 0 (by decide : e34V.1 0 = true),
            comp_update_lower_of_bit_true 2 (by decide : e34V.1 2 = true),
            hU2_ind_e34 gS hgS_dead, hU2_ind_e34 fS hfS_dead,
            hU3_ind_e34 f0 ⟨hf0_dead.1, hf0_dead.2.1, hf0_dead.2.2.1, hf0_dead.2.2.2.1⟩,
            hU3_ind_e34 g0 ⟨hg0_dead.1, hg0_dead.2.1, hg0_dead.2.2.1, hg0_dead.2.2.2.1⟩,
            hU3_ind_e34 _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)))),
              notMem_vars_evalZeroVar _ _⟩,
            hU3_ind_e34 _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2)))),
              notMem_vars_evalZeroVar _ _⟩,
            hU3_ind_e34 _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _), notMem_vars_evalZeroVar _ _⟩,
            hU3_ind_e34 _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _), notMem_vars_evalZeroVar _ _⟩,
            hU3_ind_e34 _ ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1)),
              notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _), notMem_vars_evalZeroVar _ _⟩])
        (fun a haG haA ↦ by
          rw [map_mul] at haG
          have hcl2 := right_ne_zero_of_mul haG
          rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf11_deg hf11_dead.1 hf11_dead.2.1 hf11_dead.2.2.1 a (haA 4)] at hcl2
          have hq := hz.Q1_1 a haA
          change eval (a ∘ lowerInitSub 0) (A110 P) * lowerZ P id a 1 * a e01V * eval (a ∘ lowerInitSub 2) (f11 P) *
              (eval (upperProf P a 3) (f11 P) * eval (upperProf P a 2) (g11 P) -
                eval (upperProf P a 2) (f11 P) * eval (upperProf P a 3) (g11 P)) +
            a e03V * a w23_3V * eval (a ∘ lowerInitSub 0) (f11 P) * eval (upperProf P a 2) (f11 P) *
              (eval (a ∘ lowerInitSub 2) (f11 P) *
                (a e01V * eval (upperProf P a 3) a110_01 +
                  lowerZ P id a 1 * eval (upperProf P a 3) a101_01 +
                  a e01V * lowerZ P id a 1 * eval (upperProf P a 3) a111_01) -
               eval (a ∘ lowerInitSub 2) (g11 P) *
                (a e01V * eval (upperProf P a 3) a110_10 +
                  lowerZ P id a 1 * eval (upperProf P a 3) a101_10 +
                  a e01V * lowerZ P id a 1 * eval (upperProf P a 3) a111_10)) = 0 at hq
          have hrS2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hSrel
          have hr3g := congrArg (MvPolynomial.eval (upperProf P a 3)) hgf0_rel
          have hr110_01 := congrArg (MvPolynomial.eval (upperProf P a 3)) (hrel_y3 a110_01 (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _ _) hWa110_01)
          have hr101_01 := congrArg (MvPolynomial.eval (upperProf P a 3)) (hrel_y3 a101_01 (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _ _) hWa101_01)
          have hr110_10 := congrArg (MvPolynomial.eval (upperProf P a 3)) (hrel_y3 a110_10 (deg_le_one_ez (deg_le_one_pd hz.A110_deg _) _ _) hWa110_10)
          have hr101_10 := congrArg (MvPolynomial.eval (upperProf P a 3)) (hrel_y3 a101_10 (deg_le_one_ez (deg_le_one_pd hz.A101_deg _) _ _) hWa101_10)
          have hr111_10 := congrArg (MvPolynomial.eval (upperProf P a 3)) (hrel_y3 a111_10 (deg_le_one_ez (deg_le_one_pd hz.A111_deg _) _ _) hWa111_10)
          simp only [map_mul] at hrS2 hr3g hr110_01 hr101_01 hr110_10 hr101_10 hr111_10
          refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left (right_ne_zero_of_mul hcl2))
          linear_combination eval (upperProf P a 2) fS * eval (upperProf P a 3) f0 * hq -
            eval (a ∘ lowerInitSub 0) (A110 P) * lowerZ P id a 1 * a e01V * eval (a ∘ lowerInitSub 2) (f11 P) *
              (eval (upperProf P a 3) (f11 P) * eval (upperProf P a 3) f0 * hrS2 -
               eval (upperProf P a 2) (f11 P) * eval (upperProf P a 2) fS * hr3g) -
            a e03V * a w23_3V * eval (a ∘ lowerInitSub 0) (f11 P) * eval (upperProf P a 2) (f11 P) * eval (upperProf P a 2) fS *
              (eval (a ∘ lowerInitSub 2) (f11 P) * (a e01V * hr110_01 + lowerZ P id a 1 * hr101_01) -
               eval (a ∘ lowerInitSub 2) (g11 P) * (a e01V * hr110_10 + lowerZ P id a 1 * hr101_10 + a e01V * lowerZ P id a 1 * hr111_10)))
    -- Now `W_{y₃}(a₁₀₁,₁₁, f₁₁) = 0` too, hence `W_{y₃}(A, B) = 0`, contradicting `wronskianSub_ne_zero_of_allDeg`!
    have hWa101_11 : pairWronskian a101_11 (f11 P) (w3Sub 3) = 0 := by
      unfold pairWronskian at hWsum hWa111_01 ⊢; rw [map_add] at hWsum; linear_combination hWsum - hWa111_01
    have hW_all : wronskianSub P (w3Sub 3) = 0 := by
      rw [show wronskianSub P (w3Sub 3) = pairWronskian (topASub P) (topBSub P) (w3Sub 3) by unfold wronskianSub pairWronskian; ring,
        hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq, hA110_d, hA101_d, hA111_d, hz.B_eq, hz.B1_eq, hB111_eq]
      unfold pairWronskian at hWg_f hWa110_10 hWa110_01 hWa110_11 hWa101_10 hWa101_01 hWa101_11 hWa111_10 hWa111_01 hWa111_11 ⊢
      simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
        pderiv_X_of_ne (by decide : w23SubB ≠ w3Sub 3), pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
        pderiv_X_of_ne (by decide : w13SubB ≠ w3Sub 3), pderiv_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 3),
        mul_zero, add_zero]
      linear_combination
        X (w3Sub 0) * X w23SubB ^ 2 * X (w3Sub 1) ^ 2 * X w13SubB ^ 2 * X (w3Sub 2) ^ 2 * hWg_f +
        X (w3Sub 0) ^ 2 * X w23SubB ^ 2 * X (w3Sub 1) * X w13SubB ^ 2 * X (w3Sub 2) * hWa110_10 +
        X (w3Sub 0) ^ 2 * X w23SubB ^ 2 * X (w3Sub 1) * X w13SubB * X (w3Sub 2) ^ 2 * hWa110_01 +
        X (w3Sub 0) ^ 2 * X w23SubB ^ 2 * X (w3Sub 1) * X w13SubB ^ 2 * X (w3Sub 2) ^ 2 * hWa110_11 +
        X (w3Sub 0) ^ 2 * X w23SubB * X (w3Sub 1) ^ 2 * X w13SubB ^ 2 * X (w3Sub 2) * hWa101_10 +
        X (w3Sub 0) ^ 2 * X w23SubB * X (w3Sub 1) ^ 2 * X w13SubB * X (w3Sub 2) ^ 2 * hWa101_01 +
        X (w3Sub 0) ^ 2 * X w23SubB * X (w3Sub 1) ^ 2 * X w13SubB ^ 2 * X (w3Sub 2) ^ 2 * hWa101_11 +
        X (w3Sub 0) ^ 2 * X w23SubB ^ 2 * X (w3Sub 1) ^ 2 * X w13SubB ^ 2 * X (w3Sub 2) * hWa111_10 +
        X (w3Sub 0) ^ 2 * X w23SubB ^ 2 * X (w3Sub 1) ^ 2 * X w13SubB * X (w3Sub 2) ^ 2 * hWa111_01 +
        X (w3Sub 0) ^ 2 * X w23SubB ^ 2 * X (w3Sub 1) ^ 2 * X w13SubB ^ 2 * X (w3Sub 2) ^ 2 * hWa111_11
    exact wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hMA (w3Sub 3) hW_all

end AllZeroHyp

end BranchIIbStep1B4a

end
end IntegrableSystems.BHCC.GlobalO1LevelInf