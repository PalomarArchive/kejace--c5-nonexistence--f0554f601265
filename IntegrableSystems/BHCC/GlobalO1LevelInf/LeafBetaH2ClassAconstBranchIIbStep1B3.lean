module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbStep1B2

/-!
# Leaf `(β)`, `H₂`, Class `(A-const)`, Branch `(II'b)`, Subcase 2B-2 — Phase 2C (`Step1B3`)

Pure-kernel Lean formalization (arbitrary characteristic, `[Field K] [Infinite K]`,
zero `sorry` / `admit` / `native_decide`) of **Subcase `4B-4c`** (`f₁₀ = g₁₀ = 0`, `f₀₁ ≠ 0`,
`g₀₁ ≠ 0 → False`), following the pure-specialization Round-4 proof, yielding
**`AllZeroHyp.f01_eq_zero`** and **`AllZeroHyp.g01_eq_zero`**.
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

section BranchIIbStep1B3

variable {K : Type*} [Field K]

/-- If a univariate polynomial `P` vanishes at every `t : K` where `Q.eval t ≠ 0`, and `Q ≠ 0`,
then `P = 0`. -/
theorem poly_eq_zero_of_eval_zero_outside_poly [Infinite K] (P Q : Polynomial K) (hQ : Q ≠ 0)
    (hvan : ∀ t : K, Q.eval t ≠ 0 → P.eval t = 0) : P = 0 := by
  have hmul : P * Q = 0 := Polynomial.funext fun t ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_zero]
    by_cases ht : Q.eval t = 0
    · rw [ht, mul_zero]
    · rw [hvan t ht, zero_mul]
  exact (mul_eq_zero.mp hmul).resolve_right hQ

/-- Evaluating the 1-variable specialization of `Q` at `t` equals `eval (update a e t) Q`. -/
theorem eval_aeval_update (a : InitialData 4 K) (e : InitialVertex 4) (t : K)
    (Q : MvPolynomial (InitialVertex 4) K) :
    (MvPolynomial.aeval (fun w ↦ if w = e then Polynomial.X else Polynomial.C (a w)) Q).eval t =
      eval (update a e t) Q := by
  rw [MvPolynomial.aeval_def]
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C _ Q) = _
  rw [MvPolynomial.hom_eval₂]
  have hf : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := RingHom.ext fun x ↦ by simp
  have hg : (fun w ↦ (Polynomial.evalRingHom t) (if w = e then Polynomial.X else Polynomial.C (a w))) =
      update a e t := funext fun w ↦ by by_cases hw : w = e <;> simp [hw]
  rw [hf, hg]; rfl

/-- `evalZeroVar w` and `pderiv v` commute for `v ≠ w` when `Q.degreeOf v ≤ 1`. -/
theorem pderiv_evalZeroVar_comm [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ] {v w : σ} (hne : v ≠ w)
    {Q : MvPolynomial σ K} (hQd : Q.degreeOf v ≤ 1) :
    evalZeroVar w (pderiv v Q) = pderiv v (evalZeroVar w Q) := by
  have h1 := eq_X_mul_pderiv_add_evalZeroVar hQd
  have h2 := congrArg (evalZeroVar w) h1
  rw [map_add, map_mul, evalZeroVar_X_of_ne hne] at h2
  have h3 := congrArg (pderiv v) h2
  rw [map_add, Derivation.leibniz, pderiv_X_self,
    pderiv_eq_zero_of_notMem_vars (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one hQd)),
    pderiv_eq_zero_of_notMem_vars (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar v Q))] at h3
  simp only [smul_eq_mul, mul_zero, zero_add, add_zero, mul_one] at h3
  exact h3.symm

/-- If `F, G` have degree `≤ 1` in `v`, `pairWronskian F G v = 0`, and `v ∣ G` (`evalZeroVar v G = 0`)
with `G ≠ 0`, then `v ∣ F` (`evalZeroVar v F = 0`). -/
theorem evalZeroVar_eq_zero_of_pairWronskian_zero_right [Infinite K]
    {F G : MvPolynomial NonTop4 K} {v : NonTop4}
    (hFd : F.degreeOf v ≤ 1) (hGd : G.degreeOf v ≤ 1)
    (hGne : G ≠ 0) (hG0 : evalZeroVar v G = 0) (hW : pairWronskian F G v = 0) :
    evalZeroVar v F = 0 :=
  evalZeroVar_eq_zero_of_pairWronskian_zero_left hFd hGd hGne hG0 hW

/-- If `eval a (evalZeroVar e R) = 0` for every `a` with `eval a (evalZeroVar e G) ≠ 0`
(equivalently, `eval a R = 0` whenever `a e = 0` and `eval a G ≠ 0`) and `evalZeroVar e G ≠ 0`,
then `evalZeroVar e R = 0`. -/
theorem evalZeroVar_eq_zero_of_eval_zero_on_hyperplane [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ) {R G : MvPolynomial σ K} (hG : evalZeroVar e G ≠ 0)
    (hvan : ∀ a : σ → K, a e = 0 → eval a G ≠ 0 → eval a R = 0) :
    evalZeroVar e R = 0 := by
  refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun a ↦ ?_)
  rw [map_mul, eval_evalZeroVar, eval_evalZeroVar]
  by_cases hg : eval (update a e 0) G = 0
  · rw [hg, mul_zero]
  · rw [hvan (update a e 0) (update_self e 0 a) hg, zero_mul]

/-- `evalZeroVar e (clearedUpperEval4 P r Q) = clearedUpperEval4 P r Q` when `e` has bit 4 `= true`
and either `e` has bit `r = false` or `e = U_r.v` with `v ∉ Q.vars`. -/
theorem evalZeroVar_clearedUpperEval4_eq_self [Infinite K] {P : MvPolynomial (Vertex 4) K}
    {r : Fin 5} (_hr4 : r ≠ 4) {e : InitialVertex 4} (he4 : e.1 4 = true)
    {Q : MvPolynomial NonTop4 K} (_hQd : ∀ v, Q.degreeOf v ≤ 1)
    (_hQ0 : w3Sub 0 ∉ Q.vars) (_hQ1 : w3Sub 1 ∉ Q.vars) (_hQ2 : w3Sub 2 ∉ Q.vars)
    (hdir : ∀ u ∈ Q.vars, ∀ hw : Cube.weight (Fin.insertNth r true u.1) < 4,
      (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e)
    (hMA : IsMultiAffine P) :
    evalZeroVar e (clearedUpperEval4 P r Q) = clearedUpperEval4 P r Q := by
  refine MvPolynomial.funext fun a ↦ ?_
  rw [eval_evalZeroVar]
  unfold clearedUpperEval4
  have hL4_upd : update a e 0 ∘ lowerInitSub 4 = a ∘ lowerInitSub 4 :=
    comp_update_lower_of_bit_true 4 he4 a 0
  have hA4_upd : eval (update a e 0) (lowerA4 (polyFn P) 4) = eval a (lowerA4 (polyFn P) 4) := by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename, hL4_upd]
  have hB4_upd : eval (update a e 0) (lowerB4 (polyFn P) 4) = eval a (lowerB4 (polyFn P) 4) := by
    rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename, hL4_upd]
  simp only [map_sum, map_mul, eval_C, map_prod]
  refine Finset.sum_congr rfl fun d hd ↦ congrArg _ (Finset.prod_congr rfl fun u _ ↦ ?_)
  by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
  · simp only [hw, ↓reduceDIte, map_pow, eval_X]
    by_cases hdu : d u = 0
    · simp [hdu]
    · have huQ : u ∈ Q.vars := (mem_vars_iff_mem_support u).mpr ⟨d, hd, Finsupp.mem_support_iff.mpr hdu⟩
      rw [Function.update_of_ne (hdir u huQ hw)]
  · simp only [hw, ↓reduceDIte]
    split_ifs <;> simp [hA4_upd, hB4_upd]

namespace AllZeroHyp

set_option maxHeartbeats 800000 in
/-- **Subcase `4B-4c` Step 1a:** Assuming `f₀₁ ≠ 0` and `g₀₁ ≠ 0`, proves `a₁₁₁,₀ ≠ 0`,
`y₂ ∣ A₁,₁₀`, and non-proportionality of `(f₀₁, g₀₁)` between `U₂` and `U₃`. -/
private theorem subcase_4B4c_step1a [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf01 : f01 P ≠ 0) (hg01 : g01 P ≠ 0) :
    a111_0 P ≠ 0 ∧ evalZeroVar (w3Sub 2) (A110 P) = 0 ∧
      clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g01 P) ≠
        clearedUpperEval4 P 3 (f01 P) * clearedUpperEval4 P 2 (g01 P) := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  have hf10 := hz.f10_eq_zero
  have hg10 := hz.g10_eq_zero
  obtain ⟨hBA_rel, hW_BA⟩ := hz.B'_mul_g01_eq_A'_mul_f01
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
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
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg11_deg : ∀ v, (g11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.A011_deg _) _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A111_deg _) _
  have hA'_dead : w3Sub 0 ∉ A'.vars ∧ w3Sub 1 ∉ A'.vars ∧ w3Sub 2 ∉ A'.vars ∧ w23SubB ∉ A'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2⟩
  have hB'_dead : w3Sub 0 ∉ B'.vars ∧ w3Sub 1 ∉ B'.vars ∧ w3Sub 2 ∉ B'.vars ∧ w23SubB ∉ B'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2⟩
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hB'_dead.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hA'_dead.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧ w23SubB ∉ (a111_0 P).vars ∧ w13SubB ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  have hB111_g01 : B111 P * g01 P = A011 P * f01 P := by rw [hB111_eq, hA011_eq]; linear_combination X (w3Sub 2) * hBA_rel
  -- Identity `(4B4c-1)` for `r ∈ {3, 4}`!
  have h4B4c1 (r : Fin 5) (hr : r = 3 ∨ r = 4) (a : InitialData 4 K)
      (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval (upperProf P a 2) (f01 P) * eval (a ∘ lowerInitSub 2) (g01 P) *
        eval (a ∘ lowerInitSub 0) (B111 P) * eval (upperProf P a r) (a111_0 P) =
      eval (a ∘ lowerInitSub 2) (f01 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
        (eval (upperProf P a 2) (g01 P) * eval (upperProf P a r) (f01 P) -
          eval (upperProf P a 2) (f01 P) * eval (upperProf P a r) (g01 P)) := by
    -- Prove as a cleared polynomial identity in `a` via `hEq`!
    have hr3_or_4 : ∀ b : InitialData 4 K,
        (∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0) →
        eval b (X e01V * X w0V * X e12V * lowerB4 (polyFn P) 1 *
          rename (lowerInitSub 0) (B111 P) * rename (lowerInitSub 0) (A110 P) *
          rename (lowerInitSub 2) (A011 P) * clearedUpperEval P 2 (A011 P)) ≠ 0 →
        eval (upperProf P b 2) (f01 P) * eval (b ∘ lowerInitSub 2) (g01 P) *
          eval (b ∘ lowerInitSub 0) (B111 P) * eval (upperProf P b r) (a111_0 P) =
        eval (b ∘ lowerInitSub 2) (f01 P) * eval (b ∘ lowerInitSub 0) (A110 P) *
          (eval (upperProf P b 2) (g01 P) * eval (upperProf P b r) (f01 P) -
            eval (upperProf P b 2) (f01 P) * eval (upperProf P b r) (g01 P)) := by
      intro b hbA hbG
      simp only [map_mul, eval_X, eval_rename, mul_ne_zero_iff] at hbG
      obtain ⟨⟨⟨⟨⟨⟨⟨hbe01, hbw0⟩, hbe12⟩, hbB1⟩, hbL0B⟩, hbL0A⟩, hbL2A⟩, hbclU2⟩ := hbG
      rw [eval_clearedUpperEval 2 hz.A011_deg b (fun k _ ↦ hbA k)] at hbclU2
      have hZ1 : lowerZ P id b 1 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hbB1) (hbA 1)
      have h0 := hz.hEq r hr b hbe01 hbw0 hbe12 hbL0B hbL0A hbL2A (fun m _ _ ↦ hbA m) hZ1
      simp only [hf10, hg10, map_zero, mul_zero, zero_sub] at h0
      have hrL2 := congrArg (MvPolynomial.eval (b ∘ lowerInitSub 2)) hB111_g01
      have hrU2 := congrArg (MvPolynomial.eval (upperProf P b 2)) hB111_g01
      simp only [map_mul] at hrL2 hrU2
      have hfac : eval (b ∘ lowerInitSub 2) (A011 P) * eval (upperProf P b 2) (A011 P) *
          (eval (upperProf P b 2) (f01 P) * eval (b ∘ lowerInitSub 2) (g01 P) *
            eval (b ∘ lowerInitSub 0) (B111 P) * eval (upperProf P b r) (a111_0 P) -
           eval (b ∘ lowerInitSub 2) (f01 P) * eval (b ∘ lowerInitSub 0) (A110 P) *
            (eval (upperProf P b 2) (g01 P) * eval (upperProf P b r) (f01 P) -
              eval (upperProf P b 2) (f01 P) * eval (upperProf P b r) (g01 P))) = 0 := by
        linear_combination -(eval (b ∘ lowerInitSub 2) (g01 P) * eval (upperProf P b 2) (g01 P)) * h0 -
          eval (upperProf P b 2) (B111 P) * eval (b ∘ lowerInitSub 0) (A110 P) * eval (upperProf P b r) (g01 P) *
            eval (upperProf P b 2) (g01 P) * hrL2 +
          eval (upperProf P b 2) (A011 P) * eval (b ∘ lowerInitSub 0) (A110 P) * eval (upperProf P b r) (f01 P) *
            eval (upperProf P b 2) (g01 P) * hrL2 -
          (eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) (B111 P) * eval (upperProf P b r) (a111_0 P) *
            eval (b ∘ lowerInitSub 2) (g01 P) +
           eval (b ∘ lowerInitSub 2) (A011 P) * eval (b ∘ lowerInitSub 0) (A110 P) * eval (b ∘ lowerInitSub 2) (f01 P) *
            eval (upperProf P b r) (g01 P)) * hrU2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hbL2A (right_ne_zero_of_mul hbclU2)))
    -- Lift to ALL `a` with `∀ m, A(L_m) ≠ 0` by clearing `U_2` (`clearedUpperEval 2`) and `U_r` (`clearedUpperEval r`)!
    let Rpoly : MvPolynomial (InitialVertex 4) K :=
      clearedUpperEval P 2 (f01 P) * rename (lowerInitSub 2) (g01 P) * rename (lowerInitSub 0) (B111 P) *
        clearedUpperEval P r (a111_0 P) -
      rename (lowerInitSub 2) (f01 P) * rename (lowerInitSub 0) (A110 P) *
        (clearedUpperEval P 2 (g01 P) * clearedUpperEval P r (f01 P) -
          clearedUpperEval P 2 (f01 P) * clearedUpperEval P r (g01 P))
    have hR0 : Rpoly = 0 := by
      let G0 := (∏ m : Fin 5, lowerA4 (polyFn P) m) *
        (X e01V * X w0V * X e12V * lowerB4 (polyFn P) 1 *
          rename (lowerInitSub 0) (B111 P) * rename (lowerInitSub 0) (A110 P) *
          rename (lowerInitSub 2) (A011 P) * clearedUpperEval P 2 (A011 P))
      have hG0 : G0 ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (hB_ne 1))
          (rename_lowerInitSub_ne_zero 0 hz.B111_ne)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
          (rename_lowerInitSub_ne_zero 2 hz.A011_ne)) (clearedUpperEval_ne_zero hz.cand 2 hz.A011_deg hz.A011_ne))
      refine eq_zero_of_mul_eq_zero_right hG0 (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b G0 = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        rw [map_mul] at hb
        have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
          have hp := left_ne_zero_of_mul hb; rw [map_prod] at hp; exact (Finset.prod_ne_zero_iff.mp hp) m (Finset.mem_univ m)
        have h1 := hr3_or_4 b hbA (right_ne_zero_of_mul hb)
        simp only [Rpoly, map_sub, map_mul, eval_rename,
          eval_clearedUpperEval 2 hf01_deg b (fun k _ ↦ hbA k),
          eval_clearedUpperEval 2 hg01_deg b (fun k _ ↦ hbA k),
          eval_clearedUpperEval r hf01_deg b (fun k _ ↦ hbA k),
          eval_clearedUpperEval r hg01_deg b (fun k _ ↦ hbA k),
          eval_clearedUpperEval r ha111_deg b (fun k _ ↦ hbA k)]
        linear_combination (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval b (lowerA4 (polyFn P) k)) *
          (∏ k ∈ Finset.univ.erase r, eval b (lowerA4 (polyFn P) k)) * h1
    have hev := congrArg (MvPolynomial.eval a) hR0
    simp only [Rpoly, map_zero, map_sub, map_mul, eval_rename,
      eval_clearedUpperEval 2 hf01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval 2 hg01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hf01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r hg01_deg a (fun k _ ↦ haA k),
      eval_clearedUpperEval r ha111_deg a (fun k _ ↦ haA k)] at hev
    have hden_ne : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)
    have hfac : ((∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k))) *
        (eval (upperProf P a 2) (f01 P) * eval (a ∘ lowerInitSub 2) (g01 P) *
          eval (a ∘ lowerInitSub 0) (B111 P) * eval (upperProf P a r) (a111_0 P) -
         eval (a ∘ lowerInitSub 2) (f01 P) * eval (a ∘ lowerInitSub 0) (A110 P) *
          (eval (upperProf P a 2) (g01 P) * eval (upperProf P a r) (f01 P) -
            eval (upperProf P a 2) (f01 P) * eval (upperProf P a r) (g01 P))) = 0 := by linear_combination hev
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hden_ne)
  -- Bullet 1: `a111_0 P ≠ 0` (and `f01(U_2) g01(U_3) ≠ f01(U_3) g01(U_2)`)!
  have hnot_fg23 : clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g01 P) ≠
      clearedUpperEval4 P 3 (f01 P) * clearedUpperEval4 P 2 (g01 P) := by
    intro heq23
    -- First show `a111_0 P = 0` from `h4B4c1 3`, then `f01(U_2) g01(U_4) = f01(U_4) g01(U_2)` from `h4B4c1 4`,
    -- then kill `W_{y₃}(f01, g01)` via `e24V`, then `ratio_const_of_direct_upper2_eq_34` contradicts `not_B111_prop_A011`!
    have ha111_zero : a111_0 P = 0 := by
      let G := clearedUpperEval4 P 2 (f01 P) * rename (lowerInitSub 2) (g01 P) * rename (lowerInitSub 0) (B111 P)
      have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero
        (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01 hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1)
        (rename_lowerInitSub_ne_zero 2 hg01)) (rename_lowerInitSub_ne_zero 0 hz.B111_ne)
      refine eq_zero_of_eval_upperProf_zero hz.cand 3 (a111_0 P) G hG fun a haG haA ↦ ?_
      simp only [G, map_mul, eval_rename, mul_ne_zero_iff] at haG
      obtain ⟨⟨hcl2, hL2g⟩, hL0B⟩ := haG
      rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a (haA 4)] at hcl2
      have h0 := h4B4c1 3 (Or.inl rfl) a haA
      have he23 := congrArg (MvPolynomial.eval a) heq23
      simp only [map_mul,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a (haA 4),
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a (haA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a (haA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a (haA 4)] at he23
      have hfg23 : eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g01 P) =
          eval (upperProf P a 3) (f01 P) * eval (upperProf P a 2) (g01 P) := by
        have hfac : eval a (lowerA4 (polyFn P) 4) * eval a (lowerA4 (polyFn P) 4) *
            (eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g01 P) -
              eval (upperProf P a 3) (f01 P) * eval (upperProf P a 2) (g01 P)) = 0 := by linear_combination he23
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (haA 4) (haA 4)))
      have h1 : eval (upperProf P a 2) (f01 P) * eval (a ∘ lowerInitSub 2) (g01 P) *
          eval (a ∘ lowerInitSub 0) (B111 P) * eval (upperProf P a 3) (a111_0 P) = 0 := by
        linear_combination h0 - eval (a ∘ lowerInitSub 2) (f01 P) * eval (a ∘ lowerInitSub 0) (A110 P) * hfg23
      exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero (right_ne_zero_of_mul hcl2) hL2g) hL0B)
    let G34 := rename (lowerInitSub 2) (f01 P) * rename (lowerInitSub 0) (A110 P)
    have hG34 : G34 ≠ 0 := mul_ne_zero (rename_lowerInitSub_ne_zero 2 hf01) (rename_lowerInitSub_ne_zero 0 hz.A110_ne)
    have hfg_eq (a : InitialData 4 K) (haG : eval a G34 ≠ 0) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
        (r : Fin 5) (hr : r = 3 ∨ r = 4) :
        eval (upperProf P a 2) (f01 P) * eval (upperProf P a r) (g01 P) =
          eval (upperProf P a r) (f01 P) * eval (upperProf P a 2) (g01 P) := by
      have h0 := h4B4c1 r hr a haA
      rw [ha111_zero, map_zero, mul_zero] at h0
      simp only [G34, map_mul, eval_rename] at haG
      have h1 := (mul_eq_zero.mp h0.symm).resolve_left haG
      exact sub_eq_zero.mp (by linear_combination -h1)
    have hWy3 : pairWronskian (f01 P) (g01 P) (w3Sub 3) = 0 := by
      rw [← show upSlot 2 4 = w3Sub 3 by decide]
      let G4 := G34 * clearedUpperEval P 4 (g01 P)
      have hG4 : G4 ≠ 0 := mul_ne_zero hG34 (clearedUpperEval_ne_zero hz.cand 4 hg01_deg hg01)
      refine pairWronskian_eq_zero_of_solo_solved_upper hz.cand 2 4 (by decide) e24V (w3Sub 2) (by decide)
        (hf01_deg _) (hg01_deg _)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e24V.1 2 = false) u hw)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e24V.1 2 = false) u hw)
        (fun m hm2 hm4 hmem ↦ by
          exfalso; rcases upSlot_mem_012 2 m hm2 hm4 with h0 | h1 | h2
          · exact hf01_dead.1 (h0 ▸ hmem)
          · exact hf01_dead.2.1 (h1 ▸ hmem)
          · exact hf01_dead.2.2.1 (h2 ▸ hmem))
        (fun m hm2 hm4 hmem ↦ by
          exfalso; rcases upSlot_mem_012 2 m hm2 hm4 with h0 | h1 | h2
          · exact hg01_dead.1 (h0 ▸ hmem)
          · exact hg01_dead.2.1 (h1 ▸ hmem)
          · exact hg01_dead.2.2.1 (h2 ▸ hmem))
        G4 hG4 (fun a ↦ eval (upperProf P a 4) (g01 P)) (fun a ↦ eval (upperProf P a 4) (f01 P))
        (fun a haG haA ↦ by
          rw [map_mul] at haG; have hcl := right_ne_zero_of_mul haG
          rw [eval_clearedUpperEval 4 hg01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl)
        (fun a t ↦ eval_upperProf_update_indep hMA 4 e24V (g01 P)
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e24V.1 4 = false) u hw)
          (fun m hm4 hmem ↦ by
            by_cases hm3 : m = 3
            · subst hm3; decide
            · exfalso
              have hc : ∀ k : Fin 5, k ≠ 4 → k ≠ 3 → upSlot 4 k = w3Sub 0 ∨ upSlot 4 k = w3Sub 1 ∨ upSlot 4 k = w3Sub 2 := by decide
              rcases hc m hm4 hm3 with h0 | h1 | h2
              · exact hg01_dead.1 (h0 ▸ hmem)
              · exact hg01_dead.2.1 (h1 ▸ hmem)
              · exact hg01_dead.2.2.1 (h2 ▸ hmem)) a t)
        (fun a t ↦ eval_upperProf_update_indep hMA 4 e24V (f01 P)
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e24V.1 4 = false) u hw)
          (fun m hm4 hmem ↦ by
            by_cases hm3 : m = 3
            · subst hm3; decide
            · exfalso
              have hc : ∀ k : Fin 5, k ≠ 4 → k ≠ 3 → upSlot 4 k = w3Sub 0 ∨ upSlot 4 k = w3Sub 1 ∨ upSlot 4 k = w3Sub 2 := by decide
              rcases hc m hm4 hm3 with h0 | h1 | h2
              · exact hf01_dead.1 (h0 ▸ hmem)
              · exact hf01_dead.2.1 (h1 ▸ hmem)
              · exact hf01_dead.2.2.1 (h2 ▸ hmem)) a t)
        (fun a haG haA ↦ by rw [map_mul] at haG; exact (hfg_eq a (left_ne_zero_of_mul haG) haA 4 (Or.inr rfl)).trans (mul_comm _ _))
    obtain ⟨c, hc⟩ := ratio_const_of_direct_upper2_eq_34 hz.cand hf01_deg hg01_deg hg01 hf01_dead.2.2.2.1 hg01_dead.2.2.2.1
      (fun j ↦ by
        fin_cases j
        · exact pairWronskian_eq_zero_of_notMem hf01_dead.1 hg01_dead.1
        · exact pairWronskian_eq_zero_of_notMem hf01_dead.2.1 hg01_dead.2.1
        · exact pairWronskian_eq_zero_of_notMem hf01_dead.2.2.1 hg01_dead.2.2.1
        · exact hWy3)
      G34 hG34 hfg_eq
    have hB_prop : B111 P = C c * A011 P := by
      have hfac : g01 P * (B111 P - C c * A011 P) = 0 := by linear_combination hB111_g01 + A011 P * hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hg01)
    exact hz.not_B111_prop_A011 hB_prop
  have ha111_ne : a111_0 P ≠ 0 := by
    intro ha0
    apply hnot_fg23
    apply sub_eq_zero.mp
    let G := (∏ m : Fin 5, lowerA4 (polyFn P) m) * rename (lowerInitSub 2) (f01 P) * rename (lowerInitSub 0) (A110 P)
    have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m)
      (rename_lowerInitSub_ne_zero 2 hf01)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne)
    refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b G = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [G, map_mul, map_prod, eval_rename, mul_ne_zero_iff] at hb
      obtain ⟨⟨hprod, hL2f⟩, hL0A⟩ := hb
      have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp hprod) m (Finset.mem_univ m)
      have h0 := h4B4c1 3 (Or.inl rfl) b hbA
      rw [ha0, map_zero, mul_zero] at h0
      have h1 := (mul_eq_zero.mp h0.symm).resolve_left (mul_ne_zero hL2f hL0A)
      simp only [map_sub, map_mul,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b (hbA 4)]
      linear_combination -eval b (lowerA4 (polyFn P) 4) * eval b (lowerA4 (polyFn P) 4) * h1
  -- Bullet 2: `y₂ ∣ A110 P` (`evalZeroVar (w3Sub 2) (A110 P) = 0`) by setting `e03V = L₀.y₂ = 0` in cleared `(4B4c-1)` (`r = 3`)!
  have h4B4c1_cl3 :
      clearedUpperEval4 P 2 (f01 P) * rename (lowerInitSub 2) (g01 P) * rename (lowerInitSub 0) (B111 P) *
        clearedUpperEval4 P 3 (a111_0 P) =
      rename (lowerInitSub 2) (f01 P) * rename (lowerInitSub 0) (A110 P) *
        (clearedUpperEval4 P 2 (g01 P) * clearedUpperEval4 P 3 (f01 P) -
          clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g01 P)) := by
    apply sub_eq_zero.mp
    let G := ∏ m : Fin 5, lowerA4 (polyFn P) m
    have hG : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m
    refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b G = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
        rw [map_prod] at hb; exact (Finset.prod_ne_zero_iff.mp hb) m (Finset.mem_univ m)
      have h0 := h4B4c1 3 (Or.inl rfl) b hbA
      simp only [map_sub, map_mul, eval_rename,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) ha111_deg ha111_dead.1 ha111_dead.2.1 ha111_dead.2.2.1 b (hbA 4)]
      linear_combination eval b (lowerA4 (polyFn P) 4) * eval b (lowerA4 (polyFn P) 4) * h0
  have hA110_y2 : evalZeroVar (w3Sub 2) (A110 P) = 0 := by
    have h0 := congrArg (evalZeroVar e03V) h4B4c1_cl3
    have hL0B0 : evalZeroVar e03V (rename (lowerInitSub 0) (B111 P)) = 0 := by
      rw [hB111_eq, map_mul, rename_X, show lowerInitSub 0 (w3Sub 2) = e03V by decide, map_mul, evalZeroVar_X_self, zero_mul]
    have hL2f : evalZeroVar e03V (rename (lowerInitSub 2) (f01 P)) = rename (lowerInitSub 2) (f01 P) :=
      evalZeroVar_rename_lower_of_bit_true (by decide : e03V.1 2 = true) (f01 P)
    have hcl2f := evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
      hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1
      (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hf01_dead.2.2.2.2) hMA
    have hcl2g := evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (2 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
      hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1
      (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hg01_dead.2.2.2.2) hMA
    have hcl3f := evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (3 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
      hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1
      (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw) hMA
    have hcl3g := evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (3 : Fin 5) ≠ 4) (by decide : e03V.1 4 = true)
      hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1
      (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw) hMA
    simp only [map_mul, map_sub, hL0B0, mul_zero, zero_mul, hL2f, hcl2f, hcl2g, hcl3f, hcl3g] at h0
    have hnot_fg23' : clearedUpperEval4 P 2 (g01 P) * clearedUpperEval4 P 3 (f01 P) -
        clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g01 P) ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hnot_fg23 (by linear_combination -heq)
    have h1 := (mul_eq_zero.mp h0.symm).resolve_right hnot_fg23'
    have h2 := (mul_eq_zero.mp h1).resolve_left (rename_lowerInitSub_ne_zero 2 hf01)
    have hren : evalZeroVar e03V (rename (lowerInitSub 0) (A110 P)) =
        rename (lowerInitSub 0) (evalZeroVar (w3Sub 2) (A110 P)) := by
      refine MvPolynomial.funext fun g ↦ ?_
      simp only [eval_evalZeroVar, eval_rename,
        comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide)]
    rw [hren] at h2
    by_contra hne
    exact rename_lowerInitSub_ne_zero 0 hne h2
  exact ⟨ha111_ne, hA110_y2, hnot_fg23⟩

set_option maxHeartbeats 1200000 in
/-- **Subcase `4B-4c` Step 1:** Assuming `f₀₁ ≠ 0` and `g₀₁ ≠ 0`, proves `a₁₁₁,₀ ≠ 0`,
`y₂ ∣ A₁,₁₀`, and `y₂ ∣ A₁,₀₁`. -/
theorem subcase_4B4c_step1 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf01 : f01 P ≠ 0) (hg01 : g01 P ≠ 0) :
    a111_0 P ≠ 0 ∧ evalZeroVar (w3Sub 2) (A110 P) = 0 ∧ evalZeroVar (w3Sub 2) (A101 P) = 0 := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  have hf10 := hz.f10_eq_zero
  have hg10 := hz.g10_eq_zero
  obtain ⟨hBA_rel, hW_BA⟩ := hz.B'_mul_g01_eq_A'_mul_f01
  obtain ⟨ha101_0, ha110_0⟩ := hz.caseB_a101_a110_zero
  obtain ⟨ha111_ne, hA110_y2, hnot_fg23⟩ := hz.subcase_4B4c_step1a hf01 hg01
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
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.B111_deg _) _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_pd hz.A011_deg _) _
  have hf11_deg : ∀ v, (f11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.B111_deg _) _
  have hg11_deg : ∀ v, (g11 P).degreeOf v ≤ 1 := deg_le_one_pd (deg_le_one_pd hz.A011_deg _) _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez (deg_le_one_ez hz.A111_deg _) _
  have hA'_dead : w3Sub 0 ∉ A'.vars ∧ w3Sub 1 ∉ A'.vars ∧ w3Sub 2 ∉ A'.vars ∧ w23SubB ∉ A'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2⟩
  have hB'_dead : w3Sub 0 ∉ B'.vars ∧ w3Sub 1 ∉ B'.vars ∧ w3Sub 2 ∉ B'.vars ∧ w23SubB ∉ B'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2⟩
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hB'_dead.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hA'_dead.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧ w23SubB ∉ (a111_0 P).vars ∧ w13SubB ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
     notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2),
     notMem_vars_evalZeroVar _ _⟩
  -- Bullet 3: `y₂ ∣ A101 P` (`evalZeroVar (w3Sub 2) (A101 P) = 0`) via `[e03V^2]` of `B(U_2) A(U_3) - B(U_3) A(U_2) = 0`!
  set A110' := pderiv (w3Sub 2) (A110 P)
  have hA110_eq : A110 P = X (w3Sub 2) * A110' := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hz.A110_deg (w3Sub 2)) hA110_y2
  have hA110'_dead : w3Sub 0 ∉ A110'.vars ∧ w3Sub 1 ∉ A110'.vars ∧ w3Sub 2 ∉ A110'.vars ∧ w23SubB ∉ A110'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.2⟩
  set A101_0 := evalZeroVar (w3Sub 2) (A101 P)
  set A101_1 := pderiv (w3Sub 2) (A101 P)
  have hA101_dec : A101 P = A101_0 + X (w3Sub 2) * A101_1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hz.A101_deg (w3Sub 2)); linear_combination h1
  have hA101_0_w13 : evalZeroVar w13SubB A101_0 = 0 := ha101_0
  have hA101_0_eq : A101_0 = X w13SubB * pderiv w13SubB A101_0 :=
    eq_X_mul_pderiv_of_evalZeroVar_eq_zero (deg_le_one_ez hz.A101_deg _ w13SubB) hA101_0_w13
  set A111_0 := evalZeroVar (w3Sub 2) (A111 P)
  set A111_1 := pderiv (w3Sub 2) (A111 P)
  have hA111_dec : A111 P = A111_0 + X (w3Sub 2) * A111_1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hz.A111_deg (w3Sub 2)); linear_combination h1
  have hA111_0_dec : A111_0 = a111_0 P + X w13SubB * pderiv w13SubB A111_0 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_ez hz.A111_deg (w3Sub 2) w13SubB)
    change A111_0 = X w13SubB * pderiv w13SubB A111_0 + a111_0 P at h1; linear_combination h1
  -- Extract the exact `[e03V^2]` identity at every `a` with `∀ m, A(L_m) ≠ 0`!
  have he03_sq (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
      eval (a ∘ lowerInitSub 0) B' * (lowerZ P id a 1)^2 * lowerZ P id a 2 * (a e01V)^4 * (a e02V)^2 *
        a e13V * a e23V * a w0V * a w23_3V *
        (eval (a ∘ lowerInitSub 0) A101_0 * eval (a ∘ lowerInitSub 3) B' *
            (eval (upperProf P a 3) A' * eval (upperProf P a 2) (f01 P) -
              eval (upperProf P a 3) B' * eval (upperProf P a 2) (g01 P)) +
          a w0V * (eval (a ∘ lowerInitSub 0) A111_0 * eval (a ∘ lowerInitSub 3) B' *
              (eval (upperProf P a 3) A' * eval (upperProf P a 2) (f01 P) -
                eval (upperProf P a 3) B' * eval (upperProf P a 2) (g01 P)) -
            eval (a ∘ lowerInitSub 3) A' * eval (a ∘ lowerInitSub 0) B' * eval (upperProf P a 3) B' *
              eval (upperProf P a 2) (a111_0 P))) = 0 := by
    -- Build univariate polynomials in `t = e03V` for `A_L0(t), B_L0(t), A_L3(t), B_L3(t)` and `A_L0^2 * A_L3 * (B(U_2)A(U_3) - B(U_3)A(U_2))`!
    set z1 : K := lowerZ P id a 1
    set z2 : K := lowerZ P id a 2
    set A0p : K := eval (a ∘ lowerInitSub 0) A'
    set B0p : K := eval (a ∘ lowerInitSub 0) B'
    set A110_0p : K := eval (a ∘ lowerInitSub 0) A110'
    set A101_00 : K := eval (a ∘ lowerInitSub 0) A101_0
    set A101_01 : K := eval (a ∘ lowerInitSub 0) A101_1
    set A111_00 : K := eval (a ∘ lowerInitSub 0) A111_0
    set A111_01 : K := eval (a ∘ lowerInitSub 0) A111_1
    set A3p : K := eval (a ∘ lowerInitSub 3) A'
    set B3p : K := eval (a ∘ lowerInitSub 3) B'
    set A1_3 : K := eval (a ∘ lowerInitSub 3) (A1 P)
    set f01_2 : K := eval (upperProf P a 2) (f01 P)
    set f11_2 : K := eval (upperProf P a 2) (f11 P)
    set g01_2 : K := eval (upperProf P a 2) (g01 P)
    set g11_2 : K := eval (upperProf P a 2) (g11 P)
    set A110p_2 : K := eval (upperProf P a 2) A110'
    set a101_10_2 : K := eval (upperProf P a 2) (pderiv w13SubB A101_0)
    set A101_y2_2 : K := eval (upperProf P a 2) A101_1
    set a111_0_2 : K := eval (upperProf P a 2) (a111_0 P)
    set a111_10_2 : K := eval (upperProf P a 2) (pderiv w13SubB A111_0)
    set A111_y2_2 : K := eval (upperProf P a 2) A111_1
    set Ap_3 : K := eval (upperProf P a 3) A'
    set Bp_3 : K := eval (upperProf P a 3) B'
    set A1_U3 : K := eval (upperProf P a 3) (A1 P)
    let pAL0 : Polynomial K :=
      Polynomial.C (a e01V * a e02V * (A101_00 + a w0V * A111_00)) +
      Polynomial.C (a w0V * a e02V * A0p + a e01V * (a w0V * A110_0p + a e02V * A101_01 + a w0V * a e02V * A111_01)) * Polynomial.X
    let pBL0 : Polynomial K := Polynomial.C (a e01V * a w0V * a e02V * B0p) * Polynomial.X
    let pAL3 : Polynomial K := Polynomial.C (a w23_3V * a e13V * a e23V * A3p) + Polynomial.C A1_3 * Polynomial.X
    let pBL3 : Polynomial K := Polynomial.C (a w23_3V * a e13V * a e23V * B3p) * Polynomial.X
    -- Cleared numerators: `B(U_2) = (-pBL0 / pAL0) * e01 * z1 * (-pBL3 / pAL3) * (f01_2 + X * f11_2)` etc.,
    -- multiply `B(U_2) A(U_3) - B(U_3) A(U_2)` by `pAL0^2 * pAL3`:
    let pBU2 : Polynomial K := pBL0 * pBL3 * Polynomial.C (a e01V * z1) * (Polynomial.C f01_2 + Polynomial.C f11_2 * Polynomial.X)
    let pAU3 : Polynomial K := pAL0 * Polynomial.C (a e01V * z1 * z2 * Ap_3) - pBL0 * Polynomial.C A1_U3
    let pBU3 : Polynomial K := -pBL0 * Polynomial.C (a e01V * z1 * z2 * Bp_3)
    let pU2 (Q : MvPolynomial NonTop4 K) : Polynomial K :=
      Polynomial.C (eval (upperProf P a 2) (evalZeroVar w13SubB Q)) +
      Polynomial.C (eval (upperProf P a 2) (pderiv w13SubB Q)) * Polynomial.X
    let pAU2 : Polynomial K :=
      -pAL0 * pBL3 * Polynomial.C (a e01V * z1) * (Polynomial.C g01_2 + Polynomial.C g11_2 * Polynomial.X) +
      pBL0 * pBL3 * (Polynomial.C (a e01V) * pU2 A110' + Polynomial.C z1 * pU2 A101_1 + Polynomial.C (a e01V * z1) * pU2 A111_1) -
      pBL0 * pAL3 * (Polynomial.C (z1 * a101_10_2) * Polynomial.X + Polynomial.C (a e01V * z1) * (Polynomial.C a111_0_2 + Polynomial.C a111_10_2 * Polynomial.X))
    let P_t : Polynomial K := pBU2 * pAU3 - pBU3 * pAU2
    have hAL0_ev (t : K) : eval (update a e03V t) (lowerA4 (polyFn P) 0) = pAL0.eval t := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide),
        hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq, hA110_eq, hA101_dec, hA111_dec]
      simp only [pAL0, map_add, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 2), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
        Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
        eval_update_of_notMem hA'_dead.2.2.1, eval_update_of_notMem hA110'_dead.2.2.1,
        eval_update_of_notMem (show w3Sub 2 ∉ A101_0.vars from notMem_vars_evalZeroVar (w3Sub 2) (A101 P)),
        eval_update_of_notMem (show w3Sub 2 ∉ A101_1.vars from notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2))),
        eval_update_of_notMem (show w3Sub 2 ∉ A111_0.vars from notMem_vars_evalZeroVar (w3Sub 2) (A111 P)),
        eval_update_of_notMem (show w3Sub 2 ∉ A111_1.vars from notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2))),
        show (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V from congrArg a (by decide),
        show (a ∘ lowerInitSub 0) w23SubB = a w0V from congrArg a (by decide),
        show (a ∘ lowerInitSub 0) (w3Sub 1) = a e02V from congrArg a (by decide),
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [A0p, A110_0p, A101_00, A101_01, A111_00, A111_01]; ring
    have hBL0_ev (t : K) : eval (update a e03V t) (lowerB4 (polyFn P) 0) = pBL0.eval t := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq 0 e03V (w3Sub 2) (by decide),
        hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [pBL0, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), Function.update_of_ne (by decide : w23SubB ≠ w3Sub 2),
        Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), eval_update_of_notMem hB'_dead.2.2.1,
        show (a ∘ lowerInitSub 0) (w3Sub 0) = a e01V from congrArg a (by decide),
        show (a ∘ lowerInitSub 0) w23SubB = a w0V from congrArg a (by decide),
        show (a ∘ lowerInitSub 0) (w3Sub 1) = a e02V from congrArg a (by decide),
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [B0p]; ring
    have hAL3_ev (t : K) : eval (update a e03V t) (lowerA4 (polyFn P) 3) = pAL3.eval t := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide),
        hz.A_eq, hz.A0_eq, hA011_eq]
      simp only [pAL3, map_add, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), eval_update_of_notMem hA'_dead.1,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
        show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) (w3Sub 2) = a e23V from congrArg a (by decide),
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [A3p, A1_3]; ring
    have hBL3_ev (t : K) : eval (update a e03V t) (lowerB4 (polyFn P) 3) = pBL3.eval t := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e03V (w3Sub 0) (by decide),
        hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [pBL3, map_mul, eval_X, update_self,
        Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), eval_update_of_notMem hB'_dead.1,
        show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide),
        show (a ∘ lowerInitSub 3) (w3Sub 2) = a e23V from congrArg a (by decide),
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [B3p]; ring
    have hQ_ne : pAL0 * pAL3 ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun p : Polynomial K ↦ p.eval (a e03V)) h0
      rw [Polynomial.eval_mul, Polynomial.eval_zero, ← hAL0_ev, ← hAL3_ev, update_eq_self] at hev
      exact mul_ne_zero (haA 0) (haA 3) hev
    have hP0 : P_t = 0 := poly_eq_zero_of_eval_zero_outside_poly P_t (pAL0 * pAL3) hQ_ne fun t ht ↦ by
      rw [Polynomial.eval_mul] at ht
      have ht0 : pAL0.eval t ≠ 0 := left_ne_zero_of_mul ht
      have ht3 : pAL3.eval t ≠ 0 := right_ne_zero_of_mul ht
      let at_ : InitialData 4 K := update a e03V t
      have hat_A : ∀ m : Fin 5, eval at_ (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
        rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
        · dsimp only [at_]; rwa [hAL0_ev]
        · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 1 (by decide : e03V.1 1 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1
        · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 2 (by decide : e03V.1 2 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 2
        · dsimp only [at_]; rwa [hAL3_ev]
        · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e03V.1 4 = true)]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 4
      have hZ1_t : lowerZ P id at_ 1 = z1 := by
        dsimp only [at_, z1]; unfold lowerZ
        simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename,
          comp_update_lower_of_bit_true 1 (by decide : e03V.1 1 = true)]
      have hZ2_t : lowerZ P id at_ 2 = z2 := by
        dsimp only [at_, z2]; unfold lowerZ
        simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename,
          comp_update_lower_of_bit_true 2 (by decide : e03V.1 2 = true)]
      have hZ0_t : lowerZ P id at_ 0 = -pBL0.eval t / pAL0.eval t := by
        dsimp only [at_]; unfold lowerZ; simp only [Function.comp_id, hAL0_ev, hBL0_ev]
      have hZ3_t : lowerZ P id at_ 3 = -pBL3.eval t / pAL3.eval t := by
        dsimp only [at_]; unfold lowerZ; simp only [Function.comp_id, hAL3_ev, hBL3_ev]
      have hU2_ind (Q : MvPolynomial NonTop4 K)
          (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w13SubB ∉ Q.vars) :
          eval (upperProf P at_ 2) Q = eval (upperProf P a 2) Q :=
        eval_upperProf_update_indep4 hMA (by decide) (by decide : e03V.1 4 = true) hQ.1 hQ.2.1 hQ.2.2.1
          (upper_dir_ne_of_notMem (v := w13SubB) (hv_lt := by decide) (by decide) hQ.2.2.2) a t
      have hU3_ind (Q : MvPolynomial NonTop4 K) (hQ0 : w3Sub 0 ∉ Q.vars) :
          eval (upperProf P at_ 3) Q = eval (upperProf P a 3) Q :=
        eval_upperProf_update_indep hMA 3 e03V Q
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e03V.1 3 = false) u hw)
          (fun m hm3 hmem ↦ by
            by_cases hm0 : m = 0
            · subst hm0; exfalso; exact hQ0 ((show upSlot 3 0 = w3Sub 0 by decide) ▸ hmem)
            · have hc : ∀ k : Fin 5, k ≠ 3 → k ≠ 0 → e03V.1 k = true := by decide
              exact hc m hm3 hm0) a t
      have hU2_w13 : upperProf P at_ 2 w13SubB = t := by
        dsimp only [at_]; rw [upperProf_eq_of_lt_eq P _ 2 w13SubB e03V (by decide) (by decide), update_self]
      have hU2_w23 : upperProf P at_ 2 w23SubB = a e01V := by
        dsimp only [at_]; rw [upperProf_eq_of_lt_eq P _ 2 w23SubB e01V (by decide) (by decide),
          Function.update_of_ne (by decide : e01V ≠ e03V)]
      have hU3_w23 : upperProf P at_ 3 w23SubB = a e01V := by
        dsimp only [at_]; rw [upperProf_eq_of_lt_eq P _ 3 w23SubB e01V (by decide) (by decide),
          Function.update_of_ne (by decide : e01V ≠ e03V)]
      have hcr := cross_upperProf hz.cand at_ 2 3 hat_A
      have hBU2_v : eval (upperProf P at_ 2) (topBSub P) = pBU2.eval t / (pAL0.eval t * pAL3.eval t) := by
        rw [hz.B_eq, hz.B1_eq, hB111_eq, show B' = f01 P + X w13SubB * f11 P by
          have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.B111_deg (w3Sub 2) w13SubB)
          change B' = X w13SubB * f11 P + f01 P at hd; linear_combination hd]
        simp only [map_add, map_mul, eval_X,
          ← show upSlot 2 0 = w3Sub 0 by decide, ← show upSlot 2 1 = w3Sub 1 by decide, ← show upSlot 2 3 = w3Sub 2 by decide,
          upperProf_upSlot P at_ (by decide : (0 : Fin 5) ≠ 2), upperProf_upSlot P at_ (by decide : (1 : Fin 5) ≠ 2),
          upperProf_upSlot P at_ (by decide : (3 : Fin 5) ≠ 2), hZ0_t, hZ1_t, hZ3_t, hU2_w23, hU2_w13,
          hU2_ind (f01 P) ⟨hf01_dead.1, hf01_dead.2.1, hf01_dead.2.2.1, hf01_dead.2.2.2.2⟩,
          hU2_ind (f11 P) ⟨notMem_vars_pd_of_notMem _ _ _ hB'_dead.1, notMem_vars_pd_of_notMem _ _ _ hB'_dead.2.1,
            notMem_vars_pd_of_notMem _ _ _ hB'_dead.2.2.1, notMem_vars_pderiv_of_degreeOf_le_one (hB'_deg w13SubB)⟩,
          pBU2, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [f01_2, f11_2]; field_simp [ht0, ht3]
      have hAU3_v : eval (upperProf P at_ 3) (topASub P) = pAU3.eval t / pAL0.eval t := by
        rw [hz.A_eq, hz.A0_eq, hA011_eq]
        simp only [map_add, map_mul, eval_X,
          ← show upSlot 3 0 = w3Sub 0 by decide, ← show upSlot 3 1 = w3Sub 1 by decide, ← show upSlot 3 2 = w3Sub 2 by decide,
          upperProf_upSlot P at_ (by decide : (0 : Fin 5) ≠ 3), upperProf_upSlot P at_ (by decide : (1 : Fin 5) ≠ 3),
          upperProf_upSlot P at_ (by decide : (2 : Fin 5) ≠ 3), hZ0_t, hZ1_t, hZ2_t, hU3_w23,
          hU3_ind A' hA'_dead.1, hU3_ind (A1 P) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
          pAU3, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        dsimp only [Ap_3, A1_U3]; field_simp [ht0]; ring
      have hBU3_v : eval (upperProf P at_ 3) (topBSub P) = pBU3.eval t / pAL0.eval t := by
        rw [hz.B_eq, hz.B1_eq, hB111_eq]
        simp only [map_mul, eval_X,
          ← show upSlot 3 0 = w3Sub 0 by decide, ← show upSlot 3 1 = w3Sub 1 by decide, ← show upSlot 3 2 = w3Sub 2 by decide,
          upperProf_upSlot P at_ (by decide : (0 : Fin 5) ≠ 3), upperProf_upSlot P at_ (by decide : (1 : Fin 5) ≠ 3),
          upperProf_upSlot P at_ (by decide : (2 : Fin 5) ≠ 3), hZ0_t, hZ1_t, hZ2_t, hU3_w23,
          hU3_ind B' hB'_dead.1, pBU3, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
        dsimp only [Bp_3]; field_simp [ht0]
      have hU2_lin (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
          (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars) :
          eval (upperProf P at_ 2) Q = (pU2 Q).eval t := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd w13SubB)]
        simp only [pU2, map_add, map_mul, eval_X, hU2_w13,
          hU2_ind (evalZeroVar w13SubB Q) ⟨notMem_vars_ez_of_notMem _ _ _ hQ0, notMem_vars_ez_of_notMem _ _ _ hQ1,
            notMem_vars_ez_of_notMem _ _ _ hQ2, notMem_vars_evalZeroVar _ _⟩,
          hU2_ind (pderiv w13SubB Q) ⟨notMem_vars_pd_of_notMem _ _ _ hQ0, notMem_vars_pd_of_notMem _ _ _ hQ1,
            notMem_vars_pd_of_notMem _ _ _ hQ2, notMem_vars_pderiv_of_degreeOf_le_one (hQd w13SubB)⟩,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
      have hAU2_v : eval (upperProf P at_ 2) (topASub P) = pAU2.eval t / (pAL0.eval t * pAL3.eval t) := by
        rw [hz.A_eq, hz.A0_eq, hA011_eq, show A' = g01 P + X w13SubB * g11 P by
          have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.A011_deg (w3Sub 2) w13SubB)
          change A' = X w13SubB * g11 P + g01 P at hd; linear_combination hd,
          hz.A1_eq, hA110_eq, hA101_dec, hA101_0_eq, hA111_dec, hA111_0_dec]
        simp only [map_add, map_mul, eval_X,
          ← show upSlot 2 0 = w3Sub 0 by decide, ← show upSlot 2 1 = w3Sub 1 by decide, ← show upSlot 2 3 = w3Sub 2 by decide,
          upperProf_upSlot P at_ (by decide : (0 : Fin 5) ≠ 2), upperProf_upSlot P at_ (by decide : (1 : Fin 5) ≠ 2),
          upperProf_upSlot P at_ (by decide : (3 : Fin 5) ≠ 2), hZ0_t, hZ1_t, hZ3_t, hU2_w23, hU2_w13,
          hU2_ind (g01 P) ⟨hg01_dead.1, hg01_dead.2.1, hg01_dead.2.2.1, hg01_dead.2.2.2.2⟩,
          hU2_ind (g11 P) ⟨notMem_vars_pd_of_notMem _ _ _ hA'_dead.1, notMem_vars_pd_of_notMem _ _ _ hA'_dead.2.1,
            notMem_vars_pd_of_notMem _ _ _ hA'_dead.2.2.1, notMem_vars_pderiv_of_degreeOf_le_one (hA'_deg w13SubB)⟩,
          hU2_ind (pderiv w13SubB A101_0) ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A101_dead.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A101_dead.2.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
            notMem_vars_pderiv_of_degreeOf_le_one (deg_le_one_ez hz.A101_deg _ w13SubB)⟩,
          hU2_ind (a111_0 P) ⟨ha111_dead.1, ha111_dead.2.1, ha111_dead.2.2.1, ha111_dead.2.2.2.2⟩,
          hU2_ind (pderiv w13SubB A111_0) ⟨notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1),
            notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _),
            notMem_vars_pderiv_of_degreeOf_le_one (deg_le_one_ez hz.A111_deg _ w13SubB)⟩,
          hU2_lin A110' (deg_le_one_pd hz.A110_deg _) hA110'_dead.1 hA110'_dead.2.1 hA110'_dead.2.2.1,
          hU2_lin A101_1 (deg_le_one_pd hz.A101_deg _) (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1)
            (notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1) (notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2))),
          hU2_lin A111_1 (deg_le_one_pd hz.A111_deg _) (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1)
            (notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1) (notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2))),
          pAU2, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
          Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [g01_2, g11_2, a101_10_2, a111_0_2, a111_10_2]; field_simp [ht0, ht3]; ring
      rw [hBU2_v, hAU3_v, hBU3_v, hAU2_v] at hcr
      have h1 : P_t.eval t / (pAL0.eval t ^ 2 * pAL3.eval t) = 0 := by
        simp only [P_t, Polynomial.eval_sub, Polynomial.eval_mul]; field_simp [ht0, ht3] at hcr ⊢; linear_combination hcr
      exact (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero (pow_ne_zero 2 ht0) ht3)
    have hc2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hP0
    simp [P_t, pBU2, pAU3, pBU3, pAU2, pAL0, pBL0, pAL3, pBL3, pU2,
      Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_neg, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ] at hc2
    dsimp only [z1, z2, A0p, B0p, A101_00, A111_00, A3p, B3p, f01_2, g01_2, a111_0_2, Ap_3, Bp_3] at hc2
    linear_combination hc2
  -- Cancel the prefactor from `he03_sq` and lift to a cleared polynomial identity in `a`!
  let Xcl : MvPolynomial (InitialVertex 4) K :=
    clearedUpperEval4 P 3 A' * clearedUpperEval4 P 2 (f01 P) -
    clearedUpperEval4 P 3 B' * clearedUpperEval4 P 2 (g01 P)
  have hXcl_ne : Xcl ≠ 0 := by
    intro h0
    apply hnot_fg23
    have hmul : clearedUpperEval4 P 3 A' *
        (clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g01 P) -
          clearedUpperEval4 P 3 (f01 P) * clearedUpperEval4 P 2 (g01 P)) = 0 := by
      refine eq_zero_of_mul_eq_zero_right (hA_ne 4) (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b (lowerA4 (polyFn P) 4) = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        have hX0 := congrArg (MvPolynomial.eval b) h0
        have hr3 := congrArg (MvPolynomial.eval (upperProf P b 3)) hBA_rel
        simp only [Xcl, map_zero, map_sub, map_mul,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hA'_deg hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1 b hb,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 b hb,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hb,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hb,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hb,
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hb] at hX0 ⊢
        simp only [map_mul] at hr3
        linear_combination eval b (lowerA4 (polyFn P) 4) * eval (upperProf P b 3) (g01 P) * hX0 +
          eval b (lowerA4 (polyFn P) 4) ^ 3 * eval (upperProf P b 2) (g01 P) * hr3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
      (clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hA'_deg hA'_ne hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1))
  have hmain_cl :
      rename (lowerInitSub 0) A101_0 * rename (lowerInitSub 3) B' * Xcl +
      X w0V * (rename (lowerInitSub 0) A111_0 * rename (lowerInitSub 3) B' * Xcl -
        rename (lowerInitSub 3) A' * rename (lowerInitSub 0) B' * clearedUpperEval4 P 3 B' *
          clearedUpperEval4 P 2 (a111_0 P)) = 0 := by
    let G := (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 1 * lowerB4 (polyFn P) 2 *
      rename (lowerInitSub 0) B' * X e01V * X e02V * X e13V * X e23V * X w0V * X w23_3V
    have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (hB_ne 1)) (hB_ne 2))
      (rename_lowerInitSub_ne_zero 0 hB'_ne)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
      (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)
    refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b G = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [G, map_mul, map_prod, eval_rename, eval_X, mul_ne_zero_iff] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hprod, hbB1⟩, hbB2⟩, hbL0B⟩, hbe01⟩, hbe02⟩, hbe13⟩, hbe23⟩, hbw0⟩, hbw23⟩ := hb
      have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp hprod) m (Finset.mem_univ m)
      have hZ1 : lowerZ P id b 1 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hbB1) (hbA 1)
      have hZ2 : lowerZ P id b 2 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hbB2) (hbA 2)
      have h0 := he03_sq b hbA
      have hpre_ne : eval (b ∘ lowerInitSub 0) B' * (lowerZ P id b 1)^2 * lowerZ P id b 2 * (b e01V)^4 *
          (b e02V)^2 * b e13V * b e23V * b w0V * b w23_3V ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          hbL0B (pow_ne_zero 2 hZ1)) hZ2) (pow_ne_zero 4 hbe01)) (pow_ne_zero 2 hbe02)) hbe13) hbe23) hbw0) hbw23
      have h1 := (mul_eq_zero.mp h0).resolve_left hpre_ne
      simp only [Xcl, map_add, map_sub, map_mul, eval_rename, eval_X,
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hA'_deg hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) ha111_deg ha111_dead.1 ha111_dead.2.1 ha111_dead.2.2.1 b (hbA 4)]
      linear_combination eval b (lowerA4 (polyFn P) 4) ^ 2 * h1
  -- Set `w0V = 0` (either directly if `evalZeroVar w0V Xcl ≠ 0`, or after factoring `X w0V` from `Xcl` if `evalZeroVar w0V Xcl = 0`)!
  have hA101_0_dead_w23 : w23SubB ∉ A101_0.vars := notMem_vars_ez_of_notMem _ _ _ hz.A101_dead.2.2
  have hw0_L0A101 : evalZeroVar w0V (rename (lowerInitSub 0) A101_0) = rename (lowerInitSub 0) A101_0 :=
    evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 0 w23SubB = w0V) hA101_0_dead_w23
  have hw0_L3B : evalZeroVar w0V (rename (lowerInitSub 3) B') = rename (lowerInitSub 3) B' :=
    evalZeroVar_rename_lower_of_bit_true (by decide : w0V.1 3 = true) B'
  have hA101_y2 : A101_0 = 0 := by
    by_cases hXw0 : evalZeroVar w0V Xcl ≠ 0
    · have h0 := congrArg (evalZeroVar w0V) hmain_cl
      simp only [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero, hw0_L0A101, hw0_L3B] at h0
      have h1 := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hXw0)).resolve_right (rename_lowerInitSub_ne_zero 3 hB'_ne)
      by_contra hne; exact rename_lowerInitSub_ne_zero 0 hne h1
    · push Not at hXw0
      -- Show `u_3 ∣ A'` and `u_3 ∣ B'`!
      have hu3_AB : evalZeroVar u3SubB A' = 0 ∧ evalZeroVar u3SubB B' = 0 := by
        have hXcl_w0_ev (a : InitialData 4 K) (haA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0) :
            eval (upperProf P a 3) (evalZeroVar u3SubB A') * eval (upperProf P a 2) (f01 P) =
              eval (upperProf P a 3) (evalZeroVar u3SubB B') * eval (upperProf P a 2) (g01 P) := by
          have h0 := congrArg (MvPolynomial.eval a) hXw0
          rw [map_zero, eval_evalZeroVar] at h0
          let a0 : InitialData 4 K := update a w0V 0
          change eval a0 Xcl = 0 at h0
          have ha0_A4 : eval a0 (lowerA4 (polyFn P) 4) = eval a (lowerA4 (polyFn P) 4) := by
            dsimp only [a0]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename,
              comp_update_lower_of_bit_true 4 (by decide : w0V.1 4 = true)]
          have ha0_A4_ne : eval a0 (lowerA4 (polyFn P) 4) ≠ 0 := by rw [ha0_A4]; exact haA4
          simp only [Xcl, map_sub, map_mul,
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hA'_deg hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1 a0 ha0_A4_ne,
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 a0 ha0_A4_ne,
            eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a0 ha0_A4_ne,
            eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a0 ha0_A4_ne] at h0
          have hU2_eq (Q : MvPolynomial NonTop4 K) (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars) :
              eval (upperProf P a0 2) Q = eval (upperProf P a 2) Q :=
            eval_upperProf_update_indep4 hMA (by decide) (by decide : w0V.1 4 = true) hQ0 hQ1 hQ2
              (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w0V.1 2 = false) u hw) a 0
          have hU3_ez (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
              (hQ0 : w3Sub 0 ∉ Q.vars) (hQ1 : w3Sub 1 ∉ Q.vars) (hQ2 : w3Sub 2 ∉ Q.vars) :
              eval (upperProf P a0 3) Q = eval (upperProf P a 3) (evalZeroVar u3SubB Q) := by
            conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd u3SubB)]
            rw [map_add, map_mul, eval_X, upperProf_eq_of_lt_eq P a0 3 u3SubB w0V (by decide) (by decide)]
            dsimp only [a0]; rw [update_self, zero_mul, zero_add]
            exact eval_upperProf_update_indep4 hMA (by decide) (by decide : w0V.1 4 = true)
              (notMem_vars_ez_of_notMem _ _ _ hQ0) (notMem_vars_ez_of_notMem _ _ _ hQ1) (notMem_vars_ez_of_notMem _ _ _ hQ2)
              (upper_dir_ne_of_notMem (v := u3SubB) (hv_lt := by decide) (by decide) (notMem_vars_evalZeroVar _ _)) a 0
          rw [hU2_eq (f01 P) hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1,
            hU2_eq (g01 P) hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1,
            hU3_ez A' hA'_deg hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1,
            hU3_ez B' hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1] at h0
          have hfac : eval a0 (lowerA4 (polyFn P) 4) ^ 2 *
              (eval (upperProf P a 3) (evalZeroVar u3SubB A') * eval (upperProf P a 2) (f01 P) -
                eval (upperProf P a 3) (evalZeroVar u3SubB B') * eval (upperProf P a 2) (g01 P)) = 0 := by linear_combination h0
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ha0_A4_ne))
        by_cases hBu3 : evalZeroVar u3SubB B' = 0
        · refine ⟨?_, hBu3⟩
          refine eq_zero_of_eval_upperProf_zero hz.cand 3 (evalZeroVar u3SubB A')
            (clearedUpperEval4 P 2 (f01 P))
            (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01 hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1)
            fun a haG haA ↦ ?_
          rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a (haA 4)] at haG
          have h0 := hXcl_w0_ev a (haA 4)
          rw [hBu3, map_zero, zero_mul] at h0
          exact (mul_eq_zero.mp h0).resolve_right (right_ne_zero_of_mul haG)
        · exfalso
          have hAu3 : evalZeroVar u3SubB A' ≠ 0 := fun hA0 ↦ hBu3 <| by
            refine eq_zero_of_eval_upperProf_zero hz.cand 3 (evalZeroVar u3SubB B')
              (clearedUpperEval4 P 2 (g01 P))
              (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01 hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1)
              fun a haG haA ↦ ?_
            rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a (haA 4)] at haG
            have h0 := hXcl_w0_ev a (haA 4)
            rw [hA0, map_zero, zero_mul] at h0
            exact (mul_eq_zero.mp h0.symm).resolve_right (right_ne_zero_of_mul haG)
          -- Sweep `Z_4 = U_2.y_3 = U_3.y_3` via `v_b := lowerInitSub 4 bSubB` (`bit 2 = bit 3 = false`!), then vary `w23_3V = U_2.u_3` → `W_{u_3}(f01, g01) = 0`!
          let v_b : InitialVertex 4 := lowerInitSub 4 bSubB
          have hv_b_W : rename (lowerInitSub 4) (wronskianSub P bSubB) ≠ 0 :=
            rename_lowerInitSub_ne_zero 4 (wronskianSub_ne_zero hz.cand.irreducible hz.cand.fullSupport hMA bSubB)
          have hX_z (a : InitialData 4 K) (haW : eval (a ∘ lowerInitSub 4) (wronskianSub P bSubB) ≠ 0) (z : K) :
              eval (update (upperProf P a 3) (w3Sub 3) z) (evalZeroVar u3SubB A') *
                eval (update (upperProf P a 2) (w3Sub 3) z) (f01 P) =
              eval (update (upperProf P a 3) (w3Sub 3) z) (evalZeroVar u3SubB B') *
                eval (update (upperProf P a 2) (w3Sub 3) z) (g01 P) := by
            set A3_0 := eval (upperProf P a 3) (evalZeroVar (w3Sub 3) (evalZeroVar u3SubB A'))
            set A3_1 := eval (upperProf P a 3) (pderiv (w3Sub 3) (evalZeroVar u3SubB A'))
            set B3_0 := eval (upperProf P a 3) (evalZeroVar (w3Sub 3) (evalZeroVar u3SubB B'))
            set B3_1 := eval (upperProf P a 3) (pderiv (w3Sub 3) (evalZeroVar u3SubB B'))
            set f2_0 := eval (upperProf P a 2) (evalZeroVar (w3Sub 3) (f01 P))
            set f2_1 := eval (upperProf P a 2) (pderiv (w3Sub 3) (f01 P))
            set g2_0 := eval (upperProf P a 2) (evalZeroVar (w3Sub 3) (g01 P))
            set g2_1 := eval (upperProf P a 2) (pderiv (w3Sub 3) (g01 P))
            let Qz : Polynomial K :=
              (Polynomial.C A3_0 + Polynomial.C A3_1 * Polynomial.X) * (Polynomial.C f2_0 + Polynomial.C f2_1 * Polynomial.X) -
              (Polynomial.C B3_0 + Polynomial.C B3_1 * Polynomial.X) * (Polynomial.C g2_0 + Polynomial.C g2_1 * Polynomial.X)
            have hdir_ind (r : Fin 5) (hr : r = 2 ∨ r = 3) (Q : MvPolynomial NonTop4 K)
                (hQy : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w3Sub 3 ∉ Q.vars) (t : K) :
                eval (upperProf P (update a v_b t) r) Q = eval (upperProf P a r) Q :=
              eval_upperProf_update_indep hMA r v_b Q
                (fun u _ hw ↦ upper_dir_ne_of_bit_false (by rcases hr with rfl | rfl <;> decide) u hw)
                (fun m _ hmem ↦ by
                  exfalso; rcases upSlot_mem_w3Sub r m with h0 | h1 | h2 | h3
                  · exact hQy.1 (h0 ▸ hmem)
                  · exact hQy.2.1 (h1 ▸ hmem)
                  · exact hQy.2.2.1 (h2 ▸ hmem)
                  · exact hQy.2.2.2 (h3 ▸ hmem)) a t
            set a0 := eval (a ∘ lowerInitSub 4) (evalZeroVar bSubB (topASub P))
            set a1 := eval (a ∘ lowerInitSub 4) (pderiv bSubB (topASub P))
            set b0 := eval (a ∘ lowerInitSub 4) (evalZeroVar bSubB (topBSub P))
            set b1 := eval (a ∘ lowerInitSub 4) (pderiv bSubB (topBSub P))
            have hdet : b1 * a0 - b0 * a1 ≠ 0 := by
              have hW_eq : eval (a ∘ lowerInitSub 4) (wronskianSub P bSubB) = -(b1 * a0 - b0 * a1) := by
                have h1 : wronskianSub P bSubB = -pairWronskian (topBSub P) (topASub P) bSubB := by
                  unfold wronskianSub pairWronskian; ring
                rw [h1, map_neg, pairWronskian_eq_pderiv_evalZeroVar (degreeOf_topBSub_le_one hMA bSubB) (degreeOf_topASub_le_one hMA bSubB)]
                simp only [map_sub, map_mul]; dsimp only [a0, a1, b0, b1]
              exact neg_ne_zero.mp (hW_eq ▸ haW)
            have hQz : Qz = 0 := poly_eq_zero_of_eval_mobius_eq_zero Qz hdet fun t hda ↦ by
              let at_ : InitialData 4 K := update a v_b t
              have hat_A4_val : eval at_ (lowerA4 (polyFn P) 4) = a0 + a1 * t := by
                dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 4 v_b bSubB rfl a t,
                  eval_update_linear (degreeOf_topASub_le_one hMA bSubB)]; dsimp only [a0, a1]; ring
              have hat_B4_val : eval at_ (lowerB4 (polyFn P) 4) = b0 + b1 * t := by
                dsimp only [at_]; rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq 4 v_b bSubB rfl a t,
                  eval_update_linear (degreeOf_topBSub_le_one hMA bSubB)]; dsimp only [b0, b1]; ring
              have hat_A4 : eval at_ (lowerA4 (polyFn P) 4) ≠ 0 := by rw [hat_A4_val]; exact hda
              have hZ4_t (r : Fin 5) (hr : r = 2 ∨ r = 3) : upperProf P at_ r (w3Sub 3) = -(b0 + b1 * t) / (a0 + a1 * t) := by
                have hup : upSlot r 4 = w3Sub 3 := by rcases hr with rfl | rfl <;> decide
                have hr4 : (4 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
                rw [← hup, upperProf_upSlot P at_ hr4]; unfold lowerZ; simp [hat_A4_val, hat_B4_val]
              have hev_t (r : Fin 5) (hr : r = 2 ∨ r = 3) (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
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
              have h0 := hXcl_w0_ev at_ hat_A4
              rw [hev_t 3 (Or.inr rfl) (evalZeroVar u3SubB A') (deg_le_one_ez hA'_deg _)
                  ⟨notMem_vars_ez_of_notMem _ _ _ hA'_dead.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1⟩,
                hev_t 3 (Or.inr rfl) (evalZeroVar u3SubB B') (deg_le_one_ez hB'_deg _)
                  ⟨notMem_vars_ez_of_notMem _ _ _ hB'_dead.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.1⟩,
                hev_t 2 (Or.inl rfl) (f01 P) hf01_deg ⟨hf01_dead.1, hf01_dead.2.1, hf01_dead.2.2.1⟩,
                hev_t 2 (Or.inl rfl) (g01 P) hg01_deg ⟨hg01_dead.1, hg01_dead.2.1, hg01_dead.2.2.1⟩] at h0
              simp only [Qz, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
              dsimp only [A3_0, A3_1, B3_0, B3_1, f2_0, f2_1, g2_0, g2_1]; linear_combination h0
            have h0 := congrArg (fun p : Polynomial K ↦ p.eval z) hQz
            simp only [Qz, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
              Polynomial.eval_C, Polynomial.eval_X] at h0
            have hev_z (r : Fin 5) (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
                eval (update (upperProf P a r) (w3Sub 3) z) Q =
                  eval (upperProf P a r) (evalZeroVar (w3Sub 3) Q) + z * eval (upperProf P a r) (pderiv (w3Sub 3) Q) := by
              rw [eval_update_linear (hQd (w3Sub 3))]
            rw [hev_z 3 (evalZeroVar u3SubB A') (deg_le_one_ez hA'_deg _),
              hev_z 3 (evalZeroVar u3SubB B') (deg_le_one_ez hB'_deg _),
              hev_z 2 (f01 P) hf01_deg, hev_z 2 (g01 P) hg01_deg]
            dsimp only [A3_0, A3_1, B3_0, B3_1, f2_0, f2_1, g2_0, g2_1] at h0
            exact sub_eq_zero.mp (by linear_combination h0)
          -- Vary `w23_3V = U_2.u_3` (bit 3 = `false`, absent from `U_3` direct!) with `z = upperProf P a 2 (w3Sub 3)` frozen → `W_{u_3}(f01, g01) = 0`!
          have hWu3_fg : pairWronskian (f01 P) (g01 P) u3SubB = 0 := by
            let H := rename (lowerInitSub 4) (wronskianSub P bSubB) * clearedUpperEval4 P 3 (evalZeroVar u3SubB A')
            have hH : H ≠ 0 := mul_ne_zero hv_b_W (clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4)
              (deg_le_one_ez hA'_deg _) hAu3 (notMem_vars_ez_of_notMem _ _ _ hA'_dead.1)
              (notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1) (notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1))
            refine eq_zero_of_eval_upperProf_zero hz.cand 2 (pairWronskian (f01 P) (g01 P) u3SubB) H hH fun a haH haA ↦ ?_
            simp only [H, map_mul, eval_rename, mul_ne_zero_iff] at haH
            obtain ⟨hWa, hcl3⟩ := haH
            rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez hA'_deg _)
              (notMem_vars_ez_of_notMem _ _ _ hA'_dead.1) (notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1)
              (notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1) a (haA 4)] at hcl3
            have hA3_ne : eval (upperProf P a 3) (evalZeroVar u3SubB A') ≠ 0 := right_ne_zero_of_mul hcl3
            -- Pick `t₂ ≠ a w23_3V` (note `w23_3V.1 4 = true` so `L_4` is COMPLETELY UNTOUCHED by `update a w23_3V t₂`!!):
            obtain ⟨t₂, ht₂⟩ : ∃ t₂ : K, t₂ ≠ a w23_3V := by
              by_contra hall; push Not at hall
              exact Polynomial.X_sub_C_ne_zero (a w23_3V) (Polynomial.funext fun x ↦ by simp [hall x])
            have hW_t2 : eval (update a w23_3V t₂ ∘ lowerInitSub 4) (wronskianSub P bSubB) ≠ 0 := by
              rwa [comp_update_lower_of_bit_true 4 (by decide : w23_3V.1 4 = true)]
            set z0 : K := upperProf P a 2 (w3Sub 3)
            have hz0_eq : upperProf P a 3 (w3Sub 3) = z0 := by
              dsimp only [z0]
              conv_lhs => rw [← show upSlot 3 4 = w3Sub 3 by decide, upperProf_upSlot P a (by decide)]
              conv_rhs => rw [← show upSlot 2 4 = w3Sub 3 by decide, upperProf_upSlot P a (by decide)]
            have h1 := hX_z a hWa z0
            rw [show update (upperProf P a 2) (w3Sub 3) z0 = upperProf P a 2 from update_eq_self _ _,
              show update (upperProf P a 3) (w3Sub 3) z0 = upperProf P a 3 from by rw [← hz0_eq]; exact update_eq_self _ _] at h1
            have h2 := hX_z (update a w23_3V t₂) hW_t2 z0
            have hU3_eq (Q : MvPolynomial NonTop4 K) (hQ012 : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars) :
                eval (update (upperProf P (update a w23_3V t₂) 3) (w3Sub 3) z0) Q = eval (upperProf P a 3) Q := by
              refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
              by_cases hu3 : u = w3Sub 3
              · subst hu3; rw [update_self, hz0_eq]
              · rw [Function.update_of_ne hu3]
                have hu_lt : Cube.weight (Fin.insertNth 3 true u.1) < 4 := by
                  have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                      Cube.weight (Fin.insertNth 3 true x.1) < 4 := by decide
                  exact hc u (fun h ↦ hQ012.1 (h ▸ hu)) (fun h ↦ hQ012.2.1 (h ▸ hu)) (fun h ↦ hQ012.2.2 (h ▸ hu)) hu3
                rw [upperProf_of_lt P _ 3 u hu_lt, upperProf_of_lt P _ 3 u hu_lt]
                exact Function.update_of_ne (upper_dir_ne_of_bit_false (by decide : w23_3V.1 3 = false) u hu_lt) t₂ a
            have hU2_eq (Q : MvPolynomial NonTop4 K) (hQ012 : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars) :
                eval (update (upperProf P (update a w23_3V t₂) 2) (w3Sub 3) z0) Q = eval (update (upperProf P a 2) u3SubB t₂) Q := by
              refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
              by_cases hu3 : u = w3Sub 3
              · subst hu3; rw [update_self, Function.update_of_ne (by decide : w3Sub 3 ≠ u3SubB)]
              · rw [Function.update_of_ne hu3]
                have hu_lt : Cube.weight (Fin.insertNth 2 true u.1) < 4 := by
                  have hc : ∀ x : NonTop4, x ≠ w3Sub 0 → x ≠ w3Sub 1 → x ≠ w3Sub 2 → x ≠ w3Sub 3 →
                      Cube.weight (Fin.insertNth 2 true x.1) < 4 := by decide
                  exact hc u (fun h ↦ hQ012.1 (h ▸ hu)) (fun h ↦ hQ012.2.1 (h ▸ hu)) (fun h ↦ hQ012.2.2 (h ▸ hu)) hu3
                rw [upperProf_of_lt P _ 2 u hu_lt]
                by_cases huv : u = u3SubB
                · subst huv; rw [update_self, show (⟨Fin.insertNth 2 true u3SubB.1, hu_lt⟩ : InitialVertex 4) = w23_3V by
                    exact Subtype.ext (by dsimp only; decide), update_self]
                · rw [Function.update_of_ne huv, upperProf_of_lt P a 2 u hu_lt]
                  refine Function.update_of_ne (fun heq ↦ huv ?_) t₂ a
                  have h' : (⟨Fin.insertNth 2 true u.1, hu_lt⟩ : InitialVertex 4) = ⟨Fin.insertNth 2 true u3SubB.1, by decide⟩ :=
                    heq.trans (Subtype.ext (by dsimp only; decide))
                  exact Subtype.ext (insertNth_bool_injective 2 true (congrArg Subtype.val h'))
            rw [hU3_eq _ ⟨notMem_vars_ez_of_notMem _ _ _ hA'_dead.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1,
                notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1⟩,
              hU3_eq _ ⟨notMem_vars_ez_of_notMem _ _ _ hB'_dead.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.1,
                notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.1⟩,
              hU2_eq (f01 P) ⟨hf01_dead.1, hf01_dead.2.1, hf01_dead.2.2.1⟩,
              hU2_eq (g01 P) ⟨hg01_dead.1, hg01_dead.2.1, hg01_dead.2.2.1⟩] at h2
            have hself : update (upperProf P a 2) u3SubB (a w23_3V) = upperProf P a 2 := by
              rw [← upperProf_eq_of_lt_eq P a 2 u3SubB w23_3V (by decide) (by decide), update_eq_self]
            have hcross : eval (update (upperProf P a 2) u3SubB (a w23_3V)) (f01 P) * eval (update (upperProf P a 2) u3SubB t₂) (g01 P) =
                eval (update (upperProf P a 2) u3SubB t₂) (f01 P) * eval (update (upperProf P a 2) u3SubB (a w23_3V)) (g01 P) := by
              rw [hself]
              have hfac : eval (upperProf P a 3) (evalZeroVar u3SubB A') *
                  (eval (upperProf P a 2) (f01 P) * eval (update (upperProf P a 2) u3SubB t₂) (g01 P) -
                    eval (update (upperProf P a 2) u3SubB t₂) (f01 P) * eval (upperProf P a 2) (g01 P)) = 0 := by
                linear_combination eval (update (upperProf P a 2) u3SubB t₂) (g01 P) * h1 - eval (upperProf P a 2) (g01 P) * h2
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hA3_ne)
            exact eval_pairWronskian_eq_zero_of_two_points (hf01_deg u3SubB) (hg01_deg u3SubB) (upperProf P a 2) ht₂.symm hcross
          -- From `W_{u_3}(f01, g01) = 0` and `B' * g01 = A' * f01`, deduce `A' * B'|_{u_3=0} = A'|_{u_3=0} * B'`, contradicting `Xcl ≠ 0`!
          have hAB_u3 : A' * evalZeroVar u3SubB B' = evalZeroVar u3SubB A' * B' := by
            have hrel_u3 : evalZeroVar u3SubB B' * g01 P = evalZeroVar u3SubB A' * f01 P := by
              by_cases hg0 : evalZeroVar u3SubB (g01 P) = 0
              · have hf0 := evalZeroVar_eq_zero_of_pairWronskian_zero_right (hf01_deg u3SubB) (hg01_deg u3SubB) hg01 hg0 hWu3_fg
                have hg_eq := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg01_deg u3SubB) hg0
                have hf_eq := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf01_deg u3SubB) hf0
                have h1 := hBA_rel; rw [hg_eq, hf_eq] at h1
                have hfac : X u3SubB * (B' * pderiv u3SubB (g01 P) - A' * pderiv u3SubB (f01 P)) = 0 := by linear_combination h1
                have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (MvPolynomial.X_ne_zero u3SubB))
                have h3 := congrArg (evalZeroVar u3SubB) h2
                simp only [map_mul, evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hg01_deg u3SubB)),
                  evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hf01_deg u3SubB))] at h3
                rw [hg_eq, hf_eq]; linear_combination X u3SubB * h3
              · have hfg_ez : f01 P * evalZeroVar u3SubB (g01 P) = g01 P * evalZeroVar u3SubB (f01 P) := by
                  have hW := hWu3_fg
                  rw [pairWronskian_eq_pderiv_evalZeroVar (hf01_deg u3SubB) (hg01_deg u3SubB)] at hW
                  have hfd := eq_X_mul_pderiv_add_evalZeroVar (hf01_deg u3SubB)
                  have hgd := eq_X_mul_pderiv_add_evalZeroVar (hg01_deg u3SubB)
                  linear_combination evalZeroVar u3SubB (g01 P) * hfd - evalZeroVar u3SubB (f01 P) * hgd + X u3SubB * hW
                have hBA_ez := congrArg (evalZeroVar u3SubB) hBA_rel
                simp only [map_mul] at hBA_ez
                have hfac : evalZeroVar u3SubB (g01 P) * (evalZeroVar u3SubB B' * g01 P - evalZeroVar u3SubB A' * f01 P) = 0 := by
                  linear_combination g01 P * hBA_ez - evalZeroVar u3SubB A' * hfg_ez
                exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hg0)
            have hfac : g01 P * (A' * evalZeroVar u3SubB B' - evalZeroVar u3SubB A' * B') = 0 := by
              linear_combination A' * hrel_u3 - evalZeroVar u3SubB A' * hBA_rel
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hg01)
          apply hXcl_ne
          have hmul : clearedUpperEval4 P 3 (evalZeroVar u3SubB A') * Xcl = 0 := by
            refine eq_zero_of_mul_eq_zero_right (hA_ne 4) (funext_zero_of_eval_zero fun b ↦ ?_)
            by_cases hb : eval b (lowerA4 (polyFn P) 4) = 0
            · rw [map_mul, hb, mul_zero]
            · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
              have h0 := hXcl_w0_ev b hb
              have hr := congrArg (MvPolynomial.eval (upperProf P b 3)) hAB_u3
              simp only [Xcl, map_mul, map_sub,
                eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (deg_le_one_ez hA'_deg _)
                  (notMem_vars_ez_of_notMem _ _ _ hA'_dead.1) (notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1)
                  (notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1) b hb,
                eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hA'_deg hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1 b hb,
                eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 b hb,
                eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hb,
                eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hb] at hr ⊢
              linear_combination eval b (lowerA4 (polyFn P) 4) ^ 3 * (eval (upperProf P b 3) A' * h0 + eval (upperProf P b 2) (g01 P) * hr)
          exact (mul_eq_zero.mp hmul).resolve_left (clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4)
            (deg_le_one_ez hA'_deg _) hAu3 (notMem_vars_ez_of_notMem _ _ _ hA'_dead.1)
            (notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1) (notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1))
      -- Now `u_3 ∣ A'` and `u_3 ∣ B'` → write `A' = X u3SubB * A'_u`, `B' = X u3SubB * B'_u`, factor `X w0V` out of `Xcl`, cancel `X w0V`, set `w0V = 0`!
      set A'_u := pderiv u3SubB A'
      set B'_u := pderiv u3SubB B'
      have hA'_u_eq : A' = X u3SubB * A'_u := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hA'_deg u3SubB) hu3_AB.1
      have hB'_u_eq : B' = X u3SubB * B'_u := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hB'_deg u3SubB) hu3_AB.2
      let Xu : MvPolynomial (InitialVertex 4) K :=
        clearedUpperEval4 P 3 A'_u * clearedUpperEval4 P 2 (f01 P) -
        clearedUpperEval4 P 3 B'_u * clearedUpperEval4 P 2 (g01 P)
      have hXcl_fac : Xcl = X w0V * Xu := by
        apply sub_eq_zero.mp
        refine eq_zero_of_mul_eq_zero_right (hA_ne 4) (funext_zero_of_eval_zero fun b ↦ ?_)
        by_cases hb : eval b (lowerA4 (polyFn P) 4) = 0
        · rw [map_mul, hb, mul_zero]
        · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
          simp only [Xcl, Xu, map_sub, map_mul, eval_X,
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hA'_deg hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1 b hb,
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 b hb,
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (show ∀ v, A'_u.degreeOf v ≤ 1 from deg_le_one_pd hA'_deg _)
              (notMem_vars_pd_of_notMem _ _ _ hA'_dead.1) (notMem_vars_pd_of_notMem _ _ _ hA'_dead.2.1)
              (notMem_vars_pd_of_notMem _ _ _ hA'_dead.2.2.1) b hb,
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (show ∀ v, B'_u.degreeOf v ≤ 1 from deg_le_one_pd hB'_deg _)
              (notMem_vars_pd_of_notMem _ _ _ hB'_dead.1) (notMem_vars_pd_of_notMem _ _ _ hB'_dead.2.1)
              (notMem_vars_pd_of_notMem _ _ _ hB'_dead.2.2.1) b hb,
            eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b hb,
            eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b hb]
          rw [hA'_u_eq, hB'_u_eq]
          simp only [map_mul, eval_X, upperProf_eq_of_lt_eq P b 3 u3SubB w0V (by decide) (by decide)]; ring
      have hXu_ne : Xu ≠ 0 := fun h0 ↦ hXcl_ne (by rw [hXcl_fac, h0, mul_zero])
      have hw0_Xu : evalZeroVar w0V Xu = Xu := by
        simp only [Xu, map_sub, map_mul,
          evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (3 : Fin 5) ≠ 4) (by decide : w0V.1 4 = true)
            (show ∀ v, A'_u.degreeOf v ≤ 1 from deg_le_one_pd hA'_deg _) (notMem_vars_pd_of_notMem _ _ _ hA'_dead.1)
            (notMem_vars_pd_of_notMem _ _ _ hA'_dead.2.1) (notMem_vars_pd_of_notMem _ _ _ hA'_dead.2.2.1)
            (upper_dir_ne_of_notMem (v := u3SubB) (hv_lt := by decide) (by decide) (notMem_vars_pderiv_of_degreeOf_le_one (hA'_deg u3SubB))) hMA,
          evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (3 : Fin 5) ≠ 4) (by decide : w0V.1 4 = true)
            (show ∀ v, B'_u.degreeOf v ≤ 1 from deg_le_one_pd hB'_deg _) (notMem_vars_pd_of_notMem _ _ _ hB'_dead.1)
            (notMem_vars_pd_of_notMem _ _ _ hB'_dead.2.1) (notMem_vars_pd_of_notMem _ _ _ hB'_dead.2.2.1)
            (upper_dir_ne_of_notMem (v := u3SubB) (hv_lt := by decide) (by decide) (notMem_vars_pderiv_of_degreeOf_le_one (hB'_deg u3SubB))) hMA,
          evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (2 : Fin 5) ≠ 4) (by decide : w0V.1 4 = true)
            hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w0V.1 2 = false) u hw) hMA,
          evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (2 : Fin 5) ≠ 4) (by decide : w0V.1 4 = true)
            hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1
            (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w0V.1 2 = false) u hw) hMA]
      have hcl3B_fac : clearedUpperEval4 P 3 B' = X w0V * clearedUpperEval4 P 3 B'_u := by
        apply sub_eq_zero.mp
        refine eq_zero_of_mul_eq_zero_right (hA_ne 4) (funext_zero_of_eval_zero fun b ↦ ?_)
        by_cases hb : eval b (lowerA4 (polyFn P) 4) = 0
        · rw [map_mul, hb, mul_zero]
        · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
          simp only [map_sub, map_mul, eval_X,
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 b hb,
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) (show ∀ v, B'_u.degreeOf v ≤ 1 from deg_le_one_pd hB'_deg _)
              (notMem_vars_pd_of_notMem _ _ _ hB'_dead.1) (notMem_vars_pd_of_notMem _ _ _ hB'_dead.2.1)
              (notMem_vars_pd_of_notMem _ _ _ hB'_dead.2.2.1) b hb]
          rw [hB'_u_eq, map_mul, eval_X, upperProf_eq_of_lt_eq P b 3 u3SubB w0V (by decide) (by decide)]; ring
      rw [hXcl_fac, hcl3B_fac] at hmain_cl
      have hfac : X w0V * (rename (lowerInitSub 0) A101_0 * rename (lowerInitSub 3) B' * Xu +
          X w0V * (rename (lowerInitSub 0) A111_0 * rename (lowerInitSub 3) B' * Xu -
            rename (lowerInitSub 3) A' * rename (lowerInitSub 0) B' * clearedUpperEval4 P 3 B'_u *
              clearedUpperEval4 P 2 (a111_0 P))) = 0 := by linear_combination hmain_cl
      have h1 := (mul_eq_zero.mp hfac).resolve_left (MvPolynomial.X_ne_zero w0V)
      have h2 := congrArg (evalZeroVar w0V) h1
      simp only [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero, hw0_L0A101, hw0_L3B, hw0_Xu] at h2
      have h3 := (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hXu_ne)).resolve_right (rename_lowerInitSub_ne_zero 3 hB'_ne)
      by_contra hne; exact rename_lowerInitSub_ne_zero 0 hne h3
  exact ⟨ha111_ne, hA110_y2, hA101_y2⟩

set_option maxHeartbeats 1200000 in
/-- **Subcase `4B-4c` Step 2a:** Extracts `(hK23)` from `[e23V^1]` of `B(U₂)A(U₃) - B(U₃)A(U₂) = 0`,
kills `W_v(B', A111_0) = 0` for `v ∈ {w13, w03, u3}`, clears `e03V` in `(4B4c-1)` (`r = 3`),
and kills `W_v(f01, g01) = 0` for `v ∈ {u3, w03}`. -/
private theorem subcase_4B4c_step2a [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf01 : f01 P ≠ 0) (hg01 : g01 P ≠ 0) :
    (∀ v : NonTop4, v = w13SubB ∨ v = w03SubB ∨ v = u3SubB →
      pairWronskian (pderiv (w3Sub 2) (B111 P)) (evalZeroVar (w3Sub 2) (A111 P)) v = 0) ∧
    (clearedUpperEval4 P 2 (f01 P) * rename (lowerInitSub 2) (g01 P) *
        rename (lowerInitSub 0) (pderiv (w3Sub 2) (B111 P)) * clearedUpperEval4 P 3 (a111_0 P) =
      rename (lowerInitSub 2) (f01 P) * rename (lowerInitSub 0) (pderiv (w3Sub 2) (A110 P)) *
        (clearedUpperEval4 P 2 (g01 P) * clearedUpperEval4 P 3 (f01 P) -
          clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g01 P))) ∧
    (∀ v : NonTop4, v = u3SubB ∨ v = w03SubB → pairWronskian (f01 P) (g01 P) v = 0) := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hB_ne : ∀ m : Fin 5, lowerB4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerB4_eq_rename_topBSub hMA]; exact rename_lowerInitSub_ne_zero m (topBSub_ne_zero_of_allDeg hz.cand)
  have hf10 := hz.f10_eq_zero
  have hg10 := hz.g10_eq_zero
  obtain ⟨hBA_rel, hW_BA⟩ := hz.B'_mul_g01_eq_A'_mul_f01
  obtain ⟨ha111_ne, hA110_y2, hA101_y2⟩ := hz.subcase_4B4c_step1 hf01 hg01
  set A' := pderiv (w3Sub 2) (A011 P)
  set B' := pderiv (w3Sub 2) (B111 P)
  set A110' := pderiv (w3Sub 2) (A110 P)
  set A101' := pderiv (w3Sub 2) (A101 P)
  set A111_0 := evalZeroVar (w3Sub 2) (A111 P)
  set A111_1 := pderiv (w3Sub 2) (A111 P)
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
  have hA110_eq : A110 P = X (w3Sub 2) * A110' := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hz.A110_deg (w3Sub 2)) hA110_y2
  have hA101_eq : A101 P = X (w3Sub 2) * A101' := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hz.A101_deg (w3Sub 2)) hA101_y2
  have hA111_dec : A111 P = A111_0 + X (w3Sub 2) * A111_1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hz.A111_deg (w3Sub 2)); linear_combination h1
  have hA'_ne : A' ≠ 0 := fun h0 ↦ hz.A011_ne (by rw [hA011_eq, h0, mul_zero])
  have hB'_ne : B' ≠ 0 := fun h0 ↦ hz.B111_ne (by rw [hB111_eq, h0, mul_zero])
  have hA110'_ne : A110' ≠ 0 := fun h0 ↦ hz.A110_ne (by rw [hA110_eq, h0, mul_zero])
  have hA101'_ne : A101' ≠ 0 := fun h0 ↦ hz.A101_ne (by rw [hA101_eq, h0, mul_zero])
  have hA111_0_ne : A111_0 ≠ 0 := fun h0 ↦ ha111_ne (by change evalZeroVar w13SubB A111_0 = 0; rw [h0, map_zero])
  have hA'_deg : ∀ v, A'.degreeOf v ≤ 1 := deg_le_one_pd hz.A011_deg _
  have hB'_deg : ∀ v, B'.degreeOf v ≤ 1 := deg_le_one_pd hz.B111_deg _
  have hA110'_deg : ∀ v, A110'.degreeOf v ≤ 1 := deg_le_one_pd hz.A110_deg _
  have hA101'_deg : ∀ v, A101'.degreeOf v ≤ 1 := deg_le_one_pd hz.A101_deg _
  have hA111_0_deg : ∀ v, A111_0.degreeOf v ≤ 1 := deg_le_one_ez hz.A111_deg _
  have hA111_1_deg : ∀ v, A111_1.degreeOf v ≤ 1 := deg_le_one_pd hz.A111_deg _
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez hB'_deg _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez hA'_deg _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez hA111_0_deg _
  have hA'_dead : w3Sub 0 ∉ A'.vars ∧ w3Sub 1 ∉ A'.vars ∧ w3Sub 2 ∉ A'.vars ∧ w23SubB ∉ A'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2⟩
  have hB'_dead : w3Sub 0 ∉ B'.vars ∧ w3Sub 1 ∉ B'.vars ∧ w3Sub 2 ∉ B'.vars ∧ w23SubB ∉ B'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2⟩
  have hA110'_dead : w3Sub 0 ∉ A110'.vars ∧ w3Sub 1 ∉ A110'.vars ∧ w3Sub 2 ∉ A110'.vars ∧ w23SubB ∉ A110'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.2⟩
  have hA101'_dead : w3Sub 0 ∉ A101'.vars ∧ w3Sub 1 ∉ A101'.vars ∧ w3Sub 2 ∉ A101'.vars ∧ w23SubB ∉ A101'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.2⟩
  have hA111_0_dead : w3Sub 0 ∉ A111_0.vars ∧ w3Sub 1 ∉ A111_0.vars ∧ w3Sub 2 ∉ A111_0.vars ∧ w23SubB ∉ A111_0.vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1, notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1,
     notMem_vars_evalZeroVar _ _, notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2⟩
  have hA111_1_dead : w3Sub 0 ∉ A111_1.vars ∧ w3Sub 1 ∉ A111_1.vars ∧ w3Sub 2 ∉ A111_1.vars ∧ w23SubB ∉ A111_1.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.2⟩
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hB'_dead.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hA'_dead.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧ w23SubB ∉ (a111_0 P).vars ∧ w13SubB ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hA111_0_dead.1, notMem_vars_ez_of_notMem _ _ _ hA111_0_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hA111_0_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hA111_0_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have hB111_g01 : B111 P * g01 P = A011 P * f01 P := by rw [hB111_eq, hA011_eq]; linear_combination X (w3Sub 2) * hBA_rel
  -- **Step 2a:** Extract `(hK23)` from `[e23V^1]` of `B(U_2)A(U_3) - B(U_3)A(U_2) = 0`, kill `W_v(B', A111_0)` for `v ∈ {w13, w03, u3}`
  -- and `W_v(f01, g01)` for `v ∈ {u3, w03}`!
  have hK23 :
      rename (lowerInitSub 3) B' * rename (lowerInitSub 2) A111_0 * clearedUpperEval4 P 2 B' * clearedUpperEval4 P 3 A111_0 =
      rename (lowerInitSub 2) B' * rename (lowerInitSub 3) A111_0 * clearedUpperEval4 P 3 B' * clearedUpperEval4 P 2 A111_0 := by
    have he23_lin (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) :
        -(lowerZ P id a 0)^2 * (lowerZ P id a 1)^2 * (a e01V)^2 * a e02V * a e03V * a e12V * a e13V * a w0V * a w23_3V *
          (eval (a ∘ lowerInitSub 2) A111_0 * eval (upperProf P a 3) A111_0 * eval (a ∘ lowerInitSub 3) B' * eval (upperProf P a 2) B' -
           eval (a ∘ lowerInitSub 3) A111_0 * eval (upperProf P a 2) A111_0 * eval (a ∘ lowerInitSub 2) B' * eval (upperProf P a 3) B') = 0 := by
      set z0 := lowerZ P id a 0
      set z1 := lowerZ P id a 1
      set A2p := eval (a ∘ lowerInitSub 2) A'
      set B2p := eval (a ∘ lowerInitSub 2) B'
      set A110_2p := eval (a ∘ lowerInitSub 2) A110'
      set A101_2p := eval (a ∘ lowerInitSub 2) A101'
      set A111_20 := eval (a ∘ lowerInitSub 2) A111_0
      set A111_21 := eval (a ∘ lowerInitSub 2) A111_1
      set A3p := eval (a ∘ lowerInitSub 3) A'
      set B3p := eval (a ∘ lowerInitSub 3) B'
      set A110_3p := eval (a ∘ lowerInitSub 3) A110'
      set A101_3p := eval (a ∘ lowerInitSub 3) A101'
      set A111_30 := eval (a ∘ lowerInitSub 3) A111_0
      set A111_31 := eval (a ∘ lowerInitSub 3) A111_1
      set Ap_2 := eval (upperProf P a 2) A'
      set Bp_2 := eval (upperProf P a 2) B'
      set A110p_U2 := eval (upperProf P a 2) A110'
      set A101p_U2 := eval (upperProf P a 2) A101'
      set A111_U20 := eval (upperProf P a 2) A111_0
      set A111_U21 := eval (upperProf P a 2) A111_1
      set Ap_3 := eval (upperProf P a 3) A'
      set Bp_3 := eval (upperProf P a 3) B'
      set A110p_U3 := eval (upperProf P a 3) A110'
      set A101p_U3 := eval (upperProf P a 3) A101'
      set A111_U30 := eval (upperProf P a 3) A111_0
      set A111_U31 := eval (upperProf P a 3) A111_1
      let pAL2 : Polynomial K := Polynomial.C (a e02V * a w0V * a e12V * A111_20) +
        Polynomial.C (a w0V * a e12V * A2p + a e02V * (a w0V * A110_2p + a e12V * A101_2p + a w0V * a e12V * A111_21)) * Polynomial.X
      let pBL2 : Polynomial K := Polynomial.C (a e02V * a w0V * a e12V * B2p) * Polynomial.X
      let pAL3 : Polynomial K := Polynomial.C (a e03V * a w23_3V * a e13V * A111_30) +
        Polynomial.C (a w23_3V * a e13V * A3p + a e03V * (a w23_3V * A110_3p + a e13V * A101_3p + a w23_3V * a e13V * A111_31)) * Polynomial.X
      let pBL3 : Polynomial K := Polynomial.C (a e03V * a w23_3V * a e13V * B3p) * Polynomial.X
      let pBU2 : Polynomial K := -pBL3 * Polynomial.C (z0 * a e01V * z1 * Bp_2)
      let pAU3 : Polynomial K := pAL2 * Polynomial.C (z0 * a e01V * z1 * A111_U30) -
        pBL2 * Polynomial.C (a e01V * z1 * Ap_3 + z0 * (a e01V * A110p_U3 + z1 * A101p_U3 + a e01V * z1 * A111_U31))
      let pBU3 : Polynomial K := -pBL2 * Polynomial.C (z0 * a e01V * z1 * Bp_3)
      let pAU2 : Polynomial K := pAL3 * Polynomial.C (z0 * a e01V * z1 * A111_U20) -
        pBL3 * Polynomial.C (a e01V * z1 * Ap_2 + z0 * (a e01V * A110p_U2 + z1 * A101p_U2 + a e01V * z1 * A111_U21))
      let P_s : Polynomial K := pBU2 * pAU3 - pBU3 * pAU2
      have hAL2_ev (s : K) : eval (update a e23V s) (lowerA4 (polyFn P) 2) = pAL2.eval s := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide),
          hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq, hA110_eq, hA101_eq, hA111_dec]
        simp only [pAL2, map_add, map_mul, eval_X, update_self,
          Function.update_of_ne (by decide : w23SubB ≠ w3Sub 2), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
          Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
          eval_update_of_notMem hA'_dead.2.2.1, eval_update_of_notMem hA110'_dead.2.2.1,
          eval_update_of_notMem hA101'_dead.2.2.1, eval_update_of_notMem hA111_0_dead.2.2.1, eval_update_of_notMem hA111_1_dead.2.2.1,
          show (a ∘ lowerInitSub 2) (w3Sub 0) = a e02V from congrArg a (by decide),
          show (a ∘ lowerInitSub 2) w23SubB = a w0V from congrArg a (by decide),
          show (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V from congrArg a (by decide),
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [A2p, A110_2p, A101_2p, A111_20, A111_21]; ring
      have hBL2_ev (s : K) : eval (update a e23V s) (lowerB4 (polyFn P) 2) = pBL2.eval s := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq 2 e23V (w3Sub 2) (by decide),
          hz.B_eq, hz.B1_eq, hB111_eq]
        simp only [pBL2, map_mul, eval_X, update_self,
          Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), Function.update_of_ne (by decide : w23SubB ≠ w3Sub 2),
          Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), eval_update_of_notMem hB'_dead.2.2.1,
          show (a ∘ lowerInitSub 2) (w3Sub 0) = a e02V from congrArg a (by decide),
          show (a ∘ lowerInitSub 2) w23SubB = a w0V from congrArg a (by decide),
          show (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V from congrArg a (by decide),
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [B2p]; ring
      have hAL3_ev (s : K) : eval (update a e23V s) (lowerA4 (polyFn P) 3) = pAL3.eval s := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide),
          hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq, hA110_eq, hA101_eq, hA111_dec]
        simp only [pAL3, map_add, map_mul, eval_X, update_self,
          Function.update_of_ne (by decide : w23SubB ≠ w3Sub 2), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
          Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
          eval_update_of_notMem hA'_dead.2.2.1, eval_update_of_notMem hA110'_dead.2.2.1,
          eval_update_of_notMem hA101'_dead.2.2.1, eval_update_of_notMem hA111_0_dead.2.2.1, eval_update_of_notMem hA111_1_dead.2.2.1,
          show (a ∘ lowerInitSub 3) (w3Sub 0) = a e03V from congrArg a (by decide),
          show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
          show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide),
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [A3p, A110_3p, A101_3p, A111_30, A111_31]; ring
      have hBL3_ev (s : K) : eval (update a e23V s) (lowerB4 (polyFn P) 3) = pBL3.eval s := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, comp_update_lowerInitSub_eq 3 e23V (w3Sub 2) (by decide),
          hz.B_eq, hz.B1_eq, hB111_eq]
        simp only [pBL3, map_mul, eval_X, update_self,
          Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), Function.update_of_ne (by decide : w23SubB ≠ w3Sub 2),
          Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), eval_update_of_notMem hB'_dead.2.2.1,
          show (a ∘ lowerInitSub 3) (w3Sub 0) = a e03V from congrArg a (by decide),
          show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide),
          show (a ∘ lowerInitSub 3) (w3Sub 1) = a e13V from congrArg a (by decide),
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [B3p]; ring
      have hQ_ne : pAL2 * pAL3 ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun p : Polynomial K ↦ p.eval (a e23V)) h0
        rw [Polynomial.eval_mul, Polynomial.eval_zero, ← hAL2_ev, ← hAL3_ev, update_eq_self] at hev
        exact mul_ne_zero (haA 2) (haA 3) hev
      have hP0 : P_s = 0 := poly_eq_zero_of_eval_zero_outside_poly P_s (pAL2 * pAL3) hQ_ne fun s hs ↦ by
        rw [Polynomial.eval_mul] at hs
        have hs2 : pAL2.eval s ≠ 0 := left_ne_zero_of_mul hs
        have hs3 : pAL3.eval s ≠ 0 := right_ne_zero_of_mul hs
        let as_ : InitialData 4 K := update a e23V s
        have has_A : ∀ m : Fin 5, eval as_ (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
          rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
          · dsimp only [as_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 0 (by decide : e23V.1 0 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 0
          · dsimp only [as_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 1 (by decide : e23V.1 1 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1
          · dsimp only [as_]; rwa [hAL2_ev]
          · dsimp only [as_]; rwa [hAL3_ev]
          · dsimp only [as_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e23V.1 4 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 4
        have hZ0_s : lowerZ P id as_ 0 = z0 := by
          dsimp only [as_, z0]; unfold lowerZ
          simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename,
            comp_update_lower_of_bit_true 0 (by decide : e23V.1 0 = true)]
        have hZ1_s : lowerZ P id as_ 1 = z1 := by
          dsimp only [as_, z1]; unfold lowerZ
          simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename,
            comp_update_lower_of_bit_true 1 (by decide : e23V.1 1 = true)]
        have hZ2_s : lowerZ P id as_ 2 = -pBL2.eval s / pAL2.eval s := by
          dsimp only [as_]; unfold lowerZ; simp only [Function.comp_id, hAL2_ev, hBL2_ev]
        have hZ3_s : lowerZ P id as_ 3 = -pBL3.eval s / pAL3.eval s := by
          dsimp only [as_]; unfold lowerZ; simp only [Function.comp_id, hAL3_ev, hBL3_ev]
        have hU_ind (r : Fin 5) (hr : r = 2 ∨ r = 3) (Q : MvPolynomial NonTop4 K)
            (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars) :
            eval (upperProf P as_ r) Q = eval (upperProf P a r) Q :=
          eval_upperProf_update_indep4 hMA (by rcases hr with rfl | rfl <;> decide) (by decide : e23V.1 4 = true)
            hQ.1 hQ.2.1 hQ.2.2 (fun u _ hw ↦ upper_dir_ne_of_bit_false (by rcases hr with rfl | rfl <;> decide) u hw) a s
        have hU_w23 (r : Fin 5) (hr : r = 2 ∨ r = 3) : upperProf P as_ r w23SubB = a e01V := by
          dsimp only [as_]
          rw [upperProf_eq_of_lt_eq P _ r w23SubB e01V (by rcases hr with rfl | rfl <;> decide)
            (Subtype.ext (by dsimp only; rcases hr with rfl | rfl <;> decide)),
            Function.update_of_ne (by decide : e01V ≠ e23V)]
        have hcr := cross_upperProf hz.cand as_ 2 3 has_A
        have hBU2_v : eval (upperProf P as_ 2) (topBSub P) = pBU2.eval s / pAL3.eval s := by
          rw [hz.B_eq, hz.B1_eq, hB111_eq]
          simp only [map_mul, eval_X, ← show upSlot 2 0 = w3Sub 0 by decide, ← show upSlot 2 1 = w3Sub 1 by decide,
            ← show upSlot 2 3 = w3Sub 2 by decide, upperProf_upSlot P as_ (by decide : (0 : Fin 5) ≠ 2),
            upperProf_upSlot P as_ (by decide : (1 : Fin 5) ≠ 2), upperProf_upSlot P as_ (by decide : (3 : Fin 5) ≠ 2),
            hZ0_s, hZ1_s, hZ3_s, hU_w23 2 (Or.inl rfl), hU_ind 2 (Or.inl rfl) B' ⟨hB'_dead.1, hB'_dead.2.1, hB'_dead.2.2.1⟩,
            pBU2, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
          dsimp only [Bp_2]; field_simp [hs3]
        have hBU3_v : eval (upperProf P as_ 3) (topBSub P) = pBU3.eval s / pAL2.eval s := by
          rw [hz.B_eq, hz.B1_eq, hB111_eq]
          simp only [map_mul, eval_X, ← show upSlot 3 0 = w3Sub 0 by decide, ← show upSlot 3 1 = w3Sub 1 by decide,
            ← show upSlot 3 2 = w3Sub 2 by decide, upperProf_upSlot P as_ (by decide : (0 : Fin 5) ≠ 3),
            upperProf_upSlot P as_ (by decide : (1 : Fin 5) ≠ 3), upperProf_upSlot P as_ (by decide : (2 : Fin 5) ≠ 3),
            hZ0_s, hZ1_s, hZ2_s, hU_w23 3 (Or.inr rfl), hU_ind 3 (Or.inr rfl) B' ⟨hB'_dead.1, hB'_dead.2.1, hB'_dead.2.2.1⟩,
            pBU3, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
          dsimp only [Bp_3]; field_simp [hs2]
        have hAU3_v : eval (upperProf P as_ 3) (topASub P) = pAU3.eval s / pAL2.eval s := by
          rw [hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq, hA110_eq, hA101_eq, hA111_dec]
          simp only [map_add, map_mul, eval_X, ← show upSlot 3 0 = w3Sub 0 by decide, ← show upSlot 3 1 = w3Sub 1 by decide,
            ← show upSlot 3 2 = w3Sub 2 by decide, upperProf_upSlot P as_ (by decide : (0 : Fin 5) ≠ 3),
            upperProf_upSlot P as_ (by decide : (1 : Fin 5) ≠ 3), upperProf_upSlot P as_ (by decide : (2 : Fin 5) ≠ 3),
            hZ0_s, hZ1_s, hZ2_s, hU_w23 3 (Or.inr rfl),
            hU_ind 3 (Or.inr rfl) A' ⟨hA'_dead.1, hA'_dead.2.1, hA'_dead.2.2.1⟩,
            hU_ind 3 (Or.inr rfl) A110' ⟨hA110'_dead.1, hA110'_dead.2.1, hA110'_dead.2.2.1⟩,
            hU_ind 3 (Or.inr rfl) A101' ⟨hA101'_dead.1, hA101'_dead.2.1, hA101'_dead.2.2.1⟩,
            hU_ind 3 (Or.inr rfl) A111_0 ⟨hA111_0_dead.1, hA111_0_dead.2.1, hA111_0_dead.2.2.1⟩,
            hU_ind 3 (Or.inr rfl) A111_1 ⟨hA111_1_dead.1, hA111_1_dead.2.1, hA111_1_dead.2.2.1⟩,
            pAU3, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          dsimp only [Ap_3, A110p_U3, A101p_U3, A111_U30, A111_U31]; field_simp [hs2]; ring
        have hAU2_v : eval (upperProf P as_ 2) (topASub P) = pAU2.eval s / pAL3.eval s := by
          rw [hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq, hA110_eq, hA101_eq, hA111_dec]
          simp only [map_add, map_mul, eval_X, ← show upSlot 2 0 = w3Sub 0 by decide, ← show upSlot 2 1 = w3Sub 1 by decide,
            ← show upSlot 2 3 = w3Sub 2 by decide, upperProf_upSlot P as_ (by decide : (0 : Fin 5) ≠ 2),
            upperProf_upSlot P as_ (by decide : (1 : Fin 5) ≠ 2), upperProf_upSlot P as_ (by decide : (3 : Fin 5) ≠ 2),
            hZ0_s, hZ1_s, hZ3_s, hU_w23 2 (Or.inl rfl),
            hU_ind 2 (Or.inl rfl) A' ⟨hA'_dead.1, hA'_dead.2.1, hA'_dead.2.2.1⟩,
            hU_ind 2 (Or.inl rfl) A110' ⟨hA110'_dead.1, hA110'_dead.2.1, hA110'_dead.2.2.1⟩,
            hU_ind 2 (Or.inl rfl) A101' ⟨hA101'_dead.1, hA101'_dead.2.1, hA101'_dead.2.2.1⟩,
            hU_ind 2 (Or.inl rfl) A111_0 ⟨hA111_0_dead.1, hA111_0_dead.2.1, hA111_0_dead.2.2.1⟩,
            hU_ind 2 (Or.inl rfl) A111_1 ⟨hA111_1_dead.1, hA111_1_dead.2.1, hA111_1_dead.2.2.1⟩,
            pAU2, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
          dsimp only [Ap_2, A110p_U2, A101p_U2, A111_U20, A111_U21]; field_simp [hs3]; ring
        rw [hBU2_v, hAU3_v, hBU3_v, hAU2_v] at hcr
        have h1 : P_s.eval s / (pAL2.eval s * pAL3.eval s) = 0 := by
          simp only [P_s, Polynomial.eval_sub, Polynomial.eval_mul]; field_simp [hs2, hs3] at hcr ⊢; linear_combination hcr
        exact (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero hs2 hs3)
      have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hP0
      simp [P_s, pBU2, pAU3, pBU3, pAU2, pAL2, pBL2, pAL3, pBL3,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_neg, Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ] at hc1
      dsimp only [z0, z1, B2p, A111_20, B3p, A111_30, Bp_2, A111_U20, Bp_3, A111_U30] at hc1
      linear_combination hc1
    apply sub_eq_zero.mp
    let G := (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 0 * lowerB4 (polyFn P) 1 *
      X e01V * X e02V * X e03V * X e12V * X e13V * X w0V * X w23_3V
    have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (hB_ne 0)) (hB_ne 1))
      (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
      (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)
    refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b G = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [G, map_mul, map_prod, eval_X, mul_ne_zero_iff] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hprod, hbB0⟩, hbB1⟩, hbe01⟩, hbe02⟩, hbe03⟩, hbe12⟩, hbe13⟩, hbw0⟩, hbw23⟩ := hb
      have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp hprod) m (Finset.mem_univ m)
      have hZ0 : lowerZ P id b 0 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hbB0) (hbA 0)
      have hZ1 : lowerZ P id b 1 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hbB1) (hbA 1)
      have h0 := he23_lin b hbA
      have hpre : -(lowerZ P id b 0)^2 * (lowerZ P id b 1)^2 * (b e01V)^2 * b e02V * b e03V * b e12V * b e13V * b w0V * b w23_3V ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (neg_ne_zero.mpr (pow_ne_zero 2 hZ0)) (pow_ne_zero 2 hZ1)) (pow_ne_zero 2 hbe01)) hbe02) hbe03) hbe12) hbe13) hbw0) hbw23
      have h1 := (mul_eq_zero.mp h0).resolve_left hpre
      simp only [map_sub, map_mul, eval_rename,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hA111_0_deg hA111_0_dead.1 hA111_0_dead.2.1 hA111_0_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hA111_0_deg hA111_0_dead.1 hA111_0_dead.2.1 hA111_0_dead.2.2.1 b (hbA 4)]
      linear_combination eval b (lowerA4 (polyFn P) 4) ^ 2 * h1
  -- Kill `W_v(B', A111_0) = 0` for `v ∈ {w13SubB, w03SubB, u3SubB}` via `U_2.v` in `hK23`!
  have hW_K (v : NonTop4) (hv : v = w13SubB ∨ v = w03SubB ∨ v = u3SubB) :
      pairWronskian B' A111_0 v = 0 := by
    have hv_lt : Cube.weight (Fin.insertNth 2 true v.1) < 4 := by rcases hv with rfl | rfl | rfl <;> decide
    let ev : InitialVertex 4 := ⟨Fin.insertNth 2 true v.1, hv_lt⟩
    have hev_bit2 : ev.1 2 = true := by dsimp only [ev]; rcases hv with rfl | rfl | rfl <;> decide
    have hev_bit3 : ev.1 3 = false := by dsimp only [ev]; rcases hv with rfl | rfl | rfl <;> decide
    have hev_bit4 : ev.1 4 = true := by dsimp only [ev]; rcases hv with rfl | rfl | rfl <;> decide
    let GK := rename (lowerInitSub 3) B' * rename (lowerInitSub 2) A111_0 * clearedUpperEval4 P 3 A111_0
    have hGK : GK ≠ 0 := mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 3 hB'_ne) (rename_lowerInitSub_ne_zero 2 hA111_0_ne))
      (clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hA111_0_deg hA111_0_ne hA111_0_dead.1 hA111_0_dead.2.1 hA111_0_dead.2.2.1)
    have hL3_ind (Q : MvPolynomial NonTop4 K) (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w23SubB ∉ Q.vars) (a : InitialData 4 K) (t : K) :
        eval (update a ev t ∘ lowerInitSub 3) Q = eval (a ∘ lowerInitSub 3) Q := by
      rcases hv with rfl | rfl | rfl
      · rw [comp_update_lowerInitSub_eq 3 ev (w3Sub 0) (Subtype.ext (by dsimp only [ev]; decide)), eval_update_of_notMem hQ.1]
      · rw [comp_update_lowerInitSub_eq 3 ev (w3Sub 1) (Subtype.ext (by dsimp only [ev]; decide)), eval_update_of_notMem hQ.2.1]
      · rw [comp_update_lowerInitSub_eq 3 ev w23SubB (Subtype.ext (by dsimp only [ev]; decide)), eval_update_of_notMem hQ.2.2]
    refine pairWronskian_eq_zero_of_solo_direct_upper hz.cand 2 ev v hv_lt rfl (hB'_deg v) (hA111_0_deg v)
      (fun m hm2 hmem ↦ by
        by_cases hm4 : m = 4
        · subst hm4; exact hev_bit4
        · exfalso; rcases upSlot_mem_012 2 m hm2 hm4 with h0 | h1 | h2
          · exact hB'_dead.1 (h0 ▸ hmem)
          · exact hB'_dead.2.1 (h1 ▸ hmem)
          · exact hB'_dead.2.2.1 (h2 ▸ hmem))
      (fun m hm2 hmem ↦ by
        by_cases hm4 : m = 4
        · subst hm4; exact hev_bit4
        · exfalso; rcases upSlot_mem_012 2 m hm2 hm4 with h0 | h1 | h2
          · exact hA111_0_dead.1 (h0 ▸ hmem)
          · exact hA111_0_dead.2.1 (h1 ▸ hmem)
          · exact hA111_0_dead.2.2.1 (h2 ▸ hmem))
      GK hGK
      (fun a ↦ eval (a ∘ lowerInitSub 3) B' * eval (a ∘ lowerInitSub 2) A111_0 * eval (upperProf P a 3) A111_0)
      (fun a ↦ eval (a ∘ lowerInitSub 2) B' * eval (a ∘ lowerInitSub 3) A111_0 * eval (upperProf P a 3) B')
      (fun a haG haA ↦ by
        simp only [GK, map_mul, eval_rename, mul_ne_zero_iff] at haG
        obtain ⟨⟨h1, h2⟩, hcl3⟩ := haG
        rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hA111_0_deg hA111_0_dead.1 hA111_0_dead.2.1 hA111_0_dead.2.2.1 a (haA 4)] at hcl3
        exact mul_ne_zero (mul_ne_zero h1 h2) (right_ne_zero_of_mul hcl3))
      (fun a t ↦ by
        rw [hL3_ind B' ⟨hB'_dead.1, hB'_dead.2.1, hB'_dead.2.2.2⟩,
          comp_update_lower_of_bit_true 2 hev_bit2,
          eval_upperProf_update_indep4 hMA (by decide) hev_bit4 hA111_0_dead.1 hA111_0_dead.2.1 hA111_0_dead.2.2.1
            (fun u _ hw ↦ upper_dir_ne_of_bit_false hev_bit3 u hw)])
      (fun a t ↦ by
        rw [comp_update_lower_of_bit_true 2 hev_bit2,
          hL3_ind A111_0 ⟨hA111_0_dead.1, hA111_0_dead.2.1, hA111_0_dead.2.2.2⟩,
          eval_upperProf_update_indep4 hMA (by decide) hev_bit4 hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1
            (fun u _ hw ↦ upper_dir_ne_of_bit_false hev_bit3 u hw)])
      (fun a _ haA ↦ by
        have h0 := congrArg (MvPolynomial.eval a) hK23
        simp only [map_mul, eval_rename,
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 a (haA 4),
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 a (haA 4),
          eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hA111_0_deg hA111_0_dead.1 hA111_0_dead.2.1 hA111_0_dead.2.2.1 a (haA 4),
          eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hA111_0_deg hA111_0_dead.1 hA111_0_dead.2.1 hA111_0_dead.2.2.1 a (haA 4)] at h0
        have hfac : eval a (lowerA4 (polyFn P) 4) ^ 2 *
            (eval (upperProf P a 2) B' * (eval (a ∘ lowerInitSub 3) B' * eval (a ∘ lowerInitSub 2) A111_0 * eval (upperProf P a 3) A111_0) -
             eval (upperProf P a 2) A111_0 * (eval (a ∘ lowerInitSub 2) B' * eval (a ∘ lowerInitSub 3) A111_0 * eval (upperProf P a 3) B')) = 0 := by
          linear_combination h0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (haA 4))))
  -- Restrict `W_v(B', A111_0) = 0` (`v ∈ {u3, w03}`) to `w13 = 0` → `W_v(f01, a111_0) = 0`!
  have hW_fa (v : NonTop4) (hv : v = u3SubB ∨ v = w03SubB) : pairWronskian (f01 P) (a111_0 P) v = 0 := by
    have h0 := congrArg (evalZeroVar w13SubB) (hW_K v (hv.elim (fun h ↦ Or.inr (Or.inr h)) (fun h ↦ Or.inr (Or.inl h))))
    have hne : v ≠ w13SubB := by rcases hv with rfl | rfl <;> decide
    have hcomm (Q : MvPolynomial NonTop4 K) (hQd : Q.degreeOf v ≤ 1) :
        evalZeroVar w13SubB (pderiv v Q) = pderiv v (evalZeroVar w13SubB Q) :=
      pderiv_evalZeroVar_comm hne hQd
    unfold pairWronskian at h0 ⊢
    rw [map_zero, map_sub, map_mul, map_mul, hcomm B' (hB'_deg v), hcomm A111_0 (hA111_0_deg v)] at h0
    exact h0
  -- Strip `[u3SubB, w03SubB]` from `(f01 P, a111_0 P)` and deduce `W_v(f01, g01) = 0` for `v ∈ {u3SubB, w03SubB}` from `(4B4c-1)`!
  obtain ⟨fS, aS, hfSd, haSd, haSne, hfSsub, haSsub, hSdead, hSrel⟩ :=
    exists_reduced_ratio_of_dead_vars hf01_deg ha111_deg ha111_ne [u3SubB, w03SubB]
      (fun v hv ↦ by rcases (by simpa using hv : v = u3SubB ∨ v = w03SubB) with rfl | rfl <;> exact hW_fa _ (by simp))
  have hfSne : fS ≠ 0 := fun h0 ↦ mul_ne_zero hf01 haSne (by rw [hSrel, h0, mul_zero])
  have hfS_dead : w3Sub 0 ∉ fS.vars ∧ w3Sub 1 ∉ fS.vars ∧ w3Sub 2 ∉ fS.vars ∧ u3SubB ∉ fS.vars ∧ w03SubB ∉ fS.vars :=
    ⟨fun h ↦ hf01_dead.1 (hfSsub h), fun h ↦ hf01_dead.2.1 (hfSsub h), fun h ↦ hf01_dead.2.2.1 (hfSsub h),
     (hSdead u3SubB (by simp)).1, (hSdead w03SubB (by simp)).1⟩
  have haS_dead : w3Sub 0 ∉ aS.vars ∧ w3Sub 1 ∉ aS.vars ∧ w3Sub 2 ∉ aS.vars ∧ u3SubB ∉ aS.vars ∧ w03SubB ∉ aS.vars :=
    ⟨fun h ↦ ha111_dead.1 (haSsub h), fun h ↦ ha111_dead.2.1 (haSsub h), fun h ↦ ha111_dead.2.2.1 (haSsub h),
     (hSdead u3SubB (by simp)).2, (hSdead w03SubB (by simp)).2⟩
  -- Cleared `(4B4c-1)` (`r = 3`) after cancelling `e03V = L_0.y_2`!
  have h4B4c1_no_e03 :
      clearedUpperEval4 P 2 (f01 P) * rename (lowerInitSub 2) (g01 P) * rename (lowerInitSub 0) B' * clearedUpperEval4 P 3 (a111_0 P) =
      rename (lowerInitSub 2) (f01 P) * rename (lowerInitSub 0) A110' *
        (clearedUpperEval4 P 2 (g01 P) * clearedUpperEval4 P 3 (f01 P) -
          clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 (g01 P)) := by
    apply sub_eq_zero.mp
    let G := (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 1 *
      X e01V * X w0V * X e12V * X e03V * rename (lowerInitSub 0) (B111 P) * rename (lowerInitSub 0) (A110 P) *
      rename (lowerInitSub 2) (A011 P) * clearedUpperEval P 2 (A011 P)
    have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_ne m) (hB_ne 1))
      (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
      (rename_lowerInitSub_ne_zero 0 hz.B111_ne)) (rename_lowerInitSub_ne_zero 0 hz.A110_ne))
      (rename_lowerInitSub_ne_zero 2 hz.A011_ne)) (clearedUpperEval_ne_zero hz.cand 2 hz.A011_deg hz.A011_ne)
    refine eq_zero_of_mul_eq_zero_right hG (funext_zero_of_eval_zero fun b ↦ ?_)
    by_cases hb : eval b G = 0
    · rw [map_mul, hb, mul_zero]
    · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
      simp only [G, map_mul, map_prod, eval_X, eval_rename, mul_ne_zero_iff] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hprod, hbB1⟩, hbe01⟩, hbw0⟩, hbe12⟩, hbe03⟩, hbL0B⟩, hbL0A⟩, hbL2A⟩, hbclU2⟩ := hb
      have hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
        (Finset.prod_ne_zero_iff.mp hprod) m (Finset.mem_univ m)
      rw [eval_clearedUpperEval 2 hz.A011_deg b (fun k _ ↦ hbA k)] at hbclU2
      have hZ1 : lowerZ P id b 1 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hbB1) (hbA 1)
      have h0 := hz.hEq 3 (Or.inl rfl) b hbe01 hbw0 hbe12 hbL0B hbL0A hbL2A (fun m _ _ ↦ hbA m) hZ1
      simp only [hf10, hg10, map_zero, mul_zero, zero_sub] at h0
      have hrL2 := congrArg (MvPolynomial.eval (b ∘ lowerInitSub 2)) hB111_g01
      have hrU2 := congrArg (MvPolynomial.eval (upperProf P b 2)) hB111_g01
      simp only [map_mul] at hrL2 hrU2
      have hL0B_eq : eval (b ∘ lowerInitSub 0) (B111 P) = b e03V * eval (b ∘ lowerInitSub 0) B' := by
        rw [hB111_eq, map_mul, eval_X, show (b ∘ lowerInitSub 0) (w3Sub 2) = b e03V from congrArg b (by decide)]
      have hL0A_eq : eval (b ∘ lowerInitSub 0) (A110 P) = b e03V * eval (b ∘ lowerInitSub 0) A110' := by
        rw [hA110_eq, map_mul, eval_X, show (b ∘ lowerInitSub 0) (w3Sub 2) = b e03V from congrArg b (by decide)]
      have hfac : eval (b ∘ lowerInitSub 2) (A011 P) * eval (upperProf P b 2) (A011 P) * b e03V *
          (eval (upperProf P b 2) (f01 P) * eval (b ∘ lowerInitSub 2) (g01 P) * eval (b ∘ lowerInitSub 0) B' * eval (upperProf P b 3) (a111_0 P) -
           eval (b ∘ lowerInitSub 2) (f01 P) * eval (b ∘ lowerInitSub 0) A110' *
            (eval (upperProf P b 2) (g01 P) * eval (upperProf P b 3) (f01 P) -
              eval (upperProf P b 2) (f01 P) * eval (upperProf P b 3) (g01 P))) = 0 := by
        rw [hL0B_eq, hL0A_eq] at h0
        linear_combination -(eval (b ∘ lowerInitSub 2) (g01 P) * eval (upperProf P b 2) (g01 P)) * h0 -
          eval (upperProf P b 2) (B111 P) * b e03V * eval (b ∘ lowerInitSub 0) A110' * eval (upperProf P b 3) (g01 P) *
            eval (upperProf P b 2) (g01 P) * hrL2 +
          eval (upperProf P b 2) (A011 P) * b e03V * eval (b ∘ lowerInitSub 0) A110' * eval (upperProf P b 3) (f01 P) *
            eval (upperProf P b 2) (g01 P) * hrL2 -
          (eval (b ∘ lowerInitSub 2) (A011 P) * b e03V * eval (b ∘ lowerInitSub 0) B' * eval (upperProf P b 3) (a111_0 P) *
            eval (b ∘ lowerInitSub 2) (g01 P) +
           eval (b ∘ lowerInitSub 2) (A011 P) * b e03V * eval (b ∘ lowerInitSub 0) A110' * eval (b ∘ lowerInitSub 2) (f01 P) *
            eval (upperProf P b 3) (g01 P)) * hrU2
      have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hbL2A (right_ne_zero_of_mul hbclU2)) hbe03)
      simp only [map_sub, map_mul, eval_rename,
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 b (hbA 4),
        eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) ha111_deg ha111_dead.1 ha111_dead.2.1 ha111_dead.2.2.1 b (hbA 4)]
      linear_combination eval b (lowerA4 (polyFn P) 4) ^ 2 * h1
  have hW_fg (v : NonTop4) (hv : v = u3SubB ∨ v = w03SubB) : pairWronskian (f01 P) (g01 P) v = 0 := by
    have hW_gf : pairWronskian (g01 P) (f01 P) v = 0 := by
      have hv_lt : Cube.weight (Fin.insertNth 3 true v.1) < 4 := by rcases hv with rfl | rfl <;> decide
      let ev : InitialVertex 4 := ⟨Fin.insertNth 3 true v.1, hv_lt⟩
      have hev_bit2 : ev.1 2 = false := by dsimp only [ev]; rcases hv with rfl | rfl <;> decide
      have hev_bit4 : ev.1 4 = true := by dsimp only [ev]; rcases hv with rfl | rfl <;> decide
      let GD := rename (lowerInitSub 2) (f01 P) * rename (lowerInitSub 0) A110' *
        clearedUpperEval4 P 2 (f01 P) * clearedUpperEval4 P 3 fS
      have hGD : GD ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 2 hf01)
        (rename_lowerInitSub_ne_zero 0 hA110'_ne))
        (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01 hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1))
        (clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hfSd hfSne hfS_dead.1 hfS_dead.2.1 hfS_dead.2.2.1)
      have hL0_ind (Q : MvPolynomial NonTop4 K) (hQw : w23SubB ∉ Q.vars) (a : InitialData 4 K) (t : K) :
          eval (update a ev t ∘ lowerInitSub 0) Q = eval (a ∘ lowerInitSub 0) Q := by
        rcases hv with rfl | rfl
        · rw [comp_update_lowerInitSub_eq 0 ev w23SubB (Subtype.ext (by dsimp only [ev]; decide)), eval_update_of_notMem hQw]
        · rw [comp_update_lower_of_bit_true 0 (by dsimp only [ev]; decide : ev.1 0 = true)]
      have hL2_ind (Q : MvPolynomial NonTop4 K) (hQ : w23SubB ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars) (a : InitialData 4 K) (t : K) :
          eval (update a ev t ∘ lowerInitSub 2) Q = eval (a ∘ lowerInitSub 2) Q := by
        rcases hv with rfl | rfl
        · rw [comp_update_lowerInitSub_eq 2 ev w23SubB (Subtype.ext (by dsimp only [ev]; decide)), eval_update_of_notMem hQ.1]
        · rw [comp_update_lowerInitSub_eq 2 ev (w3Sub 1) (Subtype.ext (by dsimp only [ev]; decide)), eval_update_of_notMem hQ.2]
      refine pairWronskian_eq_zero_of_solo_direct_upper hz.cand 3 ev v hv_lt rfl (hg01_deg v) (hf01_deg v)
        (fun m hm3 hmem ↦ by
          by_cases hm4 : m = 4
          · subst hm4; exact hev_bit4
          · exfalso; rcases upSlot_mem_012 3 m hm3 hm4 with h0 | h1 | h2
            · exact hg01_dead.1 (h0 ▸ hmem)
            · exact hg01_dead.2.1 (h1 ▸ hmem)
            · exact hg01_dead.2.2.1 (h2 ▸ hmem))
        (fun m hm3 hmem ↦ by
          by_cases hm4 : m = 4
          · subst hm4; exact hev_bit4
          · exfalso; rcases upSlot_mem_012 3 m hm3 hm4 with h0 | h1 | h2
            · exact hf01_dead.1 (h0 ▸ hmem)
            · exact hf01_dead.2.1 (h1 ▸ hmem)
            · exact hf01_dead.2.2.1 (h2 ▸ hmem))
        GD hGD
        (fun a ↦ -(eval (a ∘ lowerInitSub 2) (f01 P) * eval (a ∘ lowerInitSub 0) A110' *
          eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) fS))
        (fun a ↦ eval (upperProf P a 2) (f01 P) * eval (a ∘ lowerInitSub 2) (g01 P) * eval (a ∘ lowerInitSub 0) B' *
          eval (upperProf P a 3) aS - eval (a ∘ lowerInitSub 2) (f01 P) * eval (a ∘ lowerInitSub 0) A110' *
          eval (upperProf P a 2) (g01 P) * eval (upperProf P a 3) fS)
        (fun a haG haA ↦ by
          simp only [GD, map_mul, eval_rename, mul_ne_zero_iff] at haG
          obtain ⟨⟨⟨h1, h2⟩, hcl2⟩, hcl3⟩ := haG
          rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a (haA 4)] at hcl2
          rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hfSd hfS_dead.1 hfS_dead.2.1 hfS_dead.2.2.1 a (haA 4)] at hcl3
          exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) (right_ne_zero_of_mul hcl2)) (right_ne_zero_of_mul hcl3)))
        (fun a t ↦ by
          rw [hL2_ind (f01 P) ⟨hf01_dead.2.2.2.1, hf01_dead.2.1⟩, hL0_ind A110' hA110'_dead.2.2.2,
            eval_upperProf_update_indep4 hMA (by decide) hev_bit4 hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1
              (fun u _ hw ↦ upper_dir_ne_of_bit_false hev_bit2 u hw),
            eval_upperProf_update_indep4 hMA (by decide) hev_bit4 hfS_dead.1 hfS_dead.2.1 hfS_dead.2.2.1
              (upper_dir_ne_of_notMem (v := v) (hv_lt := hv_lt) rfl (hv.elim (fun h ↦ h ▸ hfS_dead.2.2.2.1) (fun h ↦ h ▸ hfS_dead.2.2.2.2)))])
        (fun a t ↦ by
          rw [hL2_ind (g01 P) ⟨hg01_dead.2.2.2.1, hg01_dead.2.1⟩, hL2_ind (f01 P) ⟨hf01_dead.2.2.2.1, hf01_dead.2.1⟩,
            hL0_ind B' hB'_dead.2.2.2, hL0_ind A110' hA110'_dead.2.2.2,
            eval_upperProf_update_indep4 hMA (by decide) hev_bit4 hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1
              (fun u _ hw ↦ upper_dir_ne_of_bit_false hev_bit2 u hw),
            eval_upperProf_update_indep4 hMA (by decide) hev_bit4 hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1
              (fun u _ hw ↦ upper_dir_ne_of_bit_false hev_bit2 u hw),
            eval_upperProf_update_indep4 hMA (by decide) hev_bit4 haS_dead.1 haS_dead.2.1 haS_dead.2.2.1
              (upper_dir_ne_of_notMem (v := v) (hv_lt := hv_lt) rfl (hv.elim (fun h ↦ h ▸ haS_dead.2.2.2.1) (fun h ↦ h ▸ haS_dead.2.2.2.2))),
            eval_upperProf_update_indep4 hMA (by decide) hev_bit4 hfS_dead.1 hfS_dead.2.1 hfS_dead.2.2.1
              (upper_dir_ne_of_notMem (v := v) (hv_lt := hv_lt) rfl (hv.elim (fun h ↦ h ▸ hfS_dead.2.2.2.1) (fun h ↦ h ▸ hfS_dead.2.2.2.2)))])
        (fun a _ haA ↦ by
          have h0 := congrArg (MvPolynomial.eval a) h4B4c1_no_e03
          simp only [map_sub, map_mul, eval_rename,
            eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a (haA 4),
            eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a (haA 4),
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hf01_deg hf01_dead.1 hf01_dead.2.1 hf01_dead.2.2.1 a (haA 4),
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hg01_deg hg01_dead.1 hg01_dead.2.1 hg01_dead.2.2.1 a (haA 4),
            eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) ha111_deg ha111_dead.1 ha111_dead.2.1 ha111_dead.2.2.1 a (haA 4)] at h0
          have h1 : eval (upperProf P a 2) (f01 P) * eval (a ∘ lowerInitSub 2) (g01 P) * eval (a ∘ lowerInitSub 0) B' * eval (upperProf P a 3) (a111_0 P) =
              eval (a ∘ lowerInitSub 2) (f01 P) * eval (a ∘ lowerInitSub 0) A110' *
                (eval (upperProf P a 2) (g01 P) * eval (upperProf P a 3) (f01 P) -
                  eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g01 P)) := by
            have hfac : eval a (lowerA4 (polyFn P) 4) ^ 2 *
                (eval (upperProf P a 2) (f01 P) * eval (a ∘ lowerInitSub 2) (g01 P) * eval (a ∘ lowerInitSub 0) B' * eval (upperProf P a 3) (a111_0 P) -
                 eval (a ∘ lowerInitSub 2) (f01 P) * eval (a ∘ lowerInitSub 0) A110' *
                  (eval (upperProf P a 2) (g01 P) * eval (upperProf P a 3) (f01 P) -
                    eval (upperProf P a 2) (f01 P) * eval (upperProf P a 3) (g01 P))) = 0 := by linear_combination h0
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 (haA 4)))
          have hSr := congrArg (MvPolynomial.eval (upperProf P a 3)) hSrel
          simp only [map_mul] at hSr
          linear_combination -eval (upperProf P a 3) fS * h1 -
            eval (upperProf P a 2) (f01 P) * eval (a ∘ lowerInitSub 2) (g01 P) * eval (a ∘ lowerInitSub 0) B' * hSr)
    rw [pairWronskian_symm, hW_gf, neg_zero]
  exact ⟨hW_K, h4B4c1_no_e03, hW_fg⟩

set_option maxHeartbeats 1200000 in
/-- **Subcase `4B-4c` Steps 2b–2c:** Specializes `w23_3V = 0` on `U₂` vs `U₃` to deduce
`u₃ ∣ A111_0, B', f01, a111_0, g01, A'`, and specializes `w13_3V = 0` on `U₀` vs `U₂` to deduce
`w₀₃ ∤ B'` and `w₀₃ ∤ A'`. -/
private theorem subcase_4B4c_step2b [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf01 : f01 P ≠ 0) (hg01 : g01 P ≠ 0) :
    evalZeroVar u3SubB (evalZeroVar (w3Sub 2) (A111 P)) = 0 ∧
    evalZeroVar u3SubB (pderiv (w3Sub 2) (B111 P)) = 0 ∧
    evalZeroVar u3SubB (f01 P) = 0 ∧
    evalZeroVar u3SubB (a111_0 P) = 0 ∧
    evalZeroVar u3SubB (g01 P) = 0 ∧
    evalZeroVar u3SubB (pderiv (w3Sub 2) (A011 P)) = 0 ∧
    evalZeroVar w03SubB (pderiv (w3Sub 2) (B111 P)) ≠ 0 ∧
    evalZeroVar w03SubB (pderiv (w3Sub 2) (A011 P)) ≠ 0 ∧
    evalZeroVar w13SubB (topASub P) ≠ 0 ∧
    evalZeroVar w13SubB (topBSub P) ≠ 0 := by
  have hMA := hz.cand.multiAffine
  have hf10 := hz.f10_eq_zero
  have hg10 := hz.g10_eq_zero
  obtain ⟨hBA_rel, _⟩ := hz.B'_mul_g01_eq_A'_mul_f01
  obtain ⟨ha111_ne, hA110_y2, hA101_y2⟩ := hz.subcase_4B4c_step1 hf01 hg01
  obtain ⟨hW_K, _, hW_fg⟩ := hz.subcase_4B4c_step2a hf01 hg01
  set A' := pderiv (w3Sub 2) (A011 P)
  set B' := pderiv (w3Sub 2) (B111 P)
  set A110' := pderiv (w3Sub 2) (A110 P)
  set A101' := pderiv (w3Sub 2) (A101 P)
  set A111_0 := evalZeroVar (w3Sub 2) (A111 P)
  set A111_1 := pderiv (w3Sub 2) (A111 P)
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
  have hA110_eq : A110 P = X (w3Sub 2) * A110' := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hz.A110_deg (w3Sub 2)) hA110_y2
  have hA101_eq : A101 P = X (w3Sub 2) * A101' := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hz.A101_deg (w3Sub 2)) hA101_y2
  have hA111_dec : A111 P = A111_0 + X (w3Sub 2) * A111_1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hz.A111_deg (w3Sub 2)); linear_combination h1
  have hA'_ne : A' ≠ 0 := fun h0 ↦ hz.A011_ne (by rw [hA011_eq, h0, mul_zero])
  have hB'_ne : B' ≠ 0 := fun h0 ↦ hz.B111_ne (by rw [hB111_eq, h0, mul_zero])
  have hA111_0_ne : A111_0 ≠ 0 := fun h0 ↦ ha111_ne (by change evalZeroVar w13SubB A111_0 = 0; rw [h0, map_zero])
  have hA'_deg : ∀ v, A'.degreeOf v ≤ 1 := deg_le_one_pd hz.A011_deg _
  have hB'_deg : ∀ v, B'.degreeOf v ≤ 1 := deg_le_one_pd hz.B111_deg _
  have hA111_0_deg : ∀ v, A111_0.degreeOf v ≤ 1 := deg_le_one_ez hz.A111_deg _
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez hB'_deg _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez hA'_deg _
  have hA'_dead : w3Sub 0 ∉ A'.vars ∧ w3Sub 1 ∉ A'.vars ∧ w3Sub 2 ∉ A'.vars ∧ w23SubB ∉ A'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2⟩
  have hB'_dead : w3Sub 0 ∉ B'.vars ∧ w3Sub 1 ∉ B'.vars ∧ w3Sub 2 ∉ B'.vars ∧ w23SubB ∉ B'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2⟩
  have hA111_0_dead : w3Sub 0 ∉ A111_0.vars ∧ w3Sub 1 ∉ A111_0.vars ∧ w3Sub 2 ∉ A111_0.vars ∧ w23SubB ∉ A111_0.vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1, notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1,
     notMem_vars_evalZeroVar _ _, notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2⟩
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hB'_dead.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hA'_dead.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  -- **Step 2b:** Specialize `w23_3V = 0` on `U_2` vs `U_3` → `u_3 ∣ A111_0, B', f01, g01, A', a111_0`!
  have hA_w13_ne : evalZeroVar w13SubB (topASub P) ≠ 0 := by
    intro h0
    have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
    rw [hz.A_eq, hz.A0_eq, hA011_eq, show A' = g01 P + X w13SubB * g11 P by
      have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.A011_deg (w3Sub 2) w13SubB)
      change A' = X w13SubB * g11 P + g01 P at hd; linear_combination hd] at h1
    simp only [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w13SubB), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w13SubB),
      evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w13SubB), evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w13SubB),
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
      evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
      evalZeroVar_eq_self_of_notMem hg01_dead.2.2.2.2, evalZeroVar_eq_self_of_notMem hg01_dead.1] at h1
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
      (mul_ne_zero (MvPolynomial.X_ne_zero _) hg01) h1
  have hB_w13_ne : evalZeroVar w13SubB (topBSub P) ≠ 0 := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq, show B' = f01 P + X w13SubB * f11 P by
      have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.B111_deg (w3Sub 2) w13SubB)
      change B' = X w13SubB * f11 P + f01 P at hd; linear_combination hd]
    simp only [map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w13SubB), evalZeroVar_X_of_ne (by decide : w23SubB ≠ w13SubB),
      evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w13SubB), evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w13SubB),
      evalZeroVar_eq_self_of_notMem hf01_dead.2.2.2.2]
    exact mul_ne_zero (MvPolynomial.X_ne_zero _) (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _)
      (MvPolynomial.X_ne_zero _)) (mul_ne_zero (MvPolynomial.X_ne_zero _) hf01))
  have hA_w23_ne : evalZeroVar w23SubB (topASub P) ≠ 0 := by
    rw [hz.A_eq, hz.A0_eq, hz.A1_eq]
    simp only [map_add, map_mul, evalZeroVar_X_self, zero_mul, zero_add, add_zero,
      evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w23SubB), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w23SubB),
      evalZeroVar_eq_self_of_notMem hz.A101_dead.2.2]
    exact mul_ne_zero (MvPolynomial.X_ne_zero _) (mul_ne_zero (MvPolynomial.X_ne_zero _) hz.A101_ne)
  have hu3_A111_0 : evalZeroVar u3SubB A111_0 = 0 := by
    let G2b := lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 * lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 *
      lowerB4 (polyFn P) 0 * lowerB4 (polyFn P) 1 * lowerB4 (polyFn P) 2 * X e01V * clearedUpperEval4 P 3 B'
    have hG2b : evalZeroVar w23_3V G2b ≠ 0 := by
      have hez_ren (m : Fin 5) (v : NonTop4) (hmv : lowerInitSub m v = w23_3V) (Q : MvPolynomial NonTop4 K) :
          evalZeroVar w23_3V (rename (lowerInitSub m) Q) = rename (lowerInitSub m) (evalZeroVar v Q) := by
        refine MvPolynomial.funext fun g ↦ ?_
        rw [eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar, comp_update_lowerInitSub_eq m w23_3V v hmv.symm]
      simp only [G2b, map_mul, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
        hez_ren 0 w13SubB (by decide), hez_ren 1 w13SubB (by decide), hez_ren 3 w23SubB (by decide),
        evalZeroVar_rename_lower_of_bit_true (by decide : w23_3V.1 2 = true),
        evalZeroVar_X_of_ne (by decide : e01V ≠ w23_3V),
        evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (3 : Fin 5) ≠ 4) (by decide : w23_3V.1 4 = true)
          hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w23_3V.1 3 = false) u hw) hMA]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero 0 hA_w13_ne) (rename_lowerInitSub_ne_zero 1 hA_w13_ne))
        (rename_lowerInitSub_ne_zero 2 (topASub_ne_zero_of_allDeg hz.cand))) (rename_lowerInitSub_ne_zero 3 hA_w23_ne))
        (rename_lowerInitSub_ne_zero 0 hB_w13_ne)) (rename_lowerInitSub_ne_zero 1 hB_w13_ne))
        (rename_lowerInitSub_ne_zero 2 (topBSub_ne_zero_of_allDeg hz.cand))) (MvPolynomial.X_ne_zero _))
        (clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_ne hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1)
    refine evalZeroVar_eq_zero_of_eval_upperProf_bit4_zero hz.cand (by decide : (2 : Fin 5) ≠ 4)
      hA111_0_deg hA111_0_dead.1 hA111_0_dead.2.1 hA111_0_dead.2.2.1 (by decide : w23_3V.1 4 = true)
      u3SubB (by decide) (by decide) G2b hG2b fun a haw haG haA4 ↦ ?_
    simp only [G2b, map_mul, eval_X, mul_ne_zero_iff] at haG
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hA2⟩, hA3⟩, hB0⟩, hB1⟩, hB2⟩, he01⟩, hcl3B⟩ := haG
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      fin_cases m
      · exact hA0
      · exact hA1
      · exact hA2
      · exact hA3
      · exact haA4
    rw [eval_clearedUpperEval4 (by decide : (3 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 a haA4] at hcl3B
    have hZ_ne (m : Fin 5) (hBm : eval a (lowerB4 (polyFn P) m) ≠ 0) : lowerZ P id a m ≠ 0 := by
      unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hBm) (haA m)
    have hZ3_0 : lowerZ P id a 3 = 0 := by
      unfold lowerZ; simp only [Function.comp_id, lowerB4_eq_rename_topBSub hMA, eval_rename, hz.B_eq, hz.B1_eq, map_mul, eval_X,
        show (a ∘ lowerInitSub 3) w23SubB = a w23_3V from congrArg a (by decide), haw, mul_zero, zero_mul, neg_zero, zero_div]
    have hBU2_0 : eval (upperProf P a 2) (topBSub P) = 0 := by
      rw [hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [map_mul, eval_X, ← show upSlot 2 3 = w3Sub 2 by decide,
        upperProf_upSlot P a (by decide : (3 : Fin 5) ≠ 2), hZ3_0, zero_mul, mul_zero]
    have hAU2_eq : eval (upperProf P a 2) (topASub P) =
        lowerZ P id a 0 * a e01V * lowerZ P id a 1 * eval (upperProf P a 2) A111_0 := by
      rw [hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq, hA110_eq, hA101_eq, hA111_dec]
      simp only [map_add, map_mul, eval_X, ← show upSlot 2 0 = w3Sub 0 by decide, ← show upSlot 2 1 = w3Sub 1 by decide,
        ← show upSlot 2 3 = w3Sub 2 by decide, upperProf_upSlot P a (by decide : (0 : Fin 5) ≠ 2),
        upperProf_upSlot P a (by decide : (1 : Fin 5) ≠ 2), upperProf_upSlot P a (by decide : (3 : Fin 5) ≠ 2),
        hZ3_0, upperProf_eq_of_lt_eq P a 2 w23SubB e01V (by decide) (by decide)]; ring
    have hBU3_ne : eval (upperProf P a 3) (topBSub P) ≠ 0 := by
      rw [hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [map_mul, eval_X, ← show upSlot 3 0 = w3Sub 0 by decide, ← show upSlot 3 1 = w3Sub 1 by decide,
        ← show upSlot 3 2 = w3Sub 2 by decide, upperProf_upSlot P a (by decide : (0 : Fin 5) ≠ 3),
        upperProf_upSlot P a (by decide : (1 : Fin 5) ≠ 3), upperProf_upSlot P a (by decide : (2 : Fin 5) ≠ 3),
        upperProf_eq_of_lt_eq P a 3 w23SubB e01V (by decide) (by decide)]
      exact mul_ne_zero (hZ_ne 0 hB0)
        (mul_ne_zero (mul_ne_zero he01 (hZ_ne 1 hB1)) (mul_ne_zero (hZ_ne 2 hB2) (right_ne_zero_of_mul hcl3B)))
    have hcr := cross_upperProf hz.cand a 2 3 haA
    rw [hBU2_0, zero_mul, hAU2_eq] at hcr
    have h1 := (mul_eq_zero.mp hcr.symm).resolve_left hBU3_ne
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero (hZ_ne 0 hB0) he01) (hZ_ne 1 hB1))
  -- Propagate `u_3 ∣ A111_0` to `B', f01, g01, A', a111_0`!
  have hu3_B' : evalZeroVar u3SubB B' = 0 :=
    evalZeroVar_eq_zero_of_pairWronskian_zero_right (hB'_deg u3SubB) (hA111_0_deg u3SubB) hA111_0_ne hu3_A111_0
      (hW_K u3SubB (Or.inr (Or.inr rfl)))
  have hu3_f01 : evalZeroVar u3SubB (f01 P) = 0 := by
    change evalZeroVar u3SubB (evalZeroVar w13SubB B') = 0
    rw [evalZeroVar_comm, hu3_B', map_zero]
  have hu3_a111 : evalZeroVar u3SubB (a111_0 P) = 0 := by
    change evalZeroVar u3SubB (evalZeroVar w13SubB A111_0) = 0
    rw [evalZeroVar_comm, hu3_A111_0, map_zero]
  have hu3_g01 : evalZeroVar u3SubB (g01 P) = 0 :=
    evalZeroVar_eq_zero_of_pairWronskian_zero_left (hg01_deg u3SubB) (hf01_deg u3SubB) hf01 hu3_f01
      (by rw [pairWronskian_symm, hW_fg u3SubB (Or.inl rfl), neg_zero])
  have hu3_A' : evalZeroVar u3SubB A' = 0 := by
    have hB'u := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hB'_deg u3SubB) hu3_B'
    have hf01u := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf01_deg u3SubB) hu3_f01
    have hg01u := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg01_deg u3SubB) hu3_g01
    have hf01_u_ne : pderiv u3SubB (f01 P) ≠ 0 := fun h0 ↦ hf01 (by rw [hf01u, h0, mul_zero])
    have h1 := hBA_rel; rw [hB'u, hf01u, hg01u] at h1
    have hfac : X u3SubB * (X u3SubB * pderiv u3SubB B' * pderiv u3SubB (g01 P) - A' * pderiv u3SubB (f01 P)) = 0 := by
      linear_combination h1
    have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (MvPolynomial.X_ne_zero u3SubB))
    have h3 := congrArg (evalZeroVar u3SubB) h2
    simp only [map_mul, evalZeroVar_X_self, zero_mul,
      evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hf01_deg u3SubB))] at h3
    exact (mul_eq_zero.mp h3.symm).resolve_right hf01_u_ne
  -- **Step 2c:** Specialize `w13_3V = 0` on `U_0` vs `U_2` → `w03 ∤ B'` and `w03 ∤ A'`!
  have hw03_nB' : evalZeroVar w03SubB B' ≠ 0 := by
    intro hw03_B'
    have hB_w03 : evalZeroVar w03SubB (topBSub P) = 0 := by
      rw [hz.B_eq, hz.B1_eq, hB111_eq]; simp only [map_mul, hw03_B', mul_zero]
    have hA_w03_ne : evalZeroVar w03SubB (topASub P) ≠ 0 := fun hA_w03 ↦
      not_X_dvd_of_allDeg hz.cand w03SubB
        (Q₁ := pderiv w03SubB (topASub P)) (Q₂ := pderiv w03SubB (topBSub P))
        (eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topASub_le_one hMA w03SubB) hA_w03)
        (eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topBSub_le_one hMA w03SubB) hB_w03)
    -- Nonempty open subset of `{w13_3V = 0}` where `A(L_m) ≠ 0` (`∀ m`), `B(L_1), B(L_2), B(L_3) ≠ 0`, `e01, e12 ≠ 0`, `B'(U_0), A'(U_2) ≠ 0`!
    let G2c := lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 * lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 *
      lowerB4 (polyFn P) 1 * lowerB4 (polyFn P) 2 * lowerB4 (polyFn P) 3 *
      X e01V * X e12V * clearedUpperEval4 P 0 B' * clearedUpperEval4 P 2 A'
    have hG2c : evalZeroVar w13_3V G2c ≠ 0 := by
      have hez_ren (m : Fin 5) (v : NonTop4) (hmv : lowerInitSub m v = w13_3V) (Q : MvPolynomial NonTop4 K) :
          evalZeroVar w13_3V (rename (lowerInitSub m) Q) = rename (lowerInitSub m) (evalZeroVar v Q) := by
        refine MvPolynomial.funext fun g ↦ ?_
        rw [eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar, comp_update_lowerInitSub_eq m w13_3V v hmv.symm]
      simp only [G2c, map_mul, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
        hez_ren 0 w03SubB (by decide), hez_ren 2 w13SubB (by decide), hez_ren 3 w13SubB (by decide),
        evalZeroVar_rename_lower_of_bit_true (by decide : w13_3V.1 1 = true),
        evalZeroVar_rename_lower_of_bit_true (by decide : w13_3V.1 4 = true),
        evalZeroVar_X_of_ne (by decide : e01V ≠ w13_3V), evalZeroVar_X_of_ne (by decide : e12V ≠ w13_3V),
        evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (0 : Fin 5) ≠ 4) (by decide : w13_3V.1 4 = true)
          hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w13_3V.1 0 = false) u hw) hMA,
        evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (2 : Fin 5) ≠ 4) (by decide : w13_3V.1 4 = true)
          hA'_deg hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w13_3V.1 2 = false) u hw) hMA]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hA_w03_ne)
          (rename_lowerInitSub_ne_zero 1 (topASub_ne_zero_of_allDeg hz.cand))) (rename_lowerInitSub_ne_zero 2 hA_w13_ne))
          (rename_lowerInitSub_ne_zero 3 hA_w13_ne)) (rename_lowerInitSub_ne_zero 4 (topASub_ne_zero_of_allDeg hz.cand)))
          (rename_lowerInitSub_ne_zero 1 (topBSub_ne_zero_of_allDeg hz.cand))) (rename_lowerInitSub_ne_zero 2 hB_w13_ne))
          (rename_lowerInitSub_ne_zero 3 hB_w13_ne)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
          (clearedUpperEval4_ne_zero hz.cand (by decide : (0 : Fin 5) ≠ 4) hB'_deg hB'_ne hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1))
          (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hA'_deg hA'_ne hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1)
    obtain ⟨a0, ha0⟩ : ∃ a0 : InitialData 4 K, eval a0 (evalZeroVar w13_3V G2c) ≠ 0 := by
      by_contra hall; push Not at hall; exact hG2c (funext_zero_of_eval_zero hall)
    rw [eval_evalZeroVar] at ha0
    set a := update a0 w13_3V 0
    have haw : a w13_3V = 0 := update_self w13_3V 0 a0
    simp only [G2c, map_mul, eval_X, mul_ne_zero_iff] at ha0
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hA2⟩, hA3⟩, hA4⟩, hB1⟩, hB2⟩, hB3⟩, he01⟩, he12⟩, hcl0B⟩, hcl2A⟩ := ha0
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      fin_cases m
      · exact hA0
      · exact hA1
      · exact hA2
      · exact hA3
      · exact hA4
    rw [eval_clearedUpperEval4 (by decide : (0 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 a hA4] at hcl0B
    rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hA'_deg hA'_dead.1 hA'_dead.2.1 hA'_dead.2.2.1 a hA4] at hcl2A
    have hZ_ne (m : Fin 5) (hBm : eval a (lowerB4 (polyFn P) m) ≠ 0) : lowerZ P id a m ≠ 0 := by
      unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr hBm) (haA m)
    have hZ0_0 : lowerZ P id a 0 = 0 := by
      unfold lowerZ; simp only [Function.comp_id, lowerB4_eq_rename_topBSub hMA, eval_rename]
      have hB0 : eval (a ∘ lowerInitSub 0) (topBSub P) = 0 := by
        rw [eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topBSub_le_one hMA w03SubB) hB_w03, map_mul, eval_X,
          show (a ∘ lowerInitSub 0) w03SubB = a w13_3V from congrArg a (by decide), haw, zero_mul]
      rw [hB0, neg_zero, zero_div]
    have hBU2_0 : eval (upperProf P a 2) (topBSub P) = 0 := by
      rw [hz.B_eq, map_mul, eval_X, ← show upSlot 2 0 = w3Sub 0 by decide, upperProf_upSlot P a (by decide), hZ0_0, zero_mul]
    have hAU2_ne : eval (upperProf P a 2) (topASub P) ≠ 0 := by
      rw [hz.A_eq, hz.A0_eq, hA011_eq]
      simp only [map_add, map_mul, eval_X, ← show upSlot 2 0 = w3Sub 0 by decide, ← show upSlot 2 1 = w3Sub 1 by decide,
        ← show upSlot 2 3 = w3Sub 2 by decide, upperProf_upSlot P a (by decide : (0 : Fin 5) ≠ 2),
        upperProf_upSlot P a (by decide : (1 : Fin 5) ≠ 2), upperProf_upSlot P a (by decide : (3 : Fin 5) ≠ 2),
        hZ0_0, zero_mul, add_zero, upperProf_eq_of_lt_eq P a 2 w23SubB e01V (by decide) (by decide)]
      exact mul_ne_zero (mul_ne_zero he01 (hZ_ne 1 hB1)) (mul_ne_zero (hZ_ne 3 hB3) (right_ne_zero_of_mul hcl2A))
    have hBU0_ne : eval (upperProf P a 0) (topBSub P) ≠ 0 := by
      rw [hz.B_eq, hz.B1_eq, hB111_eq]
      simp only [map_mul, eval_X, ← show upSlot 0 1 = w3Sub 0 by decide, ← show upSlot 0 2 = w3Sub 1 by decide,
        ← show upSlot 0 3 = w3Sub 2 by decide, upperProf_upSlot P a (by decide : (1 : Fin 5) ≠ 0),
        upperProf_upSlot P a (by decide : (2 : Fin 5) ≠ 0), upperProf_upSlot P a (by decide : (3 : Fin 5) ≠ 0),
        upperProf_eq_of_lt_eq P a 0 w23SubB e12V (by decide) (by decide)]
      exact mul_ne_zero (hZ_ne 1 hB1)
        (mul_ne_zero (mul_ne_zero he12 (hZ_ne 2 hB2)) (mul_ne_zero (hZ_ne 3 hB3) (right_ne_zero_of_mul hcl0B)))
    have hcr := cross_upperProf hz.cand a 0 2 haA
    rw [hBU2_0, zero_mul] at hcr
    exact mul_ne_zero hBU0_ne hAU2_ne hcr
  have hw03_nA' : evalZeroVar w03SubB A' ≠ 0 := by
    intro hw03_A'
    have hw03_g01 : evalZeroVar w03SubB (g01 P) = 0 := by
      change evalZeroVar w03SubB (evalZeroVar w13SubB A') = 0; rw [evalZeroVar_comm, hw03_A', map_zero]
    have hw03_f01 : evalZeroVar w03SubB (f01 P) = 0 :=
      evalZeroVar_eq_zero_of_pairWronskian_zero_right (hf01_deg w03SubB) (hg01_deg w03SubB) hg01 hw03_g01
        (hW_fg w03SubB (Or.inr rfl))
    have hA'w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hA'_deg w03SubB) hw03_A'
    have hf01w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf01_deg w03SubB) hw03_f01
    have hg01w := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg01_deg w03SubB) hw03_g01
    have hg01_w_ne : pderiv w03SubB (g01 P) ≠ 0 := fun h0 ↦ hg01 (by rw [hg01w, h0, mul_zero])
    have h1 := hBA_rel; rw [hA'w, hf01w, hg01w] at h1
    have hfac : X w03SubB * (B' * pderiv w03SubB (g01 P) - X w03SubB * pderiv w03SubB A' * pderiv w03SubB (f01 P)) = 0 := by
      linear_combination h1
    have h2 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (MvPolynomial.X_ne_zero w03SubB))
    have h3 := congrArg (evalZeroVar w03SubB) h2
    simp only [map_mul, evalZeroVar_X_self, zero_mul,
      evalZeroVar_eq_self_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (hg01_deg w03SubB))] at h3
    exact hw03_nB' ((mul_eq_zero.mp h3).resolve_right hg01_w_ne)
  exact ⟨hu3_A111_0, hu3_B', hu3_f01, hu3_a111, hu3_g01, hu3_A', hw03_nB', hw03_nA', hA_w13_ne, hB_w13_ne⟩

set_option maxHeartbeats 1200000 in
/-- **Subcase `4B-4c` Steps 2a–2d complete (`f₀₁ ≠ 0, g₀₁ ≠ 0 → False`):**
Pure-specialization Round-4 proof (arbitrary characteristic, `[Field K] [Infinite K]`). -/
theorem subcase_4B4c_kill [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P)
    (hf01 : f01 P ≠ 0) (hg01 : g01 P ≠ 0) : False := by
  have hMA := hz.cand.multiAffine
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg hz.cand)
  have hf10 := hz.f10_eq_zero
  have hg10 := hz.g10_eq_zero
  obtain ⟨ha111_ne, hA110_y2, hA101_y2⟩ := hz.subcase_4B4c_step1 hf01 hg01
  obtain ⟨_, h4B4c1_no_e03, _⟩ := hz.subcase_4B4c_step2a hf01 hg01
  obtain ⟨hu3_A111_0, hu3_B', hu3_f01, hu3_a111, hu3_g01, hu3_A', hw03_nB', hw03_nA', hA_w13_ne, hB_w13_ne⟩ :=
    hz.subcase_4B4c_step2b hf01 hg01
  set A' := pderiv (w3Sub 2) (A011 P)
  set B' := pderiv (w3Sub 2) (B111 P)
  set A110' := pderiv (w3Sub 2) (A110 P)
  set A101' := pderiv (w3Sub 2) (A101 P)
  set A111_0 := evalZeroVar (w3Sub 2) (A111 P)
  set A111_1 := pderiv (w3Sub 2) (A111 P)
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
  have hA110_eq : A110 P = X (w3Sub 2) * A110' := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hz.A110_deg (w3Sub 2)) hA110_y2
  have hA101_eq : A101 P = X (w3Sub 2) * A101' := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hz.A101_deg (w3Sub 2)) hA101_y2
  have hA111_dec : A111 P = A111_0 + X (w3Sub 2) * A111_1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hz.A111_deg (w3Sub 2)); linear_combination h1
  have hA'_ne : A' ≠ 0 := fun h0 ↦ hz.A011_ne (by rw [hA011_eq, h0, mul_zero])
  have hB'_ne : B' ≠ 0 := fun h0 ↦ hz.B111_ne (by rw [hB111_eq, h0, mul_zero])
  have hA110'_ne : A110' ≠ 0 := fun h0 ↦ hz.A110_ne (by rw [hA110_eq, h0, mul_zero])
  have hA'_deg : ∀ v, A'.degreeOf v ≤ 1 := deg_le_one_pd hz.A011_deg _
  have hB'_deg : ∀ v, B'.degreeOf v ≤ 1 := deg_le_one_pd hz.B111_deg _
  have hA110'_deg : ∀ v, A110'.degreeOf v ≤ 1 := deg_le_one_pd hz.A110_deg _
  have hA101'_deg : ∀ v, A101'.degreeOf v ≤ 1 := deg_le_one_pd hz.A101_deg _
  have hA111_0_deg : ∀ v, A111_0.degreeOf v ≤ 1 := deg_le_one_ez hz.A111_deg _
  have hA111_1_deg : ∀ v, A111_1.degreeOf v ≤ 1 := deg_le_one_pd hz.A111_deg _
  have hf01_deg : ∀ v, (f01 P).degreeOf v ≤ 1 := deg_le_one_ez hB'_deg _
  have hg01_deg : ∀ v, (g01 P).degreeOf v ≤ 1 := deg_le_one_ez hA'_deg _
  have ha111_deg : ∀ v, (a111_0 P).degreeOf v ≤ 1 := deg_le_one_ez hA111_0_deg _
  have hA'_dead : w3Sub 0 ∉ A'.vars ∧ w3Sub 1 ∉ A'.vars ∧ w3Sub 2 ∉ A'.vars ∧ w23SubB ∉ A'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A011_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A011_dead.2.2⟩
  have hB'_dead : w3Sub 0 ∉ B'.vars ∧ w3Sub 1 ∉ B'.vars ∧ w3Sub 2 ∉ B'.vars ∧ w23SubB ∉ B'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.B111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.B111_dead.2.2⟩
  have hA110'_dead : w3Sub 0 ∉ A110'.vars ∧ w3Sub 1 ∉ A110'.vars ∧ w3Sub 2 ∉ A110'.vars ∧ w23SubB ∉ A110'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A110_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A110_dead.2.2⟩
  have hA101'_dead : w3Sub 0 ∉ A101'.vars ∧ w3Sub 1 ∉ A101'.vars ∧ w3Sub 2 ∉ A101'.vars ∧ w23SubB ∉ A101'.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A101_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A101_dead.2.2⟩
  have hA111_0_dead : w3Sub 0 ∉ A111_0.vars ∧ w3Sub 1 ∉ A111_0.vars ∧ w3Sub 2 ∉ A111_0.vars ∧ w23SubB ∉ A111_0.vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.1, notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.1,
     notMem_vars_evalZeroVar _ _, notMem_vars_ez_of_notMem _ _ _ hz.A111_dead.2.2⟩
  have hA111_1_dead : w3Sub 0 ∉ A111_1.vars ∧ w3Sub 1 ∉ A111_1.vars ∧ w3Sub 2 ∉ A111_1.vars ∧ w23SubB ∉ A111_1.vars :=
    ⟨notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.1, notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.1,
     notMem_vars_pderiv_of_degreeOf_le_one (hz.A111_deg (w3Sub 2)), notMem_vars_pd_of_notMem _ _ _ hz.A111_dead.2.2⟩
  have hf01_dead : w3Sub 0 ∉ (f01 P).vars ∧ w3Sub 1 ∉ (f01 P).vars ∧ w3Sub 2 ∉ (f01 P).vars ∧ w23SubB ∉ (f01 P).vars ∧ w13SubB ∉ (f01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hB'_dead.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hB'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have hg01_dead : w3Sub 0 ∉ (g01 P).vars ∧ w3Sub 1 ∉ (g01 P).vars ∧ w3Sub 2 ∉ (g01 P).vars ∧ w23SubB ∉ (g01 P).vars ∧ w13SubB ∉ (g01 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hA'_dead.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hA'_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  have ha111_dead : w3Sub 0 ∉ (a111_0 P).vars ∧ w3Sub 1 ∉ (a111_0 P).vars ∧ w3Sub 2 ∉ (a111_0 P).vars ∧ w23SubB ∉ (a111_0 P).vars ∧ w13SubB ∉ (a111_0 P).vars :=
    ⟨notMem_vars_ez_of_notMem _ _ _ hA111_0_dead.1, notMem_vars_ez_of_notMem _ _ _ hA111_0_dead.2.1,
     notMem_vars_ez_of_notMem _ _ _ hA111_0_dead.2.2.1, notMem_vars_ez_of_notMem _ _ _ hA111_0_dead.2.2.2, notMem_vars_evalZeroVar _ _⟩
  -- **Step 2d:** Specialize `w13_3V = 0` on `U_1` vs `U_2`, clear `e02V` + `A(L_4)` into exact polynomial identities `(††_0)` and `(††_1)`,
  -- and close BOTH Case A (`u_3 ∣ A110'`) and Case B (`u_3 ∤ A110'`, setting `e12V = 0` directly in polynomial `(††_1)`)!
  have hA_w03_ne : evalZeroVar w03SubB (topASub P) ≠ 0 := by
    intro h0
    have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
    rw [hz.A_eq, hz.A0_eq, hA011_eq] at h1
    simp only [map_zero, map_add, map_mul, evalZeroVar_X_self, zero_mul, add_zero,
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w03SubB), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w03SubB),
      evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w03SubB), evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w03SubB),
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 0), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
      evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
      evalZeroVar_eq_self_of_notMem (notMem_vars_ez_of_notMem _ _ _ hA'_dead.1)] at h1
    exact mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
      (mul_ne_zero (MvPolynomial.X_ne_zero _) hw03_nA') h1
  have hB_w03_ne : evalZeroVar w03SubB (topBSub P) ≠ 0 := by
    rw [hz.B_eq, hz.B1_eq, hB111_eq]
    simp only [map_mul, evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w03SubB),
      evalZeroVar_X_of_ne (by decide : w23SubB ≠ w03SubB), evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w03SubB),
      evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w03SubB)]
    exact mul_ne_zero (MvPolynomial.X_ne_zero _) (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _)
      (MvPolynomial.X_ne_zero _)) (mul_ne_zero (MvPolynomial.X_ne_zero _) hw03_nB'))
  have hdd_polys :
      evalZeroVar w13_3V (rename (lowerInitSub 2) (g01 P) * clearedUpperEval4 P 1 (evalZeroVar u3SubB A110') -
        rename (lowerInitSub 2) (f01 P) * clearedUpperEval4 P 1 (evalZeroVar u3SubB A101')) = 0 ∧
      evalZeroVar w13_3V (rename (lowerInitSub 2) (evalZeroVar w13SubB (A1 P)) * clearedUpperEval4 P 1 (evalZeroVar u3SubB A110') -
        X w0V * X e12V * X e23V * rename (lowerInitSub 2) (f01 P) * clearedUpperEval4 P 1 (evalZeroVar u3SubB A111_1)) = 0 := by
    -- First prove both evaluated at every `a` with `a w13_3V = 0` and `eval a G2d ≠ 0` by varying `e02V`!
    let G2d := lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 * lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 *
      lowerB4 (polyFn P) 0 * lowerB4 (polyFn P) 1 * lowerB4 (polyFn P) 3 *
      X e01V * X w0V * X e12V * X e23V * clearedUpperEval4 P 2 B'
    have hG2d : evalZeroVar w13_3V G2d ≠ 0 := by
      have hez_ren (m : Fin 5) (v : NonTop4) (hmv : lowerInitSub m v = w13_3V) (Q : MvPolynomial NonTop4 K) :
          evalZeroVar w13_3V (rename (lowerInitSub m) Q) = rename (lowerInitSub m) (evalZeroVar v Q) := by
        refine MvPolynomial.funext fun g ↦ ?_
        rw [eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar, comp_update_lowerInitSub_eq m w13_3V v hmv.symm]
      simp only [G2d, map_mul, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
        hez_ren 0 w03SubB (by decide), hez_ren 2 w13SubB (by decide), hez_ren 3 w13SubB (by decide),
        evalZeroVar_rename_lower_of_bit_true (by decide : w13_3V.1 1 = true),
        evalZeroVar_rename_lower_of_bit_true (by decide : w13_3V.1 4 = true),
        evalZeroVar_X_of_ne (by decide : e01V ≠ w13_3V), evalZeroVar_X_of_ne (by decide : w0V ≠ w13_3V),
        evalZeroVar_X_of_ne (by decide : e12V ≠ w13_3V), evalZeroVar_X_of_ne (by decide : e23V ≠ w13_3V),
        evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (2 : Fin 5) ≠ 4) (by decide : w13_3V.1 4 = true)
          hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1
          (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w13_3V.1 2 = false) u hw) hMA]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hA_w03_ne)
          (rename_lowerInitSub_ne_zero 1 (topASub_ne_zero_of_allDeg hz.cand))) (rename_lowerInitSub_ne_zero 2 hA_w13_ne))
          (rename_lowerInitSub_ne_zero 3 hA_w13_ne)) (rename_lowerInitSub_ne_zero 4 (topASub_ne_zero_of_allDeg hz.cand)))
          (rename_lowerInitSub_ne_zero 0 hB_w03_ne)) (rename_lowerInitSub_ne_zero 1 (topBSub_ne_zero_of_allDeg hz.cand)))
          (rename_lowerInitSub_ne_zero 3 hB_w13_ne)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
          (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
          (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hB'_deg hB'_ne hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1)
    have hpt (a : InitialData 4 K) (haw : a w13_3V = 0) (haG : eval a G2d ≠ 0) :
        (eval (a ∘ lowerInitSub 2) (g01 P) * eval (upperProf P a 1) (evalZeroVar u3SubB A110') -
          eval (a ∘ lowerInitSub 2) (f01 P) * eval (upperProf P a 1) (evalZeroVar u3SubB A101') = 0) ∧
        (eval (a ∘ lowerInitSub 2) (evalZeroVar w13SubB (A1 P)) * eval (upperProf P a 1) (evalZeroVar u3SubB A110') -
          a w0V * a e12V * a e23V * eval (a ∘ lowerInitSub 2) (f01 P) * eval (upperProf P a 1) (evalZeroVar u3SubB A111_1) = 0) := by
      simp only [G2d, map_mul, eval_X, mul_ne_zero_iff] at haG
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hA2⟩, hA3⟩, hA4⟩, hB0⟩, hB1⟩, hB3⟩, he01⟩, hw0⟩, he12⟩, he23⟩, hcl2B⟩ := haG
      -- Build univariate polynomial `Q_e02(t)` for `t = e02V`!
      set f01_L2 := eval (a ∘ lowerInitSub 2) (f01 P)
      set g01_L2 := eval (a ∘ lowerInitSub 2) (g01 P)
      set A1_w0_L2 := eval (a ∘ lowerInitSub 2) (evalZeroVar w13SubB (A1 P))
      set A110p_u0 := eval (upperProf P a 1) (evalZeroVar u3SubB A110')
      set A101p_u0 := eval (upperProf P a 1) (evalZeroVar u3SubB A101')
      set A111_1_u0 := eval (upperProf P a 1) (evalZeroVar u3SubB A111_1)
      let pAL2 : Polynomial K := Polynomial.C (a w0V * a e12V * a e23V * g01_L2) + Polynomial.C A1_w0_L2 * Polynomial.X
      let pBL2 : Polynomial K := Polynomial.C (a w0V * a e12V * a e23V * f01_L2) * Polynomial.X
      let pAL0 : Polynomial K := MvPolynomial.aeval (fun w ↦ if w = e02V then Polynomial.X else Polynomial.C (a w)) (lowerA4 (polyFn P) 0)
      let pBL0 : Polynomial K := MvPolynomial.aeval (fun w ↦ if w = e02V then Polynomial.X else Polynomial.C (a w)) (lowerB4 (polyFn P) 0)
      let pQ : Polynomial K := pAL0 * pBL0 * pAL2
      have hAL2_ev (t : K) : eval (update a e02V t) (lowerA4 (polyFn P) 2) = pAL2.eval t := by
        have hcomp : update a e02V t ∘ lowerInitSub 2 = update (update (a ∘ lowerInitSub 2) w13SubB 0) (w3Sub 0) t := by
          rw [comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) (by decide)]
          congr 1; ext u; by_cases hu : u = w13SubB
          · subst hu; rw [update_self]; exact (congrArg a (by decide : lowerInitSub 2 w13SubB = w13_3V)).trans haw
          · rw [Function.update_of_ne hu]
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp, hz.A_eq, hz.A0_eq, hA011_eq,
          show A' = g01 P + X w13SubB * g11 P by
            have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.A011_deg (w3Sub 2) w13SubB)
            change A' = X w13SubB * g11 P + g01 P at hd; linear_combination hd]
        simp only [pAL2, map_add, map_mul, eval_X, update_self,
          Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
          Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), Function.update_of_ne (by decide : w13SubB ≠ w3Sub 0),
          Function.update_of_ne (by decide : w23SubB ≠ w13SubB), Function.update_of_ne (by decide : w3Sub 1 ≠ w13SubB),
          Function.update_of_ne (by decide : w3Sub 2 ≠ w13SubB), zero_mul, add_zero,
          eval_update_of_notMem hg01_dead.1, eval_update_of_notMem hg01_dead.2.2.2.2,
          eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))),
          ← eval_evalZeroVar,
          show (a ∘ lowerInitSub 2) w23SubB = a w0V from congrArg a (by decide),
          show (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V from congrArg a (by decide),
          show (a ∘ lowerInitSub 2) (w3Sub 2) = a e23V from congrArg a (by decide),
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [g01_L2, A1_w0_L2]; ring
      have hBL2_ev (t : K) : eval (update a e02V t) (lowerB4 (polyFn P) 2) = pBL2.eval t := by
        have hcomp : update a e02V t ∘ lowerInitSub 2 = update (update (a ∘ lowerInitSub 2) w13SubB 0) (w3Sub 0) t := by
          rw [comp_update_lowerInitSub_eq 2 e02V (w3Sub 0) (by decide)]
          congr 1; ext u; by_cases hu : u = w13SubB
          · subst hu; rw [update_self]; exact (congrArg a (by decide : lowerInitSub 2 w13SubB = w13_3V)).trans haw
          · rw [Function.update_of_ne hu]
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp, hz.B_eq, hz.B1_eq, hB111_eq,
          show B' = f01 P + X w13SubB * f11 P by
            have hd := eq_X_mul_pderiv_add_evalZeroVar (deg_le_one_pd hz.B111_deg (w3Sub 2) w13SubB)
            change B' = X w13SubB * f11 P + f01 P at hd; linear_combination hd]
        simp only [pBL2, map_add, map_mul, eval_X, update_self,
          Function.update_of_ne (by decide : w23SubB ≠ w3Sub 0), Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
          Function.update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), Function.update_of_ne (by decide : w13SubB ≠ w3Sub 0),
          Function.update_of_ne (by decide : w23SubB ≠ w13SubB), Function.update_of_ne (by decide : w3Sub 1 ≠ w13SubB),
          Function.update_of_ne (by decide : w3Sub 2 ≠ w13SubB), zero_mul, add_zero,
          eval_update_of_notMem hf01_dead.1, eval_update_of_notMem hf01_dead.2.2.2.2,
          show (a ∘ lowerInitSub 2) w23SubB = a w0V from congrArg a (by decide),
          show (a ∘ lowerInitSub 2) (w3Sub 1) = a e12V from congrArg a (by decide),
          show (a ∘ lowerInitSub 2) (w3Sub 2) = a e23V from congrArg a (by decide),
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        dsimp only [f01_L2]; ring
      have hpQ_ne : pQ ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun p : Polynomial K ↦ p.eval (a e02V)) h0
        simp only [pQ, pAL0, pBL0, Polynomial.eval_mul, Polynomial.eval_zero, eval_aeval_update, ← hAL2_ev, update_eq_self] at hev
        exact mul_ne_zero (mul_ne_zero hA0 hB0) hA2 hev
      let P_e : Polynomial K := Polynomial.X * pAL2 * Polynomial.C A110p_u0 - pBL2 * Polynomial.C A101p_u0 -
        Polynomial.X * pBL2 * Polynomial.C A111_1_u0
      have hPe0 : P_e = 0 := poly_eq_zero_of_eval_zero_outside_poly P_e pQ hpQ_ne fun t ht ↦ by
        simp only [pQ, pAL0, pBL0, Polynomial.eval_mul, eval_aeval_update, ← hAL2_ev, mul_ne_zero_iff] at ht
        obtain ⟨⟨htA0, htB0⟩, htA2⟩ := ht
        let at_ : InitialData 4 K := update a e02V t
        have hat_w : at_ w13_3V = 0 := by dsimp only [at_]; rw [Function.update_of_ne (by decide : w13_3V ≠ e02V)]; exact haw
        have hat_A : ∀ m : Fin 5, eval at_ (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
          rcases (by decide : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) m with rfl | rfl | rfl | rfl | rfl
          · exact htA0
          · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 1 (by decide : e02V.1 1 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hA1
          · exact htA2
          · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hA3
          · dsimp only [at_]; rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lower_of_bit_true 4 (by decide : e02V.1 4 = true)]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hA4
        have hZ0_ne : lowerZ P id at_ 0 ≠ 0 := by unfold lowerZ; simp only [Function.comp_id]; exact div_ne_zero (neg_ne_zero.mpr htB0) htA0
        have hZ1_ne : lowerZ P id at_ 1 ≠ 0 := by
          dsimp only [at_]; unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename,
            comp_update_lower_of_bit_true 1 (by decide : e02V.1 1 = true)]
          exact div_ne_zero (neg_ne_zero.mpr (by simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hB1))
            (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hA1)
        have hZ3_ne : lowerZ P id at_ 3 ≠ 0 := by
          dsimp only [at_]; unfold lowerZ; simp only [Function.comp_id, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename,
            comp_update_lower_of_bit_true 3 (by decide : e02V.1 3 = true)]
          exact div_ne_zero (neg_ne_zero.mpr (by simpa [lowerB4_eq_rename_topBSub hMA, eval_rename] using hB3))
            (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using hA3)
        have hZ2_t : lowerZ P id at_ 2 = -pBL2.eval t / pAL2.eval t := by
          dsimp only [at_]; unfold lowerZ; simp only [Function.comp_id, hAL2_ev, hBL2_ev]
        have hU1_u3 : upperProf P at_ 1 u3SubB = 0 := by
          rw [upperProf_eq_of_lt_eq P at_ 1 u3SubB w13_3V (by decide) (by decide), hat_w]
        have hU1_w23 : upperProf P at_ 1 w23SubB = t := by
          dsimp only [at_]; rw [upperProf_eq_of_lt_eq P _ 1 w23SubB e02V (by decide) (by decide), update_self]
        have hU1_ez (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
            (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars ∧ w23SubB ∉ Q.vars) :
            eval (upperProf P at_ 1) Q = eval (upperProf P a 1) (evalZeroVar u3SubB Q) := by
          conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd u3SubB)]
          rw [map_add, map_mul, eval_X, hU1_u3, zero_mul, zero_add]
          exact eval_upperProf_update_indep4 hMA (by decide) (by decide : e02V.1 4 = true)
            (notMem_vars_ez_of_notMem _ _ _ hQ.1) (notMem_vars_ez_of_notMem _ _ _ hQ.2.1)
            (notMem_vars_ez_of_notMem _ _ _ hQ.2.2.1)
            (upper_dir_ne_of_notMem (v := w23SubB) (hv_lt := by decide) (by decide) (notMem_vars_ez_of_notMem _ _ _ hQ.2.2.2)) a t
        have hBU1_0 : eval (upperProf P at_ 1) (topBSub P) = 0 := by
          rw [hz.B_eq, hz.B1_eq, hB111_eq]
          simp only [map_mul, hU1_ez B' hB'_deg hB'_dead, hu3_B', map_zero, mul_zero]
        have hBU2_ne : eval (upperProf P at_ 2) (topBSub P) ≠ 0 := by
          rw [hz.B_eq, hz.B1_eq, hB111_eq]
          simp only [map_mul, eval_X, ← show upSlot 2 0 = w3Sub 0 by decide, ← show upSlot 2 1 = w3Sub 1 by decide,
            ← show upSlot 2 3 = w3Sub 2 by decide, upperProf_upSlot P at_ (by decide : (0 : Fin 5) ≠ 2),
            upperProf_upSlot P at_ (by decide : (1 : Fin 5) ≠ 2), upperProf_upSlot P at_ (by decide : (3 : Fin 5) ≠ 2),
            upperProf_eq_of_lt_eq P at_ 2 w23SubB e01V (by decide) (by decide)]
          have hat_e01 : at_ e01V = a e01V := by dsimp only [at_]; exact Function.update_of_ne (by decide : e01V ≠ e02V) t a
          have hU2_B' : eval (upperProf P at_ 2) B' = eval (upperProf P a 2) B' :=
            eval_upperProf_update_indep4 hMA (by decide) (by decide : e02V.1 4 = true) hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1
              (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e02V.1 2 = false) u hw) a t
          rw [hat_e01, hU2_B']
          rw [eval_clearedUpperEval4 (by decide : (2 : Fin 5) ≠ 4) hB'_deg hB'_dead.1 hB'_dead.2.1 hB'_dead.2.2.1 a hA4] at hcl2B
          exact mul_ne_zero hZ0_ne (mul_ne_zero (mul_ne_zero he01 hZ1_ne) (mul_ne_zero hZ3_ne (right_ne_zero_of_mul hcl2B)))
        have hcr := cross_upperProf hz.cand at_ 1 2 hat_A
        rw [hBU1_0, zero_mul] at hcr
        have hAU1_0 := (mul_eq_zero.mp hcr.symm).resolve_left hBU2_ne
        rw [hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq, hA110_eq, hA101_eq, hA111_dec] at hAU1_0
        simp only [map_add, map_mul, eval_X, ← show upSlot 1 0 = w3Sub 0 by decide, ← show upSlot 1 2 = w3Sub 1 by decide,
          ← show upSlot 1 3 = w3Sub 2 by decide, upperProf_upSlot P at_ (by decide : (0 : Fin 5) ≠ 1),
          upperProf_upSlot P at_ (by decide : (2 : Fin 5) ≠ 1), upperProf_upSlot P at_ (by decide : (3 : Fin 5) ≠ 1),
          hU1_w23, hU1_ez A' hA'_deg hA'_dead, hu3_A', hU1_ez A111_0 hA111_0_deg hA111_0_dead, hu3_A111_0,
          hU1_ez A110' hA110'_deg hA110'_dead, hU1_ez A101' hA101'_deg hA101'_dead, hU1_ez A111_1 hA111_1_deg hA111_1_dead,
          map_zero, mul_zero, zero_add, hZ2_t] at hAU1_0
        have hfac : lowerZ P id at_ 0 * lowerZ P id at_ 3 *
            (t * A110p_u0 + (-pBL2.eval t / pAL2.eval t) * A101p_u0 + t * (-pBL2.eval t / pAL2.eval t) * A111_1_u0) = 0 := by
          dsimp only [A110p_u0, A101p_u0, A111_1_u0]; linear_combination hAU1_0
        have h1 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hZ0_ne hZ3_ne)
        have h2 : pAL2.eval t ≠ 0 := by rw [← hAL2_ev]; exact htA2
        simp only [P_e, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
        field_simp [h2] at h1; linear_combination h1
      have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hPe0
      have hc2 := congrArg (fun p : Polynomial K ↦ p.coeff 2) hPe0
      simp [P_e, pAL2, pBL2,
        Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_add, Polynomial.coeff_sub,
        Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ] at hc1 hc2
      dsimp only [f01_L2, g01_L2, A1_w0_L2, A110p_u0, A101p_u0, A111_1_u0] at hc1 hc2
      have h1 : a w0V * a e12V * a e23V *
          (eval (a ∘ lowerInitSub 2) (g01 P) * eval (upperProf P a 1) (evalZeroVar u3SubB A110') -
            eval (a ∘ lowerInitSub 2) (f01 P) * eval (upperProf P a 1) (evalZeroVar u3SubB A101')) = 0 := by
        linear_combination hc1
      exact ⟨(mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hw0 he12) he23), by linear_combination hc2⟩
    constructor
    · refine evalZeroVar_eq_zero_of_eval_zero_on_hyperplane w13_3V hG2d fun a haw haG ↦ ?_
      have hA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0 := by
        simp only [G2d, map_mul, mul_ne_zero_iff] at haG; exact haG.1.1.1.1.1.1.1.1.2
      simp only [map_sub, map_mul, eval_rename,
        eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) (deg_le_one_ez hA110'_deg _)
          (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.1) (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.1)
          (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.2.1) a hA4,
        eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) (deg_le_one_ez hA101'_deg _)
          (notMem_vars_ez_of_notMem _ _ _ hA101'_dead.1) (notMem_vars_ez_of_notMem _ _ _ hA101'_dead.2.1)
          (notMem_vars_ez_of_notMem _ _ _ hA101'_dead.2.2.1) a hA4]
      linear_combination eval a (lowerA4 (polyFn P) 4) * (hpt a haw haG).1
    · refine evalZeroVar_eq_zero_of_eval_zero_on_hyperplane w13_3V hG2d fun a haw haG ↦ ?_
      have hA4 : eval a (lowerA4 (polyFn P) 4) ≠ 0 := by
        simp only [G2d, map_mul, mul_ne_zero_iff] at haG; exact haG.1.1.1.1.1.1.1.1.2
      simp only [map_sub, map_mul, eval_rename, eval_X,
        eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) (deg_le_one_ez hA110'_deg _)
          (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.1) (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.1)
          (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.2.1) a hA4,
        eval_clearedUpperEval4 (by decide : (1 : Fin 5) ≠ 4) (deg_le_one_ez hA111_1_deg _)
          (notMem_vars_ez_of_notMem _ _ _ hA111_1_dead.1) (notMem_vars_ez_of_notMem _ _ _ hA111_1_dead.2.1)
          (notMem_vars_ez_of_notMem _ _ _ hA111_1_dead.2.2.1) a hA4]
      linear_combination eval a (lowerA4 (polyFn P) 4) * (hpt a haw haG).2
  obtain ⟨hdd0, hdd1⟩ := hdd_polys
  -- Now split on Case A (`evalZeroVar u3SubB A110' = 0`) vs Case B (`≠ 0`)!
  by_cases hu3_A110' : evalZeroVar u3SubB A110' = 0
  · -- **Case A (`u_3 ∣ A110'`):** `u_3 ∣ A101'` and `u_3 ∣ A111_1` → `u_3 ∣ A` and `u_3 ∣ B`, contradicting `not_X_dvd_of_allDeg`!
    have hcl0 : clearedUpperEval4 P 1 (evalZeroVar u3SubB A110') = 0 := by
      rw [hu3_A110']; unfold clearedUpperEval4; rw [MvPolynomial.support_zero, Finset.sum_empty]
    have hw13_f01 : evalZeroVar w13_3V (rename (lowerInitSub 2) (f01 P)) = rename (lowerInitSub 2) (f01 P) :=
      evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 2 w13SubB = w13_3V) hf01_dead.2.2.2.2
    have hu3_A101' : evalZeroVar u3SubB A101' = 0 := by
      rw [hcl0, mul_zero, zero_sub, map_neg, neg_eq_zero, map_mul, hw13_f01,
        evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (1 : Fin 5) ≠ 4) (by decide : w13_3V.1 4 = true)
          (deg_le_one_ez hA101'_deg _) (notMem_vars_ez_of_notMem _ _ _ hA101'_dead.1)
          (notMem_vars_ez_of_notMem _ _ _ hA101'_dead.2.1) (notMem_vars_ez_of_notMem _ _ _ hA101'_dead.2.2.1)
          (upper_dir_ne_of_notMem (v := u3SubB) (hv_lt := by decide) (by decide) (notMem_vars_evalZeroVar _ _)) hMA] at hdd0
      have h1 := (mul_eq_zero.mp hdd0).resolve_left (rename_lowerInitSub_ne_zero 2 hf01)
      by_contra hne
      exact clearedUpperEval4_ne_zero hz.cand (by decide : (1 : Fin 5) ≠ 4) (deg_le_one_ez hA101'_deg _) hne
        (notMem_vars_ez_of_notMem _ _ _ hA101'_dead.1) (notMem_vars_ez_of_notMem _ _ _ hA101'_dead.2.1)
        (notMem_vars_ez_of_notMem _ _ _ hA101'_dead.2.2.1) h1
    have hu3_A111_1 : evalZeroVar u3SubB A111_1 = 0 := by
      rw [hcl0, mul_zero, zero_sub, map_neg, neg_eq_zero, map_mul, map_mul, map_mul, map_mul,
        evalZeroVar_X_of_ne (by decide : w0V ≠ w13_3V), evalZeroVar_X_of_ne (by decide : e12V ≠ w13_3V),
        evalZeroVar_X_of_ne (by decide : e23V ≠ w13_3V), hw13_f01,
        evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (1 : Fin 5) ≠ 4) (by decide : w13_3V.1 4 = true)
          (deg_le_one_ez hA111_1_deg _) (notMem_vars_ez_of_notMem _ _ _ hA111_1_dead.1)
          (notMem_vars_ez_of_notMem _ _ _ hA111_1_dead.2.1) (notMem_vars_ez_of_notMem _ _ _ hA111_1_dead.2.2.1)
          (upper_dir_ne_of_notMem (v := u3SubB) (hv_lt := by decide) (by decide) (notMem_vars_evalZeroVar _ _)) hMA] at hdd1
      have h1 := (mul_eq_zero.mp hdd1).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
        (rename_lowerInitSub_ne_zero 2 hf01))
      by_contra hne
      exact clearedUpperEval4_ne_zero hz.cand (by decide : (1 : Fin 5) ≠ 4) (deg_le_one_ez hA111_1_deg _) hne
        (notMem_vars_ez_of_notMem _ _ _ hA111_1_dead.1) (notMem_vars_ez_of_notMem _ _ _ hA111_1_dead.2.1)
        (notMem_vars_ez_of_notMem _ _ _ hA111_1_dead.2.2.1) h1
    have hA_u3 : evalZeroVar u3SubB (topASub P) = 0 := by
      rw [hz.A_eq, hz.A0_eq, hA011_eq, hz.A1_eq, hA110_eq, hA101_eq, hA111_dec]
      simp only [map_add, map_mul, hu3_A', hu3_A110', hu3_A101', hu3_A111_0, hu3_A111_1, mul_zero, add_zero]
    have hB_u3 : evalZeroVar u3SubB (topBSub P) = 0 := by
      rw [hz.B_eq, hz.B1_eq, hB111_eq]; simp only [map_mul, hu3_B', mul_zero]
    exact not_X_dvd_of_allDeg hz.cand u3SubB
      (Q₁ := pderiv u3SubB (topASub P)) (Q₂ := pderiv u3SubB (topBSub P))
      (eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topASub_le_one hMA u3SubB) hA_u3)
      (eq_X_mul_pderiv_of_evalZeroVar_eq_zero (degreeOf_topBSub_le_one hMA u3SubB) hB_u3)
  · -- **Case B (`u_3 ∤ A110'`):** Apply `evalZeroVar e12V` directly to polynomial `(††_1)` → `w13 ∣ A110'`!
    -- Then cancel `u_3` from `(4B4c-1)` and apply `evalZeroVar w23_3V` → LHS ≠ 0 = RHS, contradiction!
    have hw13_A110' : evalZeroVar w13SubB A110' = 0 := by
      have h0 := congrArg (evalZeroVar e12V) hdd1
      have hcl_fix1 := evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (1 : Fin 5) ≠ 4) (by decide : w13_3V.1 4 = true)
        (deg_le_one_ez hA110'_deg _) (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.1)
        (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.1) (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.2.1)
        (upper_dir_ne_of_notMem (v := u3SubB) (hv_lt := by decide) (by decide) (notMem_vars_evalZeroVar _ _)) hMA
      have hcl_fix2 := evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (1 : Fin 5) ≠ 4) (by decide : e12V.1 4 = true)
        (deg_le_one_ez hA110'_deg u3SubB) (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.1)
        (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.1) (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.2.1)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : e12V.1 1 = false) u hw) hMA
      have hL2_A1_eq : evalZeroVar e12V (evalZeroVar w13_3V (rename (lowerInitSub 2) (evalZeroVar w13SubB (A1 P)))) =
          X w0V * X e23V * rename (lowerInitSub 2) (evalZeroVar w13SubB A110') := by
        rw [evalZeroVar_rename_lower_of_notMem (by decide : lowerInitSub 2 w13SubB = w13_3V) (notMem_vars_evalZeroVar _ _)]
        have hren : evalZeroVar e12V (rename (lowerInitSub 2) (evalZeroVar w13SubB (A1 P))) =
            rename (lowerInitSub 2) (evalZeroVar (w3Sub 1) (evalZeroVar w13SubB (A1 P))) := by
          refine MvPolynomial.funext fun g ↦ ?_
          simp only [eval_evalZeroVar, eval_rename, comp_update_lowerInitSub_eq 2 e12V (w3Sub 1) (by decide)]
        rw [hren, hz.A1_eq, hA110_eq, hA101_eq]
        simp only [map_add, map_mul, evalZeroVar_X_self, zero_mul, mul_zero, add_zero,
          evalZeroVar_X_of_ne (by decide : w23SubB ≠ w13SubB), evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w13SubB),
          evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w13SubB), evalZeroVar_X_of_ne (by decide : w23SubB ≠ w3Sub 1),
          evalZeroVar_X_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
          evalZeroVar_eq_self_of_notMem (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.1),
          rename_X, show lowerInitSub 2 w23SubB = w0V by decide, show lowerInitSub 2 (w3Sub 2) = e23V by decide]
        ring
      simp only [map_zero, map_sub, map_mul, evalZeroVar_X_self, evalZeroVar_X_of_ne (by decide : e12V ≠ w13_3V),
        zero_mul, mul_zero, sub_zero, hcl_fix1, hcl_fix2, hL2_A1_eq] at h0
      have h1 := (mul_eq_zero.mp h0).resolve_right (clearedUpperEval4_ne_zero hz.cand (by decide : (1 : Fin 5) ≠ 4)
        (deg_le_one_ez hA110'_deg _) hu3_A110' (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.1)
        (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.1) (notMem_vars_ez_of_notMem _ _ _ hA110'_dead.2.2.1))
      have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (MvPolynomial.X_ne_zero w0V) (MvPolynomial.X_ne_zero e23V))
      by_contra hne; exact rename_lowerInitSub_ne_zero 2 hne h2
    -- Factor `u_3` out of `f01, g01, B', a111_0` in `h4B4c1_no_e03`, cancel `U_2.u_3 * L_2.u_3 * U_3.u_3`, apply `evalZeroVar w23_3V` → contradiction!
    set f01_u := pderiv u3SubB (f01 P)
    set g01_u := pderiv u3SubB (g01 P)
    set B'_u := pderiv u3SubB B'
    set a111_u := pderiv u3SubB (a111_0 P)
    have hf01_u_eq : f01 P = X u3SubB * f01_u := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hf01_deg u3SubB) hu3_f01
    have hg01_u_eq : g01 P = X u3SubB * g01_u := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hg01_deg u3SubB) hu3_g01
    have hB'_u_eq : B' = X u3SubB * B'_u := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hB'_deg u3SubB) hu3_B'
    have ha111_u_eq : a111_0 P = X u3SubB * a111_u := eq_X_mul_pderiv_of_evalZeroVar_eq_zero (ha111_deg u3SubB) hu3_a111
    have hf01_u_ne : f01_u ≠ 0 := fun h0 ↦ hf01 (by rw [hf01_u_eq, h0, mul_zero])
    have hg01_u_ne : g01_u ≠ 0 := fun h0 ↦ hg01 (by rw [hg01_u_eq, h0, mul_zero])
    have ha111_u_ne : a111_u ≠ 0 := fun h0 ↦ ha111_ne (by rw [ha111_u_eq, h0, mul_zero])
    have hf01_u_deg : ∀ v, f01_u.degreeOf v ≤ 1 := deg_le_one_pd hf01_deg _
    have hg01_u_deg : ∀ v, g01_u.degreeOf v ≤ 1 := deg_le_one_pd hg01_deg _
    have ha111_u_deg : ∀ v, a111_u.degreeOf v ≤ 1 := deg_le_one_pd ha111_deg _
    have hcl_u3_fac (r : Fin 5) (hr4 : r ≠ 4) (e : InitialVertex 4) (hv_lt : Cube.weight (Fin.insertNth r true u3SubB.1) < 4)
        (he : (⟨Fin.insertNth r true u3SubB.1, hv_lt⟩ : InitialVertex 4) = e)
        (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
        (hQ : w3Sub 0 ∉ Q.vars ∧ w3Sub 1 ∉ Q.vars ∧ w3Sub 2 ∉ Q.vars) (hQu3 : evalZeroVar u3SubB Q = 0) :
        clearedUpperEval4 P r Q = X e * clearedUpperEval4 P r (pderiv u3SubB Q) := by
      apply sub_eq_zero.mp
      refine eq_zero_of_mul_eq_zero_right (hA_ne 4) (funext_zero_of_eval_zero fun b ↦ ?_)
      by_cases hb : eval b (lowerA4 (polyFn P) 4) = 0
      · rw [map_mul, hb, mul_zero]
      · rw [map_mul]; refine mul_eq_zero_of_left ?_ _
        simp only [map_sub, map_mul, eval_X,
          eval_clearedUpperEval4 hr4 hQd hQ.1 hQ.2.1 hQ.2.2 b hb,
          eval_clearedUpperEval4 hr4 (deg_le_one_pd hQd _) (notMem_vars_pd_of_notMem _ _ _ hQ.1)
            (notMem_vars_pd_of_notMem _ _ _ hQ.2.1) (notMem_vars_pd_of_notMem _ _ _ hQ.2.2) b hb]
        have hQev : eval (upperProf P b r) Q = b e * eval (upperProf P b r) (pderiv u3SubB Q) := by
          conv_lhs => rw [eq_X_mul_pderiv_of_evalZeroVar_eq_zero (hQd u3SubB) hQu3]
          rw [map_mul, eval_X, upperProf_eq_of_lt_eq P b r u3SubB e hv_lt he]
        rw [hQev]; ring
    have h0 := h4B4c1_no_e03
    rw [hcl_u3_fac 2 (by decide) w23_3V (by decide) (by decide) (f01 P) hf01_deg ⟨hf01_dead.1, hf01_dead.2.1, hf01_dead.2.2.1⟩ hu3_f01,
      hcl_u3_fac 2 (by decide) w23_3V (by decide) (by decide) (g01 P) hg01_deg ⟨hg01_dead.1, hg01_dead.2.1, hg01_dead.2.2.1⟩ hu3_g01,
      hcl_u3_fac 3 (by decide) w0V (by decide) (by decide) (f01 P) hf01_deg ⟨hf01_dead.1, hf01_dead.2.1, hf01_dead.2.2.1⟩ hu3_f01,
      hcl_u3_fac 3 (by decide) w0V (by decide) (by decide) (g01 P) hg01_deg ⟨hg01_dead.1, hg01_dead.2.1, hg01_dead.2.2.1⟩ hu3_g01,
      hcl_u3_fac 3 (by decide) w0V (by decide) (by decide) (a111_0 P) ha111_deg ⟨ha111_dead.1, ha111_dead.2.1, ha111_dead.2.2.1⟩ hu3_a111] at h0
    rw [show rename (lowerInitSub 2) (g01 P) = rename (lowerInitSub 2) (X u3SubB * g01_u) from congrArg _ hg01_u_eq,
      show rename (lowerInitSub 2) (f01 P) = rename (lowerInitSub 2) (X u3SubB * f01_u) from congrArg _ hf01_u_eq,
      show rename (lowerInitSub 0) B' = rename (lowerInitSub 0) (X u3SubB * B'_u) from congrArg _ hB'_u_eq] at h0
    simp only [map_mul, rename_X] at h0
    have hfac : X w23_3V * X (lowerInitSub 2 u3SubB) * X w0V *
        (clearedUpperEval4 P 2 f01_u * rename (lowerInitSub 2) g01_u * X (lowerInitSub 0 u3SubB) * rename (lowerInitSub 0) B'_u *
          clearedUpperEval4 P 3 a111_u -
         rename (lowerInitSub 2) f01_u * rename (lowerInitSub 0) A110' *
          (clearedUpperEval4 P 2 g01_u * clearedUpperEval4 P 3 f01_u -
            clearedUpperEval4 P 2 f01_u * clearedUpperEval4 P 3 g01_u)) = 0 := by linear_combination h0
    have hred := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)))
    have hfin := congrArg (evalZeroVar w23_3V) hred
    have hL0A110_0 : evalZeroVar w23_3V (rename (lowerInitSub 0) A110') = 0 := by
      have hren : evalZeroVar w23_3V (rename (lowerInitSub 0) A110') = rename (lowerInitSub 0) (evalZeroVar w13SubB A110') := by
        refine MvPolynomial.funext fun g ↦ ?_
        rw [eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar, comp_update_lowerInitSub_eq 0 w23_3V w13SubB (by decide)]
      rw [hren, hw13_A110', map_zero]
    have hL0B'u : evalZeroVar w23_3V (rename (lowerInitSub 0) B'_u) = rename (lowerInitSub 0) f01_u := by
      have hren : evalZeroVar w23_3V (rename (lowerInitSub 0) B'_u) = rename (lowerInitSub 0) (evalZeroVar w13SubB B'_u) := by
        refine MvPolynomial.funext fun g ↦ ?_
        rw [eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar, comp_update_lowerInitSub_eq 0 w23_3V w13SubB (by decide)]
      rw [hren]
      exact congrArg (rename (lowerInitSub 0)) (pderiv_evalZeroVar_comm (by decide : u3SubB ≠ w13SubB) (hB'_deg u3SubB))
    simp only [map_mul, hL0A110_0, mul_zero, zero_mul, hL0B'u,
      evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (2 : Fin 5) ≠ 4) (by decide : w23_3V.1 4 = true)
        hf01_u_deg (notMem_vars_pd_of_notMem _ _ _ hf01_dead.1) (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.1)
        (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.1)
        (upper_dir_ne_of_notMem (v := u3SubB) (hv_lt := by decide) (by decide) (notMem_vars_pderiv_of_degreeOf_le_one (hf01_deg u3SubB))) hMA,
      evalZeroVar_rename_lower_of_bit_true (by decide : w23_3V.1 2 = true),
      evalZeroVar_X_of_ne (by decide : lowerInitSub 0 u3SubB ≠ w23_3V),
      evalZeroVar_clearedUpperEval4_eq_self (P := P) (by decide : (3 : Fin 5) ≠ 4) (by decide : w23_3V.1 4 = true)
        ha111_u_deg (notMem_vars_pd_of_notMem _ _ _ ha111_dead.1) (notMem_vars_pd_of_notMem _ _ _ ha111_dead.2.1)
        (notMem_vars_pd_of_notMem _ _ _ ha111_dead.2.2.1)
        (fun u _ hw ↦ upper_dir_ne_of_bit_false (by decide : w23_3V.1 3 = false) u hw) hMA] at hfin
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (clearedUpperEval4_ne_zero hz.cand (by decide : (2 : Fin 5) ≠ 4) hf01_u_deg hf01_u_ne
        (notMem_vars_pd_of_notMem _ _ _ hf01_dead.1) (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.1)
        (notMem_vars_pd_of_notMem _ _ _ hf01_dead.2.2.1))
      (rename_lowerInitSub_ne_zero 2 hg01_u_ne)) (MvPolynomial.X_ne_zero _))
      (rename_lowerInitSub_ne_zero 0 hf01_u_ne))
      (clearedUpperEval4_ne_zero hz.cand (by decide : (3 : Fin 5) ≠ 4) ha111_u_deg ha111_u_ne
        (notMem_vars_pd_of_notMem _ _ _ ha111_dead.1) (notMem_vars_pd_of_notMem _ _ _ ha111_dead.2.1)
        (notMem_vars_pd_of_notMem _ _ _ ha111_dead.2.2.1)) hfin

/-- **Subcase `4B-4c` summary:** Under `AllZeroHyp P`, `f₀₁ = 0`. -/
theorem f01_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    f01 P = 0 := by
  by_contra hf01
  have hg01 : g01 P ≠ 0 := fun h0 ↦ hf01 (hz.f01_eq_zero_iff_g01_eq_zero.mpr h0)
  exact hz.subcase_4B4c_kill hf01 hg01

/-- **Subcase `4B-4c` summary:** Under `AllZeroHyp P`, `g₀₁ = 0`. -/
theorem g01_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (hz : AllZeroHyp P) :
    g01 P = 0 :=
  hz.f01_eq_zero_iff_g01_eq_zero.mp hz.f01_eq_zero

end AllZeroHyp

end BranchIIbStep1B3

end
end IntegrableSystems.BHCC.GlobalO1LevelInf