module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part4a

/-!
# World II Subcase S2 (`G ≡ 0`, `Q ∈ J_c`) with `topB(Q) = 0`: Part 4b (Step 4.4 & Main Theorem)

Final pure-kernel Lean 4 formalization completing **Link 1 (`Jc topB = 0 → False`)** from
`docs/conjectures/o1-s2-jc-topb0-proof.md` (accepted in `20261202-O1-s2-jc-topb0-r3`)
over **every infinite field `K` of arbitrary characteristic**:

- **Section 1 (`(4.11)`–`(4.12)`):** Multiply `(4.2)` (`(U₁, U₂)`) by `a04V = ε → 0` under
  `Case4CFacData Q` (`case4C_eq_4_11`), and extract the trivariate polynomial relation `(4.12)`
  (`case4C_eq_4_12_alg` + `case4C_eq_4_12_triv`) giving exact `(4.13)` ratios when `λ ≠ 0`
  and full vanishing of all 16 coefficients `D a b` when `λ = 0`.
- **Section 2 (Subcase 4.4a — `λ(Q) = 0`, WITHOUT reversal):** `case4C_subcase_4_4a_false`
  eliminates `λ(Q) = 0` unconditionally via `indep_b_w0_w3_w03_of_U1_U2_ratio_eq` + `S₁⁽⁰⁾` / `W_low`.
- **Section 3 (Subcase 4.4b — exhaustive: BOTH `λ(Q) ≠ 0` and `λ(rev Q) ≠ 0`):**
  - `case4C_nonconst_indep_slot2`: kills `y₁`-dependence (slot `2`) via `(0,0,0,1,1), (1,0,0,1,0)`.
  - Reversal (`fac.rev`): kills `y₂`-dependence (slot `1`).
  - `case4C_nonconst_indep_slot0`: kills `w₀₃`-dependence (slot `0`) via `b5V`-freezing of `z₃` on `(t₁, t₂)`.
- **Section 4 (Main Theorems):**
  - `false_of_case4C`
  - **`false_of_topB_eq_zero`**: the top-level pure-kernel Link 1 theorem (`#print axioms` =
    `[propext, Classical.choice, Quot.sound]` ONLY).

ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO imports of `BranchIIb`/`LevelInfStratum5c`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial
open Function hiding eval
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

section TopB0Part4b

variable {K : Type*} [Field K]

/-! ## Section 1. `(4.11)` and `(4.12)` via `(U₁, U₂)` at `a04V = ε → 0` -/

/-- Shorthand `F := G0 * β_{T_bot} * β_M = Bhat|_{w₁₂=0}` for `Case4CFacData Q`. -/
def Case4CFacData.F {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) : MvPolynomial NonTop4 K :=
  fac.G0 * rename tupleBot fac.βt * rename tupleM fac.βt

/-- Shorthand `G := Htilde * β_{T_0} * β_{T_3} = (∂_{w₁₂} A)|_{y₀=y₃=0}` for `Case4CFacData Q`. -/
def Case4CFacData.G {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) : MvPolynomial NonTop4 K :=
  fac.Htilde * rename tuple0 fac.βt * rename tuple3 fac.βt

theorem Case4CFacData.F_eq_B0 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) :
    fac.F = evalZeroVar w12Sub fac.c.d.Bhat := by
  rw [fac.hBhat_fac, evalZeroVar_mul, evalZeroVar_mul, evalZeroVar_add, evalZeroVar_mul,
    evalZeroVar_X_self, zero_mul, add_zero,
    evalZeroVar_eq_self_of_notMem_vars fac.hG0_not.1,
    evalZeroVar_eq_self_of_notMem_vars (F := rename tupleBot fac.βt) (tupleBot_eq_v12_fun ▸ (tuple_notMem_excluded 0 fac.βt).1),
    evalZeroVar_eq_self_of_notMem_vars (F := rename tupleM fac.βt) (tupleM_eq_v12_fun ▸ (tuple_notMem_excluded 3 fac.βt).1)]; rfl

theorem Case4CFacData.F_props [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) :
    fac.F ≠ 0 ∧ w12Sub ∉ fac.F.vars ∧ w3Sub 0 ∉ fac.F.vars ∧ w3Sub 3 ∉ fac.F.vars ∧
    (∀ u : NonTop4, fac.F.degreeOf u ≤ 1) := by
  rw [fac.F_eq_B0]
  exact ⟨fac.c.hB12_ne, notMem_vars_evalZeroVar _ _,
    fun hm ↦ fac.c.d.hnot0 (vars_evalZeroVar_subset _ _ hm),
    fun hm ↦ fac.c.d.hnot3 (vars_evalZeroVar_subset _ _ hm),
    fun u ↦ (degreeOf_evalZeroVar_le _ _ _).trans (fac.c.d.hBhat_deg u)⟩

theorem Case4CFacData.G_props [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) :
    fac.G ≠ 0 ∧ w12Sub ∉ fac.G.vars ∧ w3Sub 0 ∉ fac.G.vars ∧ w3Sub 3 ∉ fac.G.vars ∧
    (∀ u : NonTop4, fac.G.degreeOf u ≤ 1) := by
  have hβ0_ne : rename tuple0 fac.βt ≠ 0 :=
    fun h0 ↦ fac.hβt_ne (rename_injective _ tuple0_injective (h0.trans (map_zero _).symm))
  have hβ3_ne : rename tuple3 fac.βt ≠ 0 :=
    fun h0 ↦ fac.hβt_ne (rename_injective _ tuple3_injective (h0.trans (map_zero _).symm))
  have hG_ne : fac.G ≠ 0 := mul_ne_zero (mul_ne_zero fac.hH_ne hβ0_ne) hβ3_ne
  have hA00 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q)) = X w12Sub * fac.G := by
    rw [fac.hA_fac]
    simp only [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self,
      evalZeroVar_X_of_ne (by decide : w12Sub ≠ w3Sub 3),
      evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
      evalZeroVar_X_of_ne (by decide : w12Sub ≠ w3Sub 0),
      evalZeroVar_eq_self_of_notMem_vars fac.hH_not.2.2,
      evalZeroVar_eq_self_of_notMem_vars fac.hH_not.2.1,
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple0 fac.βt) (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 fac.βt).2.2),
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple0 fac.βt) (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 fac.βt).2.1),
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple3 fac.βt) (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 fac.βt).2.2),
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple3 fac.βt) (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 fac.βt).2.1),
      evalZeroVar_eq_self_of_notMem_vars (F := rename tuple3 fac.αt) (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 fac.αt).2.2),
      zero_mul, mul_zero, add_zero]
    dsimp only [Case4CFacData.G]; ring
  have hA00_ne : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q)) ≠ 0 := by
    rw [hA00]; exact mul_ne_zero (X_ne_zero _) hG_ne
  refine ⟨hG_ne, ?_, ?_, ?_, fun u ↦ ?_⟩
  · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
      · exact fac.hH_not.1 h1
      · exact (tuple_notMem_excluded 2 fac.βt).1 h2
    · exact (tuple_notMem_excluded 1 fac.βt).1 h3
  · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
      · exact fac.hH_not.2.1 h1
      · exact (tuple_notMem_excluded 2 fac.βt).2.1 h2
    · exact (tuple_notMem_excluded 1 fac.βt).2.1 h3
  · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
      · exact fac.hH_not.2.2 h1
      · exact (tuple_notMem_excluded 2 fac.βt).2.2 h2
    · exact (tuple_notMem_excluded 1 fac.βt).2.2 h3
  · exact (degreeOf_dvd_le hA00_ne ⟨X w12Sub, by rw [hA00, mul_comm]⟩ u).trans
      ((degreeOf_evalZeroVar_le _ _ _).trans ((degreeOf_evalZeroVar_le _ _ _).trans
        (degreeOf_topASub_le_one fac.c.d.hyp.cand.multiAffine u)))

set_option maxHeartbeats 800000 in
/-- **Equation `(4.11)`:** Multiplying `(4.2)` (`(U₁, U₂)`) by `a04V = ε` and sending `ε → 0`
yields `F(U₂'|_{a₀₄=0}) * G(U₁'|_{a₀₄=0}) = G(U₂'|_{a₀₄=0}) * F(U₁'|_{a₀₄=0})`! -/
theorem case4C_eq_4_11 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q)
    (a : InitialData 4 K) (ha04 : a a04V = 0)
    (ha01 : a a01V ≠ 0) (ha34 : a a34V ≠ 0)
    (hA0_0 : eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 3) (topASub Q)) ≠ 0)
    (hA1 : eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0)
    (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0)
    (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0)
    (hA4_0 : eval (a ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) ≠ 0)
    (hB0 : eval (a ∘ lowerInitSub 0) fac.c.d.Bhat ≠ 0)
    (hB4 : eval (a ∘ lowerInitSub 4) fac.c.d.Bhat ≠ 0) :
    eval (upperProf Q a 2) fac.F * eval (upperProf Q a 1) fac.G =
      eval (upperProf Q a 2) fac.G * eval (upperProf Q a 1) fac.F := by
  classical
  have hMA := fac.c.d.hyp.cand.multiAffine
  let aε (ε : K) : InitialData 4 K := update a a04V ε
  have haε_0 : aε 0 = a := by dsimp only [aε]; rw [← ha04, update_eq_self]
  have haε_Lm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) : aε ε ∘ lowerInitSub m = a ∘ lowerInitSub m :=
    funext fun u ↦ by
      dsimp only [Function.comp_apply, aε]; rw [update_of_ne]; intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hzm_indep (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) : lowerZ Q id (aε ε) m = lowerZ Q id a m := by
    rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm m hm ε]
  have haε_L0_not3 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (aε ε ∘ lowerInitSub 0) R = eval (a ∘ lowerInitSub 0) R := by
    rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) R hm)
    exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
  have haε_L4_not0 (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) (ε : K) :
      eval (aε ε ∘ lowerInitSub 4) R = eval (a ∘ lowerInitSub 4) R := by
    rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun hm ↦ ?_) _ _
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R hm)
    exact hR ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
  have hU12_V12 (r : Fin 5) (hr : r = 1 ∨ r = 2) (R : MvPolynomial NonTop4 K)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (upperProf Q (aε ε) r) R = eval (upperProf Q a r) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 r u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [aε]; rw [update_of_ne]; intro heq
      have hur := (upperInitMap_val_of_le2 r u hw).trans heq
      rcases hr with rfl | rfl
      · exact hR12 ((upperInitMap_inj_on_le2 1 u w12Sub hw (by decide) (hur.trans (by decide : a04V = upperInitMap 1 w12Sub))) ▸ hu)
      · exact hR12 ((upperInitMap_inj_on_le2 2 u w12Sub hw (by decide) (hur.trans (by decide : a04V = upperInitMap 2 w12Sub))) ▸ hu)
    · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hR0
      · rcases hr with rfl | rfl
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hzm_indep 2 (Or.inr (Or.inl rfl)) ε]
        · rw [show w3Sub 1 = upSlot 2 1 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hzm_indep 1 (Or.inl rfl) ε]
      · rcases hr with rfl | rfl
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hzm_indep 3 (Or.inr (Or.inr rfl)) ε]
        · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hzm_indep 3 (Or.inr (Or.inr rfl)) ε]
      · exact absurd hu hR3
  have hU12_lin (r : Fin 5) (hr : r = 1 ∨ r = 2) (R : MvPolynomial NonTop4 K)
      (hRdeg : R.degreeOf w12Sub ≤ 1) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (upperProf Q (aε ε) r) R =
        eval (upperProf Q a r) (evalZeroVar w12Sub R) + ε * eval (upperProf Q a r) (pderiv w12Sub R) := by
    conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar hRdeg]
    rw [map_add, map_mul, eval_X]
    have hlt := upperInitMap_weight_lt4 r w12Sub (by decide)
    have hslot : (⟨Fin.insertNth r true w12Sub.1, hlt⟩ : InitialVertex 4) = a04V := by
      rcases hr with rfl | rfl <;> (apply Subtype.ext; dsimp only; decide)
    rw [upperProf_of_lt _ _ _ _ hlt, hslot]
    dsimp only [aε]; rw [update_self,
      hU12_V12 r hr (pderiv w12Sub R) (notMem_vars_pderiv_of_degreeOf_le_one hRdeg)
        (fun hm ↦ hR0 (vars_pderiv_sub _ _ hm)) (fun hm ↦ hR3 (vars_pderiv_sub _ _ hm)) ε,
      hU12_V12 r hr (evalZeroVar w12Sub R) (notMem_vars_evalZeroVar _ _)
        (fun hm ↦ hR0 (vars_evalZeroVar_subset _ _ hm)) (fun hm ↦ hR3 (vars_evalZeroVar_subset _ _ hm)) ε]
    ring
  let pA0 : Polynomial K := polyInVar a04V a (rename (lowerInitSub 0) (topASub Q))
  let pA4 : Polynomial K := polyInVar a04V a (rename (lowerInitSub 4) (topASub Q))
  have hpA0_0 : pA0.eval 0 = eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 3) (topASub Q)) := by
    rw [eval_polyInVar, show update a a04V 0 = a from haε_0, eval_rename, eval_evalZeroVar]
    refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
    by_cases hu : u = w3Sub 3
    · subst hu; rw [update_self, Function.comp_apply, show lowerInitSub 0 (w3Sub 3) = a04V by decide, ha04]
    · rw [update_of_ne hu]
  have hpA4_0 : pA4.eval 0 = eval (a ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) := by
    rw [eval_polyInVar, show update a a04V 0 = a from haε_0, eval_rename, eval_evalZeroVar]
    refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
    by_cases hu : u = w3Sub 0
    · subst hu; rw [update_self, Function.comp_apply, show lowerInitSub 4 (w3Sub 0) = a04V by decide, ha04]
    · rw [update_of_ne hu]
  have hpA0_ne : pA0 ≠ 0 := fun h0 ↦ hA0_0 (by rw [← hpA0_0, h0, Polynomial.eval_zero])
  have hpA4_ne : pA4 ≠ 0 := fun h0 ↦ hA4_0 (by rw [← hpA4_0, h0, Polynomial.eval_zero])
  let cN0 : K := -(a a01V * eval (a ∘ lowerInitSub 0) fac.c.d.Bhat)
  let cN4 : K := -(a a34V * eval (a ∘ lowerInitSub 4) fac.c.d.Bhat)
  let Δ := fac.G0 * (rename tupleBot fac.βt + X w12Sub * rename tupleBot fac.αt) * rename tupleM fac.αt
  have hΔ_not : w3Sub 0 ∉ Δ.vars ∧ w3Sub 3 ∉ Δ.vars := by
    refine ⟨?_, ?_⟩ <;> intro hm <;> rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
      · exact fac.hG0_not.2.1 h1
      · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h2) with ha | hb
        · exact (tuple_notMem_excluded 0 fac.βt).2.1 ha
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with hX | hα
          · simp [MvPolynomial.vars_X] at hX; revert hX; decide
          · exact (tuple_notMem_excluded 0 fac.αt).2.1 hα
    · exact (tuple_notMem_excluded 3 fac.αt).2.1 h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
      · exact fac.hG0_not.2.2 h1
      · rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h2) with ha | hb
        · exact (tuple_notMem_excluded 0 fac.βt).2.2 ha
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with hX | hα
          · simp [MvPolynomial.vars_X] at hX; revert hX; decide
          · exact (tuple_notMem_excluded 0 fac.αt).2.2 hα
    · exact (tuple_notMem_excluded 3 fac.αt).2.2 h3
  have hΔ_deg12 : Δ.degreeOf w12Sub ≤ 1 := by
    have hBβ : w12Sub ∉ (rename tupleBot fac.βt).vars := by rw [tupleBot_eq_v12_fun]; exact (tuple_notMem_excluded 0 fac.βt).1
    have hBα : w12Sub ∉ (rename tupleBot fac.αt).vars := by rw [tupleBot_eq_v12_fun]; exact (tuple_notMem_excluded 0 fac.αt).1
    have hMα : w12Sub ∉ (rename tupleM fac.αt).vars := by rw [tupleM_eq_v12_fun]; exact (tuple_notMem_excluded 3 fac.αt).1
    have h1 : (rename tupleBot fac.βt + X w12Sub * rename tupleBot fac.αt).degreeOf w12Sub ≤ 1 := by
      refine (MvPolynomial.degreeOf_add_le w12Sub _ _).trans (max_le ?_ ?_)
      · rw [notMem_vars_iff_degreeOf_eq_zero.mp hBβ]; exact Nat.zero_le 1
      · exact (MvPolynomial.degreeOf_mul_le w12Sub _ _).trans (by
          rw [MvPolynomial.degreeOf_X, if_pos rfl, notMem_vars_iff_degreeOf_eq_zero.mp hBα])
    exact (MvPolynomial.degreeOf_mul_le w12Sub _ _).trans (by
      rw [notMem_vars_iff_degreeOf_eq_zero.mp hMα, add_zero]
      exact (MvPolynomial.degreeOf_mul_le w12Sub _ _).trans (by
        rw [notMem_vars_iff_degreeOf_eq_zero.mp fac.hG0_not.1, zero_add]; exact h1))
  let qAU (r : Fin 5) : Polynomial K :=
    Polynomial.C (MvPolynomial.eval (upperProf Q a r) fac.Htilde) *
      (Polynomial.C (MvPolynomial.eval (upperProf Q a r) (rename tuple0 fac.βt)) * pA4 +
        Polynomial.X * Polynomial.C (cN4 * MvPolynomial.eval (upperProf Q a r) (rename tuple0 fac.αt))) *
      (Polynomial.C (MvPolynomial.eval (upperProf Q a r) (rename tuple3 fac.βt)) * pA0 +
        Polynomial.X * Polynomial.C (cN0 * MvPolynomial.eval (upperProf Q a r) (rename tuple3 fac.αt))) +
    Polynomial.X * Polynomial.C (cN0 * cN4) *
      (Polynomial.C (MvPolynomial.eval (upperProf Q a r) (evalZeroVar w12Sub Δ)) +
        Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a r) (pderiv w12Sub Δ)))
  let pBU (r : Fin 5) : Polynomial K :=
    Polynomial.C (MvPolynomial.eval (upperProf Q a r) fac.F) +
    Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a r) (pderiv w12Sub fac.c.d.Bhat))
  let pDiff : Polynomial K := pBU 2 * qAU 1 - pBU 1 * qAU 2
  have hpDiff_0 : pDiff = 0 := by
    refine poly_eq_zero_of_eval_zero_outside pDiff (Polynomial.X * pA0 * pA4)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hpA0_ne) hpA4_ne) fun ε hε ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_X, pA0, pA4, eval_polyInVar, eval_rename] at hε
    have hε_ne := left_ne_zero_of_mul (left_ne_zero_of_mul hε)
    have hA0_ε : eval (aε ε ∘ lowerInitSub 0) (topASub Q) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hε)
    have hA4_ε : eval (aε ε ∘ lowerInitSub 4) (topASub Q) ≠ 0 := right_ne_zero_of_mul hε
    have hA_all : ∀ m : Fin 5, eval (aε ε ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact hA0_ε
      · rw [haε_Lm 1 (Or.inl rfl)]; exact hA1
      · rw [haε_Lm 2 (Or.inr (Or.inl rfl))]; exact hA2
      · rw [haε_Lm 3 (Or.inr (Or.inr rfl))]; exact hA3
      · exact hA4_ε
    have hz0_eq : lowerZ Q id (aε ε) 0 = ε * cN0 / eval (aε ε ∘ lowerInitSub 0) (topASub Q) := by
      rw [(lowerZ_eq_4_0 fac.c.d (aε ε)).1, haε_L0_not3 fac.c.d.Bhat fac.c.d.hnot3 ε]
      dsimp only [aε, cN0]; rw [update_of_ne (by decide : a01V ≠ a04V), update_self]; ring
    have hz4_eq : lowerZ Q id (aε ε) 4 = ε * cN4 / eval (aε ε ∘ lowerInitSub 4) (topASub Q) := by
      rw [(lowerZ_eq_4_0 fac.c.d (aε ε)).2.2.2.2, haε_L4_not0 fac.c.d.Bhat fac.c.d.hnot0 ε]
      dsimp only [aε, cN4]; rw [update_of_ne (by decide : a34V ≠ a04V), update_self]; ring
    have hz0_ne : lowerZ Q id (aε ε) 0 ≠ 0 := by
      rw [hz0_eq]; exact div_ne_zero (mul_ne_zero hε_ne (neg_ne_zero.mpr (mul_ne_zero ha01 hB0))) hA0_ε
    have hz4_ne : lowerZ Q id (aε ε) 4 ≠ 0 := by
      rw [hz4_eq]; exact div_ne_zero (mul_ne_zero hε_ne (neg_ne_zero.mpr (mul_ne_zero ha34 hB4))) hA4_ε
    have hcr := cross_U1_U2_4_2 fac.c.d (aε ε) hA_all hz0_ne hz4_ne
    have hAU (r : Fin 5) (hr : r = 1 ∨ r = 2) :
        eval (aε ε ∘ lowerInitSub 0) (topASub Q) * eval (aε ε ∘ lowerInitSub 4) (topASub Q) *
          eval (upperProf Q (aε ε) r) (topASub Q) = ε * (qAU r).eval ε := by
      have hA_eq' : topASub Q = X w12Sub * fac.Htilde * (rename tuple0 fac.βt + X (w3Sub 3) * rename tuple0 fac.αt) *
          (rename tuple3 fac.βt + X (w3Sub 0) * rename tuple3 fac.αt) + X (w3Sub 0) * X (w3Sub 3) * Δ := by
        rw [fac.hA_fac]; dsimp only [Δ]; ring
      conv_lhs => arg 2; rw [hA_eq']
      simp only [map_add, map_mul, eval_X]
      have hlt := upperInitMap_weight_lt4 r w12Sub (by decide)
      have hslot : (⟨Fin.insertNth r true w12Sub.1, hlt⟩ : InitialVertex 4) = a04V := by
        rcases hr with rfl | rfl <;> (apply Subtype.ext; dsimp only; decide)
      have hy0 : upperProf Q (aε ε) r (w3Sub 0) = lowerZ Q id (aε ε) 0 := by
        rcases hr with rfl | rfl
        · rw [show w3Sub 0 = upSlot 1 0 by decide, upperProf_upSlot Q _ (by decide)]
        · rw [show w3Sub 0 = upSlot 2 0 by decide, upperProf_upSlot Q _ (by decide)]
      have hy3' : upperProf Q (aε ε) r (w3Sub 3) = lowerZ Q id (aε ε) 4 := by
        rcases hr with rfl | rfl
        · rw [show w3Sub 3 = upSlot 1 4 by decide, upperProf_upSlot Q _ (by decide)]
        · rw [show w3Sub 3 = upSlot 2 4 by decide, upperProf_upSlot Q _ (by decide)]
      rw [upperProf_of_lt _ _ _ _ hlt, hslot, hy0, hy3', hz0_eq, hz4_eq,
        hU12_V12 r hr fac.Htilde fac.hH_not.1 fac.hH_not.2.1 fac.hH_not.2.2 ε,
        hU12_V12 r hr (rename tuple0 fac.βt) (tuple_notMem_excluded 2 fac.βt).1 (tuple_notMem_excluded 2 fac.βt).2.1 (tuple_notMem_excluded 2 fac.βt).2.2 ε,
        hU12_V12 r hr (rename tuple0 fac.αt) (tuple_notMem_excluded 2 fac.αt).1 (tuple_notMem_excluded 2 fac.αt).2.1 (tuple_notMem_excluded 2 fac.αt).2.2 ε,
        hU12_V12 r hr (rename tuple3 fac.βt) (tuple_notMem_excluded 1 fac.βt).1 (tuple_notMem_excluded 1 fac.βt).2.1 (tuple_notMem_excluded 1 fac.βt).2.2 ε,
        hU12_V12 r hr (rename tuple3 fac.αt) (tuple_notMem_excluded 1 fac.αt).1 (tuple_notMem_excluded 1 fac.αt).2.1 (tuple_notMem_excluded 1 fac.αt).2.2 ε,
        hU12_lin r hr Δ hΔ_deg12 hΔ_not.1 hΔ_not.2 ε]
      dsimp only [qAU, pA0, pA4]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_polyInVar, eval_rename]
      dsimp only [aε] at hA0_ε hA4_ε ⊢
      rw [update_self]; field_simp [hA0_ε, hA4_ε]
    have hBU (r : Fin 5) (hr : r = 1 ∨ r = 2) : eval (upperProf Q (aε ε) r) fac.c.d.Bhat = (pBU r).eval ε := by
      rw [hU12_lin r hr fac.c.d.Bhat (fac.c.d.hBhat_deg w12Sub) fac.c.d.hnot0 fac.c.d.hnot3 ε, ← fac.F_eq_B0]
      simp only [pBU, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hmul : ε * pDiff.eval ε = 0 := by
      simp only [pDiff, Polynomial.eval_sub, Polynomial.eval_mul]
      rw [← hBU 1 (Or.inl rfl), ← hBU 2 (Or.inr rfl)]
      have h1 := hAU 1 (Or.inl rfl); have h2 := hAU 2 (Or.inr rfl)
      linear_combination eval (upperProf Q (aε ε) 2) fac.c.d.Bhat * h1.symm -
        eval (upperProf Q (aε ε) 1) fac.c.d.Bhat * h2.symm -
        eval (aε ε ∘ lowerInitSub 0) (topASub Q) * eval (aε ε ∘ lowerInitSub 4) (topASub Q) * hcr
    exact (mul_eq_zero.mp hmul).resolve_left hε_ne
  have h0 := congrArg (Polynomial.eval 0) hpDiff_0
  simp only [pDiff, pBU, qAU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X, zero_mul, add_zero, Polynomial.eval_zero] at h0
  have hfac : (pA0.eval 0 * pA4.eval 0) *
      (eval (upperProf Q a 2) fac.F * eval (upperProf Q a 1) fac.G -
        eval (upperProf Q a 2) fac.G * eval (upperProf Q a 1) fac.F) = 0 := by
    dsimp only [Case4CFacData.G]; simp only [map_mul]; linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
    (mul_ne_zero (by rw [hpA0_0]; exact hA0_0) (by rw [hpA4_0]; exact hA4_0)))

/-- **Pure trivariate `(4.12)` algebra lemma (ZERO UFD / ZERO `αB = 0` case split!):**
If multiaffine `H0, H1 : MvPolynomial (Fin 3) K` satisfy `H0 * D_den = H1 * N`, then there exists
`lam : K` with `H0 = C lam * N` and `H1 = C lam * D_den`! -/
private theorem case4C_eq_4_12_alg [Infinite K] {h1 g1 β0 α0 β3 α3 βB αB βM αM : K}
    (hh1 : h1 ≠ 0) (hg1 : g1 ≠ 0) (hβ0 : β0 ≠ 0) (hβ3 : β3 ≠ 0) (hβB : βB ≠ 0) (hβM : βM ≠ 0)
    {H0 H1 : MvPolynomial (Fin 3) K}
    (hH0_deg : ∀ i : Fin 3, H0.degreeOf i ≤ 1) (hH1_deg : ∀ i : Fin 3, H1.degreeOf i ≤ 1)
    (heq : H0 * (C h1 * X 2 * (C β0 + C α0 * X 1) * (C β3 + C α3 * X 0) +
        C (g1 * αM) * X 0 * X 1 * (C βB + C αB * X 2)) =
      H1 * (C (g1 * βM) * X 0 * X 1 * (C βB + C αB * X 2))) :
    ∃ lam : K,
      H0 = C lam * (C (g1 * βM) * X 0 * X 1 * (C βB + C αB * X 2)) ∧
      H1 = C lam * (C h1 * X 2 * (C β0 + C α0 * X 1) * (C β3 + C α3 * X 0) +
        C (g1 * αM) * X 0 * X 1 * (C βB + C αB * X 2)) := by
  let N : MvPolynomial (Fin 3) K := C (g1 * βM) * X 0 * X 1 * (C βB + C αB * X 2)
  let D_den : MvPolynomial (Fin 3) K :=
    C h1 * X 2 * (C β0 + C α0 * X 1) * (C β3 + C α3 * X 0) +
    C (g1 * αM) * X 0 * X 1 * (C βB + C αB * X 2)
  change H0 * D_den = H1 * N at heq
  -- Step 1: `evalZeroVar 0 H0 = 0`, so `H0 = X 0 * H0a`!
  have hH0_0 : evalZeroVar 0 H0 = 0 := by
    have h1 := congrArg (evalZeroVar 0) heq
    rw [evalZeroVar_mul, evalZeroVar_mul] at h1
    have hN0 : evalZeroVar 0 N = 0 := by
      dsimp only [N]; simp only [evalZeroVar_mul, evalZeroVar_X_self, mul_zero, zero_mul]
    have hD0_ne : evalZeroVar 0 D_den ≠ 0 := fun h0 ↦ by
      have hv := congrArg (MvPolynomial.eval ![0, 0, 1]) h0
      rw [eval_evalZeroVar, map_zero] at hv
      simp only [D_den, map_add, map_mul, eval_C, eval_X, update_self, update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        update_of_ne (by decide : (2 : Fin 3) ≠ 0), Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, mul_one] at hv
      exact mul_ne_zero (mul_ne_zero hh1 hβ0) hβ3 hv
    rw [hN0, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right hD0_ne
  let H0a := pderiv 0 H0
  have hH0_eq1 : H0 = X 0 * H0a := by
    have := eq_X_mul_pderiv_add_evalZeroVar (hH0_deg 0); rw [hH0_0, add_zero] at this; exact this
  -- Step 2: `evalZeroVar 1 H0a = 0`, so `H0 = X 0 * X 1 * H0b`!
  have hH0a_1 : evalZeroVar 1 H0a = 0 := by
    have h1 := congrArg (evalZeroVar 1) heq
    rw [hH0_eq1, evalZeroVar_mul, evalZeroVar_mul, evalZeroVar_mul,
      evalZeroVar_X_of_ne (by decide : (0 : Fin 3) ≠ 1)] at h1
    have hN1 : evalZeroVar 1 N = 0 := by
      dsimp only [N]; simp only [evalZeroVar_mul, evalZeroVar_X_self, mul_zero, zero_mul]
    have hD1_ne : evalZeroVar 1 D_den ≠ 0 := fun h0 ↦ by
      have hv := congrArg (MvPolynomial.eval ![0, 0, 1]) h0
      rw [eval_evalZeroVar, map_zero] at hv
      simp only [D_den, map_add, map_mul, eval_C, eval_X, update_self, update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        update_of_ne (by decide : (2 : Fin 3) ≠ 1), Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, mul_one] at hv
      exact mul_ne_zero (mul_ne_zero hh1 hβ0) hβ3 hv
    rw [hN1, mul_zero] at h1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hD1_ne)).resolve_left (X_ne_zero 0)
  let H0b := pderiv 1 H0a
  have hH0_eq2 : H0 = X 0 * X 1 * H0b := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (w₀ := 1) ((degreeOf_pderiv_le 0 1 H0).trans (hH0_deg 1))
    change H0a = X 1 * H0b + evalZeroVar 1 H0a at hdec
    rw [hH0a_1, add_zero] at hdec; rw [hH0_eq1, hdec]; ring
  have hH0b_not0 : (0 : Fin 3) ∉ H0b.vars := fun hm ↦
    notMem_vars_pderiv_of_degreeOf_le_one (hH0_deg 0) (vars_pderiv_sub 1 H0a hm)
  have hH0b_not1 : (1 : Fin 3) ∉ H0b.vars :=
    notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le 0 1 H0).trans (hH0_deg 1))
  have hH0b_deg2 : H0b.degreeOf 2 ≤ 1 :=
    (degreeOf_pderiv_le 1 2 H0a).trans ((degreeOf_pderiv_le 0 2 H0).trans (hH0_deg 2))
  let c0 : K := eval ![0, 0, 0] H0b
  let c1 : K := eval ![0, 0, 0] (pderiv 2 H0b)
  have hH0b_lin : H0b = C c0 + C c1 * X 2 := by
    have hconst (R : MvPolynomial (Fin 3) K) (h0 : (0 : Fin 3) ∉ R.vars) (h1 : (1 : Fin 3) ∉ R.vars) (h2 : (2 : Fin 3) ∉ R.vars) :
        R = C (eval ![0, 0, 0] R) := by
      have hvars : R.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        fin_cases i <;> [exact h0 hi; exact h1 hi; exact h2 hi]
      ext m; by_cases hm : m = 0
      · subst hm; simp only [coeff_C, ↓reduceIte, eval_eq']
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b hb hb0; exfalso
          obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by by_contra hall; push Not at hall; exact hb0 (Finsupp.ext hall)
          have : i ∈ R.vars := (mem_vars_iff_mem_support i).mpr ⟨b, hb, Finsupp.mem_support_iff.mpr hi⟩
          rw [hvars] at this; exact Finset.notMem_empty i this
        · intro h0'; simp [MvPolynomial.notMem_support_iff.mp h0']
      · rw [coeff_C, if_neg (Ne.symm hm)]
        by_contra hmc
        obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
        have : i ∈ R.vars := (mem_vars_iff_mem_support i).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hmc, Finsupp.mem_support_iff.mpr hi⟩
        rw [hvars] at this; exact Finset.notMem_empty i this
    have hdec := eq_X_mul_pderiv_add_evalZeroVar hH0b_deg2
    have he0 : evalZeroVar 2 H0b = C c0 := by
      have h1 := hconst (evalZeroVar 2 H0b) (fun hm ↦ hH0b_not0 (vars_evalZeroVar_subset _ _ hm))
        (fun hm ↦ hH0b_not1 (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar _ _)
      have hev : eval ![0, 0, 0] (evalZeroVar 2 H0b) = c0 := by
        rw [eval_evalZeroVar]; refine congrArg (fun f ↦ eval f H0b) (funext fun i ↦ ?_); fin_cases i <;> simp
      rwa [hev] at h1
    have hp1 : pderiv 2 H0b = C c1 := hconst (pderiv 2 H0b) (fun hm ↦ hH0b_not0 (vars_pderiv_sub _ _ hm))
      (fun hm ↦ hH0b_not1 (vars_pderiv_sub _ _ hm)) (notMem_vars_pderiv_of_degreeOf_le_one hH0b_deg2)
    rw [hdec, he0, hp1]; ring
  -- Step 3: Cancel `X 0 * X 1` and evaluate at `![0, 0, z]` as a `Polynomial K`!
  have hcan : (C c0 + C c1 * X 2) * D_den = H1 * C (g1 * βM) * (C βB + C αB * X 2) := by
    have h1 : X 0 * X 1 * ((C c0 + C c1 * X 2) * D_den - H1 * C (g1 * βM) * (C βB + C αB * X 2)) = 0 := by
      have h2 := heq; rw [hH0_eq2, hH0b_lin] at h2; dsimp only [N] at h2; linear_combination h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)))
  let h10 : K := eval ![0, 0, 0] (evalZeroVar 2 H1)
  let h11 : K := eval ![0, 0, 0] (pderiv 2 H1)
  have hp_z : (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X) * (Polynomial.C (h1 * β0 * β3) * Polynomial.X) =
      (Polynomial.C h10 + Polynomial.C h11 * Polynomial.X) * Polynomial.C (g1 * βM) *
        (Polynomial.C βB + Polynomial.C αB * Polynomial.X) := by
    refine Polynomial.funext fun z ↦ ?_
    have hv := congrArg (MvPolynomial.eval ![0, 0, z]) hcan
    have hH1_z : eval ![0, 0, z] H1 = h10 + h11 * z := by
      have hupd : (![0, 0, z] : Fin 3 → K) = update ![0, 0, 0] 2 z := funext fun i ↦ by fin_cases i <;> simp
      rw [hupd, eval_update_linear (hH1_deg 2)]; dsimp only [h10, h11]; ring
    simp only [D_den, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, hH1_z] at hv
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hv
  have hc1_eq : c0 * h1 * β0 * β3 = h11 * g1 * βM * βB := by
    have h0 := congrArg (Polynomial.eval 0) hp_z
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, zero_mul, add_zero] at h0
    have hh10 : h10 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_right hβB)).resolve_right (mul_ne_zero hg1 hβM)
    have h1' := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp_z
    have hL : ((Polynomial.C c0 + Polynomial.C c1 * Polynomial.X) * (Polynomial.C (h1 * β0 * β3) * Polynomial.X)).coeff 1 =
        c0 * h1 * β0 * β3 := by
      have hre : (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X) * (Polynomial.C (h1 * β0 * β3) * Polynomial.X) =
          Polynomial.X * (Polynomial.C (c0 * h1 * β0 * β3) + Polynomial.X * Polynomial.C (c1 * h1 * β0 * β3)) := by
        simp only [map_mul]; ring
      rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero]
    have hR : ((Polynomial.C h10 + Polynomial.C h11 * Polynomial.X) * Polynomial.C (g1 * βM) *
        (Polynomial.C βB + Polynomial.C αB * Polynomial.X)).coeff 1 = h11 * g1 * βM * βB := by
      rw [hh10, map_zero, zero_add]
      have hre : Polynomial.C h11 * Polynomial.X * Polynomial.C (g1 * βM) * (Polynomial.C βB + Polynomial.C αB * Polynomial.X) =
          Polynomial.X * (Polynomial.C (h11 * g1 * βM * βB) + Polynomial.X * Polynomial.C (h11 * g1 * βM * αB)) := by
        simp only [map_mul]; ring
      rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero]
    rw [hL, hR] at h1'; exact h1'
  have hc2_eq : c1 * h1 * β0 * β3 = h11 * g1 * βM * αB := by
    have h0 := congrArg (Polynomial.eval 0) hp_z
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      mul_zero, zero_mul, add_zero] at h0
    have hh10 : h10 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_right hβB)).resolve_right (mul_ne_zero hg1 hβM)
    have h2' := congrArg (fun p : Polynomial K ↦ p.coeff 2) hp_z
    have hL : ((Polynomial.C c0 + Polynomial.C c1 * Polynomial.X) * (Polynomial.C (h1 * β0 * β3) * Polynomial.X)).coeff 2 =
        c1 * h1 * β0 * β3 := by
      have hre : (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X) * (Polynomial.C (h1 * β0 * β3) * Polynomial.X) =
          Polynomial.X * (Polynomial.C (c0 * h1 * β0 * β3) + Polynomial.X * Polynomial.C (c1 * h1 * β0 * β3)) := by
        simp only [map_mul]; ring
      rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C, if_neg one_ne_zero, zero_add,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
    have hR : ((Polynomial.C h10 + Polynomial.C h11 * Polynomial.X) * Polynomial.C (g1 * βM) *
        (Polynomial.C βB + Polynomial.C αB * Polynomial.X)).coeff 2 = h11 * g1 * βM * αB := by
      rw [hh10, map_zero, zero_add]
      have hre : Polynomial.C h11 * Polynomial.X * Polynomial.C (g1 * βM) * (Polynomial.C βB + Polynomial.C αB * Polynomial.X) =
          Polynomial.X * (Polynomial.C (h11 * g1 * βM * βB) + Polynomial.X * Polynomial.C (h11 * g1 * βM * αB)) := by
        simp only [map_mul]; ring
      rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C, if_neg one_ne_zero, zero_add,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
    rw [hL, hR] at h2'; exact h2'
  have hc1βB : c1 * βB = c0 * αB := by
    have hfac : (h1 * β0 * β3) * (c1 * βB - c0 * αB) = 0 := by linear_combination βB * hc2_eq - αB * hc1_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hh1 hβ0) hβ3))
  -- Step 4: Set `lam := c0 / (g1 * βM * βB)` and finish!
  let lam : K := c0 / (g1 * βM * βB)
  have hc0_lam : c0 = lam * (g1 * βM) * βB := by
    dsimp only [lam]; field_simp [hg1, hβM, hβB]
  have hc1_lam : c1 = lam * (g1 * βM) * αB := by
    have hfac : βB * (c1 - lam * (g1 * βM) * αB) = 0 := by rw [mul_sub, mul_comm βB c1, hc1βB, hc0_lam]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hβB)
  have hH0_lam : H0 = C lam * N := by
    rw [hH0_eq2, hH0b_lin, hc0_lam, hc1_lam]; dsimp only [N]; simp only [map_mul]; ring
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    have hv := congrArg (MvPolynomial.eval ![1, 1, 0]) h0
    simp only [N, map_zero, map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, add_zero] at hv
    exact mul_ne_zero (mul_ne_zero hg1 hβM) hβB hv
  have hH1_lam : H1 = C lam * D_den := by
    have h1 : N * (H1 - C lam * D_den) = 0 := by rw [hH0_lam] at heq; linear_combination -heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hN_ne)
  exact ⟨lam, hH0_lam, hH1_lam⟩

set_option maxHeartbeats 800000 in
/-- **Equation `(4.12)` + `(4.13)` trivariate extraction:**
Produces an `a04V`-free nonzero guard `G_base` such that for every `a` with `a a04V = 0` and `eval a G_base ≠ 0`,
there exists `lam : K` giving all 16 `D a b` via `(4.12)` — in particular:
- if `D a false false true true = 0`, then `∀ b0 b1 b2 b3, D a b0 b1 b2 b3 = 0`;
- if `D a false false true true ≠ 0`, then `D a true true false false ≠ 0` AND all three `(4.13)` relations hold! -/
private theorem case4C_eq_4_12_triv [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) :
    ∃ G_base : MvPolynomial (InitialVertex 4) K, G_base ≠ 0 ∧ a04V ∉ G_base.vars ∧
      ∀ a : InitialData 4 K, a a04V = 0 → eval a G_base ≠ 0 →
        let v0 := w2Sub 2 3 (by decide)
        let v1 := w2Sub 0 2 (by decide)
        let v2 := w1Sub 2
        let v3 := w3Sub 1
        let D (b0 b1 b2 b3 : Bool) : K :=
          eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 fac.F) * eval (upperProf Q a 1) fac.G -
          eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 fac.G) * eval (upperProf Q a 1) fac.F
        eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 ∧
        eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 ∧
        eval (upperProf Q a 1) fac.G ≠ 0 ∧
        eval (a ∘ lowerInitSub 1) (rename tuple3 fac.βt) ≠ 0 ∧
        eval (a ∘ lowerInitSub 1) (rename tuple0 fac.βt) ≠ 0 ∧
        eval (a ∘ lowerInitSub 1) (rename tupleBot fac.βt) ≠ 0 ∧
        (D false false true true = 0 → ∀ b0 b1 b2 b3 : Bool, D b0 b1 b2 b3 = 0) ∧
        (D false false true true ≠ 0 →
          D true true false false ≠ 0 ∧
          D true false true true * eval (a ∘ lowerInitSub 1) (rename tuple3 fac.βt) =
            D false false true true * eval (a ∘ lowerInitSub 1) (rename tuple3 fac.αt) ∧
          D false true true true * eval (a ∘ lowerInitSub 1) (rename tuple0 fac.βt) =
            D false false true true * eval (a ∘ lowerInitSub 1) (rename tuple0 fac.αt) ∧
          D true true true false * eval (a ∘ lowerInitSub 1) (rename tupleBot fac.βt) =
            D true true false false * eval (a ∘ lowerInitSub 1) (rename tupleBot fac.αt)) := by
  letI : DecidableEq K := Classical.decEq K
  have hMA := fac.c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 fac.c.d.hyp).1
  have hFp := fac.F_props
  have hGp := fac.G_props
  have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
    fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hβ0_ne : rename tuple0 fac.βt ≠ 0 := fun h0 ↦ fac.hβt_ne (rename_injective _ tuple0_injective (h0.trans (map_zero _).symm))
  have hβ3_ne : rename tuple3 fac.βt ≠ 0 := fun h0 ↦ fac.hβt_ne (rename_injective _ tuple3_injective (h0.trans (map_zero _).symm))
  have hβB_ne : rename tupleBot fac.βt ≠ 0 := fun h0 ↦ fac.hβt_ne (rename_injective _ tupleBot_injective (h0.trans (map_zero _).symm))
  have hβM_ne : rename tupleM fac.βt ≠ 0 := fun h0 ↦ fac.hβt_ne (rename_injective _ tupleM_injective (h0.trans (map_zero _).symm))
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  have hfg_le2_or_y2 (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
      (b0 b1 b2 b3 : Bool) :
      ∀ u ∈ (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 :=
    expand4_coeff_s8_vars hRdeg hR12 hR0 hR3 b0 b1 b2 b3
  -- Guard factors on `L₄'|_{a04V=0}` (peeling `a14V`, then `u5V`, keeping `a04V` absent!):
  let Q4A0 := rename (lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q))
  let Q4B := rename (lowerInitSub 4) fac.c.d.Bhat
  have hQ4A0_deg14 : Q4A0.degreeOf a14V ≤ 1 := by
    rw [show a14V = lowerInitSub 4 (w3Sub 1) by decide, degreeOf_rename_of_injective (lowerInitSub_injective 4)]
    exact (degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)
  have hQ4B_deg14 : Q4B.degreeOf a14V ≤ 1 := by
    rw [show a14V = lowerInitSub 4 (w3Sub 1) by decide, degreeOf_rename_of_injective (lowerInitSub_injective 4)]
    exact fac.c.d.hBhat_deg _
  have hQ4A0_deg_u5 : (nzVar a14V Q4A0).degreeOf u5V ≤ 1 := by
    have hd : Q4A0.degreeOf u5V ≤ 1 := by
      rw [show u5V = lowerInitSub 4 (w2Sub 2 3 (by decide)) by decide, degreeOf_rename_of_injective (lowerInitSub_injective 4)]
      exact (degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)
    unfold nzVar; split_ifs
    · exact (degreeOf_evalZeroVar_le _ _ _).trans hd
    · exact (degreeOf_pderiv_le _ _ _).trans hd
  have hQ4B_deg_u5 : (nzVar a14V Q4B).degreeOf u5V ≤ 1 := by
    have hd : Q4B.degreeOf u5V ≤ 1 := by
      rw [show u5V = lowerInitSub 4 (w2Sub 2 3 (by decide)) by decide, degreeOf_rename_of_injective (lowerInitSub_injective 4)]
      exact fac.c.d.hBhat_deg _
    unfold nzVar; split_ifs
    · exact (degreeOf_evalZeroVar_le _ _ _).trans hd
    · exact (degreeOf_pderiv_le _ _ _).trans hd
  have hnumG_ne : evalZeroVar a04V (numU01 (Q := Q) 1 fac.G) ≠ 0 := by
    have hS0 : ∀ w ∈ ({a04V} : Finset (InitialVertex 4)), w = a04V ∨ w = a14V ∨ w = u5V :=
      fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw)
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 fac.c.d (Or.inr rfl) hGp.1 hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 hS0
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have h1 : update a₀ a04V 0 = a₀ := by rw [← ha₀ a04V (by simp), update_eq_self]
    rw [map_zero, eval_evalZeroVar, h1] at this; exact hne this
  let G_base : MvPolynomial (InitialVertex 4) K :=
    X a34V *
    rename (lowerInitSub 0) fac.Htilde * rename (lowerInitSub 0) (rename tuple0 fac.βt) *
    rename (lowerInitSub 0) (rename tuple3 fac.βt) * rename (lowerInitSub 0) fac.F *
    rename (lowerInitSub 1) fac.Htilde * rename (lowerInitSub 1) fac.G0 *
    rename (lowerInitSub 1) (rename tuple0 fac.βt) * rename (lowerInitSub 1) (rename tuple3 fac.βt) *
    rename (lowerInitSub 1) (rename tupleBot fac.βt) * rename (lowerInitSub 1) (rename tupleM fac.βt) *
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    nzVar u5V (nzVar a14V Q4A0) * nzVar u5V (nzVar a14V Q4B) *
    evalZeroVar a04V (numU01 (Q := Q) 1 fac.G)
  have hG_base_ne : G_base ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (X_ne_zero a34V) (hren 0 _ fac.hH_ne)) (hren 0 _ hβ0_ne)) (hren 0 _ hβ3_ne)) (hren 0 _ hFp.1))
      (hren 1 _ fac.hH_ne)) (hren 1 _ fac.hG0_ne)) (hren 1 _ hβ0_ne)) (hren 1 _ hβ3_ne))
      (hren 1 _ hβB_ne)) (hren 1 _ hβM_ne)) (hren 2 _ hA_ne)) (hren 3 _ hA_ne))
      (nzVar_ne_zero (nzVar_ne_zero (hren 4 _ fac.c.d.hA_y0_ne) hQ4A0_deg14) hQ4A0_deg_u5))
      (nzVar_ne_zero (nzVar_ne_zero (hren 4 _ fac.c.d.hBhat_ne) hQ4B_deg14) hQ4B_deg_u5)) hnumG_ne
  have hG_base_not_a04 : a04V ∉ G_base.vars := by
    have hmul : ∀ {P1 P2 : MvPolynomial (InitialVertex 4) K}, a04V ∉ P1.vars → a04V ∉ P2.vars → a04V ∉ (P1 * P2).vars :=
      fun h1 h2 hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
    have hLm (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (P : MvPolynomial NonTop4 K) : a04V ∉ (rename (lowerInitSub m) P).vars := fun hm' ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm')
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a04V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
    have hL0 (P : MvPolynomial NonTop4 K) (h3 : w3Sub 3 ∉ P.vars) : a04V ∉ (rename (lowerInitSub 0) P).vars := fun hm' ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) P hm')
      exact h3 ((lowerInitSub_injective 0 (heq.trans (by decide : a04V = lowerInitSub 0 (w3Sub 3)))) ▸ hu)
    have hL4 (P : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ P.vars) : a04V ∉ (rename (lowerInitSub 4) P).vars := fun hm' ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) P hm')
      exact h0 ((lowerInitSub_injective 4 (heq.trans (by decide : a04V = lowerInitSub 4 (w3Sub 0)))) ▸ hu)
    exact hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
      (by simp [MvPolynomial.vars_X, (by decide : a04V ≠ a34V)])
      (hL0 _ fac.hH_not.2.2)) (hL0 _ (tuple_notMem_excluded 2 fac.βt).2.2))
      (hL0 _ (tuple_notMem_excluded 1 fac.βt).2.2)) (hL0 _ hFp.2.2.2.1))
      (hLm 1 (Or.inl rfl) _)) (hLm 1 (Or.inl rfl) _)) (hLm 1 (Or.inl rfl) _)) (hLm 1 (Or.inl rfl) _))
      (hLm 1 (Or.inl rfl) _)) (hLm 1 (Or.inl rfl) _)) (hLm 2 (Or.inr (Or.inl rfl)) _)) (hLm 3 (Or.inr (Or.inr rfl)) _))
      (fun hm ↦ hL4 _ (notMem_vars_evalZeroVar _ _) (nzVar_vars_subset _ _ (nzVar_vars_subset _ _ hm))))
      (fun hm ↦ hL4 _ fac.c.d.hnot0 (nzVar_vars_subset _ _ (nzVar_vars_subset _ _ hm))))
      (notMem_vars_evalZeroVar _ _)
  refine ⟨G_base, hG_base_ne, hG_base_not_a04, fun a ha04 haG ↦ ?_⟩
  dsimp only [G_base] at haG; simp only [map_mul, eval_X, eval_rename] at haG
  have hnumG_a := right_ne_zero_of_mul haG; have h15 := left_ne_zero_of_mul haG
  have hnz4B := right_ne_zero_of_mul h15; have h14 := left_ne_zero_of_mul h15
  have hnz4A := right_ne_zero_of_mul h14; have h13 := left_ne_zero_of_mul h14
  have hA3 := right_ne_zero_of_mul h13; have h12 := left_ne_zero_of_mul h13
  have hA2 := right_ne_zero_of_mul h12; have h11 := left_ne_zero_of_mul h12
  have hβM_1 := right_ne_zero_of_mul h11; have h10 := left_ne_zero_of_mul h11
  have hβB_1 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
  have hβ3_1 := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
  have hβ0_1 := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
  have hg1 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
  have hh1 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
  have hF_0 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
  have hβ3_0 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
  have hβ0_0 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
  have hH_0 := right_ne_zero_of_mul h2
  have ha34 := left_ne_zero_of_mul h2
  rw [← eval_rename] at hβM_1 hβB_1 hβ3_1 hβ0_1 hβ3_0 hβ0_0
  have hG_U1_ne : eval (upperProf Q a 1) fac.G ≠ 0 := fun h0 ↦ hnumG_a (by
    have hupd0 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
    rw [eval_evalZeroVar, hupd0, eval_numU01 fac.c.d (Or.inr rfl) hGp.2.2.2.2 hGp.2.2.1 hGp.2.2.2.1 a hA2 hA3, h0, mul_zero])
  -- Set up `upd3 a (X, Y, Z)` replacing `(a01V, a14V, u5V) ↦ (v 0, v 1, v 2)`:
  let upd3 (v : Fin 3 → K) : InitialData 4 K := update (update (update a a01V (v 0)) a14V (v 1)) u5V (v 2)
  have hupd3_0 (v : Fin 3 → K) : upd3 v a01V = v 0 := by
    dsimp only [upd3]; rw [update_of_ne (by decide : a01V ≠ u5V), update_of_ne (by decide : a01V ≠ a14V), update_self]
  have hupd3_1 (v : Fin 3 → K) : upd3 v a14V = v 1 := by
    dsimp only [upd3]; rw [update_of_ne (by decide : a14V ≠ u5V), update_self]
  have hupd3_2 (v : Fin 3 → K) : upd3 v u5V = v 2 := update_self _ _ _
  have hupd3_ne (v : Fin 3 → K) (w : InitialVertex 4) (h0 : w ≠ a01V) (h1 : w ≠ a14V) (h2 : w ≠ u5V) :
      upd3 v w = a w := by dsimp only [upd3]; rw [update_of_ne h2, update_of_ne h1, update_of_ne h0]
  have hupd3_L23 (m : Fin 5) (hm : m = 2 ∨ m = 3) (v : Fin 3 → K) :
      upd3 v ∘ lowerInitSub m = a ∘ lowerInitSub m := funext fun u ↦ by
    dsimp only [Function.comp_apply]
    refine hupd3_ne v _ ?_ ?_ ?_
    · intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a01V.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
      rw [h1, h2'] at this; exact Bool.false_ne_true this
    · intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : a14V.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
      rw [h1, h2'] at this; exact Bool.false_ne_true this
    · intro heq
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2' : u5V.1 m = true := by rcases hm with rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
      rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hupd3_L01_V12 (m : Fin 5) (hm : m = 0 ∨ m = 1) (R : MvPolynomial NonTop4 K)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (v : Fin 3 → K) :
      eval (upd3 v ∘ lowerInitSub m) R = eval (a ∘ lowerInitSub m) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    dsimp only [Function.comp_apply]
    refine hupd3_ne v _ ?_ ?_ ?_
    · intro heq; rcases hm with rfl | rfl
      · exact hR0 ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
      · exact hR0 ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
    · intro heq; rcases hm with rfl | rfl
      · have h1 : (lowerInitSub 0 u).1 0 = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2' : a14V.1 0 = true := by decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
      · exact hR3 ((lowerInitSub_injective 1 (heq.trans (by decide : a14V = lowerInitSub 1 (w3Sub 3)))) ▸ hu)
    · intro heq; rcases hm with rfl | rfl
      · exact hR12 ((lowerInitSub_injective 0 (heq.trans (by decide : u5V = lowerInitSub 0 w12Sub))) ▸ hu)
      · exact hR12 ((lowerInitSub_injective 1 (heq.trans (by decide : u5V = lowerInitSub 1 w12Sub))) ▸ hu)
  have hupd3_U1_V12 (R : MvPolynomial NonTop4 K) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (v : Fin 3 → K) :
      eval (upperProf Q (upd3 v) 1) R = eval (upperProf Q a 1) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 1 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 u hw]
      refine hupd3_ne v _ ?_ ?_ ?_
      · intro heq
        have h1 := upperInitMap_012_bit_self 1 u hw
        have h2' : a01V.1 1 = false := by decide
        rw [heq, h2'] at h1; exact Bool.false_ne_true h1
      · intro heq
        have h1 := upperInitMap_012_bit_self 1 u hw
        have h2' : a14V.1 1 = false := by decide
        rw [heq, h2'] at h1; exact Bool.false_ne_true h1
      · intro heq
        have h1 := upperInitMap_012_bit_self 1 u hw
        have h2' : u5V.1 1 = false := by decide
        rw [heq, h2'] at h1; exact Bool.false_ne_true h1
    · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ x : NonTop4, Cube.weight x.1 < 4 by decide) u; omega
      have hmem := (show ∀ x : NonTop4, Cube.weight x.1 = 3 →
        x = w3Sub 0 ∨ x = w3Sub 1 ∨ x = w3Sub 2 ∨ x = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu hR0
      · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hupd3_L23 2 (Or.inl rfl) v]
      · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hupd3_L23 3 (Or.inr rfl) v]
      · exact absurd hu hR3
  have hupd3_U2_S8 (R : MvPolynomial NonTop4 K) (hR : ∀ u ∈ R.vars, (Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2) ∧
      u ≠ v0 ∧ u ≠ v1 ∧ u ≠ v2) (v : Fin 3 → K) :
      eval (upperProf Q (upd3 v) 2) R = eval (upperProf Q a 2) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    rcases (hR u hu).1 with hw | rfl
    · have hlt := upperInitMap_weight_lt4 2 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw]
      refine hupd3_ne v _ ?_ ?_ ?_
      · intro heq; exact (hR u hu).2.1 (upperInitMap_inj_on_le2 2 u v0 hw (by decide) (heq.trans (by decide)))
      · intro heq; exact (hR u hu).2.2.1 (upperInitMap_inj_on_le2 2 u v1 hw (by decide) (heq.trans (by decide)))
      · intro heq; exact (hR u hu).2.2.2 (upperInitMap_inj_on_le2 2 u v2 hw (by decide) (heq.trans (by decide)))
    · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        lowerZ_id_eq hMA, lowerZ_id_eq hMA, hupd3_L23 3 (Or.inr rfl) v]
  let mk3 (P : MvPolynomial (InitialVertex 4) K) : MvPolynomial (Fin 3) K :=
    MvPolynomial.aeval
      (fun w ↦ if w = a01V then X 0 else if w = a14V then X 1 else if w = u5V then X 2 else C (a w)) P
  have hmk3_ev (P : MvPolynomial (InitialVertex 4) K) (v : Fin 3 → K) :
      eval v (mk3 P) = eval (upd3 v) P := by
    induction P using MvPolynomial.induction_on with
    | C c => simp [mk3, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp only [mk3, map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p w hp =>
      simp only [mk3, map_mul, MvPolynomial.aeval_X, eval_X] at hp ⊢
      rw [hp]; congr 1
      by_cases h0 : w = a01V; subst h0; simp [hupd3_0]
      by_cases h1 : w = a14V; subst h1; simp [h0, hupd3_1]
      by_cases h2 : w = u5V; subst h2; simp [h0, h1, hupd3_2]
      simp [h0, h1, h2, hupd3_ne v w h0 h1 h2]
  have hmk3_ne (P : MvPolynomial (InitialVertex 4) K)
      (hd14 : P.degreeOf a14V ≤ 1) (hdu5 : (nzVar a14V P).degreeOf u5V ≤ 1)
      (h0 : a01V ∉ P.vars) (hval : eval a (nzVar u5V (nzVar a14V P)) ≠ 0) :
      mk3 P ≠ 0 := by
    intro hzero
    have hvan_yz (y z : K) : eval (update (update a a14V y) u5V z) P = 0 := by
      have h1 := congrArg (MvPolynomial.eval ![0, y, z]) hzero
      rw [hmk3_ev, map_zero] at h1
      have harg : eval (upd3 ![0, y, z]) P = eval (update (update a a14V y) u5V z) P := by
        refine eval_eq_of_eq_on_vars fun w hw ↦ ?_
        dsimp only [upd3]
        by_cases hz : w = u5V; subst hz; simp
        rw [update_of_ne hz, update_of_ne hz]
        by_cases hy : w = a14V; subst hy; simp
        rw [update_of_ne hy, update_of_ne hy, update_of_ne (fun (he : w = a01V) ↦ h0 (he ▸ hw))]
      rwa [← harg]
    have hvan_z (z : K) : eval (update a u5V z) (nzVar a14V P) = 0 := by
      have hlin (y : K) : eval (update a u5V z) (evalZeroVar a14V P) + y * eval (update a u5V z) (pderiv a14V P) = 0 := by
        rw [← eval_update_linear hd14 (update a u5V z) y, Function.update_comm (by decide : u5V ≠ a14V)]; exact hvan_yz y z
      have hc0 : eval (update a u5V z) (evalZeroVar a14V P) = 0 := by simpa using hlin 0
      have hc1 : eval (update a u5V z) (pderiv a14V P) = 0 := by have := hlin 1; rw [hc0, zero_add, one_mul] at this; exact this
      rcases nzVar_eq_or a14V P with h | h <;> rw [h] <;> assumption
    have hlin2 (z : K) : eval a (evalZeroVar u5V (nzVar a14V P)) + z * eval a (pderiv u5V (nzVar a14V P)) = 0 := by
      rw [← eval_update_linear hdu5 a z]; exact hvan_z z
    have hc0 : eval a (evalZeroVar u5V (nzVar a14V P)) = 0 := by simpa using hlin2 0
    have hc1 : eval a (pderiv u5V (nzVar a14V P)) = 0 := by have := hlin2 1; rw [hc0, zero_add, one_mul] at this; exact this
    apply hval
    rcases nzVar_eq_or u5V (nzVar a14V P) with h | h <;> rw [h] <;> assumption
  have hnot_a01_L4 (R : MvPolynomial NonTop4 K) : a01V ∉ (rename (lowerInitSub 4) R).vars := fun hm ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R hm)
    have h1 : (lowerInitSub 4 u).1 4 = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : a01V.1 4 = true := by decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 4) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hq4A0_ne : mk3 Q4A0 ≠ 0 := hmk3_ne Q4A0 hQ4A0_deg14 hQ4A0_deg_u5 (hnot_a01_L4 _) hnz4A
  have hq4B_ne : mk3 Q4B ≠ 0 := hmk3_ne Q4B hQ4B_deg14 hQ4B_deg_u5 (hnot_a01_L4 _) hnz4B
  -- Build `H0, H1, N, D_den : MvPolynomial (Fin 3) K`!
  let D (b0 b1 b2 b3 : Bool) : K :=
    eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 fac.F) * eval (upperProf Q a 1) fac.G -
    eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 fac.G) * eval (upperProf Q a 1) fac.F
  let H0 : MvPolynomial (Fin 3) K :=
    ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
      C (D b0 b1 b2 false) * (if b0 then X 0 else 1) * (if b1 then X 1 else 1) * (if b2 then X 2 else 1)
  let H1 : MvPolynomial (Fin 3) K :=
    ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
      C (D b0 b1 b2 true) * (if b0 then X 0 else 1) * (if b1 then X 1 else 1) * (if b2 then X 2 else 1)
  set h1v := eval (a ∘ lowerInitSub 1) fac.Htilde
  set g1v := eval (a ∘ lowerInitSub 1) fac.G0
  set β0v := eval (a ∘ lowerInitSub 1) (rename tuple0 fac.βt)
  set α0v := eval (a ∘ lowerInitSub 1) (rename tuple0 fac.αt)
  set β3v := eval (a ∘ lowerInitSub 1) (rename tuple3 fac.βt)
  set α3v := eval (a ∘ lowerInitSub 1) (rename tuple3 fac.αt)
  set βBv := eval (a ∘ lowerInitSub 1) (rename tupleBot fac.βt)
  set αBv := eval (a ∘ lowerInitSub 1) (rename tupleBot fac.αt)
  set βMv := eval (a ∘ lowerInitSub 1) (rename tupleM fac.βt)
  set αMv := eval (a ∘ lowerInitSub 1) (rename tupleM fac.αt)
  let N : MvPolynomial (Fin 3) K := C (g1v * βMv) * X 0 * X 1 * (C βBv + C αBv * X 2)
  let D_den : MvPolynomial (Fin 3) K :=
    C h1v * X 2 * (C β0v + C α0v * X 1) * (C β3v + C α3v * X 0) +
    C (g1v * αMv) * X 0 * X 1 * (C βBv + C αBv * X 2)
  have hD_den_ne : D_den ≠ 0 := fun h0 ↦ by
    have hv := congrArg (MvPolynomial.eval ![0, 0, 1]) h0
    simp only [D_den, map_zero, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, mul_one] at hv
    exact mul_ne_zero (mul_ne_zero hh1 hβ0_1) hβ3_1 hv
  -- Auxiliary `L₀'` guards in `(X, Y, Z)`!
  let qA0 : MvPolynomial (Fin 3) K :=
    C (eval (a ∘ lowerInitSub 0) fac.Htilde * eval (a ∘ lowerInitSub 0) (rename tuple0 fac.βt)) *
      X 2 * (C (eval (a ∘ lowerInitSub 0) (rename tuple3 fac.βt)) + C (eval (a ∘ lowerInitSub 0) (rename tuple3 fac.αt)) * X 0)
  have hqA0_ne : qA0 ≠ 0 := fun h0 ↦ by
    have hv := congrArg (MvPolynomial.eval ![0, 0, 1]) h0
    simp only [qA0, map_zero, map_mul, map_add, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero, mul_one] at hv
    exact mul_ne_zero (mul_ne_zero hH_0 hβ0_0) hβ3_0 hv
  let qB0 : MvPolynomial (Fin 3) K :=
    C (eval (a ∘ lowerInitSub 0) fac.G0 * eval (a ∘ lowerInitSub 0) (rename tupleM fac.βt)) *
      (C (eval (a ∘ lowerInitSub 0) (rename tupleBot fac.βt)) + C (eval (a ∘ lowerInitSub 0) (rename tupleBot fac.αt)) * X 2)
  have hqB0_ne : qB0 ≠ 0 := fun h0 ↦ by
    have hv := congrArg (MvPolynomial.eval ![0, 0, 0]) h0
    simp only [qB0, map_zero, map_mul, map_add, eval_C, eval_X, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at hv
    apply hF_0; dsimp only [Case4CFacData.F]; simp only [map_mul]; linear_combination hv
  -- Prove `H0 * D_den = H1 * N` on the dense open locus `X 0 * D_den * qA0 * qB0 * mk3 Q4A0 * mk3 Q4B ≠ 0`!
  have hHD_eq : H0 * D_den = H1 * N := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := X 0 * D_den * qA0 * qB0 * mk3 Q4A0 * mk3 Q4B)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) hD_den_ne) hqA0_ne) hqB0_ne) hq4A0_ne) hq4B_ne)
      fun v hv ↦ ?_)
    simp only [map_mul, eval_X, hmk3_ev] at hv
    have h4B_v := right_ne_zero_of_mul hv; have h5' := left_ne_zero_of_mul hv
    have h4A0_v := right_ne_zero_of_mul h5'; have h4' := left_ne_zero_of_mul h5'
    have hqB0_v := right_ne_zero_of_mul h4'; have h3' := left_ne_zero_of_mul h4'
    have hqA0_v := right_ne_zero_of_mul h3'; have h2' := left_ne_zero_of_mul h3'
    have hD_v := right_ne_zero_of_mul h2'
    have hv0 := left_ne_zero_of_mul h2'
    have hAL1_eq : eval (upd3 v ∘ lowerInitSub 1) (topASub Q) = eval v D_den := by
      conv_lhs => rw [fac.hA_fac]
      simp only [map_add, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 1 w12Sub = u5V by decide,
        show lowerInitSub 1 (w3Sub 0) = a01V by decide,
        show lowerInitSub 1 (w3Sub 3) = a14V by decide, hupd3_0, hupd3_1, hupd3_2,
        hupd3_L01_V12 1 (Or.inr rfl) fac.Htilde fac.hH_not.1 fac.hH_not.2.1 fac.hH_not.2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) fac.G0 fac.hG0_not.1 fac.hG0_not.2.1 fac.hG0_not.2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tuple0 fac.βt) (tuple_notMem_excluded 2 fac.βt).1 (tuple_notMem_excluded 2 fac.βt).2.1 (tuple_notMem_excluded 2 fac.βt).2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tuple0 fac.αt) (tuple_notMem_excluded 2 fac.αt).1 (tuple_notMem_excluded 2 fac.αt).2.1 (tuple_notMem_excluded 2 fac.αt).2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tuple3 fac.βt) (tuple_notMem_excluded 1 fac.βt).1 (tuple_notMem_excluded 1 fac.βt).2.1 (tuple_notMem_excluded 1 fac.βt).2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tuple3 fac.αt) (tuple_notMem_excluded 1 fac.αt).1 (tuple_notMem_excluded 1 fac.αt).2.1 (tuple_notMem_excluded 1 fac.αt).2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tupleBot fac.βt) (tuple_notMem_excluded 0 fac.βt).1 (tuple_notMem_excluded 0 fac.βt).2.1 (tuple_notMem_excluded 0 fac.βt).2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tupleBot fac.αt) (tuple_notMem_excluded 0 fac.αt).1 (tuple_notMem_excluded 0 fac.αt).2.1 (tuple_notMem_excluded 0 fac.αt).2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tupleM fac.αt) (tuple_notMem_excluded 3 fac.αt).1 (tuple_notMem_excluded 3 fac.αt).2.1 (tuple_notMem_excluded 3 fac.αt).2.2 v]
      simp only [D_den, map_add, map_mul, eval_C, eval_X]; ring
    have hBL1_eq : v 0 * v 1 * eval (upd3 v ∘ lowerInitSub 1) fac.c.d.Bhat = eval v N := by
      conv_lhs => arg 2; rw [fac.hBhat_fac]
      simp only [map_add, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 1 w12Sub = u5V by decide, hupd3_2,
        hupd3_L01_V12 1 (Or.inr rfl) fac.G0 fac.hG0_not.1 fac.hG0_not.2.1 fac.hG0_not.2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tupleBot fac.βt) (tuple_notMem_excluded 0 fac.βt).1 (tuple_notMem_excluded 0 fac.βt).2.1 (tuple_notMem_excluded 0 fac.βt).2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tupleBot fac.αt) (tuple_notMem_excluded 0 fac.αt).1 (tuple_notMem_excluded 0 fac.αt).2.1 (tuple_notMem_excluded 0 fac.αt).2.2 v,
        hupd3_L01_V12 1 (Or.inr rfl) (rename tupleM fac.βt) (tuple_notMem_excluded 3 fac.βt).1 (tuple_notMem_excluded 3 fac.βt).2.1 (tuple_notMem_excluded 3 fac.βt).2.2 v]
      simp only [N, map_add, map_mul, eval_C, eval_X]; ring
    have hAL0_eq : eval (upd3 v ∘ lowerInitSub 0) (evalZeroVar (w3Sub 3) (topASub Q)) = eval v qA0 := by
      rw [fac.hA_fac]
      simp only [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self,
        evalZeroVar_X_of_ne (by decide : w12Sub ≠ w3Sub 3),
        evalZeroVar_X_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
        evalZeroVar_eq_self_of_notMem_vars fac.hH_not.2.2,
        evalZeroVar_eq_self_of_notMem_vars (F := rename tuple0 fac.βt) (tuple0_eq_v12_fun ▸ (tuple_notMem_excluded 2 fac.βt).2.2),
        evalZeroVar_eq_self_of_notMem_vars (F := rename tuple3 fac.βt) (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 fac.βt).2.2),
        evalZeroVar_eq_self_of_notMem_vars (F := rename tuple3 fac.αt) (tuple3_eq_v12_fun ▸ (tuple_notMem_excluded 1 fac.αt).2.2),
        zero_mul, mul_zero, add_zero, zero_add]
      simp only [map_add, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 0 w12Sub = u5V by decide, show lowerInitSub 0 (w3Sub 0) = a01V by decide, hupd3_0, hupd3_2,
        hupd3_L01_V12 0 (Or.inl rfl) fac.Htilde fac.hH_not.1 fac.hH_not.2.1 fac.hH_not.2.2 v,
        hupd3_L01_V12 0 (Or.inl rfl) (rename tuple0 fac.βt) (tuple_notMem_excluded 2 fac.βt).1 (tuple_notMem_excluded 2 fac.βt).2.1 (tuple_notMem_excluded 2 fac.βt).2.2 v,
        hupd3_L01_V12 0 (Or.inl rfl) (rename tuple3 fac.βt) (tuple_notMem_excluded 1 fac.βt).1 (tuple_notMem_excluded 1 fac.βt).2.1 (tuple_notMem_excluded 1 fac.βt).2.2 v,
        hupd3_L01_V12 0 (Or.inl rfl) (rename tuple3 fac.αt) (tuple_notMem_excluded 1 fac.αt).1 (tuple_notMem_excluded 1 fac.αt).2.1 (tuple_notMem_excluded 1 fac.αt).2.2 v]
      simp only [qA0, map_add, map_mul, eval_C, eval_X]; ring
    have hBL0_eq : eval (upd3 v ∘ lowerInitSub 0) fac.c.d.Bhat = eval v qB0 := by
      conv_lhs => rw [fac.hBhat_fac]
      simp only [map_add, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 0 w12Sub = u5V by decide, hupd3_2,
        hupd3_L01_V12 0 (Or.inl rfl) fac.G0 fac.hG0_not.1 fac.hG0_not.2.1 fac.hG0_not.2.2 v,
        hupd3_L01_V12 0 (Or.inl rfl) (rename tupleBot fac.βt) (tuple_notMem_excluded 0 fac.βt).1 (tuple_notMem_excluded 0 fac.βt).2.1 (tuple_notMem_excluded 0 fac.βt).2.2 v,
        hupd3_L01_V12 0 (Or.inl rfl) (rename tupleBot fac.αt) (tuple_notMem_excluded 0 fac.αt).1 (tuple_notMem_excluded 0 fac.αt).2.1 (tuple_notMem_excluded 0 fac.αt).2.2 v,
        hupd3_L01_V12 0 (Or.inl rfl) (rename tupleM fac.βt) (tuple_notMem_excluded 3 fac.βt).1 (tuple_notMem_excluded 3 fac.βt).2.1 (tuple_notMem_excluded 3 fac.βt).2.2 v]
      simp only [qB0, map_add, map_mul, eval_C, eval_X]; ring
    have h411 := case4C_eq_4_11 fac (upd3 v)
      (by rw [hupd3_ne v a04V (by decide) (by decide) (by decide)]; exact ha04)
      (by rw [hupd3_0]; exact hv0)
      (by rw [hupd3_ne v a34V (by decide) (by decide) (by decide)]; exact ha34)
      (by rw [hAL0_eq]; exact hqA0_v)
      (by rw [hAL1_eq]; exact hD_v)
      (by rw [hupd3_L23 2 (Or.inl rfl) v]; exact hA2)
      (by rw [hupd3_L23 3 (Or.inr rfl) v]; exact hA3)
      (by rwa [eval_rename] at h4A0_v)
      (by rw [hBL0_eq]; exact hqB0_v)
      (by rwa [eval_rename] at h4B_v)
    rw [hupd3_U1_V12 fac.G hGp.2.2.1 hGp.2.2.2.1 v, hupd3_U1_V12 fac.F hFp.2.2.1 hFp.2.2.2.1 v] at h411
    have hU2_coords :
        upperProf Q (upd3 v) 2 v0 = v 0 ∧ upperProf Q (upd3 v) 2 v1 = v 1 ∧
        upperProf Q (upd3 v) 2 v2 = v 2 ∧ upperProf Q (upd3 v) 2 v3 = -eval v N / eval v D_den := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · have hlt := upperInitMap_weight_lt4 2 v0 (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 v0 (by decide),
          show upperInitMap 2 v0 = a01V by decide, hupd3_0]
      · have hlt := upperInitMap_weight_lt4 2 v1 (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 v1 (by decide),
          show upperInitMap 2 v1 = a14V by decide, hupd3_1]
      · have hlt := upperInitMap_weight_lt4 2 v2 (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 v2 (by decide),
          show upperInitMap 2 v2 = u5V by decide, hupd3_2]
      · rw [show v3 = upSlot 2 1 by decide, upperProf_upSlot Q _ (by decide), (lowerZ_eq_4_0 fac.c.d (upd3 v)).2.1,
          hupd3_0, hupd3_1, hBL1_eq, hAL1_eq]
    have hexp (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
        (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) :
        eval (upperProf Q (upd3 v) 2) R =
          ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
            (if b0 then v 0 else 1) * (if b1 then v 1 else 1) * (if b2 then v 2 else 1) *
            (eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 false R) +
              (-eval v N / eval v D_den) * eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 true R)) := by
      conv_lhs => rw [expand4_eq v0 v1 v2 v3 hRdeg]
      simp only [map_sum, map_mul]
      refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ ?_
      rw [Fintype.sum_bool]
      have hU2 (b3 : Bool) : eval (upperProf Q (upd3 v) 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R) =
          eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R) := by
        have hnm := expand4_coeff_notMem (v₀ := v0) (v₁ := v1) (v₂ := v2) (v₃ := v3) b0 b1 b2 b3 hRdeg
        exact hupd3_U2_S8 _ (fun u hu ↦ ⟨hfg_le2_or_y2 R hRdeg hR12 hR0 hR3 b0 b1 b2 b3 u hu,
          fun he ↦ by subst he; exact hnm.1 hu,
          fun he ↦ by subst he; exact hnm.2.1 hu,
          fun he ↦ by subst he; exact hnm.2.2.1 hu⟩) v
      rw [hU2 false, hU2 true]
      cases b0 <;> cases b1 <;> cases b2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, map_one, map_mul, eval_X, mul_one, one_mul,
          hU2_coords.1, hU2_coords.2.1, hU2_coords.2.2.1, hU2_coords.2.2.2] <;> ring
    have h411' : eval v D_den * (eval (upperProf Q (upd3 v) 2) fac.F * eval (upperProf Q a 1) fac.G -
        eval (upperProf Q (upd3 v) 2) fac.G * eval (upperProf Q a 1) fac.F) = 0 := by
      rw [h411, sub_self, mul_zero]
    rw [hexp fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1,
      hexp fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1] at h411'
    have hcomb : eval v (H0 * D_den - H1 * N) = eval v D_den *
        ((∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
            (if b0 then v 0 else 1) * (if b1 then v 1 else 1) * (if b2 then v 2 else 1) *
            (eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 false fac.F) +
              (-eval v N / eval v D_den) * eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 true fac.F))) *
          eval (upperProf Q a 1) fac.G -
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
            (if b0 then v 0 else 1) * (if b1 then v 1 else 1) * (if b2 then v 2 else 1) *
            (eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 false fac.G) +
              (-eval v N / eval v D_den) * eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 true fac.G))) *
          eval (upperProf Q a 1) fac.F) := by
      simp only [map_sub, map_mul, H0, H1, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b0 _ ↦ Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ ?_
      have hev_if (b : Bool) (i : Fin 3) : eval v (if b then X i else (1 : MvPolynomial (Fin 3) K)) = if b then v i else 1 := by
        cases b <;> simp
      simp only [eval_C, hev_if]; dsimp only [D]; field_simp [hD_v]; ring
    rw [hcomb, h411']
  -- Check `H0, H1` are multiaffine and apply `case4C_eq_4_12_alg`!
  have hdeg_H (b3 : Bool) (i : Fin 3) :
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool,
        C (D b0 b1 b2 b3) * (if b0 then X 0 else 1) * (if b1 then X 1 else 1) * (if b2 then X 2 else 1) :
        MvPolynomial (Fin 3) K).degreeOf i ≤ 1 := by
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun b0 _ ↦
      (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun b1 _ ↦
      (MvPolynomial.degreeOf_sum_le i _ _).trans (Finset.sup_le fun b2 _ ↦ ?_)))
    have hX (j : Fin 3) (b : Bool) : ((if b then X j else (1 : MvPolynomial (Fin 3) K))).degreeOf i ≤ if j = i then 1 else 0 := by
      cases b
      · simp
      · simp only [↓reduceIte, MvPolynomial.degreeOf_X]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ((add_le_add
      ((MvPolynomial.degreeOf_mul_le i _ _).trans (add_le_add
        ((MvPolynomial.degreeOf_mul_le i _ _).trans (add_le_add
          (by rw [MvPolynomial.degreeOf_C] : MvPolynomial.degreeOf i (C (D b0 b1 b2 b3)) ≤ 0)
          (hX 0 b0)))
        (hX 1 b1))) (hX 2 b2)).trans ?_)
    fin_cases i <;> decide
  obtain ⟨lam, hH0_lam, hH1_lam⟩ := case4C_eq_4_12_alg hh1 hg1 hβ0_1 hβ3_1 hβB_1 hβM_1 (hdeg_H false) (hdeg_H true) hHD_eq
  -- Helper: extract `D b0 b1 b2 b3` as the `(b0, b1, b2)` monomial coefficient of `H0`/`H1`!
  let m3 (b0 b1 b2 : Bool) : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (if b0 then 1 else 0) + Finsupp.single 1 (if b1 then 1 else 0) + Finsupp.single 2 (if b2 then 1 else 0)
  have hterm_poly (c0 c1 c2 : Bool) (c : K) :
      (C c * (if c0 then X 0 else 1) * (if c1 then X 1 else 1) * (if c2 then X 2 else 1) :
        MvPolynomial (Fin 3) K) = MvPolynomial.monomial (m3 c0 c1 c2) c := by
    have h1 : (1 : MvPolynomial (Fin 3) K) = MvPolynomial.monomial 0 1 :=
      (MvPolynomial.C_1 (R := K)).symm.trans (congrFun MvPolynomial.monomial_zero' 1)
    have hfac (i : Fin 3) (b : Bool) : (if b then (X i : MvPolynomial (Fin 3) K) else 1) =
        MvPolynomial.monomial (Finsupp.single i (if b then 1 else 0)) 1 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Finsupp.single_zero, h1]
      · simp only [↓reduceIte]; rfl
    rw [hfac 0 c0, hfac 1 c1, hfac 2 c2, MvPolynomial.C_apply]
    simp only [MvPolynomial.monomial_mul_monomial, mul_one, zero_add]; rfl
  have hm3_iff (c0 c1 c2 b0 b1 b2 : Bool) : m3 c0 c1 c2 = m3 b0 b1 b2 ↔ (c0 = b0 ∧ c1 = b1 ∧ c2 = b2) := by
    have hbool_eq : ∀ x y : Bool, (if x then (1 : ℕ) else 0) = (if y then 1 else 0) → x = y := by decide
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
      have h2 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
      clear h
      simp [m3, Finsupp.single_apply, Fin.ext_iff] at h0 h1 h2
      exact ⟨hbool_eq c0 b0 h0, hbool_eq c1 b1 h1, hbool_eq c2 b2 h2⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  have hH_coeff (b3 b0 b1 b2 : Bool) :
      (∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool,
        C (D c0 c1 c2 b3) * (if c0 then X 0 else 1) * (if c1 then X 1 else 1) * (if c2 then X 2 else 1) :
        MvPolynomial (Fin 3) K).coeff (m3 b0 b1 b2) = D b0 b1 b2 b3 := by
    simp only [coeff_sum]
    simp_rw [hterm_poly, MvPolynomial.coeff_monomial, hm3_iff]
    rw [Finset.sum_eq_single b0 (fun c0 _ hc0 ↦ by simp [hc0]) (by simp),
        Finset.sum_eq_single b1 (fun c1 _ hc1 ↦ by simp [hc1]) (by simp),
        Finset.sum_eq_single b2 (fun c2 _ hc2 ↦ by simp [hc2]) (by simp)]
    simp only [and_self, ↓reduceIte]
  -- Extract the 5 explicit coefficients of `C lam * N` and `C lam * D_den` directly via `monomial (m3 ...)`!
  have hD_mon : C lam * D_den =
      MvPolynomial.monomial (m3 false false true) (lam * h1v * β0v * β3v) +
      MvPolynomial.monomial (m3 true false true) (lam * h1v * β0v * α3v) +
      MvPolynomial.monomial (m3 false true true) (lam * h1v * α0v * β3v) +
      MvPolynomial.monomial (m3 true true false) (lam * g1v * αMv * βBv) +
      MvPolynomial.monomial (m3 true true true) (lam * (h1v * α0v * α3v + g1v * αMv * αBv)) := by
    simp only [← hterm_poly, D_den, Bool.false_eq_true, ↓reduceIte, mul_one, map_add, map_mul]; ring
  have hN_mon : C lam * N =
      MvPolynomial.monomial (m3 true true false) (lam * g1v * βMv * βBv) +
      MvPolynomial.monomial (m3 true true true) (lam * g1v * βMv * αBv) := by
    simp only [← hterm_poly, N, Bool.false_eq_true, ↓reduceIte, mul_one, map_mul]; ring
  have hD_0011 : D false false true true = lam * h1v * β0v * β3v := by
    have h1 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (m3 false false true)) hH1_lam
    rw [hH_coeff true false false true, hD_mon] at h1
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, hm3_iff, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, true_and, and_true, ↓reduceIte, add_zero] at h1
    exact h1
  have hD_1011 : D true false true true = lam * h1v * β0v * α3v := by
    have h1 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (m3 true false true)) hH1_lam
    rw [hH_coeff true true false true, hD_mon] at h1
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, hm3_iff, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, true_and, and_true, ↓reduceIte, zero_add, add_zero] at h1
    exact h1
  have hD_0111 : D false true true true = lam * h1v * α0v * β3v := by
    have h1 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (m3 false true true)) hH1_lam
    rw [hH_coeff true false true true, hD_mon] at h1
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, hm3_iff, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, true_and, and_true, ↓reduceIte, zero_add, add_zero] at h1
    exact h1
  have hD_1100 : D true true false false = lam * g1v * βMv * βBv := by
    have h1 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (m3 true true false)) hH0_lam
    rw [hH_coeff false true true false, hN_mon] at h1
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, hm3_iff, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, true_and, and_true, ↓reduceIte, add_zero] at h1
    exact h1
  have hD_1110 : D true true true false = lam * g1v * βMv * αBv := by
    have h1 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (m3 true true true)) hH0_lam
    rw [hH_coeff false true true true, hN_mon] at h1
    simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_monomial, hm3_iff, Bool.false_eq_true, Bool.true_eq_false,
      and_self, and_false, false_and, true_and, and_true, ↓reduceIte, zero_add] at h1
    exact h1
  refine ⟨hA2, hA3, hG_U1_ne, hβ3_1, hβ0_1, hβB_1, fun hD0 b0 b1 b2 b3 ↦ ?_, fun hDne ↦ ?_⟩
  · change D false false true true = 0 at hD0
    have hlam0 : lam = 0 := by
      rw [hD_0011] at hD0
      exact ((mul_eq_zero.mp ((mul_eq_zero.mp hD0).resolve_right hβ3_1)).resolve_right hβ0_1 |> mul_eq_zero.mp).resolve_right hh1
    rw [hlam0, map_zero, zero_mul] at hH0_lam hH1_lam
    cases b3
    · have := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (m3 b0 b1 b2)) hH0_lam
      rw [hH_coeff false b0 b1 b2, MvPolynomial.coeff_zero] at this; exact this
    · have := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (m3 b0 b1 b2)) hH1_lam
      rw [hH_coeff true b0 b1 b2, MvPolynomial.coeff_zero] at this; exact this
  · change D false false true true ≠ 0 at hDne
    have hlam_ne : lam ≠ 0 := fun h0 ↦ hDne (by rw [hD_0011, h0, zero_mul, zero_mul, zero_mul])
    change D true true false false ≠ 0 ∧
      D true false true true * β3v = D false false true true * α3v ∧
      D false true true true * β0v = D false false true true * α0v ∧
      D true true true false * βBv = D true true false false * αBv
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hD_1100]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hlam_ne hg1) hβM_1) hβB_1
    · rw [hD_1011, hD_0011]; ring
    · rw [hD_0111, hD_0011]; ring
    · rw [hD_1110, hD_1100]; ring

/-! ## Section 2. Subcase 4.4a — Elimination of `λ(Q) = 0` (WITHOUT reversal!) -/

set_option maxHeartbeats 800000 in
/-- **Subcase 4.4a:** If `D a false false true true = 0` on `{a a04V = 0, eval a G_base ≠ 0}`,
then `False` (proved unconditionally WITHOUT reversal!). -/
private theorem case4C_subcase_4_4a_false [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q)
    {G_base : MvPolynomial (InitialVertex 4) K} (hG_base_ne : G_base ≠ 0) (hG_not_a04 : a04V ∉ G_base.vars)
    (hD_all : ∀ a : InitialData 4 K, a a04V = 0 → eval a G_base ≠ 0 →
      eval (upperProf Q a 1) fac.G ≠ 0 ∧
      ∀ b0 b1 b2 b3 : Bool,
        eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 fac.F) *
          eval (upperProf Q a 1) fac.G -
        eval (upperProf Q a 2) (expand4_coeff (w2Sub 2 3 (by decide)) (w2Sub 0 2 (by decide)) (w1Sub 2) (w3Sub 1) b0 b1 b2 b3 fac.G) *
          eval (upperProf Q a 1) fac.F = 0) :
    False := by
  letI : DecidableEq K := Classical.decEq K
  have hMA := fac.c.d.hyp.cand.multiAffine
  have hFp := fac.F_props
  have hGp := fac.G_props
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let f (b0 b1 b2 b3 : Bool) := expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 fac.F
  let g (b0 b1 b2 b3 : Bool) := expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 fac.G
  have hfg_le2_or_y2 (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
      (b0 b1 b2 b3 : Bool) :
      ∀ u ∈ (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 :=
    expand4_coeff_s8_vars hRdeg hR12 hR0 hR3 b0 b1 b2 b3
  -- Step 1: `f b * g b' = g b * f b'` for all `b, b'` → `fac.F * pderiv v fac.G = fac.G * pderiv v fac.F` for `v ∈ {v0,v1,v2,v3}`!
  have hfg_cross (c0 c1 c2 c3 d0 d1 d2 d3 : Bool) :
      f c0 c1 c2 c3 * g d0 d1 d2 d3 = g c0 c1 c2 c3 * f d0 d1 d2 d3 := by
    refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero_S8_U2 fac.c.d (fun u hu ↦ ?_) hG_base_ne fun a haG ↦ ?_)
    · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hu) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h1a | h1b
        · exact hfg_le2_or_y2 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 c0 c1 c2 c3 u h1a
        · exact hfg_le2_or_y2 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 d0 d1 d2 d3 u h1b
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with h2a | h2b
        · exact hfg_le2_or_y2 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 c0 c1 c2 c3 u h2a
        · exact hfg_le2_or_y2 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 d0 d1 d2 d3 u h2b
    · let a0 := update a a04V 0
      have ha0G : eval a0 G_base ≠ 0 := by rwa [eval_update_of_notMem hG_not_a04 a 0]
      have hU2_a0 (R : MvPolynomial NonTop4 K) (hR : ∀ u ∈ R.vars, (Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2) ∧ u ≠ w12Sub) :
          eval (upperProf Q a 2) R = eval (upperProf Q a0 2) R := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        rcases (hR u hu).1 with hw | rfl
        · have hlt := upperInitMap_weight_lt4 2 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw]
          dsimp only [a0]; rw [update_of_ne]
          intro heq; exact (hR u hu).2 (upperInitMap_inj_on_le2 2 u w12Sub hw (by decide) (heq.trans (by decide : a04V = upperInitMap 2 w12Sub)))
        · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have hL3 : a0 ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun x ↦ by
            dsimp only [Function.comp_apply, a0]; rw [update_of_ne]; intro heq
            have h1 : (lowerInitSub 3 x).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
            have h2' : a04V.1 3 = true := by decide
            have := congrArg (fun y : InitialVertex 4 ↦ y.1 3) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
          rw [hL3]
      have hsub12 (R : MvPolynomial NonTop4 K) (hR12 : w12Sub ∉ R.vars) (b0 b1 b2 b3 : Bool) :
          w12Sub ∉ (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R).vars := fun hm ↦
        hR12 (expand4_coeff_vars_sub v0 v1 v2 v3 b0 b1 b2 b3 R hm)
      have hst := hD_all a0 (update_self _ _ _) ha0G
      have hc := hst.2 c0 c1 c2 c3
      have hd := hst.2 d0 d1 d2 d3
      simp only [map_sub, map_mul]
      rw [hU2_a0 (f c0 c1 c2 c3) (fun u hu ↦ ⟨hfg_le2_or_y2 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 c0 c1 c2 c3 u hu,
            fun he ↦ by subst he; exact hsub12 fac.F hFp.2.1 c0 c1 c2 c3 hu⟩),
        hU2_a0 (g d0 d1 d2 d3) (fun u hu ↦ ⟨hfg_le2_or_y2 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 d0 d1 d2 d3 u hu,
            fun he ↦ by subst he; exact hsub12 fac.G hGp.2.1 d0 d1 d2 d3 hu⟩),
        hU2_a0 (g c0 c1 c2 c3) (fun u hu ↦ ⟨hfg_le2_or_y2 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 c0 c1 c2 c3 u hu,
            fun he ↦ by subst he; exact hsub12 fac.G hGp.2.1 c0 c1 c2 c3 hu⟩),
        hU2_a0 (f d0 d1 d2 d3) (fun u hu ↦ ⟨hfg_le2_or_y2 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 d0 d1 d2 d3 u hu,
            fun he ↦ by subst he; exact hsub12 fac.F hFp.2.1 d0 d1 d2 d3 hu⟩)]
      exact (mul_eq_zero.mp (show
        eval (upperProf Q a0 1) fac.G *
          (eval (upperProf Q a0 2) (f c0 c1 c2 c3) * eval (upperProf Q a0 2) (g d0 d1 d2 d3) -
            eval (upperProf Q a0 2) (g c0 c1 c2 c3) * eval (upperProf Q a0 2) (f d0 d1 d2 d3)) = 0 by
        linear_combination eval (upperProf Q a0 2) (g d0 d1 d2 d3) * hc -
          eval (upperProf Q a0 2) (g c0 c1 c2 c3) * hd)).resolve_left hst.1
  -- Step 2: Factor `fac.F = Dstar * F0`, `fac.G = Dstar * G0` with `IsRelPrime F0 G0`!
  obtain ⟨Dstar, F0, G0, hF_fac, hG_fac, hG0_ne, hirr_FG⟩ := exists_coprime_factorization fac.F fac.G hGp.1
  have hDstar_ne : Dstar ≠ 0 := left_ne_zero_of_mul (hF_fac ▸ hFp.1)
  have hF0_ne : F0 ≠ 0 := right_ne_zero_of_mul (hF_fac ▸ hFp.1)
  have hrel_FG : IsRelPrime F0 G0 := by
    intro R hRF hRG
    by_contra hnu
    have hR_ne : R ≠ 0 := fun h0 ↦ hF0_ne (zero_dvd_iff.mp (h0 ▸ hRF))
    obtain ⟨P, hP_irr, hPR⟩ := WfDvdMonoid.exists_irreducible_factor hnu hR_ne
    exact hirr_FG P hP_irr ⟨hPR.trans hRF, hPR.trans hRG⟩
  have hF0_deg : ∀ u, F0.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le hFp.1 ⟨Dstar, by rw [hF_fac, mul_comm]⟩ u).trans (hFp.2.2.2.2 u)
  have hG0_deg : ∀ u, G0.degreeOf u ≤ 1 := fun u ↦
    (degreeOf_dvd_le hGp.1 ⟨Dstar, by rw [hG_fac, mul_comm]⟩ u).trans (hGp.2.2.2.2 u)
  have hvars_dvd : ∀ {D P : MvPolynomial NonTop4 K}, P ≠ 0 → D ∣ P → D.vars ⊆ P.vars := by
    intro D P hP ⟨E, hPE⟩ v hv
    have hD0 : D ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, zero_mul])
    have hE0 : E ≠ 0 := fun h0 ↦ hP (by rw [hPE, h0, mul_zero])
    by_contra hnv
    have hdegP : P.degreeOf v = 0 := notMem_vars_iff_degreeOf_eq_zero.mp hnv
    have hdegD : D.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
    rw [hPE, MvPolynomial.degreeOf_mul_eq hD0 hE0] at hdegP; omega
  have hF0_sub : F0.vars ⊆ fac.F.vars := hvars_dvd hFp.1 ⟨Dstar, by rw [hF_fac, mul_comm]⟩
  have hG0_sub : G0.vars ⊆ fac.G.vars := hvars_dvd hGp.1 ⟨Dstar, by rw [hG_fac, mul_comm]⟩
  have hDstar_sub : Dstar.vars ⊆ fac.F.vars := hvars_dvd hFp.1 ⟨F0, hF_fac⟩
  have hDstar_deg : ∀ u, Dstar.degreeOf u ≤ 1 := fun u ↦ (degreeOf_dvd_le hFp.1 ⟨F0, hF_fac⟩ u).trans (hFp.2.2.2.2 u)
  -- Kill `{v0, v1, v2, v3}` from `F0, G0`:
  have hindep4 (v : NonTop4) (hv : v = v0 ∨ v = v1 ∨ v = v2 ∨ v = v3) : v ∉ F0.vars ∧ v ∉ G0.vars := by
    refine notMem_vars_of_isRelPrime_wronskian hrel_FG hF0_deg hG0_deg ?_
    have hW_FG : fac.F * pderiv v fac.G - fac.G * pderiv v fac.F = 0 := by
      have hpd_exp (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1) :
          pderiv v R = ∑ c0 : Bool, ∑ c1 : Bool, ∑ c2 : Bool, ∑ c3 : Bool,
            (if v = v0 then (if c0 then 1 else 0) else (if c0 then X v0 else 1)) *
            (if v = v1 then (if c1 then 1 else 0) else (if c1 then X v1 else 1)) *
            (if v = v2 then (if c2 then 1 else 0) else (if c2 then X v2 else 1)) *
            (if v = v3 then (if c3 then 1 else 0) else (if c3 then X v3 else 1)) *
            expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 R := by
        conv_lhs => rw [expand4_eq v0 v1 v2 v3 hR]
        simp only [map_sum]
        refine Finset.sum_congr rfl fun c0 _ ↦ Finset.sum_congr rfl fun c1 _ ↦
          Finset.sum_congr rfl fun c2 _ ↦ Finset.sum_congr rfl fun c3 _ ↦ ?_
        have hnm := expand4_coeff_notMem (v₀ := v0) (v₁ := v1) (v₂ := v2) (v₃ := v3) c0 c1 c2 c3 hR
        have hnotv : v ∉ (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 R).vars := by
          rcases hv with rfl | rfl | rfl | rfl; exact hnm.1; exact hnm.2.1; exact hnm.2.2.1; exact hnm.2.2.2
        have hpd_f (w : NonTop4) (b : Bool) : pderiv v (if b then (X w : MvPolynomial NonTop4 K) else 1) =
            if v = w then (if b then 1 else 0) else 0 := by
          cases b; simp; by_cases hvw : v = w; subst hvw; simp [pderiv_X_self]; simp [hvw, pderiv_X_of_ne hvw]
        simp only [pderiv_mul', hpd_f, MvPolynomial.pderiv_eq_zero_of_notMem_vars hnotv,
          mul_zero, zero_mul, add_zero, zero_add]
        rcases hv with rfl | rfl | rfl | rfl <;>
          (simp only [ite_true,
            ite_eq_right (fun h ↦ absurd h (by decide : v0 ≠ v1)),
            ite_eq_right (fun h ↦ absurd h (by decide : v0 ≠ v2)),
            ite_eq_right (fun h ↦ absurd h (by decide : v0 ≠ v3)),
            ite_eq_right (fun h ↦ absurd h (by decide : v1 ≠ v0)),
            ite_eq_right (fun h ↦ absurd h (by decide : v1 ≠ v2)),
            ite_eq_right (fun h ↦ absurd h (by decide : v1 ≠ v3)),
            ite_eq_right (fun h ↦ absurd h (by decide : v2 ≠ v0)),
            ite_eq_right (fun h ↦ absurd h (by decide : v2 ≠ v1)),
            ite_eq_right (fun h ↦ absurd h (by decide : v2 ≠ v3)),
            ite_eq_right (fun h ↦ absurd h (by decide : v3 ≠ v0)),
            ite_eq_right (fun h ↦ absurd h (by decide : v3 ≠ v1)),
            ite_eq_right (fun h ↦ absurd h (by decide : v3 ≠ v2)),
            mul_zero, zero_mul, add_zero, zero_add]; ring)
      refine sub_eq_zero.mpr ?_
      conv_lhs => rw [expand4_eq v0 v1 v2 v3 hFp.2.2.2.2, hpd_exp fac.G hGp.2.2.2.2]
      conv_rhs => rw [expand4_eq v0 v1 v2 v3 hGp.2.2.2.2, hpd_exp fac.F hFp.2.2.2.2]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d0 _ ↦ Finset.sum_congr rfl fun d1 _ ↦
        Finset.sum_congr rfl fun d2 _ ↦ Finset.sum_congr rfl fun d3 _ ↦
        Finset.sum_congr rfl fun c0 _ ↦ Finset.sum_congr rfl fun c1 _ ↦
        Finset.sum_congr rfl fun c2 _ ↦ Finset.sum_congr rfl fun c3 _ ↦ ?_
      have hcr := hfg_cross d0 d1 d2 d3 c0 c1 c2 c3; dsimp only [f, g] at hcr
      calc _ = (if d0 then X v0 else 1) * (if d1 then X v1 else 1) * (if d2 then X v2 else 1) * (if d3 then X v3 else 1) *
            ((if v = v0 then (if c0 then 1 else 0) else (if c0 then X v0 else 1)) *
             (if v = v1 then (if c1 then 1 else 0) else (if c1 then X v1 else 1)) *
             (if v = v2 then (if c2 then 1 else 0) else (if c2 then X v2 else 1)) *
             (if v = v3 then (if c3 then 1 else 0) else (if c3 then X v3 else 1))) *
            (expand4_coeff v0 v1 v2 v3 d0 d1 d2 d3 fac.F * expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 fac.G) := by ring
        _ = _ := by rw [hcr]; ring
    rw [hF_fac, hG_fac, Derivation.leibniz, Derivation.leibniz] at hW_FG
    simp only [smul_eq_mul] at hW_FG
    have hfac : Dstar ^ 2 * (G0 * pderiv v F0 - F0 * pderiv v G0) = 0 := by linear_combination -hW_FG
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hDstar_ne)
  have hF0_S8 : ∀ u ∈ F0.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
      u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦
    s8_class_nonTop4 u (fun he ↦ hFp.2.1 (hF0_sub (he ▸ hu))) (fun he ↦ hFp.2.2.1 (hF0_sub (he ▸ hu)))
      (fun he ↦ hFp.2.2.2.1 (hF0_sub (he ▸ hu)))
      (fun he ↦ by subst he; exact (hindep4 v0 (Or.inl rfl)).1 hu)
      (fun he ↦ by subst he; exact (hindep4 v1 (Or.inr (Or.inl rfl))).1 hu)
      (fun he ↦ by subst he; exact (hindep4 v2 (Or.inr (Or.inr (Or.inl rfl)))).1 hu)
      (fun he ↦ by subst he; exact (hindep4 v3 (Or.inr (Or.inr (Or.inr rfl)))).1 hu)
  have hG0_S8 : ∀ u ∈ G0.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
      u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦
    s8_class_nonTop4 u (fun he ↦ hGp.2.1 (hG0_sub (he ▸ hu))) (fun he ↦ hGp.2.2.1 (hG0_sub (he ▸ hu)))
      (fun he ↦ hGp.2.2.2.1 (hG0_sub (he ▸ hu)))
      (fun he ↦ by subst he; exact (hindep4 v0 (Or.inl rfl)).2 hu)
      (fun he ↦ by subst he; exact (hindep4 v1 (Or.inr (Or.inl rfl))).2 hu)
      (fun he ↦ by subst he; exact (hindep4 v2 (Or.inr (Or.inr (Or.inl rfl)))).2 hu)
      (fun he ↦ by subst he; exact (hindep4 v3 (Or.inr (Or.inr (Or.inr rfl)))).2 hu)
  -- Step 3: Kill `{bSub, w1Sub 0, w1Sub 3, w2Sub 0 3}` from `F0, G0` via `indep_b_w0_w3_w03_of_U1_U2_ratio_eq`!
  have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
    fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 fac.c.d.hyp).1
  have hS0_a04 : ∀ w ∈ ({a04V} : Finset (InitialVertex 4)), w = a04V ∨ w = a14V ∨ w = u5V :=
    fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw)
  have hnumD1_ne : evalZeroVar a04V (numU01 (Q := Q) 1 Dstar) ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 fac.c.d (Or.inr rfl) hDstar_ne hDstar_deg
      (fun hm ↦ hFp.2.1 (hDstar_sub hm)) (fun hm ↦ hFp.2.2.1 (hDstar_sub hm)) (fun hm ↦ hFp.2.2.2.1 (hDstar_sub hm)) hS0_a04
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have h1 : update a₀ a04V 0 = a₀ := by rw [← ha₀ a04V (by simp), update_eq_self]
    rw [map_zero, eval_evalZeroVar, h1] at this; exact hne this
  have hnumD2_ne : evalZeroVar a04V (numU2_S8 (Q := Q) (expand4_coeff v0 v1 v2 v3 false false false false Dstar)) ≠ 0 ∨
      ∃ c0 c1 c2 c3 : Bool, evalZeroVar a04V (numU2_S8 (Q := Q) (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar)) ≠ 0 := by
    -- Actually `Dstar` may depend on `{v0, v1, v2, v3}`! Use `(4.11)` directly with `G_base` + `eval (upperProf Q a 2) Dstar ≠ 0`!
    -- Wait: instead of `numU2_S8 Dstar`, notice `eval (upperProf Q a 2) F0 * eval (upperProf Q a 1) G0 = eval (upperProf Q a 2) G0 * eval (upperProf Q a 1) F0`
    -- holds whenever `eval (upperProf Q a 2) Dstar ≠ 0` AND `eval (upperProf Q a 1) Dstar ≠ 0`!
    -- Let's pick ANY `b0 b1 b2 b3` with `expand4_coeff ... Dstar ≠ 0` — wait: even simpler, `F0` and `G0` are ALREADY in `S₈`,
    -- and we ALREADY have `hD_all` giving `f_b(U₂') G(U₁') = g_b(U₂') F(U₁')` for ALL 16 `b`!!
    -- Since `F = Dstar * F0` and `G = Dstar * G0` with `F0, G0 ∈ K[S₈]`,
    -- `expand4_coeff ... (Dstar * F0) = (expand4_coeff ... Dstar) * F0`!!
    right
    by_contra hall; push Not at hall
    have h0_all : ∀ c0 c1 c2 c3 : Bool, expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar = 0 := fun c0 c1 c2 c3 ↦ by
      have hnum0 := hall c0 c1 c2 c3
      refine eq_zero_of_eval_upperProf_zero_S8_U2 fac.c.d
        (hfg_le2_or_y2 Dstar hDstar_deg (fun hm ↦ hFp.2.1 (hDstar_sub hm)) (fun hm ↦ hFp.2.2.1 (hDstar_sub hm))
          (fun hm ↦ hFp.2.2.2.1 (hDstar_sub hm)) c0 c1 c2 c3) (hren 3 _ hA_ne) fun a ha3 ↦ ?_
      have h1 := congrArg (MvPolynomial.eval a) hnum0
      have hL3 : update a a04V 0 ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun u ↦ by
        dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
        have h1' : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2' : a04V.1 3 = true := by decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq; rw [h1', h2'] at this; exact Bool.false_ne_true this
      have hU2_eq : eval (upperProf Q (update a a04V 0) 2) (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar) =
          eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar) := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hle := hfg_le2_or_y2 Dstar hDstar_deg (fun hm ↦ hFp.2.1 (hDstar_sub hm)) (fun hm ↦ hFp.2.2.1 (hDstar_sub hm))
          (fun hm ↦ hFp.2.2.2.1 (hDstar_sub hm)) c0 c1 c2 c3 u hu
        rcases hle with hw | rfl
        · have hlt := upperInitMap_weight_lt4 2 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hw, update_of_ne]
          intro heq
          have hu12 : u = w12Sub := upperInitMap_inj_on_le2 2 u w12Sub hw (by decide) (heq.trans (by decide : a04V = upperInitMap 2 w12Sub))
          subst hu12; exact hFp.2.1 (hDstar_sub (expand4_coeff_vars_sub v0 v1 v2 v3 c0 c1 c2 c3 Dstar hu))
        · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL3]
      rw [map_zero, eval_evalZeroVar, eval_numU2_S8 fac.c.d (expand4_coeff_deg _ _ _ _ _ _ _ _ hDstar_deg)
        (hfg_le2_or_y2 Dstar hDstar_deg (fun hm ↦ hFp.2.1 (hDstar_sub hm)) (fun hm ↦ hFp.2.2.1 (hDstar_sub hm))
          (fun hm ↦ hFp.2.2.2.1 (hDstar_sub hm)) c0 c1 c2 c3) (update a a04V 0) (by rw [hL3]; rwa [eval_rename] at ha3),
        hL3, hU2_eq] at h1
      exact (mul_eq_zero.mp h1).resolve_left (by rwa [eval_rename] at ha3)
    apply hDstar_ne; rw [expand4_eq v0 v1 v2 v3 hDstar_deg]; simp [h0_all]
  obtain ⟨c0, c1, c2, c3, hnumD2_c_ne⟩ : ∃ c0 c1 c2 c3 : Bool,
      evalZeroVar a04V (numU2_S8 (Q := Q) (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar)) ≠ 0 := by
    rcases hnumD2_ne with h | h; exact ⟨false, false, false, false, h⟩; exact h
  have hexp4_mul_indep (R S : MvPolynomial NonTop4 K) (hS : ∀ v ∈ ({v0, v1, v2, v3} : Finset NonTop4), v ∉ S.vars) :
      expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 (R * S) = expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 R * S := by
    have hstep (v : NonTop4) (hv : v ∉ S.vars) (b : Bool) (P : MvPolynomial NonTop4 K) :
        (if b then pderiv v (P * S) else evalZeroVar v (P * S)) = (if b then pderiv v P else evalZeroVar v P) * S := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, evalZeroVar_mul, evalZeroVar_eq_self_of_notMem_vars hv]
      · simp only [↓reduceIte, pderiv_mul', MvPolynomial.pderiv_eq_zero_of_notMem_vars hv, mul_zero, zero_add]; ring
    dsimp only [expand4_coeff]
    rw [hstep v0 (hS v0 (by simp)) c0, hstep v1 (hS v1 (by simp)) c1,
      hstep v2 (hS v2 (by simp)) c2, hstep v3 (hS v3 (by simp)) c3]
  have hH_ex : ∃ a : InitialData 4 K, a a04V = 0 ∧
      eval a (G_base * rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
        evalZeroVar a04V (numU01 (Q := Q) 1 Dstar) *
        evalZeroVar a04V (numU2_S8 (Q := Q) (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar))) ≠ 0 := by
    let H := G_base * rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
      evalZeroVar a04V (numU01 (Q := Q) 1 Dstar) *
      evalZeroVar a04V (numU2_S8 (Q := Q) (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar))
    have hH_ne : H ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG_base_ne (hren 2 _ hA_ne))
      (hren 3 _ hA_ne)) hnumD1_ne) hnumD2_c_ne
    have hH_not : a04V ∉ H.vars := by
      have hmul : ∀ {P1 P2 : MvPolynomial (InitialVertex 4) K}, a04V ∉ P1.vars → a04V ∉ P2.vars → a04V ∉ (P1 * P2).vars :=
        fun h1 h2 hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
      have hL23 (m : Fin 5) (hm : m = 2 ∨ m = 3) : a04V ∉ (rename (lowerInitSub m) (topASub Q)).vars := fun hm' ↦ by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) _ hm')
        have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
        have h2' : a04V.1 m = true := by rcases hm with rfl | rfl <;> decide
        have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
      exact hmul (hmul (hmul (hmul hG_not_a04 (hL23 2 (Or.inl rfl))) (hL23 3 (Or.inr rfl)))
        (notMem_vars_evalZeroVar _ _)) (notMem_vars_evalZeroVar _ _)
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hH_ne
    exact ⟨update a₀ a04V 0, update_self _ _ _, by rwa [eval_update_of_notMem hH_not a₀ 0]⟩
  have hFG0_ratio : ∀ a : InitialData 4 K, a a04V = 0 →
      eval a (G_base * rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
        evalZeroVar a04V (numU01 (Q := Q) 1 Dstar) *
        evalZeroVar a04V (numU2_S8 (Q := Q) (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar))) ≠ 0 →
      eval (upperProf Q a 1) F0 * eval (upperProf Q a 2) G0 =
        eval (upperProf Q a 2) F0 * eval (upperProf Q a 1) G0 := fun a ha04 haH ↦ by
    simp only [map_mul, eval_rename] at haH
    have hD2_num := right_ne_zero_of_mul haH; have h4 := left_ne_zero_of_mul haH
    have hD1_num := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
    have hA3 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
    have hA2 := right_ne_zero_of_mul h2; have hGb := left_ne_zero_of_mul h2
    have hupd0 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
    have hD1_ne : eval (upperProf Q a 1) Dstar ≠ 0 := fun h0 ↦ hD1_num (by
      rw [eval_evalZeroVar, hupd0, eval_numU01 fac.c.d (Or.inr rfl) hDstar_deg
        (fun hm ↦ hFp.2.2.1 (hDstar_sub hm)) (fun hm ↦ hFp.2.2.2.1 (hDstar_sub hm)) a hA2 hA3, h0, mul_zero])
    have hD2_ne : eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar) ≠ 0 := fun h0 ↦ hD2_num (by
      rw [eval_evalZeroVar, hupd0, eval_numU2_S8 fac.c.d (expand4_coeff_deg _ _ _ _ _ _ _ _ hDstar_deg)
        (hfg_le2_or_y2 Dstar hDstar_deg (fun hm ↦ hFp.2.1 (hDstar_sub hm)) (fun hm ↦ hFp.2.2.1 (hDstar_sub hm))
          (fun hm ↦ hFp.2.2.2.1 (hDstar_sub hm)) c0 c1 c2 c3) a hA3, h0, mul_zero])
    have hD_c := (hD_all a ha04 hGb).2 c0 c1 c2 c3
    have hF0_not4 : ∀ v ∈ ({v0, v1, v2, v3} : Finset NonTop4), v ∉ F0.vars := fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (hindep4 v0 (Or.inl rfl)).1
      · exact (hindep4 v1 (Or.inr (Or.inl rfl))).1
      · exact (hindep4 v2 (Or.inr (Or.inr (Or.inl rfl)))).1
      · exact (hindep4 v3 (Or.inr (Or.inr (Or.inr rfl)))).1
    have hG0_not4 : ∀ v ∈ ({v0, v1, v2, v3} : Finset NonTop4), v ∉ G0.vars := fun v hv ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (hindep4 v0 (Or.inl rfl)).2
      · exact (hindep4 v1 (Or.inr (Or.inl rfl))).2
      · exact (hindep4 v2 (Or.inr (Or.inr (Or.inl rfl)))).2
      · exact (hindep4 v3 (Or.inr (Or.inr (Or.inr rfl)))).2
    rw [hF_fac, hG_fac, hexp4_mul_indep Dstar F0 hF0_not4, hexp4_mul_indep Dstar G0 hG0_not4] at hD_c
    simp only [map_mul] at hD_c
    have hfac : (eval (upperProf Q a 1) Dstar * eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 c0 c1 c2 c3 Dstar)) *
        (eval (upperProf Q a 1) F0 * eval (upperProf Q a 2) G0 -
          eval (upperProf Q a 2) F0 * eval (upperProf Q a 1) G0) = 0 := by linear_combination -hD_c
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hD1_ne hD2_ne))
  have hindep_b (v : NonTop4) (hv : v = bSub ∨ v = w1Sub 0 ∨ v = w1Sub 3 ∨ v = w2Sub 0 3 (by decide)) :
      v ∉ F0.vars ∧ v ∉ G0.vars :=
    notMem_vars_of_isRelPrime_wronskian hrel_FG hF0_deg hG0_deg
      (sub_eq_zero.mpr (indep_b_w0_w3_w03_of_U1_U2_ratio_eq fac.c.d hF0_deg hG0_deg hF0_S8 hG0_S8 hH_ex hFG0_ratio hv).symm)
  have hF0_4 : ∀ u ∈ F0.vars, u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦ by
    rcases hF0_S8 u hu with rfl | rfl | rfl | rfl | h | h | h | h
    · exact absurd hu (hindep_b bSub (Or.inl rfl)).1
    · exact absurd hu (hindep_b (w1Sub 0) (Or.inr (Or.inl rfl))).1
    · exact absurd hu (hindep_b (w1Sub 3) (Or.inr (Or.inr (Or.inl rfl)))).1
    · exact absurd hu (hindep_b (w2Sub 0 3 (by decide)) (Or.inr (Or.inr (Or.inr rfl)))).1
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hG0_4 : ∀ u ∈ G0.vars, u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2 := fun u hu ↦ by
    rcases hG0_S8 u hu with rfl | rfl | rfl | rfl | h | h | h | h
    · exact absurd hu (hindep_b bSub (Or.inl rfl)).2
    · exact absurd hu (hindep_b (w1Sub 0) (Or.inr (Or.inl rfl))).2
    · exact absurd hu (hindep_b (w1Sub 3) (Or.inr (Or.inr (Or.inl rfl)))).2
    · exact absurd hu (hindep_b (w2Sub 0 3 (by decide)) (Or.inr (Or.inr (Or.inr rfl)))).2
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  -- Step 4: `S₁⁽⁰⁾` and `W_low` kill!
  have hs1_inj4 (R : MvPolynomial NonTop4 K) (hR : R ≠ 0)
      (hR4 : ∀ u ∈ R.vars, u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2) :
      rename s1Collapse4 R ≠ 0 := fun h0 ↦ hR (by
    let S := {u : NonTop4 // u ∈ R.vars}
    obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := R) (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinj : Injective (s1Collapse4 ∘ Subtype.val : S → NonTop4) := fun x y hxy ↦ Subtype.ext (by
      dsimp only [Function.comp_apply] at hxy
      rcases hR4 x.1 x.2 with hx | hx | hx | hx <;> rcases hR4 y.1 y.2 with hy | hy | hy | hy <;>
        rw [hx, hy] at hxy ⊢
      all_goals first | rfl | (exfalso; revert hxy; decide))
    rw [← hR', rename_rename] at h0
    rw [← hR', rename_injective _ hinj (h0.trans (map_zero _).symm), map_zero])
  have hF0_s1_ne : rename s1Collapse4 F0 ≠ 0 := hs1_inj4 F0 hF0_ne hF0_4
  -- Helper: for multiaffine `P : MvPolynomial (Fin 3) K`, `rename ![0, 1, 1] P = 0 → (X 1 - X 2) ∣ P`!
  let diag3 : Fin 3 → Fin 3 := ![0, 1, 1]
  have hdiag_dvd (P : MvPolynomial (Fin 3) K) (hPdeg : ∀ i : Fin 3, P.degreeOf i ≤ 1) (h0 : rename diag3 P = 0) :
      (X 1 - X 2 : MvPolynomial (Fin 3) K) ∣ P := by
    let p2 := pderiv 2 P
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (hPdeg 2)
    have hfix (R : MvPolynomial (Fin 3) K) (h2 : (2 : Fin 3) ∉ R.vars) : rename diag3 R = R := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun x _ ↦ ?_)
      rw [map_sub, sub_eq_zero, eval_rename]; refine eval_eq_of_eq_on_vars fun i hi ↦ ?_
      fin_cases i; rfl; rfl; exact absurd hi h2
    have h1 := congrArg (rename diag3) hdec
    rw [h0, map_add, map_mul, rename_X, show diag3 2 = 1 by decide,
      hfix (pderiv 2 P) (notMem_vars_pderiv_of_degreeOf_le_one (hPdeg 2)),
      hfix (evalZeroVar 2 P) (notMem_vars_evalZeroVar _ _)] at h1
    refine ⟨-p2, ?_⟩; dsimp only [p2]; linear_combination hdec - h1
  -- Show `rename s1Collapse4 (rename tupleBot βt + X w12Sub * rename tupleBot αt) ≠ 0`!
  have hbot_s1_ne : rename s1Collapse4 (rename tupleBot fac.βt + X w12Sub * rename tupleBot fac.αt) ≠ 0 := by
    intro h0
    rw [map_add, map_mul, rename_X, show s1Collapse4 w12Sub = w12Sub by decide, rename_rename, rename_rename] at h0
    have hnot12 (P : MvPolynomial (Fin 3) K) : w12Sub ∉ (rename (s1Collapse4 ∘ tupleBot) P).vars := fun hm ↦ by
      obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (vars_rename (s1Collapse4 ∘ tupleBot) P hm)
      fin_cases i <;> (revert heq; decide)
    have hβ_0 : rename (s1Collapse4 ∘ tupleBot) fac.βt = 0 := by
      have h1 := congrArg (evalZeroVar w12Sub) h0
      rw [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self, zero_mul, add_zero, evalZeroVar_zero,
        evalZeroVar_eq_self_of_notMem_vars (hnot12 fac.βt)] at h1; exact h1
    have hα_0 : rename (s1Collapse4 ∘ tupleBot) fac.αt = 0 := by
      rw [hβ_0, zero_add] at h0; exact (mul_eq_zero.mp h0).resolve_left (X_ne_zero w12Sub)
    have hfac_diag (P : MvPolynomial (Fin 3) K) (hP : rename (s1Collapse4 ∘ tupleBot) P = 0) : rename diag3 P = 0 := by
      let emb : Fin 3 → NonTop4 := ![bSub, w1Sub 1, w1Sub 0]
      have hemb_inj : Injective emb := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact absurd hij (by decide))
      have hc : s1Collapse4 ∘ tupleBot = emb ∘ diag3 := funext fun i ↦ by fin_cases i <;> decide
      rw [hc, ← rename_rename] at hP
      exact rename_injective emb hemb_inj (hP.trans (map_zero _).symm)
    have hu : IsUnit (X 1 - X 2 : MvPolynomial (Fin 3) K) :=
      fac.hrel (hdiag_dvd fac.αt fac.hαt_deg (hfac_diag fac.αt hα_0))
        (hdiag_dvd fac.βt fac.hβt_deg (hfac_diag fac.βt hβ_0))
    have h0' := congrArg (MvPolynomial.eval ![0, 0, 0]) (hu.exists_right_inv.choose_spec)
    simp only [map_mul, map_sub, eval_X, map_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sub_self, zero_mul] at h0'
    exact zero_ne_one h0'
  -- From `fac.c.d.hBhat_s1`, get `rename s1Collapse4 fac.F = 0` → `rename s1Collapse4 Dstar = 0` → `rename s1Collapse4 fac.G = 0`!
  have hF_s1 : rename s1Collapse4 fac.F = 0 := by
    have hs1 := fac.c.d.hBhat_s1
    rw [fac.hBhat_fac, map_mul, map_mul] at hs1
    have h1 : rename s1Collapse4 fac.G0 * rename s1Collapse4 (rename tupleM fac.βt) = 0 := by
      have h2 : (rename s1Collapse4 fac.G0 * rename s1Collapse4 (rename tupleM fac.βt)) *
          rename s1Collapse4 (rename tupleBot fac.βt + X w12Sub * rename tupleBot fac.αt) = 0 := by
        linear_combination hs1
      exact (mul_eq_zero.mp h2).resolve_right hbot_s1_ne
    dsimp only [Case4CFacData.F]; rw [map_mul, map_mul]
    linear_combination rename s1Collapse4 (rename tupleBot fac.βt) * h1
  have hG_s1 : rename s1Collapse4 fac.G = 0 := by
    rw [hF_fac, map_mul] at hF_s1
    have hD_s1 := (mul_eq_zero.mp hF_s1).resolve_right hF0_s1_ne
    rw [hG_fac, map_mul, hD_s1, zero_mul]
  -- Split on `rename diag3 fac.βt = 0`!
  by_cases hβ_diag : rename diag3 fac.βt = 0
  · -- Case B (`rename diag3 fac.βt = 0`): use `φ₁ = update id (w2Sub 0 2) (w2Sub 0 1)` and `φ₂ = update id (w1Sub 2) (w1Sub 1)`!
    have hcross : fac.G0 * rename tupleBot fac.βt * rename tupleM fac.βt * G0 =
        fac.Htilde * rename tuple0 fac.βt * rename tuple3 fac.βt * F0 := by
      have h1 : Dstar * (fac.F * G0 - fac.G * F0) = 0 := by rw [hF_fac, hG_fac]; ring
      have h2 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hDstar_ne)
      exact h2
    have hβ_ne (b : Fin 4) : rename (v12Tuple b) fac.βt ≠ 0 :=
      fun h0 ↦ fac.hβt_ne (rename_injective _ (fun i j hij ↦ congrArg Prod.snd (v12Tuple_injective (a₁ := (b, i)) (a₂ := (b, j)) hij))
        (h0.trans (map_zero _).symm))
    have hfix_upd (u v : NonTop4) (R : MvPolynomial NonTop4 K) (hv : v ∉ R.vars) :
        rename (update id v u) R = R := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun x _ ↦ ?_)
      rw [map_sub, sub_eq_zero, eval_rename]; refine eval_eq_of_eq_on_vars fun w hw ↦ ?_
      dsimp only [Function.comp_apply]; rw [update_of_ne (fun (he : w = v) ↦ hv (he ▸ hw))]; rfl
    have hβB_ne : rename tupleBot fac.βt ≠ 0 := by rw [tupleBot_eq_v12_fun]; exact hβ_ne 0
    have hβM_ne : rename tupleM fac.βt ≠ 0 := by rw [tupleM_eq_v12_fun]; exact hβ_ne 3
    have hβ0_ne : rename tuple0 fac.βt ≠ 0 := by rw [tuple0_eq_v12_fun]; exact hβ_ne 2
    have hβ3_ne : rename tuple3 fac.βt ≠ 0 := by rw [tuple3_eq_v12_fun]; exact hβ_ne 1
    -- 1. `φ₁ := update id (w2Sub 0 2) (w2Sub 0 1)` kills `fac.G0`:
    have hG0_wLow : rename wLowCollapse fac.G0 = 0 := by
      let φ₁ : NonTop4 → NonTop4 := update id (w2Sub 0 2 (by decide)) (w2Sub 0 1 (by decide))
      have h1 := congrArg (rename φ₁) hcross
      simp only [map_mul] at h1
      have hT0_0 : rename φ₁ (rename tuple0 fac.βt) = 0 := by
        rw [rename_rename]
        have hc : φ₁ ∘ tuple0 = tuple0 ∘ diag3 := funext fun i ↦ by
          fin_cases i <;> dsimp only [Function.comp_apply, φ₁, diag3]
          · rw [update_of_ne (by decide)]; decide
          · rw [update_of_ne (by decide)]; decide
          · change update id (w2Sub 0 2 (by decide)) (w2Sub 0 1 (by decide)) (tuple0 2) = tuple0 (![0, 1, 1] 2)
            rw [show tuple0 2 = w2Sub 0 2 (by decide) by decide, update_self]; decide
        rw [hc, ← rename_rename, hβ_diag, map_zero]
      rw [hT0_0, mul_zero, zero_mul, zero_mul] at h1
      have hnot_G0 : w2Sub 0 2 (by decide) ∉ G0.vars := fun hm ↦ by
        rcases hG0_4 _ hm with h | h | h | h <;> (revert h; decide)
      have hnot_B : w2Sub 0 2 (by decide) ∉ (rename tupleBot fac.βt).vars := fun hm ↦ by
        obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (vars_rename tupleBot _ hm); fin_cases i <;> (revert heq; decide)
      have hnot_M : w2Sub 0 2 (by decide) ∉ (rename tupleM fac.βt).vars := fun hm ↦ by
        obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (vars_rename tupleM _ hm); fin_cases i <;> (revert heq; decide)
      rw [hfix_upd _ _ _ hnot_B, hfix_upd _ _ _ hnot_M, hfix_upd _ _ _ hnot_G0] at h1
      have hG0_φ1 : rename φ₁ fac.G0 = 0 :=
        ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hG0_ne)).resolve_right hβM_ne |> mul_eq_zero.mp).resolve_right hβB_ne
      have hc : wLowCollapse = wLowCollapse ∘ φ₁ := funext fun u ↦ by
        dsimp only [Function.comp_apply, φ₁]
        by_cases hu : u = w2Sub 0 2 (by decide)
        · subst hu; rw [update_self]; decide
        · rw [update_of_ne hu]; rfl
      rw [hc, ← rename_rename, hG0_φ1, map_zero]
    -- 2. `φ₂ := update id (w1Sub 2) (w1Sub 1)` kills `fac.Htilde`:
    have hH_wLow : rename wLowCollapse fac.Htilde = 0 := by
      let φ₂ : NonTop4 → NonTop4 := update id (w1Sub 2) (w1Sub 1)
      have h1 := congrArg (rename φ₂) hcross
      simp only [map_mul] at h1
      have hTB_0 : rename φ₂ (rename tupleBot fac.βt) = 0 := by
        rw [rename_rename]
        have hc : φ₂ ∘ tupleBot = tupleBot ∘ diag3 := funext fun i ↦ by
          fin_cases i <;> dsimp only [Function.comp_apply, φ₂, diag3]
          · rw [update_of_ne (by decide)]; decide
          · rw [update_of_ne (by decide)]; decide
          · change update id (w1Sub 2) (w1Sub 1) (tupleBot 2) = tupleBot (![0, 1, 1] 2)
            rw [show tupleBot 2 = w1Sub 2 by decide, update_self]; decide
        rw [hc, ← rename_rename, hβ_diag, map_zero]
      rw [hTB_0, mul_zero, zero_mul, zero_mul] at h1
      have hnot_F0 : w1Sub 2 ∉ F0.vars := fun hm ↦ by
        rcases hF0_4 _ hm with h | h | h | h <;> (revert h; decide)
      have hnot_0 : w1Sub 2 ∉ (rename tuple0 fac.βt).vars := fun hm ↦ by
        obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (vars_rename tuple0 _ hm); fin_cases i <;> (revert heq; decide)
      have hnot_3 : w1Sub 2 ∉ (rename tuple3 fac.βt).vars := fun hm ↦ by
        obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (vars_rename tuple3 _ hm); fin_cases i <;> (revert heq; decide)
      rw [hfix_upd _ _ _ hnot_0, hfix_upd _ _ _ hnot_3, hfix_upd _ _ _ hnot_F0] at h1
      have hH_φ2 : rename φ₂ fac.Htilde = 0 :=
        ((mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right hF0_ne)).resolve_right hβ3_ne |> mul_eq_zero.mp).resolve_right hβ0_ne
      have hc : wLowCollapse = wLowCollapse ∘ φ₂ := funext fun u ↦ by
        dsimp only [Function.comp_apply, φ₂]
        by_cases hu : u = w1Sub 2
        · subst hu; rw [update_self]; decide
        · rw [update_of_ne hu]; rfl
      rw [hc, ← rename_rename, hH_φ2, map_zero]
    -- 3. `rename wLowCollapse (topASub Q) = 0`, contradicting `fac.c.d.hyp.wLowA_ne`!
    apply fac.c.d.hyp.wLowA_ne
    rw [fac.hA_fac]; simp only [map_add, map_mul, hH_wLow, hG0_wLow, mul_zero, zero_mul, add_zero]
  · -- Case A (`rename diag3 fac.βt ≠ 0`): all four `βt` tuples are nonzero on `S₁⁽⁰⁾`, so `G0|_{S₁⁽⁰⁾} = Htilde|_{S₁⁽⁰⁾} = 0`!
    have hβ_s1_ne (t : Fin 3 → NonTop4) (ht : (∀ i j, t i = t j → i = j) ∧
        (∀ i j, s1Collapse4 (t i) = s1Collapse4 (t j) → i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))) :
        rename s1Collapse4 (rename t fac.βt) ≠ 0 := fun h0 ↦ by
      rw [rename_rename] at h0
      by_cases h12 : s1Collapse4 (t 1) = s1Collapse4 (t 2)
      · have h01 : s1Collapse4 (t 0) ≠ s1Collapse4 (t 1) := fun heq ↦ by
          rcases ht.2 0 1 heq with h | h | h <;> simp at h
        apply hβ_diag
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun x _ ↦ ?_
        let g : NonTop4 → K := update (update (fun _ ↦ 0) (s1Collapse4 (t 0)) (x 0)) (s1Collapse4 (t 1)) (x 1)
        have hv := congrArg (MvPolynomial.eval g) h0
        rw [map_zero, eval_rename] at hv
        rw [eval_rename, ← hv]; refine congrArg (fun f ↦ eval f fac.βt) (funext fun i ↦ ?_)
        fin_cases i
        · simp [g, diag3, update_of_ne h01]
        · simp [g, diag3]
        · simp [g, diag3, h12]
      · have hinj : Injective (s1Collapse4 ∘ t) := fun i j hij ↦ by
          rcases ht.2 i j hij with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h
          · exact absurd hij h12
          · exact absurd hij.symm h12
        exact fac.hβt_ne (rename_injective _ hinj (h0.trans (map_zero _).symm))
    have hβB_s1 : rename s1Collapse4 (rename tupleBot fac.βt) ≠ 0 :=
      hβ_s1_ne tupleBot ⟨tupleBot_injective, by decide⟩
    have hβM_s1 : rename s1Collapse4 (rename tupleM fac.βt) ≠ 0 :=
      hβ_s1_ne tupleM ⟨tupleM_injective, by decide⟩
    have hβ0_s1 : rename s1Collapse4 (rename tuple0 fac.βt) ≠ 0 :=
      hβ_s1_ne tuple0 ⟨tuple0_injective, by decide⟩
    have hβ3_s1 : rename s1Collapse4 (rename tuple3 fac.βt) ≠ 0 :=
      hβ_s1_ne tuple3 ⟨tuple3_injective, by decide⟩
    have hG0_s1 : rename s1Collapse4 fac.G0 = 0 := by
      dsimp only [Case4CFacData.F] at hF_s1; rw [map_mul, map_mul] at hF_s1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hF_s1).resolve_right hβM_s1)).resolve_right hβB_s1
    have hH_s1 : rename s1Collapse4 fac.Htilde = 0 := by
      dsimp only [Case4CFacData.G] at hG_s1; rw [map_mul, map_mul] at hG_s1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hG_s1).resolve_right hβ3_s1)).resolve_right hβ0_s1
    have hA_s1 : rename s1Collapse4 (topASub Q) = 0 := by
      rw [fac.hA_fac]; simp only [map_add, map_mul, hH_s1, hG0_s1, mul_zero, zero_mul, add_zero]
    apply fac.c.d.hyp.wLowA_ne
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 := funext fun u ↦ (wLowCollapse_comp_s1Collapse4 u).symm
    rw [hc, ← rename_rename, hA_s1, map_zero]


/-! ## Section 3. Subcase 4.4b — Exhaustive `λ(Q) ≠ 0` & `λ(rev Q) ≠ 0` Elimination -/

set_option maxHeartbeats 800000 in
/-- Combines `case4C_eq_4_12_triv` and `case4C_subcase_4_4a_false` to produce an `a04V`-free
nonzero polynomial `G_open` on which `D a false false true true ≠ 0` and `(4.13)` hold! -/
private theorem case4C_lambda_nonzero_open [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) :
    ∃ G_open : MvPolynomial (InitialVertex 4) K, G_open ≠ 0 ∧ a04V ∉ G_open.vars ∧
      ∀ a : InitialData 4 K, a a04V = 0 → eval a G_open ≠ 0 →
        let v0 := w2Sub 2 3 (by decide)
        let v1 := w2Sub 0 2 (by decide)
        let v2 := w1Sub 2
        let v3 := w3Sub 1
        let D (b0 b1 b2 b3 : Bool) : K :=
          eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 fac.F) * eval (upperProf Q a 1) fac.G -
          eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 fac.G) * eval (upperProf Q a 1) fac.F
        eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 ∧
        eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 ∧
        eval (upperProf Q a 1) fac.G ≠ 0 ∧
        eval (a ∘ lowerInitSub 1) (rename tuple3 fac.βt) ≠ 0 ∧
        eval (a ∘ lowerInitSub 1) (rename tuple0 fac.βt) ≠ 0 ∧
        D false false true true ≠ 0 ∧
        D true false true true * eval (a ∘ lowerInitSub 1) (rename tuple3 fac.βt) =
          D false false true true * eval (a ∘ lowerInitSub 1) (rename tuple3 fac.αt) ∧
        D false true true true * eval (a ∘ lowerInitSub 1) (rename tuple0 fac.βt) =
          D false false true true * eval (a ∘ lowerInitSub 1) (rename tuple0 fac.αt) := by
  letI : DecidableEq K := Classical.decEq K
  obtain ⟨G_base, hG_base_ne, hG_not_a04, h412⟩ := case4C_eq_4_12_triv fac
  have hFp := fac.F_props
  have hGp := fac.G_props
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let fZ := expand4_coeff v0 v1 v2 v3 false false true true fac.F
  let gZ := expand4_coeff v0 v1 v2 v3 false false true true fac.G
  have hfg_S8 (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) :
      ∀ u ∈ (expand4_coeff v0 v1 v2 v3 false false true true R).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 :=
    expand4_coeff_s8_vars hRdeg hR12 hR0 hR3 false false true true
  let NZ_lam : MvPolynomial (InitialVertex 4) K :=
    evalZeroVar a04V (numU2_S8 (Q := Q) fZ) * evalZeroVar a04V (numU01 (Q := Q) 1 fac.G) -
    evalZeroVar a04V (numU2_S8 (Q := Q) gZ) * evalZeroVar a04V (numU01 (Q := Q) 1 fac.F)
  have hNZ_not_a04 : a04V ∉ NZ_lam.vars := fun hm ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2 <;>
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ (by assumption)) with ha | hb <;>
      exact notMem_vars_evalZeroVar a04V _ (by assumption)
  have hNZ_ev (a : InitialData 4 K) (ha04 : a a04V = 0)
      (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0) (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0) :
      eval a NZ_lam = eval (a ∘ lowerInitSub 2) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q) ^ 2 *
        (eval (upperProf Q a 2) fZ * eval (upperProf Q a 1) fac.G -
          eval (upperProf Q a 2) gZ * eval (upperProf Q a 1) fac.F) := by
    have hupd0 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
    dsimp only [NZ_lam]
    rw [map_sub, map_mul, map_mul, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, hupd0,
      eval_numU2_S8 fac.c.d (expand4_coeff_deg _ _ _ _ _ _ _ _ hFp.2.2.2.2)
        (hfg_S8 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1) a hA3,
      eval_numU2_S8 fac.c.d (expand4_coeff_deg _ _ _ _ _ _ _ _ hGp.2.2.2.2)
        (hfg_S8 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1) a hA3,
      eval_numU01 fac.c.d (Or.inr rfl) hGp.2.2.2.2 hGp.2.2.1 hGp.2.2.2.1 a hA2 hA3,
      eval_numU01 fac.c.d (Or.inr rfl) hFp.2.2.2.2 hFp.2.2.1 hFp.2.2.2.1 a hA2 hA3]
    ring
  have hNZ_ne : NZ_lam ≠ 0 := by
    intro h0
    refine case4C_subcase_4_4a_false fac hG_base_ne hG_not_a04 fun a ha04 haG ↦ ?_
    have hst := h412 a ha04 haG
    have hD0 : eval (upperProf Q a 2) fZ * eval (upperProf Q a 1) fac.G -
        eval (upperProf Q a 2) gZ * eval (upperProf Q a 1) fac.F = 0 := by
      have hv := congrArg (MvPolynomial.eval a) h0
      rw [hNZ_ev a ha04 hst.1 hst.2.1, map_zero] at hv
      exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero hst.1 (pow_ne_zero 2 hst.2.1))
    exact ⟨hst.2.2.1, hst.2.2.2.2.2.2.1 hD0⟩
  refine ⟨G_base * NZ_lam, mul_ne_zero hG_base_ne hNZ_ne,
    fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim hG_not_a04 hNZ_not_a04, fun a ha04 haG ↦ ?_⟩
  rw [map_mul] at haG
  have hst := h412 a ha04 (left_ne_zero_of_mul haG)
  have hDZ_ne : eval (upperProf Q a 2) fZ * eval (upperProf Q a 1) fac.G -
      eval (upperProf Q a 2) gZ * eval (upperProf Q a 1) fac.F ≠ 0 := by
    intro h0; apply right_ne_zero_of_mul haG
    rw [hNZ_ev a ha04 hst.1 hst.2.1, h0, mul_zero]
  have h413 := hst.2.2.2.2.2.2.2 hDZ_ne
  exact ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hDZ_ne, h413.2.1, h413.2.2.1⟩

/-- Helper: injectivity of `t ↦ α(update g i t) / β(update g i t)` when the Wronskian `α ∂_i β - β ∂_i α`
is nonzero at `g`. -/
private theorem rat_injOn_of_wronskian_ne [Infinite K] {α β : MvPolynomial (Fin 3) K} (i : Fin 3)
    (hα : α.degreeOf i ≤ 1) (hβ : β.degreeOf i ≤ 1) (g : Fin 3 → K)
    (hW : eval g (α * pderiv i β - β * pderiv i α) ≠ 0) {S : Set K}
    (hβS : ∀ t ∈ S, eval (update g i t) β ≠ 0) :
    Set.InjOn (fun t ↦ eval (update g i t) α / eval (update g i t) β) S := by
  intro t₁ ht₁ t₂ ht₂ heq
  have hcr := (div_eq_div_iff (hβS t₁ ht₁) (hβS t₂ ht₂)).mp heq
  rw [eval_update_linear hα, eval_update_linear hα, eval_update_linear hβ, eval_update_linear hβ] at hcr
  have hWeq : eval g (α * pderiv i β - β * pderiv i α) =
      eval g (evalZeroVar i α) * eval g (pderiv i β) - eval g (evalZeroVar i β) * eval g (pderiv i α) := by
    have halg : α * pderiv i β - β * pderiv i α = evalZeroVar i α * pderiv i β - evalZeroVar i β * pderiv i α := by
      linear_combination pderiv i β * eq_X_mul_pderiv_add_evalZeroVar hα -
        pderiv i α * eq_X_mul_pderiv_add_evalZeroVar hβ
    rw [halg, map_sub, map_mul, map_mul]
  have hfac : (t₂ - t₁) * eval g (α * pderiv i β - β * pderiv i α) = 0 := by rw [hWeq]; linear_combination hcr
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hW)).symm

set_option maxHeartbeats 800000 in
/-- **Subcase 4.4b (Step 1):** `fac.αt` and `fac.βt` are independent of slot `2` (`y₁`)!
(Varying `u₃ = (0,0,0,1,1)` and `u₀ = (1,0,0,1,0)` freezes all of `U₂'^{\le 2}` and `z₃`!) -/
private theorem case4C_nonconst_indep_slot2 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) :
    (2 : Fin 3) ∉ fac.αt.vars ∧ (2 : Fin 3) ∉ fac.βt.vars := by
  letI : DecidableEq K := Classical.decEq K
  refine notMem_vars_of_isRelPrime_wronskian fac.hrel fac.hαt_deg fac.hβt_deg (v := 2) ?_
  by_contra hW_ne'
  have hW_ne : fac.αt * pderiv 2 fac.βt - fac.βt * pderiv 2 fac.αt ≠ 0 :=
    fun h0 ↦ hW_ne' (by linear_combination -h0)
  let W2 : MvPolynomial (Fin 3) K := fac.αt * pderiv 2 fac.βt - fac.βt * pderiv 2 fac.αt
  obtain ⟨G_open, hG_open_ne, hG_not_a04, hopen⟩ := case4C_lambda_nonzero_open fac
  have hMA := fac.c.d.hyp.cand.multiAffine
  have hFp := fac.F_props
  have hGp := fac.G_props
  have hren (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub 1) P ≠ 0 :=
    fun h0 ↦ hP (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
  have hW3_ne : rename (lowerInitSub 1) (rename tuple3 W2) ≠ 0 :=
    hren _ (fun h0 ↦ hW_ne (rename_injective _ tuple3_injective (h0.trans (map_zero _).symm)))
  have hW0_ne : rename (lowerInitSub 1) (rename tuple0 W2) ≠ 0 :=
    hren _ (fun h0 ↦ hW_ne (rename_injective _ tuple0_injective (h0.trans (map_zero _).symm)))
  let G_all := G_open * rename (lowerInitSub 1) (rename tuple3 W2) * rename (lowerInitSub 1) (rename tuple0 W2)
  have hG_all_ne : G_all ≠ 0 := mul_ne_zero (mul_ne_zero hG_open_ne hW3_ne) hW0_ne
  have hL1_not_a04 (P : MvPolynomial NonTop4 K) : a04V ∉ (rename (lowerInitSub 1) P).vars := fun hm ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) P hm)
    have h1 : (lowerInitSub 1 u).1 1 = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : a04V.1 1 = true := by decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hG_all_not_a04 : a04V ∉ G_all.vars := fun hm ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h12 | h3
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
      · exact hG_not_a04 h1
      · exact hL1_not_a04 _ h2
    · exact hL1_not_a04 _ h3
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_all_ne
  let a : InitialData 4 K := update a₀ a04V 0
  have ha04 : a a04V = 0 := update_self _ _ _
  have ha_all : eval a G_all ≠ 0 := by rwa [eval_update_of_notMem hG_all_not_a04 a₀ 0]
  dsimp only [G_all] at ha_all; simp only [map_mul, eval_rename] at ha_all
  have hW0_a : eval (a ∘ lowerInitSub 1 ∘ tuple0) W2 ≠ 0 := right_ne_zero_of_mul ha_all
  have hW3_a : eval (a ∘ lowerInitSub 1 ∘ tuple3) W2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ha_all)
  have hG_a : eval a G_open ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha_all)
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let u3 : InitialVertex 4 := lowerInitSub 1 (tuple3 2)
  let u0 : InitialVertex 4 := lowerInitSub 1 (tuple0 2)
  have hu_bits : u3.1 2 = false ∧ u3.1 3 = true ∧ u0.1 2 = false ∧ u0.1 3 = true ∧ u3 ≠ a04V ∧ u0 ≠ a04V := by decide
  have hU2_const (w : InitialVertex 4) (hw2 : w.1 2 = false) (hw3 : w.1 3 = true)
      (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
      (b0 b1 b2 b3 : Bool) (t : K) :
      eval (upperProf Q (update a w t) 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R) =
        eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R) := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    have hle := expand4_coeff_s8_vars hRdeg hR12 hR0 hR3 b0 b1 b2 b3 u hu
    rcases hle with hwt | rfl
    · have hlt := upperInitMap_weight_lt4 2 u hwt
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hwt, update_of_ne]
      intro heq; have h1 := upperInitMap_012_bit_self 2 u hwt; rw [heq, hw2] at h1; exact Bool.false_ne_true h1
    · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        lowerZ_id_eq hMA, lowerZ_id_eq hMA]
      have hL3 : update a w t ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun x ↦ by
        dsimp only [Function.comp_apply]; rw [update_of_ne]; intro heq
        have h1 : (lowerInitSub 3 x).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
        have := congrArg (fun y : InitialVertex 4 ↦ y.1 3) heq; rw [h1, hw3] at this; exact Bool.false_ne_true this
      rw [hL3]
  set fXZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 true false true true fac.F)
  set gXZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 true false true true fac.G)
  set fYZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 false true true true fac.F)
  set gYZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 false true true true fac.G)
  set fZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 false false true true fac.F)
  set gZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 false false true true fac.G)
  set rYZ0 : K := eval (a ∘ lowerInitSub 1 ∘ tuple0) fac.αt / eval (a ∘ lowerInitSub 1 ∘ tuple0) fac.βt
  -- Step A: vary `t := a u3` to prove `fYZ = rYZ0 * fZ` and `gYZ = rYZ0 * gZ`!
  have hpG3_ne : polyInVar u3 a G_open ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval (a u3)) h0
    rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero] at this; exact hG_a this
  let good3 : Set K := {t | (polyInVar u3 a G_open).eval t ≠ 0}
  have hgood3_inf : good3.Infinite :=
    (Set.Finite.infinite_compl (Finset.finite_toSet (polyInVar u3 a G_open).roots.toFinset)).mono
      fun t ht h0 ↦ (Set.mem_compl_iff _ _).mp ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpG3_ne).mpr h0)))
  have hu3_T3 (t : K) : update a u3 t ∘ lowerInitSub 1 ∘ tuple3 = update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t := funext fun i ↦ by
    dsimp only [Function.comp_apply]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2), update_of_ne (by decide : lowerInitSub 1 (tuple3 0) ≠ u3)]; rfl
    · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2), update_of_ne (by decide : lowerInitSub 1 (tuple3 1) ≠ u3)]; rfl
    · rw [update_self, update_self]
  have hu3_T0 (t : K) : update a u3 t ∘ lowerInitSub 1 ∘ tuple0 = a ∘ lowerInitSub 1 ∘ tuple0 := funext fun i ↦ by
    dsimp only [Function.comp_apply]; rw [update_of_ne]; fin_cases i <;> decide
  let c3 (t : K) : K := eval (upperProf Q (update a u3 t) 1) fac.F / eval (upperProf Q (update a u3 t) 1) fac.G
  have hc3_inj : Set.InjOn c3 good3 := fun t₁ ht₁ t₂ ht₂ hcEq ↦ by
    have ho1 := hopen (update a u3 t₁) (by rw [update_of_ne hu_bits.2.2.2.2.1.symm, ha04]) (by rwa [Set.mem_setOf_eq, eval_polyInVar] at ht₁)
    have ho2 := hopen (update a u3 t₂) (by rw [update_of_ne hu_bits.2.2.2.2.1.symm, ha04]) (by rwa [Set.mem_setOf_eq, eval_polyInVar] at ht₂)
    have hr1 : (fXZ - c3 t₁ * gXZ) / (fZ - c3 t₁ * gZ) =
        eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₁) fac.αt / eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₁) fac.βt := by
      have h1 := ho1.2.2.2.2.2.2.1
      dsimp only at h1
      rw [hU2_const u3 hu_bits.1 hu_bits.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 true false true true t₁,
        hU2_const u3 hu_bits.1 hu_bits.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 true false true true t₁,
        hU2_const u3 hu_bits.1 hu_bits.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true t₁,
        hU2_const u3 hu_bits.1 hu_bits.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true t₁,
        eval_rename, eval_rename, show (update a u3 t₁ ∘ lowerInitSub 1) ∘ tuple3 = update a u3 t₁ ∘ lowerInitSub 1 ∘ tuple3 from rfl,
        hu3_T3 t₁] at h1
      have hDZ1 : fZ - c3 t₁ * gZ ≠ 0 := by
        intro h0; apply ho1.2.2.2.2.2.1; dsimp only
        rw [hU2_const u3 hu_bits.1 hu_bits.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true t₁,
          hU2_const u3 hu_bits.1 hu_bits.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true t₁]
        have hG1 := ho1.2.2.1; dsimp only [c3] at h0; field_simp [hG1] at h0; linear_combination h0
      have hβ1 : eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₁) fac.βt ≠ 0 := by
        have := ho1.2.2.2.1; rw [eval_rename] at this; rwa [← hu3_T3 t₁]
      rw [div_eq_div_iff hDZ1 hβ1]; have hG1 := ho1.2.2.1; dsimp only [c3]; field_simp [hG1]; linear_combination h1
    have hr2 : (fXZ - c3 t₂ * gXZ) / (fZ - c3 t₂ * gZ) =
        eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₂) fac.αt / eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₂) fac.βt := by
      have h2 := ho2.2.2.2.2.2.2.1
      dsimp only at h2
      rw [hU2_const u3 hu_bits.1 hu_bits.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 true false true true t₂,
        hU2_const u3 hu_bits.1 hu_bits.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 true false true true t₂,
        hU2_const u3 hu_bits.1 hu_bits.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true t₂,
        hU2_const u3 hu_bits.1 hu_bits.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true t₂,
        eval_rename, eval_rename, show (update a u3 t₂ ∘ lowerInitSub 1) ∘ tuple3 = update a u3 t₂ ∘ lowerInitSub 1 ∘ tuple3 from rfl,
        hu3_T3 t₂] at h2
      have hDZ2 : fZ - c3 t₂ * gZ ≠ 0 := by
        intro h0; apply ho2.2.2.2.2.2.1; dsimp only
        rw [hU2_const u3 hu_bits.1 hu_bits.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true t₂,
          hU2_const u3 hu_bits.1 hu_bits.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true t₂]
        have hG2 := ho2.2.2.1; dsimp only [c3] at h0; field_simp [hG2] at h0; linear_combination h0
      have hβ2 : eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₂) fac.βt ≠ 0 := by
        have := ho2.2.2.2.1; rw [eval_rename] at this; rwa [← hu3_T3 t₂]
      rw [div_eq_div_iff hDZ2 hβ2]; have hG2 := ho2.2.2.1; dsimp only [c3]; field_simp [hG2]; linear_combination h2
    have hrat_eq : eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₁) fac.αt / eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₁) fac.βt =
        eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₂) fac.αt / eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 2 t₂) fac.βt := by
      rw [← hr1, ← hr2, hcEq]
    exact rat_injOn_of_wronskian_ne 2 (fac.hαt_deg 2) (fac.hβt_deg 2) (a ∘ lowerInitSub 1 ∘ tuple3) hW3_a
      (fun t ht ↦ by
        have ho := hopen (update a u3 t) (by rw [update_of_ne hu_bits.2.2.2.2.1.symm, ha04]) (by rwa [Set.mem_setOf_eq, eval_polyInVar] at ht)
        have := ho.2.2.2.1; rw [eval_rename] at this; rwa [← hu3_T3 t]) ht₁ ht₂ hrat_eq
  let pYZ : Polynomial K := Polynomial.C (fYZ - rYZ0 * fZ) - Polynomial.X * Polynomial.C (gYZ - rYZ0 * gZ)
  have hpYZ_0 : pYZ = 0 := by
    by_contra hpne
    have himg : c3 '' good3 ⊆ (pYZ.roots.toFinset : Set K) := by
      rintro _ ⟨t, ht, rfl⟩
      have ho := hopen (update a u3 t) (by rw [update_of_ne hu_bits.2.2.2.2.1.symm, ha04]) (by rwa [Set.mem_setOf_eq, eval_polyInVar] at ht)
      have h2 := ho.2.2.2.2.2.2.2
      dsimp only at h2
      rw [hU2_const u3 hu_bits.1 hu_bits.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false true true true t,
        hU2_const u3 hu_bits.1 hu_bits.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false true true true t,
        hU2_const u3 hu_bits.1 hu_bits.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true t,
        hU2_const u3 hu_bits.1 hu_bits.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true t,
        eval_rename, eval_rename, show (update a u3 t ∘ lowerInitSub 1) ∘ tuple0 = update a u3 t ∘ lowerInitSub 1 ∘ tuple0 from rfl,
        hu3_T0 t] at h2
      have hβ0_a : eval (a ∘ lowerInitSub 1 ∘ tuple0) fac.βt ≠ 0 := by
        have := ho.2.2.2.2.1; rw [eval_rename] at this; rwa [← hu3_T0 t]
      have hG1 := ho.2.2.1
      refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr ?_))
      rw [Polynomial.IsRoot.def]
      simp only [pYZ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [c3, rYZ0]; field_simp [hG1, hβ0_a]; linear_combination h2
    exact (Finset.finite_toSet _).not_infinite ((hgood3_inf.image hc3_inj).mono himg)
  have hfYZ_eq : fYZ = rYZ0 * fZ := by
    have := congrArg (Polynomial.eval 0) hpYZ_0
    simp only [pYZ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, sub_zero, Polynomial.eval_zero] at this
    exact sub_eq_zero.mp this
  have hgYZ_eq : gYZ = rYZ0 * gZ := by
    have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpYZ_0
    simp only [pYZ, Polynomial.coeff_sub, Polynomial.coeff_C, if_neg one_ne_zero, zero_sub,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, Polynomial.coeff_zero, neg_eq_zero] at this
    exact sub_eq_zero.mp this
  -- Step B: vary `s := a u0` to contradict `hW0_a ≠ 0`!
  have hpG0_ne : polyInVar u0 a G_open ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval (a u0)) h0
    rw [eval_polyInVar, update_eq_self, Polynomial.eval_zero] at this; exact hG_a this
  let good0 : Set K := {s | (polyInVar u0 a G_open).eval s ≠ 0}
  have hgood0_inf : good0.Infinite :=
    (Set.Finite.infinite_compl (Finset.finite_toSet (polyInVar u0 a G_open).roots.toFinset)).mono
      fun s hs h0 ↦ (Set.mem_compl_iff _ _).mp hs (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpG0_ne).mpr h0)))
  obtain ⟨s₁, hs₁⟩ := hgood0_inf.nonempty
  obtain ⟨s₂, hs₂⟩ := (hgood0_inf.diff (Set.finite_singleton s₁)).nonempty
  have hsne' : s₂ ≠ s₁ := fun h ↦ hs₂.2 (Set.mem_singleton_iff.mpr h)
  have hu0_T0 (s : K) : update a u0 s ∘ lowerInitSub 1 ∘ tuple0 = update (a ∘ lowerInitSub 1 ∘ tuple0) 2 s := funext fun i ↦ by
    dsimp only [Function.comp_apply]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2), update_of_ne (by decide : lowerInitSub 1 (tuple0 0) ≠ u0)]; rfl
    · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2), update_of_ne (by decide : lowerInitSub 1 (tuple0 1) ≠ u0)]; rfl
    · rw [update_self, update_self]
  have hconst_s (s : K) (hs : s ∈ good0) :
      eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 2 s) fac.αt /
        eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 2 s) fac.βt = rYZ0 := by
    have ho := hopen (update a u0 s) (by rw [update_of_ne hu_bits.2.2.2.2.2.symm, ha04]) (by rwa [Set.mem_setOf_eq, eval_polyInVar] at hs)
    have h2 := ho.2.2.2.2.2.2.2
    have hDZ := ho.2.2.2.2.2.1
    dsimp only at h2 hDZ
    rw [hU2_const u0 hu_bits.2.2.1 hu_bits.2.2.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false true true true s,
      hU2_const u0 hu_bits.2.2.1 hu_bits.2.2.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false true true true s,
      hU2_const u0 hu_bits.2.2.1 hu_bits.2.2.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true s,
      hU2_const u0 hu_bits.2.2.1 hu_bits.2.2.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true s,
      eval_rename, eval_rename, show (update a u0 s ∘ lowerInitSub 1) ∘ tuple0 = update a u0 s ∘ lowerInitSub 1 ∘ tuple0 from rfl,
      hu0_T0 s] at h2
    rw [hU2_const u0 hu_bits.2.2.1 hu_bits.2.2.2.1 fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true s,
      hU2_const u0 hu_bits.2.2.1 hu_bits.2.2.2.1 fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true s] at hDZ
    have hβs : eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 2 s) fac.βt ≠ 0 := by
      have := ho.2.2.2.2.1; rw [eval_rename] at this; rwa [← hu0_T0 s]
    have hfac : (fZ * eval (upperProf Q (update a u0 s) 1) fac.G - gZ * eval (upperProf Q (update a u0 s) 1) fac.F) *
        (eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 2 s) fac.αt - rYZ0 * eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 2 s) fac.βt) = 0 := by
      dsimp only [fYZ, gYZ, fZ, gZ] at hfYZ_eq hgYZ_eq ⊢
      rw [hfYZ_eq, hgYZ_eq] at h2; linear_combination -h2
    have hα_eq := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hDZ)
    rw [hα_eq, mul_div_cancel_right₀ _ hβs]
  have heq_s := rat_injOn_of_wronskian_ne 2 (fac.hαt_deg 2) (fac.hβt_deg 2) (a ∘ lowerInitSub 1 ∘ tuple0) hW0_a
    (fun s hs ↦ by
      have ho := hopen (update a u0 s) (by rw [update_of_ne hu_bits.2.2.2.2.2.symm, ha04]) (by rwa [Set.mem_setOf_eq, eval_polyInVar] at hs)
      have := ho.2.2.2.2.1; rw [eval_rename] at this; rwa [← hu0_T0 s]) hs₂.1 hs₁ ((hconst_s s₂ hs₂.1).trans (hconst_s s₁ hs₁).symm)
  exact hsne' heq_s

/-- Helper: clearing denominators for a rational substitution `update (update a v1 t) v2 (q0(t) / q1(t))`
into ANY polynomial `P : MvPolynomial (InitialVertex 4) K`! -/
private theorem exists_poly_clear_rat (P : MvPolynomial (InitialVertex 4) K) (a : InitialData 4 K)
    {v1 v2 : InitialVertex 4} (hne : v1 ≠ v2) (q0 q1 : Polynomial K) :
    ∃ pP : Polynomial K, ∀ t : K, q1.eval t ≠ 0 →
      pP.eval t = (q1.eval t) ^ P.totalDegree * eval (update (update a v1 t) v2 (q0.eval t / q1.eval t)) P := by
  letI : DecidableEq K := Classical.decEq K
  refine ⟨∑ m ∈ P.support, Polynomial.C (P.coeff m) *
      (∏ w ∈ m.support,
        if w = v2 then q0 ^ (m w)
        else if w = v1 then Polynomial.X ^ (m w)
        else Polynomial.C (a w ^ m w)) *
      q1 ^ (P.totalDegree - m v2), fun t hq1 ↦ ?_⟩
  rw [Polynomial.eval_finsetSum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m v2 ≤ P.totalDegree := by
    calc m v2 ≤ m.sum (fun _ e ↦ e) := by
          by_cases hmem : v2 ∈ m.support
          · exact Finset.single_le_sum (f := fun x ↦ m x) (fun _ _ ↦ Nat.zero_le _) hmem
          · rw [Finsupp.notMem_support_iff.mp hmem]; exact Nat.zero_le _
      _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_X, Finsupp.prod]
  have hprod : (∏ w ∈ m.support,
        if w = v2 then q0.eval t ^ m w else if w = v1 then t ^ m w else a w ^ m w) *
      q1.eval t ^ (P.totalDegree - m v2) =
      q1.eval t ^ P.totalDegree * ∏ w ∈ m.support, update (update a v1 t) v2 (q0.eval t / q1.eval t) w ^ m w := by
    by_cases hv2 : v2 ∈ m.support
    · rw [← Finset.mul_prod_erase m.support _ hv2, ← Finset.mul_prod_erase m.support _ hv2]
      have hrest : (∏ w ∈ m.support.erase v2,
            if w = v2 then q0.eval t ^ m w else if w = v1 then t ^ m w else a w ^ m w) =
          ∏ w ∈ m.support.erase v2, update (update a v1 t) v2 (q0.eval t / q1.eval t) w ^ m w := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hne2 : w ≠ v2 := Finset.ne_of_mem_erase hw
        rw [if_neg hne2, update_of_ne hne2]
        by_cases h1 : w = v1
        · subst h1; simp [update_self]
        · rw [if_neg h1, update_of_ne h1]
      rw [if_pos rfl, update_self, hrest]
      have hpow : q0.eval t ^ m v2 * q1.eval t ^ (P.totalDegree - m v2) =
          q1.eval t ^ P.totalDegree * (q0.eval t / q1.eval t) ^ m v2 := by
        rw [div_pow, ← pow_sub_mul_pow (q1.eval t) hle]
        have hq1_p : q1.eval t ^ m v2 ≠ 0 := pow_ne_zero _ hq1
        field_simp [hq1_p]
      calc (q0.eval t ^ m v2 * ∏ w ∈ m.support.erase v2, update (update a v1 t) v2 (q0.eval t / q1.eval t) w ^ m w) *
            q1.eval t ^ (P.totalDegree - m v2)
          = (q0.eval t ^ m v2 * q1.eval t ^ (P.totalDegree - m v2)) *
            ∏ w ∈ m.support.erase v2, update (update a v1 t) v2 (q0.eval t / q1.eval t) w ^ m w := by ring
        _ = _ := by rw [hpow]; ring
    · have hm2 : m v2 = 0 := Finsupp.notMem_support_iff.mp hv2
      rw [hm2, Nat.sub_zero]
      have hrest : (∏ w ∈ m.support,
            if w = v2 then q0.eval t ^ m w else if w = v1 then t ^ m w else a w ^ m w) =
          ∏ w ∈ m.support, update (update a v1 t) v2 (q0.eval t / q1.eval t) w ^ m w := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have hne2 : w ≠ v2 := fun h ↦ hv2 (h ▸ hw)
        rw [if_neg hne2, update_of_ne hne2]
        by_cases h1 : w = v1
        · subst h1; simp [update_self]
        · rw [if_neg h1, update_of_ne h1]
      rw [hrest]; ring
  have hif : (∏ w ∈ m.support, Polynomial.eval t (if w = v2 then q0 ^ m w else if w = v1 then Polynomial.X ^ m w else Polynomial.C (a w ^ m w))) =
      ∏ w ∈ m.support, if w = v2 then q0.eval t ^ m w else if w = v1 then t ^ m w else a w ^ m w :=
    Finset.prod_congr rfl fun w _ ↦ by split_ifs <;> simp
  have hsupp : (∏ x ∈ m.support, update (update a v1 t) v2 (q0.eval t / q1.eval t) x ^ m x) =
      ∏ x, update (update a v1 t) v2 (q0.eval t / q1.eval t) x ^ m x :=
    Finset.prod_subset (Finset.subset_univ m.support) fun x _ hx ↦ by
      rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
  rw [hif]
  calc P.coeff m * (∏ w ∈ m.support, if w = v2 then q0.eval t ^ m w else if w = v1 then t ^ m w else a w ^ m w) *
        q1.eval t ^ (P.totalDegree - m v2)
      = P.coeff m * ((∏ w ∈ m.support, if w = v2 then q0.eval t ^ m w else if w = v1 then t ^ m w else a w ^ m w) *
        q1.eval t ^ (P.totalDegree - m v2)) := by ring
    _ = _ := by rw [hprod, hsupp]; ring

set_option maxHeartbeats 800000 in
/-- **Subcase 4.4b (Step 3):** `fac.αt` and `fac.βt` are independent of slot `0` (`w₀₃`)!
Freezes `z₃ ≡ z₃⁰` via `t₃ = b5V` (since `W_b ≠ 0` unconditionally!) while varying `t₁ = (0,0,0,0,1)`
and `t₂ = (1,0,0,0,0)` (all three absent from `U₂'^{\le 2}`)! -/
private theorem case4C_nonconst_indep_slot0 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (fac : Case4CFacData Q) :
    (0 : Fin 3) ∉ fac.αt.vars ∧ (0 : Fin 3) ∉ fac.βt.vars := by
  letI : DecidableEq K := Classical.decEq K
  refine notMem_vars_of_isRelPrime_wronskian fac.hrel fac.hαt_deg fac.hβt_deg (v := 0) ?_
  by_contra hW_ne'
  have hW_ne : fac.αt * pderiv 0 fac.βt - fac.βt * pderiv 0 fac.αt ≠ 0 :=
    fun h0 ↦ hW_ne' (by linear_combination -h0)
  let W0 : MvPolynomial (Fin 3) K := fac.αt * pderiv 0 fac.βt - fac.βt * pderiv 0 fac.αt
  obtain ⟨G_open, hG_open_ne, hG_not_a04, hopen⟩ := case4C_lambda_nonzero_open fac
  have hMA := fac.c.d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  have hB_deg := degreeOf_topBSub_le_one hMA
  have hFp := fac.F_props
  have hGp := fac.G_props
  have hren (m : Fin 5) (P : MvPolynomial NonTop4 K) (hP : P ≠ 0) : rename (lowerInitSub m) P ≠ 0 :=
    fun h0 ↦ hP (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hW3_ne : rename (lowerInitSub 1) (rename tuple3 W0) ≠ 0 :=
    hren 1 _ (fun h0 ↦ hW_ne (rename_injective _ tuple3_injective (h0.trans (map_zero _).symm)))
  have hW0_ne : rename (lowerInitSub 1) (rename tuple0 W0) ≠ 0 :=
    hren 1 _ (fun h0 ↦ hW_ne (rename_injective _ tuple0_injective (h0.trans (map_zero _).symm)))
  have hWb_ne : rename (lowerInitSub 3) (wronskianSub Q bSub) ≠ 0 :=
    hren 3 _ (wronskianSub_ne_zero_of_topB0 fac.c.d.hyp bSub)
  let G_all := G_open * rename (lowerInitSub 1) (rename tuple3 W0) *
    rename (lowerInitSub 1) (rename tuple0 W0) * rename (lowerInitSub 3) (wronskianSub Q bSub)
  have hG_all_ne : G_all ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hG_open_ne hW3_ne) hW0_ne) hWb_ne
  have hLm_not_a04 (m : Fin 5) (hm : m = 1 ∨ m = 3) (P : MvPolynomial NonTop4 K) : a04V ∉ (rename (lowerInitSub m) P).vars := fun hm' ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) P hm')
    have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2' : a04V.1 m = true := by rcases hm with rfl | rfl <;> decide
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq; rw [h1, h2'] at this; exact Bool.false_ne_true this
  have hG_all_not_a04 : a04V ∉ G_all.vars := fun hm ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h123 | h4
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h123) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with h1 | h2
        · exact hG_not_a04 h1
        · exact hLm_not_a04 1 (Or.inl rfl) _ h2
      · exact hLm_not_a04 1 (Or.inl rfl) _ h3
    · exact hLm_not_a04 3 (Or.inr rfl) _ h4
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_all_ne
  let a : InitialData 4 K := update a₀ a04V 0
  have ha04 : a a04V = 0 := update_self _ _ _
  have ha_all : eval a G_all ≠ 0 := by rwa [eval_update_of_notMem hG_all_not_a04 a₀ 0]
  dsimp only [G_all] at ha_all; simp only [map_mul, eval_rename] at ha_all
  have hWb_a : eval (a ∘ lowerInitSub 3) (wronskianSub Q bSub) ≠ 0 := right_ne_zero_of_mul ha_all
  have h3 := left_ne_zero_of_mul ha_all
  have hW0_a : eval (a ∘ lowerInitSub 1 ∘ tuple0) W0 ≠ 0 := right_ne_zero_of_mul h3
  have hW3_a : eval (a ∘ lowerInitSub 1 ∘ tuple3) W0 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h3)
  have hG_a : eval a G_open ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul h3)
  have hA3_a : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 := (hopen a ha04 hG_a).2.1
  let z3_0 : K := lowerZ Q id a 3
  let v0 : NonTop4 := w2Sub 2 3 (by decide)
  let v1 : NonTop4 := w2Sub 0 2 (by decide)
  let v2 : NonTop4 := w1Sub 2
  let v3 : NonTop4 := w3Sub 1
  let t1 : InitialVertex 4 := lowerInitSub 1 (tuple3 0)
  let t2 : InitialVertex 4 := lowerInitSub 1 (tuple0 0)
  let t3 : InitialVertex 4 := lowerInitSub 3 bSub
  have ht_bits : t1.1 2 = false ∧ t2.1 2 = false ∧ t3.1 2 = false ∧
      t1 ≠ t3 ∧ t2 ≠ t3 ∧ t1 ≠ a04V ∧ t2 ≠ a04V ∧ t3 ≠ a04V := by decide
  -- Helper: given `tk ∈ {t1, t2}`, construct the rational `b5V`-freezing family `b(t)` keeping `z₃ = z3_0` and all `S₈` coords of `U₂'` constant!
  have hfreeze (tk : InitialVertex 4) (htk_ne : tk ≠ t3) (htk_a04 : tk ≠ a04V) (htk_bit2 : tk.1 2 = false) :
      ∃ (q0 q1 : Polynomial K) (good : Set K), good.Infinite ∧
        (∀ t ∈ good, q1.eval t ≠ 0 ∧
          let bt := update (update a tk t) t3 (q0.eval t / q1.eval t)
          bt a04V = 0 ∧ eval bt G_open ≠ 0 ∧ lowerZ Q id bt 3 = z3_0) := by
    let L3P : MvPolynomial NonTop4 K := topBSub Q + C z3_0 * topASub Q
    let q0 : Polynomial K := -polyInVar tk a (rename (lowerInitSub 3) (evalZeroVar bSub L3P))
    let q1 : Polynomial K := polyInVar tk a (rename (lowerInitSub 3) (pderiv bSub L3P))
    have hq1_at : q1.eval (a tk) ≠ 0 := by
      rw [eval_polyInVar, update_eq_self, eval_rename]
      have hmul : eval (a ∘ lowerInitSub 3) (topASub Q) * eval (a ∘ lowerInitSub 3) (pderiv bSub L3P) =
          -eval (a ∘ lowerInitSub 3) (wronskianSub Q bSub) := by
        dsimp only [L3P, z3_0]
        rw [map_add, pderiv_C_mul, map_add, map_mul, eval_C, lowerZ_id_eq hMA, wronskianSub]
        simp only [map_sub, map_mul]; field_simp [hA3_a]; ring
      intro h0; rw [h0, mul_zero] at hmul; exact hWb_a (neg_eq_zero.mp hmul.symm)
    have hq1_ne : q1 ≠ 0 := fun h0 ↦ hq1_at (by rw [h0, Polynomial.eval_zero])
    have hrat_at : q0.eval (a tk) / q1.eval (a tk) = a t3 := by
      rw [div_eq_iff hq1_at]
      dsimp only [q0, q1]
      rw [Polynomial.eval_neg, eval_polyInVar, eval_polyInVar, update_eq_self, eval_rename, eval_rename]
      have hL3_0 : eval (a ∘ lowerInitSub 3) L3P = 0 := by
        dsimp only [L3P, z3_0]; rw [map_add, map_mul, eval_C, lowerZ_id_eq hMA]; field_simp [hA3_a]; ring
      have hdegL : L3P.degreeOf bSub ≤ 1 :=
        (MvPolynomial.degreeOf_add_le bSub _ _).trans (max_le (hB_deg bSub)
          ((MvPolynomial.degreeOf_mul_le bSub _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hA_deg bSub)))
      have hdec := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 3)) (eq_X_mul_pderiv_add_evalZeroVar hdegL)
      rw [hL3_0, map_add, map_mul, eval_X, Function.comp_apply] at hdec
      linear_combination hdec
    obtain ⟨pG, hpG⟩ := exists_poly_clear_rat G_open a htk_ne q0 q1
    have hpG_ne : pG ≠ 0 := fun h0 ↦ by
      have hv := congrArg (Polynomial.eval (a tk)) h0
      rw [hpG (a tk) hq1_at, hrat_at, update_eq_self, update_eq_self, Polynomial.eval_zero] at hv
      exact mul_ne_zero (pow_ne_zero _ hq1_at) hG_a hv
    let good : Set K := {t | (q1 * pG).eval t ≠ 0}
    have hgood_inf : good.Infinite :=
      (Set.Finite.infinite_compl (Finset.finite_toSet (q1 * pG).roots.toFinset)).mono
        fun t ht h0 ↦ (Set.mem_compl_iff _ _).mp ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hq1_ne hpG_ne)).mpr h0)))
    refine ⟨q0, q1, good, hgood_inf, fun t ht ↦ ?_⟩
    rw [Set.mem_setOf_eq, Polynomial.eval_mul] at ht
    have hq1_t := left_ne_zero_of_mul ht
    have hpG_t := right_ne_zero_of_mul ht
    let bt := update (update a tk t) t3 (q0.eval t / q1.eval t)
    have hbt_a04 : bt a04V = 0 := by
      dsimp only [bt]; rw [update_of_ne ht_bits.2.2.2.2.2.2.2.symm, update_of_ne htk_a04.symm, ha04]
    have hbt_G : eval bt G_open ≠ 0 := by
      rw [hpG t hq1_t] at hpG_t; exact right_ne_zero_of_mul hpG_t
    have hbt_A3 : eval (bt ∘ lowerInitSub 3) (topASub Q) ≠ 0 := (hopen bt hbt_a04 hbt_G).2.1
    have hbt_z3 : lowerZ Q id bt 3 = z3_0 := by
      have hdegL : L3P.degreeOf bSub ≤ 1 :=
        (MvPolynomial.degreeOf_add_le bSub _ _).trans (max_le (hB_deg bSub)
          ((MvPolynomial.degreeOf_mul_le bSub _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hA_deg bSub)))
      have hcomp : bt ∘ lowerInitSub 3 = update (update a tk t ∘ lowerInitSub 3) bSub (q0.eval t / q1.eval t) :=
        funext fun u ↦ by
          dsimp only [Function.comp_apply, bt]
          by_cases hu : u = bSub
          · subst hu; rw [update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 3 he)), update_of_ne hu]; rfl
      have hL3_t : eval (bt ∘ lowerInitSub 3) L3P = 0 := by
        rw [hcomp, eval_update_linear hdegL]
        have he0 : eval (update a tk t ∘ lowerInitSub 3) (evalZeroVar bSub L3P) = -q0.eval t := by
          dsimp only [q0]; rw [Polynomial.eval_neg, eval_polyInVar, eval_rename, neg_neg]
        have hp1 : eval (update a tk t ∘ lowerInitSub 3) (pderiv bSub L3P) = q1.eval t := by
          dsimp only [q1]; rw [eval_polyInVar, eval_rename]
        rw [he0, hp1]; field_simp [hq1_t]; ring
      dsimp only [L3P] at hL3_t; rw [map_add, map_mul, eval_C] at hL3_t
      rw [lowerZ_id_eq hMA, div_eq_iff hbt_A3]; linear_combination -hL3_t
    exact ⟨hq1_t, hbt_a04, hbt_G, hbt_z3⟩
  have hU2_const_bt (tk : InitialVertex 4) (htk_bit2 : tk.1 2 = false) (t s : K)
      (hz3 : lowerZ Q id (update (update a tk t) t3 s) 3 = z3_0)
      (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars)
      (b0 b1 b2 b3 : Bool) :
      eval (upperProf Q (update (update a tk t) t3 s) 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R) =
        eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1 b2 b3 R) := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    have hle := expand4_coeff_s8_vars hRdeg hR12 hR0 hR3 b0 b1 b2 b3 u hu
    rcases hle with hwt | rfl
    · have hlt := upperInitMap_weight_lt4 2 u hwt
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 u hwt, update_of_ne, update_of_ne]
      · intro heq; have h1 := upperInitMap_012_bit_self 2 u hwt; rw [heq, htk_bit2] at h1; exact Bool.false_ne_true h1
      · intro heq; have h1 := upperInitMap_012_bit_self 2 u hwt; rw [heq, ht_bits.2.2.1] at h1; exact Bool.false_ne_true h1
    · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hz3]
  set fXZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 true false true true fac.F)
  set gXZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 true false true true fac.G)
  set fYZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 false true true true fac.F)
  set gYZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 false true true true fac.G)
  set fZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 false false true true fac.F)
  set gZ := eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 false false true true fac.G)
  set rYZ0 : K := eval (a ∘ lowerInitSub 1 ∘ tuple0) fac.αt / eval (a ∘ lowerInitSub 1 ∘ tuple0) fac.βt
  -- Step A: freeze `z₃` and vary `t₁` → `fYZ = rYZ0 * fZ` and `gYZ = rYZ0 * gZ`!
  obtain ⟨q0_1, q1_1, good1, hgood1_inf, hfr1⟩ := hfreeze t1 ht_bits.2.2.2.1 ht_bits.2.2.2.2.2.1 ht_bits.1
  let b1 (t : K) : InitialData 4 K := update (update a t1 t) t3 (q0_1.eval t / q1_1.eval t)
  have hb1_T3 (t : K) : b1 t ∘ lowerInitSub 1 ∘ tuple3 = update (a ∘ lowerInitSub 1 ∘ tuple3) 0 t := funext fun i ↦ by
    dsimp only [Function.comp_apply, b1]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [update_of_ne (by decide : lowerInitSub 1 (tuple3 0) ≠ t3), update_self, update_self]
    · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 0), update_of_ne (by decide : lowerInitSub 1 (tuple3 1) ≠ t3),
        update_of_ne (by decide : lowerInitSub 1 (tuple3 1) ≠ t1)]; rfl
    · rw [update_of_ne (by decide : (2 : Fin 3) ≠ 0), update_of_ne (by decide : lowerInitSub 1 (tuple3 2) ≠ t3),
        update_of_ne (by decide : lowerInitSub 1 (tuple3 2) ≠ t1)]; rfl
  have hb1_T0 (t : K) : b1 t ∘ lowerInitSub 1 ∘ tuple0 = a ∘ lowerInitSub 1 ∘ tuple0 := funext fun i ↦ by
    dsimp only [Function.comp_apply, b1]; rw [update_of_ne, update_of_ne] <;> (fin_cases i <;> decide)
  have hU2_b1 (x : K) (hx : x ∈ good1) (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (b0 b1' b2' b3 : Bool) :
      eval (upperProf Q (b1 x) 2) (expand4_coeff v0 v1 v2 v3 b0 b1' b2' b3 R) =
        eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1' b2' b3 R) :=
    hU2_const_bt t1 ht_bits.1 x _ (hfr1 x hx).2.2.2 R hRdeg hR12 hR0 hR3 b0 b1' b2' b3
  let c1 (t : K) : K := eval (upperProf Q (b1 t) 1) fac.F / eval (upperProf Q (b1 t) 1) fac.G
  have hc1_inj : Set.InjOn c1 good1 := fun x₁ hx₁ x₂ hx₂ hcEq ↦ by
    have hf1 := hfr1 x₁ hx₁; have hf2 := hfr1 x₂ hx₂
    have ho1 := hopen (b1 x₁) hf1.2.1 hf1.2.2.1
    have ho2 := hopen (b1 x₂) hf2.2.1 hf2.2.2.1
    have hrat_x (x : K) (hx : x ∈ good1) : (fXZ - c1 x * gXZ) / (fZ - c1 x * gZ) =
        eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 0 x) fac.αt / eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 0 x) fac.βt := by
      have hf := hfr1 x hx; have ho := hopen (b1 x) hf.2.1 hf.2.2.1
      have h1 := ho.2.2.2.2.2.2.1
      dsimp only at h1
      rw [hU2_b1 x hx fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 true false true true,
        hU2_b1 x hx fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 true false true true,
        hU2_b1 x hx fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true,
        hU2_b1 x hx fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true,
        eval_rename, eval_rename, show (b1 x ∘ lowerInitSub 1) ∘ tuple3 = b1 x ∘ lowerInitSub 1 ∘ tuple3 from rfl,
        hb1_T3 x] at h1
      have hDZ : fZ - c1 x * gZ ≠ 0 := by
        intro h0; apply ho.2.2.2.2.2.1; dsimp only
        rw [hU2_b1 x hx fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true,
          hU2_b1 x hx fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true]
        have hG1 := ho.2.2.1; dsimp only [c1] at h0; field_simp [hG1] at h0; linear_combination h0
      have hβ : eval (update (a ∘ lowerInitSub 1 ∘ tuple3) 0 x) fac.βt ≠ 0 := by
        have := ho.2.2.2.1; rw [eval_rename] at this; rwa [← hb1_T3 x]
      rw [div_eq_div_iff hDZ hβ]; have hG1 := ho.2.2.1; dsimp only [c1]; field_simp [hG1]; linear_combination h1
    exact rat_injOn_of_wronskian_ne 0 (fac.hαt_deg 0) (fac.hβt_deg 0) (a ∘ lowerInitSub 1 ∘ tuple3) hW3_a
      (fun x hx ↦ by
        have hf := hfr1 x hx; have ho := hopen (b1 x) hf.2.1 hf.2.2.1
        have := ho.2.2.2.1; rw [eval_rename] at this; rwa [← hb1_T3 x])
      hx₁ hx₂ ((hrat_x x₁ hx₁).symm.trans (by rw [hcEq]; exact hrat_x x₂ hx₂))
  let pYZ : Polynomial K := Polynomial.C (fYZ - rYZ0 * fZ) - Polynomial.X * Polynomial.C (gYZ - rYZ0 * gZ)
  have hpYZ_0 : pYZ = 0 := by
    by_contra hpne
    have himg : c1 '' good1 ⊆ (pYZ.roots.toFinset : Set K) := by
      rintro _ ⟨x, hx, rfl⟩
      have hf := hfr1 x hx; have ho := hopen (b1 x) hf.2.1 hf.2.2.1
      have h2 := ho.2.2.2.2.2.2.2
      dsimp only at h2
      rw [hU2_b1 x hx fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false true true true,
        hU2_b1 x hx fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false true true true,
        hU2_b1 x hx fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true,
        hU2_b1 x hx fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true,
        eval_rename, eval_rename, show (b1 x ∘ lowerInitSub 1) ∘ tuple0 = b1 x ∘ lowerInitSub 1 ∘ tuple0 from rfl,
        hb1_T0 x] at h2
      have hβ0_a : eval (a ∘ lowerInitSub 1 ∘ tuple0) fac.βt ≠ 0 := by
        have := ho.2.2.2.2.1; rw [eval_rename] at this; rwa [← hb1_T0 x]
      have hG1 := ho.2.2.1
      refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr ?_))
      rw [Polynomial.IsRoot.def]
      simp only [pYZ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [c1, rYZ0]; field_simp [hG1, hβ0_a]; linear_combination h2
    exact (Finset.finite_toSet _).not_infinite ((hgood1_inf.image hc1_inj).mono himg)
  have hfYZ_eq : fYZ = rYZ0 * fZ := by
    have := congrArg (Polynomial.eval 0) hpYZ_0
    simp only [pYZ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, sub_zero, Polynomial.eval_zero] at this
    exact sub_eq_zero.mp this
  have hgYZ_eq : gYZ = rYZ0 * gZ := by
    have := congrArg (fun p : Polynomial K ↦ p.coeff 1) hpYZ_0
    simp only [pYZ, Polynomial.coeff_sub, Polynomial.coeff_C, if_neg one_ne_zero, zero_sub,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, Polynomial.coeff_zero, neg_eq_zero] at this
    exact sub_eq_zero.mp this
  -- Step B: freeze `z₃` and vary `t₂` → contradicts `hW0_a ≠ 0`!
  obtain ⟨q0_2, q1_2, good2, hgood2_inf, hfr2⟩ := hfreeze t2 ht_bits.2.2.2.2.1 ht_bits.2.2.2.2.2.2.1 ht_bits.2.1
  let b2 (s : K) : InitialData 4 K := update (update a t2 s) t3 (q0_2.eval s / q1_2.eval s)
  have hb2_T0 (s : K) : b2 s ∘ lowerInitSub 1 ∘ tuple0 = update (a ∘ lowerInitSub 1 ∘ tuple0) 0 s := funext fun i ↦ by
    dsimp only [Function.comp_apply, b2]; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [update_of_ne (by decide : lowerInitSub 1 (tuple0 0) ≠ t3), update_self, update_self]
    · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 0), update_of_ne (by decide : lowerInitSub 1 (tuple0 1) ≠ t3),
        update_of_ne (by decide : lowerInitSub 1 (tuple0 1) ≠ t2)]; rfl
    · rw [update_of_ne (by decide : (2 : Fin 3) ≠ 0), update_of_ne (by decide : lowerInitSub 1 (tuple0 2) ≠ t3),
        update_of_ne (by decide : lowerInitSub 1 (tuple0 2) ≠ t2)]; rfl
  have hU2_b2 (s : K) (hs : s ∈ good2) (R : MvPolynomial NonTop4 K) (hRdeg : ∀ u, R.degreeOf u ≤ 1)
      (hR12 : w12Sub ∉ R.vars) (hR0 : w3Sub 0 ∉ R.vars) (hR3 : w3Sub 3 ∉ R.vars) (b0 b1' b2' b3 : Bool) :
      eval (upperProf Q (b2 s) 2) (expand4_coeff v0 v1 v2 v3 b0 b1' b2' b3 R) =
        eval (upperProf Q a 2) (expand4_coeff v0 v1 v2 v3 b0 b1' b2' b3 R) :=
    hU2_const_bt t2 ht_bits.2.1 s _ (hfr2 s hs).2.2.2 R hRdeg hR12 hR0 hR3 b0 b1' b2' b3
  obtain ⟨s₁, hs₁⟩ := hgood2_inf.nonempty
  obtain ⟨s₂, hs₂⟩ := (hgood2_inf.diff (Set.finite_singleton s₁)).nonempty
  have hsne : s₂ ≠ s₁ := fun h ↦ hs₂.2 (Set.mem_singleton_iff.mpr h)
  have hconst_s (s : K) (hs : s ∈ good2) :
      eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 0 s) fac.αt /
        eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 0 s) fac.βt = rYZ0 := by
    have hf := hfr2 s hs; have ho := hopen (b2 s) hf.2.1 hf.2.2.1
    have h2 := ho.2.2.2.2.2.2.2; have hDZ := ho.2.2.2.2.2.1
    dsimp only at h2 hDZ
    rw [hU2_b2 s hs fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false true true true,
      hU2_b2 s hs fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false true true true,
      hU2_b2 s hs fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true,
      hU2_b2 s hs fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true,
      eval_rename, eval_rename, show (b2 s ∘ lowerInitSub 1) ∘ tuple0 = b2 s ∘ lowerInitSub 1 ∘ tuple0 from rfl,
      hb2_T0 s] at h2
    rw [hU2_b2 s hs fac.F hFp.2.2.2.2 hFp.2.1 hFp.2.2.1 hFp.2.2.2.1 false false true true,
      hU2_b2 s hs fac.G hGp.2.2.2.2 hGp.2.1 hGp.2.2.1 hGp.2.2.2.1 false false true true] at hDZ
    have hβs : eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 0 s) fac.βt ≠ 0 := by
      have := ho.2.2.2.2.1; rw [eval_rename] at this; rwa [← hb2_T0 s]
    have hfac : (fZ * eval (upperProf Q (b2 s) 1) fac.G - gZ * eval (upperProf Q (b2 s) 1) fac.F) *
        (eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 0 s) fac.αt - rYZ0 * eval (update (a ∘ lowerInitSub 1 ∘ tuple0) 0 s) fac.βt) = 0 := by
      dsimp only [fYZ, gYZ, fZ, gZ] at hfYZ_eq hgYZ_eq ⊢
      rw [hfYZ_eq, hgYZ_eq] at h2; linear_combination -h2
    have hα_eq := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hDZ)
    rw [hα_eq, mul_div_cancel_right₀ _ hβs]
  have heq_s := rat_injOn_of_wronskian_ne 0 (fac.hαt_deg 0) (fac.hβt_deg 0) (a ∘ lowerInitSub 1 ∘ tuple0) hW0_a
    (fun s hs ↦ by
      have hf := hfr2 s hs; have ho := hopen (b2 s) hf.2.1 hf.2.2.1
      have := ho.2.2.2.2.1; rw [eval_rename] at this; rwa [← hb2_T0 s])
    hs₂.1 hs₁ ((hconst_s s₂ hs₂.1).trans (hconst_s s₁ hs₁).symm)
  exact hsne heq_s

/-! ## Section 4. Elimination of Case 4C and the Main Theorem (`false_of_topB_eq_zero`) -/

/-- **Elimination of Case 4C (`A₁₁ ≠ 0`, `w₁₂ ∤ Bhat`):**
Combines `exists_case4CFacData`, `case4C_nonconst_indep_slot2` (on `fac` and `fac.rev`),
and `case4C_nonconst_indep_slot0` to contradict `fac.hnonconst`! -/
theorem false_of_case4C [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4CNormData Q) : False := by
  letI : DecidableEq K := Classical.decEq K
  obtain ⟨fac⟩ := exists_case4CFacData c
  have h2 := case4C_nonconst_indep_slot2 fac
  have h2_rev := case4C_nonconst_indep_slot2 fac.rev
  have hsw3_inj : Injective sw3 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; exact absurd hij (by decide))
  have h1 : (1 : Fin 3) ∉ fac.αt.vars ∧ (1 : Fin 3) ∉ fac.βt.vars := by
    have hpull (P : MvPolynomial (Fin 3) K) (hnot : (2 : Fin 3) ∉ (rename sw3 P).vars) : (1 : Fin 3) ∉ P.vars := by
      intro hmem
      have hdeg_ne : P.degreeOf 1 ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hmem
      have hdeg_0 : (rename sw3 P).degreeOf 2 = 0 := notMem_vars_iff_degreeOf_eq_zero.mp hnot
      rw [show (2 : Fin 3) = sw3 1 by decide, degreeOf_rename_of_injective hsw3_inj] at hdeg_0
      exact hdeg_ne hdeg_0
    exact ⟨hpull fac.αt h2_rev.1, hpull fac.βt h2_rev.2⟩
  have h0 := case4C_nonconst_indep_slot0 fac
  have hconst (P : MvPolynomial (Fin 3) K) (hn0 : (0 : Fin 3) ∉ P.vars) (hn1 : (1 : Fin 3) ∉ P.vars) (hn2 : (2 : Fin 3) ∉ P.vars) :
      P = C (P.coeff 0) := by
    ext m; by_cases hm : m = 0
    · subst hm; simp
    · rw [coeff_C, if_neg (Ne.symm hm)]
      by_contra hmc
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, m i ≠ 0 := by by_contra hall; push Not at hall; exact hm (Finsupp.ext hall)
      have hv : i ∈ P.vars := (mem_vars_iff_mem_support i).mpr ⟨m, MvPolynomial.mem_support_iff.mpr hmc, Finsupp.mem_support_iff.mpr hi⟩
      fin_cases i <;> [exact hn0 hv; exact hn1 hv; exact hn2 hv]
  set cα : K := fac.αt.coeff 0
  set cβ : K := fac.βt.coeff 0
  have hα_c : fac.αt = C cα := hconst fac.αt h0.1 h1.1 h2.1
  have hβ_c : fac.βt = C cβ := hconst fac.βt h0.2 h1.2 h2.2
  have ha0 : cα ≠ 0 := fun hzero ↦ fac.hαt_ne (by rw [hα_c, hzero, map_zero])
  apply fac.hnonconst (cβ / cα)
  rw [hβ_c, hα_c, ← map_mul, div_mul_cancel₀ _ ha0]

/-- **Universal `TopB0Hyp` Closure (`[Infinite K]`, arbitrary characteristic):**
Any `AllDegCandidate Q` with `A(W_low) ≠ 0`, `topB(Q) = 0`, and `W_{y₀}|_{S₁^{(0)}} = W_{y₃}|_{S₁^{(3)}} = 0`
yields `False` (used both by Lane `J_c` and by Master Theorem M Branch 2B!). -/
theorem false_of_topB0Hyp [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hHyp : TopB0Hyp Q) : False := by
  obtain ⟨lam, hHyp', _, hA_y1, hA_y2, _, hA_w23, hA_w01⟩ := exists_zeroMobius_normal_4_0 hHyp
  let Q' := zeroMobiusPoly lam Q
  let d : TopB0Data Q' := topB0Data_of_topB0Hyp hHyp'
  by_cases hB12 : evalZeroVar w12Sub d.Bhat = 0
  · exact false_of_case4B d hB12 hA_y1 hA_y2
  · obtain ⟨A11, hA_w12, hA11_not12, hA11_not0, hA11_not3, hA11_deg⟩ := lemma_4_1 d
    by_cases hA11 : A11 = 0
    · exact false_of_case4A d (by rw [hA_w12, hA11, mul_zero]) hB12
    · exact false_of_case4C {
        d := d
        hA_y1_ne := hA_y1
        hA_y2_ne := hA_y2
        hA_w23_ne := hA_w23
        hA_w01_ne := hA_w01
        A11 := A11
        hA_w12 := hA_w12
        hA11_ne := hA11
        hA11_not12 := hA11_not12
        hA11_not0 := hA11_not0
        hA11_not3 := hA11_not3
        hA11_deg := hA11_deg
        hB12_ne := hB12
      }

/-- Link 1 with the restricted normalization bundle, over any infinite field. -/
theorem false_of_topB_eq_zero23 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm23 Q)
    (htopB0 : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0) : False :=
  false_of_topB0Hyp (topB0Hyp_of_s2GZeroNorm23 hN htopB0)

/-- **Main Theorem (Link 1 — `Jc topB = 0 → False`):**
Over **every infinite field `K` of arbitrary characteristic**, no normalized World II Subcase S2
(`G ≡ 0`, `Q ∈ J_c`) 4D quadric `Q` can satisfy `topB(Q) = 0`.
Pure-kernel proof (`#print axioms false_of_topB_eq_zero` = `[propext, Classical.choice, Quot.sound]`). -/
theorem false_of_topB_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hN : S2GZeroNorm Q)
    (htopB0 : ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) = 0) : False :=
  false_of_topB_eq_zero23 hN.to23 htopB0

end TopB0Part4b

end

end IntegrableSystems.BHCC.GlobalO1Branch2W2
