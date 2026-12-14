module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub1

/-!
# Eliminating the proportional branch

Part 2 of the Branch `(II'b)` elimination.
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

section BranchIIbKill

variable {K : Type*} [Field K]

open LeafBetaH2ClassAconstBranchIIbPart1Internal

private def phiSub3 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = upperInitSub 2 ⟨fun i ↦ decide (i = 2), by decide⟩ ∨ w = upperInitSub 2 ⟨fun i ↦ decide (i = 3), by decide⟩ then
    upperInitSub 2 ⟨fun i ↦ decide (i = 1), by decide⟩
  else if w = upperInitSub 2 w13SubB then upperInitSub 2 w12SubB else w

private def gwSub3 (u : NonTop4) : NonTop4 := if u = w23SubB then w12SubB else u

private def emb3Sub3 (u : NonTop4) : InitialVertex 4 :=
  if u = w3Sub 0 then upperInitSub 2 w12SubB else lowerInitSub 3 u

private def cu2Sub3 (u : NonTop4) : NonTop4 :=
  if u = ⟨fun i ↦ decide (i = 2), by decide⟩ ∨ u = ⟨fun i ↦ decide (i = 3), by decide⟩ then
    ⟨fun i ↦ decide (i = 1), by decide⟩
  else if u = w13SubB then w12SubB else u

set_option maxHeartbeats 2400000 in
/-- **Section 1 Main Kill (`not_B1_proportional_A0`):**
In Branch `(II'b)` (`B|_{y₀ = 0} = 0`, `A|_{y₀ = 0} ≠ 0`, `B|_{S₁} = 0`), we CANNOT have
`∂_{y₀} B = C k * A|_{y₀ = 0}` for any `k ≠ 0`! -/
theorem not_B1_proportional_A0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    {k : K} (hk : k ≠ 0)
    (hB1_eq : pderiv (w3Sub 0) (topBSub P) = C k * evalZeroVar (w3Sub 0) (topASub P)) :
    False := by
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  set A₁ := pderiv (w3Sub 0) (topASub P)
  have hA₀_deg : ∀ v, A₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ _ _).trans (degreeOf_topASub_le_one hMA v)
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ _ _).trans (degreeOf_topASub_le_one hMA v)
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar _ _
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ topBSub_ne_zero_of_allDeg h (by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
    rw [hB0, hB1_eq, h0] at hdec; simpa using hdec)
  have hA_decomp : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0))
    linear_combination hdec
  have hB_decomp : topBSub P = C k * X (w3Sub 0) * A₀ := by
    have hdec := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
    rw [hB0, hB1_eq] at hdec; linear_combination hdec
  -- Step 1: On the open locus where `lowerA4 m ≠ 0` and `Z₀ ≠ 0`, `U₁` vs `U_r` (`r ∈ {2, 3, 4}`)
  -- cancels the shared `U₁.y₀ = U_r.y₀ = Z₀` and gives `A₁(U₁) A₀(U_r) = A₀(U₁) A₁(U_r)`!
  have hA_ne : ∀ m : Fin 5, lowerA4 (polyFn P) m ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA]
    exact fun h0 ↦ topASub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hB_L0_ne : lowerB4 (polyFn P) 0 ≠ 0 := by
    rw [lowerB4_eq_rename_topBSub hMA]
    exact fun h0 ↦ topBSub_ne_zero_of_allDeg h
      (MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
  have hU1_Ur : ∀ (a : InitialData 4 K), eval a (lowerB4 (polyFn P) 0) ≠ 0 → (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 → eval (upperProf P a 1) A₁ * eval (upperProf P a r) A₀ =
          eval (upperProf P a r) A₁ * eval (upperProf P a 1) A₀ := by
    intro a hB0a hAa r hr
    have hcr := cross_upperProf h a 1 r hAa
    rw [hB_decomp, hA_decomp] at hcr
    simp only [map_mul, map_add, eval_C, eval_X] at hcr
    have h1y0 : upperProf P a 1 (w3Sub 0) = lowerZ P id a 0 := by
      simpa [show upSlot 1 0 = w3Sub 0 by decide] using upperProf_upSlot P a (r := 1) (m := 0) (by decide)
    have hry0 : upperProf P a r (w3Sub 0) = lowerZ P id a 0 := by
      have hr0 : (0 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
      simpa [upSlot_zero_eq_w3Sub_0 r hr0.symm] using upperProf_upSlot P a (r := r) (m := 0) hr0
    rw [h1y0, hry0] at hcr
    have hZ0_ne : lowerZ P id a 0 ≠ 0 := by
      unfold lowerZ; exact div_ne_zero (neg_ne_zero.mpr hB0a) (hAa 0)
    have hfac : k * (lowerZ P id a 0) ^ 2 * (eval (upperProf P a 1) A₁ * eval (upperProf P a r) A₀ -
          eval (upperProf P a r) A₁ * eval (upperProf P a 1) A₀) = 0 := by
      linear_combination -hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hk (pow_ne_zero 2 hZ0_ne)))
  -- Step 2: Expand `A₀, A₁` in `(w₂₃, y₁)` (`e_t = edgeY5 0 1 = a₂₃₄`).
  set A₀00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₀)
  set A₀10 := pderiv w23SubB (evalZeroVar (w3Sub 1) A₀)
  set A₀01 := evalZeroVar w23SubB (pderiv (w3Sub 1) A₀)
  set A₀11 := pderiv w23SubB (pderiv (w3Sub 1) A₀)
  set A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁)
  set A₁10 := pderiv w23SubB (evalZeroVar (w3Sub 1) A₁)
  set A₁01 := evalZeroVar w23SubB (pderiv (w3Sub 1) A₁)
  set A₁11 := pderiv w23SubB (pderiv (w3Sub 1) A₁)
  have hQ_decomp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
      Q = evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q) + X w23SubB * pderiv w23SubB (evalZeroVar (w3Sub 1) Q) +
          X (w3Sub 1) * evalZeroVar w23SubB (pderiv (w3Sub 1) Q) + X w23SubB * X (w3Sub 1) * pderiv w23SubB (pderiv (w3Sub 1) Q) := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 1))
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB))
    have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB))
    rw [h2, h3] at h1; linear_combination h1
  have hnot_vars_4 (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQy0 : w3Sub 0 ∉ Q.vars) :
      (w3Sub 0 ∉ (evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q)).vars ∧ w3Sub 1 ∉ (evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q)).vars ∧
        w23SubB ∉ (evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q)).vars) ∧ (w3Sub 0 ∉ (pderiv w23SubB (evalZeroVar (w3Sub 1) Q)).vars ∧
        w3Sub 1 ∉ (pderiv w23SubB (evalZeroVar (w3Sub 1) Q)).vars ∧ w23SubB ∉ (pderiv w23SubB (evalZeroVar (w3Sub 1) Q)).vars) ∧
      (w3Sub 0 ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars ∧ w3Sub 1 ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars ∧
        w23SubB ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars) ∧ (w3Sub 0 ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars ∧
        w3Sub 1 ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars ∧ w23SubB ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars) := by
    have hez_sub (u : NonTop4) (R : MvPolynomial NonTop4 K) : (evalZeroVar u R).vars ⊆ R.vars := fun v hv ↦ by
      rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
      have hle := degreeOf_evalZeroVar_le u v R; omega
    refine ⟨⟨fun hv ↦ hQy0 (hez_sub _ _ (hez_sub _ _ hv)), fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) Q (hez_sub _ _ hv),
        notMem_vars_evalZeroVar w23SubB _⟩, ⟨fun hv ↦ hQy0 (hez_sub _ _ (vars_pderiv_sub _ _ hv)),
        fun hv ↦ notMem_vars_evalZeroVar (w3Sub 1) Q (vars_pderiv_sub _ _ hv),
        notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hQd w23SubB))⟩,
      ⟨fun hv ↦ hQy0 (vars_pderiv_sub _ _ (hez_sub _ _ hv)),
        fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1)) (hez_sub _ _ hv), notMem_vars_evalZeroVar w23SubB _⟩,
      ⟨fun hv ↦ hQy0 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hv)),
        fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1)) (vars_pderiv_sub _ _ hv),
        notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hQd w23SubB))⟩⟩
  have hnvA0 := hnot_vars_4 A₀ hA₀_deg hA₀_y0
  have hnvA1 := hnot_vars_4 A₁ hA₁_deg hA₁_y0
  -- Helper: under `update a (edgeY5 0 1) t`, `U₁` (modulo `y₀`) and `U_r` (modulo `y₀, y₁, w₂₃`) are CONSTANT,
  -- while `U_r.w₂₃ = t` and `U_r.y₁ = Z₁(t) = -k t A₀(L₁) / (A₀(L₁) + t A₁(L₁))`!
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have hU1_ind (a : InitialData 4 K) (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e_t t) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth 1 true u.1) < 4
    · rw [upperProf_of_lt P _ 1 u hw, upperProf_of_lt P _ 1 u hw]
      have hne : (⟨Fin.insertNth 1 true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
        have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
        simp only [Fin.insertNth_apply_same, e_t, edgeY5_val] at h1
        have hf : decide ((1 : Fin 5) ≠ 0 ∧ (1 : Fin 5) ≠ 1) = false := by simp
        rw [hf] at h1; exact Bool.noConfusion h1
      exact update_of_ne hne t a
    · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 1 u hw
      set m := missCoord (Fin.insertNth 1 true u.1)
      have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
        rw [← show upSlot 1 0 = w3Sub 0 by decide, ← hm0', ← heq_u]; exact hu)
      rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
      exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower (by decide) hm0 hne_m)
  have hUr_ind (a : InitialData 4 K) (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4)
      (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (hQw23 : w23SubB ∉ Q.vars) (t : K) :
      eval (upperProf P (update a e_t t) r) Q = eval (upperProf P a r) Q := by
    refine eval_congr_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
      have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
        have huw : u = w23SubB := by
          have he_eq : e_t = ⟨Fin.insertNth r true w23SubB.1, by rcases hr with rfl | rfl | rfl <;> decide⟩ := by
            rcases hr with rfl | rfl | rfl <;> exact Subtype.ext (by dsimp only [e_t]; decide)
          exact Subtype.ext (insertNth_bool_injective r true (congrArg Subtype.val (heq.trans he_eq)))
        exact hQw23 (huw ▸ hu)
      exact update_of_ne hne t a
    · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
      set m := missCoord (Fin.insertNth r true u.1)
      have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
        have hr0 : r ≠ 0 := by rcases hr with rfl | rfl | rfl <;> decide
        rw [← upSlot_zero_eq_w3Sub_0 r hr0, ← hm0', ← heq_u]; exact hu)
      have hm1 : m ≠ 1 := fun hm1' ↦ hQy1 (by
        rw [← upSlot_one_eq_w3Sub_1 r hr, ← hm1', ← heq_u]; exact hu)
      rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
      exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower (by decide) hm0 hm1)
  -- Helper: on any open locus where `L₀, L₁` have `A₀(L_m) ≠ 0`, expanding `A₁(U₁) A₀(U_r) = A₀(U₁) A₁(U_r)`
  -- as a quadratic in `t = a₂₃₄` yields exact `t⁰, t¹, t²` identities!
  let Gopen_t : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₀ * rename (lowerInitSub 1) A₀
  have hGopen_t_ne : Gopen_t ≠ 0 := mul_ne_zero
    (fun h0 ↦ hA₀_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm)))
    (fun h0 ↦ hA₀_ne (MvPolynomial.rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm)))
  have ht_coeffs (a : InitialData 4 K) (haG : eval a Gopen_t ≠ 0)
      (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
      (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) :
      let a1 := eval (upperProf P a 1) A₁
      let a0 := eval (upperProf P a 1) A₀
      let aL1 := eval (a ∘ lowerInitSub 1) A₀
      let a1L1 := eval (a ∘ lowerInitSub 1) A₁
      let c00 := a1 * eval (upperProf P a r) A₀00 - a0 * eval (upperProf P a r) A₁00
      let c10 := a1 * eval (upperProf P a r) A₀10 - a0 * eval (upperProf P a r) A₁10
      let c01 := a1 * eval (upperProf P a r) A₀01 - a0 * eval (upperProf P a r) A₁01
      let c11 := a1 * eval (upperProf P a r) A₀11 - a0 * eval (upperProf P a r) A₁11
      c00 = 0 ∧ (c10 - k * c01) * aL1 + c00 * a1L1 = 0 ∧ c10 * a1L1 - k * aL1 * c11 = 0 := by
    intro a1 a0 aL1 a1L1 c00 c10 c01 c11
    rw [map_mul, eval_rename, eval_rename] at haG
    have haL0 : eval (a ∘ lowerInitSub 0) A₀ ≠ 0 := left_ne_zero_of_mul haG
    have haL1 : aL1 ≠ 0 := right_ne_zero_of_mul haG
    have hL_y0 (m : Fin 5) (hm : m = 0 ∨ m = 1) (t : K) :
        (update a e_t t ∘ lowerInitSub m) = update (a ∘ lowerInitSub m) (w3Sub 0) t := by
      have he_m : e_t = lowerInitSub m (w3Sub 0) := by rcases hm with rfl | rfl <;> decide
      funext u; by_cases hu : u = w3Sub 0
      · subst hu; simp [he_m]
      · have hne : lowerInitSub m u ≠ e_t := by rw [he_m]; exact fun h' ↦ hu (lowerInitSub_injective m h')
        simp [hu, update_of_ne hne]
    have hL_ind (m : Fin 5) (hm : m = 0 ∨ m = 1) (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
        eval (update a e_t t ∘ lowerInitSub m) Q = eval (a ∘ lowerInitSub m) Q := by
      rw [hL_y0 m hm t]
      exact eval_update_of_notMem hQy0 _ t
    -- Avoid zero denominators of `L₀, L₁` and `t = 0` (`B(L₀) = k t A₀(L₀)`):
    let q_t : Polynomial K := Polynomial.X *
        (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) A₀) + Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) A₁) * Polynomial.X) *
        (Polynomial.C aL1 + Polynomial.C a1L1 * Polynomial.X)
    have hq_ne : q_t ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
      · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [haL0] at this
      · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [haL1] at this
    have hquad : ∀ t : K, q_t.eval t ≠ 0 → c00 * aL1 + ((c10 - k * c01) * aL1 + c00 * a1L1) * t +
          (c10 * a1L1 - k * aL1 * c11) * t ^ 2 = 0 := by
      intro t hqt
      simp only [q_t, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hqt
      have ht_ne : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hqt)
      have hden0 : eval (a ∘ lowerInitSub 0) A₀ + eval (a ∘ lowerInitSub 0) A₁ * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hqt)
      have hden1 : aL1 + a1L1 * t ≠ 0 := right_ne_zero_of_mul hqt
      have hAa_t : ∀ m : Fin 5, eval (update a e_t t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename]
        by_cases hm0 : m = 0
        · subst hm0; rw [hA_decomp, map_add, map_mul, eval_X, hL_y0 0 (Or.inl rfl) t, update_self,
            ← hL_y0 0 (Or.inl rfl) t, hL_ind 0 (Or.inl rfl) A₀ hA₀_y0 t, hL_ind 0 (Or.inl rfl) A₁ hA₁_y0 t]; convert hden0 using 1; ring
        · by_cases hm1 : m = 1
          · subst hm1; rw [hA_decomp, map_add, map_mul, eval_X, hL_y0 1 (Or.inr rfl) t, update_self,
              ← hL_y0 1 (Or.inr rfl) t, hL_ind 1 (Or.inr rfl) A₀ hA₀_y0 t, hL_ind 1 (Or.inr rfl) A₁ hA₁_y0 t]; convert hden1 using 1; ring
          · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm1 a t]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA m
      have hB0_t : eval (update a e_t t) (lowerB4 (polyFn P) 0) ≠ 0 := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hB_decomp]
        simp only [map_mul, eval_C, eval_X]
        rw [hL_y0 0 (Or.inl rfl) t, update_self, ← hL_y0 0 (Or.inl rfl) t, hL_ind 0 (Or.inl rfl) A₀ hA₀_y0 t]
        exact mul_ne_zero (mul_ne_zero hk ht_ne) haL0
      have hZ1_t : lowerZ P id (update a e_t t) 1 = -(k * t * aL1) / (aL1 + a1L1 * t) := by
        rw [lowerZ_id_eq hMA, hB_decomp, hA_decomp]
        simp only [map_mul, map_add, eval_C, eval_X]
        rw [hL_y0 1 (Or.inr rfl) t, update_self, ← hL_y0 1 (Or.inr rfl) t,
          hL_ind 1 (Or.inr rfl) A₀ hA₀_y0 t, hL_ind 1 (Or.inr rfl) A₁ hA₁_y0 t]
        ring
      have hrel := hU1_Ur (update a e_t t) hB0_t hAa_t r hr
      rw [hU1_ind a A₁ hA₁_y0 t, hU1_ind a A₀ hA₀_y0 t] at hrel
      have hw23_r : upperProf P (update a e_t t) r w23SubB = t := by
        have hw : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl | rfl <;> decide
        have heq : (⟨Fin.insertNth r true w23SubB.1, hw⟩ : InitialVertex 4) = e_t := by
          rcases hr with rfl | rfl | rfl <;> exact Subtype.ext (by dsimp only [e_t]; decide)
        rw [upperProf_of_lt P _ r w23SubB hw, heq, update_self]
      have hy1_r : upperProf P (update a e_t t) r (w3Sub 1) = lowerZ P id (update a e_t t) 1 := by
        have hr1 : (1 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
        simpa [upSlot_one_eq_w3Sub_1 r hr] using upperProf_upSlot P (update a e_t t) hr1
      have hA0r := congrArg (MvPolynomial.eval (upperProf P (update a e_t t) r)) (hQ_decomp A₀ hA₀_deg)
      have hA1r := congrArg (MvPolynomial.eval (upperProf P (update a e_t t) r)) (hQ_decomp A₁ hA₁_deg)
      rw [hA0r, hA1r] at hrel
      simp only [map_add, map_mul, eval_X] at hrel
      rw [hw23_r, hy1_r, hZ1_t, hUr_ind a r hr A₀00 hnvA0.1.1 hnvA0.1.2.1 hnvA0.1.2.2 t,
        hUr_ind a r hr A₀10 hnvA0.2.1.1 hnvA0.2.1.2.1 hnvA0.2.1.2.2 t, hUr_ind a r hr A₀01 hnvA0.2.2.1.1 hnvA0.2.2.1.2.1 hnvA0.2.2.1.2.2 t,
        hUr_ind a r hr A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 hnvA0.2.2.2.2.2 t, hUr_ind a r hr A₁00 hnvA1.1.1 hnvA1.1.2.1 hnvA1.1.2.2 t,
        hUr_ind a r hr A₁10 hnvA1.2.1.1 hnvA1.2.1.2.1 hnvA1.2.1.2.2 t, hUr_ind a r hr A₁01 hnvA1.2.2.1.1 hnvA1.2.2.1.2.1 hnvA1.2.2.1.2.2 t,
        hUr_ind a r hr A₁11 hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 hnvA1.2.2.2.2.2 t] at hrel
      have hden1' : aL1 + t * a1L1 ≠ 0 := by convert hden1 using 1; ring
      field_simp [hden1, hden1'] at hrel
      dsimp only [c00, c10, c01, c11, a1, a0]
      linear_combination hrel
    obtain ⟨h0, h1, h2⟩ := quad_coeffs_eq_zero_outside _ _ _ q_t hq_ne hquad
    exact ⟨(mul_eq_zero.mp h0).resolve_right haL1, h1, h2⟩
  -- Helper: once we have `A₁(U₁) G'(U_r) = F'(U_r) A₀(U₁)` (`r = 2, 3, 4`) with `(F', G')` derived from
  -- `(A₁, A₀)` by linear combinations of `evalZeroVar`/`pderiv` in `(w₂₃, y₁)`, apply `ratio_const_of_equal_upper1_234`!
  have hkill_via_ratio (F' G' : MvPolynomial NonTop4 K)
      (hF'd : ∀ v, F'.degreeOf v ≤ 1) (hG'd : ∀ v, G'.degreeOf v ≤ 1)
      (hF'y1 : w3Sub 1 ∉ F'.vars) (hG'y1 : w3Sub 1 ∉ G'.vars) (hG'ne : G' ≠ 0)
      (hWy_imp : (∀ j : Fin 4, pairWronskian A₁ A₀ (w3Sub j) = 0) → ∀ j : Fin 4, pairWronskian F' G' (w3Sub j) = 0)
      (heq' : ∀ (a : InitialData 4 K), eval a Gopen_t ≠ 0 → (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 → eval (upperProf P a 1) A₁ * eval (upperProf P a r) G' =
            eval (upperProf P a r) F' * eval (upperProf P a 1) A₀) : False := by
    obtain ⟨c, hc⟩ := ratio_const_of_equal_upper1_234 h hA₁_deg hA₀_deg hF'd hG'd
      hA₁_y0 hA₀_y0 hF'y1 hG'y1 hA₀_ne hG'ne hWy_imp Gopen_t hGopen_t_ne heq'
    exact not_A1_and_B1_proportional_A0 h hBs1 hB0 hk hB1_eq hc
  -- Helper: `pairWronskian` of `(evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁), ...)` from `hWy`:
  have hpw_evalZero (F G : MvPolynomial NonTop4 K) (u v : NonTop4) (huv : u ≠ v)
      (hFd : F.degreeOf v ≤ 1) (hGd : G.degreeOf v ≤ 1)
      (hW : pairWronskian F G v = 0) :
      pairWronskian (evalZeroVar u F) (evalZeroVar u G) v = 0 := by
    have h1 := congrArg (evalZeroVar u) hW
    rw [pairWronskian, map_zero, map_sub, map_mul, map_mul, evalZeroVar_pderiv huv hFd, evalZeroVar_pderiv huv hGd] at h1
    exact h1
  have hpw_scale (F G : MvPolynomial NonTop4 K) (v : NonTop4) (u : NonTop4) (huv : u ≠ v)
      (hFu : F.degreeOf u ≤ 1) (hGu : G.degreeOf u ≤ 1)
      (hFv : F.degreeOf v ≤ 1) (hGv : G.degreeOf v ≤ 1)
      (hF0 : evalZeroVar u F = 0) (hG0 : evalZeroVar u G = 0)
      (hW : pairWronskian F G v = 0) :
      pairWronskian (pderiv u F) (pderiv u G) v = 0 := by
    have hF_eq : F = X u * pderiv u F := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar hFu; rw [hF0, add_zero] at h1; exact h1
    have hG_eq : G = X u * pderiv u G := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar hGu; rw [hG0, add_zero] at h1; exact h1
    have hpdF : pderiv v F = X u * pderiv v (pderiv u F) := by
      conv_lhs => rw [hF_eq]
      rw [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne huv]; simp [smul_eq_mul]
    have hpdG : pderiv v G = X u * pderiv v (pderiv u G) := by
      conv_lhs => rw [hG_eq]
      rw [Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne huv]; simp [smul_eq_mul]
    have hmul : (X u : MvPolynomial NonTop4 K) ^ 2 * pairWronskian (pderiv u F) (pderiv u G) v = 0 := by
      rw [pairWronskian]
      have h0 : (X u * pderiv v (pderiv u F)) * (X u * pderiv u G) -
          (X u * pderiv u F) * (X u * pderiv v (pderiv u G)) = 0 := by
        rw [← hpdF, ← hpdG, ← hF_eq, ← hG_eq]; exact hW
      linear_combination h0
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (MvPolynomial.X_ne_zero u))
  -- Case split on `(A₀00, A₀10 - C k * A₀01, A₀01)`:
  by_cases hA000 : A₀00 ≠ 0
  · -- Subcase 1: `A₀00 ≠ 0`.
    refine hkill_via_ratio A₁00 A₀00
      (fun v ↦ (degreeOf_evalZeroVar_le _ _ _).trans ((degreeOf_evalZeroVar_le _ _ _).trans (hA₁_deg v)))
      (fun v ↦ (degreeOf_evalZeroVar_le _ _ _).trans ((degreeOf_evalZeroVar_le _ _ _).trans (hA₀_deg v)))
      hnvA1.1.2.1 hnvA0.1.2.1 hA000
      (fun hWy j ↦ by
        fin_cases j
        · change pairWronskian A₁00 A₀00 (w3Sub 0) = 0
          rw [pairWronskian, pderiv_eq_zero_of_notMem_vars hnvA1.1.1, pderiv_eq_zero_of_notMem_vars hnvA0.1.1]; ring
        · change pairWronskian A₁00 A₀00 (w3Sub 1) = 0
          rw [pairWronskian, pderiv_eq_zero_of_notMem_vars hnvA1.1.2.1, pderiv_eq_zero_of_notMem_vars hnvA0.1.2.1]; ring
        · exact hpw_evalZero _ _ w23SubB (w3Sub 2) (by decide)
            ((degreeOf_evalZeroVar_le _ _ _).trans (hA₁_deg _))
            ((degreeOf_evalZeroVar_le _ _ _).trans (hA₀_deg _))
            (hpw_evalZero A₁ A₀ (w3Sub 1) (w3Sub 2) (by decide) (hA₁_deg _) (hA₀_deg _) (hWy 2))
        · exact hpw_evalZero _ _ w23SubB (w3Sub 3) (by decide)
            ((degreeOf_evalZeroVar_le _ _ _).trans (hA₁_deg _))
            ((degreeOf_evalZeroVar_le _ _ _).trans (hA₀_deg _))
            (hpw_evalZero A₁ A₀ (w3Sub 1) (w3Sub 3) (by decide) (hA₁_deg _) (hA₀_deg _) (hWy 3)))
      fun a haG haA r hr ↦ by have h1 := (ht_coeffs a haG haA r hr).1; linear_combination h1
  · push Not at hA000
    -- From `c00 = 0` and `A₀00 = 0`, we immediately get `A₁00 = 0`!
    have hA100 : A₁00 = 0 := by
      refine eq_zero_of_eval_upperProf_zero h 2 A₁00 (Gopen_t * clearedUpperEval P 1 A₀)
        (mul_ne_zero hGopen_t_ne (clearedUpperEval_ne_zero h 1 hA₀_deg hA₀_ne)) fun a haH haA ↦ ?_
      rw [map_mul] at haH
      have hc00 := (ht_coeffs a (left_ne_zero_of_mul haH) haA 2 (Or.inl rfl)).1
      rw [hA000, map_zero, mul_zero, zero_sub, neg_eq_zero] at hc00
      have ha0 : eval (upperProf P a 1) A₀ ≠ 0 := by
        have hcl := right_ne_zero_of_mul haH
        rw [eval_clearedUpperEval 1 hA₀_deg a (fun j _ ↦ haA j)] at hcl
        exact right_ne_zero_of_mul hcl
      exact (mul_eq_zero.mp hc00).resolve_left ha0
    -- Subcase 2: `A₀10 - C k * A₀01 ≠ 0`.
    by_cases hlin : A₀10 - C k * A₀01 ≠ 0
    · set F' := A₁10 - C k * A₁01
      set G' := A₀10 - C k * A₀01
      have hdeg_lin (P₁ P₂ : MvPolynomial NonTop4 K) (h1 : ∀ v, P₁.degreeOf v ≤ 1) (h2 : ∀ v, P₂.degreeOf v ≤ 1) :
          ∀ v, (P₁ - C k * P₂).degreeOf v ≤ 1 := fun v ↦
        (degreeOf_sub_le v _ _).trans (max_le (h1 v) ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact h2 v)))
      have hnv_lin (P₁ P₂ : MvPolynomial NonTop4 K) (u : NonTop4) (h1 : u ∉ P₁.vars) (h2 : u ∉ P₂.vars) :
          u ∉ (P₁ - C k * P₂).vars := fun hu ↦ by
        rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset (p := _) (q := _) hu) with hL | hR
        · exact h1 hL
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hR) with hC | hP
          · simp at hC
          · exact h2 hP
      have hF'd : ∀ v, F'.degreeOf v ≤ 1 := hdeg_lin A₁10 A₁01
        (fun v ↦ (degreeOf_pderiv_le _ _ _).trans ((degreeOf_evalZeroVar_le _ _ _).trans (hA₁_deg v)))
        (fun v ↦ (degreeOf_evalZeroVar_le _ _ _).trans ((degreeOf_pderiv_le _ _ _).trans (hA₁_deg v)))
      have hG'd : ∀ v, G'.degreeOf v ≤ 1 := hdeg_lin A₀10 A₀01
        (fun v ↦ (degreeOf_pderiv_le _ _ _).trans ((degreeOf_evalZeroVar_le _ _ _).trans (hA₀_deg v)))
        (fun v ↦ (degreeOf_evalZeroVar_le _ _ _).trans ((degreeOf_pderiv_le _ _ _).trans (hA₀_deg v)))
      refine hkill_via_ratio F' G' hF'd hG'd
        (hnv_lin _ _ _ hnvA1.2.1.2.1 hnvA1.2.2.1.2.1)
        (hnv_lin _ _ _ hnvA0.2.1.2.1 hnvA0.2.2.1.2.1) hlin
        (fun hWy j ↦ by
          fin_cases j
          · change pairWronskian F' G' (w3Sub 0) = 0
            rw [pairWronskian, pderiv_eq_zero_of_notMem_vars (hnv_lin _ _ _ hnvA1.2.1.1 hnvA1.2.2.1.1),
              pderiv_eq_zero_of_notMem_vars (hnv_lin _ _ _ hnvA0.2.1.1 hnvA0.2.2.1.1)]; ring
          · change pairWronskian F' G' (w3Sub 1) = 0
            rw [pairWronskian, pderiv_eq_zero_of_notMem_vars (hnv_lin _ _ _ hnvA1.2.1.2.1 hnvA1.2.2.1.2.1),
              pderiv_eq_zero_of_notMem_vars (hnv_lin _ _ _ hnvA0.2.1.2.1 hnvA0.2.2.1.2.1)]; ring
          · -- Extract `t²` coefficient of `pairWronskian A₁ A₀ (w3Sub 2) = 0` at `(w₂₃ = t, y₁ = -k * t)`:
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
              one_ne_zero fun g _ ↦ ?_
            have hpoly : ∀ t : K, eval g (pairWronskian F' G' (w3Sub 2)) * t ^ 2 +
                  (-k * (eval g (pderiv (w3Sub 2) F') * eval g A₀11 - eval g F' * eval g (pderiv (w3Sub 2) A₀11) +
                    eval g (pderiv (w3Sub 2) A₁11) * eval g G' - eval g A₁11 * eval g (pderiv (w3Sub 2) G'))) * t ^ 3 +
                  (k ^ 2 * eval g (pairWronskian A₁11 A₀11 (w3Sub 2))) * t ^ 4 = 0 := fun t ↦ by
              let gt := update (update g w23SubB t) (w3Sub 1) (-k * t)
              have hev := congrArg (MvPolynomial.eval gt) (hWy 2)
              rw [map_zero, pairWronskian, map_sub, map_mul, map_mul] at hev
              have hgt_ind (Q : MvPolynomial NonTop4 K) (h1 : w3Sub 1 ∉ Q.vars) (hw : w23SubB ∉ Q.vars) :
                  eval gt Q = eval g Q := eval_congr_vars fun u hu ↦ by
                have hu1 : u ≠ w3Sub 1 := fun he ↦ h1 (he ▸ hu)
                have huw : u ≠ w23SubB := fun he ↦ hw (he ▸ hu)
                simp [gt, update_of_ne hu1, update_of_ne huw]
              have hpd2_decomp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
                  (hQ00 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q) = 0)
                  (hnv10 : w3Sub 1 ∉ (pderiv w23SubB (evalZeroVar (w3Sub 1) Q)).vars ∧
                    w23SubB ∉ (pderiv w23SubB (evalZeroVar (w3Sub 1) Q)).vars)
                  (hnv01 : w3Sub 1 ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars ∧
                    w23SubB ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars)
                  (hnv11 : w3Sub 1 ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars ∧ w23SubB ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars) :
                  eval gt Q = t * eval g (pderiv w23SubB (evalZeroVar (w3Sub 1) Q) -
                      C k * evalZeroVar w23SubB (pderiv (w3Sub 1) Q)) -
                    k * t ^ 2 * eval g (pderiv w23SubB (pderiv (w3Sub 1) Q)) ∧ eval gt (pderiv (w3Sub 2) Q) = t * eval g (pderiv (w3Sub 2)
                      (pderiv w23SubB (evalZeroVar (w3Sub 1) Q) -
                        C k * evalZeroVar w23SubB (pderiv (w3Sub 1) Q))) -
                    k * t ^ 2 * eval g (pderiv (w3Sub 2) (pderiv w23SubB (pderiv (w3Sub 1) Q))) := by
                have hQeq := hQ_decomp Q hQd; rw [hQ00, zero_add] at hQeq
                have hQpd : pderiv (w3Sub 2) Q = X w23SubB * pderiv (w3Sub 2) (pderiv w23SubB (evalZeroVar (w3Sub 1) Q)) +
                    X (w3Sub 1) * pderiv (w3Sub 2) (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)) +
                    X w23SubB * X (w3Sub 1) * pderiv (w3Sub 2) (pderiv w23SubB (pderiv (w3Sub 1) Q)) := by
                  conv_lhs => rw [hQeq]
                  simp only [map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w23SubB ≠ w3Sub 2),
                    pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), smul_eq_mul, mul_zero, add_zero]
                have hgt_w : gt w23SubB = t := by simp [gt, Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1)]
                have hgt_1 : gt (w3Sub 1) = -k * t := by simp [gt]
                constructor
                · conv_lhs => rw [hQeq]
                  simp only [map_add, map_mul, map_sub, eval_X, eval_C]
                  rw [hgt_w, hgt_1, hgt_ind _ hnv10.1 hnv10.2, hgt_ind _ hnv01.1 hnv01.2, hgt_ind _ hnv11.1 hnv11.2]; ring
                · conv_lhs => rw [hQpd]
                  simp only [map_add, map_mul, map_sub, eval_X, eval_C, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
                  rw [hgt_w, hgt_1, hgt_ind _ (fun hv ↦ hnv10.1 (vars_pderiv_sub _ _ hv)) (fun hv ↦ hnv10.2 (vars_pderiv_sub _ _ hv)),
                    hgt_ind _ (fun hv ↦ hnv01.1 (vars_pderiv_sub _ _ hv)) (fun hv ↦ hnv01.2 (vars_pderiv_sub _ _ hv)),
                    hgt_ind _ (fun hv ↦ hnv11.1 (vars_pderiv_sub _ _ hv)) (fun hv ↦ hnv11.2 (vars_pderiv_sub _ _ hv))]
                  ring
              obtain ⟨hA1_ev, hA1_pd⟩ := hpd2_decomp A₁ hA₁_deg hA100
                ⟨hnvA1.2.1.2.1, hnvA1.2.1.2.2⟩ ⟨hnvA1.2.2.1.2.1, hnvA1.2.2.1.2.2⟩ ⟨hnvA1.2.2.2.2.1, hnvA1.2.2.2.2.2⟩
              obtain ⟨hA0_ev, hA0_pd⟩ := hpd2_decomp A₀ hA₀_deg hA000
                ⟨hnvA0.2.1.2.1, hnvA0.2.1.2.2⟩ ⟨hnvA0.2.2.1.2.1, hnvA0.2.2.1.2.2⟩ ⟨hnvA0.2.2.2.2.1, hnvA0.2.2.2.2.2⟩
              rw [hA1_ev, hA1_pd, hA0_ev, hA0_pd] at hev
              rw [pairWronskian, pairWronskian]
              simp only [map_sub, map_mul]
              linear_combination hev
            have h0 := (cubic_coeffs_eq_zero_outside (eval g (pairWronskian F' G' (w3Sub 2))) _ _ 0
              (Polynomial.X ^ 2) (pow_ne_zero 2 Polynomial.X_ne_zero) fun t ht ↦ by
                have ht0 : t ≠ 0 := by
                  intro h0'; subst h0'; simp at ht
                have hfac : t ^ 2 * (eval g (pairWronskian F' G' (w3Sub 2)) +
                    (-k * (eval g (pderiv (w3Sub 2) F') * eval g A₀11 - eval g F' * eval g (pderiv (w3Sub 2) A₀11) +
                      eval g (pderiv (w3Sub 2) A₁11) * eval g G' - eval g A₁11 * eval g (pderiv (w3Sub 2) G'))) * t +
                    (k ^ 2 * eval g (pairWronskian A₁11 A₀11 (w3Sub 2))) * t ^ 2 + 0 * t ^ 3) = 0 := by
                  linear_combination hpoly t
                exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ht0)).1
            exact h0
          · -- Exact twin for `w3Sub 3`:
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
              one_ne_zero fun g _ ↦ ?_
            have hpoly : ∀ t : K, eval g (pairWronskian F' G' (w3Sub 3)) * t ^ 2 +
                  (-k * (eval g (pderiv (w3Sub 3) F') * eval g A₀11 - eval g F' * eval g (pderiv (w3Sub 3) A₀11) +
                    eval g (pderiv (w3Sub 3) A₁11) * eval g G' - eval g A₁11 * eval g (pderiv (w3Sub 3) G'))) * t ^ 3 +
                  (k ^ 2 * eval g (pairWronskian A₁11 A₀11 (w3Sub 3))) * t ^ 4 = 0 := fun t ↦ by
              let gt := update (update g w23SubB t) (w3Sub 1) (-k * t)
              have hev := congrArg (MvPolynomial.eval gt) (hWy 3)
              rw [map_zero, pairWronskian, map_sub, map_mul, map_mul] at hev
              have hgt_ind (Q : MvPolynomial NonTop4 K) (h1 : w3Sub 1 ∉ Q.vars) (hw : w23SubB ∉ Q.vars) :
                  eval gt Q = eval g Q := eval_congr_vars fun u hu ↦ by
                have hu1 : u ≠ w3Sub 1 := fun he ↦ h1 (he ▸ hu)
                have huw : u ≠ w23SubB := fun he ↦ hw (he ▸ hu)
                simp [gt, update_of_ne hu1, update_of_ne huw]
              have hpd3_decomp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
                  (hQ00 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q) = 0)
                  (hnv10 : w3Sub 1 ∉ (pderiv w23SubB (evalZeroVar (w3Sub 1) Q)).vars ∧
                    w23SubB ∉ (pderiv w23SubB (evalZeroVar (w3Sub 1) Q)).vars)
                  (hnv01 : w3Sub 1 ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars ∧
                    w23SubB ∉ (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)).vars)
                  (hnv11 : w3Sub 1 ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars ∧ w23SubB ∉ (pderiv w23SubB (pderiv (w3Sub 1) Q)).vars) :
                  eval gt Q = t * eval g (pderiv w23SubB (evalZeroVar (w3Sub 1) Q) -
                      C k * evalZeroVar w23SubB (pderiv (w3Sub 1) Q)) -
                    k * t ^ 2 * eval g (pderiv w23SubB (pderiv (w3Sub 1) Q)) ∧ eval gt (pderiv (w3Sub 3) Q) = t * eval g (pderiv (w3Sub 3)
                      (pderiv w23SubB (evalZeroVar (w3Sub 1) Q) -
                        C k * evalZeroVar w23SubB (pderiv (w3Sub 1) Q))) -
                    k * t ^ 2 * eval g (pderiv (w3Sub 3) (pderiv w23SubB (pderiv (w3Sub 1) Q))) := by
                have hQeq := hQ_decomp Q hQd; rw [hQ00, zero_add] at hQeq
                have hQpd : pderiv (w3Sub 3) Q = X w23SubB * pderiv (w3Sub 3) (pderiv w23SubB (evalZeroVar (w3Sub 1) Q)) +
                    X (w3Sub 1) * pderiv (w3Sub 3) (evalZeroVar w23SubB (pderiv (w3Sub 1) Q)) +
                    X w23SubB * X (w3Sub 1) * pderiv (w3Sub 3) (pderiv w23SubB (pderiv (w3Sub 1) Q)) := by
                  conv_lhs => rw [hQeq]
                  simp only [map_add, Derivation.leibniz, pderiv_X_of_ne (by decide : w23SubB ≠ w3Sub 3),
                    pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), smul_eq_mul, mul_zero, add_zero]
                have hgt_w : gt w23SubB = t := by simp [gt, Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1)]
                have hgt_1 : gt (w3Sub 1) = -k * t := by simp [gt]
                constructor
                · conv_lhs => rw [hQeq]
                  simp only [map_add, map_mul, map_sub, eval_X, eval_C]
                  rw [hgt_w, hgt_1, hgt_ind _ hnv10.1 hnv10.2, hgt_ind _ hnv01.1 hnv01.2, hgt_ind _ hnv11.1 hnv11.2]; ring
                · conv_lhs => rw [hQpd]
                  simp only [map_add, map_mul, map_sub, eval_X, eval_C, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
                  rw [hgt_w, hgt_1, hgt_ind _ (fun hv ↦ hnv10.1 (vars_pderiv_sub _ _ hv)) (fun hv ↦ hnv10.2 (vars_pderiv_sub _ _ hv)),
                    hgt_ind _ (fun hv ↦ hnv01.1 (vars_pderiv_sub _ _ hv)) (fun hv ↦ hnv01.2 (vars_pderiv_sub _ _ hv)),
                    hgt_ind _ (fun hv ↦ hnv11.1 (vars_pderiv_sub _ _ hv)) (fun hv ↦ hnv11.2 (vars_pderiv_sub _ _ hv))]
                  ring
              obtain ⟨hA1_ev, hA1_pd⟩ := hpd3_decomp A₁ hA₁_deg hA100
                ⟨hnvA1.2.1.2.1, hnvA1.2.1.2.2⟩ ⟨hnvA1.2.2.1.2.1, hnvA1.2.2.1.2.2⟩ ⟨hnvA1.2.2.2.2.1, hnvA1.2.2.2.2.2⟩
              obtain ⟨hA0_ev, hA0_pd⟩ := hpd3_decomp A₀ hA₀_deg hA000
                ⟨hnvA0.2.1.2.1, hnvA0.2.1.2.2⟩ ⟨hnvA0.2.2.1.2.1, hnvA0.2.2.1.2.2⟩ ⟨hnvA0.2.2.2.2.1, hnvA0.2.2.2.2.2⟩
              rw [hA1_ev, hA1_pd, hA0_ev, hA0_pd] at hev
              rw [pairWronskian, pairWronskian]
              simp only [map_sub, map_mul]
              linear_combination hev
            exact (cubic_coeffs_eq_zero_outside (eval g (pairWronskian F' G' (w3Sub 3))) _ _ 0
              (Polynomial.X ^ 2) (pow_ne_zero 2 Polynomial.X_ne_zero) fun t ht ↦ by
                have ht0 : t ≠ 0 := fun h0' ↦ by subst h0'; simp at ht
                have hfac : t ^ 2 * (eval g (pairWronskian F' G' (w3Sub 3)) +
                    (-k * (eval g (pderiv (w3Sub 3) F') * eval g A₀11 - eval g F' * eval g (pderiv (w3Sub 3) A₀11) +
                      eval g (pderiv (w3Sub 3) A₁11) * eval g G' - eval g A₁11 * eval g (pderiv (w3Sub 3) G'))) * t +
                    (k ^ 2 * eval g (pairWronskian A₁11 A₀11 (w3Sub 3))) * t ^ 2 + 0 * t ^ 3) = 0 := by
                  linear_combination hpoly t
                exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ht0)).1)
        fun a haG haA r hr ↦ by
          have ⟨hc00, hc1, _⟩ := ht_coeffs a haG haA r hr
          rw [hc00, zero_mul, add_zero] at hc1
          have haL1 : eval (a ∘ lowerInitSub 1) A₀ ≠ 0 := by
            rw [map_mul, eval_rename, eval_rename] at haG; exact right_ne_zero_of_mul haG
          have hsub := (mul_eq_zero.mp hc1).resolve_right haL1
          simp only [F', G', map_sub, map_mul, eval_C]
          linear_combination hsub
    · push Not at hlin
      have hA010_eq : A₀10 = C k * A₀01 := sub_eq_zero.mp hlin
      -- From `hc1` (`c10 = k * c01`) and `A₀10 = C k * A₀01`, we get `A₁10 = C k * A₁01`!
      have hA110_eq : A₁10 = C k * A₁01 := by
        refine sub_eq_zero.mp (eq_zero_of_eval_upperProf_zero h 2 (A₁10 - C k * A₁01)
          (Gopen_t * clearedUpperEval P 1 A₀)
          (mul_ne_zero hGopen_t_ne (clearedUpperEval_ne_zero h 1 hA₀_deg hA₀_ne)) fun a haH haA ↦ ?_)
        rw [map_mul] at haH
        have ⟨hc00, hc1, _⟩ := ht_coeffs a (left_ne_zero_of_mul haH) haA 2 (Or.inl rfl)
        rw [hc00, zero_mul, add_zero] at hc1
        have haL1 : eval (a ∘ lowerInitSub 1) A₀ ≠ 0 := by
          have := left_ne_zero_of_mul haH; rw [map_mul, eval_rename, eval_rename] at this
          exact right_ne_zero_of_mul this
        have hsub := (mul_eq_zero.mp hc1).resolve_right haL1
        have ha0 : eval (upperProf P a 1) A₀ ≠ 0 := by
          have hcl := right_ne_zero_of_mul haH
          rw [eval_clearedUpperEval 1 hA₀_deg a (fun j _ ↦ haA j)] at hcl
          exact right_ne_zero_of_mul hcl
        have hA010_ev := congrArg (MvPolynomial.eval (upperProf P a 2)) hA010_eq
        simp only [map_mul, eval_C] at hA010_ev
        have hfac : eval (upperProf P a 1) A₀ * eval (upperProf P a 2) (A₁10 - C k * A₁01) = 0 := by
          simp only [map_sub, map_mul, eval_C]
          linear_combination -hsub + eval (upperProf P a 1) A₁ * hA010_ev
        exact (mul_eq_zero.mp hfac).resolve_left ha0
      -- Now use `a₃₄ = L₁.w₂₃` and `a₀₃₄ = L₁.y₁` (BOTH absent from `U₁`, `U₂`, `L₃`, `L₄`, `L₀`?
      -- Wait: `a₃₄` is `L₀.w₂₃`, `a₀₃₄` is NOT in `L₀`! Check: `a₀₃₄ = edgeY5 1 2` is `L₁.y₁` and `L₂.y₁`!
      -- Wait: `a₀₃₄` IS in `L₂.y₁` which feeds `U₁.y₁ = Z₂`! So keep `a₀₃₄` fixed and vary `a₃₄`?
      -- Check: `a₃₄` is in `L₀.w₂₃, L₁.w₂₃, L₂.w₂₃` — `L₂.w₂₃` feeds `Z₂ = U₁.y₁`!
      -- OH! Good thing we noticed `L₂` contains BOTH `a₃₄` and `a₀₃₄`!
      -- INSTEAD: use `a₀₃₄` (or `a₃₄`) directly in `c10 * A₁(L₁) = k * A₀(L₁) * c11`?
      -- NO! Look at `r = 2` vs `U₀`: in `U₂`, `U₂` has `Z₃, Z₄` (NO `Z₂`!), AND what about `U₁`?
      -- `U₁.y₁ = Z₂` DOES depend on `L₂`, WHICH DOES contain `a₃₄` and `a₀₃₄`!
      -- WAIT A SECOND!! We ALREADY have `hU1_Ur` AND we ALSO have `U₀` vs `U₂` (which has `Z₁, Z₂` in `U₀` and `Z₀, Z₁` in `U₂`)!
      -- EVEN SIMPLER: Look at `c10 * A₁(L₁) = k * A₀(L₁) * c11` for `r = 2`, and vary `a₀₂₄ = L₁.y₂`? No, `U₂.w₀₃ = a₀₂₄`.
      -- Look at `a₂ = L₁.u₁`, `a₀₂ = L₁.w₀₁`, `a₂₃ = L₁.w₁₂`, `a₂₄ = L₁.w₁₃`, `a₀₂₃ = L₁.y₃`, `a₀₂₄ = L₁.y₂`!
      -- ALL of those are in `U₂`! What is in `L₁` and NOT in `U₁, U₂, L₂, L₃, L₄`?
      -- Nothing is absent from ALL of `U₁, U₂, L₂, L₃, L₄` — wait: what about `a₃₄`? `a₃₄` IS in `L₂`!
      -- AHA!! Look at `a₁ = L₂.u₁` vs `a₀ = L₁.u₀`? No, check `A₀01 = 0` vs `A₀01 ≠ 0`:
      -- Wait: in `c10(U_r) * A₁(L₁) = k * A₀(L₁) * c11(U_r)`, substitute `r = 2`:
      --   If `A₀01 = 0`, then `A₀ = w₂₃ y₁ A₀11` (`A₀11 ≠ 0`)!
      --   Look at `L₁`: `A₀(L₁) = a₃₄ a₀₃₄ A₀11(L₁)`, `A₁(L₁) = (k a₃₄ + a₀₃₄) A₁01(L₁) + a₃₄ a₀₃₄ A₁11(L₁)`.
      --   SET `a₃₄ = 0` (`L₁.w₂₃ = 0` AND `L₂.w₂₃ = 0` AND `L₀.w₂₃ = 0` — wait: then `A₀(L_m) = 0`!).
      --   EVEN BETTER: look at `L₁` vs `U₀` vs `U₂` (`cross_upperProf h a 0 2`)!!
      --   In `cross_upperProf h a 0 2`: `B(U₀) A(U₂) = B(U₂) A(U₀)`!
      --   Since `B = k y₀ A₀` and `A = A₀ + y₀ A₁`:
      --   `k Z₁ A₀(U₀) (A₀(U₂) + Z₀ A₁(U₂)) = k Z₀ A₀(U₂) (A₀(U₀) + Z₁ A₁(U₀))`!
      --   Divide by `k Z₀ Z₁ A₀(U₀) A₀(U₂)`:
      --     `1/Z₀ + A₁(U₂)/A₀(U₂) = 1/Z₁ + A₁(U₀)/A₀(U₀)`!
      --   Recall `1/Z_m = -1/(k y₀(L_m)) - A₁(L_m)/(k A₀(L_m))`, and `y₀(L₀) = y₀(L₁) = a₂₃₄` CANCELS!!
      --   SO WE GET:
      --     `k * (A₁(U₂)/A₀(U₂) - A₁(U₀)/A₀(U₀)) = A₁(L₀)/A₀(L₀) - A₁(L₁)/A₀(L₁)`!!
      --   LOOK AT `s = a₁₃₄ = L₀.y₁ = L₂.y₀` IN THAT EQUATION!!
      --   - `U₂` DOES NOT CONTAIN `a₁₃₄` AT ALL!! (Not in `U₂.dir`, not in `L₃`, not in `L₄`!)
      --   - `L₁` DOES NOT CONTAIN `a₁₃₄` AT ALL!! (Bit 1 = 0, `a₁₃₄` has bit 1 = 1!)
      --   - `U₀.y₁ = Z₂(s) = -k s A₀(L₂) / (A₀(L₂) + s A₁(L₂))`, while `U₀.dir, Z₁, Z₃, Z₄` DO NOT CONTAIN `a₁₃₄`!!
      --   - `L₀.y₁ = s`, while `L₀.w₂₃ = a₃₄` DOES NOT CONTAIN `a₁₃₄`!!
      --   SO `k * A₁(U₀)(Z₂(s)) / A₀(U₀)(Z₂(s)) + A₁(L₀)(s) / A₀(L₀)(s)` IS **INDEPENDENT OF `s`**!!
      -- Shared `U₀` vs `U₂` identity (`k * (A₁(U₂)/A₀(U₂) - A₁(U₀)/A₀(U₀)) = A₁(L₀)/A₀(L₀) - A₁(L₁)/A₀(L₁)`):
      have hU0_U2_div (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
          (hat : a e_t ≠ 0)
          (haL0 : eval (a ∘ lowerInitSub 0) A₀ ≠ 0) (haL1 : eval (a ∘ lowerInitSub 1) A₀ ≠ 0)
          (haU0 : eval (upperProf P a 0) A₀ ≠ 0) (haU2 : eval (upperProf P a 2) A₀ ≠ 0) :
          k * (eval (upperProf P a 2) A₁ / eval (upperProf P a 2) A₀ -
              eval (upperProf P a 0) A₁ / eval (upperProf P a 0) A₀) = eval (a ∘ lowerInitSub 0) A₁ / eval (a ∘ lowerInitSub 0) A₀ -
              eval (a ∘ lowerInitSub 1) A₁ / eval (a ∘ lowerInitSub 1) A₀ := by
        have hcr := cross_upperProf h a 0 2 haA
        rw [hB_decomp, hA_decomp] at hcr
        simp only [map_mul, map_add, eval_C, eval_X] at hcr
        have h0y0 : upperProf P a 0 (w3Sub 0) = lowerZ P id a 1 := by
          simpa [show upSlot 0 1 = w3Sub 0 by decide] using upperProf_upSlot P a (r := 0) (m := 1) (by decide)
        have h2y0 : upperProf P a 2 (w3Sub 0) = lowerZ P id a 0 := by
          simpa [show upSlot 2 0 = w3Sub 0 by decide] using upperProf_upSlot P a (r := 2) (m := 0) (by decide)
        rw [h0y0, h2y0] at hcr
        have hZ0 : lowerZ P id a 0 = -(k * a e_t * eval (a ∘ lowerInitSub 0) A₀) /
            (eval (a ∘ lowerInitSub 0) A₀ + a e_t * eval (a ∘ lowerInitSub 0) A₁) := by
          rw [lowerZ_id_eq hMA, hB_decomp, hA_decomp]; simp only [map_mul, map_add, eval_C, eval_X]
          have h0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e_t := by
            change a (lowerInitSub 0 (w3Sub 0)) = _; rw [← he_t_L0]
          rw [h0]
        have hZ1 : lowerZ P id a 1 = -(k * a e_t * eval (a ∘ lowerInitSub 1) A₀) /
            (eval (a ∘ lowerInitSub 1) A₀ + a e_t * eval (a ∘ lowerInitSub 1) A₁) := by
          rw [lowerZ_id_eq hMA, hB_decomp, hA_decomp]; simp only [map_mul, map_add, eval_C, eval_X]
          have h1 : (a ∘ lowerInitSub 1) (w3Sub 0) = a e_t := by
            change a (lowerInitSub 1 (w3Sub 0)) = _; rw [← he_t_L1]
          rw [h1]
        have hd0 : eval (a ∘ lowerInitSub 0) A₀ + a e_t * eval (a ∘ lowerInitSub 0) A₁ ≠ 0 := by
          have h0 := haA 0; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_decomp] at h0
          simp only [map_add, map_mul, eval_X] at h0
          have he0 : (a ∘ lowerInitSub 0) (w3Sub 0) = a e_t := by
            change a (lowerInitSub 0 (w3Sub 0)) = _; rw [← he_t_L0]
          rwa [he0] at h0
        have hd1 : eval (a ∘ lowerInitSub 1) A₀ + a e_t * eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
          have h1 := haA 1; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_decomp] at h1
          simp only [map_add, map_mul, eval_X] at h1
          have he1 : (a ∘ lowerInitSub 1) (w3Sub 0) = a e_t := by
            change a (lowerInitSub 1 (w3Sub 0)) = _; rw [← he_t_L1]
          rwa [he1] at h1
        rw [hZ0, hZ1] at hcr
        field_simp [hd0, hd1] at hcr
        have hfac : a e_t * eval (a ∘ lowerInitSub 0) A₀ * eval (a ∘ lowerInitSub 1) A₀ *
            eval (upperProf P a 0) A₀ * eval (upperProf P a 2) A₀ * (k * (eval (upperProf P a 2) A₁ / eval (upperProf P a 2) A₀ -
                eval (upperProf P a 0) A₁ / eval (upperProf P a 0) A₀) -
              (eval (a ∘ lowerInitSub 0) A₁ / eval (a ∘ lowerInitSub 0) A₀ -
                eval (a ∘ lowerInitSub 1) A₁ / eval (a ∘ lowerInitSub 1) A₀)) = 0 := by
          field_simp [haL0, haL1, haU0, haU2]
          linear_combination hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hat haL0) haL1) haU0) haU2))
      have hren_ne (m : Fin 5) {Q : MvPolynomial NonTop4 K} (hQ : Q ≠ 0) :
          rename (lowerInitSub m) Q ≠ 0 := fun h0 ↦
        hQ (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
      let e_s : InitialVertex 4 := edgeY5 0 2 (by decide)
      let e34 : InitialVertex 4 := ⟨![false, false, false, true, true], by decide⟩
      let a034 : InitialVertex 4 := edgeY5 1 2 (by decide)
      have hU2_ind_s (a : InitialData 4 K) (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e_s s) 2) Q = eval (upperProf P a 2) Q := by
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 2 true u.1) < 4
        · rw [upperProf_of_lt P _ 2 u hw, upperProf_of_lt P _ 2 u hw]
          have hne : (⟨Fin.insertNth 2 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
            simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1
            have hf : decide ((2 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 2) = false := by simp
            rw [hf] at h1; exact Bool.noConfusion h1
          exact Function.update_of_ne hne s a
        · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 2 u hw
          set m := missCoord (Fin.insertNth 2 true u.1)
          have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
            rw [← show upSlot 2 0 = w3Sub 0 by decide, ← hm0', ← heq_u]; exact hu)
          rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hm0 hne_m)
      have hU0_ind_s (a : InitialData 4 K) (Q : MvPolynomial NonTop4 K)
          (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e_s s) 0) Q = eval (upperProf P a 0) Q := by
        refine eval_congr_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth 0 true u.1) < 4
        · rw [upperProf_of_lt P _ 0 u hw, upperProf_of_lt P _ 0 u hw]
          have hne : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ e_s := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
            simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1
            have hf : decide ((0 : Fin 5) ≠ 0 ∧ (0 : Fin 5) ≠ 2) = false := by simp
            rw [hf] at h1; exact Bool.noConfusion h1
          exact Function.update_of_ne hne s a
        · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 0 u hw
          set m := missCoord (Fin.insertNth 0 true u.1)
          have hm2 : m ≠ 2 := fun hm2' ↦ hQy1 (by
            rw [← show upSlot 0 2 = w3Sub 1 by decide, ← hm2', ← heq_u]; exact hu)
          rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          exact lowerZ_update_of_not_mem hMA id a m e_s s (edgeY5_not_in_lower (by decide) hne_m hm2)
      have hU012_ind_e34 (r : Fin 5) (hr : r = 0 ∨ r = 1 ∨ r = 2) (a : InitialData 4 K) (Q : MvPolynomial NonTop4 K)
          (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (u : K) :
          eval (upperProf P (update a e34 u) r) Q = eval (upperProf P a r) Q := by
        refine eval_congr_vars fun v hv ↦ ?_
        by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
        · rw [upperProf_of_lt P _ r v hw, upperProf_of_lt P _ r v hw]
          have hne : (⟨Fin.insertNth r true v.1, hw⟩ : InitialVertex 4) ≠ e34 := fun heq ↦ by
            have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
            simp only [Fin.insertNth_apply_same, e34] at h1
            rcases hr with rfl | rfl | rfl <;> exact Bool.noConfusion h1
          exact Function.update_of_ne hne u a
        · obtain ⟨heq_v, hne_m⟩ := eq_upSlot_of_not_lt r v hw
          set m := missCoord (Fin.insertNth r true v.1)
          have hm34 : m = 3 ∨ m = 4 := by
            rcases hr with rfl | rfl | rfl
            · have hm1 : m ≠ 1 := fun h1 ↦ hQy0 (by rw [← show upSlot 0 1 = w3Sub 0 by decide, ← h1, ← heq_v]; exact hv)
              have hm2 : m ≠ 2 := fun h2 ↦ hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← h2, ← heq_v]; exact hv)
              rcases fin5_cases m with h | h | h | h | h
              · exact absurd h hne_m
              · exact absurd h hm1
              · exact absurd h hm2
              · exact Or.inl h
              · exact Or.inr h
            · have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← h0, ← heq_v]; exact hv)
              have hm2 : m ≠ 2 := fun h2 ↦ hQy1 (by rw [← show upSlot 1 2 = w3Sub 1 by decide, ← h2, ← heq_v]; exact hv)
              rcases fin5_cases m with h | h | h | h | h
              · exact absurd h hm0
              · exact absurd h hne_m
              · exact absurd h hm2
              · exact Or.inl h
              · exact Or.inr h
            · have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← h0, ← heq_v]; exact hv)
              have hm1 : m ≠ 1 := fun h1 ↦ hQy1 (by rw [← show upSlot 2 1 = w3Sub 1 by decide, ← h1, ← heq_v]; exact hv)
              rcases fin5_cases m with h | h | h | h | h
              · exact absurd h hm0
              · exact absurd h hm1
              · exact absurd h hne_m
              · exact Or.inl h
              · exact Or.inr h
          rw [heq_v, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
          refine lowerZ_update_of_not_mem hMA id a m e34 u fun w heq' ↦ ?_
          have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq'
          simp only [lowerInitSub] at h1
          rcases hm34 with hm3 | hm4
          · rw [hm3] at h1; exact Bool.noConfusion h1
          · rw [hm4] at h1; exact Bool.noConfusion h1
      by_cases hA001 : A₀01 = 0
      · -- Subcase 3: `A₀01 = 0`, so `A₀ = w₂₃ y₁ A₀11`, `A₁ = (k w₂₃ + y₁) A₁01 + w₂₃ y₁ A₁11`!
        have hA010 : A₀10 = 0 := by rw [hA010_eq, hA001, mul_zero]
        have hA0_eq : A₀ = X w23SubB * X (w3Sub 1) * A₀11 := by
          have h1 := hQ_decomp A₀ hA₀_deg
          change A₀ = A₀00 + X w23SubB * A₀10 + X (w3Sub 1) * A₀01 + X w23SubB * X (w3Sub 1) * A₀11 at h1
          rw [hA000, hA010, hA001] at h1; linear_combination h1
        have hA011_ne : A₀11 ≠ 0 := fun h0 ↦ hA₀_ne (by rw [hA0_eq, h0, mul_zero])
        have hA1_eq : A₁ = (C k * X w23SubB + X (w3Sub 1)) * A₁01 + X w23SubB * X (w3Sub 1) * A₁11 := by
          have h1 := hQ_decomp A₁ hA₁_deg
          change A₁ = A₁00 + X w23SubB * A₁10 + X (w3Sub 1) * A₁01 + X w23SubB * X (w3Sub 1) * A₁11 at h1
          rw [hA100, hA110_eq] at h1; linear_combination h1
        have hA101_ne : A₁01 ≠ 0 := by
          intro h0
          apply not_X_dvd_of_allDeg h w23SubB (Q₁ := X (w3Sub 1) * (A₀11 + X (w3Sub 0) * A₁11))
            (Q₂ := C k * X (w3Sub 0) * X (w3Sub 1) * A₀11)
          · rw [hA_decomp, hA0_eq, hA1_eq, h0]; ring
          · rw [hB_decomp, hA0_eq]; ring
        have hA011_deg : ∀ v, A₀11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₀_deg v))
        have hA101_deg : ∀ v, A₁01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₁_deg v))
        have hA111_deg : ∀ v, A₁11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₁_deg v))
        -- Show `A₁01 = C c * A₀11` first, then `G(U₂) = G(U₃) = G(U₄)` forces `A₁11 = C c' * A₀11`,
        -- giving `wronskianSub P (w3Sub 2) = 0`!
        suffices hF_const : ∃ c : K, A₁01 = C c * A₀11 by
          obtain ⟨c, hc⟩ := hF_const
          -- From `hU1_Ur` (`r = 2, 3, 4`): `A₁(U_r)/A₀(U_r) = -c * d₁ + G(U_r)` and `A₁(U₁)/A₀(U₁) = -c * d₂ + G(U₁)`,
          -- hence `G(U₂) = G(U₃) = G(U₄)`!
          have hGr_eval (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
              (haL1 : eval (a ∘ lowerInitSub 1) A₀ ≠ 0) (hat : a e_t ≠ 0)
              (r : Fin 5) (hr : r = 2 ∨ r = 3 ∨ r = 4) (ha011 : eval (upperProf P a r) A₀11 ≠ 0) :
              eval (upperProf P a r) A₁ / eval (upperProf P a r) A₀ = -c * (eval (a ∘ lowerInitSub 1) A₁ / eval (a ∘ lowerInitSub 1) A₀) +
                  eval (upperProf P a r) A₁11 / eval (upperProf P a r) A₀11 := by
            have hrw : upperProf P a r w23SubB = a e_t := by
              have hw : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl | rfl <;> decide
              have heq : (⟨Fin.insertNth r true w23SubB.1, hw⟩ : InitialVertex 4) = e_t := by
                rcases hr with rfl | rfl | rfl <;> exact Subtype.ext (by dsimp only [e_t]; decide)
              rw [upperProf_of_lt P a r w23SubB hw, heq]
            have hry : upperProf P a r (w3Sub 1) = lowerZ P id a 1 := by
              have hr1 : (1 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
              simpa [upSlot_one_eq_w3Sub_1 r hr] using upperProf_upSlot P a hr1
            have hZ1 : lowerZ P id a 1 = -(k * a e_t * eval (a ∘ lowerInitSub 1) A₀) /
                (eval (a ∘ lowerInitSub 1) A₀ + a e_t * eval (a ∘ lowerInitSub 1) A₁) := by
              rw [lowerZ_id_eq hMA, hB_decomp, hA_decomp]; simp only [map_mul, map_add, eval_C, eval_X]
              have h1 : (a ∘ lowerInitSub 1) (w3Sub 0) = a e_t := by
                change a (lowerInitSub 1 (w3Sub 0)) = _; rw [← he_t_L1]
              rw [h1]
            have hd1 : eval (a ∘ lowerInitSub 1) A₀ + a e_t * eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
              have h1 := haA 1; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_decomp] at h1
              simp only [map_add, map_mul, eval_X] at h1
              have he1 : (a ∘ lowerInitSub 1) (w3Sub 0) = a e_t := by
                change a (lowerInitSub 1 (w3Sub 0)) = _; rw [← he_t_L1]
              rwa [he1] at h1
            conv_lhs => rw [hA0_eq, hA1_eq, hc]
            simp only [map_add, map_mul, eval_C, eval_X]
            rw [hrw, hry, hZ1]; field_simp [hat, haL1, ha011, hk, hd1]; ring
          -- Prove `clearedUpperEval P 2 A₁11 * clearedUpperEval P 3 A₀11 = clearedUpperEval P 3 A₁11 * clearedUpperEval P 2 A₀11`:
          have hG23_all : ∀ a : InitialData 4 K, (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
              eval (upperProf P a 2) A₁11 * eval (upperProf P a 3) A₀11 = eval (upperProf P a 3) A₁11 * eval (upperProf P a 2) A₀11 := by
            have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
              rw [lowerA4_eq_rename_topASub hMA]; exact hren_ne m (topASub_ne_zero_of_allDeg h)
            have hpol : clearedUpperEval P 2 A₁11 * clearedUpperEval P 3 A₀11 -
                clearedUpperEval P 3 A₁11 * clearedUpperEval P 2 A₀11 = 0 := by
              let Gopen_G : MvPolynomial (InitialVertex 4) K := lowerB4 (polyFn P) 0 * rename (lowerInitSub 1) A₀ * X e_t *
                  clearedUpperEval P 1 A₀ * clearedUpperEval P 2 A₀ * clearedUpperEval P 3 A₀ * ∏ m : Fin 5, lowerA4 (polyFn P) m
              have hB0ne : lowerB4 (polyFn P) 0 ≠ 0 := by
                rw [lowerB4_eq_rename_topBSub hMA]; exact hren_ne 0 (by rw [hB_decomp]; exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hk) (X_ne_zero _)) hA₀_ne)
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Gopen_G)
                (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hB0ne
                  (hren_ne 1 hA₀_ne)) (MvPolynomial.X_ne_zero _))
                  (clearedUpperEval_ne_zero h 1 hA₀_deg hA₀_ne))
                  (clearedUpperEval_ne_zero h 2 hA₀_deg hA₀_ne))
                  (clearedUpperEval_ne_zero h 3 hA₀_deg hA₀_ne))
                  (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a haG ↦ ?_
              simp only [Gopen_G, map_mul, map_prod, eval_rename, eval_X] at haG
              have hB0a := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
              have hL1a := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
              have hata := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
              have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
                fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul haG)) m (Finset.mem_univ m)
              have hU1a : eval (upperProf P a 1) A₀ ≠ 0 := by
                have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
                rw [eval_clearedUpperEval 1 hA₀_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
              have hU2a : eval (upperProf P a 2) A₀ ≠ 0 := by
                have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
                rw [eval_clearedUpperEval 2 hA₀_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
              have hU3a : eval (upperProf P a 3) A₀ ≠ 0 := by
                have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
                rw [eval_clearedUpperEval 3 hA₀_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
              have h011_2 : eval (upperProf P a 2) A₀11 ≠ 0 := by
                rw [hA0_eq, map_mul, map_mul] at hU2a; exact right_ne_zero_of_mul hU2a
              have h011_3 : eval (upperProf P a 3) A₀11 ≠ 0 := by
                rw [hA0_eq, map_mul, map_mul] at hU3a; exact right_ne_zero_of_mul hU3a
              have h12 := hU1_Ur a hB0a haA 2 (Or.inl rfl)
              have h13 := hU1_Ur a hB0a haA 3 (Or.inr (Or.inl rfl))
              have heq_div : eval (upperProf P a 2) A₁ / eval (upperProf P a 2) A₀ =
                  eval (upperProf P a 3) A₁ / eval (upperProf P a 3) A₀ := by
                field_simp [hU2a, hU3a]
                have hfac : eval (upperProf P a 1) A₀ * (eval (upperProf P a 2) A₁ * eval (upperProf P a 3) A₀ -
                      eval (upperProf P a 3) A₁ * eval (upperProf P a 2) A₀) = 0 := by
                  linear_combination -(eval (upperProf P a 3) A₀ * h12 - eval (upperProf P a 2) A₀ * h13)
                linear_combination (mul_eq_zero.mp hfac).resolve_left hU1a
              rw [hGr_eval a haA hL1a hata 2 (Or.inl rfl) h011_2, hGr_eval a haA hL1a hata 3 (Or.inr (Or.inl rfl)) h011_3] at heq_div
              have heqG : eval (upperProf P a 2) A₁11 / eval (upperProf P a 2) A₀11 =
                  eval (upperProf P a 3) A₁11 / eval (upperProf P a 3) A₀11 := by
                linear_combination heq_div
              field_simp [h011_2, h011_3] at heqG
              simp only [map_sub, map_mul,
                eval_clearedUpperEval 2 hA111_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 3 hA011_deg a (fun j _ ↦ haA j),
                eval_clearedUpperEval 3 hA111_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 2 hA011_deg a (fun j _ ↦ haA j)]
              linear_combination (∏ j ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) j)) *
                (∏ j ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) j)) * heqG
            intro a haA; have h1 := congrArg (MvPolynomial.eval a) hpol
            simp only [map_zero, map_sub, map_mul,
              eval_clearedUpperEval 2 hA111_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 3 hA011_deg a (fun j _ ↦ haA j),
              eval_clearedUpperEval 3 hA111_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 2 hA011_deg a (fun j _ ↦ haA j)] at h1
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show ((∏ j ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) j)) *
                (∏ j ∈ Finset.univ.erase (3 : Fin 5), eval a (lowerA4 (polyFn P) j))) *
              (eval (upperProf P a 2) A₁11 * eval (upperProf P a 3) A₀11 -
                eval (upperProf P a 3) A₁11 * eval (upperProf P a 2) A₀11) = 0 by
              linear_combination h1)).resolve_left (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j)))
          have hwt_lt : ∀ (r : Fin 5) (u : NonTop4), u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
              Cube.weight (Fin.insertNth r true u.1) < 4 := weight_insertNth_lt_four_of_ne_w3
          -- Lift `hG23_all` to `{2, 3, 4}`-cleared polynomials (independent of `L₀, L₁`) and kill via `U₂`-`s1Collapse4` sweep!
          have hG23_234 : ∀ a : InitialData 4 K,
              eval a (lowerA4 (polyFn P) 2) ≠ 0 → eval a (lowerA4 (polyFn P) 3) ≠ 0 → eval a (lowerA4 (polyFn P) 4) ≠ 0 →
              eval (upperProf P a 2) A₁11 * eval (upperProf P a 3) A₀11 = eval (upperProf P a 3) A₁11 * eval (upperProf P a 2) A₀11 := by
            let clU (r m2 m3 : Fin 5) (Q : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
              lowerA4 (polyFn P) m2 * lowerA4 (polyFn P) m3 * rename (upperInitSub r) (evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 3) Q)) +
              (-lowerB4 (polyFn P) m2) * lowerA4 (polyFn P) m3 * rename (upperInitSub r) (pderiv (w3Sub 2) (evalZeroVar (w3Sub 3) Q)) +
              lowerA4 (polyFn P) m2 * (-lowerB4 (polyFn P) m3) * rename (upperInitSub r) (evalZeroVar (w3Sub 2) (pderiv (w3Sub 3) Q)) +
              (-lowerB4 (polyFn P) m2) * (-lowerB4 (polyFn P) m3) * rename (upperInitSub r) (pderiv (w3Sub 2) (pderiv (w3Sub 3) Q))
            have hcl_eval (r m2 m3 : Fin 5) (hm2 : m2 ≠ r) (hm3 : m3 ≠ r)
                (hup2 : upSlot r m2 = w3Sub 2) (hup3 : upSlot r m3 = w3Sub 3)
                (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
                (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
                (a : InitialData 4 K) (ha2 : eval a (lowerA4 (polyFn P) m2) ≠ 0) (ha3 : eval a (lowerA4 (polyFn P) m3) ≠ 0) :
                eval a (clU r m2 m3 Q) = eval a (lowerA4 (polyFn P) m2) * eval a (lowerA4 (polyFn P) m3) * eval (upperProf P a r) Q := by
              have hdec : Q = evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 3) Q) + X (w3Sub 2) * pderiv (w3Sub 2) (evalZeroVar (w3Sub 3) Q) +
                  X (w3Sub 3) * evalZeroVar (w3Sub 2) (pderiv (w3Sub 3) Q) +
                  X (w3Sub 2) * X (w3Sub 3) * pderiv (w3Sub 2) (pderiv (w3Sub 3) Q) := by
                have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 3))
                have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 2) Q).trans (hQd (w3Sub 2)))
                have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 2) Q).trans (hQd (w3Sub 2)))
                linear_combination h1 + h2 + X (w3Sub 3) * h3
              have hdir (R : MvPolynomial NonTop4 K) (h0' : w3Sub 0 ∉ R.vars) (h1' : w3Sub 1 ∉ R.vars)
                  (h2' : w3Sub 2 ∉ R.vars) (h3' : w3Sub 3 ∉ R.vars) :
                  eval (upperProf P a r) R = eval (a ∘ upperInitSub r) R := by
                refine eval_congr_vars fun u hu ↦ ?_
                have hwu : Cube.weight (Fin.insertNth r true u.1) < 4 :=
                  hwt_lt r u (fun h' ↦ h0' (h' ▸ hu)) (fun h' ↦ h1' (h' ▸ hu)) (fun h' ↦ h2' (h' ▸ hu)) (fun h' ↦ h3' (h' ▸ hu))
                rw [upperProf_of_lt P a r u hwu]; simp [upperInitSub, hwu]
              conv_rhs => rw [hdec]
              simp only [clU, map_add, map_mul, map_neg, eval_X, eval_rename]
              rw [hdir _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hQy0)) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hQy1)) (notMem_vars_evalZeroVar _ _) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)),
                hdir _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hQy0)) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hQy1)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hQd (w3Sub 2)))) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)),
                hdir _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0)) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy1)) (notMem_vars_evalZeroVar _ _) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 3)))),
                hdir _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy0)) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hQy1)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hQd (w3Sub 2)))) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 3)))),
                ← hup2, ← hup3, upperProf_upSlot P a hm2, upperProf_upSlot P a hm3, lowerZ, lowerZ, Function.comp_id]
              field_simp [ha2, ha3]
            have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
              rw [lowerA4_eq_rename_topASub hMA]; exact hren_ne m (topASub_ne_zero_of_allDeg h)
            have hpol : clU 2 3 4 A₁11 * clU 3 2 4 A₀11 - clU 3 2 4 A₁11 * clU 2 3 4 A₀11 = 0 := by
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := ∏ m : Fin 5, lowerA4 (polyFn P) m)
                (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m) fun a ha ↦ ?_
              rw [map_prod] at ha
              have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp ha) m (Finset.mem_univ m)
              rw [map_sub, map_mul, map_mul,
                hcl_eval 2 3 4 (by decide) (by decide) (by decide) (by decide) A₁11 hA111_deg hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 a (haA 3) (haA 4),
                hcl_eval 3 2 4 (by decide) (by decide) (by decide) (by decide) A₀11 hA011_deg hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 a (haA 2) (haA 4),
                hcl_eval 3 2 4 (by decide) (by decide) (by decide) (by decide) A₁11 hA111_deg hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 a (haA 2) (haA 4),
                hcl_eval 2 3 4 (by decide) (by decide) (by decide) (by decide) A₀11 hA011_deg hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 a (haA 3) (haA 4)]
              linear_combination eval a (lowerA4 (polyFn P) 2) * eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) ^ 2 * hG23_all a haA
            intro a ha2 ha3 ha4
            have h1 := congrArg (MvPolynomial.eval a) hpol
            rw [map_zero, map_sub, map_mul, map_mul,
              hcl_eval 2 3 4 (by decide) (by decide) (by decide) (by decide) A₁11 hA111_deg hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 a ha3 ha4,
              hcl_eval 3 2 4 (by decide) (by decide) (by decide) (by decide) A₀11 hA011_deg hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 a ha2 ha4,
              hcl_eval 3 2 4 (by decide) (by decide) (by decide) (by decide) A₁11 hA111_deg hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 a ha2 ha4,
              hcl_eval 2 3 4 (by decide) (by decide) (by decide) (by decide) A₀11 hA011_deg hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 a ha3 ha4] at h1
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show (eval a (lowerA4 (polyFn P) 2) * eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) ^ 2) *
              (eval (upperProf P a 2) A₁11 * eval (upperProf P a 3) A₀11 - eval (upperProf P a 3) A₁11 * eval (upperProf P a 2) A₀11) = 0 by
              linear_combination h1)).resolve_left (mul_ne_zero (mul_ne_zero ha2 ha3) (pow_ne_zero 2 ha4)))
          -- Collapse `U₂` onto `s1Collapse4` (via 3 vertices `U₂.u₂, U₂.u₃ ↦ U₂.u₁` and `U₂.w₁₃ ↦ U₂.w₁₂`) and sweep `U₃`, then `U₂`!
          have hemb3_inj : Injective emb3Sub3 := by decide
          have hphi_L2 : phiSub3 ∘ lowerInitSub 2 = lowerInitSub 2 := by funext u; revert u; decide
          have hphi_L3 : phiSub3 ∘ lowerInitSub 3 = emb3Sub3 ∘ gwSub3 := by funext u; revert u; decide
          have hphi_L4 : phiSub3 ∘ lowerInitSub 4 = lowerInitSub 4 ∘ gwSub3 := by funext u; revert u; decide
          have hA011_s1 : rename s1Collapse4 A₀11 = 0 := by
            have h1 := hBs1; rw [hB_decomp, hA0_eq] at h1; simp only [map_mul, rename_C, rename_X] at h1
            have h2 := (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (C_ne_zero.mpr hk) (MvPolynomial.X_ne_zero _))
            exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _))
          have hgw_A_ne : rename gwSub3 (topASub P) ≠ 0 := by
            intro h0
            have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
            have hne_g : ∀ u : NonTop4, u ≠ w3Sub 0 → gwSub3 u ≠ w3Sub 0 := by decide
            have hcomm : evalZeroVar (w3Sub 0) (rename gwSub3 (topASub P)) = rename gwSub3 A₀ := by
              refine MvPolynomial.funext fun g ↦ ?_; rw [eval_evalZeroVar, eval_rename, eval_rename]; dsimp only [A₀]; rw [eval_evalZeroVar]
              refine eval_congr_vars fun u _ ↦ ?_; dsimp only [Function.comp_apply]; by_cases hu : u = w3Sub 0
              · subst hu; simp [gwSub3, show w3Sub 0 ≠ w23SubB by decide]
              · rw [update_of_ne hu, update_of_ne (hne_g u hu)]; rfl
            rw [hcomm, map_zero, hA0_eq, map_mul, map_mul, rename_X, rename_X] at h1
            have hfix : rename gwSub3 A₀11 = A₀11 := by
              refine MvPolynomial.funext fun g ↦ ?_; rw [eval_rename]; refine eval_congr_vars fun u hu ↦ ?_
              dsimp only [Function.comp_apply, gwSub3]; rw [ite_eq_right (fun h' : u = w23SubB ↦ by subst h'; exact hnvA0.2.2.2.2.2 hu)]
            rw [hfix] at h1
            exact hA011_ne ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)))
          have hphi_A234 : ∀ m : Fin 5, m = 2 ∨ m = 3 ∨ m = 4 → rename phiSub3 (lowerA4 (polyFn P) m) ≠ 0 := by
            intro m hm; rw [lowerA4_eq_rename_topASub hMA, rename_rename]
            rcases hm with rfl | rfl | rfl
            · rw [hphi_L2]; exact hren_ne 2 (topASub_ne_zero_of_allDeg h)
            · rw [hphi_L3, ← rename_rename]; exact fun h0 ↦ hgw_A_ne (MvPolynomial.rename_injective emb3Sub3 hemb3_inj (by rwa [map_zero]))
            · rw [hphi_L4, ← rename_rename]; exact hren_ne 4 hgw_A_ne
          have hgw_W_ne (v : NonTop4) (hv : v = w3Sub 2 ∨ v = w3Sub 3) : rename gwSub3 (wronskianSub P v) ≠ 0 := by
            have hW_eq : wronskianSub P v =
                C k * X (w3Sub 0) * X (w3Sub 0) * X w23SubB * X w23SubB * X (w3Sub 1) * X (w3Sub 1) * pairWronskian A₁11 A₀11 v := by
              have hA_pd : pderiv v (topASub P) =
                  (X w23SubB * X (w3Sub 1) + X (w3Sub 0) * (C k * X w23SubB + X (w3Sub 1)) * C c) * pderiv v A₀11 +
                  X (w3Sub 0) * X w23SubB * X (w3Sub 1) * pderiv v A₁11 := by
                rw [hA_decomp, hA0_eq, hA1_eq, hc]
                simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X_of_ne (by rcases hv with rfl | rfl <;> decide : w3Sub 0 ≠ v),
                  pderiv_X_of_ne (by rcases hv with rfl | rfl <;> decide : w23SubB ≠ v),
                  pderiv_X_of_ne (by rcases hv with rfl | rfl <;> decide : w3Sub 1 ≠ v), smul_eq_mul]; ring
              have hB_pd : pderiv v (topBSub P) = C k * X (w3Sub 0) * X w23SubB * X (w3Sub 1) * pderiv v A₀11 := by
                rw [hB_decomp, hA0_eq]
                simp only [Derivation.leibniz, pderiv_C, pderiv_X_of_ne (by rcases hv with rfl | rfl <;> decide : w3Sub 0 ≠ v),
                  pderiv_X_of_ne (by rcases hv with rfl | rfl <;> decide : w23SubB ≠ v),
                  pderiv_X_of_ne (by rcases hv with rfl | rfl <;> decide : w3Sub 1 ≠ v), smul_eq_mul]; ring
              have hpw_eq : pderiv v A₁11 * A₀11 - A₁11 * pderiv v A₀11 = pairWronskian A₁11 A₀11 v := rfl
              rw [wronskianSub, hA_pd, hB_pd, hA_decomp, hB_decomp, hA0_eq, hA1_eq, hc, ← hpw_eq]; ring
            have hpw_ne : pairWronskian A₁11 A₀11 v ≠ 0 := fun h0 ↦
              wronskianSub_ne_zero h.irreducible h.fullSupport hMA v (by rw [hW_eq, h0, mul_zero])
            have hpw_fix : rename gwSub3 (pairWronskian A₁11 A₀11 v) = pairWronskian A₁11 A₀11 v := by
              refine MvPolynomial.funext fun g ↦ ?_; rw [eval_rename]; refine eval_congr_vars fun u hu ↦ ?_
              have hnot : w23SubB ∉ (pairWronskian A₁11 A₀11 v).vars := by
                dsimp only [pairWronskian]
                exact notMem_vars_sub_of_notMem
                  (notMem_vars_mul_of_notMem (notMem_vars_pd_of_notMem _ _ _ hnvA1.2.2.2.2.2) hnvA0.2.2.2.2.2)
                  (notMem_vars_mul_of_notMem hnvA1.2.2.2.2.2 (notMem_vars_pd_of_notMem _ _ _ hnvA0.2.2.2.2.2))
              dsimp only [Function.comp_apply, gwSub3]; rw [ite_eq_right (fun h' : u = w23SubB ↦ by subst h'; exact hnot hu)]
            rw [hW_eq]; simp only [map_mul, rename_C, rename_X, hpw_fix]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (C_ne_zero.mpr hk) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
              (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
              (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) hpw_ne
          have hcoll_eq (a : InitialData 4 K) (r : Fin 5) : collapseUpperProf P phiSub3 a r = upperProf P (a ∘ phiSub3) r := by
            funext v; unfold upperProf collapseUpperProf; split_ifs <;> rfl
          -- Sweep #1 (`U₃`, `k = ![4, 2]`, `v = ![L₄.y₃, L₂.y₂]`): proves `cl3_phi ≠ 0`!
          let cl3_phi : MvPolynomial (InitialVertex 4) K :=
            rename phiSub3 (lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 4 * rename (upperInitSub 3) (evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 3) A₀11)) +
              (-lowerB4 (polyFn P) 2) * lowerA4 (polyFn P) 4 * rename (upperInitSub 3) (pderiv (w3Sub 2) (evalZeroVar (w3Sub 3) A₀11)) +
              lowerA4 (polyFn P) 2 * (-lowerB4 (polyFn P) 4) * rename (upperInitSub 3) (evalZeroVar (w3Sub 2) (pderiv (w3Sub 3) A₀11)) +
              (-lowerB4 (polyFn P) 2) * (-lowerB4 (polyFn P) 4) * rename (upperInitSub 3) (pderiv (w3Sub 2) (pderiv (w3Sub 3) A₀11)))
          have hcl3_eval (a : InitialData 4 K) (ha2 : eval (a ∘ phiSub3) (lowerA4 (polyFn P) 2) ≠ 0) (ha4 : eval (a ∘ phiSub3) (lowerA4 (polyFn P) 4) ≠ 0) :
              eval a cl3_phi = eval (a ∘ phiSub3) (lowerA4 (polyFn P) 2) * eval (a ∘ phiSub3) (lowerA4 (polyFn P) 4) * eval (collapseUpperProf P phiSub3 a 3) A₀11 := by
            have hdec : A₀11 = evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 3) A₀11) +
                X (w3Sub 2) * pderiv (w3Sub 2) (evalZeroVar (w3Sub 3) A₀11) + X (w3Sub 3) * evalZeroVar (w3Sub 2) (pderiv (w3Sub 3) A₀11) +
                X (w3Sub 2) * X (w3Sub 3) * pderiv (w3Sub 2) (pderiv (w3Sub 3) A₀11) := by
              have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA011_deg (w3Sub 3))
              have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 2) A₀11).trans (hA011_deg (w3Sub 2)))
              have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 2) A₀11).trans (hA011_deg (w3Sub 2)))
              linear_combination h1 + h2 + X (w3Sub 3) * h3
            have hdir (R : MvPolynomial NonTop4 K) (h0' : w3Sub 0 ∉ R.vars) (h1' : w3Sub 1 ∉ R.vars)
                (h2' : w3Sub 2 ∉ R.vars) (h3' : w3Sub 3 ∉ R.vars) :
                eval (upperProf P (a ∘ phiSub3) 3) R = eval ((a ∘ phiSub3) ∘ upperInitSub 3) R := by
              refine eval_congr_vars fun u hu ↦ ?_
              have hwu : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4 :=
                hwt_lt 3 u (fun h' ↦ h0' (h' ▸ hu)) (fun h' ↦ h1' (h' ▸ hu)) (fun h' ↦ h2' (h' ▸ hu)) (fun h' ↦ h3' (h' ▸ hu))
              rw [upperProf_of_lt P (a ∘ phiSub3) 3 u hwu]; simp [upperInitSub, hwu]
            dsimp only [cl3_phi]; rw [eval_rename, hcoll_eq]
            conv_rhs => rw [hdec]
            simp only [map_add, map_mul, map_neg, eval_X, eval_rename]
            rw [hdir _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hnvA0.2.2.2.1)) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hnvA0.2.2.2.2.1)) (notMem_vars_evalZeroVar _ _) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)),
              hdir _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hnvA0.2.2.2.1)) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hnvA0.2.2.2.2.1)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA011_deg (w3Sub 2)))) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar _ _)),
              hdir _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hnvA0.2.2.2.1)) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hnvA0.2.2.2.2.1)) (notMem_vars_evalZeroVar _ _) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA011_deg (w3Sub 3)))),
              hdir _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hnvA0.2.2.2.1)) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hnvA0.2.2.2.2.1)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA011_deg (w3Sub 2)))) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA011_deg (w3Sub 3)))),
              show w3Sub 2 = upSlot 3 2 by decide, show w3Sub 3 = upSlot 3 4 by decide,
              upperProf_upSlot P (a ∘ phiSub3) (by decide : (2 : Fin 5) ≠ 3), upperProf_upSlot P (a ∘ phiSub3) (by decide : (4 : Fin 5) ≠ 3), lowerZ, lowerZ, Function.comp_id]
            field_simp [ha2, ha4]; ring
          have hcl3_ne : cl3_phi ≠ 0 := by
            intro h0; apply hA011_ne
            have hren_id : rename id A₀11 = 0 := by
              refine rename_eq_zero_of_sweepN_collapse hMA phiSub3 3 ![4, 2] (by decide) (by decide)
                ![lowerInitSub 4 (w3Sub 3), lowerInitSub 2 (w3Sub 2)]
                (fun j u hw ↦ by fin_cases j <;> revert u hw <;> decide)
                (fun i j hij u ↦ by (fin_cases i <;> fin_cases j <;> simp at hij); revert u; decide)
                id
                (fun u u' hw hw' heq ↦ by revert u u' hw hw' heq; decide)
                (fun u _ ↦ rfl)
                (1 : MvPolynomial (InitialVertex 4) K) (fun _ ↦ 0) (fun _ ↦ 1)
                (mul_ne_zero (mul_ne_zero one_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
                  fin_cases j
                  · exact hphi_A234 4 (Or.inr (Or.inr rfl))
                  · exact hphi_A234 2 (Or.inl rfl)))
                  (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
                    fin_cases j
                    · change lowerNC P phiSub3 4 (lowerInitSub 4 (w3Sub 3)) 0 1 ≠ 0
                      rw [lowerNC_eq hMA phiSub3 4 (lowerInitSub 4 (w3Sub 3)) (w3Sub 3) (fun u ↦ by revert u; decide) 0 1,
                        sub_zero, map_one, one_mul, hphi_L4, ← rename_rename]
                      exact hren_ne 4 (hgw_W_ne (w3Sub 3) (Or.inr rfl))
                    · change lowerNC P phiSub3 2 (lowerInitSub 2 (w3Sub 2)) 0 1 ≠ 0
                      rw [lowerNC_eq hMA phiSub3 2 (lowerInitSub 2 (w3Sub 2)) (w3Sub 2) (fun u ↦ by revert u; decide) 0 1,
                        sub_zero, map_one, one_mul, hphi_L2]
                      exact hren_ne 2 (wronskianSub_ne_zero h.irreducible h.fullSupport hMA (w3Sub 2))))
                A₀11
                (fun m hm hne g z ↦ by
                  fin_cases m
                  · change eval (update g (upSlot 3 0) z) A₀11 = _; rw [show upSlot 3 0 = w3Sub 0 by decide]; exact eval_update_of_notMem hnvA0.2.2.2.1 g z
                  · change eval (update g (upSlot 3 1) z) A₀11 = _; rw [show upSlot 3 1 = w3Sub 1 by decide]; exact eval_update_of_notMem hnvA0.2.2.2.2.1 g z
                  · exact absurd rfl (hne 1)
                  · exact absurd rfl hm
                  · exact absurd rfl (hne 0))
                (fun a _ ha24 ↦ by
                  have h2 := ha24 1; have h4 := ha24 0; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h2 h4
                  have hev := congrArg (MvPolynomial.eval a) h0; rw [map_zero, hcl3_eval a h2 h4] at hev
                  exact (mul_eq_zero.mp hev).resolve_left (mul_ne_zero h2 h4))
            simpa using hren_id
          -- Sweep #2 (`U₂`, `k = ![3, 4]`, `v = ![L₃.y₂, L₄.y₂]`): proves `rename cu2Sub3 A₁11 = 0`, contradicting `hAs1`!
          have hA111_c : rename cu2Sub3 A₁11 = 0 := by
            refine rename_eq_zero_of_sweepN_collapse hMA phiSub3 2 ![3, 4] (by decide) (by decide)
              ![lowerInitSub 3 (w3Sub 2), lowerInitSub 4 (w3Sub 2)]
              (fun j u hw ↦ by fin_cases j <;> revert u hw <;> decide)
              (fun i j hij u ↦ by (fin_cases i <;> fin_cases j <;> simp at hij); revert u; decide)
              cu2Sub3
              (fun u u' hw hw' heq ↦ by revert u u' hw hw' heq; decide)
              (fun u hnw ↦ by revert u hnw; decide)
              (cl3_phi * rename phiSub3 (lowerA4 (polyFn P) 2)) (fun _ ↦ 0) (fun _ ↦ 1)
              (mul_ne_zero (mul_ne_zero (mul_ne_zero hcl3_ne (hphi_A234 2 (Or.inl rfl)))
                (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
                  fin_cases j
                  · exact hphi_A234 3 (Or.inr (Or.inl rfl))
                  · exact hphi_A234 4 (Or.inr (Or.inr rfl))))
                (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
                  fin_cases j
                  · change lowerNC P phiSub3 3 (lowerInitSub 3 (w3Sub 2)) 0 1 ≠ 0
                    rw [lowerNC_eq hMA phiSub3 3 (lowerInitSub 3 (w3Sub 2)) (w3Sub 2) (fun u ↦ by revert u; decide) 0 1,
                      sub_zero, map_one, one_mul, hphi_L3, ← rename_rename]
                    exact fun h0 ↦ hgw_W_ne (w3Sub 2) (Or.inl rfl) (MvPolynomial.rename_injective emb3Sub3 hemb3_inj (by rwa [map_zero]))
                  · change lowerNC P phiSub3 4 (lowerInitSub 4 (w3Sub 2)) 0 1 ≠ 0
                    rw [lowerNC_eq hMA phiSub3 4 (lowerInitSub 4 (w3Sub 2)) (w3Sub 2) (fun u ↦ by revert u; decide) 0 1,
                      sub_zero, map_one, one_mul, hphi_L4, ← rename_rename]
                    exact hren_ne 4 (hgw_W_ne (w3Sub 2) (Or.inl rfl))))
              A₁11
              (fun m hm hne g z ↦ by
                fin_cases m
                · change eval (update g (upSlot 2 0) z) A₁11 = _; rw [show upSlot 2 0 = w3Sub 0 by decide]; exact eval_update_of_notMem hnvA1.2.2.2.1 g z
                · change eval (update g (upSlot 2 1) z) A₁11 = _; rw [show upSlot 2 1 = w3Sub 1 by decide]; exact eval_update_of_notMem hnvA1.2.2.2.2.1 g z
                · exact absurd rfl hm
                · exact absurd rfl (hne 0)
                · exact absurd rfl (hne 1))
              (fun a haG ha34 ↦ by
                simp only [map_mul, eval_rename] at haG
                have hcl3a := left_ne_zero_of_mul haG
                have ha2 := right_ne_zero_of_mul haG
                have ha3 := ha34 0; have ha4 := ha34 1; dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at ha3 ha4
                rw [hcl3_eval a ha2 ha4] at hcl3a
                have hU3_ne : eval (upperProf P (a ∘ phiSub3) 3) A₀11 ≠ 0 := by
                  rw [← hcoll_eq]; exact right_ne_zero_of_mul hcl3a
                have hU2_0 : eval (upperProf P (a ∘ phiSub3) 2) A₀11 = 0 := by
                  have h1 := congrArg (MvPolynomial.eval (upperProf P (a ∘ phiSub3) 2)) hA011_s1
                  rw [eval_rename, map_zero] at h1; rw [← h1]
                  have hwu'_c : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
                      Cube.weight (Fin.insertNth (2 : Fin 5) true (s1Collapse4 u).1) < 4 := by decide
                  have hphi_s1 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4)
                      (hw' : Cube.weight (Fin.insertNth (2 : Fin 5) true (s1Collapse4 u).1) < 4),
                      u ≠ w23SubB → phiSub3 ⟨Fin.insertNth 2 true u.1, hw⟩ = phiSub3 ⟨Fin.insertNth 2 true (s1Collapse4 u).1, hw'⟩ := by decide
                  refine eval_congr_vars fun u hu ↦ ?_
                  have hnu0 : u ≠ w3Sub 0 := fun h' ↦ by subst h'; exact hnvA0.2.2.2.1 hu
                  have hnu1 : u ≠ w3Sub 1 := fun h' ↦ by subst h'; exact hnvA0.2.2.2.2.1 hu
                  have hnw23 : u ≠ w23SubB := fun h' ↦ by subst h'; exact hnvA0.2.2.2.2.2 hu
                  by_cases hu23 : u = w3Sub 2 ∨ u = w3Sub 3
                  · rcases hu23 with rfl | rfl
                    · dsimp only [Function.comp_apply]; rw [show s1Collapse4 (w3Sub 2) = w3Sub 2 by decide]
                    · dsimp only [Function.comp_apply]; rw [show s1Collapse4 (w3Sub 3) = w3Sub 3 by decide]
                  · push Not at hu23
                    have hwu : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4 := hwt_lt 2 u hnu0 hnu1 hu23.1 hu23.2
                    have hwu' : Cube.weight (Fin.insertNth (2 : Fin 5) true (s1Collapse4 u).1) < 4 := hwu'_c u hnu0 hnu1 hu23.1 hu23.2
                    dsimp only [Function.comp_apply]
                    rw [upperProf_of_lt P (a ∘ phiSub3) 2 u hwu, upperProf_of_lt P (a ∘ phiSub3) 2 (s1Collapse4 u) hwu']
                    exact congrArg a (hphi_s1 u hwu hwu' hnw23)
                have h23 := hG23_234 (a ∘ phiSub3) ha2 ha3 ha4
                rw [hU2_0, mul_zero] at h23
                rw [hcoll_eq]
                exact (mul_eq_zero.mp h23).resolve_right hU3_ne)
          apply hAs1
          have hA111_s1 : rename s1Collapse4 A₁11 = 0 := by
            have hfac : s1Collapse4 ∘ cu2Sub3 = s1Collapse4 := by funext u; revert u; decide
            rw [← hfac, ← rename_rename, hA111_c, map_zero]
          rw [hA_decomp, hA0_eq, hA1_eq, hc]
          simp only [map_add, map_mul, rename_C, rename_X, hA011_s1, hA111_s1]; ring
        -- Prove `∃ c, A₁01 = C c * A₀11`:
        -- Helper: `A₁/A₀` formulas on `U₁`, `U₂`, `U₀`, `L_m`:
        have hF_eval_U1 (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
            (haA0_2 : eval (a ∘ lowerInitSub 2) A₀ ≠ 0) (haA011_1 : eval (upperProf P a 1) A₀11 ≠ 0)
            (ha_s : a e_s ≠ 0) :
            eval (upperProf P a 1) A₁ / eval (upperProf P a 1) A₀ = -(eval (a ∘ lowerInitSub 2) A₁ / eval (a ∘ lowerInitSub 2) A₀) *
                (eval (upperProf P a 1) A₁01 / eval (upperProf P a 1) A₀11) +
              eval (upperProf P a 1) A₁11 / eval (upperProf P a 1) A₀11 := by
          have h1w : upperProf P a 1 w23SubB = a e_s := (upperProf_of_lt P a 1 w23SubB (by decide)).trans (congrArg a (by decide))
          have h1y : upperProf P a 1 (w3Sub 1) = lowerZ P id a 2 := by
            simpa [show upSlot 1 2 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 1) (m := 2) (by decide)
          have hZ2 : lowerZ P id a 2 = -(k * a e_s * eval (a ∘ lowerInitSub 2) A₀) /
              (eval (a ∘ lowerInitSub 2) A₀ + a e_s * eval (a ∘ lowerInitSub 2) A₁) := by
            rw [lowerZ_id_eq hMA, hB_decomp, hA_decomp]; simp only [map_mul, map_add, eval_C, eval_X]
            have hL2y0 : (a ∘ lowerInitSub 2) (w3Sub 0) = a e_s := by
              change a (lowerInitSub 2 (w3Sub 0)) = _; congr 1; decide
            rw [hL2y0]
          have hden2 : eval (a ∘ lowerInitSub 2) A₀ + a e_s * eval (a ∘ lowerInitSub 2) A₁ ≠ 0 := by
            have h2 := haA 2; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_decomp] at h2
            simp only [map_add, map_mul, eval_X] at h2
            have hL2y0 : (a ∘ lowerInitSub 2) (w3Sub 0) = a e_s := by
              change a (lowerInitSub 2 (w3Sub 0)) = _; congr 1; decide
            rwa [hL2y0] at h2
          conv_lhs => rw [hA0_eq, hA1_eq]
          simp only [map_add, map_mul, eval_C, eval_X]
          rw [h1w, h1y, hZ2]; field_simp [ha_s, haA0_2, haA011_1, hk, hden2]; ring
        have hF_eval_U2 (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
            (haA0_1 : eval (a ∘ lowerInitSub 1) A₀ ≠ 0) (haA011_2 : eval (upperProf P a 2) A₀11 ≠ 0)
            (ha_t : a e_t ≠ 0) :
            eval (upperProf P a 2) A₁ / eval (upperProf P a 2) A₀ = -(eval (a ∘ lowerInitSub 1) A₁ / eval (a ∘ lowerInitSub 1) A₀) *
                (eval (upperProf P a 2) A₁01 / eval (upperProf P a 2) A₀11) +
              eval (upperProf P a 2) A₁11 / eval (upperProf P a 2) A₀11 := by
          have h2w : upperProf P a 2 w23SubB = a e_t := (upperProf_of_lt P a 2 w23SubB (by decide)).trans (congrArg a (by decide))
          have h2y : upperProf P a 2 (w3Sub 1) = lowerZ P id a 1 := by
            simpa [show upSlot 2 1 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 2) (m := 1) (by decide)
          have hZ1 : lowerZ P id a 1 = -(k * a e_t * eval (a ∘ lowerInitSub 1) A₀) /
              (eval (a ∘ lowerInitSub 1) A₀ + a e_t * eval (a ∘ lowerInitSub 1) A₁) := by
            rw [lowerZ_id_eq hMA, hB_decomp, hA_decomp]; simp only [map_mul, map_add, eval_C, eval_X]
            have hL1y0 : (a ∘ lowerInitSub 1) (w3Sub 0) = a e_t := by
              change a (lowerInitSub 1 (w3Sub 0)) = _; rw [← he_t_L1]
            rw [hL1y0]
          have hden1 : eval (a ∘ lowerInitSub 1) A₀ + a e_t * eval (a ∘ lowerInitSub 1) A₁ ≠ 0 := by
            have h1 := haA 1; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_decomp] at h1
            simp only [map_add, map_mul, eval_X] at h1
            have hL1y0 : (a ∘ lowerInitSub 1) (w3Sub 0) = a e_t := by
              change a (lowerInitSub 1 (w3Sub 0)) = _; rw [← he_t_L1]
            rwa [hL1y0] at h1
          conv_lhs => rw [hA0_eq, hA1_eq]
          simp only [map_add, map_mul, eval_C, eval_X]
          rw [h2w, h2y, hZ1]; field_simp [ha_t, haA0_1, haA011_2, hk, hden1]; ring
        have hF_eval_U0 (a : InitialData 4 K) (haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0)
            (haA0_2 : eval (a ∘ lowerInitSub 2) A₀ ≠ 0) (haA011_0 : eval (upperProf P a 0) A₀11 ≠ 0)
            (ha_s : a e_s ≠ 0) (ha_034 : a a034 ≠ 0) :
            eval (upperProf P a 0) A₁ / eval (upperProf P a 0) A₀ =
              (-(1 / a e_s) - eval (a ∘ lowerInitSub 2) A₁ / eval (a ∘ lowerInitSub 2) A₀ + 1 / a a034) *
                (eval (upperProf P a 0) A₁01 / eval (upperProf P a 0) A₀11) +
              eval (upperProf P a 0) A₁11 / eval (upperProf P a 0) A₀11 := by
          have h0w : upperProf P a 0 w23SubB = a a034 := (upperProf_of_lt P a 0 w23SubB (by decide)).trans (congrArg a (by decide))
          have h0y : upperProf P a 0 (w3Sub 1) = lowerZ P id a 2 := by
            simpa [show upSlot 0 2 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 0) (m := 2) (by decide)
          have hZ2 : lowerZ P id a 2 = -(k * a e_s * eval (a ∘ lowerInitSub 2) A₀) /
              (eval (a ∘ lowerInitSub 2) A₀ + a e_s * eval (a ∘ lowerInitSub 2) A₁) := by
            rw [lowerZ_id_eq hMA, hB_decomp, hA_decomp]; simp only [map_mul, map_add, eval_C, eval_X]
            have hL2y0 : (a ∘ lowerInitSub 2) (w3Sub 0) = a e_s := by
              change a (lowerInitSub 2 (w3Sub 0)) = _; congr 1; decide
            rw [hL2y0]
          have hden2 : eval (a ∘ lowerInitSub 2) A₀ + a e_s * eval (a ∘ lowerInitSub 2) A₁ ≠ 0 := by
            have h2 := haA 2; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_decomp] at h2
            simp only [map_add, map_mul, eval_X] at h2
            have hL2y0 : (a ∘ lowerInitSub 2) (w3Sub 0) = a e_s := by
              change a (lowerInitSub 2 (w3Sub 0)) = _; congr 1; decide
            rwa [hL2y0] at h2
          conv_lhs => rw [hA0_eq, hA1_eq]
          simp only [map_add, map_mul, eval_C, eval_X]
          rw [h0w, h0y, hZ2]; field_simp [ha_s, ha_034, haA0_2, haA011_0, hk, hden2]; ring
        have hF_eval_L (a : InitialData 4 K) (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2)
            (ha011 : eval (a ∘ lowerInitSub m) A₀11 ≠ 0)
            (hw : a e34 ≠ 0) (hy : a (lowerInitSub m (w3Sub 1)) ≠ 0) :
            eval (a ∘ lowerInitSub m) A₁ / eval (a ∘ lowerInitSub m) A₀ = (k / a (lowerInitSub m (w3Sub 1)) + 1 / a e34) *
                (eval (a ∘ lowerInitSub m) A₁01 / eval (a ∘ lowerInitSub m) A₀11) +
              eval (a ∘ lowerInitSub m) A₁11 / eval (a ∘ lowerInitSub m) A₀11 := by
          have hew : (a ∘ lowerInitSub m) w23SubB = a e34 := by
            change a (lowerInitSub m w23SubB) = _; congr 1
            dsimp only [e34]; rcases hm with rfl | rfl | rfl <;> decide
          conv_lhs => rw [hA0_eq, hA1_eq]
          simp only [map_add, map_mul, eval_C, eval_X]
          rw [hew]; dsimp only [Function.comp_apply]
          field_simp [hw, hy, ha011]
        -- Step 3A: `1/s` pole of `U₀` vs `U₂` gives `F(U₀) = F(L₀)`!
        have hF_U0_L0 :
            ∀ a : InitialData 4 K, (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → a e_t ≠ 0 → a e_s ≠ 0 → a a034 ≠ 0 → a e34 ≠ 0 →
              eval (a ∘ lowerInitSub 0) A₀11 ≠ 0 → eval (a ∘ lowerInitSub 1) A₀11 ≠ 0 → eval (a ∘ lowerInitSub 2) A₀11 ≠ 0 →
              eval (upperProf P a 0) A₀11 ≠ 0 → eval (upperProf P a 2) A₀ ≠ 0 →
              eval (upperProf P a 0) A₁01 * eval (a ∘ lowerInitSub 0) A₀11 =
                eval (upperProf P a 0) A₀11 * eval (a ∘ lowerInitSub 0) A₁01 := by
          intro a haA hat has ha034 ha34 hL0_11 hL1_11 hL2_11 hU0_11 hU2_0
          let P_s : MvPolynomial (InitialVertex 4) K := (∏ m : Fin 5, lowerA4 (polyFn P) m) * rename (lowerInitSub 0) A₀ *
              clearedUpperEval P 0 A₀
          have hPs_ne : uniSlice e_s a P_s ≠ 0 := by
            intro h0
            have hev := congrArg (fun p : Polynomial K ↦ p.eval (a e_s)) h0
            rw [Polynomial.eval_zero, uniSlice_eval, update_eq_self] at hev
            have hA0_0 : eval (a ∘ lowerInitSub 0) A₀ ≠ 0 := by
              rw [hA0_eq, map_mul, map_mul, eval_X, eval_X]
              have h1 : (a ∘ lowerInitSub 0) w23SubB = a e34 := by change a (lowerInitSub 0 w23SubB) = _; congr 1; decide
              have h2 : (a ∘ lowerInitSub 0) (w3Sub 1) = a e_s := by change a (lowerInitSub 0 (w3Sub 1)) = _; congr 1; decide
              rw [h1, h2]; exact mul_ne_zero (mul_ne_zero ha34 has) hL0_11
            have hA0_U0 : eval (upperProf P a 0) A₀ ≠ 0 := by
              rw [hA0_eq, map_mul, map_mul, eval_X, eval_X]
              have hw0 : upperProf P a 0 w23SubB = a a034 := (upperProf_of_lt P a 0 w23SubB (by decide)).trans (congrArg a (by decide))
              have hy0 : upperProf P a 0 (w3Sub 1) = lowerZ P id a 2 := by
                simpa [show upSlot 0 2 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 0) (m := 2) (by decide)
              have hZ2ne : lowerZ P id a 2 ≠ 0 := by
                rw [lowerZ_id_eq hMA, hB_decomp, hA0_eq]; simp only [map_mul, eval_C, eval_X]
                have h2y0 : (a ∘ lowerInitSub 2) (w3Sub 0) = a e_s := by change a (lowerInitSub 2 (w3Sub 0)) = _; congr 1; decide
                have h2w : (a ∘ lowerInitSub 2) w23SubB = a e34 := by change a (lowerInitSub 2 w23SubB) = _; congr 1; decide
                have h2y1 : (a ∘ lowerInitSub 2) (w3Sub 1) = a a034 := by change a (lowerInitSub 2 (w3Sub 1)) = _; congr 1; decide
                rw [h2y0, h2w, h2y1]
                exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hk has) (mul_ne_zero (mul_ne_zero ha34 ha034) hL2_11)))
                  (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 2)
              rw [hw0, hy0]; exact mul_ne_zero (mul_ne_zero ha034 hZ2ne) hU0_11
            have hcl0 : eval a (clearedUpperEval P 0 A₀) ≠ 0 := by
              rw [eval_clearedUpperEval 0 hA₀_deg a (fun j _ ↦ haA j)]
              exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j) hA0_U0
            simp only [P_s, map_mul, map_prod, eval_rename] at hev
            exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hA0_0) hcl0 hev
          let F0 := eval (upperProf P a 0) A₁01 / eval (upperProf P a 0) A₀11
          let G0 := eval (upperProf P a 0) A₁11 / eval (upperProf P a 0) A₀11
          let FL0 := eval (a ∘ lowerInitSub 0) A₁01 / eval (a ∘ lowerInitSub 0) A₀11
          let GL0 := eval (a ∘ lowerInitSub 0) A₁11 / eval (a ∘ lowerInitSub 0) A₀11
          let d2 := eval (a ∘ lowerInitSub 2) A₁ / eval (a ∘ lowerInitSub 2) A₀
          let Cst := k * (eval (upperProf P a 2) A₁ / eval (upperProf P a 2) A₀) +
            eval (a ∘ lowerInitSub 1) A₁ / eval (a ∘ lowerInitSub 1) A₀
          have hlin := lin_coeffs_eq_zero_outside
            (k * (FL0 - F0))
            (-k * d2 * F0 + k / a a034 * F0 + k * G0 + FL0 / a e34 + GL0 - Cst)
            (Polynomial.X * uniSlice e_s a P_s)
            (mul_ne_zero Polynomial.X_ne_zero hPs_ne) fun s hs ↦ by
              rw [Polynomial.eval_mul, Polynomial.eval_X, uniSlice_eval] at hs
              have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
              have hPsa := right_ne_zero_of_mul hs
              simp only [P_s, map_mul, map_prod, eval_rename] at hPsa
              have hAs : ∀ m : Fin 5, eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
                (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hPsa))) m (Finset.mem_univ m)
              have hL0s : eval (update a e_s s ∘ lowerInitSub 0) A₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hPsa)
              have hU0s : eval (upperProf P (update a e_s s) 0) A₀ ≠ 0 := by
                have hcl := right_ne_zero_of_mul hPsa
                rw [eval_clearedUpperEval 0 hA₀_deg _ (fun j _ ↦ hAs j)] at hcl; exact right_ne_zero_of_mul hcl
              have hL1_eq : update a e_s s ∘ lowerInitSub 1 = a ∘ lowerInitSub 1 :=
                comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s
              have hL2_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) :
                  eval (update a e_s s ∘ lowerInitSub 2) Q = eval (a ∘ lowerInitSub 2) Q := by
                have heq : update a e_s s ∘ lowerInitSub 2 = update (a ∘ lowerInitSub 2) (w3Sub 0) s := by
                  have h2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
                  funext v; dsimp only [Function.comp_apply]; by_cases hv : v = w3Sub 0
                  · subst hv; rw [← h2, update_self, update_self]
                  · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 2 (h'.trans h2)))]; rfl
                rw [heq]; exact eval_update_of_notMem hQy0 _ s
              have hL0_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) :
                  eval (update a e_s s ∘ lowerInitSub 0) Q = eval (a ∘ lowerInitSub 0) Q := by
                have heq : update a e_s s ∘ lowerInitSub 0 = update (a ∘ lowerInitSub 0) (w3Sub 1) s := by
                  have h0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
                  funext v; dsimp only [Function.comp_apply]; by_cases hv : v = w3Sub 1
                  · subst hv; rw [← h0, update_self, update_self]
                  · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 0 (h'.trans h0)))]; rfl
                rw [heq]; exact eval_update_of_notMem hQy1 _ s
              have hL1_A0 : eval (a ∘ lowerInitSub 1) A₀ ≠ 0 := by
                rw [hA0_eq, map_mul, map_mul, eval_X, eval_X]
                have h1 : (a ∘ lowerInitSub 1) w23SubB = a e34 := by change a (lowerInitSub 1 w23SubB) = _; congr 1; decide
                have h2 : (a ∘ lowerInitSub 1) (w3Sub 1) = a a034 := by change a (lowerInitSub 1 (w3Sub 1)) = _; congr 1; decide
                rw [h1, h2]; exact mul_ne_zero (mul_ne_zero ha34 ha034) hL1_11
              have hL2_A0 : eval (a ∘ lowerInitSub 2) A₀ ≠ 0 := by
                rw [hA0_eq, map_mul, map_mul, eval_X, eval_X]
                have h1 : (a ∘ lowerInitSub 2) w23SubB = a e34 := by change a (lowerInitSub 2 w23SubB) = _; congr 1; decide
                have h2 : (a ∘ lowerInitSub 2) (w3Sub 1) = a a034 := by change a (lowerInitSub 2 (w3Sub 1)) = _; congr 1; decide
                rw [h1, h2]; exact mul_ne_zero (mul_ne_zero ha34 ha034) hL2_11
              have h02 := hU0_U2_div (update a e_s s) hAs
                (by rw [Function.update_of_ne (by decide : e_t ≠ e_s)]; exact hat)
                hL0s (by rw [hL1_eq]; exact hL1_A0) hU0s
                (by rw [hU2_ind_s a A₀ hA₀_y0 s]; exact hU2_0)
              rw [hU2_ind_s a A₁ hA₁_y0 s, hU2_ind_s a A₀ hA₀_y0 s, hL1_eq,
                hF_eval_U0 (update a e_s s) hAs (by rw [hL2_ind A₀ hA₀_y0]; exact hL2_A0)
                  (by rw [hU0_ind_s a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 s]; exact hU0_11)
                  (by simp [hs0]) (by rw [Function.update_of_ne (by decide : a034 ≠ e_s)]; exact ha034),
                hF_eval_L (update a e_s s) 0 (Or.inl rfl)
                  (by rw [hL0_ind A₀11 hnvA0.2.2.2.2.1]; exact hL0_11)
                  (by rw [Function.update_of_ne (by decide : e34 ≠ e_s)]; exact ha34)
                  (by rw [show lowerInitSub 0 (w3Sub 1) = e_s by decide, update_self]; exact hs0)] at h02
              simp only [update_self, Function.update_of_ne (by decide : a034 ≠ e_s), Function.update_of_ne (by decide : e34 ≠ e_s),
                show lowerInitSub 0 (w3Sub 1) = e_s by decide, hL2_ind A₁ hA₁_y0, hL2_ind A₀ hA₀_y0,
                hU0_ind_s a A₁01 hnvA1.2.2.1.1 hnvA1.2.2.1.2.1 s, hU0_ind_s a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 s,
                hU0_ind_s a A₁11 hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 s,
                hL0_ind A₁01 hnvA1.2.2.1.2.1, hL0_ind A₀11 hnvA0.2.2.2.2.1, hL0_ind A₁11 hnvA1.2.2.2.2.1] at h02
              have h02' : k * ((-(1 / s) - d2 + 1 / a a034) * F0 + G0) + ((k / s + 1 / a e34) * FL0 + GL0) - Cst = 0 := by
                dsimp only [F0, G0, FL0, GL0, d2, Cst]; linear_combination -h02
              have hmul : s * (k * ((-(1 / s) - d2 + 1 / a a034) * F0 + G0) +
                  ((k / s + 1 / a e34) * FL0 + GL0) - Cst) = 0 := by linear_combination s * h02'
              have hsimp : s * (-(1 / s)) = -1 ∧ s * (k / s) = k := by
                constructor <;> (field_simp [hs0])
              linear_combination hmul - k * F0 * hsimp.1 - FL0 * hsimp.2
          have hF0eq : FL0 = F0 := sub_eq_zero.mp ((mul_eq_zero.mp hlin.1).resolve_left hk)
          dsimp only [F0, FL0] at hF0eq
          field_simp [hU0_11, hL0_11] at hF0eq; linear_combination -hF0eq
        -- Step 3B: `1/e34` pole of `U₁` vs `U₂` gives `F(U₁) F(L₂) = F(U₂) F(L₁)`,
        -- and `1/e34` pole of `U₀` vs `U₂` gives `(1 - k F(U₂)) F(L₁) = (1 - k F(L₂)) F(L₀)`,
        -- hence `(1 - k F(L₂)) F(L₀) = F(L₁) - k F(L₂) F(U₁)`!
        have hF_master :
            ∀ a : InitialData 4 K, (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) → a e_t ≠ 0 → a e_s ≠ 0 → a a034 ≠ 0 → a e34 ≠ 0 →
              eval (a ∘ lowerInitSub 0) A₀11 ≠ 0 → eval (a ∘ lowerInitSub 1) A₀11 ≠ 0 → eval (a ∘ lowerInitSub 2) A₀11 ≠ 0 →
              eval (upperProf P a 0) A₀11 ≠ 0 → eval (upperProf P a 1) A₀11 ≠ 0 → eval (upperProf P a 2) A₀11 ≠ 0 →
              (1 - k * (eval (a ∘ lowerInitSub 2) A₁01 / eval (a ∘ lowerInitSub 2) A₀11)) *
                (eval (a ∘ lowerInitSub 0) A₁01 / eval (a ∘ lowerInitSub 0) A₀11) =
              eval (a ∘ lowerInitSub 1) A₁01 / eval (a ∘ lowerInitSub 1) A₀11 -
                k * (eval (a ∘ lowerInitSub 2) A₁01 / eval (a ∘ lowerInitSub 2) A₀11) *
                  (eval (upperProf P a 1) A₁01 / eval (upperProf P a 1) A₀11) := by
          intro a haA hat has ha034 ha34 hL0_11 hL1_11 hL2_11 hU0_11 hU1_11 hU2_11
          let F1 := eval (upperProf P a 1) A₁01 / eval (upperProf P a 1) A₀11
          let G1 := eval (upperProf P a 1) A₁11 / eval (upperProf P a 1) A₀11
          let F2 := eval (upperProf P a 2) A₁01 / eval (upperProf P a 2) A₀11
          let G2 := eval (upperProf P a 2) A₁11 / eval (upperProf P a 2) A₀11
          let F0 := eval (upperProf P a 0) A₁01 / eval (upperProf P a 0) A₀11
          let G0 := eval (upperProf P a 0) A₁11 / eval (upperProf P a 0) A₀11
          let FL0 := eval (a ∘ lowerInitSub 0) A₁01 / eval (a ∘ lowerInitSub 0) A₀11
          let GL0 := eval (a ∘ lowerInitSub 0) A₁11 / eval (a ∘ lowerInitSub 0) A₀11
          let FL1 := eval (a ∘ lowerInitSub 1) A₁01 / eval (a ∘ lowerInitSub 1) A₀11
          let GL1 := eval (a ∘ lowerInitSub 1) A₁11 / eval (a ∘ lowerInitSub 1) A₀11
          let FL2 := eval (a ∘ lowerInitSub 2) A₁01 / eval (a ∘ lowerInitSub 2) A₀11
          let GL2 := eval (a ∘ lowerInitSub 2) A₁11 / eval (a ∘ lowerInitSub 2) A₀11
          let P_u : MvPolynomial (InitialVertex 4) K := (∏ m : Fin 5, lowerA4 (polyFn P) m) * clearedUpperEval P 0 A₀ *
              clearedUpperEval P 1 A₀ * clearedUpperEval P 2 A₀
          have hPu_ne : uniSlice e34 a P_u ≠ 0 := by
            intro h0
            have hev := congrArg (fun p : Polynomial K ↦ p.eval (a e34)) h0
            rw [Polynomial.eval_zero, uniSlice_eval, update_eq_self] at hev
            have hLm_A0 (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2)
                (h11 : eval (a ∘ lowerInitSub m) A₀11 ≠ 0) (hy : a (lowerInitSub m (w3Sub 1)) ≠ 0) :
                eval (a ∘ lowerInitSub m) A₀ ≠ 0 := by
              rw [hA0_eq, map_mul, map_mul, eval_X, eval_X]
              have hw : (a ∘ lowerInitSub m) w23SubB = a e34 := by
                change a (lowerInitSub m w23SubB) = _; congr 1; dsimp only [e34]; rcases hm with rfl | rfl | rfl <;> decide
              rw [hw]; exact mul_ne_zero (mul_ne_zero ha34 hy) h11
            have hL1_A0 : eval (a ∘ lowerInitSub 1) A₀ ≠ 0 :=
              hLm_A0 1 (Or.inr (Or.inl rfl)) hL1_11 (by rw [show lowerInitSub 1 (w3Sub 1) = a034 by decide]; exact ha034)
            have hL2_A0 : eval (a ∘ lowerInitSub 2) A₀ ≠ 0 :=
              hLm_A0 2 (Or.inr (Or.inr rfl)) hL2_11 (by rw [show lowerInitSub 2 (w3Sub 1) = a034 by decide]; exact ha034)
            have hZ1ne : lowerZ P id a 1 ≠ 0 := by
              rw [lowerZ_id_eq hMA, hB_decomp]; simp only [map_mul, eval_C, eval_X]
              rw [show (a ∘ lowerInitSub 1) (w3Sub 0) = a e_t by change a (lowerInitSub 1 (w3Sub 0)) = _; rw [← he_t_L1]]
              exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hk hat) hL1_A0))
                (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1)
            have hZ2ne : lowerZ P id a 2 ≠ 0 := by
              rw [lowerZ_id_eq hMA, hB_decomp]; simp only [map_mul, eval_C, eval_X]
              rw [show (a ∘ lowerInitSub 2) (w3Sub 0) = a e_s by change a (lowerInitSub 2 (w3Sub 0)) = _; congr 1; decide]
              exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hk has) hL2_A0))
                (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 2)
            have hU0_A0 : eval (upperProf P a 0) A₀ ≠ 0 := by
              rw [hA0_eq, map_mul, map_mul, eval_X, eval_X,
                (upperProf_of_lt P a 0 w23SubB (by decide)).trans (congrArg a (by decide : (⟨Fin.insertNth (0 : Fin 5) true w23SubB.1, by decide⟩ : InitialVertex 4) = a034)),
                show upperProf P a 0 (w3Sub 1) = lowerZ P id a 2 by
                  simpa [show upSlot 0 2 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 0) (m := 2) (by decide)]
              exact mul_ne_zero (mul_ne_zero ha034 hZ2ne) hU0_11
            have hU1_A0 : eval (upperProf P a 1) A₀ ≠ 0 := by
              rw [hA0_eq, map_mul, map_mul, eval_X, eval_X,
                (upperProf_of_lt P a 1 w23SubB (by decide)).trans (congrArg a (by decide : (⟨Fin.insertNth (1 : Fin 5) true w23SubB.1, by decide⟩ : InitialVertex 4) = e_s)),
                show upperProf P a 1 (w3Sub 1) = lowerZ P id a 2 by
                  simpa [show upSlot 1 2 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 1) (m := 2) (by decide)]
              exact mul_ne_zero (mul_ne_zero has hZ2ne) hU1_11
            have hU2_A0 : eval (upperProf P a 2) A₀ ≠ 0 := by
              rw [hA0_eq, map_mul, map_mul, eval_X, eval_X,
                (upperProf_of_lt P a 2 w23SubB (by decide)).trans (congrArg a (by decide : (⟨Fin.insertNth (2 : Fin 5) true w23SubB.1, by decide⟩ : InitialVertex 4) = e_t)),
                show upperProf P a 2 (w3Sub 1) = lowerZ P id a 1 by
                  simpa [show upSlot 2 1 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 2) (m := 1) (by decide)]
              exact mul_ne_zero (mul_ne_zero hat hZ1ne) hU2_11
            simp only [P_u, map_mul, map_prod] at hev
            rw [eval_clearedUpperEval 0 hA₀_deg a (fun j _ ↦ haA j), eval_clearedUpperEval 1 hA₀_deg a (fun j _ ↦ haA j),
              eval_clearedUpperEval 2 hA₀_deg a (fun j _ ↦ haA j)] at hev
            have hP : (∏ m : Fin 5, eval a (lowerA4 (polyFn P) m)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m
            have hPe (r : Fin 5) : (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP (mul_ne_zero (hPe 0) hU0_A0))
              (mul_ne_zero (hPe 1) hU1_A0)) (mul_ne_zero (hPe 2) hU2_A0) hev
          have hL_ind_u (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2) (Q : MvPolynomial NonTop4 K)
              (hQw : w23SubB ∉ Q.vars) (u : K) :
              eval (update a e34 u ∘ lowerInitSub m) Q = eval (a ∘ lowerInitSub m) Q := by
            have heq : update a e34 u ∘ lowerInitSub m = update (a ∘ lowerInitSub m) w23SubB u := by
              have hm' : e34 = lowerInitSub m w23SubB := by dsimp only [e34]; rcases hm with rfl | rfl | rfl <;> decide
              funext v; dsimp only [Function.comp_apply]; by_cases hv : v = w23SubB
              · subst hv; rw [← hm', update_self, update_self]
              · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective m (h'.trans hm')))]; rfl
            rw [heq]; exact eval_update_of_notMem hQw _ u
          have h12_u := lin_coeffs_eq_zero_outside
            (FL1 * F2 - FL2 * F1)
            (k / a a034 * (FL1 * F2 - FL2 * F1) + GL1 * F2 - GL2 * F1 + G1 - G2)
            (Polynomial.X * uniSlice e34 a P_u) (mul_ne_zero Polynomial.X_ne_zero hPu_ne) fun u hu ↦ by
              rw [Polynomial.eval_mul, Polynomial.eval_X, uniSlice_eval] at hu
              have hu0 : u ≠ 0 := left_ne_zero_of_mul hu
              have hPua := right_ne_zero_of_mul hu
              simp only [P_u, map_mul, map_prod] at hPua
              have hAu : ∀ m : Fin 5, eval (update a e34 u) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
                (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPua)))) m (Finset.mem_univ m)
              have hU1u : eval (upperProf P (update a e34 u) 1) A₀ ≠ 0 := by
                have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul hPua)
                rw [eval_clearedUpperEval 1 hA₀_deg _ (fun j _ ↦ hAu j)] at hcl; exact right_ne_zero_of_mul hcl
              have hU2u : eval (upperProf P (update a e34 u) 2) A₀ ≠ 0 := by
                have hcl := right_ne_zero_of_mul hPua
                rw [eval_clearedUpperEval 2 hA₀_deg _ (fun j _ ↦ hAu j)] at hcl; exact right_ne_zero_of_mul hcl
              have hLm_u (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2)
                  (h11 : eval (a ∘ lowerInitSub m) A₀11 ≠ 0) (hy : a (lowerInitSub m (w3Sub 1)) ≠ 0)
                  (hne : lowerInitSub m (w3Sub 1) ≠ e34) :
                  eval (update a e34 u ∘ lowerInitSub m) A₀ ≠ 0 := by
                rw [hA0_eq, map_mul, map_mul, eval_X, eval_X, hL_ind_u m hm A₀11 hnvA0.2.2.2.2.2 u]
                have h1 : (update a e34 u ∘ lowerInitSub m) w23SubB = u := by
                  change update a e34 u (lowerInitSub m w23SubB) = u
                  rw [show lowerInitSub m w23SubB = e34 by dsimp only [e34]; rcases hm with rfl | rfl | rfl <;> decide, update_self]
                have h2 : (update a e34 u ∘ lowerInitSub m) (w3Sub 1) = a (lowerInitSub m (w3Sub 1)) := by
                  change update a e34 u (lowerInitSub m (w3Sub 1)) = _; exact Function.update_of_ne hne u a
                rw [h1, h2]; exact mul_ne_zero (mul_ne_zero hu0 hy) h11
              have hL0u : eval (update a e34 u ∘ lowerInitSub 0) A₀ ≠ 0 :=
                hLm_u 0 (Or.inl rfl) hL0_11 (by rw [show lowerInitSub 0 (w3Sub 1) = e_s by decide]; exact has) (by decide)
              have hL1u : eval (update a e34 u ∘ lowerInitSub 1) A₀ ≠ 0 :=
                hLm_u 1 (Or.inr (Or.inl rfl)) hL1_11 (by rw [show lowerInitSub 1 (w3Sub 1) = a034 by decide]; exact ha034) (by decide)
              have hL2u : eval (update a e34 u ∘ lowerInitSub 2) A₀ ≠ 0 :=
                hLm_u 2 (Or.inr (Or.inr rfl)) hL2_11 (by rw [show lowerInitSub 2 (w3Sub 1) = a034 by decide]; exact ha034) (by decide)
              have hB0u : eval (update a e34 u) (lowerB4 (polyFn P) 0) ≠ 0 := by
                rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hB_decomp]; simp only [map_mul, eval_C, eval_X]
                have h0y0 : (update a e34 u ∘ lowerInitSub 0) (w3Sub 0) = a e_t := by
                  change update a e34 u (lowerInitSub 0 (w3Sub 0)) = a e_t
                  rw [← he_t_L0, Function.update_of_ne (by decide : e_t ≠ e34)]
                rw [h0y0]; exact mul_ne_zero (mul_ne_zero hk hat) hL0u
              have h12 := hU1_Ur (update a e34 u) hB0u hAu 2 (Or.inl rfl)
              have hdiv : eval (upperProf P (update a e34 u) 1) A₁ / eval (upperProf P (update a e34 u) 1) A₀ =
                  eval (upperProf P (update a e34 u) 2) A₁ / eval (upperProf P (update a e34 u) 2) A₀ := by
                field_simp [hU1u, hU2u]; linear_combination h12
              rw [hF_eval_U1 (update a e34 u) hAu hL2u
                  (by rw [hU012_ind_e34 1 (Or.inr (Or.inl rfl)) a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u]; exact hU1_11)
                  (by rw [Function.update_of_ne (by decide : e_s ≠ e34)]; exact has), hF_eval_U2 (update a e34 u) hAu hL1u
                  (by rw [hU012_ind_e34 2 (Or.inr (Or.inr rfl)) a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u]; exact hU2_11)
                  (by rw [Function.update_of_ne (by decide : e_t ≠ e34)]; exact hat), hF_eval_L (update a e34 u) 1 (Or.inr (Or.inl rfl))
                  (by rw [hL_ind_u 1 (Or.inr (Or.inl rfl)) A₀11 hnvA0.2.2.2.2.2 u]; exact hL1_11)
                  (by simp [hu0]) (by rw [show lowerInitSub 1 (w3Sub 1) = a034 by decide, Function.update_of_ne (by decide : a034 ≠ e34)]; exact ha034),
                hF_eval_L (update a e34 u) 2 (Or.inr (Or.inr rfl))
                  (by rw [hL_ind_u 2 (Or.inr (Or.inr rfl)) A₀11 hnvA0.2.2.2.2.2 u]; exact hL2_11)
                  (by simp [hu0]) (by rw [show lowerInitSub 2 (w3Sub 1) = a034 by decide, Function.update_of_ne (by decide : a034 ≠ e34)]; exact ha034)] at hdiv
              simp only [update_self, show lowerInitSub 1 (w3Sub 1) = a034 by decide, show lowerInitSub 2 (w3Sub 1) = a034 by decide,
                Function.update_of_ne (by decide : a034 ≠ e34), hL_ind_u 1 (Or.inr (Or.inl rfl)) A₁01 hnvA1.2.2.1.2.2 u,
                hL_ind_u 1 (Or.inr (Or.inl rfl)) A₀11 hnvA0.2.2.2.2.2 u, hL_ind_u 1 (Or.inr (Or.inl rfl)) A₁11 hnvA1.2.2.2.2.2 u,
                hL_ind_u 2 (Or.inr (Or.inr rfl)) A₁01 hnvA1.2.2.1.2.2 u, hL_ind_u 2 (Or.inr (Or.inr rfl)) A₀11 hnvA0.2.2.2.2.2 u,
                hL_ind_u 2 (Or.inr (Or.inr rfl)) A₁11 hnvA1.2.2.2.2.2 u,
                hU012_ind_e34 1 (Or.inr (Or.inl rfl)) a A₁01 hnvA1.2.2.1.1 hnvA1.2.2.1.2.1 u,
                hU012_ind_e34 1 (Or.inr (Or.inl rfl)) a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u,
                hU012_ind_e34 1 (Or.inr (Or.inl rfl)) a A₁11 hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 u,
                hU012_ind_e34 2 (Or.inr (Or.inr rfl)) a A₁01 hnvA1.2.2.1.1 hnvA1.2.2.1.2.1 u,
                hU012_ind_e34 2 (Or.inr (Or.inr rfl)) a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u,
                hU012_ind_e34 2 (Or.inr (Or.inr rfl)) a A₁11 hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 u] at hdiv
              have hdiv' : (-(k / a a034 + 1 / u) * FL2 - GL2) * F1 + G1 -
                  ((-(k / a a034 + 1 / u) * FL1 - GL1) * F2 + G2) = 0 := by
                dsimp only [F1, G1, F2, G2, FL1, GL1, FL2, GL2]; linear_combination hdiv
              have hu1 : u * (1 / u) = 1 := by field_simp [hu0]
              linear_combination u * hdiv' + (FL2 * F1 - FL1 * F2) * hu1
          have h02_u := lin_coeffs_eq_zero_outside
            ((1 - k * F2) * FL1 - (1 - k * FL2) * F0 - (FL0 - F0))
            (k * (-(k / a a034 * FL1 + GL1) * F2 + G2) + (k / a a034 * FL1 + GL1) -
              (k * ((-(1 / a e_s) - (k / a a034 * FL2 + GL2) + 1 / a a034) * F0 + G0) + (k / a e_s * FL0 + GL0)))
            (Polynomial.X * uniSlice e34 a P_u) (mul_ne_zero Polynomial.X_ne_zero hPu_ne) fun u hu ↦ by
              rw [Polynomial.eval_mul, Polynomial.eval_X, uniSlice_eval] at hu
              have hu0 : u ≠ 0 := left_ne_zero_of_mul hu
              have hPua := right_ne_zero_of_mul hu
              simp only [P_u, map_mul, map_prod] at hPua
              have hAu : ∀ m : Fin 5, eval (update a e34 u) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
                (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPua)))) m (Finset.mem_univ m)
              have hU0u : eval (upperProf P (update a e34 u) 0) A₀ ≠ 0 := by
                have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPua))
                rw [eval_clearedUpperEval 0 hA₀_deg _ (fun j _ ↦ hAu j)] at hcl; exact right_ne_zero_of_mul hcl
              have hU2u : eval (upperProf P (update a e34 u) 2) A₀ ≠ 0 := by
                have hcl := right_ne_zero_of_mul hPua
                rw [eval_clearedUpperEval 2 hA₀_deg _ (fun j _ ↦ hAu j)] at hcl; exact right_ne_zero_of_mul hcl
              have hLm_u (m : Fin 5) (hm : m = 0 ∨ m = 1 ∨ m = 2)
                  (h11 : eval (a ∘ lowerInitSub m) A₀11 ≠ 0) (hy : a (lowerInitSub m (w3Sub 1)) ≠ 0)
                  (hne : lowerInitSub m (w3Sub 1) ≠ e34) :
                  eval (update a e34 u ∘ lowerInitSub m) A₀ ≠ 0 := by
                rw [hA0_eq, map_mul, map_mul, eval_X, eval_X, hL_ind_u m hm A₀11 hnvA0.2.2.2.2.2 u]
                have h1 : (update a e34 u ∘ lowerInitSub m) w23SubB = u := by
                  change update a e34 u (lowerInitSub m w23SubB) = u
                  rw [show lowerInitSub m w23SubB = e34 by dsimp only [e34]; rcases hm with rfl | rfl | rfl <;> decide, update_self]
                have h2 : (update a e34 u ∘ lowerInitSub m) (w3Sub 1) = a (lowerInitSub m (w3Sub 1)) := by
                  change update a e34 u (lowerInitSub m (w3Sub 1)) = _; exact Function.update_of_ne hne u a
                rw [h1, h2]; exact mul_ne_zero (mul_ne_zero hu0 hy) h11
              have hL0u := hLm_u 0 (Or.inl rfl) hL0_11 (by rw [show lowerInitSub 0 (w3Sub 1) = e_s by decide]; exact has) (by decide)
              have hL1u := hLm_u 1 (Or.inr (Or.inl rfl)) hL1_11 (by rw [show lowerInitSub 1 (w3Sub 1) = a034 by decide]; exact ha034) (by decide)
              have hL2u := hLm_u 2 (Or.inr (Or.inr rfl)) hL2_11 (by rw [show lowerInitSub 2 (w3Sub 1) = a034 by decide]; exact ha034) (by decide)
              have h02 := hU0_U2_div (update a e34 u) hAu
                (by rw [Function.update_of_ne (by decide : e_t ≠ e34)]; exact hat) hL0u hL1u hU0u hU2u
              rw [hF_eval_U2 (update a e34 u) hAu hL1u
                  (by rw [hU012_ind_e34 2 (Or.inr (Or.inr rfl)) a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u]; exact hU2_11)
                  (by rw [Function.update_of_ne (by decide : e_t ≠ e34)]; exact hat), hF_eval_U0 (update a e34 u) hAu hL2u
                  (by rw [hU012_ind_e34 0 (Or.inl rfl) a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u]; exact hU0_11)
                  (by rw [Function.update_of_ne (by decide : e_s ≠ e34)]; exact has)
                  (by rw [Function.update_of_ne (by decide : a034 ≠ e34)]; exact ha034), hF_eval_L (update a e34 u) 0 (Or.inl rfl)
                  (by rw [hL_ind_u 0 (Or.inl rfl) A₀11 hnvA0.2.2.2.2.2 u]; exact hL0_11)
                  (by simp [hu0]) (by rw [show lowerInitSub 0 (w3Sub 1) = e_s by decide, Function.update_of_ne (by decide : e_s ≠ e34)]; exact has),
                hF_eval_L (update a e34 u) 1 (Or.inr (Or.inl rfl))
                  (by rw [hL_ind_u 1 (Or.inr (Or.inl rfl)) A₀11 hnvA0.2.2.2.2.2 u]; exact hL1_11)
                  (by simp [hu0]) (by rw [show lowerInitSub 1 (w3Sub 1) = a034 by decide, Function.update_of_ne (by decide : a034 ≠ e34)]; exact ha034),
                hF_eval_L (update a e34 u) 2 (Or.inr (Or.inr rfl))
                  (by rw [hL_ind_u 2 (Or.inr (Or.inr rfl)) A₀11 hnvA0.2.2.2.2.2 u]; exact hL2_11)
                  (by simp [hu0]) (by rw [show lowerInitSub 2 (w3Sub 1) = a034 by decide, Function.update_of_ne (by decide : a034 ≠ e34)]; exact ha034)] at h02
              simp only [update_self, show lowerInitSub 0 (w3Sub 1) = e_s by decide, show lowerInitSub 1 (w3Sub 1) = a034 by decide,
                show lowerInitSub 2 (w3Sub 1) = a034 by decide, Function.update_of_ne (by decide : e_s ≠ e34),
                Function.update_of_ne (by decide : a034 ≠ e34), hL_ind_u 0 (Or.inl rfl) A₁01 hnvA1.2.2.1.2.2 u,
                hL_ind_u 0 (Or.inl rfl) A₀11 hnvA0.2.2.2.2.2 u, hL_ind_u 0 (Or.inl rfl) A₁11 hnvA1.2.2.2.2.2 u,
                hL_ind_u 1 (Or.inr (Or.inl rfl)) A₁01 hnvA1.2.2.1.2.2 u, hL_ind_u 1 (Or.inr (Or.inl rfl)) A₀11 hnvA0.2.2.2.2.2 u,
                hL_ind_u 1 (Or.inr (Or.inl rfl)) A₁11 hnvA1.2.2.2.2.2 u, hL_ind_u 2 (Or.inr (Or.inr rfl)) A₁01 hnvA1.2.2.1.2.2 u,
                hL_ind_u 2 (Or.inr (Or.inr rfl)) A₀11 hnvA0.2.2.2.2.2 u, hL_ind_u 2 (Or.inr (Or.inr rfl)) A₁11 hnvA1.2.2.2.2.2 u,
                hU012_ind_e34 0 (Or.inl rfl) a A₁01 hnvA1.2.2.1.1 hnvA1.2.2.1.2.1 u,
                hU012_ind_e34 0 (Or.inl rfl) a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u,
                hU012_ind_e34 0 (Or.inl rfl) a A₁11 hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 u,
                hU012_ind_e34 2 (Or.inr (Or.inr rfl)) a A₁01 hnvA1.2.2.1.1 hnvA1.2.2.1.2.1 u,
                hU012_ind_e34 2 (Or.inr (Or.inr rfl)) a A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u,
                hU012_ind_e34 2 (Or.inr (Or.inr rfl)) a A₁11 hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 u] at h02
              have h02' : (k * (-(k / a a034 + 1 / u) * FL1 - GL1) * F2 + k * G2 + ((k / a a034 + 1 / u) * FL1 + GL1)) -
                  (k * ((-(1 / a e_s) - ((k / a a034 + 1 / u) * FL2 + GL2) + 1 / a a034) * F0 + G0) +
                    ((k / a e_s + 1 / u) * FL0 + GL0)) = 0 := by
                dsimp only [F0, G0, F2, G2, FL0, GL0, FL1, GL1, FL2, GL2]; linear_combination h02
              have hu1 : u * (1 / u) = 1 := by field_simp [hu0]
              linear_combination u * h02' - ((1 - k * F2) * FL1 - (1 - k * FL2) * F0 - (FL0 - F0)) * hu1
          have hU2_0 : eval (upperProf P a 2) A₀ ≠ 0 := by
            have hL1_A0 : eval (a ∘ lowerInitSub 1) A₀ ≠ 0 := by
              rw [hA0_eq, map_mul, map_mul, eval_X, eval_X]
              rw [show (a ∘ lowerInitSub 1) w23SubB = a e34 by change a (lowerInitSub 1 w23SubB) = _; congr 1; decide,
                show (a ∘ lowerInitSub 1) (w3Sub 1) = a a034 by change a (lowerInitSub 1 (w3Sub 1)) = _; congr 1; decide]
              exact mul_ne_zero (mul_ne_zero ha34 ha034) hL1_11
            have hZ1ne : lowerZ P id a 1 ≠ 0 := by
              rw [lowerZ_id_eq hMA, hB_decomp]; simp only [map_mul, eval_C, eval_X]
              rw [show (a ∘ lowerInitSub 1) (w3Sub 0) = a e_t by change a (lowerInitSub 1 (w3Sub 0)) = _; rw [← he_t_L1]]
              exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hk hat) hL1_A0))
                (by simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA 1)
            rw [hA0_eq, map_mul, map_mul, eval_X, eval_X,
              (upperProf_of_lt P a 2 w23SubB (by decide)).trans (congrArg a (by decide : (⟨Fin.insertNth (2 : Fin 5) true w23SubB.1, by decide⟩ : InitialVertex 4) = e_t)),
              show upperProf P a 2 (w3Sub 1) = lowerZ P id a 1 by
                simpa [show upSlot 2 1 = w3Sub 1 by decide] using upperProf_upSlot P a (r := 2) (m := 1) (by decide)]
            exact mul_ne_zero (mul_ne_zero hat hZ1ne) hU2_11
          have hF0_eq : F0 = FL0 := by
            have h1 := hF_U0_L0 a haA hat has ha034 ha34 hL0_11 hL1_11 hL2_11 hU0_11 hU2_0
            dsimp only [F0, FL0]; field_simp [hU0_11, hL0_11]; linear_combination h1
          dsimp only [F1, F2, F0, FL0, FL1, FL2] at h12_u h02_u hF0_eq ⊢
          linear_combination -h02_u.1 - k * h12_u.1 + k * (eval (a ∘ lowerInitSub 2) A₁01 / eval (a ∘ lowerInitSub 2) A₀11) * hF0_eq
        -- Step 3C: `F(U₁)` is independent of `er = edgeY5 0 r` for `r = 3, 4`!
        have hF_ind_edge0r (r : Fin 5) (hr : r = 3 ∨ r = 4) (a : InitialData 4 K) (t₁ t₂ : K)
            (hr0 : (0 : Fin 5) ≠ r)
            (hL2_11 : eval (a ∘ lowerInitSub 2) A₀11 ≠ 0) (hL2_101 : eval (a ∘ lowerInitSub 2) A₁01 ≠ 0)
            (has : a e_s ≠ 0) (ha034 : a a034 ≠ 0) (ha34 : a e34 ≠ 0)
            (hUr_A0 : eval (upperProf P a r) A₀ ≠ 0)
            (ht_ok : ∀ t : K, t = t₁ ∨ t = t₂ → (∀ m : Fin 5, eval (update a (edgeY5 0 r hr0) t) (lowerA4 (polyFn P) m) ≠ 0) ∧
              eval (update a (edgeY5 0 r hr0) t) (lowerB4 (polyFn P) 0) ≠ 0 ∧ eval (upperProf P (update a (edgeY5 0 r hr0) t) 1) A₀11 ≠ 0) :
            eval (upperProf P (update a (edgeY5 0 r hr0) t₁) 1) A₁01 /
              eval (upperProf P (update a (edgeY5 0 r hr0) t₁) 1) A₀11 = eval (upperProf P (update a (edgeY5 0 r hr0) t₂) 1) A₁01 /
              eval (upperProf P (update a (edgeY5 0 r hr0) t₂) 1) A₀11 := by
          let er := edgeY5 0 r hr0
          have hUr_ind_er (b : InitialData 4 K) (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
              eval (upperProf P (update b er t) r) Q = eval (upperProf P b r) Q := by
            refine eval_congr_vars fun u hu ↦ ?_
            by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
            · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
              have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ er := fun heq ↦ by
                have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq
                simp only [Fin.insertNth_apply_same, er, edgeY5_val] at h1
                have hf : decide (r ≠ 0 ∧ r ≠ r) = false := by simp
                rw [hf] at h1; exact Bool.noConfusion h1
              exact Function.update_of_ne hne t b
            · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
              set m := missCoord (Fin.insertNth r true u.1)
              have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
                rw [← upSlot_zero_eq_w3Sub_0 r hr0.symm, ← hm0', ← heq_u]; exact hu)
              rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
              exact lowerZ_update_of_not_mem hMA id b m er t (edgeY5_not_in_lower hr0 hm0 hne_m)
          have her_ne_e34 : er ≠ e34 := fun h' ↦ by
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) h'
            have h2 : e34.1 1 = false := by decide
            rw [h2] at h1; simp [er, edgeY5_val, show (1 : Fin 5) ≠ r by rcases hr with rfl | rfl <;> decide] at h1
          have her_ne_es : er ≠ e_s := fun h' ↦ by
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 2) h'
            have h2 : e_s.1 2 = false := by decide
            rw [h2] at h1; simp [er, edgeY5_val, show (2 : Fin 5) ≠ r by rcases hr with rfl | rfl <;> decide] at h1
          have her_ne_a034 : er ≠ a034 := fun h' ↦ by
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h'
            have h2 : a034.1 0 = true := by decide
            rw [h2] at h1; simp [er, edgeY5_val] at h1
          have hr2 : (2 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
          let dF := eval (upperProf P (update a er t₁) 1) A₁01 / eval (upperProf P (update a er t₁) 1) A₀11 -
            eval (upperProf P (update a er t₂) 1) A₁01 / eval (upperProf P (update a er t₂) 1) A₀11
          let dG := eval (upperProf P (update a er t₁) 1) A₁11 / eval (upperProf P (update a er t₁) 1) A₀11 -
            eval (upperProf P (update a er t₂) 1) A₁11 / eval (upperProf P (update a er t₂) 1) A₀11
          let FL2 := eval (a ∘ lowerInitSub 2) A₁01 / eval (a ∘ lowerInitSub 2) A₀11
          let GL2 := eval (a ∘ lowerInitSub 2) A₁11 / eval (a ∘ lowerInitSub 2) A₀11
          let P_u : MvPolynomial (InitialVertex 4) K :=
            (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 0 * clearedUpperEval P r A₀ * clearedUpperEval P 1 A₀
          have hPu_ne (t : K) (ht : t = t₁ ∨ t = t₂) : uniSlice e34 (update a er t) P_u ≠ 0 := by
            intro h0
            have hev := congrArg (fun p : Polynomial K ↦ p.eval (a e34)) h0
            rw [Polynomial.eval_zero, uniSlice_eval] at hev
            have hsame : update (update a er t) e34 (a e34) = update a er t := by
              funext w; by_cases hw : w = e34
              · subst hw; rw [update_self, Function.update_of_ne her_ne_e34.symm]
              · rw [Function.update_of_ne hw]
            rw [hsame] at hev
            obtain ⟨hAm, hB0m, hU1_11⟩ := ht_ok t ht
            have hL2_eq : update a er t ∘ lowerInitSub 2 = a ∘ lowerInitSub 2 := comp_update_lowerInitSub_of_edgeY5 hr0 (by decide) hr2 a t
            have hL2_A0 : eval (a ∘ lowerInitSub 2) A₀ ≠ 0 := by
              rw [hA0_eq, map_mul, map_mul, eval_X, eval_X,
                show (a ∘ lowerInitSub 2) w23SubB = a e34 by change a (lowerInitSub 2 w23SubB) = _; congr 1; decide,
                show (a ∘ lowerInitSub 2) (w3Sub 1) = a a034 by change a (lowerInitSub 2 (w3Sub 1)) = _; congr 1; decide]
              exact mul_ne_zero (mul_ne_zero ha34 ha034) hL2_11
            have hZ2ne : lowerZ P id (update a er t) 2 ≠ 0 := by
              rw [lowerZ_id_eq hMA, hB_decomp, hL2_eq]; simp only [map_mul, eval_C, eval_X]
              rw [show (a ∘ lowerInitSub 2) (w3Sub 0) = a e_s by change a (lowerInitSub 2 (w3Sub 0)) = _; congr 1; decide]
              exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hk has) hL2_A0))
                (by have h2 := hAm 2; rw [lowerA4_eq_rename_topASub hMA, eval_rename] at h2; rwa [hL2_eq] at h2)
            have hU1_A0 : eval (upperProf P (update a er t) 1) A₀ ≠ 0 := by
              rw [hA0_eq, map_mul, map_mul, eval_X, eval_X, upperProf_of_lt P _ 1 w23SubB (by decide),
                show upperProf P (update a er t) 1 (w3Sub 1) = lowerZ P id (update a er t) 2 by
                  simpa [show upSlot 1 2 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 1) (m := 2) (by decide)]
              rw [show (⟨Fin.insertNth 1 true w23SubB.1, _⟩ : InitialVertex 4) = e_s from Subtype.ext (by dsimp only; decide),
                Function.update_of_ne her_ne_es.symm]
              exact mul_ne_zero (mul_ne_zero has hZ2ne) hU1_11
            have hUr_t : eval (upperProf P (update a er t) r) A₀ ≠ 0 := by
              rw [hUr_ind_er a A₀ hA₀_y0 t]; exact hUr_A0
            simp only [P_u, map_mul, map_prod] at hev
            rw [eval_clearedUpperEval r hA₀_deg _ (fun j _ ↦ hAm j), eval_clearedUpperEval 1 hA₀_deg _ (fun j _ ↦ hAm j)] at hev
            have hP : (∏ m : Fin 5, eval (update a er t) (lowerA4 (polyFn P) m)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAm m
            have hPe (r' : Fin 5) : (∏ j ∈ Finset.univ.erase r', eval (update a er t) (lowerA4 (polyFn P) j)) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAm j
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero hP hB0m) (mul_ne_zero (hPe r) hUr_t))
              (mul_ne_zero (hPe 1) hU1_A0) hev
          have hlin := lin_coeffs_eq_zero_outside (-FL2 * dF) (-(k / a a034 * FL2 + GL2) * dF + dG)
            (Polynomial.X * uniSlice e34 (update a er t₁) P_u * uniSlice e34 (update a er t₂) P_u)
            (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (hPu_ne t₁ (Or.inl rfl))) (hPu_ne t₂ (Or.inr rfl)))
            fun u hu ↦ by
              simp only [Polynomial.eval_mul, Polynomial.eval_X, uniSlice_eval] at hu
              have hu0 : u ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hu)
              have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
              have h2 := right_ne_zero_of_mul hu
              have hr234 : r = 2 ∨ r = 3 ∨ r = 4 := by rcases hr with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
              have hstep (t : K) (ht : t = t₁ ∨ t = t₂) (hPt : eval (update (update a er t) e34 u) P_u ≠ 0) :
                  eval (upperProf P (update (update a er t) e34 u) r) A₁ /
                    eval (upperProf P (update (update a er t) e34 u) r) A₀ = -((k / a a034 + 1 / u) * FL2 + GL2) *
                    (eval (upperProf P (update a er t) 1) A₁01 / eval (upperProf P (update a er t) 1) A₀11) +
                  eval (upperProf P (update a er t) 1) A₁11 / eval (upperProf P (update a er t) 1) A₀11 := by
                simp only [P_u, map_mul, map_prod] at hPt
                have hAm : ∀ m : Fin 5, eval (update (update a er t) e34 u) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
                  (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPt)))) m (Finset.mem_univ m)
                have hB0m := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPt))
                have hUrm : eval (upperProf P (update (update a er t) e34 u) r) A₀ ≠ 0 := by
                  have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul hPt)
                  rw [eval_clearedUpperEval r hA₀_deg _ (fun j _ ↦ hAm j)] at hcl; exact right_ne_zero_of_mul hcl
                have hU1m : eval (upperProf P (update (update a er t) e34 u) 1) A₀ ≠ 0 := by
                  have hcl := right_ne_zero_of_mul hPt
                  rw [eval_clearedUpperEval 1 hA₀_deg _ (fun j _ ↦ hAm j)] at hcl; exact right_ne_zero_of_mul hcl
                have h1r := hU1_Ur (update (update a er t) e34 u) hB0m hAm r hr234
                have hdiv : eval (upperProf P (update (update a er t) e34 u) r) A₁ /
                    eval (upperProf P (update (update a er t) e34 u) r) A₀ = eval (upperProf P (update (update a er t) e34 u) 1) A₁ /
                    eval (upperProf P (update (update a er t) e34 u) 1) A₀ := by
                  field_simp [hUrm, hU1m]; linear_combination -h1r
                have hL2_eq : update (update a er t) e34 u ∘ lowerInitSub 2 = update (a ∘ lowerInitSub 2) w23SubB u := by
                  have h2e : e34 = lowerInitSub 2 w23SubB := by decide
                  funext v; dsimp only [Function.comp_apply]; by_cases hv : v = w23SubB
                  · subst hv; rw [← h2e, update_self, update_self]
                  · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 2 (h'.trans h2e))),
                      Function.update_of_ne (edgeY5_not_in_lower hr0 (by decide) hr2 v)]; rfl
                have hL2_A0 : eval (update (update a er t) e34 u ∘ lowerInitSub 2) A₀ ≠ 0 := by
                  rw [hL2_eq, hA0_eq, map_mul, map_mul, eval_X, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w23SubB),
                    eval_update_of_notMem hnvA0.2.2.2.2.2]
                  rw [show (a ∘ lowerInitSub 2) (w3Sub 1) = a a034 by change a (lowerInitSub 2 (w3Sub 1)) = _; congr 1; decide]
                  exact mul_ne_zero (mul_ne_zero hu0 ha034) hL2_11
                rw [hdiv, hF_eval_U1 _ hAm hL2_A0
                    (by rw [hU012_ind_e34 1 (Or.inr (Or.inl rfl)) (update a er t) A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u]; exact (ht_ok t ht).2.2)
                    (by rw [Function.update_of_ne (by decide : e_s ≠ e34), Function.update_of_ne her_ne_es.symm]; exact has),
                  hF_eval_L _ 2 (Or.inr (Or.inr rfl))
                    (by rw [hL2_eq, eval_update_of_notMem hnvA0.2.2.2.2.2]; exact hL2_11)
                    (by simp [hu0]) (by rw [show lowerInitSub 2 (w3Sub 1) = a034 by decide,
                      Function.update_of_ne (by decide : a034 ≠ e34), Function.update_of_ne her_ne_a034.symm]; exact ha034)]
                rw [hL2_eq, eval_update_of_notMem hnvA1.2.2.1.2.2,
                  eval_update_of_notMem hnvA0.2.2.2.2.2, eval_update_of_notMem hnvA1.2.2.2.2.2]
                simp only [update_self, show lowerInitSub 2 (w3Sub 1) = a034 by decide,
                  Function.update_of_ne (by decide : a034 ≠ e34), Function.update_of_ne her_ne_a034.symm,
                  hU012_ind_e34 1 (Or.inr (Or.inl rfl)) (update a er t) A₁01 hnvA1.2.2.1.1 hnvA1.2.2.1.2.1 u,
                  hU012_ind_e34 1 (Or.inr (Or.inl rfl)) (update a er t) A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 u,
                  hU012_ind_e34 1 (Or.inr (Or.inl rfl)) (update a er t) A₁11 hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 u]
                dsimp only [FL2, GL2]
              have hs1 := hstep t₁ (Or.inl rfl) h1
              have hs2 := hstep t₂ (Or.inr rfl) h2
              have hcomm (t : K) : update (update a er t) e34 u = update (update a e34 u) er t := update_comm her_ne_e34 t u a
              rw [hcomm t₁, hUr_ind_er (update a e34 u) A₁ hA₁_y0 t₁, hUr_ind_er (update a e34 u) A₀ hA₀_y0 t₁] at hs1
              rw [hcomm t₂, hUr_ind_er (update a e34 u) A₁ hA₁_y0 t₂, hUr_ind_er (update a e34 u) A₀ hA₀_y0 t₂] at hs2
              have hdiff : u * (-((k / a a034 + 1 / u) * FL2 + GL2) * dF + dG) = 0 := by
                dsimp only [dF, dG, FL2, GL2]; linear_combination u * (hs2 - hs1)
              have hinv : u * (1 / u) = 1 := mul_one_div_cancel hu0
              linear_combination hdiff + FL2 * dF * hinv
          have hFL2_ne : FL2 ≠ 0 := div_ne_zero hL2_101 hL2_11
          exact sub_eq_zero.mp ((mul_eq_zero.mp hlin.1).resolve_left (neg_ne_zero.mpr hFL2_ne))
        -- Step 3D: Split on `C k * A₁01 = A₀11`!
        by_cases hkF : C k * A₁01 = A₀11
        · refine ⟨k⁻¹, ?_⟩
          have h1 := congrArg (fun p ↦ C k⁻¹ * p) hkF
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hk, map_one, one_mul] at h1; exact h1
        · -- `A₀11 - C k * A₁01 ≠ 0`: from `hF_master` + `hF_ind_edge0r` (`r = 3, 4`),
          -- `pairWronskian A₁01 A₀11 (w3Sub 2) = 0` and `pairWronskian A₁01 A₀11 (w3Sub 3) = 0`!
          have h1mkF_ne : A₀11 - C k * A₁01 ≠ 0 := fun h0 ↦ hkF (sub_eq_zero.mp h0).symm
          have hW_F_23 (r : Fin 5) (hr : r = 3 ∨ r = 4) (hr0 : (0 : Fin 5) ≠ r)
              (y_j : NonTop4) (hyj : lowerInitSub 0 y_j = edgeY5 0 r hr0) :
              pairWronskian A₁01 A₀11 y_j = 0 := by
            let er := edgeY5 0 r hr0
            let Hw : MvPolynomial (InitialVertex 4) K := (∏ m : Fin 5, lowerA4 (polyFn P) m) * lowerB4 (polyFn P) 0 *
                X e_t * X e_s * X a034 * X e34 * rename (lowerInitSub 0) A₀11 * rename (lowerInitSub 1) A₀11 *
                rename (lowerInitSub 2) A₀11 * rename (lowerInitSub 2) A₁01 * rename (lowerInitSub 2) (A₀11 - C k * A₁01) *
                clearedUpperEval P 0 A₀11 * clearedUpperEval P 1 A₀11 * clearedUpperEval P 2 A₀11 * clearedUpperEval P r A₀
            have hB0ne : lowerB4 (polyFn P) 0 ≠ 0 := by
              rw [lowerB4_eq_rename_topBSub hMA]; exact hren_ne 0 (by rw [hB_decomp]; exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hk) (X_ne_zero _)) hA₀_ne)
            have hHw_ne : Hw ≠ 0 := by
              refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero (mul_ne_zero
                  (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
                    rw [lowerA4_eq_rename_topASub hMA]; exact hren_ne m (topASub_ne_zero_of_allDeg h))
                  hB0ne) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
                  (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
                  (hren_ne 0 hA011_ne)) (hren_ne 1 hA011_ne))
                  (hren_ne 2 hA011_ne)) (hren_ne 2 hA101_ne))
                  (hren_ne 2 h1mkF_ne))
                  (clearedUpperEval_ne_zero h 0 hA011_deg hA011_ne))
                  (clearedUpperEval_ne_zero h 1 hA011_deg hA011_ne))
                  (clearedUpperEval_ne_zero h 2 hA011_deg hA011_ne))
                  (clearedUpperEval_ne_zero h r hA₀_deg hA₀_ne)
            refine MvPolynomial.rename_injective (lowerInitSub 0) (lowerInitSub_injective 0) ?_
            rw [map_zero]
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Hw) hHw_ne fun a ha ↦ ?_
            have hP_er_ne : uniSlice er a Hw ≠ 0 := by
              intro h0
              have hev := congrArg (fun p : Polynomial K ↦ p.eval (a er)) h0
              rw [Polynomial.eval_zero, uniSlice_eval, update_eq_self] at hev; exact ha hev
            obtain ⟨t₁, t₂, htne, ht1, ht2⟩ : ∃ t₁ t₂ : K, t₁ ≠ t₂ ∧ eval (update a er t₁) Hw ≠ 0 ∧ eval (update a er t₂) Hw ≠ 0 := by
              have hex {q : Polynomial K} (hq : q ≠ 0) : ∃ t : K, q.eval t ≠ 0 := by
                by_contra hall; push Not at hall
                exact hq (poly_eq_zero_of_eval_zero_outside q 1 one_ne_zero fun t _ ↦ hall t)
              obtain ⟨t₁, ht1⟩ := hex hP_er_ne
              obtain ⟨t₂, ht2⟩ := hex (mul_ne_zero (Polynomial.X_sub_C_ne_zero t₁) hP_er_ne)
              rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht2
              rw [uniSlice_eval] at ht1
              have ht2' : eval (update a er t₂) Hw ≠ 0 := by simpa [uniSlice_eval] using right_ne_zero_of_mul ht2
              exact ⟨t₁, t₂, (sub_ne_zero.mp (left_ne_zero_of_mul ht2)).symm, ht1, ht2'⟩
            have hparse (b : InitialData 4 K) (hb : eval b Hw ≠ 0) :
                (∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0) ∧ eval b (lowerB4 (polyFn P) 0) ≠ 0 ∧
                b e_t ≠ 0 ∧ b e_s ≠ 0 ∧ b a034 ≠ 0 ∧ b e34 ≠ 0 ∧ eval (b ∘ lowerInitSub 0) A₀11 ≠ 0 ∧ eval (b ∘ lowerInitSub 1) A₀11 ≠ 0 ∧
                eval (b ∘ lowerInitSub 2) A₀11 ≠ 0 ∧ eval (b ∘ lowerInitSub 2) A₁01 ≠ 0 ∧
                eval (b ∘ lowerInitSub 2) (A₀11 - C k * A₁01) ≠ 0 ∧ eval (upperProf P b 0) A₀11 ≠ 0 ∧ eval (upperProf P b 1) A₀11 ≠ 0 ∧
                eval (upperProf P b 2) A₀11 ≠ 0 ∧ eval (upperProf P b r) A₀ ≠ 0 := by
              simp only [Hw, map_mul, map_prod, eval_rename, eval_X] at hb
              have hA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
                (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
                  (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
                  (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))))))))))))))) m (Finset.mem_univ m)
              refine ⟨hA,
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))))))))))))),
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)))))))))))),
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))))))))))),
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)))))))))),
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))))))))),
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)))))))),
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))))))),
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)))))),
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))))),
                right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)))),
                by have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb)))
                   rw [eval_clearedUpperEval 0 hA011_deg b (fun j _ ↦ hA j)] at hcl; exact right_ne_zero_of_mul hcl,
                by have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hb))
                   rw [eval_clearedUpperEval 1 hA011_deg b (fun j _ ↦ hA j)] at hcl; exact right_ne_zero_of_mul hcl,
                by have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul hb)
                   rw [eval_clearedUpperEval 2 hA011_deg b (fun j _ ↦ hA j)] at hcl; exact right_ne_zero_of_mul hcl,
                by have hcl := right_ne_zero_of_mul hb
                   rw [eval_clearedUpperEval r hA₀_deg b (fun j _ ↦ hA j)] at hcl; exact right_ne_zero_of_mul hcl⟩
            obtain ⟨_, _, _, has, ha034, ha34, _, _, hL2_11, hL2_101, hL2_1mk, _, _, _, hUr_0⟩ := hparse a ha
            obtain ⟨hA1, hB1, ht1_t, ht1_s, ht1_034, ht1_34, ht1_L0, ht1_L1, ht1_L2, _, _, ht1_U0, ht1_U1, ht1_U2, _⟩ := hparse _ ht1
            obtain ⟨hA2, hB2, ht2_t, ht2_s, ht2_034, ht2_34, ht2_L0, ht2_L1, ht2_L2, _, _, ht2_U0, ht2_U1, ht2_U2, _⟩ := hparse _ ht2
            have hm1 := hF_master (update a er t₁) hA1 ht1_t ht1_s ht1_034 ht1_34 ht1_L0 ht1_L1 ht1_L2 ht1_U0 ht1_U1 ht1_U2
            have hm2 := hF_master (update a er t₂) hA2 ht2_t ht2_s ht2_034 ht2_34 ht2_L0 ht2_L1 ht2_L2 ht2_U0 ht2_U1 ht2_U2
            have hF1_eq := hF_ind_edge0r r hr a t₁ t₂ hr0 hL2_11 hL2_101 has ha034 ha34 hUr_0 (fun t ht ↦ by
              rcases ht with rfl | rfl; exact ⟨hA1, hB1, ht1_U1⟩; exact ⟨hA2, hB2, ht2_U1⟩)
            have hr1 : (1 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
            have hr2 : (2 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
            have hL1_ind (t : K) : update a er t ∘ lowerInitSub 1 = a ∘ lowerInitSub 1 :=
              comp_update_lowerInitSub_of_edgeY5 hr0 (by decide) hr1 a t
            have hL2_ind (t : K) : update a er t ∘ lowerInitSub 2 = a ∘ lowerInitSub 2 :=
              comp_update_lowerInitSub_of_edgeY5 hr0 (by decide) hr2 a t
            rw [hL1_ind t₁, hL2_ind t₁] at hm1
            rw [hL1_ind t₂, hL2_ind t₂] at hm2
            have h1mk_ne : 1 - k * (eval (a ∘ lowerInitSub 2) A₁01 / eval (a ∘ lowerInitSub 2) A₀11) ≠ 0 := by
              intro h0; apply hL2_1mk; simp only [map_sub, map_mul, eval_C]
              field_simp [hL2_11] at h0; linear_combination h0
            have hFL0_eq : eval (update a er t₁ ∘ lowerInitSub 0) A₁01 / eval (update a er t₁ ∘ lowerInitSub 0) A₀11 =
                eval (update a er t₂ ∘ lowerInitSub 0) A₁01 / eval (update a er t₂ ∘ lowerInitSub 0) A₀11 := by
              have hmul : (1 - k * (eval (a ∘ lowerInitSub 2) A₁01 / eval (a ∘ lowerInitSub 2) A₀11)) *
                  (eval (update a er t₁ ∘ lowerInitSub 0) A₁01 / eval (update a er t₁ ∘ lowerInitSub 0) A₀11 -
                    eval (update a er t₂ ∘ lowerInitSub 0) A₁01 / eval (update a er t₂ ∘ lowerInitSub 0) A₀11) = 0 := by
                linear_combination hm1 - hm2 - k * (eval (a ∘ lowerInitSub 2) A₁01 / eval (a ∘ lowerInitSub 2) A₀11) * hF1_eq
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1mk_ne)
            have hL0_upd (t : K) : update a er t ∘ lowerInitSub 0 = update (a ∘ lowerInitSub 0) y_j t := by
              funext v; dsimp only [Function.comp_apply]; by_cases hv : v = y_j
              · subst hv; rw [hyj, update_self, update_self]
              · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 0 (h'.trans hyj.symm)))]; rfl
            rw [hL0_upd t₁] at hFL0_eq ht1_L0; rw [hL0_upd t₂] at hFL0_eq ht2_L0
            have hcross : eval (update (a ∘ lowerInitSub 0) y_j t₁) A₁01 * eval (update (a ∘ lowerInitSub 0) y_j t₂) A₀11 =
                eval (update (a ∘ lowerInitSub 0) y_j t₂) A₁01 * eval (update (a ∘ lowerInitSub 0) y_j t₁) A₀11 := by
              field_simp [ht1_L0, ht2_L0] at hFL0_eq; linear_combination hFL0_eq
            rw [eval_rename]
            exact eval_pairWronskian_eq_zero_of_two_points (hA101_deg y_j) (hA011_deg y_j)
              (a ∘ lowerInitSub 0) htne hcross
          have hW_F_all_y : ∀ j : Fin 4, pairWronskian A₁01 A₀11 (w3Sub j) = 0 := by
            intro j; fin_cases j
            · change pairWronskian A₁01 A₀11 (w3Sub 0) = 0
              rw [pairWronskian, pderiv_eq_zero_of_notMem_vars hnvA1.2.2.1.1, pderiv_eq_zero_of_notMem_vars hnvA0.2.2.2.1]; ring
            · change pairWronskian A₁01 A₀11 (w3Sub 1) = 0
              rw [pairWronskian, pderiv_eq_zero_of_notMem_vars hnvA1.2.2.1.2.1, pderiv_eq_zero_of_notMem_vars hnvA0.2.2.2.2.1]; ring
            · exact hW_F_23 3 (Or.inl rfl) (by decide) (w3Sub 2) (by decide)
            · exact hW_F_23 4 (Or.inr rfl) (by decide) (w3Sub 3) (by decide)
          -- Now `F` has zero Wronskian in all 4 `y_j`, so `F(U₀) = F(L₀)` compares disjoint bit-0-true vs bit-0-false!
          obtain ⟨g₀, hg₀⟩ : ∃ g₀ : NonTop4 → K, eval g₀ A₀11 ≠ 0 := by
            by_contra hall; push Not at hall
            exact hA011_ne (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
              one_ne_zero fun g _ ↦ hall g)
          let substY (Q : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K := aeval (fun u : NonTop4 ↦
              if u = w3Sub 0 then C (g₀ (w3Sub 0))
              else if u = w3Sub 1 then C (g₀ (w3Sub 1))
              else if u = w3Sub 2 then C (g₀ (w3Sub 2))
              else if u = w3Sub 3 then C (g₀ (w3Sub 3))
              else X u) Q
          let Fy := substY A₁01; let Gy := substY A₀11
          have hsub_deg (Q : MvPolynomial NonTop4 K) (v : NonTop4) : (substY Q).degreeOf v ≤ Q.degreeOf v :=
            degreeOf_aeval_constOrX_le _ (fun u ↦ by split_ifs <;> simp) Q v
          have hFy_deg : ∀ v, Fy.degreeOf v ≤ 1 := fun v ↦ (hsub_deg A₁01 v).trans (hA101_deg v)
          have hGy_deg : ∀ v, Gy.degreeOf v ≤ 1 := fun v ↦ (hsub_deg A₀11 v).trans (hA011_deg v)
          have hvars_sY (Q : MvPolynomial NonTop4 K) :
              ∀ u ∈ (substY Q).vars, u ≠ w3Sub 0 ∧ u ≠ w3Sub 1 ∧ u ≠ w3Sub 2 ∧ u ≠ w3Sub 3 := by
            intro u hu; have hmv := vars_aeval_sub _ Q hu; simp only [Finset.mem_biUnion] at hmv
            obtain ⟨w, _, huw⟩ := hmv; split_ifs at huw with h0 h1 h2 h3
            · rw [MvPolynomial.vars_C] at huw; exact absurd huw (Finset.notMem_empty _)
            · rw [MvPolynomial.vars_C] at huw; exact absurd huw (Finset.notMem_empty _)
            · rw [MvPolynomial.vars_C] at huw; exact absurd huw (Finset.notMem_empty _)
            · rw [MvPolynomial.vars_C] at huw; exact absurd huw (Finset.notMem_empty _)
            · rw [MvPolynomial.vars_X, Finset.mem_singleton] at huw; subst huw; exact ⟨h0, h1, h2, h3⟩
          have hw_sY (Q : MvPolynomial NonTop4 K) {u : NonTop4} (hu : u ∈ (substY Q).vars) :
              Cube.weight (Fin.insertNth 0 true u.1) < 4 := by
            obtain ⟨h0, h1, h2, h3⟩ := hvars_sY Q u hu; by_contra hge
            obtain ⟨heq_u, _⟩ := eq_upSlot_of_not_lt 0 u hge
            have h4 := upSlot_mem_w3Sub 0 (missCoord (Fin.insertNth 0 true u.1)); rw [← heq_u] at h4
            rcases h4 with h4 | h4 | h4 | h4; exact h0 h4; exact h1 h4; exact h2 h4; exact h3 h4
          have hFyGy_rel : Fy * A₀11 = Gy * A₁01 ∧ Gy ≠ 0 := by
            have hev_s (Q : MvPolynomial NonTop4 K) (g : NonTop4 → K) :
                eval g (substY Q) = eval (update (update (update (update g (w3Sub 3) (g₀ (w3Sub 3))) (w3Sub 2) (g₀ (w3Sub 2)))
                    (w3Sub 1) (g₀ (w3Sub 1))) (w3Sub 0) (g₀ (w3Sub 0))) Q := by
              unfold substY; rw [eval_aeval_eq]
              refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun u ↦ ?_)
              by_cases h0 : u = w3Sub 0
              · subst h0; simp
              · by_cases h1 : u = w3Sub 1
                · subst h1; simp [show w3Sub 1 ≠ w3Sub 0 by decide]
                · by_cases h2 : u = w3Sub 2
                  · subst h2; simp [show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 1 by decide]
                  · by_cases h3 : u = w3Sub 3
                    · subst h3; simp [show w3Sub 3 ≠ w3Sub 0 by decide, show w3Sub 3 ≠ w3Sub 1 by decide, show w3Sub 3 ≠ w3Sub 2 by decide]
                    · simp [h0, h1, h2, h3, update_of_ne]
            have hGy_ne : Gy ≠ 0 := fun h0 ↦ hg₀ (by
              have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, hev_s] at hev; simpa [update_eq_self] using hev)
            refine ⟨?_, hGy_ne⟩
            let B1 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) A₀11
            let B2 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 2 then C (g₀ (w3Sub 2)) else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) A₀11
            let B3 : MvPolynomial NonTop4 K := aeval (fun u ↦ if u = w3Sub 1 then C (g₀ (w3Sub 1)) else if u = w3Sub 2 then C (g₀ (w3Sub 2)) else if u = w3Sub 3 then C (g₀ (w3Sub 3)) else X u) A₀11
            have hB1 : B1 ≠ 0 := fun h0 ↦ hg₀ (by have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev; convert hev using 3; funext u; split_ifs with hu <;> simp [hu])
            have hB2 : B2 ≠ 0 := fun h0 ↦ hg₀ (by
              have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev; convert hev using 3; funext u
              by_cases h2u : u = w3Sub 2
              · subst h2u; simp
              · by_cases h3u : u = w3Sub 3
                · subst h3u; simp [h2u]
                · simp [h2u, h3u])
            have hB3 : B3 ≠ 0 := fun h0 ↦ hg₀ (by
              have hev := congrArg (MvPolynomial.eval g₀) h0; rw [map_zero, eval_aeval_eq] at hev; convert hev using 3; funext u
              by_cases h1u : u = w3Sub 1
              · subst h1u; simp
              · by_cases h2u : u = w3Sub 2
                · subst h2u; simp [h1u]
                · by_cases h3u : u = w3Sub 3
                  · subst h3u; simp [h1u, h2u]
                  · simp [h1u, h2u, h3u])
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := B1 * B2 * B3) (mul_ne_zero (mul_ne_zero hB1 hB2) hB3) fun g hnz ↦ ?_)
            rw [map_mul, map_mul] at hnz
            let g1 := update g (w3Sub 3) (g₀ (w3Sub 3))
            let g2 := update g1 (w3Sub 2) (g₀ (w3Sub 2))
            let g3 := update g2 (w3Sub 1) (g₀ (w3Sub 1))
            have hne1 : eval g1 A₀11 ≠ 0 := by have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h1; convert h1 using 3; funext u; by_cases hu : u = w3Sub 3 <;> simp [g1, hu, update_of_ne]
            have hne2 : eval g2 A₀11 ≠ 0 := by
              have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz); rw [eval_aeval_eq] at h2; convert h2 using 3; funext u
              by_cases h2u : u = w3Sub 2
              · subst h2u; simp [g2, g1]
              · by_cases h3u : u = w3Sub 3
                · subst h3u; simp [g2, g1, show w3Sub 3 ≠ w3Sub 2 by decide]
                · simp [g2, g1, h2u, h3u, update_of_ne]
            have hne3 : eval g3 A₀11 ≠ 0 := by
              have h3 := right_ne_zero_of_mul hnz; rw [eval_aeval_eq] at h3; convert h3 using 3; funext u
              by_cases h1u : u = w3Sub 1
              · subst h1u; simp [g3, g2, g1]
              · by_cases h2u : u = w3Sub 2
                · subst h2u; simp [g3, g2, g1, show w3Sub 2 ≠ w3Sub 1 by decide]
                · by_cases h3u : u = w3Sub 3
                  · subst h3u; simp [g3, g2, g1, show w3Sub 3 ≠ w3Sub 1 by decide, show w3Sub 3 ≠ w3Sub 2 by decide]
                  · simp [g3, g2, g1, h1u, h2u, h3u, update_of_ne]
            have hc1 := cross_update_of_pairWronskian_zero (hA101_deg (w3Sub 3)) (hA011_deg (w3Sub 3)) (hW_F_all_y 3) g (g₀ (w3Sub 3))
            have hc2 := cross_update_of_pairWronskian_zero (hA101_deg (w3Sub 2)) (hA011_deg (w3Sub 2)) (hW_F_all_y 2) g1 (g₀ (w3Sub 2))
            have hc3 := cross_update_of_pairWronskian_zero (hA101_deg (w3Sub 1)) (hA011_deg (w3Sub 1)) (hW_F_all_y 1) g2 (g₀ (w3Sub 1))
            have hc4 := cross_update_of_pairWronskian_zero (hA101_deg (w3Sub 0)) (hA011_deg (w3Sub 0)) (hW_F_all_y 0) g3 (g₀ (w3Sub 0))
            have h12 : eval g2 A₁01 * eval g A₀11 = eval g2 A₀11 * eval g A₁01 := sub_eq_zero.mp ((mul_eq_zero.mp (show eval g1 A₀11 * (eval g2 A₁01 * eval g A₀11 - eval g2 A₀11 * eval g A₁01) = 0 by linear_combination eval g A₀11 * hc2 + eval g2 A₀11 * hc1)).resolve_left hne1)
            have h13 : eval g3 A₁01 * eval g A₀11 = eval g3 A₀11 * eval g A₁01 := sub_eq_zero.mp ((mul_eq_zero.mp (show eval g2 A₀11 * (eval g3 A₁01 * eval g A₀11 - eval g3 A₀11 * eval g A₁01) = 0 by linear_combination eval g A₀11 * hc3 + eval g3 A₀11 * h12)).resolve_left hne2)
            rw [map_sub, map_mul, map_mul, hev_s, hev_s]
            exact (mul_eq_zero.mp (show eval g3 A₀11 * (eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) A₁01 * eval g A₀11 - eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) A₀11 * eval g A₁01) = 0 by linear_combination eval g A₀11 * hc4 + eval (update g3 (w3Sub 0) (g₀ (w3Sub 0))) A₀11 * h13)).resolve_left hne3
          let dir0 (u : NonTop4) : InitialVertex 4 :=
            if hw : Cube.weight (Fin.insertNth 0 true u.1) < 4 then ⟨Fin.insertNth 0 true u.1, hw⟩ else ⟨fun _ ↦ false, by decide⟩
          have hdir_L0_eq : rename dir0 Fy * rename (lowerInitSub 0) Gy = rename dir0 Gy * rename (lowerInitSub 0) Fy := by
            let H0 : MvPolynomial (InitialVertex 4) K := (∏ m : Fin 5, lowerA4 (polyFn P) m) * X e_t * X e_s * X a034 * X e34 *
                rename (lowerInitSub 0) A₀11 * rename (lowerInitSub 1) A₀11 * rename (lowerInitSub 2) A₀11 *
                clearedUpperEval P 0 A₀11 * clearedUpperEval P 2 A₀
            have hH0_ne : H0 ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by rw [lowerA4_eq_rename_topASub hMA]; exact hren_ne m (topASub_ne_zero_of_allDeg h))
                (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
                (hren_ne 0 hA011_ne)) (hren_ne 1 hA011_ne)) (hren_ne 2 hA011_ne))
                (clearedUpperEval_ne_zero h 0 hA011_deg hA011_ne)) (clearedUpperEval_ne_zero h 2 hA₀_deg hA₀_ne)
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := H0) hH0_ne fun a ha ↦ ?_)
            simp only [H0, map_mul, map_prod, eval_rename, eval_X] at ha
            have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
              (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
                (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))))) m (Finset.mem_univ m)
            have hat := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
            have has := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
            have ha034 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
            have ha34 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
            have hL0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
            have hL1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
            have hL2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
            have hU0 : eval (upperProf P a 0) A₀11 ≠ 0 := by
              have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha); rw [eval_clearedUpperEval 0 hA011_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
            have hU2 : eval (upperProf P a 2) A₀ ≠ 0 := by
              have hcl := right_ne_zero_of_mul ha; rw [eval_clearedUpperEval 2 hA₀_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
            have hcr := hF_U0_L0 a haA hat has ha034 ha34 hL0 hL1 hL2 hU0 hU2
            have hev_dir0 (Q : MvPolynomial NonTop4 K) : eval a (rename dir0 (substY Q)) = eval (upperProf P a 0) (substY Q) := by
              rw [eval_rename]; refine eval_congr_vars fun u hu ↦ ?_
              have hw := hw_sY Q hu; dsimp only [Function.comp_apply, dir0]
              rw [dite_eq_left hw, upperProf_of_lt P a 0 u hw]
            have he1 := congrArg (MvPolynomial.eval (upperProf P a 0)) hFyGy_rel.1
            have he2 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hFyGy_rel.1
            rw [map_mul, map_mul] at he1 he2
            rw [map_sub, map_mul, map_mul, hev_dir0 A₁01, hev_dir0 A₀11, eval_rename, eval_rename]
            have hfac : eval (upperProf P a 0) A₀11 * eval (a ∘ lowerInitSub 0) A₀11 *
                (eval (upperProf P a 0) Fy * eval (a ∘ lowerInitSub 0) Gy - eval (upperProf P a 0) Gy * eval (a ∘ lowerInitSub 0) Fy) = 0 := by
              linear_combination eval (a ∘ lowerInitSub 0) Gy * eval (a ∘ lowerInitSub 0) A₀11 * he1 -
                eval (upperProf P a 0) Gy * eval (upperProf P a 0) A₀11 * he2 +
                eval (upperProf P a 0) Gy * eval (a ∘ lowerInitSub 0) Gy * hcr
            exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hU0 hL0)
          have hW_FyGy : ∀ u : NonTop4, pairWronskian Fy Gy u = 0 := by
            intro u
            by_cases hu : u ∈ Fy.vars ∨ u ∈ Gy.vars
            · have hw : Cube.weight (Fin.insertNth 0 true u.1) < 4 := by
                rcases hu with hu | hu; exact hw_sY A₁01 hu; exact hw_sY A₀11 hu
              let e : InitialVertex 4 := ⟨Fin.insertNth 0 true u.1, hw⟩
              have he_not_L0 : e ∉ (rename (lowerInitSub 0) Fy).vars ∧ e ∉ (rename (lowerInitSub 0) Gy).vars := by
                have hnot (Q : MvPolynomial NonTop4 K) : e ∉ (rename (lowerInitSub 0) Q).vars := fun hmem ↦ by
                  obtain ⟨v, _, hve⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename (lowerInitSub 0) Q hmem)
                  have hbit := congrArg (fun w : InitialVertex 4 ↦ w.1 0) hve
                  simp only [lowerInitSub, Fin.insertNth_apply_same, e] at hbit; exact Bool.noConfusion hbit
                exact ⟨hnot Fy, hnot Gy⟩
              have hren_L0_ne : rename (lowerInitSub 0) Gy ≠ 0 := hren_ne 0 hFyGy_rel.2
              have hdeg_ren (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
                  (hQsub : ∀ v ∈ Q.vars, Cube.weight (Fin.insertNth 0 true v.1) < 4) : (rename dir0 Q).degreeOf e ≤ 1 := by
                have h1 : (rename dir0 Q).degreeOf e ≤ ∑ v ∈ Q.vars.filter (fun v ↦ dir0 v = e), Q.degreeOf v := by
                  classical
                  rw [degreeOf_eq_sup]; refine Finset.sup_le fun m hm ↦ ?_
                  have hc := mem_support_iff.mp hm
                  have hsum : rename dir0 Q = ∑ d ∈ Q.support, rename dir0 (monomial d (Q.coeff d)) := by
                    conv_lhs => rw [Q.as_sum, map_sum]
                  rw [hsum, coeff_sum] at hc; obtain ⟨d, hd, hcd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
                  rw [rename_monomial, coeff_monomial] at hcd; split_ifs at hcd with hdm
                  · subst hdm
                    have hmd : (Finsupp.mapDomain dir0 d) e = ∑ v ∈ d.support.filter (fun v ↦ dir0 v = e), d v := by
                      rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply, Finset.sum_filter]
                      refine Finset.sum_congr rfl fun v _ ↦ ?_
                      rw [Finsupp.single_apply]
                    rw [hmd]
                    have hsub : d.support.filter (fun v ↦ dir0 v = e) ⊆ Q.vars.filter (fun v ↦ dir0 v = e) :=
                      Finset.filter_subset_filter _ fun v hv ↦ (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨d, hd, hv⟩
                    exact (Finset.sum_le_sum_of_subset hsub).trans (Finset.sum_le_sum fun v _ ↦ monomial_le_degreeOf v hd)
                  · exact absurd rfl hcd
                refine h1.trans ?_
                have hcard : (Q.vars.filter (fun v ↦ dir0 v = e)).card ≤ 1 := by
                  refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
                  have h1' := (Finset.mem_filter.mp hv₁).2; have h2' := (Finset.mem_filter.mp hv₂).2
                  have hw1 := hQsub v₁ (Finset.mem_filter.mp hv₁).1; have hw2 := hQsub v₂ (Finset.mem_filter.mp hv₂).1
                  simp only [dir0, hw1, hw2, ↓reduceDIte] at h1' h2'
                  exact Subtype.ext (insertNth_bool_injective 0 true (congrArg Subtype.val (h1'.trans h2'.symm)))
                rcases (Q.vars.filter (fun v ↦ dir0 v = e)).eq_empty_or_nonempty with hemp | ⟨v₀, hv₀⟩
                · rw [hemp, Finset.sum_empty]; exact Nat.zero_le 1
                · have hsub : Q.vars.filter (fun v ↦ dir0 v = e) ⊆ {v₀} := fun v hv ↦
                    Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard v hv v₀ hv₀)
                  calc ∑ v ∈ Q.vars.filter (fun v ↦ dir0 v = e), Q.degreeOf v
                      ≤ ∑ v ∈ ({v₀} : Finset NonTop4), Q.degreeOf v := Finset.sum_le_sum_of_subset hsub
                    _ = Q.degreeOf v₀ := Finset.sum_singleton _ _
                    _ ≤ 1 := hQd v₀
              have hW_e : pairWronskian (rename dir0 Fy) (rename dir0 Gy) e = 0 := by
                refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := rename (lowerInitSub 0) Gy) hren_L0_ne fun a ha ↦ ?_
                have h1 := congrArg (MvPolynomial.eval (update a e 1)) hdir_L0_eq
                have h0 := congrArg (MvPolynomial.eval (update a e 0)) hdir_L0_eq
                rw [map_mul, map_mul, eval_update_of_notMem he_not_L0.1, eval_update_of_notMem he_not_L0.2] at h1 h0
                have hcross : eval (update a e 1) (rename dir0 Fy) * eval (update a e 0) (rename dir0 Gy) =
                    eval (update a e 0) (rename dir0 Fy) * eval (update a e 1) (rename dir0 Gy) := by
                  have hfac : eval a (rename (lowerInitSub 0) Gy) *
                      (eval (update a e 1) (rename dir0 Fy) * eval (update a e 0) (rename dir0 Gy) -
                        eval (update a e 0) (rename dir0 Fy) * eval (update a e 1) (rename dir0 Gy)) = 0 := by
                    linear_combination eval (update a e 0) (rename dir0 Gy) * h1 - eval (update a e 1) (rename dir0 Gy) * h0
                  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left ha)
                exact eval_pairWronskian_eq_zero_of_two_points (hdeg_ren Fy hFy_deg fun v hv ↦ hw_sY A₁01 hv)
                  (hdeg_ren Gy hGy_deg fun v hv ↦ hw_sY A₀11 hv) a one_ne_zero hcross
              -- Pull `pairWronskian (rename dir0 Fy) (rename dir0 Gy) e = 0` back to `pairWronskian Fy Gy u = 0`:
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
              let a : InitialData 4 K := fun w ↦ if h0 : w.1 0 = true then g ⟨Fin.removeNth 0 w.1, by
                intro htop; have hlt : Cube.weight w.1 < 4 := w.2
                have h4 : Cube.weight (Fin.removeNth 0 w.1) = 4 := by rw [htop]; decide
                have hsum : Cube.weight w.1 = Cube.weight (Fin.removeNth 0 w.1) + 1 := by
                  have hrec : w.1 = Fin.insertNth 0 true (Fin.removeNth 0 w.1) := by
                    funext i; refine Fin.cases ?_ (fun j ↦ ?_) i
                    · simp [h0]
                    · simp [Fin.tail]
                  conv_lhs => rw [hrec]
                  exact (by decide : ∀ x : Vertex 4, Cube.weight (Fin.insertNth 0 true x) = Cube.weight x + 1) _
                omega⟩ else 0
              have hev_a (Q : MvPolynomial NonTop4 K) (hQsub : ∀ v ∈ Q.vars, Cube.weight (Fin.insertNth 0 true v.1) < 4)
                  (t : K) : eval (update a e t) (rename dir0 Q) = eval (update g u t) Q := by
                rw [eval_rename]; refine eval_congr_vars fun v hv ↦ ?_
                have hwv := hQsub v hv; dsimp only [Function.comp_apply, dir0]; rw [dite_eq_left hwv]
                by_cases hvu : v = u
                · subst hvu; rw [update_self, update_self]
                · have hne : (⟨Fin.insertNth 0 true v.1, hwv⟩ : InitialVertex 4) ≠ e := fun heq ↦
                    hvu (Subtype.ext (insertNth_bool_injective 0 true (congrArg Subtype.val heq)))
                  rw [Function.update_of_ne hne, Function.update_of_ne hvu]
                  simp only [a, Fin.insertNth_apply_same, ↓reduceDIte]
                  congr 1
              have hevW := congrArg (MvPolynomial.eval a) hW_e
              rw [map_zero] at hevW
              have h1 := eval_update_linear (hFy_deg u) g 1; have h0 := eval_update_linear (hFy_deg u) g 0
              have k1 := eval_update_linear (hGy_deg u) g 1; have k0 := eval_update_linear (hGy_deg u) g 0
              have hW_cross : eval (update g u 1) Fy * eval (update g u 0) Gy = eval (update g u 0) Fy * eval (update g u 1) Gy := by
                rw [← hev_a Fy (fun v hv ↦ hw_sY A₁01 hv) 1, ← hev_a Fy (fun v hv ↦ hw_sY A₁01 hv) 0,
                  ← hev_a Gy (fun v hv ↦ hw_sY A₀11 hv) 1, ← hev_a Gy (fun v hv ↦ hw_sY A₀11 hv) 0]
                have hcr_a := cross_update_of_pairWronskian_zero
                  (hdeg_ren Fy hFy_deg fun v hv ↦ hw_sY A₁01 hv)
                  (hdeg_ren Gy hGy_deg fun v hv ↦ hw_sY A₀11 hv)
                  hW_e (update a e 0) 1
                rw [update_idem] at hcr_a; linear_combination hcr_a
              exact eval_pairWronskian_eq_zero_of_two_points (hFy_deg u) (hGy_deg u) g one_ne_zero hW_cross
            · push Not at hu
              simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hu.1, pderiv_eq_zero_of_notMem_vars hu.2]
          obtain ⟨c, hc⟩ := ratio_const_of_all_pairWronskian_zero hFy_deg hGy_deg hFyGy_rel.2 hW_FyGy
          refine ⟨c, ?_⟩
          have h1 := hFyGy_rel.1; rw [hc] at h1
          have hfac : Gy * (C c * A₀11 - A₁01) = 0 := by linear_combination h1
          exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hFyGy_rel.2)).symm
      · -- Subcase 4: `A₀01 ≠ 0`!
        -- `A₀ = (k w₂₃ + y₁) A₀01 + w₂₃ y₁ A₀11`, `A₁ = (k w₂₃ + y₁) A₁01 + w₂₃ y₁ A₁11`.
        -- Vary `s = e_s` in `U₀` vs `U₂` (`f(s) = f(0)`), then vary `u = a034` to `u = 0` to get
        -- `A₀01 * A₁11 = A₀11 * A₁01`, hence `A₁ * A₀01 = A₀ * A₁01` -> `hkill_via_ratio A₁01 A₀01`!
        have hA0_eq : A₀ = (C k * X w23SubB + X (w3Sub 1)) * A₀01 + X w23SubB * X (w3Sub 1) * A₀11 := by
          have h1 := hQ_decomp A₀ hA₀_deg
          change A₀ = A₀00 + X w23SubB * A₀10 + X (w3Sub 1) * A₀01 + X w23SubB * X (w3Sub 1) * A₀11 at h1
          rw [hA000, hA010_eq] at h1; linear_combination h1
        have hA1_eq : A₁ = (C k * X w23SubB + X (w3Sub 1)) * A₁01 + X w23SubB * X (w3Sub 1) * A₁11 := by
          have h1 := hQ_decomp A₁ hA₁_deg
          change A₁ = A₁00 + X w23SubB * A₁10 + X (w3Sub 1) * A₁01 + X w23SubB * X (w3Sub 1) * A₁11 at h1
          rw [hA100, hA110_eq] at h1; linear_combination h1
        have hA001_deg : ∀ v, A₀01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₀_deg v))
        have hA101_deg : ∀ v, A₁01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₁_deg v))
        have hdet_zero : A₀01 * A₁11 - A₀11 * A₁01 = 0 := by
          refine MvPolynomial.rename_injective (lowerInitSub 0) (lowerInitSub_injective 0) ?_
          rw [map_zero]
          let H4 : MvPolynomial (InitialVertex 4) K := (∏ m : Fin 5, lowerA4 (polyFn P) m) * X e_t * X e_s * X a034 * X e34 *
              rename (lowerInitSub 0) A₀01 * rename (lowerInitSub 1) A₀ * rename (lowerInitSub 2) A₀01 * rename (lowerInitSub 2) A₀ *
              clearedUpperEval P 0 A₀01 * clearedUpperEval P 2 A₀
          have hH4_ne : H4 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by rw [lowerA4_eq_rename_topASub hMA]; exact hren_ne m (topASub_ne_zero_of_allDeg h))
              (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _)) (MvPolynomial.X_ne_zero _))
              (hren_ne 0 hA001)) (hren_ne 1 hA₀_ne)) (hren_ne 2 hA001)) (hren_ne 2 hA₀_ne))
              (clearedUpperEval_ne_zero h 0 hA001_deg hA001)) (clearedUpperEval_ne_zero h 2 hA₀_deg hA₀_ne)
          -- First prove `c1(a) = 0` on `eval a H4 ≠ 0`:
          have hc1_zero : ∀ a : InitialData 4 K, eval a H4 ≠ 0 → let u := a a034; let e := a e34
              let aL2 := eval (a ∘ lowerInitSub 2) A₀; let bL2 := eval (a ∘ lowerInitSub 2) A₁
              let u0_01 := eval (upperProf P a 0) A₀01; let u0_11 := eval (upperProf P a 0) A₀11
              let v0_01 := eval (upperProf P a 0) A₁01; let v0_11 := eval (upperProf P a 0) A₁11
              let l0_01 := eval (a ∘ lowerInitSub 0) A₀01; let l0_11 := eval (a ∘ lowerInitSub 0) A₀11
              let m0_01 := eval (a ∘ lowerInitSub 0) A₁01; let m0_11 := eval (a ∘ lowerInitSub 0) A₁11
              k * (-u * aL2) * (u0_01 * v0_11 - u0_11 * v0_01) * l0_01 * (l0_01 + e * l0_11) +
                e * (l0_01 * m0_11 - l0_11 * m0_01) * u0_01 * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11) = 0 := by
            intro a ha
            simp only [H4, map_mul, map_prod, eval_rename, eval_X] at ha
            have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
              (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
                (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))))) m (Finset.mem_univ m)
            have hat := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))))
            have ha034 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
            have ha34 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
            have hL0_01 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
            have hL1_A0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
            have hL2_A0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
            have hU0_01 : eval (upperProf P a 0) A₀01 ≠ 0 := by
              have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha); rw [eval_clearedUpperEval 0 hA001_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
            have hU2_A0 : eval (upperProf P a 2) A₀ ≠ 0 := by
              have hcl := right_ne_zero_of_mul ha; rw [eval_clearedUpperEval 2 hA₀_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
            let u := a a034; let e := a e34
            let aL2 := eval (a ∘ lowerInitSub 2) A₀; let bL2 := eval (a ∘ lowerInitSub 2) A₁
            let u0_01 := eval (upperProf P a 0) A₀01; let u0_11 := eval (upperProf P a 0) A₀11
            let v0_01 := eval (upperProf P a 0) A₁01; let v0_11 := eval (upperProf P a 0) A₁11
            let l0_01 := eval (a ∘ lowerInitSub 0) A₀01; let l0_11 := eval (a ∘ lowerInitSub 0) A₀11
            let m0_01 := eval (a ∘ lowerInitSub 0) A₁01; let m0_11 := eval (a ∘ lowerInitSub 0) A₁11
            let Cst := k * (eval (upperProf P a 2) A₁ / eval (upperProf P a 2) A₀) +
              eval (a ∘ lowerInitSub 1) A₁ / eval (a ∘ lowerInitSub 1) A₀
            let P_s : MvPolynomial (InitialVertex 4) K :=
              (∏ m : Fin 5, lowerA4 (polyFn P) m) * rename (lowerInitSub 0) A₀ * clearedUpperEval P 0 A₀
            have hPs_ne : uniSlice e_s a P_s ≠ 0 := by
              intro h0
              have h1_prod : uniSlice e_s a P_s = (∏ m : Fin 5, uniSlice e_s a (lowerA4 (polyFn P) m)) *
                  uniSlice e_s a (rename (lowerInitSub 0) A₀) * uniSlice e_s a (clearedUpperEval P 0 A₀) := by
                simp only [P_s, uniSlice, map_mul, map_prod]
              rw [h1_prod] at h0
              exact (mul_ne_zero (mul_ne_zero
                (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
                  intro h0'; have := congrArg (fun p : Polynomial K ↦ p.eval (a e_s)) h0'
                  rw [Polynomial.eval_zero, uniSlice_eval, update_eq_self] at this; exact haA m this)
                (by
                  intro h0'; have h1 := congrArg (fun p : Polynomial K ↦ p.eval 0) h0'
                  rw [Polynomial.eval_zero, uniSlice_eval, eval_rename, hA0_eq] at h1
                  simp only [map_add, map_mul, eval_C, eval_X] at h1
                  have hL0w : (update a e_s 0 ∘ lowerInitSub 0) w23SubB = e := by
                    change update a e_s 0 (lowerInitSub 0 w23SubB) = a e34
                    rw [show lowerInitSub 0 w23SubB = e34 by decide, Function.update_of_ne (by decide : e34 ≠ e_s)]
                  have hL0y : (update a e_s 0 ∘ lowerInitSub 0) (w3Sub 1) = 0 := by
                    change update a e_s 0 (lowerInitSub 0 (w3Sub 1)) = 0
                    rw [show lowerInitSub 0 (w3Sub 1) = e_s by decide, update_self]
                  have hL0ind : eval (update a e_s 0 ∘ lowerInitSub 0) A₀01 = l0_01 := by
                    have heq : update a e_s 0 ∘ lowerInitSub 0 = update (a ∘ lowerInitSub 0) (w3Sub 1) 0 := by
                      have h0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
                      funext v; dsimp only [Function.comp_apply]; by_cases hv : v = w3Sub 1
                      · subst hv; rw [← h0, update_self, update_self]
                      · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 0 (h'.trans h0)))]; rfl
                    rw [heq]; exact eval_update_of_notMem hnvA0.2.2.1.2.1 _ 0
                  rw [hL0w, hL0y, hL0ind] at h1; simp only [add_zero, mul_zero, zero_mul] at h1
                  exact mul_ne_zero (mul_ne_zero hk ha34) hL0_01 h1))
                (by
                  intro h0'; have h1 := congrArg (fun p : Polynomial K ↦ p.eval 0) h0'
                  rw [Polynomial.eval_zero, uniSlice_eval] at h1
                  have hAm0 : ∀ m : Fin 5, m ≠ 0 → eval (update a e_s 0) (lowerA4 (polyFn P) m) ≠ 0 := fun m hm0 ↦ by
                    by_cases hm2 : m = 2
                    · subst hm2; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_decomp]
                      simp only [map_add, map_mul, eval_X]
                      have heq : update a e_s 0 ∘ lowerInitSub 2 = update (a ∘ lowerInitSub 2) (w3Sub 0) 0 := by
                        have h2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
                        funext v; dsimp only [Function.comp_apply]; by_cases hv : v = w3Sub 0
                        · subst hv; rw [← h2, update_self, update_self]
                        · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 2 (h'.trans h2)))]; rfl
                      rw [heq, update_self, eval_update_of_notMem hA₀_y0, zero_mul, add_zero]; exact hL2_A0
                    · rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm2 a 0]
                      simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA m
                  rw [eval_clearedUpperEval 0 hA₀_deg _ hAm0] at h1
                  have hZ2_0 : lowerZ P id (update a e_s 0) 2 = 0 := by
                    rw [lowerZ_id_eq hMA, hB_decomp]; simp only [map_mul, eval_C, eval_X]
                    have h2y : (update a e_s 0 ∘ lowerInitSub 2) (w3Sub 0) = 0 := by
                      change update a e_s 0 (lowerInitSub 2 (w3Sub 0)) = 0
                      rw [show lowerInitSub 2 (w3Sub 0) = e_s by decide, update_self]
                    rw [h2y]; simp
                  have hU0_A0 : eval (upperProf P (update a e_s 0) 0) A₀ ≠ 0 := by
                    rw [hA0_eq]
                    simp only [map_add, map_mul, eval_C, eval_X, upperProf_of_lt P _ 0 w23SubB (by decide),
                      show (⟨Fin.insertNth 0 true w23SubB.1, _⟩ : InitialVertex 4) = a034 from Subtype.ext (by dsimp only; decide),
                      Function.update_of_ne (by decide : a034 ≠ e_s),
                      show upperProf P (update a e_s 0) 0 (w3Sub 1) = lowerZ P id (update a e_s 0) 2 by
                        simpa [show upSlot 0 2 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 0) (m := 2) (by decide),
                      hZ2_0, hU0_ind_s a A₀01 hnvA0.2.2.1.1 hnvA0.2.2.1.2.1 0, add_zero, mul_zero, zero_mul]
                    exact mul_ne_zero (mul_ne_zero hk ha034) hU0_01
                  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hAm0 j (Finset.mem_erase.mp hj).1) hU0_A0 h1)) h0
            -- Now `f(s) = Cst` holds on `uniSlice e_s a P_s ≠ 0`!
            -- Clear denominators of `k * N_U0(s)/D_U0(s) + N_L0(s)/D_L0(s) - Cst = 0` (quadratic in `s`)!
            let q2 := k * (u * bL2 * v0_01 - aL2 * v0_01 - u * aL2 * v0_11) * (l0_01 + e * l0_11) +
              (m0_01 + e * m0_11) * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11) -
              Cst * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11) * (l0_01 + e * l0_11)
            let q1 := k * (u * aL2 * v0_01 * (l0_01 + e * l0_11) + (u * bL2 * v0_01 - aL2 * v0_01 - u * aL2 * v0_11) * (k * e * l0_01)) +
              (k * e * m0_01 * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11) + (m0_01 + e * m0_11) * (u * aL2 * u0_01)) -
              Cst * (u * aL2 * u0_01 * (l0_01 + e * l0_11) + (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11) * (k * e * l0_01))
            let q0 := k * (u * aL2 * v0_01) * (k * e * l0_01) + (k * e * m0_01) * (u * aL2 * u0_01) -
              Cst * (u * aL2 * u0_01) * (k * e * l0_01)
            have hq := quad_coeffs_eq_zero_outside q0 q1 q2 (uniSlice e_s a P_s) hPs_ne fun s hs ↦ by
              rw [uniSlice_eval] at hs
              simp only [P_s, map_mul, map_prod, eval_rename] at hs
              have hAs : ∀ m : Fin 5, eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
                (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hs))) m (Finset.mem_univ m)
              have hL0s := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
              have hU0s : eval (upperProf P (update a e_s s) 0) A₀ ≠ 0 := by
                have hcl := right_ne_zero_of_mul hs; rw [eval_clearedUpperEval 0 hA₀_deg _ (fun j _ ↦ hAs j)] at hcl; exact right_ne_zero_of_mul hcl
              have hL1_eq : update a e_s s ∘ lowerInitSub 1 = a ∘ lowerInitSub 1 :=
                comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a s
              have h02 := hU0_U2_div (update a e_s s) hAs
                (by rw [Function.update_of_ne (by decide : e_t ≠ e_s)]; exact hat)
                hL0s (by rw [hL1_eq]; exact hL1_A0) hU0s (by rw [hU2_ind_s a A₀ hA₀_y0 s]; exact hU2_A0)
              rw [hU2_ind_s a A₁ hA₁_y0 s, hU2_ind_s a A₀ hA₀_y0 s, hL1_eq] at h02
              have hL2_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) :
                  eval (update a e_s s ∘ lowerInitSub 2) Q = eval (a ∘ lowerInitSub 2) Q := by
                have heq : update a e_s s ∘ lowerInitSub 2 = update (a ∘ lowerInitSub 2) (w3Sub 0) s := by
                  have h2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
                  funext v; dsimp only [Function.comp_apply]; by_cases hv : v = w3Sub 0
                  · subst hv; rw [← h2, update_self, update_self]
                  · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 2 (h'.trans h2)))]; rfl
                rw [heq]; exact eval_update_of_notMem hQy0 _ s
              have hL0_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) :
                  eval (update a e_s s ∘ lowerInitSub 0) Q = eval (a ∘ lowerInitSub 0) Q := by
                have heq : update a e_s s ∘ lowerInitSub 0 = update (a ∘ lowerInitSub 0) (w3Sub 1) s := by
                  have h0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
                  funext v; dsimp only [Function.comp_apply]; by_cases hv : v = w3Sub 1
                  · subst hv; rw [← h0, update_self, update_self]
                  · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 0 (h'.trans h0)))]; rfl
                rw [heq]; exact eval_update_of_notMem hQy1 _ s
              have hd2s : aL2 + s * bL2 ≠ 0 := by
                have h2 := hAs 2; rw [lowerA4_eq_rename_topASub hMA, eval_rename, hA_decomp] at h2
                simp only [map_add, map_mul, eval_X, hL2_ind A₀ hA₀_y0, hL2_ind A₁ hA₁_y0] at h2
                rw [show (update a e_s s ∘ lowerInitSub 2) (w3Sub 0) = s by
                  change update a e_s s (lowerInitSub 2 (w3Sub 0)) = s; rw [show lowerInitSub 2 (w3Sub 0) = e_s by decide, update_self]] at h2
                exact h2
              have hZ2s : lowerZ P id (update a e_s s) 2 = -(k * s * aL2) / (aL2 + s * bL2) := by
                rw [lowerZ_id_eq hMA, hB_decomp, hA_decomp]; simp only [map_add, map_mul, eval_C, eval_X, hL2_ind A₀ hA₀_y0, hL2_ind A₁ hA₁_y0]
                rw [show (update a e_s s ∘ lowerInitSub 2) (w3Sub 0) = s by
                  change update a e_s s (lowerInitSub 2 (w3Sub 0)) = s; rw [show lowerInitSub 2 (w3Sub 0) = e_s by decide, update_self]]
              have hU0_ev (Q Q01 Q11 : MvPolynomial NonTop4 K)
                  (hQeq : Q = (C k * X w23SubB + X (w3Sub 1)) * Q01 + X w23SubB * X (w3Sub 1) * Q11)
                  (h01 : w3Sub 0 ∉ Q01.vars ∧ w3Sub 1 ∉ Q01.vars) (h11 : w3Sub 0 ∉ Q11.vars ∧ w3Sub 1 ∉ Q11.vars) :
                  (aL2 + s * bL2) * eval (upperProf P (update a e_s s) 0) Q = k * (u * aL2 * eval (upperProf P a 0) Q01 +
                      s * (u * bL2 * eval (upperProf P a 0) Q01 - aL2 * eval (upperProf P a 0) Q01 - u * aL2 * eval (upperProf P a 0) Q11)) := by
                rw [hQeq]; simp only [map_add, map_mul, eval_C, eval_X]
                rw [upperProf_of_lt P _ 0 w23SubB (by decide),
                  show (⟨Fin.insertNth 0 true w23SubB.1, _⟩ : InitialVertex 4) = a034 from Subtype.ext (by dsimp only; decide),
                  Function.update_of_ne (by decide : a034 ≠ e_s),
                  show upperProf P (update a e_s s) 0 (w3Sub 1) = lowerZ P id (update a e_s s) 2 by
                    simpa [show upSlot 0 2 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 0) (m := 2) (by decide),
                  hZ2s, hU0_ind_s a Q01 h01.1 h01.2 s, hU0_ind_s a Q11 h11.1 h11.2 s]
                field_simp [hd2s]; ring
              have hL0_ev (Q Q01 Q11 : MvPolynomial NonTop4 K)
                  (hQeq : Q = (C k * X w23SubB + X (w3Sub 1)) * Q01 + X w23SubB * X (w3Sub 1) * Q11)
                  (h01 : w3Sub 1 ∉ Q01.vars) (h11 : w3Sub 1 ∉ Q11.vars) :
                  eval (update a e_s s ∘ lowerInitSub 0) Q = k * e * eval (a ∘ lowerInitSub 0) Q01 +
                      s * (eval (a ∘ lowerInitSub 0) Q01 + e * eval (a ∘ lowerInitSub 0) Q11) := by
                rw [hQeq]; simp only [map_add, map_mul, eval_C, eval_X, hL0_ind Q01 h01, hL0_ind Q11 h11]
                rw [show (update a e_s s ∘ lowerInitSub 0) w23SubB = e by
                    change update a e_s s (lowerInitSub 0 w23SubB) = a e34
                    rw [show lowerInitSub 0 w23SubB = e34 by decide, Function.update_of_ne (by decide : e34 ≠ e_s)],
                  show (update a e_s s ∘ lowerInitSub 0) (w3Sub 1) = s by
                    change update a e_s s (lowerInitSub 0 (w3Sub 1)) = s
                    rw [show lowerInitSub 0 (w3Sub 1) = e_s by decide, update_self]]
                ring
              have hA0_U0s := hU0_ev A₀ A₀01 A₀11 hA0_eq ⟨hnvA0.2.2.1.1, hnvA0.2.2.1.2.1⟩ ⟨hnvA0.2.2.2.1, hnvA0.2.2.2.2.1⟩
              have hA1_U0s := hU0_ev A₁ A₁01 A₁11 hA1_eq ⟨hnvA1.2.2.1.1, hnvA1.2.2.1.2.1⟩ ⟨hnvA1.2.2.2.1, hnvA1.2.2.2.2.1⟩
              have hA0_L0s := hL0_ev A₀ A₀01 A₀11 hA0_eq hnvA0.2.2.1.2.1 hnvA0.2.2.2.2.1
              have hA1_L0s := hL0_ev A₁ A₁01 A₁11 hA1_eq hnvA1.2.2.1.2.1 hnvA1.2.2.2.2.1
              have hD_U0_ne : u * aL2 * u0_01 + s * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11) ≠ 0 := fun h0 ↦ by
                rw [h0, mul_zero] at hA0_U0s; exact mul_ne_zero hd2s hU0s hA0_U0s
              have hD_L0_ne : k * e * l0_01 + s * (l0_01 + e * l0_11) ≠ 0 := by rwa [← hA0_L0s]
              have hdiv_U0 : eval (upperProf P (update a e_s s) 0) A₁ / eval (upperProf P (update a e_s s) 0) A₀ =
                  (u * aL2 * v0_01 + s * (u * bL2 * v0_01 - aL2 * v0_01 - u * aL2 * v0_11)) /
                    (u * aL2 * u0_01 + s * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11)) := by
                rw [div_eq_div_iff hU0s hD_U0_ne]
                have hfac : (aL2 + s * bL2) * (eval (upperProf P (update a e_s s) 0) A₁ *
                    (u * aL2 * u0_01 + s * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11)) -
                    (u * aL2 * v0_01 + s * (u * bL2 * v0_01 - aL2 * v0_01 - u * aL2 * v0_11)) *
                    eval (upperProf P (update a e_s s) 0) A₀) = 0 := by
                  linear_combination (u * aL2 * u0_01 + s * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11)) * hA1_U0s -
                    (u * aL2 * v0_01 + s * (u * bL2 * v0_01 - aL2 * v0_01 - u * aL2 * v0_11)) * hA0_U0s
                exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hd2s)
              rw [hdiv_U0, hA0_L0s, hA1_L0s] at h02
              have h02' : k * ((u * aL2 * v0_01 + s * (u * bL2 * v0_01 - aL2 * v0_01 - u * aL2 * v0_11)) /
                    (u * aL2 * u0_01 + s * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11))) +
                  (k * e * m0_01 + s * (m0_01 + e * m0_11)) / (k * e * l0_01 + s * (l0_01 + e * l0_11)) - Cst = 0 := by
                dsimp only [Cst]; linear_combination -h02
              have hinv1 := mul_div_cancel₀ (u * aL2 * v0_01 + s * (u * bL2 * v0_01 - aL2 * v0_01 - u * aL2 * v0_11)) hD_U0_ne
              have hinv2 := mul_div_cancel₀ (k * e * m0_01 + s * (m0_01 + e * m0_11)) hD_L0_ne
              dsimp only [q0, q1, q2]
              linear_combination (u * aL2 * u0_01 + s * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11)) * (k * e * l0_01 + s * (l0_01 + e * l0_11)) * h02' -
                k * (k * e * l0_01 + s * (l0_01 + e * l0_11)) * hinv1 -
                (u * aL2 * u0_01 + s * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11)) * hinv2
            -- From `q0 = 0`, `Cst = k * v0_01 / u0_01 + m0_01 / l0_01`; plug into `q2 = 0`!
            have hCst : Cst * (u0_01 * l0_01) = k * v0_01 * l0_01 + m0_01 * u0_01 := by
              have hfac : k * e * u * aL2 * (Cst * (u0_01 * l0_01) - (k * v0_01 * l0_01 + m0_01 * u0_01)) = 0 := by
                dsimp only [q0] at hq; linear_combination -hq.1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
                (mul_ne_zero (mul_ne_zero (mul_ne_zero hk ha34) ha034) hL2_A0))
            have hq2' : u0_01 * l0_01 * q2 = k * (-u * aL2) * (u0_01 * v0_11 - u0_11 * v0_01) * l0_01 * (l0_01 + e * l0_11) +
                  e * (l0_01 * m0_11 - l0_11 * m0_01) * u0_01 * (u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11) := by
              dsimp only [q2]
              linear_combination -(u * bL2 * u0_01 - aL2 * u0_01 - u * aL2 * u0_11) * (l0_01 + e * l0_11) * hCst
            rw [hq.2.2, mul_zero] at hq2'; exact hq2'.symm
          -- Now vary `u = a034` to `u = 0` on `hc1_zero`!
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := H4) hH4_ne fun a ha ↦ ?_
          have hP_u_ne : uniSlice a034 a H4 ≠ 0 := by
            intro h0; have hev := congrArg (fun p : Polynomial K ↦ p.eval (a a034)) h0
            rw [Polynomial.eval_zero, uniSlice_eval, update_eq_self] at hev; exact ha hev
          -- `a034` does NOT appear in `L₀`, `e34`, `U₀.{A₀01, A₀11, A₁01, A₁11}` (since `a034 = U₀.w23`, bit 3=1, bit 4=1)!
          have hU0_ind_u (Q : MvPolynomial NonTop4 K)
              (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQw : w23SubB ∉ Q.vars) (u : K) :
              eval (upperProf P (update a a034 u) 0) Q = eval (upperProf P a 0) Q := by
            refine eval_congr_vars fun v hv ↦ ?_
            by_cases hw : Cube.weight (Fin.insertNth 0 true v.1) < 4
            · rw [upperProf_of_lt P _ 0 v hw, upperProf_of_lt P _ 0 v hw]
              have hne : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ a034 := fun heq ↦ by
                have hv23 : v = w23SubB := Subtype.ext (insertNth_bool_injective 0 true
                  (congrArg Subtype.val (heq.trans (by decide : a034 = ⟨Fin.insertNth 0 true w23SubB.1, by decide⟩))))
                exact hQw (hv23 ▸ hv)
              exact Function.update_of_ne hne u a
            · obtain ⟨heq_v, hne_m⟩ := eq_upSlot_of_not_lt 0 v hw
              set m := missCoord (Fin.insertNth 0 true v.1)
              have hm1 : m ≠ 1 := fun h1 ↦ hQy0 (by rw [← show upSlot 0 1 = w3Sub 0 by decide, ← h1, ← heq_v]; exact hv)
              have hm2 : m ≠ 2 := fun h2 ↦ hQy1 (by rw [← show upSlot 0 2 = w3Sub 1 by decide, ← h2, ← heq_v]; exact hv)
              rw [heq_v, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
              exact lowerZ_update_of_not_mem hMA id a m a034 u (edgeY5_not_in_lower (by decide) hm1 hm2)
          have hL0_ind_u (u : K) : update a a034 u ∘ lowerInitSub 0 = a ∘ lowerInitSub 0 :=
            comp_update_lowerInitSub_of_edgeY5 (by decide) (by decide) (by decide) a u
          have hL2_upd_u (u : K) : update a a034 u ∘ lowerInitSub 2 = update (a ∘ lowerInitSub 2) (w3Sub 1) u := by
            have h2 : a034 = lowerInitSub 2 (w3Sub 1) := by decide
            funext v; dsimp only [Function.comp_apply]; by_cases hv : v = w3Sub 1
            · subst hv; rw [← h2, update_self, update_self]
            · rw [Function.update_of_ne hv, Function.update_of_ne (fun h' ↦ hv (lowerInitSub_injective 2 (h'.trans h2)))]; rfl
          let e := a e34
          let u0_01 := eval (upperProf P a 0) A₀01; let u0_11 := eval (upperProf P a 0) A₀11
          let v0_01 := eval (upperProf P a 0) A₁01; let v0_11 := eval (upperProf P a 0) A₁11
          let l0_01 := eval (a ∘ lowerInitSub 0) A₀01; let l0_11 := eval (a ∘ lowerInitSub 0) A₀11
          let m0_01 := eval (a ∘ lowerInitSub 0) A₁01; let m0_11 := eval (a ∘ lowerInitSub 0) A₁11
          let l2_01 := eval (a ∘ lowerInitSub 2) A₀01; let l2_11 := eval (a ∘ lowerInitSub 2) A₀11
          let m2_01 := eval (a ∘ lowerInitSub 2) A₁01; let m2_11 := eval (a ∘ lowerInitSub 2) A₁11
          let P_c1 : Polynomial K := let aL2p := Polynomial.C (k * e * l2_01) + Polynomial.X * Polynomial.C (l2_01 + e * l2_11)
            let bL2p := Polynomial.C (k * e * m2_01) + Polynomial.X * Polynomial.C (m2_01 + e * m2_11)
            Polynomial.C k * (-Polynomial.X * aL2p) * Polynomial.C (u0_01 * v0_11 - u0_11 * v0_01) *
              Polynomial.C (l0_01 * (l0_01 + e * l0_11)) + Polynomial.C (e * (l0_01 * m0_11 - l0_11 * m0_01) * u0_01) *
              (Polynomial.X * bL2p * Polynomial.C u0_01 - aL2p * Polynomial.C u0_01 - Polynomial.X * aL2p * Polynomial.C u0_11)
          have hPc1_zero : P_c1 = 0 := poly_eq_zero_of_eval_zero_outside P_c1 (uniSlice a034 a H4) hP_u_ne fun u hu ↦ by
            rw [uniSlice_eval] at hu
            have hc := hc1_zero (update a a034 u) hu
            have hL2_ev (Q Q01 Q11 : MvPolynomial NonTop4 K)
                (hQeq : Q = (C k * X w23SubB + X (w3Sub 1)) * Q01 + X w23SubB * X (w3Sub 1) * Q11)
                (h01 : w3Sub 1 ∉ Q01.vars) (h11 : w3Sub 1 ∉ Q11.vars) :
                eval (update a a034 u ∘ lowerInitSub 2) Q =
                  k * e * eval (a ∘ lowerInitSub 2) Q01 + u * (eval (a ∘ lowerInitSub 2) Q01 + e * eval (a ∘ lowerInitSub 2) Q11) := by
              rw [hL2_upd_u u, hQeq]; simp only [map_add, map_mul, eval_C, eval_X, update_self,
                Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1), eval_update_of_notMem h01, eval_update_of_notMem h11]
              rw [show (a ∘ lowerInitSub 2) w23SubB = e by change a (lowerInitSub 2 w23SubB) = a e34; congr 1; decide]
              ring
            simp only [update_self, Function.update_of_ne (by decide : e34 ≠ a034), hL0_ind_u u,
              hU0_ind_u A₀01 hnvA0.2.2.1.1 hnvA0.2.2.1.2.1 hnvA0.2.2.1.2.2 u,
              hU0_ind_u A₀11 hnvA0.2.2.2.1 hnvA0.2.2.2.2.1 hnvA0.2.2.2.2.2 u,
              hU0_ind_u A₁01 hnvA1.2.2.1.1 hnvA1.2.2.1.2.1 hnvA1.2.2.1.2.2 u,
              hU0_ind_u A₁11 hnvA1.2.2.2.1 hnvA1.2.2.2.2.1 hnvA1.2.2.2.2.2 u, hL2_ev A₀ A₀01 A₀11 hA0_eq hnvA0.2.2.1.2.1 hnvA0.2.2.2.2.1,
              hL2_ev A₁ A₁01 A₁11 hA1_eq hnvA1.2.2.1.2.1 hnvA1.2.2.2.2.1] at hc
            simp only [P_c1, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
              Polynomial.eval_C, Polynomial.eval_X]
            dsimp only [e, u0_01, u0_11, v0_01, v0_11, l0_01, l0_11, m0_01, m0_11, l2_01, l2_11, m2_01, m2_11]
            linear_combination hc
          have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hPc1_zero
          simp only [P_c1, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
            Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, neg_zero, add_zero, zero_sub] at h0
          simp only [H4, map_mul, map_prod, eval_rename, eval_X] at ha
          have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦
            (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
              (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))))) m (Finset.mem_univ m)
          have ha34 : e ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
          have hL2_01 : l2_01 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
          have hU0_01 : u0_01 ≠ 0 := by
            have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha); rw [eval_clearedUpperEval 0 hA001_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
          have hfac : -(k * e ^ 2 * l2_01 * u0_01 ^ 2) * (l0_01 * m0_11 - l0_11 * m0_01) = 0 := by
            linear_combination h0
          have hres := (mul_eq_zero.mp hfac).resolve_left
            (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hk (pow_ne_zero 2 ha34)) hL2_01) (pow_ne_zero 2 hU0_01)))
          rw [eval_rename, map_sub, map_mul, map_mul]; exact hres
        -- From `A₀01 * A₁11 = A₀11 * A₁01`, `A₁ * A₀01 = A₀ * A₁01` -> kill via `ratio_const_of_equal_upper1_234`!
        have hA1_A001 : A₁ * A₀01 = A₀ * A₁01 := by
          rw [hA0_eq, hA1_eq]; linear_combination X w23SubB * X (w3Sub 1) * hdet_zero
        let Gopen_4 : MvPolynomial (InitialVertex 4) K :=
          lowerB4 (polyFn P) 0 * clearedUpperEval P 2 A₀ * clearedUpperEval P 3 A₀ * clearedUpperEval P 4 A₀
        have hGopen_4_ne : Gopen_4 ≠ 0 := by
          have hB0ne : lowerB4 (polyFn P) 0 ≠ 0 := by
            rw [lowerB4_eq_rename_topBSub hMA]; exact hren_ne 0 (by rw [hB_decomp]; exact mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hk) (X_ne_zero _)) hA₀_ne)
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hB0ne (clearedUpperEval_ne_zero h 2 hA₀_deg hA₀_ne))
            (clearedUpperEval_ne_zero h 3 hA₀_deg hA₀_ne)) (clearedUpperEval_ne_zero h 4 hA₀_deg hA₀_ne)
        obtain ⟨c, hc⟩ := ratio_const_of_equal_upper1_234 h hA₁_deg hA₀_deg hA101_deg hA001_deg
          hA₁_y0 hA₀_y0 hnvA1.2.2.1.2.1 hnvA0.2.2.1.2.1 hA₀_ne hA001
          (fun hWy j ↦ by
            have hpd := congrArg (pderiv (w3Sub j)) hA1_A001
            rw [Derivation.leibniz, Derivation.leibniz] at hpd
            have hW := hWy j; unfold pairWronskian at hW ⊢
            have hfac : A₀ * A₀ * (pderiv (w3Sub j) A₁01 * A₀01 - A₁01 * pderiv (w3Sub j) A₀01) = 0 := by
              linear_combination -A₀ * A₀01 * hpd + A₀01 * A₀01 * hW + (A₀ * pderiv (w3Sub j) A₀01 + pderiv (w3Sub j) A₀ * A₀01) * hA1_A001
            exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hA₀_ne hA₀_ne))
          Gopen_4 hGopen_4_ne (fun a haG haA r hr ↦ by
            simp only [Gopen_4, map_mul] at haG
            have hB0a := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
            have hUra : eval (upperProf P a r) A₀ ≠ 0 := by
              rcases hr with rfl | rfl | rfl
              · have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
                rw [eval_clearedUpperEval 2 hA₀_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
              · have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
                rw [eval_clearedUpperEval 3 hA₀_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
              · have hcl := right_ne_zero_of_mul haG
                rw [eval_clearedUpperEval 4 hA₀_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
            have h1r := hU1_Ur a hB0a haA r hr
            have hev := congrArg (MvPolynomial.eval (upperProf P a r)) hA1_A001
            rw [map_mul, map_mul] at hev
            have hfac : eval (upperProf P a r) A₀ * (eval (upperProf P a 1) A₁ * eval (upperProf P a r) A₀01 -
                  eval (upperProf P a r) A₁01 * eval (upperProf P a 1) A₀) = 0 := by
              linear_combination eval (upperProf P a r) A₀01 * h1r + eval (upperProf P a 1) A₀ * hev
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hUra))
        exact not_A1_and_B1_proportional_A0 h hBs1 hB0 hk hB1_eq hc


end BranchIIbKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
