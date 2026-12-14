module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub2
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub3
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub4
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub6

/-!
# Case 2A, remaining variables and the A₁00 closure

Part 7 of the Branch `(II'b)` elimination.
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

/-! ## 2. Kill of Case 2A (`A₀,₀₀ ≠ 0 ∨ B₁,₀₀ ≠ 0`) -/

set_option maxHeartbeats 800000 in
/-- **Section 2 (`branchIIb_case2A`):** In Branch `(II'b)` (`B|_{y₀=0} = 0`, `A|_{y₀=0} ≠ 0`),
neither `A₀,₀₀` nor `B₁,₀₀` can be nonzero; otherwise `t = a₂₃₄ → 0` in `U₁` vs `U_r` (`r = 2, 3, 4`)
forces `B₁(U₁) A₀,₀₀(U_r) = B₁,₀₀(U_r) A₀(U₁)` and hence `B₁ = C k * A₀`, killed by `not_B1_proportional_A0`. -/
theorem branchIIb_case2A [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA0_ne : evalZeroVar (w3Sub 0) (topASub P) ≠ 0) :
    evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0 ∧
    evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))) = 0 := by
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  have hA_eq : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); linear_combination h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)); rwa [hB0, add_zero] at h1
  have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ topBSub_ne_zero_of_allDeg h (by rw [hB_eq, h0, mul_zero])
  have hA₀_deg : ∀ v, A₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar (w3Sub 0) (topASub P)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  set A₀00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₀)
  set B₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) B₁)
  have hA₀00_deg : ∀ v, A₀00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA₀_deg v))
  have hB₁00_deg : ∀ v, B₁00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hB₁_deg v))
  have hnot_ez (Q : MvPolynomial NonTop4 K) (u v : NonTop4) (hQv : v ∉ Q.vars) : v ∉ (evalZeroVar u Q).vars := fun hv ↦ by
    have hsub := vars_aeval_sub _ Q hv; simp only [Finset.mem_biUnion] at hsub
    obtain ⟨w, hw, hvw⟩ := hsub; split_ifs at hvw with hwu
    · simp at hvw
    · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvw; exact hQv (hvw ▸ hw)
  have hren_ne (m : Fin 5) {Q : MvPolynomial NonTop4 K} (hQ : Q ≠ 0) : rename (lowerInitSub m) Q ≠ 0 := fun h0 ↦
    hQ (MvPolynomial.rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  let Gopen : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₁ * rename (lowerInitSub 1) A₀
  have hGopen_ne : Gopen ≠ 0 := mul_ne_zero (mul_ne_zero (hren_ne 0 hA0_ne) (hren_ne 0 hB₁_ne)) (hren_ne 1 hA0_ne)
  -- Core `t = a₂₃₄ → 0` identity: `B₁(U₁) * A₀00(U_r) = B₁00(U_r) * A₀(U₁)` for `r = 2, 3, 4`!
  have ht0_eq : ∀ (a : InitialData 4 K), eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      ∀ r : Fin 5, r = 2 ∨ r = 3 ∨ r = 4 →
        eval (upperProf P a 1) B₁ * eval (upperProf P a r) A₀00 =
          eval (upperProf P a r) B₁00 * eval (upperProf P a 1) A₀ := by
    intro a haG haA r hr
    simp only [Gopen, map_mul, eval_rename] at haG
    have haA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have haB1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have haA0_1 := right_ne_zero_of_mul haG
    have hL_y0 (m : Fin 5) (hm : m = 0 ∨ m = 1) (t : K) :
        (update a e_t t ∘ lowerInitSub m) = update (a ∘ lowerInitSub m) (w3Sub 0) t := by
      have he_m : e_t = lowerInitSub m (w3Sub 0) := by rcases hm with rfl | rfl; exact he_t_L0; exact he_t_L1
      funext u; dsimp only [Function.comp_apply]; by_cases hu : u = w3Sub 0
      · subst hu; rw [← he_m, update_self, update_self]
      · rw [Function.update_of_ne hu, Function.update_of_ne (fun h' ↦ hu (lowerInitSub_injective m (h'.trans he_m)))]; rfl
    have hU1_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
        eval (upperProf P (update a e_t t) 1) Q = eval (upperProf P a 1) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth 1 true u.1) < 4
      · rw [upperProf_of_lt P _ 1 u hw, upperProf_of_lt P _ 1 u hw]
        have hne : (⟨Fin.insertNth 1 true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
          have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
          simp only [Fin.insertNth_apply_same, e_t, edgeY5_val] at h1
          have hf : decide ((1 : Fin 5) ≠ 0 ∧ (1 : Fin 5) ≠ 1) = false := by simp
          rw [hf] at h1; exact Bool.noConfusion h1
        exact Function.update_of_ne hne t a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt 1 u hw
        set m := missCoord (Fin.insertNth 1 true u.1)
        have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← hm0', ← heq_u]; exact hu)
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower (by decide) hm0 hne_m)
    have hUr_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars)
        (hQy1 : w3Sub 1 ∉ Q.vars) (hQw : w23SubB ∉ Q.vars) (t : K) :
        eval (upperProf P (update a e_t t) r) Q = eval (upperProf P a r) Q := by
      refine eval_congr_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
      · rw [upperProf_of_lt P _ r u hw, upperProf_of_lt P _ r u hw]
        have hne : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4) ≠ e_t := fun heq ↦ by
          have hw23 : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl | rfl <;> decide
          have he23 : (⟨Fin.insertNth r true w23SubB.1, hw23⟩ : InitialVertex 4) = e_t := by rcases hr with rfl | rfl | rfl <;> exact Subtype.ext (by dsimp only; decide)
          have hu23 : u = w23SubB := Subtype.ext (insertNth_bool_injective r true (congrArg Subtype.val (heq.trans he23.symm)))
          exact hQw (hu23 ▸ hu)
        exact Function.update_of_ne hne t a
      · obtain ⟨heq_u, hne_m⟩ := eq_upSlot_of_not_lt r u hw
        set m := missCoord (Fin.insertNth r true u.1)
        have hm0 : m ≠ 0 := fun hm0' ↦ hQy0 (by
          rw [← upSlot_zero_eq_w3Sub_0 r (by rcases hr with rfl | rfl | rfl <;> decide), ← hm0', ← heq_u]; exact hu)
        have hm1 : m ≠ 1 := fun hm1' ↦ hQy1 (by rw [← upSlot_one_eq_w3Sub_1 r hr, ← hm1', ← heq_u]; exact hu)
        rw [heq_u, upperProf_upSlot P _ hne_m, upperProf_upSlot P _ hne_m]
        exact lowerZ_update_of_not_mem hMA id a m e_t t (edgeY5_not_in_lower (by decide) hm0 hm1)
    let a0L0 := eval (a ∘ lowerInitSub 0) A₀; let a1L0 := eval (a ∘ lowerInitSub 0) A₁
    let b1L0 := eval (a ∘ lowerInitSub 0) B₁
    let a0L1 := eval (a ∘ lowerInitSub 1) A₀; let a1L1 := eval (a ∘ lowerInitSub 1) A₁
    let b1L1 := eval (a ∘ lowerInitSub 1) B₁
    let q_t : Polynomial K := Polynomial.X *
      (Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X) *
      (Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X)
    have hq_ne : q_t ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
      · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [a0L0, haA0_0] at this
      · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [a0L1, haA0_1] at this
    have hQ_decomp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
        Q = evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q) +
            X w23SubB * evalZeroVar (w3Sub 1) (pderiv w23SubB Q) +
            X (w3Sub 1) * evalZeroVar w23SubB (pderiv (w3Sub 1) Q) +
            X w23SubB * X (w3Sub 1) * pderiv w23SubB (pderiv (w3Sub 1) Q) := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd (w3Sub 1))
      have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB))
      have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB))
      rw [← evalZeroVar_pderiv (by decide : w3Sub 1 ≠ w23SubB) (hQd w23SubB)] at h3
      rw [h2, h3] at h1; linear_combination h1
    let evalQ_p (Q : MvPolynomial NonTop4 K) : Polynomial K :=
      let d1p := Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X
      let z1p := -Polynomial.X * Polynomial.C b1L1
      d1p * Polynomial.C (MvPolynomial.eval (upperProf P a r) (evalZeroVar w23SubB (evalZeroVar (w3Sub 1) Q))) +
        Polynomial.X * d1p * Polynomial.C (MvPolynomial.eval (upperProf P a r) (evalZeroVar (w3Sub 1) (pderiv w23SubB Q))) +
        z1p * Polynomial.C (MvPolynomial.eval (upperProf P a r) (evalZeroVar w23SubB (pderiv (w3Sub 1) Q))) +
        Polynomial.X * z1p * Polynomial.C (MvPolynomial.eval (upperProf P a r) (pderiv w23SubB (pderiv (w3Sub 1) Q)))
    let P_t : Polynomial K :=
      let d0p := Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X
      let z0p := -Polynomial.X * Polynomial.C b1L0
      Polynomial.C (MvPolynomial.eval (upperProf P a 1) B₁) * (d0p * evalQ_p A₀ + z0p * evalQ_p A₁) -
        evalQ_p B₁ * (d0p * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₀) + z0p * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₁))
    have hP_zero : P_t = 0 := poly_eq_zero_of_eval_zero_outside P_t q_t hq_ne fun t ht ↦ by
      simp only [q_t, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
      have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
      have hd0 : a0L0 + a1L0 * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
      have hd1 : a0L1 + a1L1 * t ≠ 0 := right_ne_zero_of_mul ht
      have hAa_t : ∀ m : Fin 5, eval (update a e_t t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename]
        by_cases hm0 : m = 0
        · subst hm0; rw [hL_y0 0 (Or.inl rfl) t, hA_eq, map_add, map_mul, eval_X, update_self,
            eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd0 using 1; ring
        · by_cases hm1 : m = 1
          · subst hm1; rw [hL_y0 1 (Or.inr rfl) t, hA_eq, map_add, map_mul, eval_X, update_self,
              eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd1 using 1; ring
          · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm1 a t]
            simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA m
      have hZ0_t : lowerZ P id (update a e_t t) 0 = -(t * b1L0) / (a0L0 + a1L0 * t) := by
        rw [lowerZ_id_eq hMA, hL_y0 0 (Or.inl rfl) t, hB_eq, hA_eq]
        simp only [map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
      have hZ1_t : lowerZ P id (update a e_t t) 1 = -(t * b1L1) / (a0L1 + a1L1 * t) := by
        rw [lowerZ_id_eq hMA, hL_y0 1 (Or.inr rfl) t, hB_eq, hA_eq]
        simp only [map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
      have hZ0_ne : lowerZ P id (update a e_t t) 0 ≠ 0 := by
        rw [hZ0_t]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht0 haB1_0)) hd0
      have hcr := cross_upperProf h (update a e_t t) 1 r hAa_t
      rw [hB_eq, hA_eq] at hcr; simp only [map_add, map_mul, eval_X] at hcr
      have h1y0 : upperProf P (update a e_t t) 1 (w3Sub 0) = lowerZ P id (update a e_t t) 0 := by
        simpa [show upSlot 1 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 1) (m := 0) (by decide)
      have hry0 : upperProf P (update a e_t t) r (w3Sub 0) = lowerZ P id (update a e_t t) 0 := by
        have hr0 : (0 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
        simpa [upSlot_zero_eq_w3Sub_0 r hr0.symm] using upperProf_upSlot P _ hr0
      rw [h1y0, hry0, hU1_ind B₁ hB₁_y0 t, hU1_ind A₀ hA₀_y0 t, hU1_ind A₁ hA₁_y0 t] at hcr
      have hcr' : eval (upperProf P a 1) B₁ *
            (eval (upperProf P (update a e_t t) r) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P (update a e_t t) r) A₁) =
          eval (upperProf P (update a e_t t) r) B₁ *
            (eval (upperProf P a 1) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P a 1) A₁) := by
        have hfac : lowerZ P id (update a e_t t) 0 *
            (eval (upperProf P a 1) B₁ * (eval (upperProf P (update a e_t t) r) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P (update a e_t t) r) A₁) -
              eval (upperProf P (update a e_t t) r) B₁ * (eval (upperProf P a 1) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P a 1) A₁)) = 0 := by
          linear_combination hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hZ0_ne)
      have hQr_ev (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQy0 : w3Sub 0 ∉ Q.vars) :
          (a0L1 + a1L1 * t) * eval (upperProf P (update a e_t t) r) Q = (evalQ_p Q).eval t := by
        conv_lhs => rw [hQ_decomp Q hQd]
        simp only [map_add, map_mul, eval_X]
        have hrw : upperProf P (update a e_t t) r w23SubB = t := by
          have hw : Cube.weight (Fin.insertNth r true w23SubB.1) < 4 := by rcases hr with rfl | rfl | rfl <;> decide
          have heq : (⟨Fin.insertNth r true w23SubB.1, hw⟩ : InitialVertex 4) = e_t := by rcases hr with rfl | rfl | rfl <;> exact Subtype.ext (by dsimp only; decide)
          rw [upperProf_of_lt P _ r w23SubB hw, heq, update_self]
        have hry1 : upperProf P (update a e_t t) r (w3Sub 1) = lowerZ P id (update a e_t t) 1 := by
          have hr1 : (1 : Fin 5) ≠ r := by rcases hr with rfl | rfl | rfl <;> decide
          simpa [upSlot_one_eq_w3Sub_1 r hr] using upperProf_upSlot P _ hr1
        rw [hrw, hry1, hZ1_t,
          hUr_ind _ (hnot_ez _ _ _ (hnot_ez _ _ _ hQy0)) (hnot_ez _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) Q)) (notMem_vars_evalZeroVar w23SubB _) t,
          hUr_ind _ (hnot_ez _ _ _ (fun hv ↦ hQy0 (vars_pderiv_sub _ _ hv))) (notMem_vars_evalZeroVar (w3Sub 1) _)
            (hnot_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd w23SubB))) t,
          hUr_ind _ (hnot_ez _ _ _ (fun hv ↦ hQy0 (vars_pderiv_sub _ _ hv)))
            (hnot_ez _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1)))) (notMem_vars_evalZeroVar w23SubB _) t,
          hUr_ind _ (fun hv ↦ hQy0 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hv)))
            (fun hv ↦ notMem_vars_pderiv_of_degreeOf_le_one (hQd (w3Sub 1)) (vars_pderiv_sub _ _ hv))
            (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 1) w23SubB Q).trans (hQd w23SubB))) t]
        simp only [evalQ_p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [hd1]
      rw [hZ0_t] at hcr'
      have hinv0 : (a0L0 + a1L0 * t) * (-(t * b1L0) / (a0L0 + a1L0 * t)) = -(t * b1L0) := mul_div_cancel₀ _ hd0
      have hcr'' : eval (upperProf P a 1) B₁ *
            ((a0L0 + a1L0 * t) * eval (upperProf P (update a e_t t) r) A₀ - t * b1L0 * eval (upperProf P (update a e_t t) r) A₁) =
          eval (upperProf P (update a e_t t) r) B₁ *
            ((a0L0 + a1L0 * t) * eval (upperProf P a 1) A₀ - t * b1L0 * eval (upperProf P a 1) A₁) := by
        linear_combination (a0L0 + a1L0 * t) * hcr' -
          eval (upperProf P a 1) B₁ * eval (upperProf P (update a e_t t) r) A₁ * hinv0 +
          eval (upperProf P (update a e_t t) r) B₁ * eval (upperProf P a 1) A₁ * hinv0
      have hA0r := hQr_ev A₀ hA₀_deg hA₀_y0
      have hA1r := hQr_ev A₁ hA₁_deg hA₁_y0
      have hB1r := hQr_ev B₁ hB₁_deg hB₁_y0
      simp only [P_t, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [← hA0r, ← hA1r, ← hB1r]
      linear_combination (a0L1 + a1L1 * t) * hcr''
    have h0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hP_zero
    simp only [P_t, evalQ_p, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, neg_zero, add_zero] at h0
    have hfac : a0L0 * a0L1 * (eval (upperProf P a 1) B₁ * eval (upperProf P a r) A₀00 -
        eval (upperProf P a r) B₁00 * eval (upperProf P a 1) A₀) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero haA0_0 haA0_1))
  -- Now if `A₀00 ≠ 0`, `ratio_const_of_equal_upper1_234` forces `B₁ = C k * A₀`, contradicting `not_B1_proportional_A0`!
  by_cases hA000 : A₀00 = 0
  · refine ⟨hA000, ?_⟩
    refine eq_zero_of_eval_upperProf_zero h 2 B₁00 (Gopen * clearedUpperEval P 1 A₀)
      (mul_ne_zero hGopen_ne (clearedUpperEval_ne_zero h 1 hA₀_deg hA0_ne)) fun a haH haA ↦ ?_
    rw [map_mul] at haH
    have h1 := ht0_eq a (left_ne_zero_of_mul haH) haA 2 (Or.inl rfl)
    rw [hA000, map_zero, mul_zero] at h1
    have haU1 : eval (upperProf P a 1) A₀ ≠ 0 := by
      have hcl := right_ne_zero_of_mul haH; rw [eval_clearedUpperEval 1 hA₀_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
    exact (mul_eq_zero.mp h1.symm).resolve_right haU1
  · exfalso
    obtain ⟨k, hk⟩ := ratio_const_of_equal_upper1_234 h hB₁_deg hA₀_deg hB₁00_deg hA₀00_deg
      hB₁_y0 hA₀_y0 (hnot_ez _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) B₁)) (hnot_ez _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₀))
      hA0_ne hA000
      (fun hWy j ↦ by
        have h1 := congrArg (evalZeroVar (w3Sub 1)) (hWy j)
        by_cases hj1 : j = 1
        · subst hj1
          rw [pairWronskian, pderiv_eq_zero_of_notMem_vars (hnot_ez _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) B₁)),
            pderiv_eq_zero_of_notMem_vars (hnot_ez _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₀))]; ring
        · have hne1 : w3Sub 1 ≠ w3Sub j := fun heq ↦ hj1 (by fin_cases j <;> first | exact absurd heq (by decide) | rfl)
          have hne23 : w23SubB ≠ w3Sub j := by fin_cases j <;> decide
          rw [pairWronskian, map_sub, map_mul, map_mul, map_zero,
            evalZeroVar_pderiv hne1 (hB₁_deg (w3Sub j)), evalZeroVar_pderiv hne1 (hA₀_deg (w3Sub j))] at h1
          have h2 := congrArg (evalZeroVar w23SubB) h1
          rw [map_sub, map_mul, map_mul, map_zero,
            evalZeroVar_pderiv hne23 ((degreeOf_evalZeroVar_le _ _ _).trans (hB₁_deg (w3Sub j))),
            evalZeroVar_pderiv hne23 ((degreeOf_evalZeroVar_le _ _ _).trans (hA₀_deg (w3Sub j)))] at h2
          exact h2)
      Gopen hGopen_ne ht0_eq
    have hk0 : k ≠ 0 := fun h0 ↦ hB₁_ne (by rw [hk, h0, map_zero, zero_mul])
    exact not_B1_proportional_A0 h hAs1 hBs1 hB0 hk0 hk

set_option maxHeartbeats 800000 in
/-- Step 3.5b-4a (`branchIIb_y1_dvd_A0_kill_var_E1`): Given `W_{y₂} = W_{y₃} = 0` and a variable
`u : NonTop4` whose `U₁`-image `v5 = upperInitSub 1 u` has `v5.1 0 = false`, `v5.1 1 = true`,
and whose `L₀`-preimage `wL0` already satisfies `pairWronskian B₂0 A₀01 wL0 = 0`, we deduce
`pairWronskian B₂0 A₀01 u = 0` directly from `(E1)`. -/
private theorem branchIIb_y1_dvd_A0_kill_var_E1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0)
    (hA100_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0)
    (hWy2 : pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) (w3Sub 2) = 0)
    (hWy3 : pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) (w3Sub 3) = 0)
    (u wL0 : NonTop4) (v5 : InitialVertex 4)
    (hv5_U1 : upperInitSub 1 u = v5) (hv5_L0 : lowerInitSub 0 wL0 = v5)
    (hv5_bit0 : v5.1 0 = false) (hv5_bit1 : v5.1 1 = true)
    (hW_L0 : pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) wL0 = 0) :
    pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) u = 0 := by
  have hMA := h.multiAffine
  set B₂0 := evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)))
  set A₀01 := evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))
  obtain ⟨⟨hB20_ne, hA001_ne⟩, hE1, _⟩ := branchIIb_y1_dvd_A0_E1_E2 h hB0 hA000 hA010 hB1_y1 hA100_ne
  have hB20_deg : ∀ v, B₂0.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)))
  have hA001_deg : ∀ v, A₀01.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)))
  have hB20_y0 : w3Sub 0 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))))
  have hB20_y1 : w3Sub 1 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 1) (topBSub P)).trans (degreeOf_topBSub_le_one hMA (w3Sub 1))))
  have hA001_y0 : w3Sub 0 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 0) (topASub P)))
  have hA001_y1 : w3Sub 1 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le (w3Sub 0) (w3Sub 1) (topASub P)).trans (degreeOf_topASub_le_one hMA (w3Sub 1))))
  obtain ⟨F, G, hFd, hGd, hGne, hFsub, hGsub, hdead, hrel⟩ :=
    exists_reduced_ratio_of_dead_vars hB20_deg hA001_deg hA001_ne [w3Sub 2, w3Sub 3, wL0] (fun v hv ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact hWy2
      · exact hWy3
      · exact hW_L0)
  have hFne : F ≠ 0 := fun h0 ↦ mul_ne_zero hB20_ne hGne (by rw [hrel, h0, mul_zero])
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h)
  have hF_not_y (j : Fin 4) : w3Sub j ∉ F.vars := by
    fin_cases j
    · exact fun hm ↦ hB20_y0 (hFsub hm)
    · exact fun hm ↦ hB20_y1 (hFsub hm)
    · exact (hdead (w3Sub 2) (by simp)).1
    · exact (hdead (w3Sub 3) (by simp)).1
  have hG_not_y (j : Fin 4) : w3Sub j ∉ G.vars := by
    fin_cases j
    · exact fun hm ↦ hA001_y0 (hGsub hm)
    · exact fun hm ↦ hA001_y1 (hGsub hm)
    · exact (hdead (w3Sub 2) (by simp)).2
    · exact (hdead (w3Sub 3) (by simp)).2
  have hU_direct (r : Fin 5) (Q : MvPolynomial NonTop4 K) (hQy : ∀ j : Fin 4, w3Sub j ∉ Q.vars) (a : InitialData 4 K) :
      eval (upperProf P a r) Q = eval (a ∘ upperInitSub r) Q :=
    eval_upperProf_eq_eval_upperInitSub r Q hQy a
  have hE1_FG :
      rename (lowerInitSub 1) F * rename (lowerInitSub 0) G * rename (upperInitSub 0) F * rename (upperInitSub 1) G =
        rename (lowerInitSub 0) F * rename (lowerInitSub 1) G * rename (upperInitSub 0) G * rename (upperInitSub 1) F := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := rename (lowerInitSub 0) A₀01 * rename (lowerInitSub 1) A₀01 *
        clearedUpperEval P 0 A₀01 * clearedUpperEval P 1 A₀01 * ∏ m : Fin 5, lowerA4 (polyFn P) m)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero 0 hA001_ne) (rename_lowerInitSub_ne_zero 1 hA001_ne))
        (clearedUpperEval_ne_zero h 0 hA001_deg hA001_ne)) (clearedUpperEval_ne_zero h 1 hA001_deg hA001_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)) fun a ha ↦ ?_)
    simp only [map_mul, map_prod, eval_rename] at ha
    have haA0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haA1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haU0 : eval (upperProf P a 0) A₀01 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      rw [eval_clearedUpperEval 0 hA001_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
    have haU1 : eval (upperProf P a 1) A₀01 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 hA001_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
    have h1 := hE1 a haA
    have hrL0 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hrel
    have hrL1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hrel
    have hrU0 := congrArg (MvPolynomial.eval (upperProf P a 0)) hrel
    have hrU1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hrel
    simp only [map_mul] at hrL0 hrL1 hrU0 hrU1
    have hfac : (eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 *
        eval (upperProf P a 0) A₀01 * eval (upperProf P a 1) A₀01) *
        (eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 0) F * eval (upperProf P a 1) G -
          eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) G * eval (upperProf P a 1) F) = 0 := by
      linear_combination
        eval (a ∘ lowerInitSub 0) G * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) G * eval (upperProf P a 1) G * h1 -
        eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 0) B₂0 * eval (upperProf P a 0) G * eval (upperProf P a 1) A₀01 * eval (upperProf P a 1) G * hrL1 -
        eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 0) G * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 1) A₀01 * eval (upperProf P a 1) G * hrU0 +
        eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) A₀01 * eval (upperProf P a 0) G * eval (upperProf P a 1) B₂0 * eval (upperProf P a 1) G * hrL0 +
        eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 0) A₀01 * eval (upperProf P a 0) G * hrU1
    have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero haA0 haA1) haU0) haU1)
    simp only [map_sub, map_mul, eval_rename, ← hU_direct 0 F hF_not_y, ← hU_direct 0 G hG_not_y,
      ← hU_direct 1 F hF_not_y, ← hU_direct 1 G hG_not_y]
    exact hinner
  have hnot_L1 (Q : MvPolynomial NonTop4 K) : v5 ∉ (rename (lowerInitSub 1) Q).vars := fun hm ↦ by
    obtain ⟨w, _, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
    have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) hwe
    simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at h1
    exact Bool.noConfusion (h1.trans hv5_bit1)
  have hnot_U0 (Q : MvPolynomial NonTop4 K) (hQy : ∀ j : Fin 4, w3Sub j ∉ Q.vars) : v5 ∉ (rename (upperInitSub 0) Q).vars :=
    notMem_vars_rename_upperInitSub_of_bit_false 0 v5 hv5_bit0 (hQy 0) (hQy 1) (hQy 2) (hQy 3)
  have hnot_L0 (Q : MvPolynomial NonTop4 K) (hQw : wL0 ∉ Q.vars) : v5 ∉ (rename (lowerInitSub 0) Q).vars := fun hm ↦ by
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
    have heq : w = wL0 := lowerInitSub_injective 0 (hwe.trans hv5_L0.symm)
    exact hQw (heq ▸ hw)
  have hpd := congrArg (pderiv v5) hE1_FG
  have hnot1 : v5 ∉ (rename (lowerInitSub 1) F * rename (lowerInitSub 0) G * rename (upperInitSub 0) F).vars :=
    notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hnot_L1 F) (hnot_L0 G (hdead wL0 (by simp)).2)) (hnot_U0 F hF_not_y)
  have hnot2 : v5 ∉ (rename (lowerInitSub 0) F * rename (lowerInitSub 1) G * rename (upperInitSub 0) G).vars :=
    notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hnot_L0 F (hdead wL0 (by simp)).1) (hnot_L1 G)) (hnot_U0 G hG_not_y)
  simp only [Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars hnot1,
    pderiv_eq_zero_of_notMem_vars hnot2, mul_zero, add_zero] at hpd
  by_cases hu_mem : u ∈ F.vars ∪ G.vars
  · have hu_lt : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by
      have hnu : ∀ j : Fin 4, u ≠ w3Sub j := fun j h' ↦ by
        subst h'; rcases Finset.mem_union.mp hu_mem with hF | hG
        · exact hF_not_y j hF
        · exact hG_not_y j hG
      exact weight_insertNth_lt_four_of_ne_w3 1 u (hnu 0) (hnu 1) (hnu 2) (hnu 3)
    rw [← hv5_U1, pderiv_rename_upperInitSub 1 u hu_lt (hF_not_y 0) (hF_not_y 1) (hF_not_y 2) (hF_not_y 3),
      pderiv_rename_upperInitSub 1 u hu_lt (hG_not_y 0) (hG_not_y 1) (hG_not_y 2) (hG_not_y 3)] at hpd
    have hfac : (rename (lowerInitSub 0) F * rename (lowerInitSub 1) G * rename (upperInitSub 0) G) *
        rename (upperInitSub 1) (pairWronskian F G u) = 0 := by
      rw [pairWronskian, map_sub, map_mul, map_mul]
      linear_combination -rename (upperInitSub 1) G * hpd + rename (upperInitSub 1) (pderiv u G) * hE1_FG
    have hU0G_ne : rename (upperInitSub 0) G ≠ 0 :=
      rename_upperInitSub_ne_zero 0 (hG_not_y 0) (hG_not_y 1) (hG_not_y 2) (hG_not_y 3) hGne
    have hren0 := (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hFne) (rename_lowerInitSub_ne_zero 1 hGne)) hU0G_ne)
    have hWnot (j : Fin 4) : w3Sub j ∉ (pairWronskian F G u).vars := by
      dsimp only [pairWronskian]
      exact notMem_vars_sub_of_notMem
        (notMem_vars_mul_of_notMem (notMem_vars_pd_of_notMem _ _ _ (hF_not_y j)) (hG_not_y j))
        (notMem_vars_mul_of_notMem (hF_not_y j) (notMem_vars_pd_of_notMem _ _ _ (hG_not_y j)))
    have hWF : pairWronskian F G u = 0 :=
      (rename_upperInitSub_eq_zero_iff 1 (hWnot 0) (hWnot 1) (hWnot 2) (hWnot 3)).mp hren0
    exact pairWronskian_zero_of_cross_eq hGne hrel hWF
  · rw [Finset.mem_union, not_or] at hu_mem
    exact pairWronskian_zero_of_cross_eq hGne hrel (by
      simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hu_mem.1, pderiv_eq_zero_of_notMem_vars hu_mem.2])

set_option maxHeartbeats 1200000 in
/-- Step 3.5b-4b (`branchIIb_y1_dvd_A0_kill_var_E2_one_limit`): Uniform one-limit kill for
`(w03SubB, r=2, m=3, k=4)`, `(w02SubB, r=4, m=2, k=3)`, and `(w01SubB, r=3, m=4, k=2)`:
given `W_{y₂} = W_{y₃} = W_{w13} = W_{w12} = 0`, deduces `pairWronskian B₂0 A₀01 u = 0` from `(E2)`
at `e0m = edgeY5 0 m`! -/
private theorem branchIIb_y1_dvd_A0_kill_var_E2_one_limit [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0)
    (hA100_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0)
    (hWy2 : pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) (w3Sub 2) = 0)
    (hWy3 : pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) (w3Sub 3) = 0)
    (hWw13 : pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) w13SubB = 0)
    (hWw12 : pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) w12SubB = 0)
    (r m k : Fin 5) (u w_r : NonTop4)
    (htriple : (r = 2 ∧ m = 3 ∧ k = 4 ∧ u = w03SubB ∧ w_r = w13SubB) ∨
               (r = 4 ∧ m = 2 ∧ k = 3 ∧ u = w02SubB ∧ w_r = w13SubB) ∨
               (r = 3 ∧ m = 4 ∧ k = 2 ∧ u = w01SubB ∧ w_r = w12SubB)) :
    pairWronskian
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P))))
      (evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))) u = 0 := by
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set B₂ := pderiv (w3Sub 1) B₁
  set A₀' := pderiv (w3Sub 1) A₀
  set B₂0 := evalZeroVar w23SubB B₂
  set A₀01 := evalZeroVar w23SubB A₀'
  set A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁)
  obtain ⟨⟨hB20_ne, hA001_ne⟩, _, hE2⟩ := branchIIb_y1_dvd_A0_E1_E2 h hB0 hA000 hA010 hB1_y1 hA100_ne
  have hB2_A0' : B₂ * A₀01 = B₂0 * A₀' := by
    have h1 := (branchIIb_B2_ratio_indep_w23 h hB0 hA000 hA010 hB1_y1 hA100_ne).1
    have hB2_sp : B₂ = B₂0 + X w23SubB * pderiv w23SubB B₂ := by
      have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB B₁).trans ((degreeOf_pderiv_le (w3Sub 0) w23SubB (topBSub P)).trans (degreeOf_topBSub_le_one hMA w23SubB)))
      linear_combination h2
    have hA0'_sp : A₀' = A₀01 + X w23SubB * pderiv w23SubB A₀' := by
      have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB A₀).trans ((degreeOf_evalZeroVar_le (w3Sub 0) w23SubB (topASub P)).trans (degreeOf_topASub_le_one hMA w23SubB)))
      linear_combination h2
    change B₂0 * pderiv w23SubB A₀' = pderiv w23SubB B₂ * A₀01 at h1
    rw [hB2_sp, hA0'_sp]; linear_combination -X w23SubB * h1
  have hA_eq : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); linear_combination h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)); rwa [hB0, add_zero] at h1
  have hB1_eq : B₁ = X (w3Sub 1) * B₂ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 1) (topBSub P)).trans (degreeOf_topBSub_le_one hMA (w3Sub 1)))
    rwa [hB1_y1, add_zero] at h1
  have hA₀_eq : A₀ = X (w3Sub 1) * A₀' := by
    have h1 := decomp_w23_y1 A₀ (fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v))
    rw [show evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₀) = 0 from hA000,
      show evalZeroVar (w3Sub 1) (pderiv w23SubB A₀) = 0 from hA010, zero_add, mul_zero, zero_add] at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) w23SubB A₀).trans ((degreeOf_evalZeroVar_le (w3Sub 0) w23SubB (topASub P)).trans (degreeOf_topASub_le_one hMA w23SubB)))
    linear_combination h1 - X (w3Sub 1) * h2
  have hB20_deg : ∀ v, B₂0.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)))
  have hA001_deg : ∀ v, A₀01.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)))
  have hA100_deg : ∀ v, A₁00.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (degreeOf_topASub_le_one hMA v)))
  have hB20_y0 : w3Sub 0 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))))
  have hB20_y1 : w3Sub 1 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 1) (topBSub P)).trans (degreeOf_topBSub_le_one hMA (w3Sub 1))))
  have hA001_y0 : w3Sub 0 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 0) (topASub P)))
  have hA001_y1 : w3Sub 1 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le (w3Sub 0) (w3Sub 1) (topASub P)).trans (degreeOf_topASub_le_one hMA (w3Sub 1))))
  have hA100_y0 : w3Sub 0 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))))
  have hA100_y1 : w3Sub 1 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₁)
  -- Strip `[w3Sub 2, w3Sub 3, w13SubB, w12SubB]` from `(B₂0, A₀01)` into `(F, G)`.
  obtain ⟨F, G, hFd, hGd, hGne, hFsub, hGsub, hdead, hrel⟩ :=
    exists_reduced_ratio_of_dead_vars hB20_deg hA001_deg hA001_ne [w3Sub 2, w3Sub 3, w13SubB, w12SubB] (fun v hv ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hWy2
      · exact hWy3
      · exact hWw13
      · exact hWw12)
  have hFne : F ≠ 0 := fun h0 ↦ mul_ne_zero hB20_ne hGne (by rw [hrel, h0, mul_zero])
  have hA_L_ne (j : Fin 5) : lowerA4 (polyFn P) j ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero j (topASub_ne_zero_of_allDeg h)
  have hF_not_y (j : Fin 4) : w3Sub j ∉ F.vars := by
    fin_cases j
    · exact fun hm ↦ hB20_y0 (hFsub hm)
    · exact fun hm ↦ hB20_y1 (hFsub hm)
    · exact (hdead (w3Sub 2) (by simp)).1
    · exact (hdead (w3Sub 3) (by simp)).1
  have hG_not_y (j : Fin 4) : w3Sub j ∉ G.vars := by
    fin_cases j
    · exact fun hm ↦ hA001_y0 (hGsub hm)
    · exact fun hm ↦ hA001_y1 (hGsub hm)
    · exact (hdead (w3Sub 2) (by simp)).2
    · exact (hdead (w3Sub 3) (by simp)).2
  have hF_not_w23 : w23SubB ∉ F.vars := fun hm ↦ (notMem_vars_evalZeroVar w23SubB B₂) (hFsub hm)
  have hG_not_w23 : w23SubB ∉ G.vars := fun hm ↦ (notMem_vars_evalZeroVar w23SubB A₀') (hGsub hm)
  have hU_direct (j : Fin 5) (Q : MvPolynomial NonTop4 K) (hQy : ∀ l : Fin 4, w3Sub l ∉ Q.vars) (a : InitialData 4 K) :
      eval (upperProf P a j) Q = eval (a ∘ upperInitSub j) Q :=
    eval_upperProf_eq_eval_upperInitSub j Q hQy a
  -- Combinatorial properties of `(r, m, k, u, w_r)`.
  have hr234 : r = 2 ∨ r = 3 ∨ r = 4 := by rcases htriple with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hm0 : (0 : Fin 5) ≠ m := by rcases htriple with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
  have hrk : r ≠ k := by rcases htriple with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> decide
  have hrm : r ≠ m := by rcases htriple with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide
  have hmk : m ≠ k := by rcases htriple with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ <;> decide
  let e0m : InitialVertex 4 :=
    if m = 3 then edgeY5 0 3 (by decide)
    else if m = 2 then edgeY5 0 2 (by decide)
    else edgeY5 0 4 (by decide)
  let v5 : InitialVertex 4 := upperInitSub 1 u
  let ym : NonTop4 := upSlot r m
  let yk : NonTop4 := upSlot r k
  have hym_ne_wr : ym ≠ w_r := by
    rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
  have hym_ne_yk : ym ≠ yk := by
    rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
  have he0m_Lm : lowerInitSub m (w3Sub 0) = e0m := by
    rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> (dsimp only [e0m]; decide)
  have he0m_Ur : Cube.weight (Fin.insertNth r true w_r.1) < 4 ∧ upperInitSub r w_r = e0m := by
    rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> (dsimp only [e0m]; exact ⟨by decide, by decide⟩)
  have he0m_not_FG_L0 : e0m ∉ (rename (lowerInitSub 0) F).vars ∧ e0m ∉ (rename (lowerInitSub 0) G).vars := by
    rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hF_not_y 2 (by rwa [← lowerInitSub_injective 0 (hwe.trans (by dsimp only [e0m]; decide : e0m = lowerInitSub 0 (w3Sub 2)))])
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hG_not_y 2 (by rwa [← lowerInitSub_injective 0 (hwe.trans (by dsimp only [e0m]; decide : e0m = lowerInitSub 0 (w3Sub 2)))])
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hF_not_y 1 (by rwa [← lowerInitSub_injective 0 (hwe.trans (by dsimp only [e0m]; decide : e0m = lowerInitSub 0 (w3Sub 1)))])
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hG_not_y 1 (by rwa [← lowerInitSub_injective 0 (hwe.trans (by dsimp only [e0m]; decide : e0m = lowerInitSub 0 (w3Sub 1)))])
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hF_not_y 3 (by rwa [← lowerInitSub_injective 0 (hwe.trans (by dsimp only [e0m]; decide : e0m = lowerInitSub 0 (w3Sub 3)))])
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hG_not_y 3 (by rwa [← lowerInitSub_injective 0 (hwe.trans (by dsimp only [e0m]; decide : e0m = lowerInitSub 0 (w3Sub 3)))])
  have he0m_not_FG_U1 : e0m ∉ (rename (upperInitSub 1) F).vars ∧ e0m ∉ (rename (upperInitSub 1) G).vars := by
    have hlt_w (w : NonTop4) (hw : w ∈ F.vars ∨ w ∈ G.vars) : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4 := by
      have hnu : ∀ j : Fin 4, w ≠ w3Sub j := fun j h' ↦ by
        subst h'; rcases hw with hF | hG; exact hF_not_y j hF; exact hG_not_y j hG
      exact weight_insertNth_lt_four_of_ne_w3 1 w (hnu 0) (hnu 1) (hnu 2) (hnu 3)
    rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact (hdead w13SubB (by simp)).1 (by rwa [← eq_of_upperInitSub_eq 1 (hlt_w w (Or.inl hw)) (by decide) (hwe.trans (by dsimp only [e0m]; decide : e0m = upperInitSub 1 w13SubB))])
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact (hdead w13SubB (by simp)).2 (by rwa [← eq_of_upperInitSub_eq 1 (hlt_w w (Or.inr hw)) (by decide) (hwe.trans (by dsimp only [e0m]; decide : e0m = upperInitSub 1 w13SubB))])
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hF_not_w23 (by rwa [← eq_of_upperInitSub_eq 1 (hlt_w w (Or.inl hw)) (by decide) (hwe.trans (by dsimp only [e0m]; decide : e0m = upperInitSub 1 w23SubB))])
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hG_not_w23 (by rwa [← eq_of_upperInitSub_eq 1 (hlt_w w (Or.inr hw)) (by decide) (hwe.trans (by dsimp only [e0m]; decide : e0m = upperInitSub 1 w23SubB))])
    · refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact (hdead w12SubB (by simp)).1 (by rwa [← eq_of_upperInitSub_eq 1 (hlt_w w (Or.inl hw)) (by decide) (hwe.trans (by dsimp only [e0m]; decide : e0m = upperInitSub 1 w12SubB))])
      · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact (hdead w12SubB (by simp)).2 (by rwa [← eq_of_upperInitSub_eq 1 (hlt_w w (Or.inr hw)) (by decide) (hwe.trans (by dsimp only [e0m]; decide : e0m = upperInitSub 1 w12SubB))])
  have he0m_not_FG_Ur : e0m ∉ (rename (upperInitSub r) F).vars ∧ e0m ∉ (rename (upperInitSub r) G).vars := by
    have hlt_w (w : NonTop4) (hw : w ∈ F.vars ∨ w ∈ G.vars) : Cube.weight (Fin.insertNth r true w.1) < 4 := by
      have hnu : ∀ j : Fin 4, w ≠ w3Sub j := fun j h' ↦ by
        subst h'; rcases hw with hF | hG; exact hF_not_y j hF; exact hG_not_y j hG
      exact weight_insertNth_lt_four_of_ne_w3 r w (hnu 0) (hnu 1) (hnu 2) (hnu 3)
    refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
    · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
      have hwr : w = w_r := eq_of_upperInitSub_eq r (hlt_w w (Or.inl hw)) he0m_Ur.1 (hwe.trans he0m_Ur.2.symm)
      subst hwr
      rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact (hdead w13SubB (by simp)).1 hw
      · exact (hdead w13SubB (by simp)).1 hw
      · exact (hdead w12SubB (by simp)).1 hw
    · obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
      have hwr : w = w_r := eq_of_upperInitSub_eq r (hlt_w w (Or.inr hw)) he0m_Ur.1 (hwe.trans he0m_Ur.2.symm)
      subst hwr
      rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · exact (hdead w13SubB (by simp)).2 hw
      · exact (hdead w13SubB (by simp)).2 hw
      · exact (hdead w12SubB (by simp)).2 hw
  have he0m_not_L1 (Q : MvPolynomial NonTop4 K) : e0m ∉ (rename (lowerInitSub 1) Q).vars := fun hm ↦ by
    obtain ⟨w, _, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
    have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) hwe
    simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at h1
    have hb1 : e0m.1 1 = true := by rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> (dsimp only [e0m]; decide)
    exact Bool.noConfusion (h1.trans hb1)
  -- Substitute `B₂0 * G = A₀01 * F` into `(E2)` (`r`): gives `Knum * A₁00(U_r) = Kden * A₀01(U_r)`!
  let Knum : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) F * rename (lowerInitSub 1) G * rename (upperInitSub 1) F * rename (upperInitSub r) G
  let Kden : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 1) F * rename (lowerInitSub 0) G *
      (rename (upperInitSub r) F * rename (upperInitSub 1) G - rename (upperInitSub 1) F * rename (upperInitSub r) G)
  have hKnum_ne : Knum ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hFne) (rename_lowerInitSub_ne_zero 1 hGne))
      (rename_upperInitSub_ne_zero 1 (hF_not_y 0) (hF_not_y 1) (hF_not_y 2) (hF_not_y 3) hFne))
      (rename_upperInitSub_ne_zero r (hG_not_y 0) (hG_not_y 1) (hG_not_y 2) (hG_not_y 3) hGne)
  have hKnum_e0m : e0m ∉ Knum.vars :=
    notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem he0m_not_FG_L0.1 (he0m_not_L1 G)) he0m_not_FG_U1.1) he0m_not_FG_Ur.2
  have hKden_e0m : e0m ∉ Kden.vars :=
    notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (he0m_not_L1 F) he0m_not_FG_L0.2)
      (notMem_vars_sub_of_notMem (notMem_vars_mul_of_notMem he0m_not_FG_Ur.1 he0m_not_FG_U1.2)
        (notMem_vars_mul_of_notMem he0m_not_FG_U1.1 he0m_not_FG_Ur.2))
  have hE2_K : ∀ (a : InitialData 4 K), (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) →
      eval a Knum * eval (upperProf P a r) A₁00 = eval a Kden * eval (upperProf P a r) A₀01 := by
    have hpoly : Knum * clearedUpperEval P r A₁00 - Kden * clearedUpperEval P r A₀01 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := rename (lowerInitSub 0) A₀01 * rename (lowerInitSub 1) A₀01 * clearedUpperEval P 1 A₀01 *
          ∏ j : Fin 5, lowerA4 (polyFn P) j)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hA001_ne)
          (rename_lowerInitSub_ne_zero 1 hA001_ne)) (clearedUpperEval_ne_zero h 1 hA001_deg hA001_ne))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_
      simp only [map_mul, map_prod, eval_rename] at ha
      have haA0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have haA1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
        fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
      have haU1 : eval (upperProf P a 1) A₀01 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 1 hA001_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
      have h1 := hE2 r hr234 a haA
      have hrL0 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hrel
      have hrL1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hrel
      have hrU1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hrel
      have hrUr := congrArg (MvPolynomial.eval (upperProf P a r)) hrel
      simp only [map_mul] at hrL0 hrL1 hrU1 hrUr
      have hfac : (eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 1) A₀01) *
          (eval a Knum * eval (upperProf P a r) A₁00 - eval a Kden * eval (upperProf P a r) A₀01) = 0 := by
        dsimp only [Knum, Kden]
        simp only [map_mul, map_sub, eval_rename, ← hU_direct 1 F hF_not_y, ← hU_direct 1 G hG_not_y,
          ← hU_direct r F hF_not_y, ← hU_direct r G hG_not_y]
        linear_combination
          eval (a ∘ lowerInitSub 0) G * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 1) G * eval (upperProf P a r) G * h1 -
          eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 1) B₂0 * eval (upperProf P a 1) G * eval (upperProf P a r) G * eval (upperProf P a r) A₀01 * hrL1 -
          eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a 1) B₂0 * eval (upperProf P a 1) G * eval (upperProf P a r) G * eval (upperProf P a r) A₁00 * hrL0 -
          eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 0) G * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a r) G * eval (upperProf P a r) A₀01 * hrU1 -
          eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) G * eval (upperProf P a r) G * eval (upperProf P a r) A₁00 * hrU1 +
          eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 0) G * eval (upperProf P a 1) A₀01 * eval (upperProf P a 1) G * eval (upperProf P a r) B₂0 * eval (upperProf P a r) G * hrL1 +
          eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 0) G * eval (a ∘ lowerInitSub 1) F * eval (upperProf P a 1) A₀01 * eval (upperProf P a 1) G * hrUr
      have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero haA0 haA1) haU1)
      simp only [map_sub, map_mul, eval_clearedUpperEval r hA100_deg a (fun j _ ↦ haA j),
        eval_clearedUpperEval r hA001_deg a (fun j _ ↦ haA j)]
      linear_combination (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) * hinner
    intro a haA
    have h1 := congrArg (MvPolynomial.eval a) hpoly
    simp only [map_zero, map_sub, map_mul, eval_clearedUpperEval r hA100_deg a (fun j _ ↦ haA j),
      eval_clearedUpperEval r hA001_deg a (fun j _ ↦ haA j)] at h1
    have hfac : (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) *
        (eval a Knum * eval (upperProf P a r) A₁00 - eval a Kden * eval (upperProf P a r) A₀01) = 0 := by
      linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j))
  -- Expand `A₀01` and `A₁00` in `(w_r, ym)` and extract `e0m^0, e0m^1, e0m^2`!
  let a00 := evalZeroVar w_r (evalZeroVar ym A₀01)
  let a10 := pderiv w_r (evalZeroVar ym A₀01)
  let a01 := evalZeroVar w_r (pderiv ym A₀01)
  let a11 := pderiv w_r (pderiv ym A₀01)
  let c00 := evalZeroVar w_r (evalZeroVar ym A₁00)
  let c10 := pderiv w_r (evalZeroVar ym A₁00)
  let c01 := evalZeroVar w_r (pderiv ym A₁00)
  let c11 := pderiv w_r (pderiv ym A₁00)
  have hdecomp (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
      Q = evalZeroVar w_r (evalZeroVar ym Q) + X w_r * pderiv w_r (evalZeroVar ym Q) +
        X ym * (evalZeroVar w_r (pderiv ym Q) + X w_r * pderiv w_r (pderiv ym Q)) := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hQd ym)
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le ym w_r Q).trans (hQd w_r))
    have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le ym w_r Q).trans (hQd w_r))
    linear_combination h1 + h2 + X ym * h3
  have hUr_e0m_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (hQym : ym ∉ Q.vars) (hQwr : w_r ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e0m s) r) Q = eval (upperProf P a r) Q := by
    refine eval_upperProf_update_indep hMA r e0m Q (fun w hw _ heq ↦ ?_) (fun j hj hmem ↦ ?_) a s
    · have hw' : w = w_r := eq_of_insertNth_eq_upperInitSub r w w_r _ he0m_Ur.1 heq he0m_Ur.2
      exact hQwr (hw' ▸ hw)
    · by_cases hj0 : j = 0
      · subst hj0; exact False.elim (hQy0 (by rwa [show upSlot r 0 = w3Sub 0 by rcases htriple with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide] at hmem))
      · by_cases hjm : j = m
        · subst hjm; exact False.elim (hQym hmem)
        · rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
            (simp only [e0m, ↓reduceIte, show (2 : Fin 5) ≠ 3 by decide, show (4 : Fin 5) ≠ 3 by decide,
              show (4 : Fin 5) ≠ 2 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hj0, hjm⟩)
  have ha00d : ∀ v, a00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA001_deg v))
  have ha10d : ∀ v, a10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA001_deg v))
  have ha01d : ∀ v, a01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA001_deg v))
  have ha11d : ∀ v, a11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA001_deg v))
  have hc00d : ∀ v, c00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA100_deg v))
  have hc10d : ∀ v, c10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA100_deg v))
  have hc01d : ∀ v, c01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA100_deg v))
  have hc11d : ∀ v, c11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA100_deg v))
  have hK_e0m_coeffs : ∀ (a : InitialData 4 K), (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) →
      (eval a Knum * eval (upperProf P a r) c00 = eval a Kden * eval (upperProf P a r) a00) ∧
      (eval (a ∘ lowerInitSub m) G * (eval a Knum * eval (upperProf P a r) c10 - eval a Kden * eval (upperProf P a r) a10) =
        eval (a ∘ lowerInitSub m) F * (eval a Knum * eval (upperProf P a r) c01 - eval a Kden * eval (upperProf P a r) a01)) ∧
      (eval (a ∘ lowerInitSub m) A₁ * (eval a Knum * eval (upperProf P a r) c10 - eval a Kden * eval (upperProf P a r) a10) =
        eval (a ∘ lowerInitSub m) B₁ * (eval a Knum * eval (upperProf P a r) c11 - eval a Kden * eval (upperProf P a r) a11)) := by
    -- Extract the 3 polynomial identities on the Zariski-open locus where `A₀(L_m), G(L_m), A₀01(L_m), y₁(L_m) ≠ 0`,
    -- then propagate to all `a` with `haA` via `clearedUpperEval`.
    have hpoly_all :
        (Knum * clearedUpperEval P r c00 - Kden * clearedUpperEval P r a00 = 0) ∧
        (rename (lowerInitSub m) G * (Knum * clearedUpperEval P r c10 - Kden * clearedUpperEval P r a10) -
          rename (lowerInitSub m) F * (Knum * clearedUpperEval P r c01 - Kden * clearedUpperEval P r a01) = 0) ∧
        (rename (lowerInitSub m) A₁ * (Knum * clearedUpperEval P r c10 - Kden * clearedUpperEval P r a10) -
          rename (lowerInitSub m) B₁ * (Knum * clearedUpperEval P r c11 - Kden * clearedUpperEval P r a11) = 0) := by
      have hA0_ne : A₀ ≠ 0 := fun h0 ↦ hA001_ne (by show evalZeroVar w23SubB (pderiv (w3Sub 1) A₀) = 0; rw [h0, map_zero, map_zero])
      have hcore : ∀ (a : InitialData 4 K),
          eval (a ∘ lowerInitSub m) A₀ ≠ 0 → eval (a ∘ lowerInitSub m) A₀01 ≠ 0 →
          eval (a ∘ lowerInitSub m) G ≠ 0 → (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) →
          (eval a Knum * eval (upperProf P a r) c00 - eval a Kden * eval (upperProf P a r) a00 = 0) ∧
          (eval (a ∘ lowerInitSub m) G * (eval a Knum * eval (upperProf P a r) c10 - eval a Kden * eval (upperProf P a r) a10) -
            eval (a ∘ lowerInitSub m) F * (eval a Knum * eval (upperProf P a r) c01 - eval a Kden * eval (upperProf P a r) a01) = 0) ∧
          (eval (a ∘ lowerInitSub m) A₁ * (eval a Knum * eval (upperProf P a r) c10 - eval a Kden * eval (upperProf P a r) a10) -
            eval (a ∘ lowerInitSub m) B₁ * (eval a Knum * eval (upperProf P a r) c11 - eval a Kden * eval (upperProf P a r) a11) = 0) := by
        intro a haA0m haA001m haGm haA
        let A0m := eval (a ∘ lowerInitSub m) A₀; let A1m := eval (a ∘ lowerInitSub m) A₁; let B1m := eval (a ∘ lowerInitSub m) B₁
        let h00 := eval a Knum * eval (upperProf P a r) c00 - eval a Kden * eval (upperProf P a r) a00
        let h10 := eval a Knum * eval (upperProf P a r) c10 - eval a Kden * eval (upperProf P a r) a10
        let h01 := eval a Knum * eval (upperProf P a r) c01 - eval a Kden * eval (upperProf P a r) a01
        let h11 := eval a Knum * eval (upperProf P a r) c11 - eval a Kden * eval (upperProf P a r) a11
        let Gbad : MvPolynomial (InitialVertex 4) K := ∏ j : Fin 5, lowerA4 (polyFn P) j
        let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e0m then Polynomial.X else Polynomial.C (a x)) Gbad
        have hbadP_ev (s : K) : badP.eval s = eval (update a e0m s) Gbad := by
          dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
          | C k => simp
          | add f g hf hg => simp [hf, hg]
          | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e0m <;> simp [hx]
        have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
          have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e0m)) h0
          rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
          dsimp only [Gbad] at hev; rw [map_prod] at hev
          exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ haA j) hev
        have hq := quad_coeffs_eq_zero_outside
          (A0m * h00) (A0m * h10 + A1m * h00 - B1m * h01) (A1m * h10 - B1m * h11) badP hbadP_ne fun s hs ↦ by
            rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
            have hsA : ∀ j : Fin 5, eval (update a e0m s) (lowerA4 (polyFn P) j) ≠ 0 :=
              fun j ↦ (Finset.prod_ne_zero_iff.mp hs) j (Finset.mem_univ j)
            have hE := hE2_K (update a e0m s) hsA
            rw [eval_update_of_notMem hKnum_e0m, eval_update_of_notMem hKden_e0m] at hE
            have hZm : lowerZ P id (update a e0m s) m = -(s * B1m) / (A0m + s * A1m) := by
              rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq m e0m (w3Sub 0) he0m_Lm.symm a s, hB_eq, hA_eq]
              simp only [map_add, map_mul, eval_X, update_self,
                show eval (update (a ∘ lowerInitSub m) (w3Sub 0) s) A₀ = A0m from
                  eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub 0) (topASub P)) (a ∘ lowerInitSub m) s,
                show eval (update (a ∘ lowerInitSub m) (w3Sub 0) s) A₁ = A1m from
                  eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) (a ∘ lowerInitSub m) s,
                show eval (update (a ∘ lowerInitSub m) (w3Sub 0) s) B₁ = B1m from
                  eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))) (a ∘ lowerInitSub m) s]
            have hAm_s : A0m + s * A1m ≠ 0 := by
              have hmA := hsA m; rw [lowerA4_eq_rename_topASub hMA, eval_rename,
                comp_update_lowerInitSub_eq m e0m (w3Sub 0) he0m_Lm.symm a s, hA_eq] at hmA
              simp only [map_add, map_mul, eval_X, update_self,
                show eval (update (a ∘ lowerInitSub m) (w3Sub 0) s) A₀ = A0m from
                  eval_update_of_notMem (notMem_vars_evalZeroVar (w3Sub 0) (topASub P)) (a ∘ lowerInitSub m) s,
                show eval (update (a ∘ lowerInitSub m) (w3Sub 0) s) A₁ = A1m from
                  eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))) (a ∘ lowerInitSub m) s] at hmA
              exact hmA
            have hUr_wr : upperProf P (update a e0m s) r w_r = s := by
              rw [upperProf_eq_of_upperInitSub _ r w_r he0m_Ur.1 he0m_Ur.2, update_self]
            have hUr_ym : upperProf P (update a e0m s) r ym = lowerZ P id (update a e0m s) m :=
              upperProf_upSlot P _ hrm.symm
            have hd1 : A₁00 = c00 + X w_r * c10 + X ym * (c01 + X w_r * c11) := hdecomp A₁00 hA100_deg
            have hd2 : A₀01 = a00 + X w_r * a10 + X ym * (a01 + X w_r * a11) := hdecomp A₀01 hA001_deg
            rw [hd1, hd2] at hE
            simp only [map_add, map_mul, eval_X, hUr_wr, hUr_ym, hZm,
              hUr_e0m_ind c00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y0))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₁00)) (notMem_vars_evalZeroVar w_r _) a s,
              hUr_e0m_ind c10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₁00)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA100_deg w_r))) a s,
              hUr_e0m_ind c01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y0))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA100_deg ym))) (notMem_vars_evalZeroVar w_r _) a s,
              hUr_e0m_ind c11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA100_deg ym))) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA100_deg w_r))) a s,
              hUr_e0m_ind a00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y0))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₀01)) (notMem_vars_evalZeroVar w_r _) a s,
              hUr_e0m_ind a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA001_deg w_r))) a s,
              hUr_e0m_ind a01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y0))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA001_deg ym))) (notMem_vars_evalZeroVar w_r _) a s,
              hUr_e0m_ind a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA001_deg ym))) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA001_deg w_r))) a s] at hE
            field_simp [hAm_s] at hE
            dsimp only [h00, h10, h01, h11]; linear_combination hE
        have hh00 : h00 = 0 := (mul_eq_zero.mp hq.1).resolve_left haA0m
        have hh1 : A0m * h10 - B1m * h01 = 0 := by
          have h21 := hq.2.1; rw [hh00, mul_zero, add_zero] at h21; exact h21
        -- Replace `(B1m, A0m)` by `(F(L_m), G(L_m))` using `B₁ = y₁ B₂`, `A₀ = y₁ A₀'`, `B₂ * A₀01 = B₂0 * A₀'`, `B₂0 * G = A₀01 * F`!
        have hrat : A0m * eval (a ∘ lowerInitSub m) F = B1m * eval (a ∘ lowerInitSub m) G := by
          have h1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub m)) hB2_A0'
          have h2 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub m)) hrel
          have hA0e : A0m = (a ∘ lowerInitSub m) (w3Sub 1) * eval (a ∘ lowerInitSub m) A₀' := by
            dsimp only [A0m]; rw [hA₀_eq, map_mul, eval_X]
          have hB1e : B1m = (a ∘ lowerInitSub m) (w3Sub 1) * eval (a ∘ lowerInitSub m) B₂ := by
            dsimp only [B1m]; rw [hB1_eq, map_mul, eval_X]
          simp only [map_mul] at h1 h2
          have hfac : eval (a ∘ lowerInitSub m) A₀01 * (A0m * eval (a ∘ lowerInitSub m) F - B1m * eval (a ∘ lowerInitSub m) G) = 0 := by
            rw [hA0e, hB1e]
            linear_combination (a ∘ lowerInitSub m) (w3Sub 1) * (-eval (a ∘ lowerInitSub m) A₀' * h2 - eval (a ∘ lowerInitSub m) G * h1)
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left haA001m)
        have hh1_FG : eval (a ∘ lowerInitSub m) G * h10 - eval (a ∘ lowerInitSub m) F * h01 = 0 := by
          have hfac : A0m * (eval (a ∘ lowerInitSub m) G * h10 - eval (a ∘ lowerInitSub m) F * h01) = 0 := by
            linear_combination eval (a ∘ lowerInitSub m) G * hh1 - h01 * hrat
          exact (mul_eq_zero.mp hfac).resolve_left haA0m
        exact ⟨hh00, hh1_FG, hq.2.2⟩
      let Gopen : MvPolynomial (InitialVertex 4) K :=
        rename (lowerInitSub m) A₀ * rename (lowerInitSub m) A₀01 * rename (lowerInitSub m) G * ∏ j : Fin 5, lowerA4 (polyFn P) j
      have hGopen : Gopen ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero m hA0_ne) (rename_lowerInitSub_ne_zero m hA001_ne))
          (rename_lowerInitSub_ne_zero m hGne)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)
      refine ⟨?_, ?_, ?_⟩ <;>
        · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Gopen) hGopen fun a ha ↦ ?_
          simp only [Gopen, map_mul, map_prod, eval_rename] at ha
          have haA0m := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
          have haA001m := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
          have haGm := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
          have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
            fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
          obtain ⟨h0, h1, h2⟩ := hcore a haA0m haA001m haGm haA
          simp only [map_sub, map_mul, eval_rename,
            eval_clearedUpperEval r ha00d a (fun j _ ↦ haA j), eval_clearedUpperEval r hc00d a (fun j _ ↦ haA j),
            eval_clearedUpperEval r ha10d a (fun j _ ↦ haA j), eval_clearedUpperEval r hc10d a (fun j _ ↦ haA j),
            eval_clearedUpperEval r ha01d a (fun j _ ↦ haA j), eval_clearedUpperEval r hc01d a (fun j _ ↦ haA j),
            eval_clearedUpperEval r ha11d a (fun j _ ↦ haA j), eval_clearedUpperEval r hc11d a (fun j _ ↦ haA j)]
          first
          | linear_combination (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) * h0
          | linear_combination (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) * h1
          | linear_combination (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) * h2
    intro a haA
    have ha00d : ∀ v, a00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA001_deg v))
    have ha10d : ∀ v, a10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA001_deg v))
    have ha01d : ∀ v, a01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA001_deg v))
    have ha11d : ∀ v, a11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA001_deg v))
    have hc00d : ∀ v, c00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA100_deg v))
    have hc10d : ∀ v, c10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA100_deg v))
    have hc01d : ∀ v, c01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA100_deg v))
    have hc11d : ∀ v, c11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA100_deg v))
    have hpr := Finset.prod_ne_zero_iff.mpr fun j (_ : j ∈ Finset.univ.erase r) ↦ haA j
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrArg (MvPolynomial.eval a) hpoly_all.1
      simp only [map_zero, map_sub, map_mul, eval_clearedUpperEval r hc00d a (fun j _ ↦ haA j),
        eval_clearedUpperEval r ha00d a (fun j _ ↦ haA j)] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) *
        (eval a Knum * eval (upperProf P a r) c00 - eval a Kden * eval (upperProf P a r) a00) = 0 by linear_combination h1)).resolve_left hpr)
    · have h1 := congrArg (MvPolynomial.eval a) hpoly_all.2.1
      simp only [map_zero, map_sub, map_mul, eval_rename, eval_clearedUpperEval r hc10d a (fun j _ ↦ haA j),
        eval_clearedUpperEval r ha10d a (fun j _ ↦ haA j), eval_clearedUpperEval r hc01d a (fun j _ ↦ haA j),
        eval_clearedUpperEval r ha01d a (fun j _ ↦ haA j)] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) *
        (eval (a ∘ lowerInitSub m) G * (eval a Knum * eval (upperProf P a r) c10 - eval a Kden * eval (upperProf P a r) a10) -
          eval (a ∘ lowerInitSub m) F * (eval a Knum * eval (upperProf P a r) c01 - eval a Kden * eval (upperProf P a r) a01)) = 0 by
            linear_combination h1)).resolve_left hpr)
    · have h1 := congrArg (MvPolynomial.eval a) hpoly_all.2.2
      simp only [map_zero, map_sub, map_mul, eval_rename, eval_clearedUpperEval r hc10d a (fun j _ ↦ haA j),
        eval_clearedUpperEval r ha10d a (fun j _ ↦ haA j), eval_clearedUpperEval r hc11d a (fun j _ ↦ haA j),
        eval_clearedUpperEval r ha11d a (fun j _ ↦ haA j)] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) *
        (eval (a ∘ lowerInitSub m) A₁ * (eval a Knum * eval (upperProf P a r) c10 - eval a Kden * eval (upperProf P a r) a10) -
          eval (a ∘ lowerInitSub m) B₁ * (eval a Knum * eval (upperProf P a r) c11 - eval a Kden * eval (upperProf P a r) a11)) = 0 by
            linear_combination h1)).resolve_left hpr)
  -- Helper 1: If `Knum * D1 = Kden * D2` where `D1, D2` are indep of `v5` and `D2 ≠ 0` on the open locus,
  -- then `pairWronskian F G u = 0`!
  have hkill_from_K_indep (D1 D2 : InitialData 4 K → K)
      (hD_ind : ∀ a s, D1 (update a v5 s) = D1 a ∧ D2 (update a v5 s) = D2 a)
      (hD_eq : ∀ a, (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) → eval a Knum * D1 a = eval a Kden * D2 a)
      (Gnz : MvPolynomial (InitialVertex 4) K) (hGnz_ne : Gnz ≠ 0)
      (hD2_ne : ∀ a, eval a Gnz ≠ 0 → (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) → D2 a ≠ 0) :
      pairWronskian B₂0 A₀01 u = 0 := by
    have hv5_bit0 : v5.1 0 = true := by rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
    have hv5_bit1 : v5.1 1 = true := by rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
    have hv5_bitr : v5.1 r = false := by rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
    have hnot_L01Ur (Q : MvPolynomial NonTop4 K) (hQy : ∀ j : Fin 4, w3Sub j ∉ Q.vars) :
        v5 ∉ (rename (lowerInitSub 0) Q).vars ∧ v5 ∉ (rename (lowerInitSub 1) Q).vars ∧ v5 ∉ (rename (upperInitSub r) Q).vars := by
      refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, notMem_vars_rename_upperInitSub_of_bit_false r v5 hv5_bitr (hQy 0) (hQy 1) (hQy 2) (hQy 3)⟩
      · obtain ⟨w, _, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) hwe; simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at h1
        exact Bool.noConfusion (h1.trans hv5_bit0)
      · obtain ⟨w, _, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) hwe; simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at h1
        exact Bool.noConfusion (h1.trans hv5_bit1)
    have hWF : pairWronskian F G u = 0 := by
      have hWnot (j : Fin 4) : w3Sub j ∉ (pairWronskian F G u).vars := by
        dsimp only [pairWronskian]
        exact notMem_vars_sub_of_notMem
          (notMem_vars_mul_of_notMem (notMem_vars_pd_of_notMem _ _ _ (hF_not_y j)) (hG_not_y j))
          (notMem_vars_mul_of_notMem (hF_not_y j) (notMem_vars_pd_of_notMem _ _ _ (hG_not_y j)))
      refine (rename_upperInitSub_eq_zero_iff 1 (hWnot 0) (hWnot 1) (hWnot 2) (hWnot 3)).mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := Gnz * rename (lowerInitSub 1) F * rename (lowerInitSub 0) G * rename (upperInitSub r) F *
          ∏ j : Fin 5, lowerA4 (polyFn P) j)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hGnz_ne (rename_lowerInitSub_ne_zero 1 hFne))
          (rename_lowerInitSub_ne_zero 0 hGne))
          (rename_upperInitSub_ne_zero r (hF_not_y 0) (hF_not_y 1) (hF_not_y 2) (hF_not_y 3) hFne))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_)
      simp only [map_mul, map_prod, eval_rename] at ha
      have haGnz := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haFL1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haGL0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have haFUr := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
        fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
      have haD2 := hD2_ne a haGnz haA
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ j : Fin 5, lowerA4 (polyFn P) j
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = v5 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a v5 s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C k => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = v5 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a v5)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ haA j) hev
      let F10 := eval (a ∘ upperInitSub 1) (evalZeroVar u F); let F11 := eval (a ∘ upperInitSub 1) (pderiv u F)
      let G10 := eval (a ∘ upperInitSub 1) (evalZeroVar u G); let G11 := eval (a ∘ upperInitSub 1) (pderiv u G)
      let C1 := eval (a ∘ lowerInitSub 0) F * eval (a ∘ lowerInitSub 1) G * eval (a ∘ upperInitSub r) G * D1 a +
        eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 0) G * eval (a ∘ upperInitSub r) G * D2 a
      let C2 := eval (a ∘ lowerInitSub 1) F * eval (a ∘ lowerInitSub 0) G * eval (a ∘ upperInitSub r) F * D2 a
      have hlin := lin_coeffs_eq_zero_outside (C1 * F10 - C2 * G10) (C1 * F11 - C2 * G11) badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ j : Fin 5, eval (update a v5 s) (lowerA4 (polyFn P) j) ≠ 0 :=
          fun j ↦ (Finset.prod_ne_zero_iff.mp hs) j (Finset.mem_univ j)
        have heq := hD_eq (update a v5 s) hsA
        rw [(hD_ind a s).1, (hD_ind a s).2] at heq
        dsimp only [Knum, Kden] at heq
        simp only [map_mul, map_sub,
          eval_update_of_notMem (hnot_L01Ur F hF_not_y).1, eval_update_of_notMem (hnot_L01Ur G hG_not_y).1,
          eval_update_of_notMem (hnot_L01Ur F hF_not_y).2.1, eval_update_of_notMem (hnot_L01Ur G hG_not_y).2.1,
          eval_update_of_notMem (hnot_L01Ur F hF_not_y).2.2, eval_update_of_notMem (hnot_L01Ur G hG_not_y).2.2] at heq
        have hcomp_U1_ev (Q : MvPolynomial NonTop4 K) (hQy : ∀ j : Fin 4, w3Sub j ∉ Q.vars) :
            eval (update a v5 s ∘ upperInitSub 1) Q = eval (update (a ∘ upperInitSub 1) u s) Q := by
          have hu_lt : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by
            rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
          refine eval_congr_vars fun w hw ↦ ?_
          dsimp only [Function.comp_apply]
          by_cases hwu : w = u
          · subst hwu; simp [v5]
          · have hw_lt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4 :=
              weight_insertNth_lt_four_of_ne_w3 1 w (fun h' ↦ hQy 0 (h' ▸ hw)) (fun h' ↦ hQy 1 (h' ▸ hw))
                (fun h' ↦ hQy 2 (h' ▸ hw)) (fun h' ↦ hQy 3 (h' ▸ hw))
            have hne : upperInitSub 1 w ≠ v5 := fun h1 ↦ hwu (eq_of_upperInitSub_eq 1 hw_lt hu_lt h1)
            rw [update_of_ne hne, update_of_ne hwu]; rfl
        simp only [eval_rename, hcomp_U1_ev F hF_not_y, hcomp_U1_ev G hG_not_y,
          eval_update_linear (hFd u), eval_update_linear (hGd u)] at heq
        linear_combination heq
      have hW_ev : C2 * eval (a ∘ upperInitSub 1) (pairWronskian F G u) = 0 := by
        rw [pairWronskian_eq_pderiv_evalZeroVar (hFd u) (hGd u)]
        simp only [map_sub, map_mul]
        linear_combination F10 * hlin.2 - F11 * hlin.1
      rw [eval_rename]
      exact (mul_eq_zero.mp hW_ev).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero haFL1 haGL0) haFUr) haD2)
    exact pairWronskian_zero_of_cross_eq hGne hrel hWF
  -- Helper 2 (fallback): If `F0(U_r) * G(L_m) = G0(U_r) * F(L_m)` with `G0 ≠ 0`, `y₀, y₁, ym ∉ F0.vars ∪ G0.vars`,
  -- then `vk = edgeY5 r k` kills `pairWronskian F0 G0 yk = 0`, and then `vLm = lowerInitSub m u` kills `pairWronskian B₂0 A₀01 u = 0`!
  have hkill_from_fallback (F0 G0 : MvPolynomial NonTop4 K)
      (hF0d : ∀ v, F0.degreeOf v ≤ 1) (hG0d : ∀ v, G0.degreeOf v ≤ 1) (hG0ne : G0 ≠ 0)
      (hF0y0 : w3Sub 0 ∉ F0.vars) (hF0y1 : w3Sub 1 ∉ F0.vars) (hF0ym : ym ∉ F0.vars)
      (hG0y0 : w3Sub 0 ∉ G0.vars) (hG0y1 : w3Sub 1 ∉ G0.vars) (hG0ym : ym ∉ G0.vars)
      (hcr : ∀ a, (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) →
        eval (upperProf P a r) F0 * eval (a ∘ lowerInitSub m) G = eval (upperProf P a r) G0 * eval (a ∘ lowerInitSub m) F) :
      pairWronskian B₂0 A₀01 u = 0 := by
    -- 1) Kill `pairWronskian F0 G0 yk = 0` via `vk = edgeY5 r k`!
    let vk : InitialVertex 4 :=
      if r = 2 then edgeY5 2 4 (by decide)
      else if r = 4 then edgeY5 4 3 (by decide)
      else edgeY5 3 2 (by decide)
    let sk : NonTop4 := ⟨lagW3 (dIdx k r), lagW3_ne_top4V _⟩
    have hvk_Lk : vk = lowerInitSub k sk := by
      rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> (dsimp only [vk, sk]; decide)
    have hW_F0G0_yk : pairWronskian F0 G0 yk = 0 := by
      have hWk_ne : rename (lowerInitSub k) (wronskianSub P sk) ≠ 0 :=
        rename_lowerInitSub_ne_zero k (wronskianSub_ne_zero h.irreducible h.fullSupport hMA sk)
      refine eq_zero_of_eval_upperProf_zero h r (pairWronskian F0 G0 yk)
        (rename (lowerInitSub k) (wronskianSub P sk) * rename (lowerInitSub m) G)
        (mul_ne_zero hWk_ne (rename_lowerInitSub_ne_zero m hGne)) fun a haH haA ↦ ?_
      rw [map_mul] at haH
      have haWk := left_ne_zero_of_mul haH
      have haGm : eval (a ∘ lowerInitSub m) G ≠ 0 := by simpa [eval_rename] using right_ne_zero_of_mul haH
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ j : Fin 5, lowerA4 (polyFn P) j
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = vk then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a vk s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = vk <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a vk)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ haA j) hev
      obtain ⟨s, hs⟩ := exists_eval_ne_zero_of_ne_zero_poly (Polynomial.X - Polynomial.C (a vk))
        (Polynomial.X_sub_C_ne_zero (a vk)) badP hbadP_ne
      rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hs
      have hsne : s ≠ a vk := sub_ne_zero.mp hs.1
      have hsA : ∀ j : Fin 5, eval (update a vk s) (lowerA4 (polyFn P) j) ≠ 0 :=
        fun j ↦ (Finset.prod_ne_zero_iff.mp hs.2) j (Finset.mem_univ j)
      have hLm_ind (Q : MvPolynomial NonTop4 K) : eval (update a vk s ∘ lowerInitSub m) Q = eval (a ∘ lowerInitSub m) Q := by
        refine eval_update_rename_lower_indep m vk ?_ a s Q
        rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> (dsimp only [vk]; decide)
      have hUr_vk_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
          (hQym : ym ∉ Q.vars) (hQyk : yk ∉ Q.vars) :
          eval (upperProf P (update a vk s) r) Q = eval (upperProf P a r) Q := by
        refine eval_upperProf_update_indep hMA r vk Q (fun w _ _ heq ↦ ?_) (fun j hj hmem ↦ ?_) a s
        · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 r) heq
          simp only [Fin.insertNth_apply_same] at h1
          have hbf : vk.1 r = false := by
            rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> (dsimp only [vk]; decide)
          exact Bool.noConfusion (h1.trans hbf)
        · by_cases hjk : j = k
          · subst hjk; exact False.elim (hQyk hmem)
          · rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
              (simp only [vk, ↓reduceIte, show (4 : Fin 5) ≠ 2 by decide, show (3 : Fin 5) ≠ 2 by decide,
                show (3 : Fin 5) ≠ 4 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hj, hjk⟩)
      have hZ_diff : lowerZ P id (update a vk s) k ≠ lowerZ P id a k := by
        have hdiff := eval_wronskianSub_two_point_diff' hMA k vk sk hvk_Lk a s (haA k) (hsA k)
        intro heq; rw [heq, sub_self, mul_zero] at hdiff
        rw [eval_rename] at haWk
        exact mul_ne_zero (sub_ne_zero.mpr hsne) haWk (by linear_combination -hdiff)
      have h1 := hcr a haA
      have h2 := hcr (update a vk s) hsA
      rw [hLm_ind G, hLm_ind F] at h2
      have hcross : eval (a ∘ lowerInitSub m) G *
          (eval (upperProf P (update a vk s) r) F0 * eval (upperProf P a r) G0 -
            eval (upperProf P a r) F0 * eval (upperProf P (update a vk s) r) G0) = 0 := by
        linear_combination eval (upperProf P a r) G0 * h2 - eval (upperProf P (update a vk s) r) G0 * h1
      have hcrU := (mul_eq_zero.mp hcross).resolve_left haGm
      have hstep (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1)
          (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQym : ym ∉ Q.vars) :
          eval (upperProf P (update a vk s) r) Q = eval (upperProf P a r) Q +
            (lowerZ P id (update a vk s) k - lowerZ P id a k) * eval (upperProf P a r) (pderiv yk Q) := by
        have hU1 : upperProf P (update a vk s) r yk = lowerZ P id (update a vk s) k := upperProf_upSlot P _ hrk.symm
        have hU0 : upperProf P a r yk = lowerZ P id a k := upperProf_upSlot P _ hrk.symm
        have hlin := eq_X_mul_pderiv_add_evalZeroVar (hQd yk)
        have he1 := congrArg (MvPolynomial.eval (upperProf P (update a vk s) r)) hlin
        have he0 := congrArg (MvPolynomial.eval (upperProf P a r)) hlin
        simp only [map_add, map_mul, eval_X, hU1, hU0,
          hUr_vk_ind (pderiv yk Q) (notMem_vars_pd_of_notMem _ _ _ hQy0) (notMem_vars_pd_of_notMem _ _ _ hQy1)
            (notMem_vars_pd_of_notMem _ _ _ hQym) (notMem_vars_pderiv_of_degreeOf_le_one (hQd yk)),
          hUr_vk_ind (evalZeroVar yk Q) (notMem_vars_ez_of_notMem _ _ _ hQy0) (notMem_vars_ez_of_notMem _ _ _ hQy1)
            (notMem_vars_ez_of_notMem _ _ _ hQym) (notMem_vars_evalZeroVar yk Q)] at he1 he0
        linear_combination he1 - he0
      rw [hstep F0 hF0d hF0y0 hF0y1 hF0ym, hstep G0 hG0d hG0y0 hG0y1 hG0ym] at hcrU
      have hWfac : (lowerZ P id (update a vk s) k - lowerZ P id a k) *
          eval (upperProf P a r) (pairWronskian F0 G0 yk) = 0 := by
        rw [pairWronskian, map_sub, map_mul, map_mul]; linear_combination hcrU
      exact (mul_eq_zero.mp hWfac).resolve_left (sub_ne_zero.mpr hZ_diff)
    -- 2) Strip `yk` from `(F0, G0)` into `(F0', G0')` with ALL `w3Sub j` dead, then `pderiv (lowerInitSub m u)` kills `W_u(F, G) = 0`!
    obtain ⟨F0', G0', hF0'd, hG0'd, hG0'ne, hF0'sub, hG0'sub, hdead0, hrel0⟩ :=
      exists_reduced_ratio_of_dead_vars hF0d hG0d hG0ne [yk] (fun v hv ↦ by simp at hv; subst hv; exact hW_F0G0_yk)
    have hF0'_not_y (j : Fin 4) : w3Sub j ∉ F0'.vars := by
      rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · fin_cases j
        · exact fun hm ↦ hF0y0 (hF0'sub hm)
        · exact fun hm ↦ hF0y1 (hF0'sub hm)
        · exact fun hm ↦ hF0ym (by rw [show ym = w3Sub 2 by decide]; exact hF0'sub hm)
        · exact fun hm ↦ (hdead0 yk (by simp)).1 (by rw [show yk = w3Sub 3 by decide]; exact hm)
      · fin_cases j
        · exact fun hm ↦ hF0y0 (hF0'sub hm)
        · exact fun hm ↦ hF0y1 (hF0'sub hm)
        · exact fun hm ↦ hF0ym (by rw [show ym = w3Sub 2 by decide]; exact hF0'sub hm)
        · exact fun hm ↦ (hdead0 yk (by simp)).1 (by rw [show yk = w3Sub 3 by decide]; exact hm)
      · fin_cases j
        · exact fun hm ↦ hF0y0 (hF0'sub hm)
        · exact fun hm ↦ hF0y1 (hF0'sub hm)
        · exact fun hm ↦ (hdead0 yk (by simp)).1 (by rw [show yk = w3Sub 2 by decide]; exact hm)
        · exact fun hm ↦ hF0ym (by rw [show ym = w3Sub 3 by decide]; exact hF0'sub hm)
    have hG0'_not_y (j : Fin 4) : w3Sub j ∉ G0'.vars := by
      rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
      · fin_cases j
        · exact fun hm ↦ hG0y0 (hG0'sub hm)
        · exact fun hm ↦ hG0y1 (hG0'sub hm)
        · exact fun hm ↦ hG0ym (by rw [show ym = w3Sub 2 by decide]; exact hG0'sub hm)
        · exact fun hm ↦ (hdead0 yk (by simp)).2 (by rw [show yk = w3Sub 3 by decide]; exact hm)
      · fin_cases j
        · exact fun hm ↦ hG0y0 (hG0'sub hm)
        · exact fun hm ↦ hG0y1 (hG0'sub hm)
        · exact fun hm ↦ hG0ym (by rw [show ym = w3Sub 2 by decide]; exact hG0'sub hm)
        · exact fun hm ↦ (hdead0 yk (by simp)).2 (by rw [show yk = w3Sub 3 by decide]; exact hm)
      · fin_cases j
        · exact fun hm ↦ hG0y0 (hG0'sub hm)
        · exact fun hm ↦ hG0y1 (hG0'sub hm)
        · exact fun hm ↦ (hdead0 yk (by simp)).2 (by rw [show yk = w3Sub 2 by decide]; exact hm)
        · exact fun hm ↦ hG0ym (by rw [show ym = w3Sub 3 by decide]; exact hG0'sub hm)
    have hpoly_fb : rename (upperInitSub r) F0' * rename (lowerInitSub m) G =
        rename (upperInitSub r) G0' * rename (lowerInitSub m) F := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := clearedUpperEval P r G0 * ∏ j : Fin 5, lowerA4 (polyFn P) j)
        (mul_ne_zero (clearedUpperEval_ne_zero h r hG0d hG0ne) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_)
      rw [map_mul, map_prod] at ha
      have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
        fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
      have haG0r : eval (upperProf P a r) G0 ≠ 0 := by
        have hcl := left_ne_zero_of_mul ha
        rw [eval_clearedUpperEval r hG0d a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
      have h1 := hcr a haA
      have h2 := congrArg (MvPolynomial.eval (upperProf P a r)) hrel0
      simp only [map_mul] at h2
      have hfac : eval (upperProf P a r) G0 *
          (eval (upperProf P a r) F0' * eval (a ∘ lowerInitSub m) G -
            eval (upperProf P a r) G0' * eval (a ∘ lowerInitSub m) F) = 0 := by
        linear_combination eval (upperProf P a r) G0' * h1 - eval (a ∘ lowerInitSub m) G * h2
      have hinner := (mul_eq_zero.mp hfac).resolve_left haG0r
      simp only [map_sub, map_mul, eval_rename, ← hU_direct r F0' hF0'_not_y, ← hU_direct r G0' hG0'_not_y]
      exact hinner
    let vLm : InitialVertex 4 := lowerInitSub m u
    have hvLm_bitr : vLm.1 r = false := by
      rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
    have hnot_Ur (Q : MvPolynomial NonTop4 K) (hQy : ∀ j : Fin 4, w3Sub j ∉ Q.vars) : vLm ∉ (rename (upperInitSub r) Q).vars :=
      notMem_vars_rename_upperInitSub_of_bit_false r vLm hvLm_bitr (hQy 0) (hQy 1) (hQy 2) (hQy 3)
    have hpd := congrArg (pderiv vLm) hpoly_fb
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars (hnot_Ur F0' hF0'_not_y),
      pderiv_eq_zero_of_notMem_vars (hnot_Ur G0' hG0'_not_y), mul_zero, add_zero] at hpd
    have hpd_ren (Q : MvPolynomial NonTop4 K) :
        pderiv vLm (rename (lowerInitSub m) Q) = rename (lowerInitSub m) (pderiv u Q) := by
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p w ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, ih]
        by_cases hwu : w = u
        · subst hwu; simp [vLm]
        · have hne : lowerInitSub m w ≠ vLm := fun heq ↦ hwu (lowerInitSub_injective m heq)
          simp [pderiv_X_of_ne hwu, pderiv_X_of_ne hne]
    rw [hpd_ren, hpd_ren] at hpd
    have hfac : rename (upperInitSub r) G0' * rename (lowerInitSub m) (pairWronskian F G u) = 0 := by
      rw [pairWronskian, map_sub, map_mul, map_mul]
      linear_combination -rename (lowerInitSub m) G * hpd + rename (lowerInitSub m) (pderiv u G) * hpoly_fb
    have hG0'r_ne : rename (upperInitSub r) G0' ≠ 0 :=
      rename_upperInitSub_ne_zero r (hG0'_not_y 0) (hG0'_not_y 1) (hG0'_not_y 2) (hG0'_not_y 3) hG0'ne
    have hWF : pairWronskian F G u = 0 :=
      MvPolynomial.rename_injective _ (lowerInitSub_injective m) (((mul_eq_zero.mp hfac).resolve_left hG0'r_ne).trans (map_zero _).symm)
    exact pairWronskian_zero_of_cross_eq hGne hrel hWF
  -- Independence of `eval (upperProf P a r) Q` and `eval (a ∘ lowerInitSub m) (F/G)` from `v5`!
  have hUr_v5_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (hQym : ym ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a v5 s) r) Q = eval (upperProf P a r) Q := by
    refine eval_upperProf_update_indep hMA r v5 Q (fun w _ _ heq ↦ ?_) (fun j hj hmem ↦ ?_) a s
    · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 r) heq; simp only [Fin.insertNth_apply_same] at h1
      have hbf : v5.1 r = false := by rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;> decide
      exact Bool.noConfusion (h1.trans hbf)
    · rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
        (rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> first
          | exact False.elim (hj rfl)
          | exact by decide


          | exact False.elim (hQym hmem))
  have hLm_FG_v5_ind (a : InitialData 4 K) (s : K) :
      eval (update a v5 s ∘ lowerInitSub m) F = eval (a ∘ lowerInitSub m) F ∧
      eval (update a v5 s ∘ lowerInitSub m) G = eval (a ∘ lowerInitSub m) G := by
    rcases htriple with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨eval_update_lower_indep_of_notMem 3 v5 (w3Sub 2) (by decide) F (hF_not_y 2) a s,
        eval_update_lower_indep_of_notMem 3 v5 (w3Sub 2) (by decide) G (hG_not_y 2) a s⟩
    · exact ⟨eval_update_lower_indep_of_notMem 2 v5 (w3Sub 3) (by decide) F (hF_not_y 3) a s,
        eval_update_lower_indep_of_notMem 2 v5 (w3Sub 3) (by decide) G (hG_not_y 3) a s⟩
    · exact ⟨eval_update_lower_indep_of_notMem 4 v5 (w3Sub 3) (by decide) F (hF_not_y 3) a s,
        eval_update_lower_indep_of_notMem 4 v5 (w3Sub 3) (by decide) G (hG_not_y 3) a s⟩
  -- Case split on `a00`, `a10*G(L_m) - a01*F(L_m)`, `a01`, `c01`!
  by_cases ha00 : a00 ≠ 0
  · refine hkill_from_K_indep (fun a ↦ eval (upperProf P a r) c00) (fun a ↦ eval (upperProf P a r) a00)
      (fun a s ↦ ⟨hUr_v5_ind c00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₁00)) a s,
        hUr_v5_ind a00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₀01)) a s⟩)
      (fun a haA ↦ (hK_e0m_coeffs a haA).1)
      (clearedUpperEval P r a00)
      (clearedUpperEval_ne_zero h r ha00d ha00)
      (fun a haG haA ↦ by
        rw [eval_clearedUpperEval r ha00d a (fun j _ ↦ haA j)] at haG
        exact right_ne_zero_of_mul haG)
  · push Not at ha00
    let M2 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub m) G * clearedUpperEval P r a10 - rename (lowerInitSub m) F * clearedUpperEval P r a01
    by_cases hM2 : M2 ≠ 0
    · refine hkill_from_K_indep
        (fun a ↦ eval (a ∘ lowerInitSub m) G * eval (upperProf P a r) c10 - eval (a ∘ lowerInitSub m) F * eval (upperProf P a r) c01)
        (fun a ↦ eval (a ∘ lowerInitSub m) G * eval (upperProf P a r) a10 - eval (a ∘ lowerInitSub m) F * eval (upperProf P a r) a01)
        (fun a s ↦ ⟨by
            rw [(hLm_FG_v5_ind a s).1, (hLm_FG_v5_ind a s).2,
              hUr_v5_ind c10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₁00)) a s,
              hUr_v5_ind c01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y0))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA100_deg ym))) a s],
          by
            rw [(hLm_FG_v5_ind a s).1, (hLm_FG_v5_ind a s).2,
              hUr_v5_ind a10 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₀01)) a s,
              hUr_v5_ind a01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y0))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y1))
                (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA001_deg ym))) a s]⟩)
        (fun a haA ↦ by linear_combination (hK_e0m_coeffs a haA).2.1)
        M2 hM2 (fun a haG haA ↦ by
          dsimp only [M2] at haG
          simp only [map_sub, map_mul, eval_rename,
            eval_clearedUpperEval r ha10d a (fun j _ ↦ haA j),
            eval_clearedUpperEval r ha01d a (fun j _ ↦ haA j)] at haG
          intro h0; exact haG (by linear_combination (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) * h0))
    · push Not at hM2
      have hM2_ev : ∀ a, (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) →
          eval (upperProf P a r) a10 * eval (a ∘ lowerInitSub m) G = eval (upperProf P a r) a01 * eval (a ∘ lowerInitSub m) F := by
        intro a haA
        have h1 := congrArg (MvPolynomial.eval a) hM2
        dsimp only [M2] at h1
        simp only [map_zero, map_sub, map_mul, eval_rename,
          eval_clearedUpperEval r ha10d a (fun j _ ↦ haA j),
          eval_clearedUpperEval r ha01d a (fun j _ ↦ haA j)] at h1
        have hfac : (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) *
            (eval (upperProf P a r) a10 * eval (a ∘ lowerInitSub m) G - eval (upperProf P a r) a01 * eval (a ∘ lowerInitSub m) F) = 0 := by
          linear_combination h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j))
      by_cases ha01 : a01 ≠ 0
      · exact hkill_from_fallback a10 a01 ha10d ha01d ha01
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA001_y1))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₀01))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA001_deg ym))) hM2_ev
      · push Not at ha01
        have ha10 : a10 = 0 := by
          by_contra ha10_ne
          have hcl : clearedUpperEval P r a10 = 0 := by
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (g := rename (lowerInitSub m) G * ∏ j : Fin 5, lowerA4 (polyFn P) j)
              (mul_ne_zero (rename_lowerInitSub_ne_zero m hGne) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_
            rw [map_mul, eval_rename, map_prod] at ha
            have haGm := left_ne_zero_of_mul ha
            have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
              fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
            have h1 := hM2_ev a haA; rw [ha01, map_zero, zero_mul] at h1
            rw [eval_clearedUpperEval r ha10d a (fun j _ ↦ haA j),
              (mul_eq_zero.mp h1).resolve_right haGm, mul_zero]
          exact clearedUpperEval_ne_zero h r ha10d ha10_ne hcl
        have ha11_ne : a11 ≠ 0 := fun h0 ↦ hA001_ne (by
          have hd := hdecomp A₀01 hA001_deg
          change A₀01 = a00 + X w_r * a10 + X ym * (a01 + X w_r * a11) at hd
          rw [ha00, ha10, ha01, h0] at hd; simpa using hd)
        -- Since `a10 = a01 = 0`, `(hK_e0m_coeffs).2.1` says `c10(U_r) * G(L_m) = c01(U_r) * F(L_m)`!
        have hc_fb : ∀ a, (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) →
            eval (upperProf P a r) c10 * eval (a ∘ lowerInitSub m) G = eval (upperProf P a r) c01 * eval (a ∘ lowerInitSub m) F := by
          have hpoly_c : clearedUpperEval P r c10 * rename (lowerInitSub m) G -
              clearedUpperEval P r c01 * rename (lowerInitSub m) F = 0 := by
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Knum * ∏ j : Fin 5, lowerA4 (polyFn P) j)
              (mul_ne_zero hKnum_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_
            rw [map_mul, map_prod] at ha
            have haK := left_ne_zero_of_mul ha
            have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
              fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
            have h1 := (hK_e0m_coeffs a haA).2.1
            simp only [ha10, ha01, map_zero, mul_zero, sub_zero] at h1
            have hinner : eval (upperProf P a r) c10 * eval (a ∘ lowerInitSub m) G -
                eval (upperProf P a r) c01 * eval (a ∘ lowerInitSub m) F = 0 :=
              (mul_eq_zero.mp (show eval a Knum * (eval (upperProf P a r) c10 * eval (a ∘ lowerInitSub m) G -
                eval (upperProf P a r) c01 * eval (a ∘ lowerInitSub m) F) = 0 by linear_combination h1)).resolve_left haK
            simp only [map_sub, map_mul, eval_rename,
              eval_clearedUpperEval r hc10d a (fun j _ ↦ haA j),
              eval_clearedUpperEval r hc01d a (fun j _ ↦ haA j)]
            linear_combination (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) * hinner
          intro a haA
          have h1 := congrArg (MvPolynomial.eval a) hpoly_c
          simp only [map_zero, map_sub, map_mul, eval_rename,
            eval_clearedUpperEval r hc10d a (fun j _ ↦ haA j),
            eval_clearedUpperEval r hc01d a (fun j _ ↦ haA j)] at h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) *
            (eval (upperProf P a r) c10 * eval (a ∘ lowerInitSub m) G - eval (upperProf P a r) c01 * eval (a ∘ lowerInitSub m) F) = 0 by
              linear_combination h1)).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j))
        by_cases hc01 : c01 ≠ 0
        · exact hkill_from_fallback c10 c01 hc10d hc01d hc01
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y0))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA100_y1))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar ym A₁00))
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y0))
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y1))
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA100_deg ym))) hc_fb
        · push Not at hc01
          have hc10 : c10 = 0 := by
            by_contra hc10_ne
            have hcl : clearedUpperEval P r c10 = 0 := by
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
                (g := rename (lowerInitSub m) G * ∏ j : Fin 5, lowerA4 (polyFn P) j)
                (mul_ne_zero (rename_lowerInitSub_ne_zero m hGne) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_
              rw [map_mul, eval_rename, map_prod] at ha
              have haGm := left_ne_zero_of_mul ha
              have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
                fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
              have h1 := hc_fb a haA; rw [hc01, map_zero, zero_mul] at h1
              rw [eval_clearedUpperEval r hc10d a (fun j _ ↦ haA j),
                (mul_eq_zero.mp h1).resolve_right haGm, mul_zero]
            exact clearedUpperEval_ne_zero h r hc10d hc10_ne hcl
          -- Now `a10 = c10 = 0` so `(hK_e0m_coeffs).2.2` gives `B₁(L_m) * (Knum * c11(U_r) - Kden * a11(U_r)) = 0`!
          have hB1_ne : B₁ ≠ 0 := fun h0 ↦ hB20_ne (by show evalZeroVar w23SubB (pderiv (w3Sub 1) B₁) = 0; rw [h0, map_zero, map_zero])
          have h11_eq : ∀ a, (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) →
              eval a Knum * eval (upperProf P a r) c11 = eval a Kden * eval (upperProf P a r) a11 := by
            have hpoly11 : Knum * clearedUpperEval P r c11 - Kden * clearedUpperEval P r a11 = 0 := by
              refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
                (g := rename (lowerInitSub m) B₁ * ∏ j : Fin 5, lowerA4 (polyFn P) j)
                (mul_ne_zero (rename_lowerInitSub_ne_zero m hB1_ne) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_
              rw [map_mul, eval_rename, map_prod] at ha
              have haB1 := left_ne_zero_of_mul ha
              have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
                fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
              have h2 := (hK_e0m_coeffs a haA).2.2
              simp only [hc10, ha10, map_zero, mul_zero, sub_zero] at h2
              have hinner := (mul_eq_zero.mp h2.symm).resolve_left haB1
              simp only [map_sub, map_mul,
                eval_clearedUpperEval r hc11d a (fun j _ ↦ haA j),
                eval_clearedUpperEval r ha11d a (fun j _ ↦ haA j)]
              linear_combination (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) * hinner
            intro a haA
            have h1 := congrArg (MvPolynomial.eval a) hpoly11
            simp only [map_zero, map_sub, map_mul,
              eval_clearedUpperEval r hc11d a (fun j _ ↦ haA j),
              eval_clearedUpperEval r ha11d a (fun j _ ↦ haA j)] at h1
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show (∏ j ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) j)) *
              (eval a Knum * eval (upperProf P a r) c11 - eval a Kden * eval (upperProf P a r) a11) = 0 by
                linear_combination h1)).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j))
          exact hkill_from_K_indep (fun a ↦ eval (upperProf P a r) c11) (fun a ↦ eval (upperProf P a r) a11)
            (fun a s ↦ ⟨hUr_v5_ind c11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA100_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA100_deg ym))) a s,
              hUr_v5_ind a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y0))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA001_y1))
                (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA001_deg ym))) a s⟩)
            h11_eq (clearedUpperEval P r a11)
            (clearedUpperEval_ne_zero h r ha11d ha11_ne)
            (fun a haG haA ↦ by
              rw [eval_clearedUpperEval r ha11d a (fun j _ ↦ haA j)] at haG
              exact right_ne_zero_of_mul haG)

set_option maxHeartbeats 1200000 in
/-- Step 3.5b (`branchIIb_A1_00_kill_y1_dvd_A0`): Under `A₀00 = A₀10 = B₁_y1 = 0`, `A₁00 ≠ 0` is impossible! -/
private theorem branchIIb_A1_00_kill_y1_dvd_A0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0)
    (hA100_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0) :
    False := by
  have hMA := h.multiAffine
  set B₂0 := evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)))
  set A₀01 := evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))
  set A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P)))
  obtain ⟨⟨hB20_ne, hA001_ne⟩, _, hE2⟩ := branchIIb_y1_dvd_A0_E1_E2 h hB0 hA000 hA010 hB1_y1 hA100_ne
  have hB20_deg : ∀ v, B₂0.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)))
  have hA001_deg : ∀ v, A₀01.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)))
  have hA100_deg : ∀ v, A₁00.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (degreeOf_topASub_le_one hMA v)))
  have hB20_y0 : w3Sub 0 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))))
  have hB20_y1 : w3Sub 1 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 1) (topBSub P)).trans (degreeOf_topBSub_le_one hMA (w3Sub 1))))
  have hB20_w23 : w23SubB ∉ B₂0.vars := notMem_vars_evalZeroVar w23SubB _
  have hA001_y0 : w3Sub 0 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 0) (topASub P)))
  have hA001_y1 : w3Sub 1 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le (w3Sub 0) (w3Sub 1) (topASub P)).trans (degreeOf_topASub_le_one hMA (w3Sub 1))))
  have hA001_w23 : w23SubB ∉ A₀01.vars := notMem_vars_evalZeroVar w23SubB _
  have hA100_y0 : w3Sub 0 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))))
  have hA100_y1 : w3Sub 1 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) _)
  -- 1) Kill `y₂` and `y₃`.
  have hWy2 : pairWronskian B₂0 A₀01 (w3Sub 2) = 0 := by
    have h1 := branchIIb_y1_dvd_A0_wronskian_or_cornerA h hB0 hA000 hA010 hB1_y1 hA100_ne 3 (Or.inl rfl)
    dsimp only at h1; rw [ite_eq_left rfl, ite_eq_left rfl] at h1
    rcases h1 with hW | ⟨hB, hA, hw⟩
    · exact hW
    · exact False.elim (branchIIb_y1_dvd_A0_kill_cornerA_y2 h hB0 hA000 hA010 hB1_y1 hA100_ne hB hA hw)
  have hWy3 : pairWronskian B₂0 A₀01 (w3Sub 3) = 0 := by
    have h1 := branchIIb_y1_dvd_A0_wronskian_or_cornerA h hB0 hA000 hA010 hB1_y1 hA100_ne 4 (Or.inr rfl)
    dsimp only at h1; rw [ite_eq_right (by decide : (4 : Fin 5) ≠ 3), ite_eq_right (by decide : (4 : Fin 5) ≠ 3)] at h1
    rcases h1 with hW | ⟨hB, hA, hw⟩
    · exact hW
    · exact False.elim (branchIIb_y1_dvd_A0_kill_cornerA_y3 h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hB hA hw)
  -- 2) Kill `w13, w12` via `(E1)`.
  have hWw13 : pairWronskian B₂0 A₀01 w13SubB = 0 :=
    branchIIb_y1_dvd_A0_kill_var_E1 h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hWy3
      w13SubB (w3Sub 2) (upperInitSub 1 w13SubB) rfl (by decide) (by decide) (by decide) hWy2
  have hWw12 : pairWronskian B₂0 A₀01 w12SubB = 0 :=
    branchIIb_y1_dvd_A0_kill_var_E1 h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hWy3
      w12SubB (w3Sub 3) (upperInitSub 1 w12SubB) rfl (by decide) (by decide) (by decide) hWy3
  -- 3) Kill `w03, w02, w01` via `(E2)` one-limit.
  have hWw03 : pairWronskian B₂0 A₀01 w03SubB = 0 :=
    branchIIb_y1_dvd_A0_kill_var_E2_one_limit h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hWy3 hWw13 hWw12
      2 3 4 w03SubB w13SubB (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  have hWw02 : pairWronskian B₂0 A₀01 w02SubB = 0 :=
    branchIIb_y1_dvd_A0_kill_var_E2_one_limit h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hWy3 hWw13 hWw12
      4 2 3 w02SubB w13SubB (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  have hWw01 : pairWronskian B₂0 A₀01 w01SubB = 0 :=
    branchIIb_y1_dvd_A0_kill_var_E2_one_limit h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hWy3 hWw13 hWw12
      3 4 2 w01SubB w12SubB (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))
  -- 4) Kill `u3, u2, u1` via `(E1)`.
  have hWu3 : pairWronskian B₂0 A₀01 u3SubB = 0 :=
    branchIIb_y1_dvd_A0_kill_var_E1 h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hWy3
      u3SubB w03SubB (upperInitSub 1 u3SubB) rfl (by decide) (by decide) (by decide) hWw03
  have hWu2 : pairWronskian B₂0 A₀01 u2SubB = 0 :=
    branchIIb_y1_dvd_A0_kill_var_E1 h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hWy3
      u2SubB w02SubB (upperInitSub 1 u2SubB) rfl (by decide) (by decide) (by decide) hWw02
  have hWu1 : pairWronskian B₂0 A₀01 u1SubB = 0 :=
    branchIIb_y1_dvd_A0_kill_var_E1 h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hWy3
      u1SubB w01SubB (upperInitSub 1 u1SubB) rfl (by decide) (by decide) (by decide) hWw01
  -- 5) Kill `u0SubB`: strip the 10 dead vars `{y₂, y₃, w13, w12, w03, w02, w01, u3, u2, u1}` (leaving ONLY `{u0SubB, bSubB}`)!
  have hWu0 : pairWronskian B₂0 A₀01 u0SubB = 0 := by
    let deadL : List NonTop4 := [w3Sub 2, w3Sub 3, w13SubB, w12SubB, w03SubB, w02SubB, w01SubB, u3SubB, u2SubB, u1SubB]
    obtain ⟨Bs, As, hBsd, hAsd, hAsne, hBssub, hAssub, hdead, hrel⟩ :=
      exists_reduced_ratio_of_dead_vars hB20_deg hA001_deg hA001_ne deadL (fun v hv ↦ by
        simp only [deadL, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hWy2
        · exact hWy3
        · exact hWw13
        · exact hWw12
        · exact hWw03
        · exact hWw02
        · exact hWw01
        · exact hWu3
        · exact hWu2
        · exact hWu1)
    have hBsne : Bs ≠ 0 := fun h0 ↦ mul_ne_zero hB20_ne hAsne (by rw [hrel, h0, mul_zero])
    have honly_u0b (Q : MvPolynomial NonTop4 K) (hsub : Q.vars ⊆ B₂0.vars ∪ A₀01.vars)
        (hd : ∀ v ∈ deadL, v ∉ Q.vars) (v : NonTop4) (hv : v ∈ Q.vars) : v = u0SubB ∨ v = bSubB := by
      have h0 : v ≠ w3Sub 0 := fun heq ↦ by
        subst heq; rcases Finset.mem_union.mp (hsub hv) with h1 | h1; exact hB20_y0 h1; exact hA001_y0 h1
      have h1 : v ≠ w3Sub 1 := fun heq ↦ by
        subst heq; rcases Finset.mem_union.mp (hsub hv) with h2 | h2; exact hB20_y1 h2; exact hA001_y1 h2
      have hw : v ≠ w23SubB := fun heq ↦ by
        subst heq; rcases Finset.mem_union.mp (hsub hv) with h2 | h2; exact hB20_w23 h2; exact hA001_w23 h2
      have h_all : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w23SubB ∨ v ∈ deadL ∨ v = u0SubB ∨ v = bSubB := by
        rcases v with ⟨f, hf⟩
        have hcase : ∀ (g : Fin 4 → Bool) (hg : g ≠ top4V),
            (⟨g, hg⟩ : NonTop4) = w3Sub 0 ∨ (⟨g, hg⟩ : NonTop4) = w3Sub 1 ∨
            (⟨g, hg⟩ : NonTop4) = w23SubB ∨ (⟨g, hg⟩ : NonTop4) ∈ deadL ∨
            (⟨g, hg⟩ : NonTop4) = u0SubB ∨ (⟨g, hg⟩ : NonTop4) = bSubB := by
          intro g hg; revert hg
          cases h0 : g 0 <;> cases h1 : g 1 <;> cases h2 : g 2 <;> cases h3 : g 3 <;> intro hg
          all_goals
            have hge : g = fun i ↦ match i with | ⟨0, _⟩ => g 0 | ⟨1, _⟩ => g 1 | ⟨2, _⟩ => g 2 | ⟨3, _⟩ => g 3 := by
              funext i; fin_cases i <;> rfl
            rw [h0, h1, h2, h3] at hge; subst hge
          · right; right; right; right; right; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; right; right; right; right; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; right; right; right; right; right; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; right; right; right; right; right; right; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; right; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; right; right; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; right; right; right; right; right; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · right; right; right; left; simp only [deadL, List.mem_cons]; right; left; apply Subtype.ext; funext i; fin_cases i <;> rfl
          · exact False.elim (hg (by funext i; fin_cases i <;> rfl))
        exact hcase f hf
      rcases h_all with rfl | rfl | rfl | hmem | rfl | rfl
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 rfl)
      · exact False.elim (hw rfl)
      · exact False.elim (hd v hmem hv)
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hBs_only := honly_u0b Bs (hBssub.trans Finset.subset_union_left) (fun v hv ↦ (hdead v hv).1)
    have hAs_only := honly_u0b As (hAssub.trans Finset.subset_union_right) (fun v hv ↦ (hdead v hv).2)
    have hBs_not_y (j : Fin 4) : w3Sub j ∉ Bs.vars := fun hm ↦ by
      rcases hBs_only _ hm with h1 | h1 <;> (fin_cases j <;> exact absurd h1 (by decide))
    have hAs_not_y (j : Fin 4) : w3Sub j ∉ As.vars := fun hm ↦ by
      rcases hAs_only _ hm with h1 | h1 <;> (fin_cases j <;> exact absurd h1 (by decide))
    have hU_dir (j : Fin 5) (Q : MvPolynomial NonTop4 K) (hQy : ∀ l : Fin 4, w3Sub l ∉ Q.vars) (a : InitialData 4 K) :
        eval (upperProf P a j) Q = eval (a ∘ upperInitSub j) Q :=
      eval_upperProf_eq_eval_upperInitSub j Q hQy a
    have hA_L_ne (j : Fin 5) : lowerA4 (polyFn P) j ≠ 0 := by
      rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero j (topASub_ne_zero_of_allDeg h)
    -- In `(E2)` (`r = 2`), replace `B₂0` by `Bs / As * A₀01`:
    -- `Knum * A₁00(U₂) = Kden * A₀01(U₂)` where `Knum, Kden` depend ONLY on `{u0, b}` images in `L₀, L₁, U₁, U₂` (all weight ≤ 2)!
    let Knum : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) Bs * rename (lowerInitSub 1) As * rename (upperInitSub 1) Bs * rename (upperInitSub 2) As
    let Kden : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 1) Bs * rename (lowerInitSub 0) As *
        (rename (upperInitSub 2) Bs * rename (upperInitSub 1) As - rename (upperInitSub 1) Bs * rename (upperInitSub 2) As)
    have hKnum_ne : Knum ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hBsne) (rename_lowerInitSub_ne_zero 1 hAsne))
        (rename_upperInitSub_ne_zero 1 (hBs_not_y 0) (hBs_not_y 1) (hBs_not_y 2) (hBs_not_y 3) hBsne))
        (rename_upperInitSub_ne_zero 2 (hAs_not_y 0) (hAs_not_y 1) (hAs_not_y 2) (hAs_not_y 3) hAsne)
    have hE2_u0 : ∀ a, (∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0) →
        eval a Knum * eval (upperProf P a 2) A₁00 = eval a Kden * eval (upperProf P a 2) A₀01 := by
      have hpoly : Knum * clearedUpperEval P 2 A₁00 - Kden * clearedUpperEval P 2 A₀01 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := rename (lowerInitSub 0) A₀01 * rename (lowerInitSub 1) A₀01 * clearedUpperEval P 1 A₀01 * ∏ j : Fin 5, lowerA4 (polyFn P) j)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hA001_ne) (rename_lowerInitSub_ne_zero 1 hA001_ne))
            (clearedUpperEval_ne_zero h 1 hA001_deg hA001_ne)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_
        simp only [map_mul, map_prod, eval_rename] at ha
        have haA0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        have haA1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
          fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
        have haU1 : eval (upperProf P a 1) A₀01 ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
          rw [eval_clearedUpperEval 1 hA001_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
        have h1 := hE2 2 (Or.inl rfl) a haA
        have hrL0 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) hrel
        have hrL1 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 1)) hrel
        have hrU1 := congrArg (MvPolynomial.eval (upperProf P a 1)) hrel
        have hrU2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hrel
        simp only [map_mul] at hrL0 hrL1 hrU1 hrU2
        have hfac : (eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 1) A₀01) *
            (eval a Knum * eval (upperProf P a 2) A₁00 - eval a Kden * eval (upperProf P a 2) A₀01) = 0 := by
          dsimp only [Knum, Kden]
          simp only [map_mul, map_sub, eval_rename, ← hU_dir 1 Bs hBs_not_y, ← hU_dir 1 As hAs_not_y,
            ← hU_dir 2 Bs hBs_not_y, ← hU_dir 2 As hAs_not_y]
          linear_combination
            eval (a ∘ lowerInitSub 0) As * eval (a ∘ lowerInitSub 1) As * eval (upperProf P a 1) As * eval (upperProf P a 2) As * h1 -
            eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 0) As * eval (upperProf P a 1) B₂0 * eval (upperProf P a 1) As * eval (upperProf P a 2) As * eval (upperProf P a 2) A₀01 * hrL1 -
            eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 1) As * eval (upperProf P a 1) B₂0 * eval (upperProf P a 1) As * eval (upperProf P a 2) As * eval (upperProf P a 2) A₁00 * hrL0 -
            eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 0) As * eval (a ∘ lowerInitSub 1) Bs * eval (upperProf P a 2) As * eval (upperProf P a 2) A₀01 * hrU1 -
            eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 0) Bs * eval (a ∘ lowerInitSub 1) As * eval (upperProf P a 2) As * eval (upperProf P a 2) A₁00 * hrU1 +
            eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 0) As * eval (upperProf P a 1) A₀01 * eval (upperProf P a 1) As * eval (upperProf P a 2) B₂0 * eval (upperProf P a 2) As * hrL1 +
            eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (a ∘ lowerInitSub 0) As * eval (a ∘ lowerInitSub 1) Bs * eval (upperProf P a 1) A₀01 * eval (upperProf P a 1) As * hrU2
        have hinner := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero haA0 haA1) haU1)
        simp only [map_sub, map_mul, eval_clearedUpperEval 2 hA100_deg a (fun j _ ↦ haA j),
          eval_clearedUpperEval 2 hA001_deg a (fun j _ ↦ haA j)]
        linear_combination (∏ j ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) j)) * hinner
      intro a haA
      have h1 := congrArg (MvPolynomial.eval a) hpoly
      simp only [map_zero, map_sub, map_mul, eval_clearedUpperEval 2 hA100_deg a (fun j _ ↦ haA j),
        eval_clearedUpperEval 2 hA001_deg a (fun j _ ↦ haA j)] at h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (∏ j ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) j)) *
        (eval a Knum * eval (upperProf P a 2) A₁00 - eval a Kden * eval (upperProf P a 2) A₀01) = 0 by
          linear_combination h1)).resolve_left (Finset.prod_ne_zero_iff.mpr fun j _ ↦ haA j))
    -- Kill `pairWronskian A₁00 A₀01 (w3Sub 2) = 0` via `edgeY5 2 3` and `(w3Sub 3)` via `edgeY5 2 4` (weight 3 ∉ Knum, Kden!)!
    have hK_not_w3 (e : InitialVertex 4) (he : Cube.weight e.1 = 3) : e ∉ Knum.vars ∧ e ∉ Kden.vars := by
      have hnot_map (f : NonTop4 → InitialVertex 4) (hf : ∀ v, v = u0SubB ∨ v = bSubB → Cube.weight (f v).1 ≤ 2)
          (Q : MvPolynomial NonTop4 K) (hQo : ∀ v ∈ Q.vars, v = u0SubB ∨ v = bSubB) : e ∉ (rename f Q).vars := fun hm ↦ by
        obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        have hle := hf w (hQo w hw); rw [hwe, he] at hle; omega
      have hL0 := hnot_map (lowerInitSub 0) (fun v hv ↦ by rcases hv with rfl | rfl <;> decide)
      have hL1 := hnot_map (lowerInitSub 1) (fun v hv ↦ by rcases hv with rfl | rfl <;> decide)
      have hU1 := hnot_map (upperInitSub 1) (fun v hv ↦ by rcases hv with rfl | rfl <;> decide)
      have hU2 := hnot_map (upperInitSub 2) (fun v hv ↦ by rcases hv with rfl | rfl <;> decide)
      exact ⟨notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hL0 Bs hBs_only) (hL1 As hAs_only)) (hU1 Bs hBs_only)) (hU2 As hAs_only),
        notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hL1 Bs hBs_only) (hL0 As hAs_only))
          (notMem_vars_sub_of_notMem (notMem_vars_mul_of_notMem (hU2 Bs hBs_only) (hU1 As hAs_only))
            (notMem_vars_mul_of_notMem (hU1 Bs hBs_only) (hU2 As hAs_only)))⟩
    have hW_A100_A001 (m : Fin 5) (hm : m = 3 ∨ m = 4) : pairWronskian A₁00 A₀01 (upSlot 2 m) = 0 := by
      have h2m : (2 : Fin 5) ≠ m := by rcases hm with rfl | rfl <;> decide
      let em : InitialVertex 4 := if m = 3 then edgeY5 2 3 (by decide) else edgeY5 2 4 (by decide)
      let sm : NonTop4 := ⟨lagW3 (dIdx m 2), lagW3_ne_top4V _⟩
      have hem_Lm : em = lowerInitSub m sm := by rcases hm with rfl | rfl <;> (dsimp only [em, sm]; decide)
      have hem_w3 : Cube.weight em.1 = 3 := by rcases hm with rfl | rfl <;> (dsimp only [em]; decide)
      have hWm_ne : rename (lowerInitSub m) (wronskianSub P sm) ≠ 0 :=
        rename_lowerInitSub_ne_zero m (wronskianSub_ne_zero h.irreducible h.fullSupport hMA sm)
      refine eq_zero_of_eval_upperProf_zero h 2 (pairWronskian A₁00 A₀01 (upSlot 2 m))
        (Knum * rename (lowerInitSub m) (wronskianSub P sm)) (mul_ne_zero hKnum_ne hWm_ne) fun a haH haA ↦ ?_
      rw [map_mul] at haH
      have haK := left_ne_zero_of_mul haH; have haWm := right_ne_zero_of_mul haH
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ j : Fin 5, lowerA4 (polyFn P) j
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = em then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a em s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = em <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a em)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ haA j) hev
      obtain ⟨s, hs⟩ := exists_eval_ne_zero_of_ne_zero_poly (Polynomial.X - Polynomial.C (a em))
        (Polynomial.X_sub_C_ne_zero (a em)) badP hbadP_ne
      rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hs
      have hsne : s ≠ a em := sub_ne_zero.mp hs.1
      have hsA : ∀ j : Fin 5, eval (update a em s) (lowerA4 (polyFn P) j) ≠ 0 :=
        fun j ↦ (Finset.prod_ne_zero_iff.mp hs.2) j (Finset.mem_univ j)
      have hZ_diff : lowerZ P id (update a em s) m ≠ lowerZ P id a m := by
        have hdiff := eval_wronskianSub_two_point_diff' hMA m em sm hem_Lm a s (haA m) (hsA m)
        intro heq; rw [heq, sub_self, mul_zero] at hdiff; rw [eval_rename] at haWm
        exact mul_ne_zero (sub_ne_zero.mpr hsne) haWm (by linear_combination -hdiff)
      have h1 := hE2_u0 a haA
      have h2 := hE2_u0 (update a em s) hsA
      rw [eval_update_of_notMem (hK_not_w3 em hem_w3).1, eval_update_of_notMem (hK_not_w3 em hem_w3).2] at h2
      have hcrU : eval (upperProf P (update a em s) 2) A₁00 * eval (upperProf P a 2) A₀01 -
          eval (upperProf P a 2) A₁00 * eval (upperProf P (update a em s) 2) A₀01 = 0 :=
        (mul_eq_zero.mp (show eval a Knum * (eval (upperProf P (update a em s) 2) A₁00 * eval (upperProf P a 2) A₀01 -
          eval (upperProf P a 2) A₁00 * eval (upperProf P (update a em s) 2) A₀01) = 0 by
            linear_combination eval (upperProf P a 2) A₀01 * h2 - eval (upperProf P (update a em s) 2) A₀01 * h1)).resolve_left haK
      have hU2_ind (Q : MvPolynomial NonTop4 K) (hQm : upSlot 2 m ∉ Q.vars) :
          eval (upperProf P (update a em s) 2) Q = eval (upperProf P a 2) Q := by
        refine eval_upperProf_update_indep hMA 2 em Q (fun w _ _ heq ↦ ?_) (fun j hj hmem ↦ ?_) a s
        · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 2) heq; simp only [Fin.insertNth_apply_same] at h1
          have hbf : em.1 2 = false := by rcases hm with rfl | rfl <;> (dsimp only [em]; decide)
          exact Bool.noConfusion (h1.trans hbf)
        · by_cases hjm : j = m
          · subst hjm; exact False.elim (hQm hmem)
          · rcases hm with rfl | rfl <;> (simp only [em, ↓reduceIte, show (4 : Fin 5) ≠ 3 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hj, hjm⟩)
      have hstep (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) :
          eval (upperProf P (update a em s) 2) Q = eval (upperProf P a 2) Q +
            (lowerZ P id (update a em s) m - lowerZ P id a m) * eval (upperProf P a 2) (pderiv (upSlot 2 m) Q) := by
        have hlin := eq_X_mul_pderiv_add_evalZeroVar (hQd (upSlot 2 m))
        have he1 := congrArg (MvPolynomial.eval (upperProf P (update a em s) 2)) hlin
        have he0 := congrArg (MvPolynomial.eval (upperProf P a 2)) hlin
        simp only [map_add, map_mul, eval_X, upperProf_upSlot P _ h2m.symm,
          hU2_ind (pderiv (upSlot 2 m) Q) (notMem_vars_pderiv_of_degreeOf_le_one (hQd (upSlot 2 m))),
          hU2_ind (evalZeroVar (upSlot 2 m) Q) (notMem_vars_evalZeroVar (upSlot 2 m) Q)] at he1 he0
        linear_combination he1 - he0
      rw [hstep A₁00 hA100_deg, hstep A₀01 hA001_deg] at hcrU
      have hWfac : (lowerZ P id (update a em s) m - lowerZ P id a m) *
          eval (upperProf P a 2) (pairWronskian A₁00 A₀01 (upSlot 2 m)) = 0 := by
        rw [pairWronskian, map_sub, map_mul, map_mul]; linear_combination hcrU
      exact (mul_eq_zero.mp hWfac).resolve_left (sub_ne_zero.mpr hZ_diff)
    -- Strip `y₂, y₃` from `(A₁00, A₀01)` into `(P1, Q1)` with ALL `w3Sub j` dead, then `pderiv (upperInitSub 1 u0SubB)` kills `W_{u0}(Bs, As) = 0`!
    obtain ⟨P1, Q1, hP1d, hQ1d, hQ1ne, hP1sub, hQ1sub, hdead1, hrel1⟩ :=
      exists_reduced_ratio_of_dead_vars hA100_deg hA001_deg hA001_ne [w3Sub 2, w3Sub 3] (fun v hv ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · simpa [show upSlot 2 3 = w3Sub 2 by decide] using hW_A100_A001 3 (Or.inl rfl)
        · simpa [show upSlot 2 4 = w3Sub 3 by decide] using hW_A100_A001 4 (Or.inr rfl))
    have hP1_not_y (j : Fin 4) : w3Sub j ∉ P1.vars := by
      fin_cases j
      · exact fun hm ↦ hA100_y0 (hP1sub hm)
      · exact fun hm ↦ hA100_y1 (hP1sub hm)
      · exact (hdead1 (w3Sub 2) (by simp)).1
      · exact (hdead1 (w3Sub 3) (by simp)).1
    have hQ1_not_y (j : Fin 4) : w3Sub j ∉ Q1.vars := by
      fin_cases j
      · exact fun hm ↦ hA001_y0 (hQ1sub hm)
      · exact fun hm ↦ hA001_y1 (hQ1sub hm)
      · exact (hdead1 (w3Sub 2) (by simp)).2
      · exact (hdead1 (w3Sub 3) (by simp)).2
    have hpoly_u0 : Knum * rename (upperInitSub 2) P1 = Kden * rename (upperInitSub 2) Q1 := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := clearedUpperEval P 2 A₀01 * ∏ j : Fin 5, lowerA4 (polyFn P) j)
        (mul_ne_zero (clearedUpperEval_ne_zero h 2 hA001_deg hA001_ne) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_)
      rw [map_mul, map_prod] at ha
      have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
        fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
      have haA02 : eval (upperProf P a 2) A₀01 ≠ 0 := by
        have hcl := left_ne_zero_of_mul ha
        rw [eval_clearedUpperEval 2 hA001_deg a (fun j _ ↦ haA j)] at hcl; exact right_ne_zero_of_mul hcl
      have h1 := hE2_u0 a haA
      have h2 := congrArg (MvPolynomial.eval (upperProf P a 2)) hrel1
      simp only [map_mul] at h2
      have hfac : eval (upperProf P a 2) A₀01 *
          (eval a Knum * eval (upperProf P a 2) P1 - eval a Kden * eval (upperProf P a 2) Q1) = 0 := by
        linear_combination eval (upperProf P a 2) Q1 * h1 - eval a Knum * h2
      have hinner := (mul_eq_zero.mp hfac).resolve_left haA02
      simp only [map_sub, map_mul, eval_rename, ← hU_dir 2 P1 hP1_not_y, ← hU_dir 2 Q1 hQ1_not_y]
      exact hinner
    let vu0 : InitialVertex 4 := upperInitSub 1 u0SubB
    have hnot_L01U2 (Q : MvPolynomial NonTop4 K) (hQy : ∀ l : Fin 4, w3Sub l ∉ Q.vars) :
        vu0 ∉ (rename (lowerInitSub 0) Q).vars ∧ vu0 ∉ (rename (lowerInitSub 1) Q).vars ∧ vu0 ∉ (rename (upperInitSub 2) Q).vars := by
      refine ⟨fun hm ↦ ?_, fun hm ↦ ?_, notMem_vars_rename_upperInitSub_of_bit_false 2 vu0 (by decide) (hQy 0) (hQy 1) (hQy 2) (hQy 3)⟩
      · obtain ⟨w, _, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) hwe; simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at h1
        exact Bool.noConfusion (h1.trans (by decide : vu0.1 0 = true))
      · obtain ⟨w, _, hwe⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) hwe; simp only [lowerInitSub, lowerInit, Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at h1
        exact Bool.noConfusion (h1.trans (by decide : vu0.1 1 = true))
    -- Write `hpoly_u0` as `C1 * rename (upperInitSub 1) Bs = C2 * rename (upperInitSub 1) As` where `vu0 ∉ C1, C2`!
    let C1 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) Bs * rename (lowerInitSub 1) As * rename (upperInitSub 2) As * rename (upperInitSub 2) P1 +
      rename (lowerInitSub 1) Bs * rename (lowerInitSub 0) As * rename (upperInitSub 2) As * rename (upperInitSub 2) Q1
    let C2 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 1) Bs * rename (lowerInitSub 0) As * rename (upperInitSub 2) Bs * rename (upperInitSub 2) Q1
    have hCeq : C1 * rename (upperInitSub 1) Bs = C2 * rename (upperInitSub 1) As := by
      dsimp only [C1, C2, Knum, Kden] at hpoly_u0 ⊢; linear_combination hpoly_u0
    have hnotC1 : vu0 ∉ C1.vars := notMem_vars_add_of_notMem
      (notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hnot_L01U2 Bs hBs_not_y).1 (hnot_L01U2 As hAs_not_y).2.1) (hnot_L01U2 As hAs_not_y).2.2) (hnot_L01U2 P1 hP1_not_y).2.2)
      (notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hnot_L01U2 Bs hBs_not_y).2.1 (hnot_L01U2 As hAs_not_y).1) (hnot_L01U2 As hAs_not_y).2.2) (hnot_L01U2 Q1 hQ1_not_y).2.2)
    have hnotC2 : vu0 ∉ C2.vars :=
      notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (notMem_vars_mul_of_notMem (hnot_L01U2 Bs hBs_not_y).2.1 (hnot_L01U2 As hAs_not_y).1) (hnot_L01U2 Bs hBs_not_y).2.2) (hnot_L01U2 Q1 hQ1_not_y).2.2
    have hpd := congrArg (pderiv vu0) hCeq
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_eq_zero_of_notMem_vars hnotC1,
      pderiv_eq_zero_of_notMem_vars hnotC2, mul_zero, add_zero] at hpd
    rw [pderiv_rename_upperInitSub 1 u0SubB (by decide) (hBs_not_y 0) (hBs_not_y 1) (hBs_not_y 2) (hBs_not_y 3),
      pderiv_rename_upperInitSub 1 u0SubB (by decide) (hAs_not_y 0) (hAs_not_y 1) (hAs_not_y 2) (hAs_not_y 3)] at hpd
    have hfac : C2 * rename (upperInitSub 1) (pairWronskian Bs As u0SubB) = 0 := by
      rw [pairWronskian, map_sub, map_mul, map_mul]
      linear_combination rename (upperInitSub 1) Bs * hpd - rename (upperInitSub 1) (pderiv u0SubB Bs) * hCeq
    have hC2_ne : C2 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 1 hBsne)
      (rename_lowerInitSub_ne_zero 0 hAsne))
      (rename_upperInitSub_ne_zero 2 (hBs_not_y 0) (hBs_not_y 1) (hBs_not_y 2) (hBs_not_y 3) hBsne))
      (rename_upperInitSub_ne_zero 2 (hQ1_not_y 0) (hQ1_not_y 1) (hQ1_not_y 2) (hQ1_not_y 3) hQ1ne)
    have hWnot (j : Fin 4) : w3Sub j ∉ (pairWronskian Bs As u0SubB).vars := by
      dsimp only [pairWronskian]
      exact notMem_vars_sub_of_notMem
        (notMem_vars_mul_of_notMem (notMem_vars_pd_of_notMem _ _ _ (hBs_not_y j)) (hAs_not_y j))
        (notMem_vars_mul_of_notMem (hBs_not_y j) (notMem_vars_pd_of_notMem _ _ _ (hAs_not_y j)))
    have hWBs : pairWronskian Bs As u0SubB = 0 :=
      (rename_upperInitSub_eq_zero_iff 1 (hWnot 0) (hWnot 1) (hWnot 2) (hWnot 3)).mp
        ((mul_eq_zero.mp hfac).resolve_left hC2_ne)
    exact pairWronskian_zero_of_cross_eq hAsne hrel hWBs
  -- 6) Kill `bSubB` via `(E1)`!
  have hWb : pairWronskian B₂0 A₀01 bSubB = 0 :=
    branchIIb_y1_dvd_A0_kill_var_E1 h hB0 hA000 hA010 hB1_y1 hA100_ne hWy2 hWy3
      bSubB u0SubB (upperInitSub 1 bSubB) rfl (by decide) (by decide) (by decide) hWu0
  -- 7) Every single one of the 15 `NonTop4` variables has `pairWronskian B₂0 A₀01 v = 0` ⇒ `B₂0 = C k * A₀01` ⇒ `(E2)` (`r=2`) kills `A₁00`!
  have hallW : ∀ v : NonTop4, pairWronskian B₂0 A₀01 v = 0 := fun v ↦ by
    rcases v with ⟨f, hf⟩
    have hcase : ∀ (g : Fin 4 → Bool) (hg : g ≠ top4V),
        pairWronskian B₂0 A₀01 ⟨g, hg⟩ = 0 := by
      intro g hg; revert hg
      cases h0 : g 0 <;> cases h1 : g 1 <;> cases h2 : g 2 <;> cases h3 : g 3 <;> intro hg
      all_goals
        have hge : g = fun i ↦ match i with | ⟨0, _⟩ => g 0 | ⟨1, _⟩ => g 1 | ⟨2, _⟩ => g 2 | ⟨3, _⟩ => g 3 := by
          funext i; fin_cases i <;> rfl
        rw [h0, h1, h2, h3] at hge; subst hge
      · rw [show (⟨_, _⟩ : NonTop4) = bSubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWb
      · rw [show (⟨_, _⟩ : NonTop4) = u3SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWu3
      · rw [show (⟨_, _⟩ : NonTop4) = u2SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWu2
      · rw [show (⟨_, _⟩ : NonTop4) = w23SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]
        simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hB20_w23, pderiv_eq_zero_of_notMem_vars hA001_w23]
      · rw [show (⟨_, _⟩ : NonTop4) = u1SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWu1
      · rw [show (⟨_, _⟩ : NonTop4) = w13SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWw13
      · rw [show (⟨_, _⟩ : NonTop4) = w12SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWw12
      · rw [show (⟨_, _⟩ : NonTop4) = w3Sub 0 by apply Subtype.ext; funext i; fin_cases i <;> rfl]
        simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hB20_y0, pderiv_eq_zero_of_notMem_vars hA001_y0]
      · rw [show (⟨_, _⟩ : NonTop4) = u0SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWu0
      · rw [show (⟨_, _⟩ : NonTop4) = w03SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWw03
      · rw [show (⟨_, _⟩ : NonTop4) = w02SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWw02
      · rw [show (⟨_, _⟩ : NonTop4) = w3Sub 1 by apply Subtype.ext; funext i; fin_cases i <;> rfl]
        simp [pairWronskian, pderiv_eq_zero_of_notMem_vars hB20_y1, pderiv_eq_zero_of_notMem_vars hA001_y1]
      · rw [show (⟨_, _⟩ : NonTop4) = w01SubB by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWw01
      · rw [show (⟨_, _⟩ : NonTop4) = w3Sub 2 by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWy2
      · rw [show (⟨_, _⟩ : NonTop4) = w3Sub 3 by apply Subtype.ext; funext i; fin_cases i <;> rfl]; exact hWy3
      · exact False.elim (hg (by funext i; fin_cases i <;> rfl))
    exact hcase f hf
  obtain ⟨k, hk⟩ := ratio_const_of_all_pairWronskian_zero hB20_deg hA001_deg hA001_ne hallW
  have hk_ne : k ≠ 0 := fun h0 ↦ hB20_ne (show B₂0 = 0 by rw [hk, h0, map_zero, zero_mul])
  have hA_L_ne (j : Fin 5) : lowerA4 (polyFn P) j ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero j (topASub_ne_zero_of_allDeg h)
  have hcl : clearedUpperEval P 2 A₁00 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := rename (lowerInitSub 0) A₀01 * rename (lowerInitSub 1) A₀01 * clearedUpperEval P 1 A₀01 * ∏ j : Fin 5, lowerA4 (polyFn P) j)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero 0 hA001_ne) (rename_lowerInitSub_ne_zero 1 hA001_ne))
        (clearedUpperEval_ne_zero h 1 hA001_deg hA001_ne)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_L_ne j)) fun a ha ↦ ?_
    simp only [map_mul, map_prod, eval_rename] at ha
    have haA0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haA : ∀ j : Fin 5, eval a (lowerA4 (polyFn P) j) ≠ 0 :=
      fun j ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) j (Finset.mem_univ j)
    have haU1 : eval (upperProf P a 1) A₀01 ≠ 0 := by
      have hcl1 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 1 hA001_deg a (fun j _ ↦ haA j)] at hcl1; exact right_ne_zero_of_mul hcl1
    have h1 := hE2 2 (Or.inl rfl) a haA
    change eval (upperProf P a 1) B₂0 *
        (eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a 2) A₀01 +
          eval (a ∘ lowerInitSub 0) B₂0 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 2) A₁00) =
      eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) A₀01 *
        eval (upperProf P a 2) B₂0 * eval (upperProf P a 1) A₀01 at h1
    rw [hk] at h1; simp only [map_mul, eval_C] at h1
    have h0 : eval (upperProf P a 2) A₁00 = 0 :=
      (mul_eq_zero.mp (show (k * k * eval (a ∘ lowerInitSub 0) A₀01 * eval (a ∘ lowerInitSub 1) A₀01 * eval (upperProf P a 1) A₀01) *
        eval (upperProf P a 2) A₁00 = 0 by linear_combination h1)).resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk_ne hk_ne) haA0) haA1) haU1)
    rw [eval_clearedUpperEval 2 hA100_deg a (fun j _ ↦ haA j), h0, mul_zero]
  exact clearedUpperEval_ne_zero h 2 hA100_deg hA100_ne hcl

/-- Step 3.5 (`branchIIb_A1_00_eq_zero`): Under `B|_{y₀=0} = 0`, `A₀00 = B₁00 = 0`, and `y₁ ∣ B₁`,
we unconditionally have `A₁00 = evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) = 0`! -/
theorem branchIIb_A1_00_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0) :
    evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) = 0 := by
  by_contra hA100_ne
  by_cases hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0
  · exact branchIIb_A1_00_kill_y1_dvd_A0 h hB0 hA000 hA010 hB1_y1 hA100_ne
  · exact branchIIb_A1_00_kill_main h hB0 hA000 hB1_y1 hA100_ne hA010



end BranchIIbKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
