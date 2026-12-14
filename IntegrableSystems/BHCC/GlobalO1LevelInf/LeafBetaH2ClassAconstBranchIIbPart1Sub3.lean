module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIIbPart1Sub1

/-!
# Main case and the Wronskian reduction

Part 3 of the Branch `(II'b)` elimination.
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


namespace LeafBetaH2ClassAconstBranchIIbPart1Internal

set_option maxHeartbeats 2400000 in
/-- Step 3.4 (`branchIIb_A1_00_kill_main`): Under `A₀00 = B₁_y1 = 0`, `A₀10 ≠ 0 ∧ A₁00 ≠ 0` is impossible. -/
theorem branchIIb_A1_00_kill_main [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0)
    (hA100_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0)
    (hA010_ne : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) ≠ 0) :
    False := by
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set B₂ := pderiv (w3Sub 1) B₁
  set A₀10 := evalZeroVar (w3Sub 1) (pderiv w23SubB A₀)
  set A₀01 := evalZeroVar w23SubB (pderiv (w3Sub 1) A₀)
  set A₀11 := pderiv w23SubB (pderiv (w3Sub 1) A₀)
  set A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁)
  set A₁10 := evalZeroVar (w3Sub 1) (pderiv w23SubB A₁)
  set A₁01 := evalZeroVar w23SubB (pderiv (w3Sub 1) A₁)
  set A₁11 := pderiv w23SubB (pderiv (w3Sub 1) A₁)
  set B₂0 := evalZeroVar w23SubB B₂
  set B₂1 := pderiv w23SubB B₂
  have hA_eq : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); linear_combination h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)); rwa [hB0, add_zero] at h1
  have hA₀_deg : ∀ v, A₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)
  have hB₂_deg : ∀ v, B₂.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar (w3Sub 0) (topASub P)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hB₂_y0 : w3Sub 0 ∉ B₂.vars := notMem_vars_pd_of_notMem B₁ (w3Sub 1) (w3Sub 0) hB₁_y0
  have hB₂_y1 : w3Sub 1 ∉ B₂.vars := notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1))
  have hB₁_ne : B₁ ≠ 0 := fun h0 ↦ topBSub_ne_zero_of_allDeg h (by rw [hB_eq, h0, mul_zero])
  have hB1_eq : B₁ = X (w3Sub 1) * B₂ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)); rwa [hB1_y1, add_zero] at h1
  have hB₂_ne : B₂ ≠ 0 := fun h0 ↦ hB₁_ne (by rw [hB1_eq, h0, mul_zero])
  have hB₂_sp : B₂ = B₂0 + X w23SubB * B₂1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₂_deg w23SubB); linear_combination h1
  have hA₀_sp : A₀ = X w23SubB * A₀10 + X (w3Sub 1) * (A₀01 + X w23SubB * A₀11) := by
    have h1 := decomp_w23_y1 A₀ hA₀_deg; rw [hA000, zero_add] at h1; linear_combination h1
  have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ hA010_ne (by show evalZeroVar (w3Sub 1) (pderiv w23SubB A₀) = 0; rw [h0, map_zero, map_zero])
  have hA₁_ne : A₁ ≠ 0 := fun h0 ↦ hA100_ne (by show evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁) = 0; rw [h0, map_zero, map_zero])
  have hA₀10_deg : ∀ v, A₀10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₀_deg v))
  have hA₀01_deg : ∀ v, A₀01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₀_deg v))
  have hA₀11_deg : ∀ v, A₀11.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans ((degreeOf_pderiv_le _ v _).trans (hA₀_deg v))
  have hA₁00_deg : ∀ v, A₁00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v))
  have hB₂0_deg : ∀ v, B₂0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₂_deg v)
  have hB₂1_deg : ∀ v, B₂1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₂_deg v)
  let e_t : InitialVertex 4 := edgeY5 0 1 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  let e_s : InitialVertex 4 := edgeY5 0 2 (by decide)
  let w0v : InitialVertex 4 := lowerInitSub 0 w23SubB
  let e12 : InitialVertex 4 := edgeY5 1 2 (by decide)
  have he_t_L0 : e_t = lowerInitSub 0 (w3Sub 0) := by decide
  have he_t_L1 : e_t = lowerInitSub 1 (w3Sub 0) := by decide
  have he_s_L0 : e_s = lowerInitSub 0 (w3Sub 1) := by decide
  have he_s_L2 : e_s = lowerInitSub 2 (w3Sub 0) := by decide
  have hw0v_L1 : w0v = lowerInitSub 1 w23SubB := by decide
  have he12_L1 : e12 = lowerInitSub 1 (w3Sub 1) := by decide
  have hU1_es_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQw : w23SubB ∉ Q.vars)
      (a : InitialData 4 K) (s : K) : eval (upperProf P (update a e_s s) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e_s Q (fun u hu hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · have hu23 : u = w23SubB := Subtype.ext (insertNth_bool_injective 1 true
        (congrArg Subtype.val (heq.trans (by decide : e_s = ⟨Fin.insertNth 1 true w23SubB.1, by decide⟩))))
      exact hQw (hu23 ▸ hu)
    · have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← h0]; exact hmem)
      have hm2 : m ≠ 2 := fun h2 ↦ hQy1 (by rw [← show upSlot 1 2 = w3Sub 1 by decide, ← h2]; exact hmem)
      simp [e_s, edgeY5_val, hm0, hm2]
  have hU2_es_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e_s s) 2) Q = eval (upperProf P a 2) Q := by
    refine eval_upperProf_update_indep hMA 2 e_s Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 2) heq
      simp only [Fin.insertNth_apply_same, e_s, edgeY5_val] at h1
      have hf : decide ((2 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 2) = false := by simp
      rw [hf] at h1; exact Bool.noConfusion h1
    · have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← h0]; exact hmem)
      simp [e_s, edgeY5_val, hm0, hm]
  have ht1 := branchIIb_t1_rel h hB0 hA000 hB1_y1
  -- Case 1: `B₂0 = 0` immediately kills `A₁00` by varying `e_s` in `ht1` for `r = 2`!
  by_cases hB20 : B₂0 = 0
  · apply hA100_ne
    let G0 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₂ * rename (lowerInitSub 1) A₀ *
        rename (lowerInitSub 0) A₀10 * (X w0v : MvPolynomial (InitialVertex 4) K) *
        (X e_s : MvPolynomial (InitialVertex 4) K) * clearedUpperEval P 1 B₁
    have hG0 : G0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero 0 hA₀_ne) (rename_lowerInitSub_ne_zero 0 hB₂_ne))
        (rename_lowerInitSub_ne_zero 1 hA₀_ne)) (rename_lowerInitSub_ne_zero 0 hA010_ne))
        (MvPolynomial.X_ne_zero w0v)) (MvPolynomial.X_ne_zero e_s))
        (clearedUpperEval_ne_zero h 1 hB₁_deg hB₁_ne)
    refine eq_zero_of_eval_upperProf_zero h 2 A₁00 G0 hG0 fun a haG haA ↦ ?_
    simp only [G0, map_mul, eval_rename, eval_X] at haG
    have haA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
    have haB2_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
    have haA0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
    have haA010_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
    have haw0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
    have haes := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have haB1_U1 : eval (upperProf P a 1) B₁ ≠ 0 := by
      have hcl := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval 1 hB₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haB1_0 : eval (a ∘ lowerInitSub 0) B₁ ≠ 0 := by
      rw [hB1_eq, map_mul, eval_X, Function.comp_apply, ← he_s_L0]; exact mul_ne_zero haes haB2_0
    let a0_0 := a w0v * eval (a ∘ lowerInitSub 0) A₀10
    let a0_1 := eval (a ∘ lowerInitSub 0) A₀01 + a w0v * eval (a ∘ lowerInitSub 0) A₀11
    let b2_0 := eval (a ∘ lowerInitSub 0) B₂
    let Kval := eval (upperProf P a 2) A₀10 - (eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀) * eval (upperProf P a 2) A₀01
    let Gbad : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₁ * clearedUpperEval P 1 B₁ *
        (∏ m : Fin 5, lowerA4 (polyFn P) m)
    let badP : Polynomial K := aeval (fun w : InitialVertex 4 ↦ if w = e_s then Polynomial.X else Polynomial.C (a w)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e_s s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f w ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hw : w = e_s <;> simp [hw]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e_s)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; simp only [map_mul, map_prod, eval_rename] at hev
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero haA0_0 haB1_0)
        (by rw [eval_clearedUpperEval 1 hB₁_deg a (fun k _ ↦ haA k)]
            exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) haB1_U1))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (a0_0 * Kval)
      (a0_1 * Kval - b2_0 * eval (upperProf P a 2) A₁00)
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; simp only [map_mul, map_prod, eval_rename] at hs
        have hsA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
        have hsB1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
        have hsB1_cl := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
        have hsA_all : ∀ m : Fin 5, eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m)
        have hsB1_U1 : eval (upperProf P (update a e_s s) 1) B₁ ≠ 0 := by
          rw [eval_clearedUpperEval 1 hB₁_deg _ (fun k _ ↦ hsA_all k)] at hsB1_cl; exact right_ne_zero_of_mul hsB1_cl
        have hsA0_1 : eval (update a e_s s ∘ lowerInitSub 1) A₀ ≠ 0 := by
          rwa [eval_update_rename_lower_indep 1 e_s (by decide) a s A₀]
        have hrel := ht1 (update a e_s s) hsA0_0 hsB1_0 hsA0_1 (fun m _ _ ↦ hsA_all m) 2 (Or.inl rfl)
        dsimp only at hrel; dsimp only [B₂0] at hB20
        rw [hB20, map_zero, mul_zero, zero_mul] at hrel
        have hsub := (mul_eq_zero.mp hrel).resolve_left hsB1_U1
        rw [eval_update_rename_lower_indep 1 e_s (by decide) a s B₁,
          eval_update_rename_lower_indep 1 e_s (by decide) a s A₀,
          hU2_es_ind A₀10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0)) a s,
          hU2_es_ind A₀01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0)) a s,
          hU2_es_ind A₁00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₁_y0)) a s] at hsub
        have hA0_L0s : eval (update a e_s s ∘ lowerInitSub 0) A₀ = a0_0 + a0_1 * s := by
          rw [comp_update_lowerInitSub_eq 0 e_s (w3Sub 1) he_s_L0 a s, hA₀_sp]
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1),
            eval_update_of_notMem (show w3Sub 1 ∉ A₀10.vars from notMem_vars_evalZeroVar (w3Sub 1) _),
            eval_update_of_notMem (show w3Sub 1 ∉ A₀01.vars from notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1)))),
            eval_update_of_notMem (show w3Sub 1 ∉ A₀11.vars from notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1))))]
          dsimp only [a0_0, a0_1, Function.comp_apply, w0v]; ring
        have hB1_L0s : eval (update a e_s s ∘ lowerInitSub 0) B₁ = s * b2_0 := by
          rw [comp_update_lowerInitSub_eq 0 e_s (w3Sub 1) he_s_L0 a s, hB1_eq, map_mul, eval_X, update_self,
            eval_update_of_notMem hB₂_y1]
        rw [hA0_L0s] at hsA0_0
        rw [hA0_L0s, hB1_L0s] at hsub
        have hinv : (a0_0 + a0_1 * s) * (s * b2_0 / (a0_0 + a0_1 * s)) = s * b2_0 := mul_div_cancel₀ _ hsA0_0
        dsimp only [Kval]
        linear_combination (a0_0 + a0_1 * s) * hsub + eval (upperProf P a 2) A₁00 * hinv
    have hK0 : Kval = 0 := (mul_eq_zero.mp hlin.1).resolve_left (mul_ne_zero haw0 haA010_0)
    have h1 := hlin.2; rw [hK0, mul_zero, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left haB2_0
  -- Case 2: `B₂0 ≠ 0`!
  -- Step 2a: Varying `e_s` in `ht1` (`r = 2`) yields `(A₀01(L₀) + w0v A₀11(L₀)) B₂0(U₁) = w0v A₀10(L₀) B₂1(U₁)`!
  have hL0_U1_rel : ∀ a : InitialData 4 K,
      eval a (rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₂ * rename (lowerInitSub 1) A₀ *
        rename (lowerInitSub 2) A₀ * rename (lowerInitSub 2) B₁ *
        rename (lowerInitSub 0) A₀10 * (X w0v : MvPolynomial (InitialVertex 4) K) *
        (X e_s : MvPolynomial (InitialVertex 4) K) * clearedUpperEval P 2 A₁00) ≠ 0 →
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      (eval (a ∘ lowerInitSub 0) A₀01 + a w0v * eval (a ∘ lowerInitSub 0) A₀11) * eval (upperProf P a 1) B₂0 =
        a w0v * eval (a ∘ lowerInitSub 0) A₀10 * eval (upperProf P a 1) B₂1 := by
    intro a haG haA
    simp only [map_mul, eval_rename, eval_X] at haG
    have haA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))))
    have haB2_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))))
    have haA0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))
    have haB1_2 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
    have haA010_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
    have haw0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
    have haes := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have haA100_2 : eval (upperProf P a 2) A₁00 ≠ 0 := by
      have hcl := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval 2 hA₁00_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haB1_0 : eval (a ∘ lowerInitSub 0) B₁ ≠ 0 := by
      rw [hB1_eq, map_mul, eval_X, Function.comp_apply, ← he_s_L0]; exact mul_ne_zero haes haB2_0
    let A0_0 := a w0v * eval (a ∘ lowerInitSub 0) A₀10
    let A0_1 := eval (a ∘ lowerInitSub 0) A₀01 + a w0v * eval (a ∘ lowerInitSub 0) A₀11
    let b2_0 := eval (a ∘ lowerInitSub 0) B₂
    let a0_2 := eval (a ∘ lowerInitSub 2) A₀; let a1_2 := eval (a ∘ lowerInitSub 2) A₁
    let b1_2 := eval (a ∘ lowerInitSub 2) B₁
    let c1 := eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀
    let K2 := eval (upperProf P a 2) A₀10 - c1 * eval (upperProf P a 2) A₀01
    let M2 := eval (upperProf P a 2) A₁00
    let R2 := c1 * eval (upperProf P a 2) B₂0
    let b20_1 := eval (upperProf P a 1) B₂0; let b21_1 := eval (upperProf P a 1) B₂1
    let a010_1 := eval (upperProf P a 1) A₀10; let a001_1 := eval (upperProf P a 1) A₀01
    let a011_1 := eval (upperProf P a 1) A₀11
    let Gbad : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₁ * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    let badP : Polynomial K := aeval (fun w : InitialVertex 4 ↦ if w = e_s then Polynomial.X else Polynomial.C (a w)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e_s s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f w ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hw : w = e_s <;> simp [hw]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e_s)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; simp only [map_mul, map_prod, eval_rename] at hev
      exact mul_ne_zero (mul_ne_zero haA0_0 haB1_0) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
    let C1 := -b1_2 * b20_1 * A0_0 * K2 + R2 * A0_0 * (a0_2 * a010_1 - b1_2 * a001_1)
    let C2 := -b1_2 * b20_1 * (A0_1 * K2 - b2_0 * M2) - b1_2 * b21_1 * A0_0 * K2 +
      R2 * (A0_0 * (a1_2 * a010_1 - b1_2 * a011_1) + A0_1 * (a0_2 * a010_1 - b1_2 * a001_1))
    let C3 := -b1_2 * b21_1 * (A0_1 * K2 - b2_0 * M2) +
      R2 * A0_1 * (a1_2 * a010_1 - b1_2 * a011_1)
    let P_s : Polynomial K :=
      Polynomial.C C1 * Polynomial.X + Polynomial.C C2 * Polynomial.X ^ 2 + Polynomial.C C3 * Polynomial.X ^ 3
    have hPs : P_s = 0 := poly_eq_zero_of_eval_zero_outside P_s badP hbadP_ne fun s hs ↦ by
      rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; simp only [map_mul, map_prod, eval_rename] at hs
      have hsA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul hs)
      have hsB1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
      have hsA_all : ∀ m : Fin 5, eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m)
      have hsA0_1 : eval (update a e_s s ∘ lowerInitSub 1) A₀ ≠ 0 := by
        rwa [eval_update_rename_lower_indep 1 e_s (by decide) a s A₀]
      have hrel := ht1 (update a e_s s) hsA0_0 hsB1_0 hsA0_1 (fun m _ _ ↦ hsA_all m) 2 (Or.inl rfl)
      rw [eval_update_rename_lower_indep 1 e_s (by decide) a s B₁,
        eval_update_rename_lower_indep 1 e_s (by decide) a s A₀,
        hU2_es_ind A₀10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0)) a s,
        hU2_es_ind A₀01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0)) a s,
        hU2_es_ind A₁00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₁_y0)) a s,
        hU2_es_ind B₂0 (notMem_vars_ez_of_notMem _ _ _ hB₂_y0) a s] at hrel
      have hA0_L0s : eval (update a e_s s ∘ lowerInitSub 0) A₀ = A0_0 + A0_1 * s := by
        rw [comp_update_lowerInitSub_eq 0 e_s (w3Sub 1) he_s_L0 a s, hA₀_sp]
        simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w23SubB ≠ w3Sub 1),
          eval_update_of_notMem (show w3Sub 1 ∉ A₀10.vars from notMem_vars_evalZeroVar (w3Sub 1) _),
          eval_update_of_notMem (show w3Sub 1 ∉ A₀01.vars from notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1)))),
          eval_update_of_notMem (show w3Sub 1 ∉ A₀11.vars from notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1))))]
        dsimp only [A0_0, A0_1, Function.comp_apply]
        rw [show lowerInitSub 0 w23SubB = w0v by decide]; ring
      have hB1_L0s : eval (update a e_s s ∘ lowerInitSub 0) B₁ = s * b2_0 := by
        rw [comp_update_lowerInitSub_eq 0 e_s (w3Sub 1) he_s_L0 a s, hB1_eq, map_mul, eval_X, update_self,
          eval_update_of_notMem hB₂_y1]
      have hd2_ne : a0_2 + a1_2 * s ≠ 0 := by
        have h2 := hsA_all 2
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq 2 e_s (w3Sub 0) he_s_L2 a s,
          hA_eq, map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0] at h2
        convert h2 using 1; dsimp only [a0_2, a1_2]; ring
      have hZ2s : lowerZ P id (update a e_s s) 2 = -(s * b1_2) / (a0_2 + a1_2 * s) := by
        rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 2 e_s (w3Sub 0) he_s_L2 a s, hB_eq, hA_eq]
        simp only [map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]
        dsimp only [a0_2, a1_2, b1_2]; ring
      have hU1_w : upperProf P (update a e_s s) 1 w23SubB = s := by
        rw [upperProf_of_lt P _ 1 w23SubB (by decide),
          show (⟨Fin.insertNth 1 true w23SubB.1, _⟩ : InitialVertex 4) = e_s from Subtype.ext (by dsimp only; decide),
          update_self]
      have hU1_y1 : upperProf P (update a e_s s) 1 (w3Sub 1) = -(s * b1_2) / (a0_2 + a1_2 * s) := by
        rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot P _ (by decide), hZ2s]
      have hB1_U1s : eval (upperProf P (update a e_s s) 1) B₁ =
          (-(s * b1_2) / (a0_2 + a1_2 * s)) * (b20_1 + s * b21_1) := by
        rw [hB1_eq, hB₂_sp, map_mul, map_add, map_mul, eval_X, eval_X, hU1_w, hU1_y1,
          hU1_es_ind B₂0 (notMem_vars_ez_of_notMem _ _ _ hB₂_y0) (notMem_vars_ez_of_notMem _ _ _ hB₂_y1)
            (notMem_vars_evalZeroVar w23SubB B₂) a s,
          hU1_es_ind B₂1 (notMem_vars_pd_of_notMem _ _ _ hB₂_y0) (notMem_vars_pd_of_notMem _ _ _ hB₂_y1)
            (notMem_vars_pderiv_of_degreeOf_le_one (hB₂_deg w23SubB)) a s]
      have hA0_U1s : eval (upperProf P (update a e_s s) 1) A₀ =
          s * a010_1 + (-(s * b1_2) / (a0_2 + a1_2 * s)) * (a001_1 + s * a011_1) := by
        rw [hA₀_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1_w, hU1_y1,
          hU1_es_ind A₀10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0))
            (notMem_vars_evalZeroVar (w3Sub 1) _)
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg w23SubB))) a s,
          hU1_es_ind A₀01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0))
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1))))
            (notMem_vars_evalZeroVar w23SubB _) a s,
          hU1_es_ind A₀11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1))))
            (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 1) w23SubB A₀).trans (hA₀_deg w23SubB))) a s]
      rw [hA0_L0s] at hsA0_0
      dsimp only at hrel
      rw [hA0_L0s, hB1_L0s, hB1_U1s, hA0_U1s] at hrel
      have hinv0 : (A0_0 + A0_1 * s) * (s * b2_0 / (A0_0 + A0_1 * s)) = s * b2_0 := mul_div_cancel₀ _ hsA0_0
      have hinv2 : (a0_2 + a1_2 * s) * (-(s * b1_2) / (a0_2 + a1_2 * s)) = -(s * b1_2) := mul_div_cancel₀ _ hd2_ne
      simp only [P_s, C1, C2, C3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      dsimp only [c1, K2, M2, R2] at hrel ⊢
      linear_combination (A0_0 + A0_1 * s) * (a0_2 + a1_2 * s) * hrel -
        ((b20_1 + s * b21_1) * ((A0_0 + A0_1 * s) * (eval (upperProf P a 2) A₀10 - (eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀) * eval (upperProf P a 2) A₀01) - s * b2_0 * eval (upperProf P a 2) A₁00) +
          (eval (a ∘ lowerInitSub 1) B₁ / eval (a ∘ lowerInitSub 1) A₀ * eval (upperProf P a 2) B₂0) * (A0_0 + A0_1 * s) * (a001_1 + s * a011_1)) * hinv2 +
        ((-(s * b1_2) / (a0_2 + a1_2 * s)) * (a0_2 + a1_2 * s) * (b20_1 + s * b21_1) * eval (upperProf P a 2) A₁00) * hinv0
    have h1 : C1 = 0 := by
      have := congrArg (fun r' : Polynomial K ↦ r'.coeff 1) hPs
      simp [P_s ] at this; exact this
    have h2 : C2 = 0 := by
      have := congrArg (fun r' : Polynomial K ↦ r'.coeff 2) hPs
      simp [P_s ] at this; exact this
    have h3 : C3 = 0 := by
      have := congrArg (fun r' : Polynomial K ↦ r'.coeff 3) hPs
      simp [P_s ] at this; exact this
    have hfac : A0_0 * b1_2 * b2_0 * M2 * (A0_1 * b20_1 - A0_0 * b21_1) = 0 := by
      dsimp only [C1, C2, C3] at h1 h2 h3
      linear_combination -(A0_1 ^ 2 * h1 - A0_0 * A0_1 * h2 + A0_0 ^ 2 * h3)
    have hne : A0_0 * b1_2 * b2_0 * M2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero haw0 haA010_0) haB1_2) haB2_0) haA100_2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  -- Step 2b: Vary `w0v = (0,0,0,1,1)` in `hL0_U1_rel` (`U₁` is 100% indep of `w0v`!) to get `A₀01 = 0` and `B₂1 = 0 ↔ A₀11 = 0`!
  have hU1_w0v_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars)
      (a : InitialData 4 K) (w : K) : eval (upperProf P (update a w0v w) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_upperProf_update_indep hMA 1 w0v Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a w
    · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
      have hbit : w0v.1 1 = false := by decide
      simp only [Fin.insertNth_apply_same, hbit] at h1; exact Bool.noConfusion h1
    · have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← h0]; exact hmem)
      have hm2 : m ≠ 2 := fun h2 ↦ hQy1 (by rw [← show upSlot 1 2 = w3Sub 1 by decide, ← h2]; exact hmem)
      rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hm0
      · exact absurd rfl hm
      · exact absurd rfl hm2
      · decide
      · decide
  have hA001_and_B21 : A₀01 = 0 ∧ (B₂1 = 0 ↔ A₀11 = 0) := by
    let Hw : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₂ * rename (lowerInitSub 1) A₀ *
        rename (lowerInitSub 2) A₀ * rename (lowerInitSub 2) B₁ *
        rename (lowerInitSub 0) A₀10 * (X w0v : MvPolynomial (InitialVertex 4) K) *
        (X e_s : MvPolynomial (InitialVertex 4) K) * clearedUpperEval P 2 A₁00
    have hHw : Hw ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero 0 hA₀_ne) (rename_lowerInitSub_ne_zero 0 hB₂_ne))
        (rename_lowerInitSub_ne_zero 1 hA₀_ne)) (rename_lowerInitSub_ne_zero 2 hA₀_ne))
        (rename_lowerInitSub_ne_zero 2 hB₁_ne)) (rename_lowerInitSub_ne_zero 0 hA010_ne))
        (MvPolynomial.X_ne_zero w0v)) (MvPolynomial.X_ne_zero e_s))
        (clearedUpperEval_ne_zero h 2 hA₁00_deg hA100_ne)
    have hsplit : ∀ a : InitialData 4 K, eval a Hw ≠ 0 →
        (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
        eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a 1) B₂0 = 0 ∧
        eval (a ∘ lowerInitSub 0) A₀11 * eval (upperProf P a 1) B₂0 =
          eval (a ∘ lowerInitSub 0) A₀10 * eval (upperProf P a 1) B₂1 := by
      intro a haH haA
      let Gbad : MvPolynomial (InitialVertex 4) K := Hw * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = w0v then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (w : K) : badP.eval w = eval (update a w0v w) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = w0v <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a w0v)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_mul, map_prod] at hev
        exact mul_ne_zero haH (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
      have hlin := lin_coeffs_eq_zero_outside
        (eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a 1) B₂0)
        (eval (a ∘ lowerInitSub 0) A₀11 * eval (upperProf P a 1) B₂0 -
          eval (a ∘ lowerInitSub 0) A₀10 * eval (upperProf P a 1) B₂1)
        badP hbadP_ne fun w hw ↦ by
          rw [hbadP_ev] at hw; dsimp only [Gbad] at hw; rw [map_mul, map_prod] at hw
          have hrel := hL0_U1_rel (update a w0v w) (left_ne_zero_of_mul hw)
            (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw)) m (Finset.mem_univ m))
          rw [update_self,
            eval_update_lower_indep_of_notMem 0 w0v w23SubB rfl A₀01 (notMem_vars_evalZeroVar w23SubB _) a w,
            eval_update_lower_indep_of_notMem 0 w0v w23SubB rfl A₀10
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg w23SubB))) a w,
            eval_update_lower_indep_of_notMem 0 w0v w23SubB rfl A₀11
              (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 1) w23SubB A₀).trans (hA₀_deg w23SubB))) a w,
            hU1_w0v_ind B₂0 (notMem_vars_ez_of_notMem _ _ _ hB₂_y0) (notMem_vars_ez_of_notMem _ _ _ hB₂_y1) a w,
            hU1_w0v_ind B₂1 (notMem_vars_pd_of_notMem _ _ _ hB₂_y0) (notMem_vars_pd_of_notMem _ _ _ hB₂_y1) a w] at hrel
          linear_combination hrel
      exact ⟨hlin.1, sub_eq_zero.mp hlin.2⟩
    have hA001_z : A₀01 = 0 := by
      have hren0 : rename (lowerInitSub 0) A₀01 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := Hw * clearedUpperEval P 1 B₂0 * (∏ m : Fin 5, lowerA4 (polyFn P) m))
          (mul_ne_zero (mul_ne_zero hHw (clearedUpperEval_ne_zero h 1 hB₂0_deg hB20))
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
              rw [lowerA4_eq_rename_topASub hMA]
              exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h))) fun a ha ↦ ?_
        rw [map_mul, map_mul, map_prod] at ha
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have haB20_1 : eval (upperProf P a 1) B₂0 ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
          rw [eval_clearedUpperEval 1 hB₂0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
        rw [eval_rename]
        exact (mul_eq_zero.mp (hsplit a (left_ne_zero_of_mul (left_ne_zero_of_mul ha)) haA).1).resolve_right haB20_1
      exact MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (hren0.trans (map_zero _).symm)
    refine ⟨hA001_z, ⟨fun hB21_z ↦ ?_, fun hA011_z ↦ ?_⟩⟩
    · have hren0 : rename (lowerInitSub 0) A₀11 = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := Hw * clearedUpperEval P 1 B₂0 * (∏ m : Fin 5, lowerA4 (polyFn P) m))
          (mul_ne_zero (mul_ne_zero hHw (clearedUpperEval_ne_zero h 1 hB₂0_deg hB20))
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ by
              rw [lowerA4_eq_rename_topASub hMA]
              exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h))) fun a ha ↦ ?_
        rw [map_mul, map_mul, map_prod] at ha
        have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
        have haB20_1 : eval (upperProf P a 1) B₂0 ≠ 0 := by
          have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
          rw [eval_clearedUpperEval 1 hB₂0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
        have h2 := (hsplit a (left_ne_zero_of_mul (left_ne_zero_of_mul ha)) haA).2
        rw [hB21_z, map_zero, mul_zero] at h2
        rw [eval_rename]; exact (mul_eq_zero.mp h2).resolve_right haB20_1
      exact MvPolynomial.rename_injective _ (lowerInitSub_injective 0) (hren0.trans (map_zero _).symm)
    · refine eq_zero_of_eval_upperProf_zero h 1 B₂1 Hw hHw fun a haH haA ↦ ?_
      have h2 := (hsplit a haH haA).2
      rw [hA011_z, map_zero, zero_mul] at h2
      simp only [Hw, map_mul, eval_rename, eval_X] at haH
      have haA010_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haH)))
      exact (mul_eq_zero.mp h2.symm).resolve_left haA010_0
  have hA001_z := hA001_and_B21.1
  have hB21_iff := hA001_and_B21.2
  -- Step 2c: Extract the full `t`-polynomial `P_t = 0` from `U₁` vs `U₂` at `t = e_t`!
  have hPt_zero : ∀ a : InitialData 4 K,
      eval (a ∘ lowerInitSub 0) A₀ ≠ 0 → eval (a ∘ lowerInitSub 0) B₁ ≠ 0 →
      eval (a ∘ lowerInitSub 1) A₀ ≠ 0 →
      (∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a (lowerA4 (polyFn P) m) ≠ 0) →
      let a0L0 := eval (a ∘ lowerInitSub 0) A₀; let a1L0 := eval (a ∘ lowerInitSub 0) A₁
      let b1L0 := eval (a ∘ lowerInitSub 0) B₁
      let a0L1 := eval (a ∘ lowerInitSub 1) A₀; let a1L1 := eval (a ∘ lowerInitSub 1) A₁
      let b1L1 := eval (a ∘ lowerInitSub 1) B₁
      let d0p : Polynomial K := Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X
      let d1p : Polynomial K := Polynomial.C a0L1 + Polynomial.C a1L1 * Polynomial.X
      let z1p : Polynomial K := -Polynomial.X * Polynomial.C b1L1
      let evalA0_div : Polynomial K :=
        d1p * Polynomial.C (eval (upperProf P a 2) A₀10) + z1p * Polynomial.C (eval (upperProf P a 2) A₀11)
      let evalA1_p : Polynomial K :=
        d1p * Polynomial.C (MvPolynomial.eval (upperProf P a 2) A₁00) +
        Polynomial.X * d1p * Polynomial.C (MvPolynomial.eval (upperProf P a 2) A₁10) +
        z1p * Polynomial.C (MvPolynomial.eval (upperProf P a 2) A₁01) +
        Polynomial.X * z1p * Polynomial.C (MvPolynomial.eval (upperProf P a 2) A₁11)
      let evalB1_div : Polynomial K :=
        -Polynomial.C b1L1 * (Polynomial.C (MvPolynomial.eval (upperProf P a 2) B₂0) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 2) B₂1))
      Polynomial.C (MvPolynomial.eval (upperProf P a 1) B₁) * (d0p * evalA0_div - Polynomial.C b1L0 * evalA1_p) -
        evalB1_div * (d0p * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₀) -
          Polynomial.X * Polynomial.C b1L0 * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₁)) = 0 := by
    intro a haA0_0 haB1_0 haA0_1 haA234 a0L0 a1L0 b1L0 a0L1 a1L1 b1L1 d0p d1p z1p evalA0_div evalA1_p evalB1_div

    have hU1_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (t : K) :
        eval (upperProf P (update a e_t t) 1) Q = eval (upperProf P a 1) Q := by
      refine eval_upperProf_update_indep hMA 1 e_t Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
      · have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 1) heq
        simp only [Fin.insertNth_apply_same, e_t, edgeY5_val] at h1
        have hf : decide ((1 : Fin 5) ≠ 0 ∧ (1 : Fin 5) ≠ 1) = false := by simp
        rw [hf] at h1; exact Bool.noConfusion h1
      · have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← h0]; exact hmem)
        simp [e_t, edgeY5_val, hm0, hm]
    have hU2_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (hQw : w23SubB ∉ Q.vars) (t : K) :
        eval (upperProf P (update a e_t t) 2) Q = eval (upperProf P a 2) Q := by
      refine eval_upperProf_update_indep hMA 2 e_t Q (fun u hu hw heq ↦ ?_) (fun m _ hmem ↦ ?_) a t
      · have hu23 : u = w23SubB := Subtype.ext (insertNth_bool_injective 2 true
          (congrArg Subtype.val (heq.trans (by decide : e_t = ⟨Fin.insertNth 2 true w23SubB.1, by decide⟩))))
        exact hQw (hu23 ▸ hu)
      · have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← h0]; exact hmem)
        have hm1 : m ≠ 1 := fun h1 ↦ hQy1 (by rw [← show upSlot 2 1 = w3Sub 1 by decide, ← h1]; exact hmem)
        simp [e_t, edgeY5_val, hm0, hm1]
    let q_t : Polynomial K := Polynomial.X * d0p * d1p
    have hq_ne : q_t ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_
      · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [d0p, a0L0, haA0_0] at this
      · intro h0; have := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0; simp [d1p, a0L1, haA0_1] at this
    refine poly_eq_zero_of_eval_zero_outside _ q_t hq_ne fun t ht ↦ ?_
    simp only [q_t, d0p, d1p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at ht
    have ht0 : t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd0 : a0L0 + a1L0 * t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hd1 : a0L1 + a1L1 * t ≠ 0 := right_ne_zero_of_mul ht
    have hAa_t : ∀ m : Fin 5, eval (update a e_t t) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      by_cases hm0 : m = 0
      · subst hm0; rw [comp_update_lowerInitSub_eq 0 e_t (w3Sub 0) he_t_L0 a t, hA_eq, map_add, map_mul, eval_X,
          update_self, eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd0 using 1; ring
      · by_cases hm1 : m = 1
        · subst hm1; rw [comp_update_lowerInitSub_eq 1 e_t (w3Sub 0) he_t_L1 a t, hA_eq, map_add, map_mul, eval_X,
            update_self, eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0]; convert hd1 using 1; ring
        · rw [comp_update_lowerInitSub_of_edgeY5 (by decide) hm0 hm1 a t]
          simpa [lowerA4_eq_rename_topASub hMA, eval_rename] using haA234 m hm0 hm1
    have hZ0_t : lowerZ P id (update a e_t t) 0 = -(t * b1L0) / (a0L0 + a1L0 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 0 e_t (w3Sub 0) he_t_L0 a t, hB_eq, hA_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
    have hZ1_t : lowerZ P id (update a e_t t) 1 = -(t * b1L1) / (a0L1 + a1L1 * t) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq 1 e_t (w3Sub 0) he_t_L1 a t, hB_eq, hA_eq]
      simp only [map_add, map_mul, eval_X, update_self,
        eval_update_of_notMem hA₀_y0, eval_update_of_notMem hA₁_y0, eval_update_of_notMem hB₁_y0]; ring
    have hZ0_ne : lowerZ P id (update a e_t t) 0 ≠ 0 := by
      rw [hZ0_t]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht0 haB1_0)) hd0
    have hcr := cross_upperProf h (update a e_t t) 1 2 hAa_t
    rw [hB_eq, hA_eq] at hcr; simp only [map_add, map_mul, eval_X] at hcr
    have h1y0 : upperProf P (update a e_t t) 1 (w3Sub 0) = lowerZ P id (update a e_t t) 0 := by
      simpa [show upSlot 1 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 1) (m := 0) (by decide)
    have h2y0 : upperProf P (update a e_t t) 2 (w3Sub 0) = lowerZ P id (update a e_t t) 0 := by
      simpa [show upSlot 2 0 = w3Sub 0 by decide] using upperProf_upSlot P _ (r := 2) (m := 0) (by decide)
    rw [h1y0, h2y0, hU1_ind B₁ hB₁_y0 t, hU1_ind A₀ hA₀_y0 t, hU1_ind A₁ hA₁_y0 t] at hcr
    have hcr' : eval (upperProf P a 1) B₁ *
          (eval (upperProf P (update a e_t t) 2) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P (update a e_t t) 2) A₁) =
        eval (upperProf P (update a e_t t) 2) B₁ *
          (eval (upperProf P a 1) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P a 1) A₁) := by
      have hfac : lowerZ P id (update a e_t t) 0 *
          (eval (upperProf P a 1) B₁ * (eval (upperProf P (update a e_t t) 2) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P (update a e_t t) 2) A₁) -
            eval (upperProf P (update a e_t t) 2) B₁ * (eval (upperProf P a 1) A₀ + lowerZ P id (update a e_t t) 0 * eval (upperProf P a 1) A₁)) = 0 := by
        linear_combination hcr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hZ0_ne)
    have h2w : upperProf P (update a e_t t) 2 w23SubB = t := by
      rw [upperProf_of_lt P _ 2 w23SubB (by decide),
        show (⟨Fin.insertNth 2 true w23SubB.1, _⟩ : InitialVertex 4) = e_t from Subtype.ext (by dsimp only; decide), update_self]
    have h2y1 : upperProf P (update a e_t t) 2 (w3Sub 1) = lowerZ P id (update a e_t t) 1 := by
      simpa [show upSlot 2 1 = w3Sub 1 by decide] using upperProf_upSlot P _ (r := 2) (m := 1) (by decide)
    have hA0r : (a0L1 + a1L1 * t) * eval (upperProf P (update a e_t t) 2) A₀ = t * evalA0_div.eval t := by
      rw [hA₀_sp, hA001_z, zero_add]
      simp only [map_add, map_mul, eval_X, h2w, h2y1, hZ1_t,
        hU2_ind A₀10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0))
          (notMem_vars_evalZeroVar (w3Sub 1) _)
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg w23SubB))) t,
        hU2_ind A₀11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1))))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 1) w23SubB A₀).trans (hA₀_deg w23SubB))) t]
      simp only [evalA0_div, d1p, z1p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hd1]
    have hA1r : (a0L1 + a1L1 * t) * eval (upperProf P (update a e_t t) 2) A₁ = evalA1_p.eval t := by
      conv_lhs => rw [decomp_w23_y1 A₁ hA₁_deg]
      change (a0L1 + a1L1 * t) * eval (upperProf P (update a e_t t) 2) (A₁00 + X w23SubB * A₁10 + X (w3Sub 1) * A₁01 + X w23SubB * X (w3Sub 1) * A₁11) = _
      simp only [map_add, map_mul, eval_X, h2w, h2y1, hZ1_t,
        hU2_ind A₁00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₁_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₁)) (notMem_vars_evalZeroVar w23SubB _) t,
        hU2_ind A₁10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁_y0))
          (notMem_vars_evalZeroVar (w3Sub 1) _)
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg w23SubB))) t,
        hU2_ind A₁01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1))))
          (notMem_vars_evalZeroVar w23SubB _) t,
        hU2_ind A₁11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1))))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 1) w23SubB A₁).trans (hA₁_deg w23SubB))) t]
      simp only [evalA1_p, d1p, z1p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hd1]
    have hB1r : (a0L1 + a1L1 * t) * eval (upperProf P (update a e_t t) 2) B₁ = t * evalB1_div.eval t := by
      rw [hB1_eq, hB₂_sp]
      simp only [map_add, map_mul, eval_X, h2w, h2y1, hZ1_t,
        hU2_ind B₂0 (notMem_vars_ez_of_notMem _ _ _ hB₂_y0) (notMem_vars_ez_of_notMem _ _ _ hB₂_y1)
          (notMem_vars_evalZeroVar w23SubB B₂) t,
        hU2_ind B₂1 (notMem_vars_pd_of_notMem _ _ _ hB₂_y0) (notMem_vars_pd_of_notMem _ _ _ hB₂_y1)
          (notMem_vars_pderiv_of_degreeOf_le_one (hB₂_deg w23SubB)) t]
      simp only [evalB1_div, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hd1]
    rw [hZ0_t] at hcr'
    have hinv0 : (a0L0 + a1L0 * t) * (-(t * b1L0) / (a0L0 + a1L0 * t)) = -(t * b1L0) := mul_div_cancel₀ _ hd0
    have hcr'' : eval (upperProf P a 1) B₁ *
          ((a0L0 + a1L0 * t) * eval (upperProf P (update a e_t t) 2) A₀ - t * b1L0 * eval (upperProf P (update a e_t t) 2) A₁) =
        eval (upperProf P (update a e_t t) 2) B₁ *
          ((a0L0 + a1L0 * t) * eval (upperProf P a 1) A₀ - t * b1L0 * eval (upperProf P a 1) A₁) := by
      linear_combination (a0L0 + a1L0 * t) * hcr' -
        eval (upperProf P a 1) B₁ * eval (upperProf P (update a e_t t) 2) A₁ * hinv0 +
        eval (upperProf P (update a e_t t) 2) B₁ * eval (upperProf P a 1) A₁ * hinv0
    have hfac : t * ((Polynomial.C (MvPolynomial.eval (upperProf P a 1) B₁) * (d0p * evalA0_div - Polynomial.C b1L0 * evalA1_p) -
        evalB1_div * (d0p * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₀) -
          Polynomial.X * Polynomial.C b1L0 * Polynomial.C (MvPolynomial.eval (upperProf P a 1) A₁))).eval t) = 0 := by
      simp only [d0p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (a0L1 + a1L1 * t) * hcr'' -
        eval (upperProf P a 1) B₁ * (a0L0 + a1L0 * t) * hA0r +
        eval (upperProf P a 1) B₁ * (t * b1L0) * hA1r +
        (eval (upperProf P a 1) A₀ * (a0L0 + a1L0 * t) - t * b1L0 * eval (upperProf P a 1) A₁) * hB1r
    exact (mul_eq_zero.mp hfac).resolve_left ht0
  -- Case 2.1 (`B₂1 = 0`, so `A₀11 = 0`): `t^2` coeff of `hPt_zero` at `e_s → 0` kills `A₀10`!
  by_cases hB21 : B₂1 = 0
  · have hA011 : A₀11 = 0 := hB21_iff.mp hB21
    apply hA010_ne
    let G1 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₁ * rename (lowerInitSub 1) A₀ *
        rename (lowerInitSub 1) A₁ * rename (lowerInitSub 0) (evalZeroVar (w3Sub 1) A₁) *
        clearedUpperEval P 1 B₁
    have hA1_y1_ne : evalZeroVar (w3Sub 1) A₁ ≠ 0 := fun h0 ↦ hA100_ne (by
      show evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁) = 0; rw [h0, map_zero])
    have hG1 : G1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero 0 hA₀_ne) (rename_lowerInitSub_ne_zero 0 hB₁_ne))
        (rename_lowerInitSub_ne_zero 1 hA₀_ne)) (rename_lowerInitSub_ne_zero 1 hA₁_ne))
        (rename_lowerInitSub_ne_zero 0 hA1_y1_ne)) (clearedUpperEval_ne_zero h 1 hB₁_deg hB₁_ne)
    refine eq_zero_of_eval_upperProf_zero h 2 A₀10 G1 hG1 fun a haG haA ↦ ?_
    simp only [G1, map_mul, eval_rename] at haG
    have haA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
    have haB1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
    have haA0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
    have haA1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
    have haA1_0_y1 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have haB1_U1 : eval (upperProf P a 1) B₁ ≠ 0 := by
      have hcl := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval 1 hB₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have ht2_rel (a' : InitialData 4 K) (h1 : eval (a' ∘ lowerInitSub 0) A₀ ≠ 0)
        (h2 : eval (a' ∘ lowerInitSub 0) B₁ ≠ 0) (h3 : eval (a' ∘ lowerInitSub 1) A₀ ≠ 0)
        (h4 : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → eval a' (lowerA4 (polyFn P) m) ≠ 0)
        (h5 : eval (upperProf P a' 1) B₁ ≠ 0) :
        eval (a' ∘ lowerInitSub 0) A₁ * eval (a' ∘ lowerInitSub 1) A₁ * eval (upperProf P a' 2) A₀10 -
          eval (a' ∘ lowerInitSub 0) B₁ *
            (eval (a' ∘ lowerInitSub 1) A₁ * eval (upperProf P a' 2) A₁10 -
              eval (a' ∘ lowerInitSub 1) B₁ * eval (upperProf P a' 2) A₁11) = 0 := by
      have hp := hPt_zero a' h1 h2 h3 h4
      dsimp only at hp
      rw [hA011, hB21, map_zero, map_zero] at hp
      have hc2 := congrArg (fun r' : Polynomial K ↦ r'.coeff 2) hp
      have hre : ∀ (b1u a00 a10 a01 a11 a010 b10 b11 a100 a110 a101 a111 b20 a0u a1u : K),
          (Polynomial.C b1u *
              ((Polynomial.C a00 + Polynomial.C a10 * Polynomial.X) *
                ((Polynomial.C a01 + Polynomial.C a11 * Polynomial.X) * Polynomial.C a010 + -Polynomial.X * Polynomial.C b11 * 0) -
                Polynomial.C b10 *
                  ((Polynomial.C a01 + Polynomial.C a11 * Polynomial.X) * Polynomial.C a100 +
                    Polynomial.X * (Polynomial.C a01 + Polynomial.C a11 * Polynomial.X) * Polynomial.C a110 +
                    -Polynomial.X * Polynomial.C b11 * Polynomial.C a101 +
                    Polynomial.X * (-Polynomial.X * Polynomial.C b11) * Polynomial.C a111)) -
            -Polynomial.C b11 * (Polynomial.C b20 + Polynomial.X * 0) *
              ((Polynomial.C a00 + Polynomial.C a10 * Polynomial.X) * Polynomial.C a0u -
                Polynomial.X * Polynomial.C b10 * Polynomial.C a1u)).coeff 2 =
            b1u * (a10 * a11 * a010 - b10 * (a11 * a110 - b11 * a111)) := by
        intros
        simp [Polynomial.coeff_X,
          Polynomial.coeff_mul,
          Finset.Nat.antidiagonal_succ]; left; ring
      rw [hre, Polynomial.coeff_zero] at hc2
      exact (mul_eq_zero.mp hc2).resolve_left h5
    let Gbad : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₁ * clearedUpperEval P 1 B₁ *
        (∏ m : Fin 5, lowerA4 (polyFn P) m)
    let badP : Polynomial K := aeval (fun w : InitialVertex 4 ↦ if w = e_s then Polynomial.X else Polynomial.C (a w)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e_s s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f w ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hw : w = e_s <;> simp [hw]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e_s)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; simp only [map_mul, map_prod, eval_rename] at hev
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero haA0_0 haB1_0)
        (by rw [eval_clearedUpperEval 1 hB₁_deg a (fun k _ ↦ haA k)]
            exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) haB1_U1))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
    have hlin := lin_coeffs_eq_zero_outside
      (eval (a ∘ lowerInitSub 0) (evalZeroVar (w3Sub 1) A₁) * eval (a ∘ lowerInitSub 1) A₁ * eval (upperProf P a 2) A₀10)
      (eval (a ∘ lowerInitSub 0) (pderiv (w3Sub 1) A₁) * eval (a ∘ lowerInitSub 1) A₁ * eval (upperProf P a 2) A₀10 -
        eval (a ∘ lowerInitSub 0) B₂ *
          (eval (a ∘ lowerInitSub 1) A₁ * eval (upperProf P a 2) A₁10 -
            eval (a ∘ lowerInitSub 1) B₁ * eval (upperProf P a 2) A₁11))
      badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; simp only [map_mul, map_prod, eval_rename] at hs
        have hsA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
        have hsB1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
        have hsB1_cl := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
        have hsA_all : ∀ m : Fin 5, eval (update a e_s s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m)
        have hsB1_U1 : eval (upperProf P (update a e_s s) 1) B₁ ≠ 0 := by
          rw [eval_clearedUpperEval 1 hB₁_deg _ (fun k _ ↦ hsA_all k)] at hsB1_cl; exact right_ne_zero_of_mul hsB1_cl
        have hsA0_1 : eval (update a e_s s ∘ lowerInitSub 1) A₀ ≠ 0 := by
          rwa [eval_update_rename_lower_indep 1 e_s (by decide) a s A₀]
        have hrel := ht2_rel (update a e_s s) hsA0_0 hsB1_0 hsA0_1 (fun m _ _ ↦ hsA_all m) hsB1_U1
        have hB1_L0s : eval (update (a ∘ lowerInitSub 0) (w3Sub 1) s) B₁ = s * eval (a ∘ lowerInitSub 0) B₂ := by
          rw [hB1_eq, map_mul, eval_X, update_self, eval_update_of_notMem hB₂_y1]
        rw [eval_update_rename_lower_indep 1 e_s (by decide) a s A₁,
          eval_update_rename_lower_indep 1 e_s (by decide) a s B₁,
          hU2_es_ind A₀10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0)) a s,
          hU2_es_ind A₁10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁_y0)) a s,
          hU2_es_ind A₁11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁_y0)) a s,
          comp_update_lowerInitSub_eq 0 e_s (w3Sub 1) he_s_L0 a s,
          eval_update_linear (hA₁_deg (w3Sub 1)), hB1_L0s] at hrel
        linear_combination hrel
    exact (mul_eq_zero.mp hlin.1).resolve_left (mul_ne_zero haA1_0_y1 haA1_1)
  -- Case 2.2 (`B₂1 ≠ 0`, so `A₀11 ≠ 0`): evaluate `hPt_zero` at `t_* = -B₂0(U₂) / B₂1(U₂)`,
  -- then scale `(e_s, w0v, e12)` by `λ → 0` (`λ = 1` gives `bad(1) ≠ 0`, `λ = 0` gives `t_*^2 A₁00(L₀) A₁00(L₁) A₀10(U₂) = 0`)!
  · have hA011_ne : A₀11 ≠ 0 := fun h0 ↦ hB21 (hB21_iff.mpr h0)
    apply hA010_ne
    let G2 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₁ * rename (lowerInitSub 1) A₀ *
        rename (lowerInitSub 0) A₁00 * rename (lowerInitSub 1) A₁00 *
        clearedUpperEval P 1 B₁ * clearedUpperEval P 2 B₂0 * clearedUpperEval P 2 B₂1
    have hG2 : G2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (rename_lowerInitSub_ne_zero 0 hA₀_ne) (rename_lowerInitSub_ne_zero 0 hB₁_ne))
        (rename_lowerInitSub_ne_zero 1 hA₀_ne)) (rename_lowerInitSub_ne_zero 0 hA100_ne))
        (rename_lowerInitSub_ne_zero 1 hA100_ne)) (clearedUpperEval_ne_zero h 1 hB₁_deg hB₁_ne))
        (clearedUpperEval_ne_zero h 2 hB₂0_deg hB20)) (clearedUpperEval_ne_zero h 2 hB₂1_deg hB21)
    refine eq_zero_of_eval_upperProf_zero h 2 A₀10 G2 hG2 fun a haG haA ↦ ?_
    simp only [G2, map_mul, eval_rename] at haG
    have haA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))
    have haB1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))))
    have haA0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
    have haA100_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
    have haA100_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
    have haB1_U1 : eval (upperProf P a 1) B₁ ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      rw [eval_clearedUpperEval 1 hB₁_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haB20_2 : eval (upperProf P a 2) B₂0 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
      rw [eval_clearedUpperEval 2 hB₂0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haB21_2 : eval (upperProf P a 2) B₂1 ≠ 0 := by
      have hcl := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval 2 hB₂1_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    let tStar : K := -eval (upperProf P a 2) B₂0 / eval (upperProf P a 2) B₂1
    have htStar_ne : tStar ≠ 0 := div_ne_zero (neg_ne_zero.mpr haB20_2) haB21_2
    let aLam (l : K) : InitialData 4 K :=
      fun w ↦ if w = e_s ∨ w = w0v ∨ w = e12 then l * a w else a w
    have haLam_1 : aLam 1 = a := by funext w; dsimp only [aLam]; split_ifs <;> simp
    have hU2_aLam (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy1 : w3Sub 1 ∉ Q.vars) (l : K) :
        eval (upperProf P (aLam l) 2) Q = eval (upperProf P a 2) Q := by
      have hstep : aLam l = update (update (update a e_s (l * a e_s)) w0v (l * a w0v)) e12 (l * a e12) := by
        funext w; dsimp only [aLam]
        by_cases h3 : w = e12
        · subst h3; simp
        · by_cases h2 : w = w0v
          · subst h2; simp [show w0v ≠ e12 by decide]
          · by_cases h1 : w = e_s
            · subst h1; simp [show e_s ≠ e12 by decide, show e_s ≠ w0v by decide]
            · simp [h1, h2, h3]
      rw [hstep]
      have hind_e12 (b : InitialData 4 K) (v : K) : eval (upperProf P (update b e12 v) 2) Q = eval (upperProf P b 2) Q := by
        refine eval_upperProf_update_indep hMA 2 e12 Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) b v
        · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 2) heq
          simp only [Fin.insertNth_apply_same, e12, edgeY5_val] at h1
          have hf : decide ((2 : Fin 5) ≠ 1 ∧ (2 : Fin 5) ≠ 2) = false := by simp
          rw [hf] at h1; exact Bool.noConfusion h1
        · have hm1 : m ≠ 1 := fun h1 ↦ hQy1 (by rw [← show upSlot 2 1 = w3Sub 1 by decide, ← h1]; exact hmem)
          simp [e12, edgeY5_val, hm1, hm]
      have hind_w0v (b : InitialData 4 K) (v : K) : eval (upperProf P (update b w0v v) 2) Q = eval (upperProf P b 2) Q := by
        refine eval_upperProf_update_indep hMA 2 w0v Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) b v
        · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 2) heq
          have hbit : w0v.1 2 = false := by decide
          simp only [Fin.insertNth_apply_same, hbit] at h1; exact Bool.noConfusion h1
        · have hm0 : m ≠ 0 := fun h0 ↦ hQy0 (by rw [← show upSlot 2 0 = w3Sub 0 by decide, ← h0]; exact hmem)
          have hm1 : m ≠ 1 := fun h1 ↦ hQy1 (by rw [← show upSlot 2 1 = w3Sub 1 by decide, ← h1]; exact hmem)
          rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hm0
          · exact absurd rfl hm1
          · exact absurd rfl hm
          · decide
          · decide
      rw [hind_e12, hind_w0v, hU2_es_ind Q hQy0 a (l * a e_s)]
    let evLam (R : MvPolynomial (InitialVertex 4) K) : Polynomial K :=
      aeval (fun w : InitialVertex 4 ↦ if w = e_s ∨ w = w0v ∨ w = e12 then Polynomial.X * Polynomial.C (a w) else Polynomial.C (a w)) R
    have hevLam_eval (R : MvPolynomial (InitialVertex 4) K) (l : K) : (evLam R).eval l = eval (aLam l) R := by
      dsimp only [evLam]
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
      | mul_X f w ih =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X, aLam]
        split_ifs <;> simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    let Gbad : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub 0) A₀ * rename (lowerInitSub 0) B₁ * rename (lowerInitSub 1) A₀ *
        clearedUpperEval P 1 B₁ * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hbad_ne : evLam Gbad ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval 1) h0
      rw [hevLam_eval, haLam_1, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; simp only [map_mul, map_prod, eval_rename] at hev
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero haA0_0 haB1_0) haA0_1)
        (by rw [eval_clearedUpperEval 1 hB₁_deg a (fun k _ ↦ haA k)]
            exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k) haB1_U1))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
    let pA0L0 := evLam (rename (lowerInitSub 0) A₀)
    let pA1L0 := evLam (rename (lowerInitSub 0) A₁)
    let pB1L0 := evLam (rename (lowerInitSub 0) B₁)
    let pA0L1 := evLam (rename (lowerInitSub 1) A₀)
    let pA1L1 := evLam (rename (lowerInitSub 1) A₁)
    let pB1L1 := evLam (rename (lowerInitSub 1) B₁)
    let d0_lam : Polynomial K := pA0L0 + pA1L0 * Polynomial.C tStar
    let d1_lam : Polynomial K := pA0L1 + pA1L1 * Polynomial.C tStar
    let evalA0_lam : Polynomial K :=
      d1_lam * Polynomial.C (eval (upperProf P a 2) A₀10) -
        Polynomial.C tStar * pB1L1 * Polynomial.C (eval (upperProf P a 2) A₀11)
    let evalA1_lam : Polynomial K :=
      d1_lam * Polynomial.C (eval (upperProf P a 2) A₁00) +
      Polynomial.C tStar * d1_lam * Polynomial.C (eval (upperProf P a 2) A₁10) -
      Polynomial.C tStar * pB1L1 * Polynomial.C (eval (upperProf P a 2) A₁01) -
      Polynomial.C (tStar ^ 2) * pB1L1 * Polynomial.C (eval (upperProf P a 2) A₁11)
    let P_lam : Polynomial K := d0_lam * evalA0_lam - pB1L0 * evalA1_lam
    have hPlam : P_lam = 0 := poly_eq_zero_of_eval_zero_outside P_lam (evLam Gbad) hbad_ne fun l hl ↦ by
      rw [hevLam_eval] at hl; dsimp only [Gbad] at hl; simp only [map_mul, map_prod, eval_rename] at hl
      have hlA0_0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hl)))
      have hlB1_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hl)))
      have hlA0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hl))
      have hlB1_cl := right_ne_zero_of_mul (left_ne_zero_of_mul hl)
      have hlA_all : ∀ m : Fin 5, eval (aLam l) (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hl)) m (Finset.mem_univ m)
      have hlB1_U1 : eval (upperProf P (aLam l) 1) B₁ ≠ 0 := by
        rw [eval_clearedUpperEval 1 hB₁_deg _ (fun k _ ↦ hlA_all k)] at hlB1_cl; exact right_ne_zero_of_mul hlB1_cl
      have hp := congrArg (fun r' : Polynomial K ↦ r'.eval tStar)
        (hPt_zero (aLam l) hlA0_0 hlB1_0 hlA0_1 (fun m _ _ ↦ hlA_all m))
      simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X] at hp
      rw [hU2_aLam B₂0 (notMem_vars_ez_of_notMem _ _ _ hB₂_y0) (notMem_vars_ez_of_notMem _ _ _ hB₂_y1) l,
        hU2_aLam B₂1 (notMem_vars_pd_of_notMem _ _ _ hB₂_y0) (notMem_vars_pd_of_notMem _ _ _ hB₂_y1) l,
        hU2_aLam A₀10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0)) (notMem_vars_evalZeroVar (w3Sub 1) _) l,
        hU2_aLam A₀11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1)))) l,
        hU2_aLam A₁00 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₁_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₁)) l,
        hU2_aLam A₁10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁_y0)) (notMem_vars_evalZeroVar (w3Sub 1) _) l,
        hU2_aLam A₁01 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1)))) l,
        hU2_aLam A₁11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₁_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1)))) l] at hp
      have hB2_zero : eval (upperProf P a 2) B₂0 + tStar * eval (upperProf P a 2) B₂1 = 0 := by
        dsimp only [tStar]; field_simp [haB21_2]; ring
      rw [hB2_zero, mul_zero, zero_mul, sub_zero] at hp
      have hinner := (mul_eq_zero.mp hp).resolve_left hlB1_U1
      simp only [P_lam, d0_lam, d1_lam, evalA0_lam, evalA1_lam, pA0L0, pA1L0, pB1L0, pA0L1, pA1L1, pB1L1,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hevLam_eval, eval_rename]
      linear_combination hinner
    have h0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPlam
    simp only [P_lam, d0_lam, d1_lam, evalA0_lam, evalA1_lam, pA0L0, pA1L0, pB1L0, pA0L1, pA1L1, pB1L1,
      Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hevLam_eval, eval_rename] at h0
    have hL0_y1 : (aLam 0 ∘ lowerInitSub 0) (w3Sub 1) = 0 := by
      change aLam 0 (lowerInitSub 0 (w3Sub 1)) = 0; rw [← he_s_L0]; simp [aLam]
    have hL0_w : (aLam 0 ∘ lowerInitSub 0) w23SubB = 0 := by
      change aLam 0 w0v = 0; simp [aLam]
    have hL1_y1 : (aLam 0 ∘ lowerInitSub 1) (w3Sub 1) = 0 := by
      change aLam 0 (lowerInitSub 1 (w3Sub 1)) = 0; rw [← he12_L1]; simp [aLam]
    have hL1_w : (aLam 0 ∘ lowerInitSub 1) w23SubB = 0 := by
      change aLam 0 (lowerInitSub 1 w23SubB) = 0; rw [← hw0v_L1]; simp [aLam]
    have hA0L0_0 : eval (aLam 0 ∘ lowerInitSub 0) A₀ = 0 := by
      rw [hA₀_sp, hA001_z]; simp only [map_add, map_mul, map_zero, eval_X, hL0_w, hL0_y1, zero_mul, mul_zero, add_zero]
    have hB1L0_0 : eval (aLam 0 ∘ lowerInitSub 0) B₁ = 0 := by
      rw [hB1_eq]; simp only [map_mul, eval_X, hL0_y1, zero_mul]
    have hA0L1_0 : eval (aLam 0 ∘ lowerInitSub 1) A₀ = 0 := by
      rw [hA₀_sp, hA001_z]; simp only [map_add, map_mul, map_zero, eval_X, hL1_w, hL1_y1, zero_mul, mul_zero, add_zero]
    have hB1L1_0 : eval (aLam 0 ∘ lowerInitSub 1) B₁ = 0 := by
      rw [hB1_eq]; simp only [map_mul, eval_X, hL1_y1, zero_mul]
    have hA1L0_0 : eval (aLam 0 ∘ lowerInitSub 0) A₁ = eval (a ∘ lowerInitSub 0) A₁00 := by
      conv_lhs => rw [decomp_w23_y1 A₁ hA₁_deg]
      simp only [map_add, map_mul, eval_X, hL0_w, hL0_y1, zero_mul, add_zero]
      refine eval_congr_vars fun u hu ↦ ?_
      dsimp only [Function.comp_apply, aLam]
      split_ifs with hhit
      · exfalso; rcases hhit with h1 | h2 | h3
        · exact notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₁)
            (lowerInitSub_injective 0 (h1.trans he_s_L0) ▸ hu)
        · exact notMem_vars_evalZeroVar w23SubB _ (lowerInitSub_injective 0 h2 ▸ hu)
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h3
          simp only [lowerInitSub] at hb
          have ht : e12.1 0 = true := by decide
          rw [ht] at hb; exact Bool.noConfusion hb
      · rfl
    have hA1L1_0 : eval (aLam 0 ∘ lowerInitSub 1) A₁ = eval (a ∘ lowerInitSub 1) A₁00 := by
      conv_lhs => rw [decomp_w23_y1 A₁ hA₁_deg]
      simp only [map_add, map_mul, eval_X, hL1_w, hL1_y1, zero_mul, add_zero]
      refine eval_congr_vars fun u hu ↦ ?_
      dsimp only [Function.comp_apply, aLam]
      split_ifs with hhit
      · exfalso; rcases hhit with h1 | h2 | h3
        · have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) h1
          simp only [lowerInitSub] at hb
          have ht : e_s.1 1 = true := by decide
          rw [ht] at hb; exact Bool.noConfusion hb
        · exact notMem_vars_evalZeroVar w23SubB _ (lowerInitSub_injective 1 (h2.trans hw0v_L1) ▸ hu)
        · exact notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₁)
            (lowerInitSub_injective 1 (h3.trans he12_L1) ▸ hu)
      · rfl
    rw [hA0L0_0, hB1L0_0, hA0L1_0, hB1L1_0, hA1L0_0, hA1L1_0] at h0
    have hfac : (tStar * tStar * eval (a ∘ lowerInitSub 0) A₁00 * eval (a ∘ lowerInitSub 1) A₁00) *
        eval (upperProf P a 2) A₀10 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero htStar_ne htStar_ne) haA100_0) haA100_1)

end LeafBetaH2ClassAconstBranchIIbPart1Internal

namespace LeafBetaH2ClassAconstBranchIIbPart1Internal

set_option maxHeartbeats 2400000 in
/-- Step 3.5b-1 (`branchIIb_y1_dvd_A0_wronskian_or_cornerA`): Unified for `(r_y = 3, y = y₂, w = w₁₃)`
and `(r_y = 4, y = y₃, w = w₁₂)`. Under `A₀00 = A₀10 = B₁_y1 = 0` and `A₁00 ≠ 0`, either
`pairWronskian B₂0 A₀01 y = 0` OR Corner A holds (`y ∣ B₂0`, `y ∤ A₀01`, `w ∣ evalZeroVar y A₀01`). -/
theorem branchIIb_y1_dvd_A0_wronskian_or_cornerA [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0)
    (hA000 : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hA010 : evalZeroVar (w3Sub 1) (pderiv w23SubB (evalZeroVar (w3Sub 0) (topASub P))) = 0)
    (hB1_y1 : evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)) = 0)
    (hA100_ne : evalZeroVar w23SubB (evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))) ≠ 0)
    (r_y : Fin 5) (hr_y : r_y = 3 ∨ r_y = 4) :
    let B₂0 := evalZeroVar w23SubB (pderiv (w3Sub 1) (pderiv (w3Sub 0) (topBSub P)))
    let A₀01 := evalZeroVar w23SubB (pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)))
    let y : NonTop4 := if r_y = 3 then w3Sub 2 else w3Sub 3
    let w : NonTop4 := if r_y = 3 then w13SubB else w12SubB
    pairWronskian B₂0 A₀01 y = 0 ∨
      (evalZeroVar y B₂0 = 0 ∧ evalZeroVar y A₀01 ≠ 0 ∧ evalZeroVar w (evalZeroVar y A₀01) = 0) := by
  intro B₂0 A₀01 y w
  have hMA := h.multiAffine
  set A₀ := evalZeroVar (w3Sub 0) (topASub P)
  set A₁ := pderiv (w3Sub 0) (topASub P)
  set B₁ := pderiv (w3Sub 0) (topBSub P)
  set B₂ := pderiv (w3Sub 1) B₁
  set A₀' := pderiv (w3Sub 1) A₀
  set A₁00 := evalZeroVar w23SubB (evalZeroVar (w3Sub 1) A₁)
  set A₁_y10 := evalZeroVar (w3Sub 1) A₁
  set A₁_y11 := pderiv (w3Sub 1) A₁
  obtain ⟨⟨hB20_ne, hA001_ne⟩, hE1, hE2⟩ := branchIIb_y1_dvd_A0_E1_E2 h hB0 hA000 hA010 hB1_y1 hA100_ne
  have hA_eq : topASub P = A₀ + X (w3Sub 0) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w3Sub 0)); linear_combination h1
  have hB_eq : topBSub P = X (w3Sub 0) * B₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0)); rwa [hB0, add_zero] at h1
  have hA₀_deg : ∀ v, A₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topASub_le_one hMA v)
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (degreeOf_topBSub_le_one hMA v)
  have hB₂_deg : ∀ v, B₂.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₁_deg v)
  have hA₀'_deg : ∀ v, A₀'.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₀_deg v)
  have hB₂0_deg : ∀ v, B₂0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₂_deg v)
  have hA₀01_deg : ∀ v, A₀01.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₀'_deg v)
  have hA₁00_deg : ∀ v, A₁00.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans ((degreeOf_evalZeroVar_le _ v _).trans (hA₁_deg v))
  have hB1_eq : B₁ = X (w3Sub 1) * B₂ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 1)); rwa [hB1_y1, add_zero] at h1
  have hA₀_eq : A₀ = X (w3Sub 1) * A₀' := by
    have h1 := decomp_w23_y1 A₀ hA₀_deg; rw [hA000, hA010, mul_zero, zero_add, zero_add] at h1
    have h2 := eq_X_mul_pderiv_add_evalZeroVar (hA₀'_deg w23SubB)
    linear_combination h1 - X (w3Sub 1) * h2
  have hA₁_y1_sp : A₁ = A₁_y10 + X (w3Sub 1) * A₁_y11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 1)); linear_combination h1
  have hA₀_y0 : w3Sub 0 ∉ A₀.vars := notMem_vars_evalZeroVar (w3Sub 0) (topASub P)
  have hA₁_y0 : w3Sub 0 ∉ A₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hB₁_y0 : w3Sub 0 ∉ B₁.vars := notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hB₂_y0 : w3Sub 0 ∉ B₂.vars := notMem_vars_pd_of_notMem _ _ _ hB₁_y0
  have hB₂_y1 : w3Sub 1 ∉ B₂.vars := notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 1))
  have hA₀'_y0 : w3Sub 0 ∉ A₀'.vars := notMem_vars_pd_of_notMem _ _ _ hA₀_y0
  have hA₀'_y1 : w3Sub 1 ∉ A₀'.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA₀_deg (w3Sub 1))
  have hB₂0_y0 : w3Sub 0 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ hB₂_y0
  have hB₂0_y1 : w3Sub 1 ∉ B₂0.vars := notMem_vars_ez_of_notMem _ _ _ hB₂_y1
  have hA₀01_y0 : w3Sub 0 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ hA₀'_y0
  have hA₀01_y1 : w3Sub 1 ∉ A₀01.vars := notMem_vars_ez_of_notMem _ _ _ hA₀'_y1
  have hA₁00_y0 : w3Sub 0 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₁_y0)
  have hA₁00_y1 : w3Sub 1 ∉ A₁00.vars := notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar (w3Sub 1) A₁)
  have hA₁_y10_y0 : w3Sub 0 ∉ A₁_y10.vars := notMem_vars_ez_of_notMem _ _ _ hA₁_y0
  have hA₁_y10_y1 : w3Sub 1 ∉ A₁_y10.vars := notMem_vars_evalZeroVar (w3Sub 1) A₁
  have hA₁_y11_y0 : w3Sub 0 ∉ A₁_y11.vars := notMem_vars_pd_of_notMem _ _ _ hA₁_y0
  have hA₁_y11_y1 : w3Sub 1 ∉ A₁_y11.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 1))
  have hB₂_ne : B₂ ≠ 0 := fun h0 ↦ hB20_ne (by show evalZeroVar w23SubB B₂ = 0; rw [h0, map_zero])
  have hA₀'_ne : A₀' ≠ 0 := fun h0 ↦ hA001_ne (by show evalZeroVar w23SubB A₀' = 0; rw [h0, map_zero])
  have hA₁_y10_ne : A₁_y10 ≠ 0 := fun h0 ↦ hA100_ne (by show evalZeroVar w23SubB A₁_y10 = 0; rw [h0, map_zero])
  have hA_L_ne (m : Fin 5) : lowerA4 (polyFn P) m ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA]; exact rename_lowerInitSub_ne_zero m (topASub_ne_zero_of_allDeg h)
  -- Split `B₂0 = b0 + y * b1`, `A₀01 = a0 + y * a1`:
  set b0 := evalZeroVar y B₂0; set b1 := pderiv y B₂0
  set a0 := evalZeroVar y A₀01; set a1 := pderiv y A₀01
  have hb0_deg : ∀ v, b0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hB₂0_deg v)
  have hb1_deg : ∀ v, b1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hB₂0_deg v)
  have ha0_deg : ∀ v, a0.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hA₀01_deg v)
  have ha1_deg : ∀ v, a1.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hA₀01_deg v)
  have hB20_sp : B₂0 = b0 + X y * b1 := by have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₂0_deg y); linear_combination h1
  have hA001_sp : A₀01 = a0 + X y * a1 := by have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₀01_deg y); linear_combination h1
  -- Case 0: both `b0 = 0` and `a0 = 0` → `y` divides both → `pairWronskian = 0`!
  by_cases hboth0 : b0 = 0 ∧ a0 = 0
  · left
    have hB : B₂0 = X y * b1 := by rw [hB20_sp, hboth0.1, zero_add]
    have hA : A₀01 = X y * a1 := by rw [hA001_sp, hboth0.2, zero_add]
    rw [pairWronskian, hB, hA, Derivation.leibniz, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y)),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))]
    simp; ring
  -- Geometric vertices `e0 = edgeY5 0 r_y` and `e1 = edgeY5 1 r_y`:
  have hr0 : (0 : Fin 5) ≠ r_y := by rcases hr_y with rfl | rfl <;> decide
  have hr1 : (1 : Fin 5) ≠ r_y := by rcases hr_y with rfl | rfl <;> decide
  have hr_234 : r_y = 2 ∨ r_y = 3 ∨ r_y = 4 := by rcases hr_y with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)
  let e0 : InitialVertex 4 := if r_y = 3 then edgeY5 0 3 (by decide) else edgeY5 0 4 (by decide)
  let e1 : InitialVertex 4 := if r_y = 3 then edgeY5 1 3 (by decide) else edgeY5 1 4 (by decide)
  have he0_L0 : e0 = lowerInitSub 0 y := by rcases hr_y with rfl | rfl <;> (dsimp only [e0, y]; decide)
  have he0_Lr : e0 = lowerInitSub r_y (w3Sub 0) := by rcases hr_y with rfl | rfl <;> (dsimp only [e0]; decide)
  have he1_L1 : e1 = lowerInitSub 1 y := by rcases hr_y with rfl | rfl <;> (dsimp only [e1, y]; decide)
  have he1_Lr : e1 = lowerInitSub r_y (w3Sub 1) := by rcases hr_y with rfl | rfl <;> (dsimp only [e1]; decide)
  have he0_bit1 : e0.1 1 = true := by rcases hr_y with rfl | rfl <;> (dsimp only [e0]; decide)
  have he1_bit0 : e1.1 0 = true := by rcases hr_y with rfl | rfl <;> (dsimp only [e1]; decide)
  have hup0_ry : upSlot 0 r_y = y := by rcases hr_y with rfl | rfl <;> (dsimp only [y]; decide)
  have hup1_ry : upSlot 1 r_y = y := by rcases hr_y with rfl | rfl <;> (dsimp only [y]; decide)
  have hw_U1_e0 : ∃ hw : Cube.weight (Fin.insertNth 1 true w.1) < 4,
      (⟨Fin.insertNth 1 true w.1, hw⟩ : InitialVertex 4) = e0 := by
    rcases hr_y with rfl | rfl
    · exact ⟨by dsimp only [w]; decide, by dsimp only [e0, w]; decide⟩
    · exact ⟨by dsimp only [w]; decide, by dsimp only [e0, w]; decide⟩
  have hw_U0_e1 : ∃ hw : Cube.weight (Fin.insertNth 0 true w.1) < 4,
      (⟨Fin.insertNth 0 true w.1, hw⟩ : InitialVertex 4) = e1 := by
    rcases hr_y with rfl | rfl
    · exact ⟨by dsimp only [w]; decide, by dsimp only [e1, w]; decide⟩
    · exact ⟨by dsimp only [w]; decide, by dsimp only [e1, w]; decide⟩
  have hwy_ne : w ≠ y := by rcases hr_y with rfl | rfl <;> (dsimp only [w, y]; decide)
  -- Independence lemmas for `e1`:
  have hU1_e1_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (hQy : y ∉ Q.vars) (a : InitialData 4 K) (t : K) :
      eval (upperProf P (update a e1 t) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e1 Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
      have hbit : e1.1 1 = false := by rcases hr_y with rfl | rfl <;> (dsimp only [e1]; decide)
      simp only [Fin.insertNth_apply_same, hbit] at h1; exact Bool.noConfusion h1
    · have hmry : m ≠ r_y := fun h' ↦ hQy (by rw [← hup1_ry, ← h']; exact hmem)
      rcases hr_y with rfl | rfl <;> (simp only [e1, ↓reduceIte, show (4 : Fin 5) ≠ 3 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hm, hmry⟩)
  have hUr_e1_ind (Q : MvPolynomial NonTop4 K) (hQy1 : w3Sub 1 ∉ Q.vars) (a : InitialData 4 K) (t : K) :
      eval (upperProf P (update a e1 t) r_y) Q = eval (upperProf P a r_y) Q := by
    refine eval_upperProf_update_indep hMA r_y e1 Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a t
    · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 r_y) heq
      have hbit : e1.1 r_y = false := by rcases hr_y with rfl | rfl <;> (dsimp only [e1]; decide)
      simp only [Fin.insertNth_apply_same, hbit] at h1; exact Bool.noConfusion h1
    · have hm1 : m ≠ 1 := fun h' ↦ hQy1 (by rw [← upSlot_one_eq_w3Sub_1 r_y hr_234, ← h']; exact hmem)
      rcases hr_y with rfl | rfl <;> (simp only [e1, ↓reduceIte, show (4 : Fin 5) ≠ 3 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hm1, hm⟩)
  -- Independence lemmas for `e0`:
  have hU0_e0_ind (Q : MvPolynomial NonTop4 K) (hQy : y ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e0 s) 0) Q = eval (upperProf P a 0) Q := by
    refine eval_upperProf_update_indep hMA 0 e0 Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
      have hbit : e0.1 0 = false := by rcases hr_y with rfl | rfl <;> (dsimp only [e0]; decide)
      simp only [Fin.insertNth_apply_same, hbit] at h1; exact Bool.noConfusion h1
    · have hmry : m ≠ r_y := fun h' ↦ hQy (by rw [← hup0_ry, ← h']; exact hmem)
      rcases hr_y with rfl | rfl <;> (simp only [e0, ↓reduceIte, show (4 : Fin 5) ≠ 3 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hm, hmry⟩)
  have hU1_e0_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy : y ∉ Q.vars) (hQw : w ∉ Q.vars)
      (a : InitialData 4 K) (s : K) : eval (upperProf P (update a e0 s) 1) Q = eval (upperProf P a 1) Q := by
    refine eval_upperProf_update_indep hMA 1 e0 Q (fun u hu hw heq ↦ ?_) (fun m _ hmem ↦ ?_) a s
    · obtain ⟨hww, hew⟩ := hw_U1_e0
      have huw : u = w := Subtype.ext (insertNth_bool_injective 1 true (congrArg Subtype.val (heq.trans hew.symm)))
      exact hQw (huw ▸ hu)
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by rw [← show upSlot 1 0 = w3Sub 0 by decide, ← h']; exact hmem)
      have hmry : m ≠ r_y := fun h' ↦ hQy (by rw [← hup1_ry, ← h']; exact hmem)
      rcases hr_y with rfl | rfl <;> (simp only [e0, ↓reduceIte, show (4 : Fin 5) ≠ 3 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hm0, hmry⟩)
  have hUr_e0_ind (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (a : InitialData 4 K) (s : K) :
      eval (upperProf P (update a e0 s) r_y) Q = eval (upperProf P a r_y) Q := by
    refine eval_upperProf_update_indep hMA r_y e0 Q (fun u _ hw heq ↦ ?_) (fun m hm hmem ↦ ?_) a s
    · have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 r_y) heq
      have hbit : e0.1 r_y = false := by rcases hr_y with rfl | rfl <;> (dsimp only [e0]; decide)
      simp only [Fin.insertNth_apply_same, hbit] at h1; exact Bool.noConfusion h1
    · have hm0 : m ≠ 0 := fun h' ↦ hQy0 (by rw [← upSlot_zero_eq_w3Sub_0 r_y hr0.symm, ← h']; exact hmem)
      rcases hr_y with rfl | rfl <;> (simp only [e0, ↓reduceIte, show (4 : Fin 5) ≠ 3 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hm0, hm⟩)
  -- Core quadratic extraction in `t = e1` from `(E2)` for `r = r_y`:
  -- Let `E(b, a; B, A) := b * (B * A₀01(L₀) * A₀01(U_r) + B₂0(L₀) * A * A₁00(U_r)) - B * A₀01(L₀) * B₂0(U_r) * a`.
  -- Produces `(0): E(b0, a0; b0_L1, a0_L1) = 0`,
  --          `(1'): A₁_y10(L_r) * E(b0, a0; b1_L1, a1_L1) = B₂(L_r) * E(b1, a1; b0_L1, a0_L1)`,
  --          `(2'): (A₀'(L_r) + a e0 * A₁_y11(L_r)) * E(b0, a0; b1_L1, a1_L1) = a e0 * B₂(L_r) * E(b1, a1; b1_L1, a1_L1)`.
  have he1_quad : ∀ (a : InitialData 4 K),
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      a e0 ≠ 0 → eval (a ∘ lowerInitSub r_y) A₁_y10 ≠ 0 →
      let al0 := eval (a ∘ lowerInitSub 0) A₀01; let bl0 := eval (a ∘ lowerInitSub 0) B₂0
      let A0r := eval (upperProf P a r_y) A₀01; let A1r := eval (upperProf P a r_y) A₁00
      let B2r := eval (upperProf P a r_y) B₂0
      let b0u := eval (upperProf P a 1) b0; let b1u := eval (upperProf P a 1) b1
      let a0u := eval (upperProf P a 1) a0; let a1u := eval (upperProf P a 1) a1
      let b0L := eval (a ∘ lowerInitSub 1) b0; let b1L := eval (a ∘ lowerInitSub 1) b1
      let a0L := eval (a ∘ lowerInitSub 1) a0; let a1L := eval (a ∘ lowerInitSub 1) a1
      let E := fun b a' B A ↦ b * (B * al0 * A0r + bl0 * A * A1r) - B * al0 * B2r * a'
      E b0u a0u b0L a0L = 0 ∧
      eval (a ∘ lowerInitSub r_y) A₁_y10 * E b0u a0u b1L a1L = eval (a ∘ lowerInitSub r_y) B₂ * E b1u a1u b0L a0L ∧
      (eval (a ∘ lowerInitSub r_y) A₀' + a e0 * eval (a ∘ lowerInitSub r_y) A₁_y11) * E b0u a0u b1L a1L =
        a e0 * eval (a ∘ lowerInitSub r_y) B₂ * E b1u a1u b1L a1L := by
    intro a haA hae0 haA10_r al0 bl0 A0r A1r B2r b0u b1u a0u a1u b0L b1L a0L a1L E
    let D0 := a e0 * eval (a ∘ lowerInitSub r_y) A₁_y10
    let D1 := eval (a ∘ lowerInitSub r_y) A₀' + a e0 * eval (a ∘ lowerInitSub r_y) A₁_y11
    let N3 := a e0 * eval (a ∘ lowerInitSub r_y) B₂
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e1 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (t : K) : badP.eval t = eval (update a e1 t) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e1 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e1)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    have hq := quad_coeffs_eq_zero_outside
      (D0 * E b0u a0u b0L a0L)
      (D0 * E b0u a0u b1L a1L + D1 * E b0u a0u b0L a0L - N3 * E b1u a1u b0L a0L)
      (D1 * E b0u a0u b1L a1L - N3 * E b1u a1u b1L a1L)
      badP hbadP_ne fun t ht ↦ by
        rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; rw [map_prod] at ht
        have htA : ∀ m : Fin 5, eval (update a e1 t) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp ht) m (Finset.mem_univ m)
        have hrel := hE2 r_y hr_234 (update a e1 t) htA
        rw [eval_update_rename_lower_indep 0 e1 he1_bit0 a t A₀01,
          eval_update_rename_lower_indep 0 e1 he1_bit0 a t B₂0,
          hUr_e1_ind A₀01 hA₀01_y1 a t, hUr_e1_ind A₁00 hA₁00_y1 a t, hUr_e1_ind B₂0 hB₂0_y1 a t,
          comp_update_lowerInitSub_eq 1 e1 y he1_L1 a t,
          eval_update_linear (hB₂0_deg y), eval_update_linear (hA₀01_deg y)] at hrel
        have hLr_y0 : (update a e1 t ∘ lowerInitSub r_y) (w3Sub 0) = a e0 := by
          change update a e1 t (lowerInitSub r_y (w3Sub 0)) = a e0
          rw [← he0_Lr]; exact Function.update_of_ne (show e0 ≠ e1 by rcases hr_y with rfl | rfl <;> (dsimp only [e0, e1]; decide)) t a
        have hden_ne : D0 + D1 * t ≠ 0 := by
          have hrA := htA r_y
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq r_y e1 (w3Sub 1) he1_Lr a t,
            hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
          simp only [map_add, map_mul, eval_X, update_self,
            Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
            eval_update_of_notMem hA₀'_y1, eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1] at hrA
          have h0 : (a ∘ lowerInitSub r_y) (w3Sub 0) = a e0 := by change a (lowerInitSub r_y (w3Sub 0)) = _; rw [← he0_Lr]
          rw [h0] at hrA; intro h0_den; exact hrA (by dsimp only [D0, D1] at h0_den; linear_combination h0_den)
        have hZrt : lowerZ P id (update a e1 t) r_y = -(t * N3) / (D0 + D1 * t) := by
          rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq r_y e1 (w3Sub 1) he1_Lr a t,
            hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
          simp only [map_add, map_mul, eval_X, update_self,
            Function.update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
            eval_update_of_notMem hB₂_y1, eval_update_of_notMem hA₀'_y1,
            eval_update_of_notMem hA₁_y10_y1, eval_update_of_notMem hA₁_y11_y1]
          have h0 : (a ∘ lowerInitSub r_y) (w3Sub 0) = a e0 := by change a (lowerInitSub r_y (w3Sub 0)) = _; rw [← he0_Lr]
          rw [h0]; dsimp only [D0, D1, N3]; ring
        have hZmul : (D0 + D1 * t) * lowerZ P id (update a e1 t) r_y = -(t * N3) := by
          rw [hZrt]; exact mul_div_cancel₀ _ hden_ne
        have hU1y : upperProf P (update a e1 t) 1 y = lowerZ P id (update a e1 t) r_y := by
          rw [← hup1_ry, upperProf_upSlot P _ hr1.symm]
        have hBU1 : eval (upperProf P (update a e1 t) 1) B₂0 = b0u + lowerZ P id (update a e1 t) r_y * b1u := by
          rw [hB20_sp, map_add, map_mul, eval_X, hU1y,
            hU1_e1_ind b0 (notMem_vars_ez_of_notMem _ _ _ hB₂0_y1) (notMem_vars_evalZeroVar y B₂0) a t,
            hU1_e1_ind b1 (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1) (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y)) a t]
        have hAU1 : eval (upperProf P (update a e1 t) 1) A₀01 = a0u + lowerZ P id (update a e1 t) r_y * a1u := by
          rw [hA001_sp, map_add, map_mul, eval_X, hU1y,
            hU1_e1_ind a0 (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1) (notMem_vars_evalZeroVar y A₀01) a t,
            hU1_e1_ind a1 (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1) (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y)) a t]
        rw [hBU1, hAU1] at hrel
        dsimp only [E, al0, bl0, A0r, A1r, B2r, b0u, b1u, a0u, a1u, b0L, b1L, a0L, a1L] at hrel ⊢
        linear_combination (D0 + D1 * t) * hrel -
          (eval (upperProf P a 1) b1 * ((eval (a ∘ lowerInitSub 1) b0 + t * eval (a ∘ lowerInitSub 1) b1) * eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a r_y) A₀01 +
            eval (a ∘ lowerInitSub 0) B₂0 * (eval (a ∘ lowerInitSub 1) a0 + t * eval (a ∘ lowerInitSub 1) a1) * eval (upperProf P a r_y) A₁00) -
            (eval (a ∘ lowerInitSub 1) b0 + t * eval (a ∘ lowerInitSub 1) b1) * eval (a ∘ lowerInitSub 0) A₀01 * eval (upperProf P a r_y) B₂0 * eval (upperProf P a 1) a1) * hZmul
    have h0 : E b0u a0u b0L a0L = 0 := (mul_eq_zero.mp hq.1).resolve_left (mul_ne_zero hae0 haA10_r)
    have h1 := hq.2.1; rw [h0, mul_zero, add_zero] at h1
    have h1' : eval (a ∘ lowerInitSub r_y) A₁_y10 * E b0u a0u b1L a1L = eval (a ∘ lowerInitSub r_y) B₂ * E b1u a1u b0L a0L := by
      have hfac : a e0 * (eval (a ∘ lowerInitSub r_y) A₁_y10 * E b0u a0u b1L a1L -
          eval (a ∘ lowerInitSub r_y) B₂ * E b1u a1u b0L a0L) = 0 := by
        dsimp only [D0, N3] at h1; linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hae0)
    exact ⟨h0, h1', sub_eq_zero.mp hq.2.2⟩
  -- Case 1: `a0 = 0` (so `b0 ≠ 0`): killed in 5 lines by `he1_quad.1`!
  by_cases ha0 : a0 = 0
  · exfalso
    have hb0 : b0 ≠ 0 := fun h0 ↦ hboth0 ⟨h0, ha0⟩
    let G0 : MvPolynomial (InitialVertex 4) K :=
      (X e0 : MvPolynomial (InitialVertex 4) K) * rename (lowerInitSub r_y) A₁_y10 *
        rename (lowerInitSub 0) A₀01 * rename (lowerInitSub 1) b0 *
        clearedUpperEval P 1 b0 * clearedUpperEval P r_y A₀01 * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG0 : G0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (MvPolynomial.X_ne_zero e0) (rename_lowerInitSub_ne_zero r_y hA₁_y10_ne))
        (rename_lowerInitSub_ne_zero 0 hA001_ne)) (rename_lowerInitSub_ne_zero 1 hb0))
        (clearedUpperEval_ne_zero h 1 hb0_deg hb0)) (clearedUpperEval_ne_zero h r_y hA₀01_deg hA001_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ : ∃ a : InitialData 4 K, eval a G0 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hG0 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
        one_ne_zero fun a _ ↦ hall a)
    simp only [G0, map_mul, map_prod, eval_X, eval_rename] at ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have hae0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
    have haA10_r := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
    have haA001_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
    have hab0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have hab0_U1 : eval (upperProf P a 1) b0 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      rw [eval_clearedUpperEval 1 hb0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haA001_Ur : eval (upperProf P a r_y) A₀01 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval r_y hA₀01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have h0 := (he1_quad a haA hae0 haA10_r).1
    dsimp only at h0; rw [ha0, map_zero, map_zero, mul_zero, zero_mul, add_zero, mul_zero, sub_zero] at h0
    exact mul_ne_zero hab0_U1 (mul_ne_zero (mul_ne_zero hab0_1 haA001_0) haA001_Ur) h0
  -- Case 2: `b0 = 0` (so `a0 ≠ 0`): either `w ∣ a0` (Corner A!) or `e0 → 0` in `he1_quad.2.1` kills it!
  by_cases hb0 : b0 = 0
  · by_cases hwa0 : evalZeroVar w a0 = 0
    · exact Or.inr ⟨hb0, ha0, hwa0⟩
    · exfalso
      have hb1_ne : b1 ≠ 0 := fun h0 ↦ hB20_ne (by change B₂0 = 0; rw [hB20_sp, hb0, h0]; simp)
      have ha0w_deg : ∀ v, (evalZeroVar w a0).degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (ha0_deg v)
      let G0 : MvPolynomial (InitialVertex 4) K :=
        (X e0 : MvPolynomial (InitialVertex 4) K) * rename (lowerInitSub r_y) A₁_y10 *
          rename (lowerInitSub 1) b1 * rename (lowerInitSub 0) a0 *
          clearedUpperEval P r_y B₂0 * clearedUpperEval P 1 (evalZeroVar w a0) *
          (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hG0 : G0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero e0) (rename_lowerInitSub_ne_zero r_y hA₁_y10_ne))
          (rename_lowerInitSub_ne_zero 1 hb1_ne)) (rename_lowerInitSub_ne_zero 0 ha0))
          (clearedUpperEval_ne_zero h r_y hB₂0_deg hB20_ne)) (clearedUpperEval_ne_zero h 1 ha0w_deg hwa0))
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      obtain ⟨a, ha⟩ : ∃ a : InitialData 4 K, eval a G0 ≠ 0 := by
        by_contra hall; push Not at hall
        exact hG0 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
          one_ne_zero fun a _ ↦ hall a)
      simp only [G0, map_mul, map_prod, eval_X, eval_rename] at ha
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have hae0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      have haA10_r := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      have hab1_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haB20_r : eval (upperProf P a r_y) B₂0 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        rw [eval_clearedUpperEval r_y hB₂0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have haa0w_1 : eval (upperProf P a 1) (evalZeroVar w a0) ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 1 ha0w_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      let Gbad : MvPolynomial (InitialVertex 4) K := (X e0 : MvPolynomial (InitialVertex 4) K) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e0 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a e0 s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e0 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e0)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
        exact mul_ne_zero hae0 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
      -- Evaluate `he1_quad.2.1` at `update a e0 s` (as a degree-2 polynomial in `s`, evaluate at `s = 0`!):
      have hU1_a0s (s : K) : eval (upperProf P (update a e0 s) 1) a0 =
          eval (upperProf P a 1) (evalZeroVar w a0) + s * eval (upperProf P a 1) (pderiv w a0) := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (ha0_deg w)]
        obtain ⟨hww, hew⟩ := hw_U1_e0
        rw [map_add, map_mul, eval_X, upperProf_of_lt P _ 1 w hww, hew, update_self,
          hU1_e0_ind (evalZeroVar w a0) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) (notMem_vars_evalZeroVar w a0) a s,
          hU1_e0_ind (pderiv w a0) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w)) a s]
        ring
      have hU1_b1s (s : K) : eval (upperProf P (update a e0 s) 1) b1 =
          eval (upperProf P a 1) (evalZeroVar w b1) + s * eval (upperProf P a 1) (pderiv w b1) := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hb1_deg w)]
        obtain ⟨hww, hew⟩ := hw_U1_e0
        rw [map_add, map_mul, eval_X, upperProf_of_lt P _ 1 w hww, hew, update_self,
          hU1_e0_ind (evalZeroVar w b1) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) (notMem_vars_evalZeroVar w b1) a s,
          hU1_e0_ind (pderiv w b1) (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w)) a s]
        ring
      let cA := eval (a ∘ lowerInitSub r_y) A₁_y10 * eval (a ∘ lowerInitSub 1) b1 * eval (upperProf P a r_y) B₂0
      let cB := eval (a ∘ lowerInitSub r_y) B₂ * eval (a ∘ lowerInitSub 0) b1 * eval (a ∘ lowerInitSub 1) a0 * eval (upperProf P a r_y) A₁00
      let P_s : Polynomial K :=
        -Polynomial.C cA * (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) a0) + Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) a1) * Polynomial.X) *
            (Polynomial.C (MvPolynomial.eval (upperProf P a 1) (evalZeroVar w a0)) + Polynomial.C (MvPolynomial.eval (upperProf P a 1) (pderiv w a0)) * Polynomial.X) -
          Polynomial.X * Polynomial.C cB *
            (Polynomial.C (MvPolynomial.eval (upperProf P a 1) (evalZeroVar w b1)) + Polynomial.C (MvPolynomial.eval (upperProf P a 1) (pderiv w b1)) * Polynomial.X)
      have hPs : P_s = 0 := poly_eq_zero_of_eval_zero_outside P_s badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_mul, map_prod, eval_X, update_self] at hs
        have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
        have hsA : ∀ m : Fin 5, eval (update a e0 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m)
        have hsA10_r : eval (update a e0 s ∘ lowerInitSub r_y) A₁_y10 ≠ 0 := by
          rwa [eval_update_lower_indep_of_notMem r_y e0 (w3Sub 0) he0_Lr A₁_y10 hA₁_y10_y0 a s]
        have h1 := (he1_quad (update a e0 s) hsA (by simp [hs0]) hsA10_r).2.1
        dsimp only at h1
        simp only [hb0, map_zero, zero_mul, zero_add, zero_sub, sub_zero,
          eval_update_lower_indep_of_notMem r_y e0 (w3Sub 0) he0_Lr A₁_y10 hA₁_y10_y0 a s,
          eval_update_lower_indep_of_notMem r_y e0 (w3Sub 0) he0_Lr B₂ hB₂_y0 a s,
          eval_update_rename_lower_indep 1 e0 he0_bit1 a s b1,
          eval_update_rename_lower_indep 1 e0 he0_bit1 a s a0,
          hUr_e0_ind B₂0 hB₂0_y0 a s, hUr_e0_ind A₁00 hA₁00_y0 a s,
          comp_update_lowerInitSub_eq 0 e0 y he0_L0 a s,
          eval_update_linear (hA₀01_deg y), eval_update_linear (hB₂0_deg y),
          show evalZeroVar y B₂0 = 0 from hb0, map_zero, zero_add,
          hU1_a0s s, hU1_b1s s] at h1
        simp only [P_s, cA, cB, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination h1
      have h0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPs
      simp only [P_s, cA, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at h0
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero haA10_r hab1_1) haB20_r) haa0_0) haa0w_1) (by linear_combination h0)
  -- Case 3: BOTH `b0 ≠ 0` AND `a0 ≠ 0`! Prove `pairWronskian B₂0 A₀01 y = 0`!
  left
  -- Subcase 3a: `w ∤ b0` → `e0 → 0` in `he1_quad.2.2` kills `pairWronskian B₂0 A₀01 y` on `L₁` in 10 lines!
  by_cases hwb0 : evalZeroVar w b0 ≠ 0
  · have hW_ren : rename (lowerInitSub 1) (pairWronskian B₂0 A₀01 y) = 0 := by
      have hb0w_deg : ∀ v, (evalZeroVar w b0).degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb0_deg v)
      let G0 : MvPolynomial (InitialVertex 4) K :=
        (X e0 : MvPolynomial (InitialVertex 4) K) * rename (lowerInitSub r_y) A₁_y10 *
          rename (lowerInitSub r_y) A₀' * rename (lowerInitSub 0) b0 * rename (lowerInitSub 1) b0 *
          clearedUpperEval P r_y A₁00 * clearedUpperEval P 1 (evalZeroVar w b0) *
          (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hG0 : G0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (MvPolynomial.X_ne_zero e0) (rename_lowerInitSub_ne_zero r_y hA₁_y10_ne))
          (rename_lowerInitSub_ne_zero r_y hA₀'_ne)) (rename_lowerInitSub_ne_zero 0 hb0))
          (rename_lowerInitSub_ne_zero 1 hb0)) (clearedUpperEval_ne_zero h r_y hA₁00_deg hA100_ne))
          (clearedUpperEval_ne_zero h 1 hb0w_deg hwb0)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G0) hG0 fun a ha ↦ ?_
      simp only [G0, map_mul, map_prod, eval_X, eval_rename] at ha
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have hae0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haA10_r := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
      have haA0p_r := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      have hab0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have hab0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haA100_r : eval (upperProf P a r_y) A₁00 ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
        rw [eval_clearedUpperEval r_y hA₁00_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have hab0w_1 : eval (upperProf P a 1) (evalZeroVar w b0) ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 1 hb0w_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      -- From `he1_quad.1` and `he1_quad.2.2`: eliminate `B₂0(U_r)` to get
      -- `(A₀'(L_r) + s * A₁_y11(L_r)) * (A₁00(U_r) * b0(U₁) * B₂0(L₀) * W_y(L₁)) = -s * B₂(L_r) * b0(L₁) * E(b1, a1; b1_L1, a1_L1)`!
      let Gbad : MvPolynomial (InitialVertex 4) K := (X e0 : MvPolynomial (InitialVertex 4) K) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e0 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update a e0 s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e0 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e0)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
        exact mul_ne_zero hae0 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
      have hU1_lin (Q : MvPolynomial NonTop4 K) (hQd : ∀ v, Q.degreeOf v ≤ 1) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy : y ∉ Q.vars) (s : K) :
          eval (upperProf P (update a e0 s) 1) Q =
            eval (upperProf P a 1) (evalZeroVar w Q) + s * eval (upperProf P a 1) (pderiv w Q) := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (hQd w)]
        obtain ⟨hww, hew⟩ := hw_U1_e0
        rw [map_add, map_mul, eval_X, upperProf_of_lt P _ 1 w hww, hew, update_self,
          hU1_e0_ind (evalZeroVar w Q) (notMem_vars_ez_of_notMem _ _ _ hQy0) (notMem_vars_ez_of_notMem _ _ _ hQy) (notMem_vars_evalZeroVar w Q) a s,
          hU1_e0_ind (pderiv w Q) (notMem_vars_pd_of_notMem _ _ _ hQy0) (notMem_vars_pd_of_notMem _ _ _ hQy) (notMem_vars_pderiv_of_degreeOf_le_one (hQd w)) a s]
        ring
      let pU1 (Q : MvPolynomial NonTop4 K) : Polynomial K :=
        Polynomial.C (eval (upperProf P a 1) (evalZeroVar w Q)) + Polynomial.C (eval (upperProf P a 1) (pderiv w Q)) * Polynomial.X
      let pBL0 : Polynomial K := Polynomial.C (eval (a ∘ lowerInitSub 0) b0) + Polynomial.C (eval (a ∘ lowerInitSub 0) b1) * Polynomial.X
      let pAL0 : Polynomial K := Polynomial.C (eval (a ∘ lowerInitSub 0) a0) + Polynomial.C (eval (a ∘ lowerInitSub 0) a1) * Polynomial.X
      let W1 := eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 1) a0 - eval (a ∘ lowerInitSub 1) b0 * eval (a ∘ lowerInitSub 1) a1
      let E11p : Polynomial K :=
        pU1 b1 * (Polynomial.C (eval (a ∘ lowerInitSub 1) b1) * pAL0 * Polynomial.C (eval (upperProf P a r_y) A₀01) +
            pBL0 * Polynomial.C (eval (a ∘ lowerInitSub 1) a1) * Polynomial.C (eval (upperProf P a r_y) A₁00)) -
          Polynomial.C (eval (a ∘ lowerInitSub 1) b1) * pAL0 * Polynomial.C (eval (upperProf P a r_y) B₂0) * pU1 a1
      let P_s : Polynomial K :=
        (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub r_y) A₀') + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub r_y) A₁_y11)) *
            (Polynomial.C (MvPolynomial.eval (upperProf P a r_y) A₁00) * pU1 b0 * pBL0 * Polynomial.C W1) +
          Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub r_y) B₂) * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) b0) * E11p
      have hPs : P_s = 0 := poly_eq_zero_of_eval_zero_outside P_s badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_mul, map_prod, eval_X, update_self] at hs
        have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
        have hsA : ∀ m : Fin 5, eval (update a e0 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m)
        have hsA10_r : eval (update a e0 s ∘ lowerInitSub r_y) A₁_y10 ≠ 0 := by
          rwa [eval_update_lower_indep_of_notMem r_y e0 (w3Sub 0) he0_Lr A₁_y10 hA₁_y10_y0 a s]
        have hq := he1_quad (update a e0 s) hsA (by simp [hs0]) hsA10_r
        have h0 := hq.1; have h2 := hq.2.2; dsimp only at h0 h2
        rw [update_self] at h2
        simp only [eval_update_lower_indep_of_notMem r_y e0 (w3Sub 0) he0_Lr A₀' hA₀'_y0 a s,
          eval_update_lower_indep_of_notMem r_y e0 (w3Sub 0) he0_Lr A₁_y11 hA₁_y11_y0 a s,
          eval_update_lower_indep_of_notMem r_y e0 (w3Sub 0) he0_Lr B₂ hB₂_y0 a s,
          eval_update_rename_lower_indep 1 e0 he0_bit1 a s b0, eval_update_rename_lower_indep 1 e0 he0_bit1 a s b1,
          eval_update_rename_lower_indep 1 e0 he0_bit1 a s a0, eval_update_rename_lower_indep 1 e0 he0_bit1 a s a1,
          hUr_e0_ind A₀01 hA₀01_y0 a s, hUr_e0_ind A₁00 hA₁00_y0 a s, hUr_e0_ind B₂0 hB₂0_y0 a s,
          comp_update_lowerInitSub_eq 0 e0 y he0_L0 a s, eval_update_linear (hA₀01_deg y), eval_update_linear (hB₂0_deg y),
          hU1_lin b0 hb0_deg (notMem_vars_ez_of_notMem _ _ _ hB₂0_y0) (notMem_vars_evalZeroVar y B₂0) s,
          hU1_lin b1 hb1_deg (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0) (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y)) s,
          hU1_lin a0 ha0_deg (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0) (notMem_vars_evalZeroVar y A₀01) s,
          hU1_lin a1 ha1_deg (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0) (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y)) s] at h0 h2
        simp only [P_s, E11p, pU1, pBL0, pAL0, W1, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_X]
        linear_combination (eval (a ∘ lowerInitSub r_y) A₀' + s * eval (a ∘ lowerInitSub r_y) A₁_y11) *
          (eval (a ∘ lowerInitSub 1) b1 * h0) - eval (a ∘ lowerInitSub 1) b0 * h2
      have h0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPs
      simp only [P_s, pU1, pBL0, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero] at h0
      have hW1_0 : W1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left haA0p_r)).resolve_left
        (mul_ne_zero (mul_ne_zero haA100_r hab0w_1) hab0_0)
      rw [eval_rename, pairWronskian, hB20_sp, hA001_sp]
      have hpB : pderiv y (b0 + X y * b1) = b1 := by
        rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar y B₂0),
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))]; simp
      have hpA : pderiv y (a0 + X y * a1) = a1 := by
        rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar y A₀01),
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))]; simp
      rw [hpB, hpA]; simp only [map_sub, map_add, map_mul]; dsimp only [W1] at hW1_0; linear_combination hW1_0
    exact MvPolynomial.rename_injective _ (lowerInitSub_injective 1) (hW_ren.trans (map_zero _).symm)
  -- Subcase 3b: `w ∣ b0` (`evalZeroVar w b0 = 0`, `b0 ≠ 0`, `a0 ≠ 0`):
  -- First `he1_quad.1` at `e0 → 0` forces `w ∣ a0`; then `(E1)` at `e0 → 0` (`s^1`) + `COMBO` of `(E2)` & `(E1)` at `s^2` kills `W_y`!
  push Not at hwb0
  set b0p := pderiv w b0; set a0p := pderiv w a0
  have hb0_fac : b0 = X w * b0p := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb0_deg w); rwa [hwb0, add_zero] at h1
  have hb0p_ne : b0p ≠ 0 := fun h0 ↦ hb0 (by rw [hb0_fac, h0, mul_zero])
  have hb0p_deg : ∀ v, b0p.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (hb0_deg v)
  have hwa0 : evalZeroVar w a0 = 0 := by
    have ha0w_deg : ∀ v, (evalZeroVar w a0).degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (ha0_deg v)
    let G0 : MvPolynomial (InitialVertex 4) K :=
      (X e0 : MvPolynomial (InitialVertex 4) K) * rename (lowerInitSub r_y) A₁_y10 *
        rename (lowerInitSub 1) b0 * rename (lowerInitSub 0) a0 * clearedUpperEval P r_y B₂0
    have hG0 : G0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero e0)
        (rename_lowerInitSub_ne_zero r_y hA₁_y10_ne)) (rename_lowerInitSub_ne_zero 1 hb0))
        (rename_lowerInitSub_ne_zero 0 ha0)) (clearedUpperEval_ne_zero h r_y hB₂0_deg hB20_ne)
    refine eq_zero_of_eval_upperProf_zero h 1 (evalZeroVar w a0) G0 hG0 fun a haG haA ↦ ?_
    simp only [G0, map_mul, eval_X, eval_rename] at haG
    have hae0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
    have haA10_r := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
    have hab0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
    have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
    have haB20_r : eval (upperProf P a r_y) B₂0 ≠ 0 := by
      have hcl := right_ne_zero_of_mul haG
      rw [eval_clearedUpperEval r_y hB₂0_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    let Gbad : MvPolynomial (InitialVertex 4) K := (X e0 : MvPolynomial (InitialVertex 4) K) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e0 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e0 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e0 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e0)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
      exact mul_ne_zero hae0 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
    let pBL0 : Polynomial K := Polynomial.C (eval (a ∘ lowerInitSub 0) b0) + Polynomial.C (eval (a ∘ lowerInitSub 0) b1) * Polynomial.X
    let pAL0 : Polynomial K := Polynomial.C (eval (a ∘ lowerInitSub 0) a0) + Polynomial.C (eval (a ∘ lowerInitSub 0) a1) * Polynomial.X
    let pA0U1 : Polynomial K := Polynomial.C (eval (upperProf P a 1) (evalZeroVar w a0)) + Polynomial.C (eval (upperProf P a 1) a0p) * Polynomial.X
    let P_s : Polynomial K :=
      Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf P a 1) b0p) *
          (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) b0) * pAL0 * Polynomial.C (MvPolynomial.eval (upperProf P a r_y) A₀01) +
            pBL0 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) a0) * Polynomial.C (MvPolynomial.eval (upperProf P a r_y) A₁00)) -
        Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) b0) * pAL0 * Polynomial.C (MvPolynomial.eval (upperProf P a r_y) B₂0) * pA0U1
    have hPs : P_s = 0 := poly_eq_zero_of_eval_zero_outside P_s badP hbadP_ne fun s hs ↦ by
      rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_mul, map_prod, eval_X, update_self] at hs
      have hs0 : s ≠ 0 := left_ne_zero_of_mul hs
      have hsA : ∀ m : Fin 5, eval (update a e0 s) (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hs)) m (Finset.mem_univ m)
      have hsA10_r : eval (update a e0 s ∘ lowerInitSub r_y) A₁_y10 ≠ 0 := by
        rwa [eval_update_lower_indep_of_notMem r_y e0 (w3Sub 0) he0_Lr A₁_y10 hA₁_y10_y0 a s]
      have h0 := (he1_quad (update a e0 s) hsA (by simp [hs0]) hsA10_r).1; dsimp only at h0
      obtain ⟨hww, hew⟩ := hw_U1_e0
      have hb0s : eval (upperProf P (update a e0 s) 1) b0 = s * eval (upperProf P a 1) b0p := by
        rw [hb0_fac, map_mul, eval_X, upperProf_of_lt P _ 1 w hww, hew, update_self,
          hU1_e0_ind b0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hB₂0_y0))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y B₂0)) (notMem_vars_pderiv_of_degreeOf_le_one (hb0_deg w)) a s]
      have ha0s : eval (upperProf P (update a e0 s) 1) a0 =
          eval (upperProf P a 1) (evalZeroVar w a0) + s * eval (upperProf P a 1) a0p := by
        conv_lhs => rw [eq_X_mul_pderiv_add_evalZeroVar (ha0_deg w)]
        rw [map_add, map_mul, eval_X, upperProf_of_lt P _ 1 w hww, hew, update_self,
          hU1_e0_ind (evalZeroVar w a0) (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
            (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) (notMem_vars_evalZeroVar w a0) a s,
          hU1_e0_ind a0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
            (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w)) a s]
        ring
      rw [hb0s, ha0s, eval_update_rename_lower_indep 1 e0 he0_bit1 a s b0,
        eval_update_rename_lower_indep 1 e0 he0_bit1 a s a0,
        hUr_e0_ind A₀01 hA₀01_y0 a s, hUr_e0_ind A₁00 hA₁00_y0 a s, hUr_e0_ind B₂0 hB₂0_y0 a s,
        comp_update_lowerInitSub_eq 0 e0 y he0_L0 a s, eval_update_linear (hA₀01_deg y), eval_update_linear (hB₂0_deg y)] at h0
      simp only [P_s, pBL0, pAL0, pA0U1, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination h0
    have h0 := congrArg (fun r' : Polynomial K ↦ r'.eval 0) hPs
    simp only [P_s, pAL0, pA0U1, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, zero_sub, neg_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero (mul_ne_zero hab0_1 haa0_0) haB20_r)
  have ha0_fac : a0 = X w * a0p := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha0_deg w); rwa [hwa0, add_zero] at h1
  have ha0p_ne : a0p ≠ 0 := fun h0 ↦ ha0 (by rw [ha0_fac, h0, mul_zero])
  have ha0p_deg : ∀ v, a0p.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le _ v _).trans (ha0_deg v)
  -- Now BOTH `b0 = X w * b0p` and `a0 = X w * a0p`!
  -- Extract the `s^1` coeff of `(E1)` at `s = e0 → 0`:
  -- `A₀01(L₁) * a0p(U₀) * b0(L₀) * (A₀'(L_r) b0p(U₁) - B₂(L_r) b10(U₁)) = B₂0(L₁) * a0(L₀) * b0p(U₀) * (A₀'(L_r) a0p(U₁) - B₂(L_r) a10(U₁))`!
  set b10 := evalZeroVar w b1; set b11 := pderiv w b1
  set a10 := evalZeroVar w a1; set a11 := pderiv w a1
  have hb1_sp : b1 = b10 + X w * b11 := by have h1 := eq_X_mul_pderiv_add_evalZeroVar (hb1_deg w); linear_combination h1
  have ha1_sp : a1 = a10 + X w * a11 := by have h1 := eq_X_mul_pderiv_add_evalZeroVar (ha1_deg w); linear_combination h1
  have hb10_deg : ∀ v, b10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (hb1_deg v)
  have ha10_deg : ∀ v, a10.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le _ v _).trans (ha1_deg v)
  have hE1_s_poly : ∀ (a : InitialData 4 K),
      (∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0) →
      let e1v := a e1
      let A0p_r := eval (a ∘ lowerInitSub r_y) A₀'; let B2_r := eval (a ∘ lowerInitSub r_y) B₂
      let A10_r := eval (a ∘ lowerInitSub r_y) A₁_y10; let A11_r := eval (a ∘ lowerInitSub r_y) A₁_y11
      let b0L0 := eval (a ∘ lowerInitSub 0) b0; let b1L0 := eval (a ∘ lowerInitSub 0) b1
      let a0L0 := eval (a ∘ lowerInitSub 0) a0; let a1L0 := eval (a ∘ lowerInitSub 0) a1
      let BL1 := eval (a ∘ lowerInitSub 1) B₂0; let AL1 := eval (a ∘ lowerInitSub 1) A₀01
      let b0p0 := eval (upperProf P a 0) b0p; let a0p0 := eval (upperProf P a 0) a0p
      let b1U0 := eval (upperProf P a 0) b1; let a1U0 := eval (upperProf P a 0) a1
      let b0p1 := eval (upperProf P a 1) b0p; let a0p1 := eval (upperProf P a 1) a0p
      let b10_1 := eval (upperProf P a 1) b10; let b11_1 := eval (upperProf P a 1) b11
      let a10_1 := eval (upperProf P a 1) a10; let a11_1 := eval (upperProf P a 1) a11
      let denp : Polynomial K := Polynomial.C (e1v * A0p_r) + Polynomial.C (A10_r + e1v * A11_r) * Polynomial.X
      let Zp : Polynomial K := -Polynomial.X * Polynomial.C (e1v * B2_r)
      let BU1p : Polynomial K := Polynomial.X * denp * Polynomial.C b0p1 + Zp * (Polynomial.C b10_1 + Polynomial.X * Polynomial.C b11_1)
      let AU1p : Polynomial K := Polynomial.X * denp * Polynomial.C a0p1 + Zp * (Polynomial.C a10_1 + Polynomial.X * Polynomial.C a11_1)
      let BU0p : Polynomial K := Polynomial.C (e1v * b0p0) * denp + Zp * Polynomial.C b1U0
      let AU0p : Polynomial K := Polynomial.C (e1v * a0p0) * denp + Zp * Polynomial.C a1U0
      let BL0p : Polynomial K := Polynomial.C b0L0 + Polynomial.C b1L0 * Polynomial.X
      let AL0p : Polynomial K := Polynomial.C a0L0 + Polynomial.C a1L0 * Polynomial.X
      Polynomial.C BL1 * AL0p * BU0p * AU1p - Polynomial.C AL1 * BL0p * AU0p * BU1p = 0 := by
    intro a haA e1v A0p_r B2_r A10_r A11_r b0L0 b1L0 a0L0 a1L0 BL1 AL1 b0p0 a0p0 b1U0 a1U0 b0p1 a0p1 b10_1 b11_1 a10_1 a11_1
      denp Zp BU1p AU1p BU0p AU0p BL0p AL0p
    let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e0 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (s : K) : badP.eval s = eval (update a e0 s) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e0 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e0)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_prod] at hev
      exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ haA m) hev
    refine poly_eq_zero_of_eval_zero_outside _ badP hbadP_ne fun s hs ↦ ?_
    rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
    have hsA : ∀ m : Fin 5, eval (update a e0 s) (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
    have hcr := hE1 (update a e0 s) hsA
    have hden_ne : e1v * A0p_r + (A10_r + e1v * A11_r) * s ≠ 0 := by
      have hrA := hsA r_y
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq r_y e0 (w3Sub 0) he0_Lr a s,
        hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
      simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        eval_update_of_notMem hA₀'_y0, eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0] at hrA
      have h1 : (a ∘ lowerInitSub r_y) (w3Sub 1) = e1v := by change a (lowerInitSub r_y (w3Sub 1)) = _; rw [← he1_Lr]
      rw [h1] at hrA; intro h0_den; exact hrA (by dsimp only [A0p_r, A10_r, A11_r] at h0_den; linear_combination h0_den)
    have hZrs : lowerZ P id (update a e0 s) r_y = -(s * (e1v * B2_r)) / (e1v * A0p_r + (A10_r + e1v * A11_r) * s) := by
      rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq r_y e0 (w3Sub 0) he0_Lr a s, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
      simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        eval_update_of_notMem hB₂_y0, eval_update_of_notMem hA₀'_y0,
        eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0]
      have h1 : (a ∘ lowerInitSub r_y) (w3Sub 1) = e1v := by change a (lowerInitSub r_y (w3Sub 1)) = _; rw [← he1_Lr]
      rw [h1]; dsimp only [A0p_r, B2_r, A10_r, A11_r]; ring
    obtain ⟨hww1, hew1⟩ := hw_U1_e0
    obtain ⟨hww0, hew0⟩ := hw_U0_e1
    have hU0w : upperProf P (update a e0 s) 0 w = e1v := by
      rw [upperProf_of_lt P _ 0 w hww0, hew0, Function.update_of_ne (by rcases hr_y with rfl | rfl <;> (dsimp only [e0, e1]; decide))]
    have hU1w : upperProf P (update a e0 s) 1 w = s := by
      rw [upperProf_of_lt P _ 1 w hww1, hew1, update_self]
    have hU0y : upperProf P (update a e0 s) 0 y = lowerZ P id (update a e0 s) r_y := by
      rw [← hup0_ry, upperProf_upSlot P _ hr0.symm]
    have hU1y : upperProf P (update a e0 s) 1 y = lowerZ P id (update a e0 s) r_y := by
      rw [← hup1_ry, upperProf_upSlot P _ hr1.symm]
    have hBU0 : eval (upperProf P (update a e0 s) 0) B₂0 = e1v * b0p0 + lowerZ P id (update a e0 s) r_y * b1U0 := by
      rw [hB20_sp, hb0_fac, map_add, map_mul, map_mul, eval_X, eval_X, hU0w, hU0y,
        hU0_e0_ind b0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y B₂0)) a s,
        hU0_e0_ind b1 (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y)) a s]
    have hAU0 : eval (upperProf P (update a e0 s) 0) A₀01 = e1v * a0p0 + lowerZ P id (update a e0 s) r_y * a1U0 := by
      rw [hA001_sp, ha0_fac, map_add, map_mul, map_mul, eval_X, eval_X, hU0w, hU0y,
        hU0_e0_ind a0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) a s,
        hU0_e0_ind a1 (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y)) a s]
    have hBU1 : eval (upperProf P (update a e0 s) 1) B₂0 = s * b0p1 + lowerZ P id (update a e0 s) r_y * (b10_1 + s * b11_1) := by
      rw [hB20_sp, hb0_fac, hb1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
        hU1_e0_ind b0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hB₂0_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y B₂0)) (notMem_vars_pderiv_of_degreeOf_le_one (hb0_deg w)) a s,
        hU1_e0_ind b10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) (notMem_vars_evalZeroVar w b1) a s,
        hU1_e0_ind b11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w)) a s]
    have hAU1 : eval (upperProf P (update a e0 s) 1) A₀01 = s * a0p1 + lowerZ P id (update a e0 s) r_y * (a10_1 + s * a11_1) := by
      rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
        hU1_e0_ind a0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w)) a s,
        hU1_e0_ind a10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))) (notMem_vars_evalZeroVar w a1) a s,
        hU1_e0_ind a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))) (notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w)) a s]
    have hZmul : (e1v * A0p_r + (A10_r + e1v * A11_r) * s) * lowerZ P id (update a e0 s) r_y = -(s * (e1v * B2_r)) := by
      rw [hZrs]; exact mul_div_cancel₀ _ hden_ne
    have hBU0' : (e1v * A0p_r + (A10_r + e1v * A11_r) * s) * eval (upperProf P (update a e0 s) 0) B₂0 = BU0p.eval s := by
      rw [hBU0]; simp only [BU0p, denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination b1U0 * hZmul
    have hAU0' : (e1v * A0p_r + (A10_r + e1v * A11_r) * s) * eval (upperProf P (update a e0 s) 0) A₀01 = AU0p.eval s := by
      rw [hAU0]; simp only [AU0p, denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination a1U0 * hZmul
    have hBU1' : (e1v * A0p_r + (A10_r + e1v * A11_r) * s) * eval (upperProf P (update a e0 s) 1) B₂0 = BU1p.eval s := by
      rw [hBU1]; simp only [BU1p, denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (b10_1 + s * b11_1) * hZmul
    have hAU1' : (e1v * A0p_r + (A10_r + e1v * A11_r) * s) * eval (upperProf P (update a e0 s) 1) A₀01 = AU1p.eval s := by
      rw [hAU1]; simp only [AU1p, denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
      linear_combination (a10_1 + s * a11_1) * hZmul
    rw [eval_update_rename_lower_indep 1 e0 he0_bit1 a s B₂0,
      eval_update_rename_lower_indep 1 e0 he0_bit1 a s A₀01,
      comp_update_lowerInitSub_eq 0 e0 y he0_L0 a s,
      eval_update_linear (hB₂0_deg y), eval_update_linear (hA₀01_deg y)] at hcr
    simp only [BL0p, AL0p, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← hBU0', ← hAU1', ← hAU0', ← hBU1']
    dsimp only [BL1, AL1, b0L0, b1L0, a0L0, a1L0]
    linear_combination (e1v * A0p_r + (A10_r + e1v * A11_r) * s) ^ 2 * hcr
  -- Check whether `A₀'(L_r) * a0p(U₁) = B₂(L_r) * a10(U₁)` and `A₀'(L_r) * b0p(U₁) = B₂(L_r) * b10(U₁)` both hold as polynomials!
  let Q_a : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub r_y) A₀' * clearedUpperEval P 1 a0p - rename (lowerInitSub r_y) B₂ * clearedUpperEval P 1 a10
  let Q_b : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub r_y) A₀' * clearedUpperEval P 1 b0p - rename (lowerInitSub r_y) B₂ * clearedUpperEval P 1 b10
  by_cases hQa_ne : Q_a ≠ 0
  · -- Generic `Q_a ≠ 0`: `s^1` of `hE1_s_poly` makes `B₂0(L₁)/A₀01(L₁)` independent of `e1 = L₁.y`, killing `W_y`!
    have hW_ren : rename (lowerInitSub 1) (pairWronskian B₂0 A₀01 y) = 0 := by
      let G0 : MvPolynomial (InitialVertex 4) K :=
        Q_a * (X e1 : MvPolynomial (InitialVertex 4) K) * rename (lowerInitSub r_y) A₀' *
          rename (lowerInitSub 0) a0 * clearedUpperEval P 0 b0p * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      have hG0 : G0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hQa_ne (MvPolynomial.X_ne_zero e1))
          (rename_lowerInitSub_ne_zero r_y hA₀'_ne)) (rename_lowerInitSub_ne_zero 0 ha0))
          (clearedUpperEval_ne_zero h 0 hb0p_deg hb0p_ne)) (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G0) hG0 fun a ha ↦ ?_
      simp only [G0, map_mul, map_prod, eval_X, eval_rename] at ha
      have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
        fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
      have haQa := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have hae1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      have haA0p_r := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have hab0p_0 : eval (upperProf P a 0) b0p ≠ 0 := by
        have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
        rw [eval_clearedUpperEval 0 hb0p_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
      have haQa_val : eval (a ∘ lowerInitSub r_y) A₀' * eval (upperProf P a 1) a0p -
          eval (a ∘ lowerInitSub r_y) B₂ * eval (upperProf P a 1) a10 ≠ 0 := by
        dsimp only [Q_a] at haQa; rw [map_sub, map_mul, map_mul, eval_rename, eval_rename,
          eval_clearedUpperEval 1 ha0p_deg a (fun k _ ↦ haA k),
          eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k)] at haQa
        intro h0; apply haQa
        linear_combination (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) * h0

      have hU0_e1_ind' (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy : y ∉ Q.vars) (hQw : w ∉ Q.vars) (t : K) :
          eval (upperProf P (update a e1 t) 0) Q = eval (upperProf P a 0) Q := by
        refine eval_upperProf_update_indep hMA 0 e1 Q (fun u hu hw heq ↦ ?_) (fun m _ hmem ↦ ?_) a t
        · obtain ⟨hww, hew⟩ := hw_U0_e1
          have huw : u = w := Subtype.ext (insertNth_bool_injective 0 true (congrArg Subtype.val (heq.trans hew.symm)))
          exact hQw (huw ▸ hu)
        · have hm1 : m ≠ 1 := fun h' ↦ hQy0 (by rw [← show upSlot 0 1 = w3Sub 0 by decide, ← h']; exact hmem)
          have hmry : m ≠ r_y := fun h' ↦ hQy (by rw [← hup0_ry, ← h']; exact hmem)
          rcases hr_y with rfl | rfl <;> (simp only [e1, ↓reduceIte, show (4 : Fin 5) ≠ 3 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hm1, hmry⟩)
      let Xval := eval (a ∘ lowerInitSub 0) a0 * eval (upperProf P a 0) b0p *
        (eval (a ∘ lowerInitSub r_y) A₀' * eval (upperProf P a 1) a0p - eval (a ∘ lowerInitSub r_y) B₂ * eval (upperProf P a 1) a10)
      let Yval := eval (a ∘ lowerInitSub 0) b0 * eval (upperProf P a 0) a0p *
        (eval (a ∘ lowerInitSub r_y) A₀' * eval (upperProf P a 1) b0p - eval (a ∘ lowerInitSub r_y) B₂ * eval (upperProf P a 1) b10)
      let Gbad : MvPolynomial (InitialVertex 4) K := (X e1 : MvPolynomial (InitialVertex 4) K) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e1 then Polynomial.X else Polynomial.C (a x)) Gbad
      have hbadP_ev (t : K) : badP.eval t = eval (update a e1 t) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e1 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e1)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
        exact mul_ne_zero hae1 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
      have hlin := lin_coeffs_eq_zero_outside
        (eval (a ∘ lowerInitSub 1) b0 * Xval - eval (a ∘ lowerInitSub 1) a0 * Yval)
        (eval (a ∘ lowerInitSub 1) b1 * Xval - eval (a ∘ lowerInitSub 1) a1 * Yval)
        badP hbadP_ne fun t ht ↦ by
          rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; rw [map_mul, map_prod, eval_X, update_self] at ht
          have ht0 : t ≠ 0 := left_ne_zero_of_mul ht
          have htA : ∀ m : Fin 5, eval (update a e1 t) (lowerA4 (polyFn P) m) ≠ 0 :=
            fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) m (Finset.mem_univ m)
          have hcoeff1 : ∀ (cA cB d0 d1 z1 u0 u1 v0 v1 w0 w1 : K),
              (Polynomial.C cA * (Polynomial.C u0 + Polynomial.C u1 * Polynomial.X) *
                (Polynomial.C v0 * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) + (-Polynomial.X * Polynomial.C z1) * Polynomial.C v1) *
                (Polynomial.X * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) * Polynomial.C w0 +
                  (-Polynomial.X * Polynomial.C z1) * (Polynomial.C w1 + Polynomial.X * Polynomial.C cB))).coeff 1 =
              cA * u0 * v0 * d0 * (d0 * w0 - z1 * w1) := by
            intro cA cB d0 d1 z1 u0 u1 v0 v1 w0 w1
            simp [Polynomial.coeff_X,
Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
          have hc1 := congrArg (fun r' : Polynomial K ↦ r'.coeff 1) (hE1_s_poly (update a e1 t) htA)
          rw [Polynomial.coeff_zero, Polynomial.coeff_sub, hcoeff1, hcoeff1] at hc1
          rw [update_self,
            eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₀' hA₀'_y1 a t,
            eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr B₂ hB₂_y1 a t,
            eval_update_rename_lower_indep 0 e1 he1_bit0 a t a0,
            eval_update_rename_lower_indep 0 e1 he1_bit0 a t b0,
            comp_update_lowerInitSub_eq 1 e1 y he1_L1 a t, eval_update_linear (hB₂0_deg y), eval_update_linear (hA₀01_deg y),
            hU0_e1_ind' b0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hB₂0_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y B₂0)) (notMem_vars_pderiv_of_degreeOf_le_one (hb0_deg w)) t,
            hU0_e1_ind' a0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w)) t,
            hU1_e1_ind a0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) a t,
            hU1_e1_ind b0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hB₂0_y1))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y B₂0)) a t,
            hU1_e1_ind a10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))) a t,
            hU1_e1_ind b10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) a t] at hc1
          have hfac : (t * t * t * eval (a ∘ lowerInitSub r_y) A₀') *
              ((eval (a ∘ lowerInitSub 1) b0 * Xval - eval (a ∘ lowerInitSub 1) a0 * Yval) +
                (eval (a ∘ lowerInitSub 1) b1 * Xval - eval (a ∘ lowerInitSub 1) a1 * Yval) * t) = 0 := by
            dsimp only [Xval, Yval]; linear_combination hc1
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero ht0 ht0) ht0) haA0p_r)
      have hW_fac : Xval * (eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 1) a0 -
          eval (a ∘ lowerInitSub 1) b0 * eval (a ∘ lowerInitSub 1) a1) = 0 := by
        linear_combination eval (a ∘ lowerInitSub 1) a0 * hlin.2 - eval (a ∘ lowerInitSub 1) a1 * hlin.1
      have hW1_0 : eval (a ∘ lowerInitSub 1) b1 * eval (a ∘ lowerInitSub 1) a0 -
          eval (a ∘ lowerInitSub 1) b0 * eval (a ∘ lowerInitSub 1) a1 = 0 :=
        (mul_eq_zero.mp hW_fac).resolve_left (mul_ne_zero (mul_ne_zero haa0_0 hab0p_0) haQa_val)
      rw [eval_rename, pairWronskian, hB20_sp, hA001_sp]
      have hpB : pderiv y (b0 + X y * b1) = b1 := by
        rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar y B₂0),
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))]; simp
      have hpA : pderiv y (a0 + X y * a1) = a1 := by
        rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar y A₀01),
          pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))]; simp
      rw [hpB, hpA]; simp only [map_sub, map_add, map_mul]; linear_combination hW1_0
    exact MvPolynomial.rename_injective _ (lowerInitSub_injective 1) (hW_ren.trans (map_zero _).symm)
  -- Subcase 3b-ii: `Q_a = 0`! Then `Q_b = 0` too (or symmetric `Q_b ≠ 0` kills `W_y`), and `COMBO` of `(E2)` & `(E1)` at `s^2` kills `W_y`!
  push Not at hQa_ne
  by_cases hQb_ne : Q_b ≠ 0
  · -- `Q_a = 0` and `Q_b ≠ 0` immediately contradicts `A₀01 ≠ 0` at `s^1` of `hE1_s_poly`!
    exfalso
    let G0 : MvPolynomial (InitialVertex 4) K :=
      Q_b * (X e1 : MvPolynomial (InitialVertex 4) K) * rename (lowerInitSub r_y) A₀' *
        rename (lowerInitSub 0) b0 * rename (lowerInitSub 1) A₀01 *
        clearedUpperEval P 0 a0p * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG0 : G0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hQb_ne (MvPolynomial.X_ne_zero e1))
        (rename_lowerInitSub_ne_zero r_y hA₀'_ne)) (rename_lowerInitSub_ne_zero 0 hb0))
        (rename_lowerInitSub_ne_zero 1 hA001_ne)) (clearedUpperEval_ne_zero h 0 ha0p_deg ha0p_ne))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    obtain ⟨a, ha⟩ : ∃ a : InitialData 4 K, eval a G0 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hG0 (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
        one_ne_zero fun a _ ↦ hall a)
    simp only [G0, map_mul, map_prod, eval_X, eval_rename] at ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haQb := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
    have hae1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
    have haA0p_r := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
    have hab0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
    have haA001_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
    have haa0p_0 : eval (upperProf P a 0) a0p ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
      rw [eval_clearedUpperEval 0 ha0p_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haQb_val : eval (a ∘ lowerInitSub r_y) A₀' * eval (upperProf P a 1) b0p -
        eval (a ∘ lowerInitSub r_y) B₂ * eval (upperProf P a 1) b10 ≠ 0 := by
      dsimp only [Q_b] at haQb; rw [map_sub, map_mul, map_mul, eval_rename, eval_rename,
        eval_clearedUpperEval 1 hb0p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 1 hb10_deg a (fun k _ ↦ haA k)] at haQb
      intro h0; apply haQb
      linear_combination (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) * h0
    have haQa_0 : eval (a ∘ lowerInitSub r_y) A₀' * eval (upperProf P a 1) a0p -
        eval (a ∘ lowerInitSub r_y) B₂ * eval (upperProf P a 1) a10 = 0 := by
      have h1 := congrArg (MvPolynomial.eval a) hQa_ne
      dsimp only [Q_a] at h1; rw [map_zero, map_sub, map_mul, map_mul, eval_rename, eval_rename,
        eval_clearedUpperEval 1 ha0p_deg a (fun k _ ↦ haA k),
        eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k)] at h1
      have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) *
          (eval (a ∘ lowerInitSub r_y) A₀' * eval (upperProf P a 1) a0p -
            eval (a ∘ lowerInitSub r_y) B₂ * eval (upperProf P a 1) a10) = 0 := by linear_combination h1
      exact (mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ haA k)
    have hcoeff1 : ∀ (cA cB d0 d1 z1 u0 u1 v0 v1 w0 w1 : K),
        (Polynomial.C cA * (Polynomial.C u0 + Polynomial.C u1 * Polynomial.X) *
          (Polynomial.C v0 * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) + (-Polynomial.X * Polynomial.C z1) * Polynomial.C v1) *
          (Polynomial.X * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) * Polynomial.C w0 +
            (-Polynomial.X * Polynomial.C z1) * (Polynomial.C w1 + Polynomial.X * Polynomial.C cB))).coeff 1 =
        cA * u0 * v0 * d0 * (d0 * w0 - z1 * w1) := by
      intro cA cB d0 d1 z1 u0 u1 v0 v1 w0 w1
      simp [Polynomial.coeff_X,
Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
    have hc1 := congrArg (fun r' : Polynomial K ↦ r'.coeff 1) (hE1_s_poly a haA)
    rw [Polynomial.coeff_zero, Polynomial.coeff_sub, hcoeff1, hcoeff1] at hc1
    have hfac : (a e1 * a e1 * a e1 * eval (a ∘ lowerInitSub r_y) A₀' * eval (a ∘ lowerInitSub 0) b0 *
        eval (upperProf P a 0) a0p * (eval (a ∘ lowerInitSub r_y) A₀' * eval (upperProf P a 1) b0p -
          eval (a ∘ lowerInitSub r_y) B₂ * eval (upperProf P a 1) b10)) * eval (a ∘ lowerInitSub 1) A₀01 = 0 := by
      linear_combination -hc1 +
        (eval (a ∘ lowerInitSub 1) B₂0 * eval (a ∘ lowerInitSub 0) a0 * (a e1 * eval (upperProf P a 0) b0p) *
          (a e1 * eval (a ∘ lowerInitSub r_y) A₀') * a e1) * haQa_0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      hae1 hae1) hae1) haA0p_r) hab0_0) haa0p_0) haQb_val) haA001_1 hfac
  -- Subcase 3b-iii: BOTH `Q_a = 0` AND `Q_b = 0`!
  -- Now `A₀'(L_r) a0p(U₁) = B₂(L_r) a10(U₁)` AND `A₀'(L_r) b0p(U₁) = B₂(L_r) b10(U₁)` identically!
  -- Extract `s^2` of `(E1)` (`e1^2, e1^3`) and `(E2)` (`e1^0, e1^1`), and apply the 1-line `COMBO` identity!
  push Not at hQb_ne
  have hW_ren : rename (lowerInitSub 1) (pairWronskian B₂0 A₀01 y) = 0 := by
    have ha10_ne : a10 ≠ 0 := fun h0 ↦ by
      have h1 := hQa_ne; dsimp only [Q_a] at h1; rw [h0, clearedUpperEval_zero, mul_zero, sub_zero] at h1
      exact mul_ne_zero (rename_lowerInitSub_ne_zero r_y hA₀'_ne) (clearedUpperEval_ne_zero h 1 ha0p_deg ha0p_ne) h1
    have hb10_ne : b10 ≠ 0 := fun h0 ↦ by
      have h1 := hQb_ne; dsimp only [Q_b] at h1; rw [h0, clearedUpperEval_zero, mul_zero, sub_zero] at h1
      exact mul_ne_zero (rename_lowerInitSub_ne_zero r_y hA₀'_ne) (clearedUpperEval_ne_zero h 1 hb0p_deg hb0p_ne) h1
    let G0 : MvPolynomial (InitialVertex 4) K :=
      rename (lowerInitSub r_y) A₀' * rename (lowerInitSub r_y) B₂ * rename (lowerInitSub r_y) A₁_y10 *
        rename (lowerInitSub 0) a0 * rename (lowerInitSub 0) b0 * rename (lowerInitSub 1) b0 *
        clearedUpperEval P 0 a0p * clearedUpperEval P 1 a10 * clearedUpperEval P 1 b10 *
        clearedUpperEval P r_y A₀01 * (X e1 : MvPolynomial (InitialVertex 4) K) *
        (∏ m : Fin 5, lowerA4 (polyFn P) m)
    have hG0 : G0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (rename_lowerInitSub_ne_zero r_y hA₀'_ne) (rename_lowerInitSub_ne_zero r_y hB₂_ne))
        (rename_lowerInitSub_ne_zero r_y hA₁_y10_ne)) (rename_lowerInitSub_ne_zero 0 ha0)) (rename_lowerInitSub_ne_zero 0 hb0))
        (rename_lowerInitSub_ne_zero 1 hb0)) (clearedUpperEval_ne_zero h 0 ha0p_deg ha0p_ne))
        (clearedUpperEval_ne_zero h 1 ha10_deg ha10_ne)) (clearedUpperEval_ne_zero h 1 hb10_deg hb10_ne))
        (clearedUpperEval_ne_zero h r_y hA₀01_deg hA001_ne)) (MvPolynomial.X_ne_zero e1))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_L_ne m)
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := G0) hG0 fun a ha ↦ ?_
    simp only [G0, map_mul, map_prod, eval_X, eval_rename] at ha
    have haA : ∀ m : Fin 5, eval a (lowerA4 (polyFn P) m) ≠ 0 :=
      fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) m (Finset.mem_univ m)
    have haA0p_r := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))))
    have haB2_r := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))))
    have haA10_r := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))))
    have haa0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))))
    have hab0_0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))))
    have hab0_1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))))
    have haa0p_0 : eval (upperProf P a 0) a0p ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))))
      rw [eval_clearedUpperEval 0 ha0p_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haa10_1 : eval (upperProf P a 1) a10 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))))
      rw [eval_clearedUpperEval 1 ha10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hab10_1 : eval (upperProf P a 1) b10 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      rw [eval_clearedUpperEval 1 hb10_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have haA001_r : eval (upperProf P a r_y) A₀01 ≠ 0 := by
      have hcl := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      rw [eval_clearedUpperEval r_y hA₀01_deg a (fun k _ ↦ haA k)] at hcl; exact right_ne_zero_of_mul hcl
    have hae1 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
    have hQa_ev (b : InitialData 4 K) (hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0) :
        eval (b ∘ lowerInitSub r_y) A₀' * eval (upperProf P b 1) a0p =
          eval (b ∘ lowerInitSub r_y) B₂ * eval (upperProf P b 1) a10 := by
      have h1 := congrArg (MvPolynomial.eval b) hQa_ne
      dsimp only [Q_a] at h1; rw [map_zero, map_sub, map_mul, map_mul, eval_rename, eval_rename,
        eval_clearedUpperEval 1 ha0p_deg b (fun k _ ↦ hbA k),
        eval_clearedUpperEval 1 ha10_deg b (fun k _ ↦ hbA k)] at h1
      have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval b (lowerA4 (polyFn P) k)) *
          (eval (b ∘ lowerInitSub r_y) A₀' * eval (upperProf P b 1) a0p -
            eval (b ∘ lowerInitSub r_y) B₂ * eval (upperProf P b 1) a10) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hbA k))
    have hQb_ev (b : InitialData 4 K) (hbA : ∀ m : Fin 5, eval b (lowerA4 (polyFn P) m) ≠ 0) :
        eval (b ∘ lowerInitSub r_y) A₀' * eval (upperProf P b 1) b0p =
          eval (b ∘ lowerInitSub r_y) B₂ * eval (upperProf P b 1) b10 := by
      have h1 := congrArg (MvPolynomial.eval b) hQb_ne
      dsimp only [Q_b] at h1; rw [map_zero, map_sub, map_mul, map_mul, eval_rename, eval_rename,
        eval_clearedUpperEval 1 hb0p_deg b (fun k _ ↦ hbA k),
        eval_clearedUpperEval 1 hb10_deg b (fun k _ ↦ hbA k)] at h1
      have hfac : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval b (lowerA4 (polyFn P) k)) *
          (eval (b ∘ lowerInitSub r_y) A₀' * eval (upperProf P b 1) b0p -
            eval (b ∘ lowerInitSub r_y) B₂ * eval (upperProf P b 1) b10) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hbA k))
    -- Extract `s^2` of `(E1)` and `(E2)` at `update a e1 t` as polynomials in `t`:
    have hU0_e1_ind' (Q : MvPolynomial NonTop4 K) (hQy0 : w3Sub 0 ∉ Q.vars) (hQy : y ∉ Q.vars) (hQw : w ∉ Q.vars) (t : K) :
        eval (upperProf P (update a e1 t) 0) Q = eval (upperProf P a 0) Q := by
      refine eval_upperProf_update_indep hMA 0 e1 Q (fun u hu hw heq ↦ ?_) (fun m _ hmem ↦ ?_) a t
      · obtain ⟨hww, hew⟩ := hw_U0_e1
        have huw : u = w := Subtype.ext (insertNth_bool_injective 0 true (congrArg Subtype.val (heq.trans hew.symm)))
        exact hQw (huw ▸ hu)
      · have hm1 : m ≠ 1 := fun h' ↦ hQy0 (by rw [← show upSlot 0 1 = w3Sub 0 by decide, ← h']; exact hmem)
        have hmry : m ≠ r_y := fun h' ↦ hQy (by rw [← hup0_ry, ← h']; exact hmem)
        rcases hr_y with rfl | rfl <;> (simp only [e1, ↓reduceIte, show (4 : Fin 5) ≠ 3 by decide, edgeY5_val, decide_eq_true_eq]; exact ⟨hm1, hmry⟩)
    -- Compute `coeff 2` of `hE1_s_poly` under `A0p_r * a0p1 = B2_r * a10_1` and `A0p_r * b0p1 = B2_r * b10_1`:
    have hE1_c2 (t : K) (ht0 : t ≠ 0) (htA : ∀ m : Fin 5, eval (update a e1 t) (lowerA4 (polyFn P) m) ≠ 0) :
        let A0p_r := eval (a ∘ lowerInitSub r_y) A₀'; let B2_r := eval (a ∘ lowerInitSub r_y) B₂
        let A10_r := eval (a ∘ lowerInitSub r_y) A₁_y10; let A11_r := eval (a ∘ lowerInitSub r_y) A₁_y11
        let a0L0 := eval (a ∘ lowerInitSub 0) a0; let b0L0 := eval (a ∘ lowerInitSub 0) b0
        let a0L1 := eval (a ∘ lowerInitSub 1) a0; let a1L1 := eval (a ∘ lowerInitSub 1) a1
        let b0L1 := eval (a ∘ lowerInitSub 1) b0; let b1L1 := eval (a ∘ lowerInitSub 1) b1
        let b0p0 := eval (upperProf P a 0) b0p; let a0p0 := eval (upperProf P a 0) a0p
        let a10_1 := eval (upperProf P a 1) a10; let a11_1 := eval (upperProf P a 1) a11
        let b10_1 := eval (upperProf P a 1) b10; let b11_1 := eval (upperProf P a 1) b11
        (A10_r * (a0L0 * a10_1 * b0L1 * b0p0 - a0L1 * a0p0 * b0L0 * b10_1)) +
        (-(A0p_r * a0L0 * a11_1 * b0L1 * b0p0 - A0p_r * a0L1 * a0p0 * b0L0 * b11_1 -
            A10_r * a0L0 * a10_1 * b0p0 * b1L1 + A10_r * a0p0 * a1L1 * b0L0 * b10_1 -
            A11_r * a0L0 * a10_1 * b0L1 * b0p0 + A11_r * a0L1 * a0p0 * b0L0 * b10_1)) * t +
        (-(A0p_r * a0L0 * a11_1 * b0p0 * b1L1 - A0p_r * a0p0 * a1L1 * b0L0 * b11_1 -
            A11_r * a0L0 * a10_1 * b0p0 * b1L1 + A11_r * a0p0 * a1L1 * b0L0 * b10_1)) * t ^ 2 = 0 := by
      intro A0p_r B2_r A10_r A11_r a0L0 b0L0 a0L1 a1L1 b0L1 b1L1 b0p0 a0p0 a10_1 a11_1 b10_1 b11_1
      have hc2 := congrArg (fun r' : Polynomial K ↦ r'.coeff 2) (hE1_s_poly (update a e1 t) htA)
      have hcoeff2 : ∀ (cA cB d0 d1 z1 u0 u1 v0 v1 w0 w1 : K),
          (Polynomial.C cA * (Polynomial.C u0 + Polynomial.C u1 * Polynomial.X) *
            (Polynomial.C v0 * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) + (-Polynomial.X * Polynomial.C z1) * Polynomial.C v1) *
            (Polynomial.X * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) * Polynomial.C w0 +
              (-Polynomial.X * Polynomial.C z1) * (Polynomial.C w1 + Polynomial.X * Polynomial.C cB))).coeff 2 =
          cA * (u0 * v0 * d0 * (d1 * w0 - z1 * cB) + (u0 * (v0 * d1 - z1 * v1) + u1 * v0 * d0) * (d0 * w0 - z1 * w1)) := by
        intro cA cB d0 d1 z1 u0 u1 v0 v1 w0 w1
        simp [Polynomial.coeff_X,
Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, hcoeff2, hcoeff2] at hc2
      have hqa := hQa_ev a haA; have hqb := hQb_ev a haA
      rw [update_self,
        eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₀' hA₀'_y1 a t,
        eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr B₂ hB₂_y1 a t,
        eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₁_y10 hA₁_y10_y1 a t,
        eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₁_y11 hA₁_y11_y1 a t,
        eval_update_rename_lower_indep 0 e1 he1_bit0 a t a0, eval_update_rename_lower_indep 0 e1 he1_bit0 a t a1,
        eval_update_rename_lower_indep 0 e1 he1_bit0 a t b0, eval_update_rename_lower_indep 0 e1 he1_bit0 a t b1,
        comp_update_lowerInitSub_eq 1 e1 y he1_L1 a t, eval_update_linear (hB₂0_deg y), eval_update_linear (hA₀01_deg y),
        hU0_e1_ind' b0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hB₂0_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y B₂0)) (notMem_vars_pderiv_of_degreeOf_le_one (hb0_deg w)) t,
        hU0_e1_ind' a0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w)) t,
        hU1_e1_ind a0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) a t,
        hU1_e1_ind b0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hB₂0_y1))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y B₂0)) a t,
        hU1_e1_ind a10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))) a t,
        hU1_e1_ind b10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))
          (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) a t,
        hU1_e1_ind a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))) a t,
        hU1_e1_ind b11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))
          (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) a t] at hc2
      have hfac : (t * t * A0p_r * B2_r) *
          ((A10_r * (a0L0 * a10_1 * b0L1 * b0p0 - a0L1 * a0p0 * b0L0 * b10_1)) +
          (-(A0p_r * a0L0 * a11_1 * b0L1 * b0p0 - A0p_r * a0L1 * a0p0 * b0L0 * b11_1 -
              A10_r * a0L0 * a10_1 * b0p0 * b1L1 + A10_r * a0p0 * a1L1 * b0L0 * b10_1 -
              A11_r * a0L0 * a10_1 * b0L1 * b0p0 + A11_r * a0L1 * a0p0 * b0L0 * b10_1)) * t +
          (-(A0p_r * a0L0 * a11_1 * b0p0 * b1L1 - A0p_r * a0p0 * a1L1 * b0L0 * b11_1 -
              A11_r * a0L0 * a10_1 * b0p0 * b1L1 + A11_r * a0p0 * a1L1 * b0L0 * b10_1)) * t ^ 2) = 0 := by
        -- Substitute `A0p_r * a0p1 = B2_r * a10_1` and `A0p_r * b0p1 = B2_r * b10_1` into `A0p_r * hc2`!
        have h1 := congrArg (fun x ↦ A0p_r * x) hc2; rw [mul_zero] at h1
        have h1' : (b0L1 + b1L1 * t) * (a0L0 * (t * b0p0) * (t * A0p_r) * ((A10_r + t * A11_r) * (B2_r * a10_1) - A0p_r * (t * B2_r) * a11_1)) -
            (a0L1 + a1L1 * t) * (b0L0 * (t * a0p0) * (t * A0p_r) * ((A10_r + t * A11_r) * (B2_r * b10_1) - A0p_r * (t * B2_r) * b11_1)) = 0 := by
          dsimp only [A0p_r, B2_r, A10_r, A11_r, a0L0, b0L0, a0L1, a1L1, b0L1, b1L1, b0p0, a0p0, a10_1, a11_1, b10_1, b11_1] at hqa hqb h1 ⊢
          linear_combination h1 -
            ((b0L1 + b1L1 * t) * (a0L0 * (t * b0p0) * (t * A0p_r) * (A10_r + t * A11_r) +
              (a0L0 * ((t * b0p0) * (A10_r + t * A11_r) - (t * B2_r) * eval (upperProf P (update a e1 t) 0) b1) +
                eval (a ∘ lowerInitSub 0) a1 * (t * b0p0) * (t * A0p_r)) * t * A0p_r)) * hqa +
            ((a0L1 + a1L1 * t) * (b0L0 * (t * a0p0) * (t * A0p_r) * (A10_r + t * A11_r) +
              (b0L0 * ((t * a0p0) * (A10_r + t * A11_r) - (t * B2_r) * eval (upperProf P (update a e1 t) 0) a1) +
                eval (a ∘ lowerInitSub 0) b1 * (t * a0p0) * (t * A0p_r)) * t * A0p_r)) * hqb
        linear_combination h1'
      exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero ht0 ht0) haA0p_r) haB2_r)
    -- Similarly extract `s^2` of `(E2)` at `update a e1 t`!
    have hE2_c2 (t : K) (ht0 : t ≠ 0) (htA : ∀ m : Fin 5, eval (update a e1 t) (lowerA4 (polyFn P) m) ≠ 0) :
        let A0p_r := eval (a ∘ lowerInitSub r_y) A₀'; let B2_r := eval (a ∘ lowerInitSub r_y) B₂
        let A10_r := eval (a ∘ lowerInitSub r_y) A₁_y10; let A11_r := eval (a ∘ lowerInitSub r_y) A₁_y11
        let a0L0 := eval (a ∘ lowerInitSub 0) a0; let b0L0 := eval (a ∘ lowerInitSub 0) b0
        let a0L1 := eval (a ∘ lowerInitSub 1) a0; let a1L1 := eval (a ∘ lowerInitSub 1) a1
        let b0L1 := eval (a ∘ lowerInitSub 1) b0; let b1L1 := eval (a ∘ lowerInitSub 1) b1
        let a10_1 := eval (upperProf P a 1) a10; let a11_1 := eval (upperProf P a 1) a11
        let b10_1 := eval (upperProf P a 1) b10; let b11_1 := eval (upperProf P a 1) b11
        let A0_u := eval (upperProf P a r_y) A₀01; let A1_u := eval (upperProf P a r_y) A₁00; let B2_u := eval (upperProf P a r_y) B₂0
        (A10_r * (A0_u * a0L0 * b0L1 * b10_1 + A1_u * a0L1 * b0L0 * b10_1 - B2_u * a0L0 * a10_1 * b0L1)) +
        (-(A0_u * A0p_r * a0L0 * b0L1 * b11_1 - A0_u * A10_r * a0L0 * b10_1 * b1L1 - A0_u * A11_r * a0L0 * b0L1 * b10_1 +
            A0p_r * A1_u * a0L1 * b0L0 * b11_1 - A0p_r * B2_u * a0L0 * a11_1 * b0L1 - A10_r * A1_u * a1L1 * b0L0 * b10_1 +
            A10_r * B2_u * a0L0 * a10_1 * b1L1 - A11_r * A1_u * a0L1 * b0L0 * b10_1 + A11_r * B2_u * a0L0 * a10_1 * b0L1)) * t +
        (-(A0_u * A0p_r * a0L0 * b11_1 * b1L1 - A0_u * A11_r * a0L0 * b10_1 * b1L1 + A0p_r * A1_u * a1L1 * b0L0 * b11_1 -
            A0p_r * B2_u * a0L0 * a11_1 * b1L1 - A11_r * A1_u * a1L1 * b0L0 * b10_1 + A11_r * B2_u * a0L0 * a10_1 * b1L1)) * t ^ 2 = 0 := by
      intro A0p_r B2_r A10_r A11_r a0L0 b0L0 a0L1 a1L1 b0L1 b1L1 a10_1 a11_1 b10_1 b11_1 A0_u A1_u B2_u
      let b := update a e1 t
      let Gbad : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, lowerA4 (polyFn P) m
      let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e0 then Polynomial.X else Polynomial.C (b x)) Gbad
      have hbadP_ev (s : K) : badP.eval s = eval (update b e0 s) Gbad := by
        dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [hf, hg]
        | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e0 <;> simp [hx]
      have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
        have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (b e0)) h0
        rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
        dsimp only [Gbad] at hev; rw [map_prod] at hev
        exact Finset.prod_ne_zero_iff.mpr (fun m _ ↦ htA m) hev
      let BL1 := b0L1 + b1L1 * t; let AL1 := a0L1 + a1L1 * t
      let denp : Polynomial K := Polynomial.C (t * A0p_r) + Polynomial.C (A10_r + t * A11_r) * Polynomial.X
      let Zp : Polynomial K := -Polynomial.X * Polynomial.C (t * B2_r)
      let b0p1 := eval (upperProf P a 1) b0p; let a0p1 := eval (upperProf P a 1) a0p
      let BU1p : Polynomial K := Polynomial.X * denp * Polynomial.C b0p1 + Zp * (Polynomial.C b10_1 + Polynomial.X * Polynomial.C b11_1)
      let AU1p : Polynomial K := Polynomial.X * denp * Polynomial.C a0p1 + Zp * (Polynomial.C a10_1 + Polynomial.X * Polynomial.C a11_1)
      let AL0p : Polynomial K := Polynomial.C a0L0 + Polynomial.C (eval (a ∘ lowerInitSub 0) a1) * Polynomial.X
      let BL0p : Polynomial K := Polynomial.C b0L0 + Polynomial.C (eval (a ∘ lowerInitSub 0) b1) * Polynomial.X
      let Ps : Polynomial K :=
        BU1p * (Polynomial.C (BL1 * A0_u) * AL0p + Polynomial.C (AL1 * A1_u) * BL0p) -
          Polynomial.C (BL1 * B2_u) * AL0p * AU1p
      have hPs : Ps = 0 := poly_eq_zero_of_eval_zero_outside Ps badP hbadP_ne fun s hs ↦ by
        rw [hbadP_ev] at hs; dsimp only [Gbad] at hs; rw [map_prod] at hs
        have hsA : ∀ m : Fin 5, eval (update b e0 s) (lowerA4 (polyFn P) m) ≠ 0 :=
          fun m ↦ (Finset.prod_ne_zero_iff.mp hs) m (Finset.mem_univ m)
        have hcr := hE2 r_y hr_234 (update b e0 s) hsA
        have hden_ne : t * A0p_r + (A10_r + t * A11_r) * s ≠ 0 := by
          have hrA := hsA r_y
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, comp_update_lowerInitSub_eq r_y e0 (w3Sub 0) he0_Lr b s,
            hA_eq, hA₀_eq, hA₁_y1_sp] at hrA
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
            eval_update_of_notMem hA₀'_y0, eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0] at hrA
          have h1 : (b ∘ lowerInitSub r_y) (w3Sub 1) = t := by
            change update a e1 t (lowerInitSub r_y (w3Sub 1)) = t; rw [← he1_Lr, update_self]
          rw [h1, eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₀' hA₀'_y1 a t,
            eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₁_y10 hA₁_y10_y1 a t,
            eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₁_y11 hA₁_y11_y1 a t] at hrA
          intro h0_den; exact hrA (by dsimp only [A0p_r, A10_r, A11_r] at h0_den; linear_combination h0_den)
        have hZrs : lowerZ P id (update b e0 s) r_y = -(s * (t * B2_r)) / (t * A0p_r + (A10_r + t * A11_r) * s) := by
          rw [lowerZ_id_eq hMA, comp_update_lowerInitSub_eq r_y e0 (w3Sub 0) he0_Lr b s, hB_eq, hB1_eq, hA_eq, hA₀_eq, hA₁_y1_sp]
          simp only [map_add, map_mul, eval_X, update_self, Function.update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
            eval_update_of_notMem hB₂_y0, eval_update_of_notMem hA₀'_y0,
            eval_update_of_notMem hA₁_y10_y0, eval_update_of_notMem hA₁_y11_y0]
          have h1 : (b ∘ lowerInitSub r_y) (w3Sub 1) = t := by
            change update a e1 t (lowerInitSub r_y (w3Sub 1)) = t; rw [← he1_Lr, update_self]
          rw [h1, eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr B₂ hB₂_y1 a t,
            eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₀' hA₀'_y1 a t,
            eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₁_y10 hA₁_y10_y1 a t,
            eval_update_lower_indep_of_notMem r_y e1 (w3Sub 1) he1_Lr A₁_y11 hA₁_y11_y1 a t]
          dsimp only [A0p_r, B2_r, A10_r, A11_r]; ring
        obtain ⟨hww1, hew1⟩ := hw_U1_e0
        have hU1w : upperProf P (update b e0 s) 1 w = s := by
          rw [upperProf_of_lt P _ 1 w hww1, hew1, update_self]
        have hU1y : upperProf P (update b e0 s) 1 y = lowerZ P id (update b e0 s) r_y := by
          rw [← hup1_ry, upperProf_upSlot P _ hr1.symm]
        have hBU1 : eval (upperProf P (update b e0 s) 1) B₂0 = s * b0p1 + lowerZ P id (update b e0 s) r_y * (b10_1 + s * b11_1) := by
          rw [hB20_sp, hb0_fac, hb1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
            hU1_e0_ind b0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hB₂0_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y B₂0)) (notMem_vars_pderiv_of_degreeOf_le_one (hb0_deg w)) b s,
            hU1_e0_ind b10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) (notMem_vars_evalZeroVar w b1) b s,
            hU1_e0_ind b11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) (notMem_vars_pderiv_of_degreeOf_le_one (hb1_deg w)) b s,
            hU1_e1_ind b0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hB₂0_y1))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y B₂0)) a t,
            hU1_e1_ind b10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) a t,
            hU1_e1_ind b11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hB₂0_y1))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))) a t]
        have hAU1 : eval (upperProf P (update b e0 s) 1) A₀01 = s * a0p1 + lowerZ P id (update b e0 s) r_y * (a10_1 + s * a11_1) := by
          rw [hA001_sp, ha0_fac, ha1_sp, map_add, map_mul, map_mul, map_add, map_mul, eval_X, eval_X, hU1w, hU1y,
            hU1_e0_ind a0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) (notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg w)) b s,
            hU1_e0_ind a10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))) (notMem_vars_evalZeroVar w a1) b s,
            hU1_e0_ind a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y0))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))) (notMem_vars_pderiv_of_degreeOf_le_one (ha1_deg w)) b s,
            hU1_e1_ind a0p (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_ez_of_notMem _ _ _ hA₀01_y1))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_evalZeroVar y A₀01)) a t,
            hU1_e1_ind a10 (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1))
              (notMem_vars_ez_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))) a t,
            hU1_e1_ind a11 (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pd_of_notMem _ _ _ hA₀01_y1))
              (notMem_vars_pd_of_notMem _ _ _ (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))) a t]
        have hZmul : (t * A0p_r + (A10_r + t * A11_r) * s) * lowerZ P id (update b e0 s) r_y = -(s * (t * B2_r)) := by
          rw [hZrs]; exact mul_div_cancel₀ _ hden_ne
        have hBU1' : (t * A0p_r + (A10_r + t * A11_r) * s) * eval (upperProf P (update b e0 s) 1) B₂0 = BU1p.eval s := by
          rw [hBU1]; simp only [BU1p, denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination (b10_1 + s * b11_1) * hZmul
        have hAU1' : (t * A0p_r + (A10_r + t * A11_r) * s) * eval (upperProf P (update b e0 s) 1) A₀01 = AU1p.eval s := by
          rw [hAU1]; simp only [AU1p, denp, Zp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination (a10_1 + s * a11_1) * hZmul
        rw [eval_update_rename_lower_indep 1 e0 he0_bit1 b s B₂0, eval_update_rename_lower_indep 1 e0 he0_bit1 b s A₀01,
          comp_update_lowerInitSub_eq 1 e1 y he1_L1 a t, eval_update_linear (hB₂0_deg y), eval_update_linear (hA₀01_deg y),
          comp_update_lowerInitSub_eq 0 e0 y he0_L0 b s, eval_update_linear (hB₂0_deg y), eval_update_linear (hA₀01_deg y),
          eval_update_rename_lower_indep 0 e1 he1_bit0 a t a0, eval_update_rename_lower_indep 0 e1 he1_bit0 a t a1,
          eval_update_rename_lower_indep 0 e1 he1_bit0 a t b0, eval_update_rename_lower_indep 0 e1 he1_bit0 a t b1,
          hUr_e0_ind A₀01 hA₀01_y0 b s, hUr_e0_ind A₁00 hA₁00_y0 b s, hUr_e0_ind B₂0 hB₂0_y0 b s,
          hUr_e1_ind A₀01 hA₀01_y1 a t, hUr_e1_ind A₁00 hA₁00_y1 a t, hUr_e1_ind B₂0 hB₂0_y1 a t] at hcr
        simp only [Ps, AL0p, BL0p, BL1, AL1, Polynomial.eval_sub, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        rw [← hBU1', ← hAU1']
        linear_combination (t * A0p_r + (A10_r + t * A11_r) * s) * hcr
      have hc2 := congrArg (fun r' : Polynomial K ↦ r'.coeff 2) hPs
      have hcoeff2' : ∀ (c1 c2 d0 d1 z1 u0 u1 v0 v1 w0 w1 w2 : K),
          ((Polynomial.X * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) * Polynomial.C w0 +
              (-Polynomial.X * Polynomial.C z1) * (Polynomial.C w1 + Polynomial.X * Polynomial.C w2)) *
            (Polynomial.C c1 * (Polynomial.C u0 + Polynomial.C u1 * Polynomial.X) +
              Polynomial.C c2 * (Polynomial.C v0 + Polynomial.C v1 * Polynomial.X))).coeff 2 =
          (d1 * w0 - z1 * w2) * (c1 * u0 + c2 * v0) + (d0 * w0 - z1 * w1) * (c1 * u1 + c2 * v1) := by
        intro c1 c2 d0 d1 z1 u0 u1 v0 v1 w0 w1 w2
        simp [Polynomial.coeff_X,
Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
      have hcoeff2'' : ∀ (c1 d0 d1 z1 u0 u1 w0 w1 w2 : K),
          (Polynomial.C c1 * (Polynomial.C u0 + Polynomial.C u1 * Polynomial.X) *
            (Polynomial.X * (Polynomial.C d0 + Polynomial.C d1 * Polynomial.X) * Polynomial.C w0 +
              (-Polynomial.X * Polynomial.C z1) * (Polynomial.C w1 + Polynomial.X * Polynomial.C w2))).coeff 2 =
          c1 * (u0 * (d1 * w0 - z1 * w2) + u1 * (d0 * w0 - z1 * w1)) := by
        intro c1 d0 d1 z1 u0 u1 w0 w1 w2
        simp [Polynomial.coeff_X,
Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring
      dsimp only [Ps, BU1p, AU1p, denp, Zp, AL0p, BL0p] at hc2
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, hcoeff2', hcoeff2''] at hc2
      have hqa := hQa_ev a haA; have hqb := hQb_ev a haA
      have h1 := congrArg (fun x ↦ A0p_r * x) hc2; rw [mul_zero] at h1
      have hfac : B2_r *
          ((A10_r * (A0_u * a0L0 * b0L1 * b10_1 + A1_u * a0L1 * b0L0 * b10_1 - B2_u * a0L0 * a10_1 * b0L1)) +
          (-(A0_u * A0p_r * a0L0 * b0L1 * b11_1 - A0_u * A10_r * a0L0 * b10_1 * b1L1 - A0_u * A11_r * a0L0 * b0L1 * b10_1 +
              A0p_r * A1_u * a0L1 * b0L0 * b11_1 - A0p_r * B2_u * a0L0 * a11_1 * b0L1 - A10_r * A1_u * a1L1 * b0L0 * b10_1 +
              A10_r * B2_u * a0L0 * a10_1 * b1L1 - A11_r * A1_u * a0L1 * b0L0 * b10_1 + A11_r * B2_u * a0L0 * a10_1 * b0L1)) * t +
          (-(A0_u * A0p_r * a0L0 * b11_1 * b1L1 - A0_u * A11_r * a0L0 * b10_1 * b1L1 + A0p_r * A1_u * a1L1 * b0L0 * b11_1 -
              A0p_r * B2_u * a0L0 * a11_1 * b1L1 - A11_r * A1_u * a1L1 * b0L0 * b10_1 + A11_r * B2_u * a0L0 * a10_1 * b1L1)) * t ^ 2) = 0 := by
        dsimp only [A0p_r, B2_r, A10_r, A11_r, a0L0, b0L0, a0L1, a1L1, b0L1, b1L1, a10_1, a11_1, b10_1, b11_1, A0_u, A1_u, B2_u, BL1, AL1, b0p1, a0p1] at hqa hqb h1 ⊢
        linear_combination h1 -
          ((A10_r + t * A11_r) * (BL1 * A0_u * a0L0 + AL1 * A1_u * b0L0) +
            t * A0p_r * (BL1 * A0_u * eval (a ∘ lowerInitSub 0) a1 + AL1 * A1_u * eval (a ∘ lowerInitSub 0) b1)) * hqb +
          ((A10_r + t * A11_r) * (BL1 * B2_u * a0L0) +
            t * A0p_r * (BL1 * B2_u * eval (a ∘ lowerInitSub 0) a1)) * hqa
      exact (mul_eq_zero.mp hfac).resolve_left haB2_r
    -- Extract the `t^0` and `t^1` coefficients of BOTH `hE1_c2` and `hE2_c2` via `quad_coeffs_eq_zero_outside`!
    let Gbad : MvPolynomial (InitialVertex 4) K := (X e1 : MvPolynomial (InitialVertex 4) K) * (∏ m : Fin 5, lowerA4 (polyFn P) m)
    let badP : Polynomial K := aeval (fun x : InitialVertex 4 ↦ if x = e1 then Polynomial.X else Polynomial.C (a x)) Gbad
    have hbadP_ev (t : K) : badP.eval t = eval (update a e1 t) Gbad := by
      dsimp only [badP]; induction Gbad using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg => simp [hf, hg]
      | mul_X f x ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, ih, eval_X]; by_cases hx : x = e1 <;> simp [hx]
    have hbadP_ne : badP ≠ 0 := fun h0 ↦ by
      have hev := congrArg (fun r' : Polynomial K ↦ r'.eval (a e1)) h0
      rw [hbadP_ev, update_eq_self, Polynomial.eval_zero] at hev
      dsimp only [Gbad] at hev; rw [map_mul, map_prod, eval_X] at hev
      exact mul_ne_zero hae1 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ haA m) hev
    have hq1 := quad_coeffs_eq_zero_outside _ _ _ badP hbadP_ne fun t ht ↦ by
      rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; rw [map_mul, map_prod, eval_X, update_self] at ht
      exact hE1_c2 t (left_ne_zero_of_mul ht) (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) m (Finset.mem_univ m))
    have hq2 := quad_coeffs_eq_zero_outside _ _ _ badP hbadP_ne fun t ht ↦ by
      rw [hbadP_ev] at ht; dsimp only [Gbad] at ht; rw [map_mul, map_prod, eval_X, update_self] at ht
      exact hE2_c2 t (left_ne_zero_of_mul ht) (fun m ↦ (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht)) m (Finset.mem_univ m))
    have he1_2 := (mul_eq_zero.mp hq1.1).resolve_left haA10_r
    have he1_3 := neg_eq_zero.mp hq1.2.1
    have he2_0 := (mul_eq_zero.mp hq2.1).resolve_left haA10_r
    have he2_1 := neg_eq_zero.mp hq2.2.1
    -- THE 1-LINE `COMBO` IDENTITY killing `pairWronskian B₂0 A₀01 y` on `L₁`!
    let A0p_r := eval (a ∘ lowerInitSub r_y) A₀'; let A10_r := eval (a ∘ lowerInitSub r_y) A₁_y10; let A11_r := eval (a ∘ lowerInitSub r_y) A₁_y11
    let a0L0 := eval (a ∘ lowerInitSub 0) a0; let b0L0 := eval (a ∘ lowerInitSub 0) b0
    let a0L1 := eval (a ∘ lowerInitSub 1) a0; let a1L1 := eval (a ∘ lowerInitSub 1) a1
    let b0L1 := eval (a ∘ lowerInitSub 1) b0; let b1L1 := eval (a ∘ lowerInitSub 1) b1
    let a0p0 := eval (upperProf P a 0) a0p; let a10_1 := eval (upperProf P a 1) a10; let a11_1 := eval (upperProf P a 1) a11
    let b10_1 := eval (upperProf P a 1) b10
    let A0_u := eval (upperProf P a r_y) A₀01; let A1_u := eval (upperProf P a r_y) A₁00
    have hcombo : -A0_u * A10_r * a0L0 * a0p0 * a10_1 * b0L0 * b0L1 * b10_1 * (a0L1 * b1L1 - a1L1 * b0L1) = 0 := by
      linear_combination
        a0p0 * b0L0 * a0L1 * (a10_1 * b0L1 * he2_1 + (-A0p_r * a11_1 * b0L1 + A10_r * a10_1 * b1L1 + A11_r * a10_1 * b0L1) * he2_0) +
        (A0_u * a0L0 * b0L1 + A1_u * a0L1 * b0L0) * (a10_1 * b0L1 * he1_3 - (A0p_r * a11_1 * b0L1 - A10_r * a10_1 * b1L1 - A11_r * a10_1 * b0L1) * he1_2)
    have hW1_0 : a0L1 * b1L1 - a1L1 * b0L1 = 0 := (mul_eq_zero.mp hcombo).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (neg_ne_zero.mpr haA001_r) haA10_r) haa0_0) haa0p_0) haa10_1) hab0_0) hab0_1) hab10_1)
    rw [eval_rename, pairWronskian, hB20_sp, hA001_sp]
    have hpB : pderiv y (b0 + X y * b1) = b1 := by
      rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar y B₂0),
        pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hB₂0_deg y))]; simp
    have hpA : pderiv y (a0 + X y * a1) = a1 := by
      rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar y A₀01),
        pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hA₀01_deg y))]; simp
    rw [hpB, hpA]; simp only [map_sub, map_add, map_mul]; dsimp only [a0L1, a1L1, b0L1, b1L1] at hW1_0; linear_combination hW1_0
  exact MvPolynomial.rename_injective _ (lowerInitSub_injective 1) (hW_ren.trans (map_zero _).symm)

end LeafBetaH2ClassAconstBranchIIbPart1Internal

end BranchIIbKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
