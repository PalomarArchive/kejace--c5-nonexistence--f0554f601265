module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart1

/-!
# Branch `(I-dead)`, Part 2: Direct-coordinate elimination, h12Alive_y2, and full-signature reductions

Sequential dependency part of `LeafBetaH2ClassAconstBranchIDead`.
Shared implementation helpers live in `LeafBetaH2ClassAconstBranchIDeadInternal`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section BranchIDead

variable {K : Type*} [Field K]

namespace LeafBetaH2ClassAconstBranchIDeadInternal

local instance : Nonempty NonTop4 := ⟨bSub⟩

/-- Direct-coordinate kill on `H₀ = {F(L₀) = 0}`: given `W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = W_{y₃}|_{y₀=0} = 0`,
irreducible `F ∣ topBSub P` with `vstar ∈ F.vars` avoiding `U₁` (`vstar.1 0 = false`),
`L₁, L₂, L₃, L₄` all having `¬ F(L₀) ∣ lowerA4 r` and `L₂, L₃, L₄` having `¬ F(L₀) ∣ W(L_r)`,
an upper `i₀ ∈ {2, 3, 4}` nondegenerate on `H₀`, and a direct coordinate `v : NonTop4` of `U₁`
whose vertex `p = ⟨Fin.insertNth 1 true v.1, hw⟩` satisfies `p.1 0 = true` and `p.1 i₀ = false`:
then `evalZeroVar (w3Sub 0) (wronskianSub P v) = 0`! -/
theorem direct_kill_on_y0_of_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    (hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0)
    (hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0)
    (hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0)
    {vstar : NonTop4} (hvF : vstar ∈ F.vars) (hv0 : vstar.1 0 = false)
    (hA_nd : ∀ r : Fin 5, r ≠ 0 → ¬ (rename (lowerInitSub 0) F ∣ lowerA4 (polyFn P) r))
    (hW_nd : ∀ r : Fin 5, r ≠ 0 → r ≠ 1 → ∀ h1r : (1 : Fin 5) ≠ r,
      ¬ (rename (lowerInitSub 0) F ∣ rename (lowerInitSub r) (wronskianSub P (w3Sub (dIdx5 r 1 h1r)))))
    {i₀ : Fin 5} (hi₀0 : i₀ ≠ 0) (_hi₀1 : i₀ ≠ 1)
    (hi₀_nd : ¬ (rename (lowerInitSub 0) F ∣ clearedUpperZero P i₀ 0 (topASub P)) ∨
              ¬ (rename (lowerInitSub 0) F ∣ clearedUpperZero P i₀ 0 (topBSub P)))
    (v : NonTop4) (hwv : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4)
    (hp0 : (⟨Fin.insertNth 1 true v.1, hwv⟩ : InitialVertex 4).1 0 = true)
    (hpi₀ : (⟨Fin.insertNth 1 true v.1, hwv⟩ : InitialVertex 4).1 i₀ = false) :
    evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
  classical
  have hMA := h.multiAffine
  have hBne := topBSub_ne_zero' h
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hFdeg : ∀ w, F.degreeOf w ≤ 1 := fun w ↦ (degreeOf_dvd_le hBne hF_dvd w).trans (hBdeg w)
  set F0 := rename (lowerInitSub 0) F
  set xstar := lowerInitSub 0 vstar
  have hF0_irr : Irreducible F0 := irreducible_rename_of_injective (lowerInitSub_injective 0) hF_irr
  have hF0_deg : F0.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 0) vstar).le.trans (hFdeg vstar)
  have hxF0 : xstar ∈ F0.vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective 0) F vstar).mpr hvF
  set F0₀ := evalZeroVar xstar F0
  set F0₁ := pderiv xstar F0
  let p : InitialVertex 4 := ⟨Fin.insertNth 1 true v.1, hwv⟩
  have hp_not_F0 : p ∉ F0.vars := fun hmem ↦ by
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) F hmem)
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) hw
    rw [lowerInitSub_bit_self 0 w, hp0] at hb
    exact (fun h ↦ Bool.noConfusion h) hb
  have hp_ne_xstar : p ≠ xstar := fun heq ↦ hp_not_F0 (heq ▸ hxF0)
  have hv_bit0 : vstar.1 (dIdx5 0 1 (by decide)) = false := by
    simpa [show dIdx5 0 1 (by decide) = (0 : Fin 4) by decide] using hv0
  have hW_all_y0 : ∀ j : Fin 4, j ≠ 0 → evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub j)) = 0 := by
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · exact hW1
    · exact hW2
    · exact hW3
  have hup10 : upSlot 1 0 = w3Sub 0 := by decide
  have hupi₀0 : upSlot i₀ 0 = w3Sub 0 :=
    (show ∀ j : Fin 5, j ≠ 0 → upSlot j 0 = w3Sub 0 by decide) i₀ hi₀0
  have hu1_not_both : evalZeroVar (upSlot 1 0) (topASub P) ≠ 0 ∨
      evalZeroVar (upSlot 1 0) (topBSub P) ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hX_A : X (upSlot 1 0) ∣ topASub P := ⟨pderiv (upSlot 1 0) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (upSlot 1 0)); rwa [hboth.1, add_zero] at h1⟩
    have hX_B : X (upSlot 1 0) ∣ topBSub P := ⟨pderiv (upSlot 1 0) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (upSlot 1 0)); rwa [hboth.2, add_zero] at h1⟩
    have hunit := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (upSlot 1 0)) hX_A hX_B
    obtain ⟨uinv, huinv⟩ := hunit.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  have hu1_nd : ¬ F0 ∣ clearedUpperZero P 1 0 (topASub P) ∨
      ¬ F0 ∣ clearedUpperZero P 1 0 (topBSub P) := by
    rcases hu1_not_both with hA0 | hB0
    · left
      exact not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (1 : Fin 5) ≠ 0)
        hvF hv_bit0 (fun r hr0 hr1 ↦ ⟨hA_nd r hr0, fun h1r ↦ hW_nd r hr0 hr1 h1r⟩) hAdeg hA0
    · right
      exact not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (1 : Fin 5) ≠ 0)
        hvF hv_bit0 (fun r hr0 hr1 ↦ ⟨hA_nd r hr0, fun h1r ↦ hW_nd r hr0 hr1 h1r⟩) hBdeg hB0
  have hnd_A : ∀ r : Fin 5, ¬ F0 ∣ lowerA4 (polyFn P) r := fun r ↦ by
    by_cases hr0 : r = 0
    · subst hr0; exact not_dvd_lowerA4_self h hF_irr hF_dvd 0
    · exact hA_nd r hr0
  let prodA : MvPolynomial (InitialVertex 4) K :=
    ∏ r : Fin 5, ratSubClear F0₀ F0₁ xstar ((lowerA4 (polyFn P) r).degreeOf xstar) (lowerA4 (polyFn P) r)
  have hprodA_ne : prodA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦
    ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxF0 (hnd_A r)
  have hcore : ∀ (Ri₀ Ru : MvPolynomial NonTop4 K),
      (Ri₀ = topASub P ∨ Ri₀ = topBSub P) → (Ru = topASub P ∨ Ru = topBSub P) →
      ¬ F0 ∣ clearedUpperZero P i₀ 0 Ri₀ → ¬ F0 ∣ clearedUpperZero P 1 0 Ru →
      evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
    intro Ri₀ Ru hRi₀ hRu hnd_i₀ hnd_u
    have hRi₀_deg : ∀ w, Ri₀.degreeOf w ≤ 1 := by rcases hRi₀ with rfl | rfl <;> assumption
    have hRu_deg : ∀ w, Ru.degreeOf w ≤ 1 := by rcases hRu with rfl | rfl <;> assumption
    let Ci₀ := ratSubClear F0₀ F0₁ xstar
      ((clearedUpperZero P i₀ 0 Ri₀).degreeOf xstar) (clearedUpperZero P i₀ 0 Ri₀)
    let Cu := ratSubClear F0₀ F0₁ xstar
      ((clearedUpperZero P 1 0 Ru).degreeOf xstar) (clearedUpperZero P 1 0 Ru)
    let G : MvPolynomial (InitialVertex 4) K := prodA * Ci₀ * Cu
    have hG_ne : G ≠ 0 :=
      mul_ne_zero (mul_ne_zero hprodA_ne
        (ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxF0 hnd_i₀))
        (ratSubClear_ne_zero_of_not_dvd hF0_irr hF0_deg hxF0 hnd_u)
    have hG_extract (b : InitialData 4 K) (hbG : eval b G ≠ 0) (hbF0₁ : eval b F0₁ ≠ 0) :
        let b' := update b xstar (-eval b F0₀ / eval b F0₁)
        (∀ r : Fin 5, eval b' (lowerA4 (polyFn P) r) ≠ 0) ∧
        eval (update (uProf P b' i₀) (upSlot i₀ 0) 0) Ri₀ ≠ 0 ∧
        eval (update (uProf P b' 1) (upSlot 1 0) 0) Ru ≠ 0 := by
      have hbG' := hbG; dsimp only [G, prodA] at hbG'; simp only [map_mul, map_prod] at hbG'
      have hAall : ∀ r : Fin 5, eval (update b xstar (-eval b F0₀ / eval b F0₁)) (lowerA4 (polyFn P) r) ≠ 0 := by
        intro r
        have h1 := Finset.prod_ne_zero_iff.mp
          (left_ne_zero_of_mul (left_ne_zero_of_mul hbG')) r (Finset.mem_univ r)
        rw [eval_ratSubClear F0₀ F0₁ xstar le_rfl b hbF0₁] at h1
        exact right_ne_zero_of_mul h1
      have hCi₀ : eval (update (uProf P (update b xstar (-eval b F0₀ / eval b F0₁)) i₀) (upSlot i₀ 0) 0) Ri₀ ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hbG')
        rw [eval_ratSubClear F0₀ F0₁ xstar le_rfl b hbF0₁,
          eval_clearedUpperZero hi₀0.symm hRi₀_deg _ (fun k _ _ ↦ hAall k)] at h1
        exact right_ne_zero_of_mul (right_ne_zero_of_mul h1)
      have hCu : eval (update (uProf P (update b xstar (-eval b F0₀ / eval b F0₁)) 1) (upSlot 1 0) 0) Ru ≠ 0 := by
        have h1 := right_ne_zero_of_mul hbG'
        rw [eval_ratSubClear F0₀ F0₁ xstar le_rfl b hbF0₁,
          eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hRu_deg _ (fun k _ _ ↦ hAall k)] at h1
        exact right_ne_zero_of_mul (right_ne_zero_of_mul h1)
      exact ⟨hAall, hCi₀, hCu⟩
    rw [← hup10]
    refine eq_zero_of_eval_upperZero_on_F h hF_irr hF_dvd (by decide : (1 : Fin 5) ≠ 0)
      hvF hv_bit0 (fun r hr0 hr1 ↦ ⟨hA_nd r hr0, fun h1r ↦ hW_nd r hr0 hr1 h1r⟩) hG_ne fun a haG hF0₁ _ ↦ ?_
    set a' := update a xstar (-eval a F0₀ / eval a F0₁)
    obtain ⟨hAall, hRi₀_ne, _⟩ := hG_extract a haG hF0₁
    have hZ0_eq : lowerZ P id a' 0 = 0 := by
      have hFm0 : eval a' F0 = 0 := eval_ratSub_self hF0_deg a hF0₁
      obtain ⟨q, hq⟩ := hF_dvd
      have hB0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
        rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul]
        change eval a' F0 * eval a' (rename (lowerInitSub 0) q) = 0
        rw [hFm0, zero_mul]
      unfold lowerZ; simp only [Function.comp_id]; rw [hB0, neg_zero, zero_div]
    have huProf_i₀_z : uProf P a' i₀ (upSlot i₀ 0) = 0 := by
      rw [uProf_upSlot P a' hi₀0.symm, hZ0_eq]
    have huProf_1_z : uProf P a' 1 (upSlot 1 0) = 0 := by
      rw [uProf_upSlot P a' (by decide : (0 : Fin 5) ≠ 1), hZ0_eq]
    let toUniP (R : MvPolynomial (InitialVertex 4) K) : Polynomial K :=
      aeval (fun w ↦ if w = p then Polynomial.X else Polynomial.C (a w)) R
    have hev_toUniP (R : MvPolynomial (InitialVertex 4) K) (t : K) :
        (toUniP R).eval t = eval (update a p t) R := by
      dsimp only [toUniP]
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
        by_cases hw : w = p
        · subst hw; simp
        · simp [hw]
    have hqG_ne : toUniP G * (Polynomial.X - Polynomial.C (a p)) ≠ 0 := by
      refine mul_ne_zero (fun h0 ↦ haG ?_) (Polynomial.X_sub_C_ne_zero _)
      have hev := congrArg (Polynomial.eval (a p)) h0
      rw [Polynomial.eval_zero, hev_toUniP, update_eq_self] at hev; exact hev
    obtain ⟨t, ht_ne⟩ : ∃ t : K, (toUniP G * (Polynomial.X - Polynomial.C (a p))).eval t ≠ 0 := by
      by_contra hall; push Not at hall
      exact hqG_ne (Polynomial.funext fun t ↦ by rw [Polynomial.eval_zero]; exact hall t)
    rw [Polynomial.eval_mul, hev_toUniP, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht_ne
    have htG : eval (update a p t) G ≠ 0 := left_ne_zero_of_mul ht_ne
    have ht_diff : t ≠ a p := sub_ne_zero.mp (right_ne_zero_of_mul ht_ne)
    have hF0₀_p : eval (update a p t) F0₀ = eval a F0₀ :=
      eval_congr_vars fun w hw ↦
        (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp_not_F0 (vars_evalZeroVar_subset xstar F0 hw))
    have hF0₁_p : eval (update a p t) F0₁ = eval a F0₁ :=
      eval_congr_vars fun w hw ↦
        (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp_not_F0 (vars_pderiv_subset xstar F0 hw))
    have ha''_eq : update (update a p t) xstar
        (-eval (update a p t) F0₀ / eval (update a p t) F0₁) = update a' p t := by
      rw [hF0₀_p, hF0₁_p, update_comm hp_ne_xstar]
    set a'' := update a' p t
    obtain ⟨hAall'', hRi₀_ne'', hRu_ne''⟩ := hG_extract (update a p t) htG (hF0₁_p.symm ▸ hF0₁)
    rw [ha''_eq] at hAall'' hRi₀_ne'' hRu_ne''
    have hZ0''_eq : lowerZ P id a'' 0 = 0 := by
      have hFm0 : eval a'' F0 = 0 := by
        rw [← ha''_eq]; exact eval_ratSub_self hF0_deg (update a p t) (hF0₁_p.symm ▸ hF0₁)
      obtain ⟨q, hq⟩ := hF_dvd
      have hB0 : eval a'' (lowerB4 (polyFn P) 0) = 0 := by
        rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul]
        change eval a'' F0 * eval a'' (rename (lowerInitSub 0) q) = 0
        rw [hFm0, zero_mul]
      unfold lowerZ; simp only [Function.comp_id]; rw [hB0, neg_zero, zero_div]
    have huProf_i₀_z'' : uProf P a'' i₀ (upSlot i₀ 0) = 0 := by
      rw [uProf_upSlot P a'' hi₀0.symm, hZ0''_eq]
    have huProf_1_z'' : uProf P a'' 1 (upSlot 1 0) = 0 := by
      rw [uProf_upSlot P a'' (by decide : (0 : Fin 5) ≠ 1), hZ0''_eq]
    -- `U_{i₀}` is constant wrt `p` (all its non-`y₀` slots are dead and `p` is not a direct coord of `U_{i₀}`!).
    have hi₀_const :
        eval (uProf P a' i₀) (topASub P) * eval (uProf P a'' i₀) (topBSub P) =
          eval (uProf P a'' i₀) (topASub P) * eval (uProf P a' i₀) (topBSub P) := by
      refine cross_eq_of_dead_diff_on_zeroSlot hMA 0
        (by rw [← hupi₀0, huProf_i₀_z]) (by rw [← hupi₀0, huProf_i₀_z'']) fun s hs_diff ↦ ?_
      have hupd := uProf_update_of_bit_false hMA a' i₀ p hpi₀ t s
      by_cases hw : Cube.weight (Fin.insertNth i₀ true s.1) < 4
      · rw [dite_eq_left hw] at hupd; exact absurd hupd.symm hs_diff
      · obtain ⟨heq, hki₀⟩ := eq_upSlot_of_not_lt i₀ s hw
        set k := missCoord (Fin.insertNth i₀ true s.1)
        by_cases hk0 : k = 0
        · exfalso; apply hs_diff; rw [heq, hk0, huProf_i₀_z, huProf_i₀_z'']
        · rw [heq, upSlot_eq_w3Sub_dIdx5 i₀ k hki₀]
          have hdne : dIdx5 i₀ k hki₀ ≠ 0 := fun h0 ↦ hk0 (by
            have h1 : upSlot i₀ k = upSlot i₀ 0 := by
              rw [upSlot_eq_w3Sub_dIdx5 i₀ k hki₀, h0, hupi₀0]
            exact upSlot_injective i₀ hki₀ hi₀0.symm h1)
          exact hW_all_y0 (dIdx5 i₀ k hki₀) hdne
    have hcr' := cross_uProf h a' hAall i₀ 1
    have hcr'' := cross_uProf h a'' hAall'' i₀ 1
    have hRi₀_ne' : eval (uProf P a' i₀) Ri₀ ≠ 0 := by
      have hupd : update (uProf P a' i₀) (upSlot i₀ 0) 0 = uProf P a' i₀ := by rw [← huProf_i₀_z, update_eq_self]
      rwa [hupd] at hRi₀_ne
    have hRi₀_ne''_clean : eval (uProf P a'' i₀) Ri₀ ≠ 0 := by
      have hupd : update (uProf P a'' i₀) (upSlot i₀ 0) 0 = uProf P a'' i₀ := by rw [← huProf_i₀_z'', update_eq_self]
      rwa [hupd] at hRi₀_ne''
    have hu1_const :
        eval (uProf P a' 1) (topASub P) * eval (uProf P a'' 1) (topBSub P) =
          eval (uProf P a'' 1) (topASub P) * eval (uProf P a' 1) (topBSub P) := by
      rcases hRi₀ with rfl | rfl
      · have hmul : eval (uProf P a' i₀) (topASub P) * eval (uProf P a'' i₀) (topASub P) *
            (eval (uProf P a' 1) (topASub P) * eval (uProf P a'' 1) (topBSub P) -
             eval (uProf P a'' 1) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
          linear_combination
            eval (uProf P a' i₀) (topASub P) * eval (uProf P a' 1) (topASub P) * hcr''
            - eval (uProf P a'' i₀) (topASub P) * eval (uProf P a'' 1) (topASub P) * hcr'
            + eval (uProf P a' 1) (topASub P) * eval (uProf P a'' 1) (topASub P) * hi₀_const
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hRi₀_ne' hRi₀_ne''_clean))
      · have hmul : eval (uProf P a' i₀) (topBSub P) * eval (uProf P a'' i₀) (topBSub P) *
            (eval (uProf P a' 1) (topASub P) * eval (uProf P a'' 1) (topBSub P) -
             eval (uProf P a'' 1) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
          linear_combination
            -eval (uProf P a'' i₀) (topBSub P) * eval (uProf P a'' 1) (topBSub P) * hcr'
            + eval (uProf P a' i₀) (topBSub P) * eval (uProf P a' 1) (topBSub P) * hcr''
            + eval (uProf P a' 1) (topBSub P) * eval (uProf P a'' 1) (topBSub P) * hi₀_const
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hRi₀_ne' hRi₀_ne''_clean))
    -- In `U₁`, `uProf P a'' 1` differs from `g_mid := update (uProf P a' 1) v t` ONLY at `y₁, y₂, y₃` (all dead!).
    let g_mid := update (uProf P a' 1) v t
    have hv_ne_y0 : v ≠ upSlot 1 0 := fun h1 ↦ not_lt_upSlot (by decide : (0 : Fin 5) ≠ 1) (h1 ▸ hwv)
    have hmid_z : g_mid (upSlot 1 0) = 0 := by dsimp only [g_mid]; rw [update_of_ne hv_ne_y0.symm, huProf_1_z]
    have hmid_const :
        eval g_mid (topASub P) * eval (uProf P a'' 1) (topBSub P) =
          eval (uProf P a'' 1) (topASub P) * eval g_mid (topBSub P) := by
      refine cross_eq_of_dead_diff_on_zeroSlot hMA 0
        (by rw [← hup10, hmid_z]) (by rw [← hup10, huProf_1_z'']) fun s hs_diff ↦ ?_
      by_cases hsv : s = v
      · exfalso; apply hs_diff; subst hsv
        dsimp only [g_mid]; rw [update_self, uProf_of_lt P a'' 1 s hwv]; dsimp only [a'']; rw [update_self]
      · dsimp only [g_mid] at hs_diff; rw [update_of_ne hsv] at hs_diff
        by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true s.1) < 4
        · exfalso; apply hs_diff
          rw [uProf_of_lt P a' 1 s hw, uProf_of_lt P a'' 1 s hw]
          have hne_p : (⟨Fin.insertNth 1 true s.1, hw⟩ : InitialVertex 4) ≠ p := fun heq ↦
            hsv (Subtype.ext (by
              have h1 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 1 x.1) heq
              simpa [p, Fin.removeNth_insertNth] using h1))
          exact (update_of_ne hne_p t a').symm
        · obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 s hw
          set k := missCoord (Fin.insertNth 1 true s.1)
          by_cases hk0 : k = 0
          · exfalso; apply hs_diff; rw [heq, hk0, huProf_1_z, huProf_1_z'']
          · rw [heq, upSlot_eq_w3Sub_dIdx5 1 k hk1]
            have hdne : dIdx5 1 k hk1 ≠ 0 := fun h0 ↦ hk0 (by
              have h1 : upSlot 1 k = upSlot 1 0 := by
                rw [upSlot_eq_w3Sub_dIdx5 1 k hk1, h0, hup10]
              exact upSlot_injective 1 hk1 (by decide) h1)
            exact hW_all_y0 (dIdx5 1 k hk1) hdne
    have hRu_ne''_clean : eval (uProf P a'' 1) Ru ≠ 0 := by
      have hupd : update (uProf P a'' 1) (upSlot 1 0) 0 = uProf P a'' 1 := by rw [← huProf_1_z'', update_eq_self]
      rwa [hupd] at hRu_ne''
    have hdiff_zero :
        eval (uProf P a' 1) (topASub P) * eval g_mid (topBSub P) -
          eval g_mid (topASub P) * eval (uProf P a' 1) (topBSub P) = 0 := by
      rcases hRu with rfl | rfl
      · have hmul : eval (uProf P a'' 1) (topASub P) *
            (eval (uProf P a' 1) (topASub P) * eval g_mid (topBSub P) -
             eval g_mid (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
          linear_combination
            eval g_mid (topASub P) * hu1_const - eval (uProf P a' 1) (topASub P) * hmid_const
        exact (mul_eq_zero.mp hmul).resolve_left hRu_ne''_clean
      · have hmul : eval (uProf P a'' 1) (topBSub P) *
            (eval (uProf P a' 1) (topASub P) * eval g_mid (topBSub P) -
             eval g_mid (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
          linear_combination
            eval g_mid (topBSub P) * hu1_const - eval (uProf P a' 1) (topBSub P) * hmid_const
        exact (mul_eq_zero.mp hmul).resolve_left hRu_ne''_clean
    have h2pt := eval_wronskianSub_two_point_diff' hMA v (uProf P a' 1) t (a' p)
    have hself : update (uProf P a' 1) v (a' p) = uProf P a' 1 := by
      rw [show a' p = uProf P a' 1 v from (uProf_of_lt P a' 1 v hwv).symm, update_eq_self]
    rw [hself] at h2pt
    have hap : a' p = a p := update_of_ne hp_ne_xstar _ a
    rw [hap] at h2pt
    have hW0 : (t - a p) * eval (uProf P a' 1) (wronskianSub P v) = 0 := by
      change _ = eval g_mid (topASub P) * eval (uProf P a' 1) (topBSub P) -
        eval (uProf P a' 1) (topASub P) * eval g_mid (topBSub P) at h2pt
      linear_combination h2pt - hdiff_zero
    have hW_u := (mul_eq_zero.mp hW0).resolve_left (sub_ne_zero.mpr ht_diff)
    exact eval_update_zero_eq_zero huProf_1_z hW_u
  rcases hi₀_nd with hA_i₀ | hB_i₀ <;> rcases hu1_nd with hA_u | hB_u
  · exact hcore _ _ (Or.inl rfl) (Or.inl rfl) hA_i₀ hA_u
  · exact hcore _ _ (Or.inl rfl) (Or.inr rfl) hA_i₀ hB_u
  · exact hcore _ _ (Or.inr rfl) (Or.inl rfl) hB_i₀ hA_u
  · exact hcore _ _ (Or.inr rfl) (Or.inr rfl) hB_i₀ hB_u

/-- On `φ₁` (`Z₀ = Z₁ = 0`, `U₀` and `U₁` both free with `y₀ = 0`), knowing
`W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = W_{y₃}|_{y₀=0} = 0` immediately kills `W_v|_{y₀=0} = 0`
for all 7 direct coordinates `v` with `v.1 0 = false` (`v ≠ w3Sub 0`), WITHOUT needing `¬ Λ₂₃(0)`! -/
theorem phi1_direct_kill_bit0_false [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0)
    (hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0)
    (hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0)
    (v : NonTop4) (hv0 : v.1 0 = false) (hv_ne : v ≠ w3Sub 0) :
    evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hA23 : rename pairCollapse23 (topASub P) ≠ 0 :=
    pair_topASub_ne_zero_of_pairAlive hMA (by decide) (pairAlive_y0 h)
  have hA_all : ∀ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
    by_cases hm : m.val < 2
    · exact phi1_lowerA_ne_zero_S hMA hAs1 m hm
    · exact phi1_lowerA_ne_zero_P hMA hA23 m (by omega)
  have hB0 : rename phi1Collapse5 (lowerB4 (polyFn P) 0) = 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    exact eval_rename_eq_zero_of_fac (phi1_lower_facS 0 (by decide)) hBs1
  have hB1 : rename phi1Collapse5 (lowerB4 (polyFn P) 1) = 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    exact eval_rename_eq_zero_of_fac (phi1_lower_facS 1 (by decide)) hBs1
  have hwv : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 := by
    revert v hv0 hv_ne; decide
  let p : InitialVertex 4 := ⟨Fin.insertNth 0 true v.1, hwv⟩
  have hp_fix : ∀ x : InitialVertex 4, phi1Collapse5 x = p ↔ x = p := by
    revert v hv0 hv_ne; decide
  have hp_bit1 : p.1 1 = false := by
    revert v hv0 hv_ne; decide
  have hW_all_y0 : ∀ j : Fin 4, j ≠ 0 → evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub j)) = 0 := by
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · exact hW1
    · exact hW2
    · exact hW3
  -- Helper: on `φ₁`, `U₀` and `U₁` are both free with `y₀ = 0`, and `L₂, L₃, L₄` are on `H₂₃`
  -- with alive slots `y₀` (`edgeY5 0 2, edgeY5 0 3, edgeY5 0 4`) and `y₁` (`edgeY5 1 2, edgeY5 1 3, edgeY5 1 4`).
  -- Since `A|_{y₀=0}` and `B|_{y₀=0}` are not both 0, `U₀` and `U₁` are nondegenerate on `φ₁`!
  have hnot_both : evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∨
      evalZeroVar (w3Sub 0) (topBSub P) ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hX_A : X (w3Sub 0) ∣ topASub P := ⟨pderiv (w3Sub 0) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0)); rwa [hboth.1, add_zero] at h1⟩
    have hX_B : X (w3Sub 0) ∣ topBSub P := ⟨pderiv (w3Sub 0) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0)); rwa [hboth.2, add_zero] at h1⟩
    have hunit := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (w3Sub 0)) hX_A hX_B
    obtain ⟨uinv, huinv⟩ := hunit.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  have hcore : ∀ R : MvPolynomial NonTop4 K, (R = topASub P ∨ R = topBSub P) →
      evalZeroVar (w3Sub 0) R ≠ 0 → evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
    intro R hR hR0
    have hRdeg : ∀ w, R.degreeOf w ≤ 1 := by rcases hR with rfl | rfl <;> assumption
    have hZ0 (b : InitialData 4 K) : lowerZ P phi1Collapse5 b 0 = 0 := by
      have h1 := congrArg (MvPolynomial.eval b) hB0
      rw [map_zero, eval_rename] at h1
      unfold lowerZ; rw [h1, neg_zero, zero_div]
    have hZ1 (b : InitialData 4 K) : lowerZ P phi1Collapse5 b 1 = 0 := by
      have h1 := congrArg (MvPolynomial.eval b) hB1
      rw [map_zero, eval_rename] at h1
      unfold lowerZ; rw [h1, neg_zero, zero_div]
    have hup01 : upSlot 0 1 = w3Sub 0 := by decide
    have hup10 : upSlot 1 0 = w3Sub 0 := by decide
    have hprof1_z (b : InitialData 4 K) : collapseUpperProf P phi1Collapse5 b 1 (w3Sub 0) = 0 := by
      rw [← hup10]; unfold collapseUpperProf
      rw [dite_eq_right (not_lt_upSlot (by decide : (0 : Fin 5) ≠ 1)),
        missCoord_upSlot (by decide : (0 : Fin 5) ≠ 1)]
      exact hZ0 b
    have hprof0_z (b : InitialData 4 K) : collapseUpperProf P phi1Collapse5 b 0 (w3Sub 0) = 0 := by
      rw [← hup01]; unfold collapseUpperProf
      rw [dite_eq_right (not_lt_upSlot (by decide : (1 : Fin 5) ≠ 0)),
        missCoord_upSlot (by decide : (1 : Fin 5) ≠ 0)]
      exact hZ1 b
    -- Sweep helper on `φ₁` for `U₀` (using `pairAlive_y0`) and `U₁` (using `pairAlive_y1`):
    have hsweep_u0 (Q : MvPolynomial NonTop4 K) (G : MvPolynomial (InitialVertex 4) K) (hG : G ≠ 0)
        (hQ : ∀ a : InitialData 4 K, eval a G ≠ 0 →
          eval (collapseUpperProf P phi1Collapse5 a 0) Q = 0) :
        evalZeroVar (w3Sub 0) Q = 0 := by
      suffices h0 : rename id (evalZeroVar (w3Sub 0) Q) = 0 by simpa [MvPolynomial.rename_id] using h0
      set k0 : Fin 3 → Fin 5 := ![2, 3, 4]
      set v0 : Fin 3 → InitialVertex 4 := ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
      have hNC0 (j : Fin 3) : lowerNC P phi1Collapse5 (k0 j) (v0 j) 0 1 ≠ 0 := by
        have hiff : ∀ (j : Fin 3) (u : NonTop4), phi1Collapse5 (lowerInitSub (k0 j) u) = v0 j ↔ u = w3Sub 0 := by decide
        rw [lowerNC_eq hMA phi1Collapse5 (k0 j) (v0 j) (w3Sub 0) (hiff j) 0 1]
        refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
        fin_cases j
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y0 h)
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y0 h)
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y0 h)
      have hM0 : G * (∏ j : Fin 3, rename phi1Collapse5 (lowerA4 (polyFn P) (k0 j))) *
          (∏ j : Fin 3, lowerNC P phi1Collapse5 (k0 j) (v0 j) ((fun _ ↦ 0 : Fin 3 → K) j) ((fun _ ↦ 1 : Fin 3 → K) j)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hG (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_all (k0 j)))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC0 j)
      refine rename_eq_zero_of_sweepN_collapse hMA phi1Collapse5 0 k0 (by decide) (by decide) v0
        (by decide) (by decide) id (by decide) (fun _ _ ↦ rfl) G (fun _ ↦ 0) (fun _ ↦ 1) hM0 _ ?_ ?_
      · intro m hm hmk g c
        have hm1 : m = 1 := by
          fin_cases m <;> first | rfl | exact absurd rfl hm | exact absurd rfl (hmk 0) | exact absurd rfl (hmk 1) | exact absurd rfl (hmk 2)
        subst hm1; rw [hup01]; exact eval_update_evalZeroVar _ _ g c
      · intro a ha _
        have hupd : update (collapseUpperProf P phi1Collapse5 a 0) (w3Sub 0) 0 = collapseUpperProf P phi1Collapse5 a 0 := by
          rw [← hprof0_z a, update_eq_self]
        rw [eval_evalZeroVar, hupd]
        exact hQ a ha
    have hsweep_u1 (Q : MvPolynomial NonTop4 K) (G : MvPolynomial (InitialVertex 4) K) (hG : G ≠ 0)
        (hQ : ∀ a : InitialData 4 K, eval a G ≠ 0 →
          eval (collapseUpperProf P phi1Collapse5 a 1) Q = 0) :
        evalZeroVar (w3Sub 0) Q = 0 := by
      suffices h0 : rename id (evalZeroVar (w3Sub 0) Q) = 0 by simpa [MvPolynomial.rename_id] using h0
      set k1 : Fin 3 → Fin 5 := ![2, 3, 4]
      set v1 : Fin 3 → InitialVertex 4 := ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
      have hNC1 (j : Fin 3) : lowerNC P phi1Collapse5 (k1 j) (v1 j) 0 1 ≠ 0 := by
        have hiff : ∀ (j : Fin 3) (u : NonTop4), phi1Collapse5 (lowerInitSub (k1 j) u) = v1 j ↔ u = w3Sub 1 := by decide
        rw [lowerNC_eq hMA phi1Collapse5 (k1 j) (v1 j) (w3Sub 1) (hiff j) 0 1]
        refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
        fin_cases j
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y1 h)
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y1 h)
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y1 h)
      have hM1 : G * (∏ j : Fin 3, rename phi1Collapse5 (lowerA4 (polyFn P) (k1 j))) *
          (∏ j : Fin 3, lowerNC P phi1Collapse5 (k1 j) (v1 j) ((fun _ ↦ 0 : Fin 3 → K) j) ((fun _ ↦ 1 : Fin 3 → K) j)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hG (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_all (k1 j)))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC1 j)
      refine rename_eq_zero_of_sweepN_collapse hMA phi1Collapse5 1 k1 (by decide) (by decide) v1
        (by decide) (by decide) id (by decide) (fun _ _ ↦ rfl) G (fun _ ↦ 0) (fun _ ↦ 1) hM1 _ ?_ ?_
      · intro m hm hmk g c
        have hm0 : m = 0 := by
          fin_cases m <;> first | rfl | exact absurd rfl hm | exact absurd rfl (hmk 0) | exact absurd rfl (hmk 1) | exact absurd rfl (hmk 2)
        subst hm0; rw [hup10]; exact eval_update_evalZeroVar _ _ g c
      · intro a ha _
        have hupd : update (collapseUpperProf P phi1Collapse5 a 1) (w3Sub 0) 0 = collapseUpperProf P phi1Collapse5 a 1 := by
          rw [← hprof1_z a, update_eq_self]
        rw [eval_evalZeroVar, hupd]
        exact hQ a ha
    have hcl0_ne : clearedCollapseUpper P phi1Collapse5 0 R ≠ 0 := by
      intro h0
      apply hR0
      refine hsweep_u0 R (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_all m) fun a ha ↦ ?_
      have hlow : ∀ m : Fin 5, eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
        rw [map_prod] at ha
        have h1 := Finset.prod_ne_zero_iff.mp ha m (Finset.mem_univ m)
        rwa [eval_rename] at h1
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_clearedCollapseUpper_erase phi1Collapse5 0 R hRdeg a (fun k _ ↦ hlow k)] at hev
      exact (mul_eq_zero.mp hev).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlow k)
    have hcl1_ne : clearedCollapseUpper P phi1Collapse5 1 R ≠ 0 := by
      intro h0
      apply hR0
      refine hsweep_u1 R (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m))
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_all m) fun a ha ↦ ?_
      have hlow : ∀ m : Fin 5, eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
        rw [map_prod] at ha
        have h1 := Finset.prod_ne_zero_iff.mp ha m (Finset.mem_univ m)
        rwa [eval_rename] at h1
      have hev := congrArg (MvPolynomial.eval a) h0
      rw [map_zero, eval_clearedCollapseUpper_erase phi1Collapse5 1 R hRdeg a (fun k _ ↦ hlow k)] at hev
      exact (mul_eq_zero.mp hev).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlow k)
    let G : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)) *
        clearedCollapseUpper P phi1Collapse5 0 R * clearedCollapseUpper P phi1Collapse5 1 R
    have hG_ne : G ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_all m) hcl0_ne) hcl1_ne
    refine hsweep_u0 (wronskianSub P v) G hG_ne fun a haG ↦ ?_
    have haG' := haG; dsimp only [G] at haG'; simp only [map_mul, map_prod] at haG'
    have hAall : ∀ m : Fin 5, eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul haG')) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have hR1_ne : eval (collapseUpperProf P phi1Collapse5 a 1) R ≠ 0 := by
      have h1 := right_ne_zero_of_mul haG'
      rw [eval_clearedCollapseUpper_erase phi1Collapse5 1 R hRdeg a (fun k _ ↦ hAall k)] at h1
      exact right_ne_zero_of_mul h1
    have hR0_ne : eval (collapseUpperProf P phi1Collapse5 a 0) R ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul haG')
      rw [eval_clearedCollapseUpper_erase phi1Collapse5 0 R hRdeg a (fun k _ ↦ hAall k)] at h1
      exact right_ne_zero_of_mul h1
    -- Pick `t ≠ a p` with `eval (update a p t) G ≠ 0`!
    let toUniP (S : MvPolynomial (InitialVertex 4) K) : Polynomial K :=
      aeval (fun w ↦ if w = p then Polynomial.X else Polynomial.C (a w)) S
    have hev_toUniP (S : MvPolynomial (InitialVertex 4) K) (t : K) :
        (toUniP S).eval t = eval (update a p t) S := by
      dsimp only [toUniP]
      induction S using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
        by_cases hw : w = p
        · subst hw; simp
        · simp [hw]
    have hqG_ne : toUniP G * (Polynomial.X - Polynomial.C (a p)) ≠ 0 := by
      refine mul_ne_zero (fun h0 ↦ haG ?_) (Polynomial.X_sub_C_ne_zero _)
      have hev := congrArg (Polynomial.eval (a p)) h0
      rw [Polynomial.eval_zero, hev_toUniP, update_eq_self] at hev; exact hev
    obtain ⟨t, ht_ne⟩ : ∃ t : K, (toUniP G * (Polynomial.X - Polynomial.C (a p))).eval t ≠ 0 := by
      by_contra hall; push Not at hall
      exact hqG_ne (Polynomial.funext fun t ↦ by rw [Polynomial.eval_zero]; exact hall t)
    rw [Polynomial.eval_mul, hev_toUniP, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at ht_ne
    have htG : eval (update a p t) G ≠ 0 := left_ne_zero_of_mul ht_ne
    have ht_diff : t ≠ a p := sub_ne_zero.mp (right_ne_zero_of_mul ht_ne)
    set a' := update a p t
    have htG' := htG; dsimp only [G] at htG'; simp only [map_mul, map_prod] at htG'
    have hAall' : ∀ m : Fin 5, eval (a' ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := fun m ↦ by
      have h1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul htG')) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have hR1_ne' : eval (collapseUpperProf P phi1Collapse5 a' 1) R ≠ 0 := by
      have h1 := right_ne_zero_of_mul htG'
      rw [eval_clearedCollapseUpper_erase phi1Collapse5 1 R hRdeg a' (fun k _ ↦ hAall' k)] at h1
      exact right_ne_zero_of_mul h1
    have hR0_ne' : eval (collapseUpperProf P phi1Collapse5 a' 0) R ≠ 0 := by
      have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul htG')
      rw [eval_clearedCollapseUpper_erase phi1Collapse5 0 R hRdeg a' (fun k _ ↦ hAall' k)] at h1
      exact right_ne_zero_of_mul h1
    -- `U₁` is constant wrt `p` (all its direct coords differ from `p`, and `y₁, y₂, y₃` are dead at `y₀ = 0`).
    have hu1_const :
        eval (collapseUpperProf P phi1Collapse5 a 1) (topASub P) *
          eval (collapseUpperProf P phi1Collapse5 a' 1) (topBSub P) =
        eval (collapseUpperProf P phi1Collapse5 a' 1) (topASub P) *
          eval (collapseUpperProf P phi1Collapse5 a 1) (topBSub P) := by
      refine cross_eq_of_dead_diff_on_zeroSlot hMA 0 (hprof1_z a) (hprof1_z a') fun s hs_diff ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true s.1) < 4
      · exfalso; apply hs_diff
        simp only [collapseUpperProf, dite_eq_left hw]
        have hne : phi1Collapse5 ⟨Fin.insertNth 1 true s.1, hw⟩ ≠ p := fun heq ↦ by
          have hx := (hp_fix _).mp heq
          have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) hx
          simp only [Fin.insertNth_apply_same] at hb
          rw [hp_bit1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
        exact (update_of_ne hne t a).symm
      · obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 s hw
        set k := missCoord (Fin.insertNth 1 true s.1)
        by_cases hk0 : k = 0
        · exfalso; apply hs_diff; rw [heq, hk0, hup10, hprof1_z a, hprof1_z a']
        · rw [heq, upSlot_eq_w3Sub_dIdx5 1 k hk1]
          have hdne : dIdx5 1 k hk1 ≠ 0 := fun h0 ↦ hk0 (by
            have h1 : upSlot 1 k = upSlot 1 0 := by rw [upSlot_eq_w3Sub_dIdx5 1 k hk1, h0, hup10]
            exact upSlot_injective 1 hk1 (by decide) h1)
          exact hW_all_y0 (dIdx5 1 k hk1) hdne
    have hcr : eval (collapseUpperProf P phi1Collapse5 a 1) (topASub P) *
        eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P) =
        eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) *
        eval (collapseUpperProf P phi1Collapse5 a 1) (topBSub P) := by
      have hc := cross_collapseUpperProf h phi1Collapse5 a 1 0 hAall
      linear_combination -hc
    have hcr' : eval (collapseUpperProf P phi1Collapse5 a' 1) (topASub P) *
        eval (collapseUpperProf P phi1Collapse5 a' 0) (topBSub P) =
        eval (collapseUpperProf P phi1Collapse5 a' 0) (topASub P) *
        eval (collapseUpperProf P phi1Collapse5 a' 1) (topBSub P) := by
      have hc := cross_collapseUpperProf h phi1Collapse5 a' 1 0 hAall'
      linear_combination -hc
    have hu0_const :
        eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) *
          eval (collapseUpperProf P phi1Collapse5 a' 0) (topBSub P) =
        eval (collapseUpperProf P phi1Collapse5 a' 0) (topASub P) *
          eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P) := by
      rcases hR with rfl | rfl
      · have hmul : eval (collapseUpperProf P phi1Collapse5 a 1) (topASub P) *
            eval (collapseUpperProf P phi1Collapse5 a' 1) (topASub P) *
            (eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) *
              eval (collapseUpperProf P phi1Collapse5 a' 0) (topBSub P) -
             eval (collapseUpperProf P phi1Collapse5 a' 0) (topASub P) *
              eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P)) = 0 := by
          linear_combination
            eval (collapseUpperProf P phi1Collapse5 a 1) (topASub P) *
              eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) * hcr'
            - eval (collapseUpperProf P phi1Collapse5 a' 1) (topASub P) *
              eval (collapseUpperProf P phi1Collapse5 a' 0) (topASub P) * hcr
            + eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) *
              eval (collapseUpperProf P phi1Collapse5 a' 0) (topASub P) * hu1_const
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hR1_ne hR1_ne'))
      · have hmul : eval (collapseUpperProf P phi1Collapse5 a 1) (topBSub P) *
            eval (collapseUpperProf P phi1Collapse5 a' 1) (topBSub P) *
            (eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) *
              eval (collapseUpperProf P phi1Collapse5 a' 0) (topBSub P) -
             eval (collapseUpperProf P phi1Collapse5 a' 0) (topASub P) *
              eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P)) = 0 := by
          linear_combination
            -eval (collapseUpperProf P phi1Collapse5 a' 1) (topBSub P) *
              eval (collapseUpperProf P phi1Collapse5 a' 0) (topBSub P) * hcr
            + eval (collapseUpperProf P phi1Collapse5 a 1) (topBSub P) *
              eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P) * hcr'
            + eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P) *
              eval (collapseUpperProf P phi1Collapse5 a' 0) (topBSub P) * hu1_const
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hR1_ne hR1_ne'))
    let g_mid := update (collapseUpperProf P phi1Collapse5 a 0) v t
    have hmid_const :
        eval g_mid (topASub P) * eval (collapseUpperProf P phi1Collapse5 a' 0) (topBSub P) =
          eval (collapseUpperProf P phi1Collapse5 a' 0) (topASub P) * eval g_mid (topBSub P) := by
      refine cross_eq_of_dead_diff_on_zeroSlot hMA 0
        (by dsimp only [g_mid]; rw [update_of_ne hv_ne.symm, hprof0_z a]) (hprof0_z a') fun s hs_diff ↦ ?_
      by_cases hsv : s = v
      · exfalso; apply hs_diff; subst hsv
        dsimp only [g_mid, a']
        rw [update_self]; unfold collapseUpperProf; rw [dite_eq_left hwv]
        change t = update a p t (phi1Collapse5 p)
        rw [(hp_fix p).mpr rfl, update_self]
      · dsimp only [g_mid] at hs_diff; rw [update_of_ne hsv] at hs_diff
        by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true s.1) < 4
        · exfalso; apply hs_diff
          simp only [collapseUpperProf, dite_eq_left hw]
          have hne : phi1Collapse5 ⟨Fin.insertNth 0 true s.1, hw⟩ ≠ p := fun heq ↦ by
            have hx := (hp_fix _).mp heq
            exact hsv (Subtype.ext (by
              have h1 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 0 x.1) hx
              simpa [p, Fin.removeNth_insertNth] using h1))
          exact (update_of_ne hne t a).symm
        · obtain ⟨heq, hk0⟩ := eq_upSlot_of_not_lt 0 s hw
          set k := missCoord (Fin.insertNth 0 true s.1)
          by_cases hk1 : k = 1
          · exfalso; apply hs_diff; rw [heq, hk1, hup01, hprof0_z a, hprof0_z a']
          · rw [heq, upSlot_eq_w3Sub_dIdx5 0 k hk0]
            have hdne : dIdx5 0 k hk0 ≠ 0 := fun h0 ↦ hk1 (by
              have h1 : upSlot 0 k = upSlot 0 1 := by rw [upSlot_eq_w3Sub_dIdx5 0 k hk0, h0, hup01]
              exact upSlot_injective 0 hk0 (by decide) h1)
            exact hW_all_y0 (dIdx5 0 k hk0) hdne
    have hdiff_zero :
        eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) * eval g_mid (topBSub P) -
          eval g_mid (topASub P) * eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P) = 0 := by
      rcases hR with rfl | rfl
      · have hmul : eval (collapseUpperProf P phi1Collapse5 a' 0) (topASub P) *
            (eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) * eval g_mid (topBSub P) -
             eval g_mid (topASub P) * eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P)) = 0 := by
          linear_combination
            eval g_mid (topASub P) * hu0_const -
              eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) * hmid_const
        exact (mul_eq_zero.mp hmul).resolve_left hR0_ne'
      · have hmul : eval (collapseUpperProf P phi1Collapse5 a' 0) (topBSub P) *
            (eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) * eval g_mid (topBSub P) -
             eval g_mid (topASub P) * eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P)) = 0 := by
          linear_combination
            eval g_mid (topBSub P) * hu0_const -
              eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P) * hmid_const
        exact (mul_eq_zero.mp hmul).resolve_left hR0_ne'
    have h2pt := eval_wronskianSub_two_point_diff' hMA v (collapseUpperProf P phi1Collapse5 a 0) t (a p)
    have hself : update (collapseUpperProf P phi1Collapse5 a 0) v (a p) =
        collapseUpperProf P phi1Collapse5 a 0 := by
      have hv_eq : collapseUpperProf P phi1Collapse5 a 0 v = a p := by
        unfold collapseUpperProf; rw [dite_eq_left hwv]
        change a (phi1Collapse5 p) = a p
        rw [(hp_fix p).mpr rfl]
      rw [← hv_eq, update_eq_self]
    rw [hself] at h2pt
    have hW0 : (t - a p) * eval (collapseUpperProf P phi1Collapse5 a 0) (wronskianSub P v) = 0 := by
      change _ = eval g_mid (topASub P) * eval (collapseUpperProf P phi1Collapse5 a 0) (topBSub P) -
        eval (collapseUpperProf P phi1Collapse5 a 0) (topASub P) * eval g_mid (topBSub P) at h2pt
      linear_combination h2pt - hdiff_zero
    exact (mul_eq_zero.mp hW0).resolve_left (sub_ne_zero.mpr ht_diff)
  rcases hnot_both with hA0 | hB0
  · exact hcore (topASub P) (Or.inl rfl) hA0
  · exact hcore (topBSub P) (Or.inr rfl) hB0

/-- **Full Branch `(II')` upgrade:** once `W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = W_{y₃}|_{y₀=0} = 0`,
ANY irreducible factor `F ∣ topBSub P` with `U₁` free on `H₀` (`∃ v ∈ F.vars, v.1 0 = false`),
`U₂` and at least one of `U₃, U₄` nondegenerate on `H₀`, `L₁..L₄` having `A` unkilled, and `L₂, L₃, L₄`
having `W` unkilled, forces ALL 14 Wronskians on `{y₀ = 0}` to vanish and hence full **Branch `(II')`**! -/
theorem branchII'_of_w3_zero_on_y0_and_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0)
    (hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0)
    (hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0)
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    {vstar : NonTop4} (hvF : vstar ∈ F.vars) (hv0 : vstar.1 0 = false)
    (hA_nd : ∀ r : Fin 5, r ≠ 0 → ¬ (rename (lowerInitSub 0) F ∣ lowerA4 (polyFn P) r))
    (hW_nd : ∀ r : Fin 5, r ≠ 0 → r ≠ 1 → ∀ h1r : (1 : Fin 5) ≠ r,
      ¬ (rename (lowerInitSub 0) F ∣ rename (lowerInitSub r) (wronskianSub P (w3Sub (dIdx5 r 1 h1r)))))
    (hu2_nd : ¬ (rename (lowerInitSub 0) F ∣ clearedUpperZero P 2 0 (topASub P)) ∨
              ¬ (rename (lowerInitSub 0) F ∣ clearedUpperZero P 2 0 (topBSub P)))
    {i₃₄ : Fin 5} (hi₃₄ : i₃₄ = 3 ∨ i₃₄ = 4)
    (hu34_nd : ¬ (rename (lowerInitSub 0) F ∣ clearedUpperZero P i₃₄ 0 (topASub P)) ∨
               ¬ (rename (lowerInitSub 0) F ∣ clearedUpperZero P i₃₄ 0 (topBSub P))) :
    (evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0) ∧
    ((evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
        ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P))) ∨
      (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)) := by
  refine ⟨⟨hW1, hW2, hW3⟩, const_solve_of_all_wronskian_zero_on_y0' h fun v hv_ne ↦ ?_⟩
  by_cases hv0_f : v.1 0 = false
  · exact phi1_direct_kill_bit0_false h hAs1 hBs1 hW1 hW2 hW3 v hv0_f hv_ne
  · have hv0_t : v.1 0 = true := by revert hv0_f; cases v.1 0 <;> simp
    have hcases : v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 ∨
        v = w1Sub 0 ∨ v = w2Sub 0 1 (by decide) ∨ v = w2Sub 0 2 (by decide) ∨ v = w2Sub 0 3 (by decide) := by
      revert v hv0_t; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hW1
    · exact hW2
    · exact hW3
    · exact direct_kill_on_y0_of_F h hF_irr hF_dvd hW1 hW2 hW3 hvF hv0 hA_nd hW_nd
        (i₀ := 2) (by decide) (by decide) hu2_nd (w1Sub 0) (by decide) (by decide) (by decide)
    · rcases hi₃₄ with rfl | rfl
      · exact direct_kill_on_y0_of_F h hF_irr hF_dvd hW1 hW2 hW3 hvF hv0 hA_nd hW_nd
          (i₀ := 3) (by decide) (by decide) hu34_nd (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide)
      · exact direct_kill_on_y0_of_F h hF_irr hF_dvd hW1 hW2 hW3 hvF hv0 hA_nd hW_nd
          (i₀ := 4) (by decide) (by decide) hu34_nd (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide)
    · exact direct_kill_on_y0_of_F h hF_irr hF_dvd hW1 hW2 hW3 hvF hv0 hA_nd hW_nd
        (i₀ := 2) (by decide) (by decide) hu2_nd (w2Sub 0 2 (by decide)) (by decide) (by decide) (by decide)
    · exact direct_kill_on_y0_of_F h hF_irr hF_dvd hW1 hW2 hW3 hvF hv0 hA_nd hW_nd
        (i₀ := 2) (by decide) (by decide) hu2_nd (w2Sub 0 3 (by decide)) (by decide) (by decide) (by decide)

/-! ## 3. `y₂` is alive on `H₁₂ = {u₁ = u₂}` (`h12Alive_y2`) -/

/-- `Q₅` collapse `a₀₃ ↦ a₀₂` (`w2Init 0 3 ↦ w2Init 0 2`):
lowers `0, 2, 3` are free, lower `1` lies on `N₃ = {w₀₁ = w₀₂}`, lower `4` lies on `N₀ = {w₀₂ = w₀₃}`,
upper `0` lies on `H₁₂ = {u₁ = u₂}`, and uppers `1, 2, 3, 4` are free. -/
private def f12Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 3 (by decide) then w2Init 0 2 (by decide) else w

private theorem f12_lower1_fac : ∀ u : NonTop4,
    f12Collapse5 (lowerInitSub 1 u) = collEmb f12Collapse5 n3c 1 (n3c u) := by decide

private theorem collEmb_f12_1_injective : Injective (collEmb f12Collapse5 n3c 1) := by decide

private theorem f12_lower4_fac : ∀ u : NonTop4,
    f12Collapse5 (lowerInitSub 4 u) = collEmb f12Collapse5 n0c 4 (n0c u) := by decide

private theorem collEmb_f12_4_injective : Injective (collEmb f12Collapse5 n0c 4) := by decide

private theorem f12_lower_injective : ∀ k : Fin 5, (k = 0 ∨ k = 2 ∨ k = 3) →
    Injective (fun u : NonTop4 ↦ f12Collapse5 (lowerInitSub k u)) := by decide

private theorem f12_upper3_inj :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4} ↦
      f12Collapse5 ⟨Fin.insertNth 3 true u.1.1, u.2⟩) := by decide

private theorem f12_lowerA_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (k : Fin 5) : rename f12Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq h.multiAffine]
  by_cases hk1 : k = 1
  · subst hk1
    exact lower_rename_ne_zero_of_fac f12_lower1_fac collEmb_f12_1_injective (n3c_topASub_ne_zero h)
  by_cases hk4 : k = 4
  · subst hk4
    exact lower_rename_ne_zero_of_fac f12_lower4_fac collEmb_f12_4_injective (n0c_topASub_ne_zero h)
  have hk : k = 0 ∨ k = 2 ∨ k = 3 := by revert k hk1 hk4; decide
  exact lower_rename_ne_zero_of_inj (f12_lower_injective k hk) (topASub_ne_zero' h)

private theorem f12_lowerW_free [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (k : Fin 5) (hk : k = 0 ∨ k = 2 ∨ k = 3) (s : NonTop4) :
    rename (f12Collapse5 ∘ lowerInitSub k) (wronskianSub P s) ≠ 0 :=
  lower_rename_ne_zero_of_inj (f12_lower_injective k hk)
    (wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine s)

private theorem f12_clearedUpperW3_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (u : NonTop4) : clearedUpperW P f12Collapse5 3 u ≠ 0 := by
  refine clearedUpperW_ne_zero_of_slots h f12Collapse5 3 u ![0, 1, 2, 4] (by decide) (by decide)
    (by decide)
    ![edgeY5 3 0 (by decide), edgeY5 3 1 (by decide), edgeY5 3 2 (by decide),
      edgeY5 3 4 (by decide)] f12_upper3_inj (by decide) (by decide)
    ![w3Sub 2, w3Sub 2, w3Sub 2, w3Sub 3] (by decide) (fun _ ↦ f12_lowerA_ne_zero h _) ?_
  intro j; fin_cases j
  · exact f12_lowerW_free h 0 (by decide) _
  · exact lower_rename_ne_zero_of_fac f12_lower1_fac collEmb_f12_1_injective
      (not_wronskianZeroOnPair_N3_slot2 h)
  · exact f12_lowerW_free h 2 (by decide) _
  · exact lower_rename_ne_zero_of_fac f12_lower4_fac collEmb_f12_4_injective (n0Alive_y3 h)

private theorem f12_upper0_h12 : ∀ u : NonTop4, h12Collapse u = u ∨
    ∃ (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth (0 : Fin 5) true (h12Collapse u).1) < 4),
      f12Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ =
        f12Collapse5 ⟨Fin.insertNth 0 true (h12Collapse u).1, hw'⟩ := by decide

private theorem f12_prof0_comp {P : MvPolynomial (Vertex 4) K} (a : InitialData 4 K) :
    collapseUpperProf P f12Collapse5 a 0 ∘ h12Collapse = collapseUpperProf P f12Collapse5 a 0 := by
  funext u
  rcases f12_upper0_h12 u with hu | ⟨hw, hw', he⟩
  · rw [comp_apply, hu]
  · rw [comp_apply]; unfold collapseUpperProf
    rw [dite_eq_left hw, dite_eq_left hw', he]

private theorem f12_upper0_h12_fac : ∀ (u u' : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4)
    (hw' : Cube.weight (Fin.insertNth (0 : Fin 5) true u'.1) < 4),
    f12Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ = f12Collapse5 ⟨Fin.insertNth 0 true u'.1, hw'⟩ →
      h12Collapse u = h12Collapse u' := by decide

private theorem h12Collapse_fix_upper0 : ∀ u : NonTop4,
    ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 → h12Collapse u = u := by decide

end LeafBetaH2ClassAconstBranchIDeadInternal

open LeafBetaH2ClassAconstBranchIDeadInternal

/-- **`y₂` is alive on `H₁₂ = {u₁ = u₂}`** for every `AllDegCandidate`. -/
theorem h12Alive_y2 [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) :
    rename h12Collapse (wronskianSub P (w3Sub 2)) ≠ 0 := by
  intro hy2
  have hMA := h.multiAffine
  have hdeg : clearedCollapseUpper P f12Collapse5 0 (topASub P) = 0 ∧
      clearedCollapseUpper P f12Collapse5 0 (topBSub P) = 0 := by
    refine clearedCollapseUpper_eq_zero_of_dead_direction h f12Collapse5 (m₀ := 0) (r₁ := 3)
      (by decide) (edgeY5 0 3 (by decide)) (by decide) (by decide) (by decide) (w3Sub 2)
      (by decide) ?_ (f12_lowerA_ne_zero h) (f12_lowerW_free h 0 (by decide) _)
      (f12_clearedUpperW3_ne_zero h _)
    intro a x
    have hcv : ∀ y, h12Collapse y = w3Sub 2 ↔ y = w3Sub 2 := by decide
    set f := collapseUpperProf P f12Collapse5 a 0
    have hfc : f ∘ h12Collapse = f := f12_prof0_comp a
    have hfu : update f (w3Sub 2) x ∘ h12Collapse = update f (w3Sub 2) x := by
      funext y
      by_cases hy : y = w3Sub 2
      · subst hy; rw [comp_apply, (hcv _).mpr rfl]
      · rw [comp_apply, update_of_ne hy, update_of_ne (fun h' ↦ hy ((hcv y).mp h'))]
        exact congrFun hfc y
    have hi := collapse_indep_of_wronskian_zero hMA hcv hy2 f x
    rw [hfu, hfc] at hi
    rw [show upSlot 0 3 = w3Sub 2 by decide]
    exact hi
  have hN0 : rename (f12Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac f12_lower4_fac collEmb_f12_4_injective (hypN0SharedNV P h)
  have hW : ∀ j : Fin 3, rename (f12Collapse5 ∘ lowerInitSub ((![2, 3, 4] : Fin 3 → Fin 5) j))
      (wronskianSub P (w3Sub 0)) ≠ 0 := by
    intro j; fin_cases j
    · exact f12_lowerW_free h 2 (by decide) _
    · exact f12_lowerW_free h 3 (by decide) _
    · exact hN0
  have hslot : ∀ (j : Fin 3) (u : NonTop4),
      f12Collapse5 (lowerInitSub ((![2, 3, 4] : Fin 3 → Fin 5) j) u) =
        (![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] :
          Fin 3 → InitialVertex 4) j ↔ u = w3Sub 0 := by decide
  have hzero : rename h12Collapse (wronskianSub P (w3Sub 0)) = 0 := by
    refine rename_eq_zero_of_sweepN_collapse hMA f12Collapse5 0 ![2, 3, 4] (by decide) (by decide)
      ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] (by decide)
      (by decide) h12Collapse f12_upper0_h12_fac h12Collapse_fix_upper0
      (rename f12Collapse5 (lowerA4 (polyFn P) 1)) (fun _ ↦ 0) (fun _ ↦ 1) ?_ _ ?_ ?_
    · have hNC (j : Fin 3) : lowerNC P f12Collapse5 ((![2, 3, 4] : Fin 3 → Fin 5) j)
          ((![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] :
            Fin 3 → InitialVertex 4) j) 0 1 =
          rename (f12Collapse5 ∘ lowerInitSub ((![2, 3, 4] : Fin 3 → Fin 5) j))
            (wronskianSub P (w3Sub 0)) := by
        rw [lowerNC_eq hMA f12Collapse5 _ _ (w3Sub 0) (hslot j) 0 1, sub_zero, map_one, one_mul]
      refine mul_ne_zero (mul_ne_zero (f12_lowerA_ne_zero h 1)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ f12_lowerA_ne_zero h _))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
      rw [hNC j]; exact hW j
    · intro m hm0 hmk g c
      have hm1 : m = 1 := by revert m hm0 hmk; decide
      subst hm1
      rw [show upSlot 0 1 = w3Sub 0 by decide]
      exact eval_update_wronskianSub_self hMA _ g c
    · intro a haG hlow
      have hlow' : ∀ k : Fin 5, k ≠ 0 → eval (a ∘ f12Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
        intro k hk
        by_cases hk1 : k = 1
        · subst hk1; rwa [eval_rename] at haG
        · have hk' : k = 2 ∨ k = 3 ∨ k = 4 := by revert k hk hk1; decide
          rcases hk' with rfl | rfl | rfl
          · exact hlow 0
          · exact hlow 1
          · exact hlow 2
      have hprod : (∏ k ∈ Finset.univ.erase (0 : Fin 5),
          eval (a ∘ f12Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow' k (Finset.mem_erase.mp hk).1
      have hAdeg := degreeOf_topASub_le_one hMA
      have hBdeg := degreeOf_topBSub_le_one hMA
      have hA := congrArg (MvPolynomial.eval a) hdeg.1
      have hB := congrArg (MvPolynomial.eval a) hdeg.2
      rw [eval_clearedCollapseUpper_erase f12Collapse5 0 _ hAdeg a hlow', map_zero] at hA
      rw [eval_clearedCollapseUpper_erase f12Collapse5 0 _ hBdeg a hlow', map_zero] at hB
      have hA0 := (mul_eq_zero.mp hA).resolve_left hprod
      have hB0 := (mul_eq_zero.mp hB).resolve_left hprod
      rw [wronskianSub, map_sub, map_mul, map_mul, hA0, hB0, mul_zero, zero_mul, sub_zero]
  exact h12Alive_y0 h hzero

namespace LeafBetaH2ClassAconstBranchIDeadInternal

/-! ## 4. Global discharge of `A|_{y₀=y₁=0} = B|_{y₀=y₁=0} = 0` → Branch `(II')` -/

/-- Convenience shorthand for Branch `(II')` (second disjunct of `GapLeafBetaClassAconstNarrow`). -/
def IsBranchII' (P : MvPolynomial (Vertex 4) K) : Prop :=
  (evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 ∧
    evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 ∧
    evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0) ∧
  ((evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
      ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P))) ∨
    (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0))

/-- Constant solve on `{y₀ = 0}` immediately implies `IsBranchII' P`. -/
theorem isBranchII'_of_const_solve_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hconst :
      (evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
        ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P))) ∨
      (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)) :
    IsBranchII' P := by
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hW (j : Fin 4) (hj : j ≠ 0) : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub j)) = 0 := by
    have hne : w3Sub 0 ≠ w3Sub j := fun heq ↦ hj (by revert j heq; decide)
    unfold wronskianSub
    rw [map_sub, map_mul, map_mul, evalZeroVar_pderiv' hne (hAdeg _), evalZeroVar_pderiv' hne (hBdeg _)]
    rcases hconst with ⟨_, c', hc'⟩ | ⟨hA0, _⟩
    · rw [hc', map_neg, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
      ring
    · rw [hA0, map_zero]; ring
  exact ⟨⟨hW 1 (by decide), hW 2 (by decide), hW 3 (by decide)⟩, hconst⟩

/-- If `F ∣ B` is irreducible, multiaffine, and `rename s1Collapse4 F = 0`, then `F` cannot have
`∀ v ∈ F.vars, v.1 d = false` for any `d ∈ {1, 2, 3}` (contradicts `tripleAlive_y0`),
and cannot have `∀ v ∈ F.vars, v.1 0 = true` (`s1Collapse4` is injective on `{v.1 0 = true}`). -/
theorem s1_irred_factor_no_minus123_no_plus0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P) (hFs1 : rename s1Collapse4 F = 0) :
    (∀ d : Fin 4, d ≠ 0 → ∃ v ∈ F.vars, v.1 d = true) ∧
    (∃ v ∈ F.vars, v.1 0 = false) := by
  constructor
  · intro d hd
    by_contra hall
    push Not at hall
    have hfalse : ∀ v ∈ F.vars, v.1 d = false := fun v hv ↦ by
      have h1 := hall v hv; revert h1; cases v.1 d <;> simp
    -- On `{v.1 d = false}` (`d ∈ {1, 2, 3}`), `s1Collapse4 = φ_inj ∘ tripleCollapse` for a bijection `φ_inj`!
    have htri0 : rename tripleCollapse F = 0 := by
      have hex_inj : ∃ φ : NonTop4 → NonTop4, Injective φ ∧
          ∀ v : NonTop4, v.1 d = false → s1Collapse4 v = φ (tripleCollapse v) := by
        fin_cases d
        · exact absurd rfl hd
        · refine ⟨Equiv.swap (w2Sub 2 3 (by decide)) (w2Sub 1 2 (by decide)),
            Equiv.injective _, by decide⟩
        · refine ⟨Equiv.swap (w2Sub 1 3 (by decide)) (w2Sub 1 2 (by decide)),
            Equiv.injective _, by decide⟩
        · exact ⟨id, injective_id, by decide⟩
      obtain ⟨φ, hφ_inj, hfac⟩ := hex_inj
      have hren : rename s1Collapse4 F = rename φ (rename tripleCollapse F) := by
        rw [rename_rename]
        exact rename_eq_of_eq_on_vars fun v hv ↦ hfac v (hfalse v hv)
      rw [hren] at hFs1
      exact rename_injective φ hφ_inj (by rw [hFs1, map_zero])
    have hy0_not : w3Sub 0 ∉ F.vars := fun hmem ↦ by
      have hb := hfalse (w3Sub 0) hmem
      have ht : (w3Sub 0).1 d = true := w3Sub0_bit_of_ne0 d hd
      rw [ht] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    obtain ⟨Q, hBQ⟩ := hF_dvd
    have hW0 : rename tripleCollapse (wronskianSub P (w3Sub 0)) = 0 := by
      have hpdF : pderiv (w3Sub 0) F = 0 := pderiv_eq_zero_of_notMem_vars hy0_not
      have hpdB : pderiv (w3Sub 0) (topBSub P) = F * pderiv (w3Sub 0) Q := by
        rw [hBQ, Derivation.leibniz, hpdF, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      have hWfac : wronskianSub P (w3Sub 0) =
          F * (pderiv (w3Sub 0) (topASub P) * Q - topASub P * pderiv (w3Sub 0) Q) := by
        unfold wronskianSub; rw [hpdB, hBQ]; ring
      rw [hWfac, map_mul, htri0, zero_mul]
    exact tripleAlive_y0 h hW0
  · by_contra hall
    push Not at hall
    have htrue : ∀ v ∈ F.vars, v.1 0 = true := fun v hv ↦ by
      have h1 := hall v hv; revert h1; cases v.1 0 <;> simp
    have hfix : rename s1Collapse4 F = F := by
      have h1 := rename_eq_of_eq_on_vars (f := F) (g₁ := s1Collapse4) (g₂ := id) fun v hv ↦
        (by decide : ∀ u : NonTop4, u.1 0 = true → s1Collapse4 u = u) v (htrue v hv)
      rwa [rename_id] at h1
    rw [hfix] at hFs1
    exact hF_irr.ne_zero hFs1

/-- If `F ∣ B` is irreducible with `rename s1Collapse4 F = 0` and `∃ v ∈ F.vars, v.1 0 = true`,
then `F` has full signature `****`: for EVERY `d : Fin 4`, both `v.1 d = false` and `v.1 d = true`
occur in `F.vars`! -/
theorem s1_irred_factor_full_star_of_exists_bit0_true [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) {F : MvPolynomial NonTop4 K}
    (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P) (hFs1 : rename s1Collapse4 F = 0)
    (hex0_t : ∃ v ∈ F.vars, v.1 0 = true) :
    ∀ d : Fin 4, (∃ v ∈ F.vars, v.1 d = false) ∧ (∃ v ∈ F.vars, v.1 d = true) := by
  obtain ⟨hno_m123, hex0_f⟩ := s1_irred_factor_no_minus123_no_plus0 h hF_irr hF_dvd hFs1
  have hF_deg : ∀ v, F.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le (topBSub_ne_zero' h) hF_dvd v).trans (degreeOf_topBSub_le_one h.multiAffine v)
  intro d
  by_cases hd0 : d = 0
  · subst hd0; exact ⟨hex0_f, hex0_t⟩
  · refine ⟨?_, hno_m123 d hd0⟩
    by_contra hall; push Not at hall
    have htrue : ∀ v ∈ F.vars, v.1 d = true := fun v hv ↦ by
      have h1 := hall v hv; revert h1; cases v.1 d <;> simp
    have hpair : ∃ (wa wb : NonTop4) (ψ : NonTop4 → NonTop4),
        wa ≠ wb ∧ wa.1 0 = false ∧ wb.1 0 = false ∧ Injective ψ ∧
        ∀ u : NonTop4, u.1 d = true → s1Collapse4 u = ψ (pairCollapse4 wa wb u) := by
      fin_cases d
      · exact absurd rfl hd0
      · exact ⟨w2Sub 1 2 (by decide), w2Sub 1 3 (by decide), id, by decide, by decide, by decide,
          injective_id, by decide⟩
      · exact ⟨w2Sub 1 2 (by decide), w2Sub 2 3 (by decide),
          Equiv.swap (w1Sub 1) (w1Sub 2), by decide, by decide, by decide,
          Equiv.injective _, by decide⟩
      · exact ⟨w2Sub 1 3 (by decide), w2Sub 2 3 (by decide),
          (Equiv.swap (w1Sub 1) (w1Sub 3)).trans (Equiv.swap (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide))),
          by decide, by decide, by decide, Equiv.injective _, by decide⟩
    obtain ⟨wa, wb, ψ, hwab, hwa0, hwb0, hψ_inj, hfac⟩ := hpair
    have hren : rename (pairCollapse4 wa wb) F = 0 := by
      have h1 : rename s1Collapse4 F = rename ψ (rename (pairCollapse4 wa wb) F) := by
        rw [rename_rename]
        exact rename_eq_of_eq_on_vars fun v hv ↦ hfac v (htrue v hv)
      rw [h1] at hFs1
      exact rename_injective ψ hψ_inj (by rw [hFs1, map_zero])
    have hdvd_p : (X wa - X wb) ∣ F :=
      sub_X_dvd_of_multiaffine_pairCollapse hwab (hF_deg _) hren
    obtain ⟨q, hq⟩ := hdvd_p
    have hnot_u : ¬ IsUnit (X wa - X wb : MvPolynomial NonTop4 K) := fun hu ↦ by
      obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
      have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
      simp only [map_mul, map_sub, eval_X, map_one, Pi.zero_apply, sub_self, zero_mul] at h01
      exact zero_ne_one h01
    have hq_u : IsUnit q := (hF_irr.isUnit_or_isUnit hq).resolve_left hnot_u
    have hc : q = C (q.coeff 0) := eq_C_of_isUnit hq_u
    obtain ⟨v0, hv0F, hv0_t⟩ := hex0_t
    have hv0_in : v0 ∈ (X wa - X wb : MvPolynomial NonTop4 K).vars := by
      rw [hq, hc] at hv0F
      have h1 := vars_mul (X wa - X wb) (C (q.coeff 0)) hv0F
      rw [vars_C, Finset.union_empty] at h1; exact h1
    have hsub := vars_sub_subset _ hv0_in
    rw [vars_X, vars_X] at hsub
    rcases Finset.mem_union.mp hsub with ha | hb
    · rw [Finset.mem_singleton.mp ha] at hv0_t; rw [hwa0] at hv0_t; exact (fun h ↦ Bool.noConfusion h) hv0_t
    · rw [Finset.mem_singleton.mp hb] at hv0_t; rw [hwb0] at hv0_t; exact (fun h ↦ Bool.noConfusion h) hv0_t

set_option maxHeartbeats 800000 in
/-- Reusable 3-slot Möbius sweep on `{F(L_m) = 0}` for `m ∈ {2, 3, 4}` and `u = m` when
`∀ v ∈ F.vars, v.1 0 = false`: if a polynomial `R : MvPolynomial NonTop4 K` (of ANY degree!)
vanishes at `update (uProf P a' m) (upSlot m 0) 0` on a Zariski open of `{F(L_m) = 0}`,
then `evalZeroVar (upSlot m 0) R = 0`! -/
theorem eq_zero_of_eval_on_Fm_bit0_false [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {m : Fin 5} (hm0 : m ≠ 0)
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_deg : ∀ v, F.degreeOf v ≤ 1)
    (hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false)
    {vstar : NonTop4} (hvF : vstar ∈ F.vars)
    (hnd_Lr : ∀ r : Fin 5, r ≠ m → r ≠ 0 →
      ¬ rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub m) F ∣ rename (lowerInitSub r) (wronskianSub P s))
    {G : MvPolynomial (InitialVertex 4) K}
    (hG_nd : ¬ rename (lowerInitSub m) F ∣ G)
    (R : MvPolynomial NonTop4 K)
    (hvan : ∀ (a : InitialData 4 K),
      eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F)) ≠ 0 →
      let a' := update a (lowerInitSub m vstar)
        (-eval a (evalZeroVar (lowerInitSub m vstar) (rename (lowerInitSub m) F)) /
          eval a (pderiv (lowerInitSub m vstar) (rename (lowerInitSub m) F)))
      (∀ r : Fin 5, r ≠ m → r ≠ 0 → eval a' (lowerA4 (polyFn P) r) ≠ 0) →
      eval a' G ≠ 0 →
      eval (update (uProf P a' m) (upSlot m 0) 0) R = 0) :
    evalZeroVar (upSlot m 0) R = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  set Fm := rename (lowerInitSub m) F
  set xstar := lowerInitSub m vstar
  have hFm_irr : Irreducible Fm := irreducible_rename_of_injective (lowerInitSub_injective m) hF_irr
  have hFm_deg : Fm.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective m) vstar).le.trans (hF_deg vstar)
  have hxFm : xstar ∈ Fm.vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective m) F vstar).mpr hvF
  have hFm_bit0 : ∀ w ∈ Fm.vars, w.1 0 = false := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F hw)
    have h1 := lowerInitSub_bit m 0 hm0.symm v
    rw [h1]
    have hd0 : dIdx5 m 0 hm0.symm = 0 := dIdx5_zero m hm0.symm
    rw [hd0]; exact hF_bit0 v hv
  set Fm₀ := evalZeroVar xstar Fm
  set Fm₁ := pderiv xstar Fm
  have hFm₁_ne : Fm₁ ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one hFm_deg h0 hxFm
  -- Enumerate the 3 remaining slots `Finset.univ.erase m |>.erase 0`!
  have hslots : ∃ (rs : Fin 3 → Fin 5) (es : Fin 3 → InitialVertex 4) (ss : Fin 3 → NonTop4),
      (∀ j : Fin 3, rs j ≠ m ∧ rs j ≠ 0) ∧
      (∀ j₁ j₂ : Fin 3, rs j₁ = rs j₂ → j₁ = j₂) ∧
      (∀ k : Fin 5, k ≠ m → k ≠ 0 → ∃ j : Fin 3, rs j = k) ∧
      (∀ j : Fin 3, (es j).1 0 = true ∧ (es j).1 m = false ∧
        es j = lowerInitSub (rs j) (ss j) ∧
        ∀ k : Fin 5, k ≠ m → k ≠ rs j → (es j).1 k = true) := by
    fin_cases m
    · exact absurd rfl hm0
    · exact ⟨![2, 3, 4],
        ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)],
        ![w3Sub 1, w3Sub 1, w3Sub 1],
        by decide, by decide, by decide, by decide⟩
    · exact ⟨![1, 3, 4],
        ![edgeY5 2 1 (by decide), edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)],
        ![w3Sub 1, w3Sub 2, w3Sub 2],
        by decide, by decide, by decide, by decide⟩
    · exact ⟨![1, 2, 4],
        ![edgeY5 3 1 (by decide), edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)],
        ![w3Sub 2, w3Sub 2, w3Sub 3],
        by decide, by decide, by decide, by decide⟩
    · exact ⟨![1, 2, 3],
        ![edgeY5 4 1 (by decide), edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)],
        ![w3Sub 3, w3Sub 3, w3Sub 3],
        by decide, by decide, by decide, by decide⟩
  obtain ⟨rs, es, ss, hrs_ne, hrs_inj, hrs_surj, hes_prop⟩ := hslots
  have hes_not_Fm (j : Fin 3) : es j ∉ Fm.vars := fun hmem ↦ by
    have hb := hFm_bit0 (es j) hmem
    rw [(hes_prop j).1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
  have hes_ne_xstar (j : Fin 3) : es j ≠ xstar := fun heq ↦ hes_not_Fm j (heq ▸ hxFm)
  have hGcl_ne : ratSubClear Fm₀ Fm₁ xstar (G.degreeOf xstar) G ≠ 0 :=
    ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm hG_nd
  have hAcl_ne (j : Fin 3) :
      ratSubClear Fm₀ Fm₁ xstar ((lowerA4 (polyFn P) (rs j)).degreeOf xstar) (lowerA4 (polyFn P) (rs j)) ≠ 0 :=
    ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm (hnd_Lr (rs j) (hrs_ne j).1 (hrs_ne j).2).1
  have hWcl_ne (j : Fin 3) :
      ratSubClear Fm₀ Fm₁ xstar
        ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf xstar)
        (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) ≠ 0 :=
    ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm ((hnd_Lr (rs j) (hrs_ne j).1 (hrs_ne j).2).2 (ss j))
  let H : MvPolynomial (InitialVertex 4) K :=
    Fm₁ * ratSubClear Fm₀ Fm₁ xstar (G.degreeOf xstar) G *
    (∏ j : Fin 3, ratSubClear Fm₀ Fm₁ xstar ((lowerA4 (polyFn P) (rs j)).degreeOf xstar) (lowerA4 (polyFn P) (rs j))) *
    (∏ j : Fin 3, ratSubClear Fm₀ Fm₁ xstar
      ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf xstar)
      (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))))
  have hH_ne : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hFm₁_ne hGcl_ne)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAcl_ne j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hWcl_ne j)
  have hmob (p : Polynomial K) (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0) (q : Polynomial K)
      (hq : q ≠ 0)
      (hp : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) :
      p = 0 := by
    by_contra hp_ne
    let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
    let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
    have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
      have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
      simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
    have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
      have h1 : t ∉ q.roots.toFinset := fun h ↦ ht (Finset.mem_union_left _ h)
      have h2 : t ∉ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset :=
        fun h ↦ ht (Finset.mem_union_right _ h)
      refine ⟨fun h0 ↦ h1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0)),
        fun h0 ↦ h2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr ?_))⟩
      simpa using h0
    have hinj : Set.InjOn f {t : K | t ∉ bad} := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
      dsimp only [f] at heq
      have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
        rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
      have hfac : (α * δ - β * γ) * (t₁ - t₂) = 0 := by linear_combination hcross
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdet)
    have hsub : f '' {t : K | t ∉ bad} ⊆ (p.roots.toFinset : Set K) := by
      rintro z ⟨t, ht, rfl⟩
      have hg := hgood t ht
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
    exact (((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj)
      ((Finset.finite_toSet p.roots.toFinset).subset hsub)
  let toUni (a : InitialData 4 K) (v : InitialVertex 4) (S : MvPolynomial (InitialVertex 4) K) :
      Polynomial K :=
    aeval (fun w ↦ if w = v then Polynomial.X else Polynomial.C (a w)) S
  have hev_toUni (a : InitialData 4 K) (v : InitialVertex 4) (S : MvPolynomial (InitialVertex 4) K)
      (t : K) : (toUni a v S).eval t = eval (update a v t) S := by
    dsimp only [toUni]
    induction S using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
    | mul_X p₁ w hp₁ =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
      by_cases hw : w = v
      · subst hw; simp
      · simp [hw]
  have hFm₀_upd (a : InitialData 4 K) (j : Fin 3) (t : K) :
      eval (update a (es j) t) Fm₀ = eval a Fm₀ :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_Fm j (vars_evalZeroVar_subset xstar Fm hw))
  have hFm₁_upd (a : InitialData 4 K) (j : Fin 3) (t : K) :
      eval (update a (es j) t) Fm₁ = eval a Fm₁ :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_Fm j (vars_pderiv_subset xstar Fm hw))
  have hQ0_vanish (a : InitialData 4 K) (haH : eval a H ≠ 0) :
      eval (update (uProf P (update a xstar (-eval a Fm₀ / eval a Fm₁)) m) (upSlot m 0) 0) R = 0 := by
    have haH' := haH; dsimp only [H] at haH'; simp only [map_mul, map_prod] at haH'
    have h1 := left_ne_zero_of_mul haH'
    have h2 := left_ne_zero_of_mul h1
    have hFm₁ : eval a Fm₁ ≠ 0 := left_ne_zero_of_mul h2
    have hGcl : eval a (ratSubClear Fm₀ Fm₁ xstar (G.degreeOf xstar) G) ≠ 0 := right_ne_zero_of_mul h2
    rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl a hFm₁] at hGcl
    have hA' : ∀ k : Fin 5, k ≠ m → k ≠ 0 →
        eval (update a xstar (-eval a Fm₀ / eval a Fm₁)) (lowerA4 (polyFn P) k) ≠ 0 := by
      intro k hkm hk0
      obtain ⟨j, rfl⟩ := hrs_surj k hkm hk0
      have hAj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) j (Finset.mem_univ j)
      rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl a hFm₁] at hAj
      exact right_ne_zero_of_mul hAj
    exact hvan a hFm₁ hA' (right_ne_zero_of_mul hGcl)
  have h1step (j : Fin 3) (b : InitialData 4 K) (hbH : eval b H ≠ 0)
      (S : MvPolynomial NonTop4 K)
      (hS : ∀ t : K, eval (update b (es j) t) H ≠ 0 →
        eval (update (uProf P (update (update b (es j) t) xstar
          (-eval (update b (es j) t) Fm₀ / eval (update b (es j) t) Fm₁)) m)
          (upSlot m 0) 0) S = 0) (z : K) :
      eval (update (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) m)
        (upSlot m 0) 0) (upSlot m (rs j)) z) S = 0 := by
    set b' := update b xstar (-eval b Fm₀ / eval b Fm₁)
    have hbH' := hbH; dsimp only [H] at hbH'; simp only [map_mul, map_prod] at hbH'
    have hbFm₁ : eval b Fm₁ ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH'))
    have hbWcl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbH') j (Finset.mem_univ j)
    rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl b hbFm₁] at hbWcl
    have hbW_ne : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) ≠ 0 :=
      right_ne_zero_of_mul hbWcl
    have he_eq : es j = lowerInitSub (rs j) (ss j) := (hes_prop j).2.2.1
    set α := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topASub P))
    set β := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topASub P))
    set γ := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topBSub P))
    set δ := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topBSub P))
    have hdet : α * δ - β * γ ≠ 0 := by
      have hW_eq : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) = α * δ - β * γ := by
        rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
        have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j)))
          (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
        have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j)))
          (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
        simp only [map_add, map_mul, eval_X] at hAev hBev
        rw [hAev, hBev]; ring
      rwa [← hW_eq]
    let q : Polynomial K := toUni b (es j) H
    have hq_ne : q ≠ 0 := fun h0 ↦ hbH (by
      have hev := congrArg (Polynomial.eval (b (es j))) h0
      rw [Polynomial.eval_zero, hev_toUni, update_eq_self] at hev; exact hev)
    let p : Polynomial K :=
      aeval (fun w ↦ if w = upSlot m (rs j) then Polynomial.X
        else Polynomial.C (update (uProf P b' m) (upSlot m 0) 0 w)) S
    have hev_p (zval : K) : p.eval zval =
        eval (update (update (uProf P b' m) (upSlot m 0) 0) (upSlot m (rs j)) zval) S := by
      dsimp only [p]
      clear hS
      induction S using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
        by_cases hw : w = upSlot m (rs j)
        · subst hw; simp
        · simp [hw]
    have hp0 : p = 0 := hmob p α β γ δ hdet q hq_ne fun t hqt _ ↦ by
      rw [hev_toUni] at hqt
      have hb't : update (update b (es j) t) xstar
          (-eval (update b (es j) t) Fm₀ / eval (update b (es j) t) Fm₁) = update b' (es j) t := by
        rw [hFm₀_upd b j t, hFm₁_upd b j t, update_comm (hes_ne_xstar j)]
      have hcomp : update b' (es j) t ∘ lowerInitSub (rs j) =
          update (b' ∘ lowerInitSub (rs j)) (ss j) t := by
        funext w
        by_cases hw : w = ss j
        · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
        · simp only [comp_apply]
          rw [update_of_ne (fun he ↦ hw (lowerInitSub_injective (rs j) (he.trans he_eq))),
            update_of_ne hw]; rfl
      have hAt : eval (update b' (es j) t) (lowerA4 (polyFn P) (rs j)) = α * t + β := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
        have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t))
          (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
        simp only [map_add, map_mul, eval_X, update_self] at h1
        have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topASub P)) = α :=
          eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (ss j)) hw)
        have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topASub P)) = β :=
          eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topASub P) hw)
        rw [h1, hpd, hez]; ring
      have hBt : eval (update b' (es j) t) (lowerB4 (polyFn P) (rs j)) = γ * t + δ := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
        have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t))
          (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
        simp only [map_add, map_mul, eval_X, update_self] at h1
        have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topBSub P)) = γ :=
          eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (ss j)) hw)
        have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topBSub P)) = δ :=
          eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topBSub P) hw)
        rw [h1, hpd, hez]; ring
      have hprof_eq : update (uProf P (update b' (es j) t) m) (upSlot m 0) 0 =
          update (update (uProf P b' m) (upSlot m 0) 0) (upSlot m (rs j))
            (-(γ * t + δ) / (α * t + β)) := by
        funext w
        by_cases hw0 : w = upSlot m 0
        · subst hw0
          have hne : upSlot m 0 ≠ upSlot m (rs j) := fun heq ↦
            (hrs_ne j).2 (upSlot_injective m hm0.symm (hrs_ne j).1 heq).symm
          rw [update_self, update_of_ne hne, update_self]
        · rw [update_of_ne hw0]
          rw [uProf_update_of_bit_false hMA b' m (es j) (hes_prop j).2.1 t w]
          by_cases hw : Cube.weight (Fin.insertNth m true w.1) < 4
          · rw [dite_eq_left hw]
            have hne : w ≠ upSlot m (rs j) := fun h1 ↦
              not_lt_upSlot (hrs_ne j).1 (h1 ▸ hw)
            rw [update_of_ne hne, update_of_ne hw0]
          · rw [dite_eq_right hw]
            obtain ⟨heq, hkm⟩ := eq_upSlot_of_not_lt m w hw
            set k := missCoord (Fin.insertNth m true w.1)
            by_cases hkr : k = rs j
            · have hpk : (es j).1 k = false := by rw [hkr, he_eq]; exact lowerInitSub_bit_self (rs j) (ss j)
              rw [ite_eq_left hpk, heq, hkr, update_self]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
            · have hpk : (es j).1 k = true := (hes_prop j).2.2.2 k hkm hkr
              rw [ite_eq_right (by rw [hpk]; exact (fun h ↦ Bool.noConfusion h))]
              have hne : w ≠ upSlot m (rs j) := fun h1 ↦
                hkr (upSlot_injective m hkm (hrs_ne j).1 (heq.symm.trans h1))
              rw [update_of_ne hne, update_of_ne hw0, heq, uProf_upSlot P b' hkm]
      rw [hev_p, ← hprof_eq, ← hb't]
      exact hS t hqt
    rw [← hev_p, hp0, Polynomial.eval_zero]
  set Q0 := evalZeroVar (upSlot m 0) R
  have hsweep_at (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₀ z₁ z₂ : K) :
      eval (update (update (update (update (uProf P
          (update a xstar (-eval a Fm₀ / eval a Fm₁)) m)
          (upSlot m 0) 0)
          (upSlot m (rs 0)) z₀) (upSlot m (rs 1)) z₁) (upSlot m (rs 2)) z₂) Q0 = 0 := by
    have hstep2 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
        eval (update (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) m)
          (upSlot m 0) 0) (upSlot m (rs 2)) z₂) Q0 = 0 :=
      h1step 2 b hbH Q0 (fun t htH ↦ by
        have h1 := hQ0_vanish (update b (es 2) t) htH
        rwa [show Q0 = evalZeroVar (upSlot m 0) R from rfl, eval_evalZeroVar, update_idem]) z₂
    let Q1 : MvPolynomial NonTop4 K := aeval (update X (upSlot m (rs 2)) (C z₂)) Q0
    have hev_Q1 (g : NonTop4 → K) : eval g Q1 = eval (update g (upSlot m (rs 2)) z₂) Q0 := by
      dsimp only [Q1]
      induction Q0 using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = upSlot m (rs 2)
        · subst hw; simp
        · simp [hw]
    have hstep1 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
        eval (update (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) m)
          (upSlot m 0) 0) (upSlot m (rs 1)) z₁) Q1 = 0 :=
      h1step 1 b hbH Q1 (fun t htH ↦ by rw [hev_Q1]; exact hstep2 (update b (es 1) t) htH) z₁
    let Q2 : MvPolynomial NonTop4 K := aeval (update X (upSlot m (rs 1)) (C z₁)) Q1
    have hev_Q2 (g : NonTop4 → K) : eval g Q2 = eval (update g (upSlot m (rs 1)) z₁) Q1 := by
      dsimp only [Q2]
      induction Q1 using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = upSlot m (rs 1)
        · subst hw; simp
        · simp [hw]
    have hstep0 := h1step 0 a haH Q2 (fun t htH ↦ by rw [hev_Q2]; exact hstep1 (update a (es 0) t) htH) z₀
    rw [hev_Q2, hev_Q1] at hstep0; exact hstep0
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hH_ne
  let emb (g : NonTop4 → K) : InitialData 4 K := fun x ↦
    if hx : x.1 m = true then
      g ⟨Fin.removeNth m x.1, removeNth_ne_top4V m x⟩
    else a₀ x
  let H_on_g : MvPolynomial NonTop4 K :=
    aeval (fun x : InitialVertex 4 ↦
      if hx : x.1 m = true then
        X ⟨Fin.removeNth m x.1, removeNth_ne_top4V m x⟩
      else C (a₀ x)) H
  have hev_Hg (g : NonTop4 → K) : eval g H_on_g = eval (emb g) H := by
    dsimp only [H_on_g, emb]
    induction H using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | mul_X p₁ x hp₁ =>
      simp only [map_mul, aeval_X, eval_X, hp₁]
      by_cases hx : x.1 m = true <;> simp [hx]
  have hHg_ne : H_on_g ≠ 0 := by
    intro h0
    let g₀ : NonTop4 → K := fun w ↦
      if hw : Cube.weight (Fin.insertNth m true w.1) < 4 then a₀ ⟨Fin.insertNth m true w.1, hw⟩ else 0
    have hev := congrArg (MvPolynomial.eval g₀) h0
    rw [map_zero, hev_Hg] at hev
    have hemb : emb g₀ = a₀ := by
      funext x; dsimp only [emb, g₀]
      by_cases hx : x.1 m = true
      · rw [dite_eq_left hx]
        have hx_eq : Fin.insertNth m true (Fin.removeNth m x.1) = x.1 := insertNth_removeNth_of_eq m true x.1 hx
        have hlt : Cube.weight (Fin.insertNth m true (Fin.removeNth m x.1)) < 4 := by
          rw [hx_eq]; exact x.2
        rw [dite_eq_left hlt]; exact congrArg a₀ (Subtype.ext hx_eq)
      · rw [dite_eq_right hx]
    rw [hemb] at hev; exact ha₀ hev
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := H_on_g) hHg_ne fun g hg ↦ ?_
  rw [hev_Hg] at hg
  have hsw := hsweep_at (emb g) hg (g (upSlot m (rs 0))) (g (upSlot m (rs 1))) (g (upSlot m (rs 2)))
  have hcongr : eval g Q0 =
      eval (update (update (update (update (uProf P
          (update (emb g) xstar (-eval (emb g) Fm₀ / eval (emb g) Fm₁)) m)
          (upSlot m 0) 0)
          (upSlot m (rs 0)) (g (upSlot m (rs 0))))
          (upSlot m (rs 1)) (g (upSlot m (rs 1))))
          (upSlot m (rs 2)) (g (upSlot m (rs 2)))) Q0 := by
    refine eval_congr_vars fun w hw ↦ ?_
    have hwm : w ≠ upSlot m 0 := fun h1 ↦ notMem_vars_evalZeroVar (upSlot m 0) _ (h1 ▸ hw)
    by_cases hwr2 : w = upSlot m (rs 2)
    · subst hwr2; rw [update_self]
    · rw [update_of_ne hwr2]
      by_cases hwr1 : w = upSlot m (rs 1)
      · subst hwr1; rw [update_self]
      · rw [update_of_ne hwr1]
        by_cases hwr0 : w = upSlot m (rs 0)
        · subst hwr0; rw [update_self]
        · rw [update_of_ne hwr0, update_of_ne hwm]
          have hlt : Cube.weight (Fin.insertNth m true w.1) < 4 := by
            by_contra hnot
            obtain ⟨heq, hkm⟩ := eq_upSlot_of_not_lt m w hnot
            set k := missCoord (Fin.insertNth m true w.1)
            by_cases hk0 : k = 0
            · exact hwm (heq.trans (hk0 ▸ rfl))
            · obtain ⟨j, hj⟩ := hrs_surj k hkm hk0
              fin_cases j
              · exact hwr0 (heq.trans (hj.symm ▸ rfl))
              · exact hwr1 (heq.trans (hj.symm ▸ rfl))
              · exact hwr2 (heq.trans (hj.symm ▸ rfl))
          have hx_ne : xstar ≠ ⟨Fin.insertNth m true w.1, hlt⟩ := fun heq ↦ by
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
            simp only [Fin.insertNth_apply_same] at hb
            rw [lowerInitSub_bit_self m vstar] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          rw [uProf_of_lt P _ m w hlt, update_of_ne hx_ne.symm]
          dsimp only [emb]
          have hbit : (⟨Fin.insertNth m true w.1, hlt⟩ : InitialVertex 4).1 m = true :=
            v5_insertNth_same m true w.1
          rw [dite_eq_left hbit]
          exact (congrArg g (Subtype.ext (v5_removeNth_insertNth m true w.1))).symm
  rw [hcongr, hsw]


/-- Full cleared polynomial `(∏_{k ≠ r} lowerA4 k) * G(uProf P a r)` for multiaffine `G`. -/
noncomputable def clFull (P : MvPolynomial (Vertex 4) K) (r : Fin 5)
    (G : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  ∑ d ∈ G.support, C (G.coeff d) *
    (∏ u : NonTop4,
      if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
        (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else
        let k := missCoord (Fin.insertNth r true u.1)
        if d u = 0 then lowerA4 (polyFn P) k else -lowerB4 (polyFn P) k)

theorem eval_clFull {P : MvPolynomial (Vertex 4) K} (r : Fin 5)
    {G : MvPolynomial NonTop4 K} (hG : ∀ u, G.degreeOf u ≤ 1)
    (a : InitialData 4 K) (haA : ∀ k : Fin 5, k ≠ r → eval a (lowerA4 (polyFn P) k) ≠ 0) :
    eval a (clFull P r G) =
      (∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k)) * eval (uProf P a r) G := by
  have hsum_G : eval (uProf P a r) G =
      ∑ d ∈ G.support, G.coeff d * ∏ u : NonTop4, (uProf P a r u) ^ d u := by
    conv_lhs => rw [G.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ d.support)]
    · exact Finset.prod_congr rfl fun u _ ↦ by rw [map_pow, eval_X]
    · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
  rw [hsum_G, Finset.mul_sum]; unfold clFull; rw [map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, eval_C, map_prod]
  have hden : (∏ u : NonTop4,
      if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : K)
      else eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1)))) =
      ∏ k ∈ Finset.univ.erase r, eval a (lowerA4 (polyFn P) k) := by
    have hsub : (Finset.univ.erase r).image (upSlot r) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.prod_subset hsub]
    · rw [Finset.prod_image (fun k₁ hk₁ k₂ hk₂ heq ↦
        upSlot_injective r (Finset.mem_erase.mp hk₁).1 (Finset.mem_erase.mp hk₂).1 heq)]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkr : k ≠ r := (Finset.mem_erase.mp hk).1
      rw [ite_eq_right (not_lt_upSlot hkr), missCoord_upSlot hkr]
    · intro u _ hu
      by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
      · exact ite_eq_left hw
      · exfalso; apply hu
        obtain ⟨heq, hne⟩ := eq_upSlot_of_not_lt r u hw
        exact Finset.mem_image.mpr ⟨missCoord (Fin.insertNth r true u.1),
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, heq.symm⟩
  have hpart : (∏ u : NonTop4,
      eval a (if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
        (X ⟨Fin.insertNth r true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
      else
        let k := missCoord (Fin.insertNth r true u.1)
        if d u = 0 then lowerA4 (polyFn P) k else -lowerB4 (polyFn P) k)) =
      (∏ u : NonTop4,
        if Cube.weight (Fin.insertNth r true u.1) < 4 then (1 : K)
        else eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true u.1)))) *
      (∏ u : NonTop4, (uProf P a r u) ^ d u) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
    · rw [dite_eq_left hw, ite_eq_left hw, one_mul, map_pow, eval_X, uProf_of_lt P a r u hw]
    · rw [dite_eq_right hw, ite_eq_right hw]
      obtain ⟨heq, hkr⟩ := eq_upSlot_of_not_lt r u hw
      set k := missCoord (Fin.insertNth r true u.1)
      have hdu : d u = 0 ∨ d u = 1 := by
        have hle := (monomial_le_degreeOf u hd).trans (hG u); omega
      have huZ : uProf P a r u = -eval a (lowerB4 (polyFn P) k) / eval a (lowerA4 (polyFn P) k) := by
        rw [heq, uProf_upSlot P a hkr]; rfl
      rcases hdu with hd0 | hd1
      · rw [ite_eq_left hd0, hd0, pow_zero, mul_one]
      · rw [ite_eq_right (by omega), hd1, pow_one, map_neg, huZ]
        have hAk : eval a (lowerA4 (polyFn P) k) ≠ 0 := haA k hkr
        field_simp [hAk]
  rw [hpart, hden]; ring

theorem clFull_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (i j : Fin 5) :
    clFull P i (topASub P) * clFull P j (topBSub P) =
      clFull P j (topASub P) * clFull P i (topBSub P) := by
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := ∏ k : Fin 5, lowerA4 (polyFn P) k)
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      rw [lowerA4_eq_rename_topASub hMA]
      exact (fun h0 ↦ (topASub_ne_zero' h) (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero])))) fun a ha ↦ ?_)
  have hAall : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha) k (Finset.mem_univ k)
  rw [map_sub, map_mul, map_mul,
    eval_clFull i hAdeg a (fun k _ ↦ hAall k), eval_clFull j hBdeg a (fun k _ ↦ hAall k),
    eval_clFull j hAdeg a (fun k _ ↦ hAall k), eval_clFull i hBdeg a (fun k _ ↦ hAall k)]
  have hcr := cross_uProf h a hAall i j
  linear_combination
    (∏ k ∈ Finset.univ.erase i, eval a (lowerA4 (polyFn P) k)) *
    (∏ k ∈ Finset.univ.erase j, eval a (lowerA4 (polyFn P) k)) * hcr

theorem irreducible_X_sub (v : NonTop4) : Irreducible (X v : MvPolynomial NonTop4 K) := by
  have h1 := irreducible_linear_graph (K := K) (α := (1 : MvPolynomial NonTop4 K)) (β := 0) (v := v)
    one_ne_zero (by simp) (by simp) (fun q hq _ ↦ isUnit_of_dvd_one hq)
  simpa using h1

private def u2EmbStep46 (w : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (2 : Fin 5) true w.1) < 4 then
    ⟨Fin.insertNth 2 true w.1, hw⟩
  else lowerInitSub 2 w0Sub

private lemma u2EmbStep46_lt (w : NonTop4) (hw_ne : ∀ j : Fin 4, w ≠ w3Sub j) :
    Cube.weight (Fin.insertNth (2 : Fin 5) true w.1) < 4 := by
  have hall : ∀ u : NonTop4, u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 ∨
      Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4 := by decide
  rcases hall w with h0 | h1 | h2 | h3 | hlt
  · exact absurd h0 (hw_ne 0)
  · exact absurd h1 (hw_ne 1)
  · exact absurd h2 (hw_ne 2)
  · exact absurd h3 (hw_ne 3)
  · exact hlt

private lemma u2EmbStep46_bit2 (w : NonTop4) (hw_ne : ∀ j : Fin 4, w ≠ w3Sub j) :
    (u2EmbStep46 w).1 2 = true := by
  dsimp only [u2EmbStep46]; rw [dite_eq_left (u2EmbStep46_lt w hw_ne)]; exact v5_insertNth_same 2 true w.1

private lemma u2EmbStep46_eval {P : MvPolynomial (Vertex 4) K}
    (G : MvPolynomial NonTop4 K) (hG_no : ∀ j : Fin 4, w3Sub j ∉ G.vars)
    (a : InitialData 4 K) : eval (uProf P a 2) G = eval a (rename u2EmbStep46 G) := by
  rw [eval_rename]
  refine eval_congr_vars fun w hw ↦ ?_
  have hw_ne : ∀ j : Fin 4, w ≠ w3Sub j := fun j heq ↦ hG_no j (heq ▸ hw)
  have hlt := u2EmbStep46_lt w hw_ne
  rw [uProf_of_lt P a 2 w hlt, comp_apply]
  dsimp only [u2EmbStep46]; rw [dite_eq_left hlt]

private lemma not_y1_step46_hcl2_B [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (C₀ C₁ : MvPolynomial NonTop4 K)
    (hB_full : topBSub P = X (w3Sub 1) * X (w3Sub 2) * X (w3Sub 3) * (X (w3Sub 0) * C₁ + C₀))
    (hC_no_w3 : ∀ j : Fin 4, w3Sub j ∉ C₀.vars ∧ w3Sub j ∉ C₁.vars) :
    clFull P 2 (topBSub P) =
      (-lowerB4 (polyFn P) 1) * (-lowerB4 (polyFn P) 3) * (-lowerB4 (polyFn P) 4) *
      (lowerA4 (polyFn P) 0 * rename u2EmbStep46 C₀ - lowerB4 (polyFn P) 0 * rename u2EmbStep46 C₁) := by
  have hMA := h.multiAffine
  have hBdeg := degreeOf_topBSub_le_one hMA
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := ∏ k : Fin 5, lowerA4 (polyFn P) k)
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
      rw [lowerA4_eq_rename_topASub hMA]
      exact (fun h0 ↦ (topASub_ne_zero' h) (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero])))) fun a ha ↦ ?_)
  have hAall : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
    Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha) k (Finset.mem_univ k)
  rw [map_sub, eval_clFull 2 hBdeg a (fun k _ ↦ hAall k), hB_full]
  simp only [map_mul, map_add, map_sub, map_neg, eval_X]
  rw [show w3Sub 0 = upSlot 2 0 by decide, show w3Sub 1 = upSlot 2 1 by decide,
    show w3Sub 2 = upSlot 2 3 by decide, show w3Sub 3 = upSlot 2 4 by decide,
    uProf_upSlot P a (by decide : (0 : Fin 5) ≠ 2),
    uProf_upSlot P a (by decide : (1 : Fin 5) ≠ 2),
    uProf_upSlot P a (by decide : (3 : Fin 5) ≠ 2),
    uProf_upSlot P a (by decide : (4 : Fin 5) ≠ 2),
    u2EmbStep46_eval C₀ (fun j ↦ (hC_no_w3 j).1) a, u2EmbStep46_eval C₁ (fun j ↦ (hC_no_w3 j).2) a]
  have hprod : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) =
      eval a (lowerA4 (polyFn P) 0) * eval a (lowerA4 (polyFn P) 1) *
      eval a (lowerA4 (polyFn P) 3) * eval a (lowerA4 (polyFn P) 4) := by
    have hset : (Finset.univ.erase (2 : Fin 5) : Finset (Fin 5)) = {0, 1, 3, 4} := by
      ext k; fin_cases k <;> simp
    rw [hset]
    simp [Finset.prod_insert, mul_assoc]
  rw [hprod]; unfold lowerZ; simp only [Function.comp_id]
  have h0 := hAall 0; have h1 := hAall 1; have h3 := hAall 3; have h4 := hAall 4
  generalize eval a (lowerA4 (polyFn P) 0) = a0, eval a (lowerA4 (polyFn P) 1) = a1,
    eval a (lowerA4 (polyFn P) 3) = a3, eval a (lowerA4 (polyFn P) 4) = a4,
    eval a (lowerB4 (polyFn P) 0) = b0, eval a (lowerB4 (polyFn P) 1) = b1,
    eval a (lowerB4 (polyFn P) 3) = b3, eval a (lowerB4 (polyFn P) 4) = b4,
    eval a (rename u2EmbStep46 C₀) = c0, eval a (rename u2EmbStep46 C₁) = c1 at h0 h1 h3 h4 ⊢
  field_simp [h0, h1, h3, h4]; ring

private lemma not_y1_step46_hF2_dvd_cl2B [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    (hF_star : ∀ d : Fin 4, (∃ v ∈ F.vars, v.1 d = false) ∧ (∃ v ∈ F.vars, v.1 d = true))
    (B1 : MvPolynomial NonTop4 K)
    (hB1 : topBSub P = X (w3Sub 1) * B1)
    (hB1_deg : ∀ v, B1.degreeOf v ≤ 1)
    (hB1_no1 : w3Sub 1 ∉ B1.vars)
    (hAy1_ne : evalZeroVar (w3Sub 1) (topASub P) ≠ 0)
    (hnd_all : ∀ m r : Fin 5, r ≠ m →
      ¬ rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r ∧
      ¬ rename (lowerInitSub m) F ∣ lowerB4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub m) F ∣ rename (lowerInitSub r) (wronskianSub P s)) :
    rename (lowerInitSub 2) F ∣ clFull P 2 (topBSub P) := by
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  set F2 := rename (lowerInitSub 2) F
  have hF2_irr : Irreducible F2 := irreducible_rename_of_injective (lowerInitSub_injective 2) hF_irr
  have hF2_prime : Prime F2 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF2_irr
  have hF2_dvd_B2 : F2 ∣ lowerB4 (polyFn P) 2 := by
    rw [lowerB4_eq_rename_topBSub hMA]; obtain ⟨q, hq⟩ := hF_dvd
    exact ⟨rename (lowerInitSub 2) q, by rw [hq, map_mul]⟩
  have hF2_nd_Au0 : ¬ F2 ∣ clearedUpperZero P 0 2 (topASub P) := by
    obtain ⟨v0, hv0F, hv0b⟩ := (hF_star (dIdx5 2 0 (by decide))).1
    exact not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (0 : Fin 5) ≠ 2) hv0F hv0b
      (fun r hr2 _ ↦ ⟨(hnd_all 2 r hr2).1, fun _ ↦ (hnd_all 2 r hr2).2.2 _⟩) hAdeg
      (by simpa [show upSlot 0 2 = w3Sub 1 by decide] using hAy1_ne)
  have hF2_nd_cl0A : ¬ F2 ∣ clFull P 0 (topASub P) := by
    intro hdvd; apply hF2_nd_Au0
    have hdec_cl0A : clFull P 0 (topASub P) =
        lowerA4 (polyFn P) 2 * clearedUpperZero P 0 2 (topASub P) -
        lowerB4 (polyFn P) 2 * clearedUpperZero P 0 2 (pderiv (w3Sub 1) (topASub P)) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := ∏ k : Fin 5, lowerA4 (polyFn P) k)
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
          rw [lowerA4_eq_rename_topASub hMA]
          exact (fun h0 ↦ (topASub_ne_zero' h) (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero])))) fun a ha ↦ ?_)
      have hAall : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
        Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha) k (Finset.mem_univ k)
      rw [map_sub, map_sub, map_mul, map_mul, eval_clFull 0 hAdeg a (fun k _ ↦ hAall k),
        eval_clearedUpperZero (by decide : (2 : Fin 5) ≠ 0) hAdeg a (fun k _ _ ↦ hAall k),
        eval_clearedUpperZero (by decide : (2 : Fin 5) ≠ 0)
          (fun v ↦ (degreeOf_pderiv_le' (w3Sub 1) v _).trans (hAdeg v)) a (fun k _ _ ↦ hAall k)]
      have hA_ev : eval (uProf P a 0) (topASub P) =
          eval (update (uProf P a 0) (upSlot 0 2) 0) (topASub P) +
          (-eval a (lowerB4 (polyFn P) 2) / eval a (lowerA4 (polyFn P) 2)) *
          eval (update (uProf P a 0) (upSlot 0 2) 0) (pderiv (w3Sub 1) (topASub P)) := by
        have hdec := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 1))
        have hc : eval (uProf P a 0) (pderiv (w3Sub 1) (topASub P)) =
            eval (update (uProf P a 0) (upSlot 0 2) 0) (pderiv (w3Sub 1) (topASub P)) :=
          eval_congr_vars fun w hw ↦
            (by symm; apply update_of_ne; intro h_u; rw [h_u] at hw; rw [← show w3Sub 1 = upSlot 0 2 by decide] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w3Sub 1)) hw)
        conv_lhs => rw [hdec]
        rw [map_add, map_mul, eval_X, eval_evalZeroVar, hc,
          show w3Sub 1 = upSlot 0 2 by decide, uProf_upSlot P a (by decide : (2 : Fin 5) ≠ 0)]
        unfold lowerZ; simp only [Function.comp_id]; ring
      have hprod : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) =
          eval a (lowerA4 (polyFn P) 2) *
          (∏ k ∈ (Finset.univ.erase (0 : Fin 5)).erase 2, eval a (lowerA4 (polyFn P) k)) := by
        rw [← Finset.mul_prod_erase (a := 2) (Finset.univ.erase (0 : Fin 5)) (fun k ↦ eval a (lowerA4 (polyFn P) k)) (by decide)]
      rw [hA_ev, hprod]; have hA2 := hAall 2
      generalize eval a (lowerA4 (polyFn P) 2) = a2, eval a (lowerB4 (polyFn P) 2) = b2,
        (∏ k ∈ (Finset.univ.erase (0 : Fin 5)).erase 2, eval a (lowerA4 (polyFn P) k)) = pr,
        eval (update (uProf P a 0) (upSlot 0 2) 0) (topASub P) = xA,
        eval (update (uProf P a 0) (upSlot 0 2) 0) (pderiv (w3Sub 1) (topASub P)) = xAp at hA2 ⊢
      field_simp [hA2]; ring
    have h1 : lowerA4 (polyFn P) 2 * clearedUpperZero P 0 2 (topASub P) =
        clFull P 0 (topASub P) + lowerB4 (polyFn P) 2 * clearedUpperZero P 0 2 (pderiv (w3Sub 1) (topASub P)) := by
      rw [hdec_cl0A, sub_add_cancel]
    exact (hF2_prime.dvd_or_dvd (by rw [h1]; exact dvd_add hdvd (dvd_mul_of_dvd_left hF2_dvd_B2 _))).resolve_left
      (not_dvd_lowerA4_self h hF_irr hF_dvd 2)
  have hF2_dvd_cl0B : F2 ∣ clFull P 0 (topBSub P) := by
    have hcl0_B : clFull P 0 (topBSub P) = -lowerB4 (polyFn P) 2 * clearedUpperZero P 0 2 B1 := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := ∏ k : Fin 5, lowerA4 (polyFn P) k)
        (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
          rw [lowerA4_eq_rename_topASub hMA]
          exact (fun h0 ↦ (topASub_ne_zero' h) (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero])))) fun a ha ↦ ?_)
      have hAall : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
        Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha) k (Finset.mem_univ k)
      rw [map_sub, map_mul, map_neg, eval_clFull 0 hBdeg a (fun k _ ↦ hAall k),
        eval_clearedUpperZero (by decide : (2 : Fin 5) ≠ 0) hB1_deg a (fun k _ _ ↦ hAall k)]
      have hB_ev : eval (uProf P a 0) (topBSub P) =
          (-eval a (lowerB4 (polyFn P) 2) / eval a (lowerA4 (polyFn P) 2)) *
          eval (update (uProf P a 0) (upSlot 0 2) 0) B1 := by
        rw [hB1, map_mul, eval_X, show w3Sub 1 = upSlot 0 2 by decide,
          uProf_upSlot P a (by decide : (2 : Fin 5) ≠ 0)]
        have hc : eval (uProf P a 0) B1 = eval (update (uProf P a 0) (upSlot 0 2) 0) B1 :=
          eval_congr_vars fun w hw ↦
            (by symm; apply update_of_ne; intro h_u; rw [h_u] at hw; rw [← show w3Sub 1 = upSlot 0 2 by decide] at hw; exact hB1_no1 hw)
        rw [hc]; rfl
      have hprod : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) =
          eval a (lowerA4 (polyFn P) 2) *
          (∏ k ∈ (Finset.univ.erase (0 : Fin 5)).erase 2, eval a (lowerA4 (polyFn P) k)) := by
        rw [← Finset.mul_prod_erase (a := 2) (Finset.univ.erase (0 : Fin 5)) (fun k ↦ eval a (lowerA4 (polyFn P) k)) (by decide)]
      rw [hB_ev, hprod]; have hA2 := hAall 2
      generalize eval a (lowerA4 (polyFn P) 2) = a2, eval a (lowerB4 (polyFn P) 2) = b2,
        (∏ k ∈ (Finset.univ.erase (0 : Fin 5)).erase 2, eval a (lowerA4 (polyFn P) k)) = pr,
        eval (update (uProf P a 0) (upSlot 0 2) 0) B1 = xB at hA2 ⊢
      field_simp [hA2]; ring
    rw [hcl0_B]; exact dvd_mul_of_dvd_left (dvd_neg.mpr hF2_dvd_B2) _
  have hcr := clFull_cross h 0 2
  have hd : F2 ∣ clFull P 0 (topASub P) * clFull P 2 (topBSub P) := by
    rw [hcr]; exact dvd_mul_of_dvd_right hF2_dvd_cl0B _
  exact (hF2_prime.dvd_or_dvd hd).resolve_left hF2_nd_cl0A

private lemma wronskian_mul_left_eq_zero {R : Type*} [CommRing R]
    {A0 B0 A0' B0' X0 Y0 : R}
    (h1 : A0 * X0 - B0 * Y0 = 0) (h2 : A0' * X0 - B0' * Y0 = 0) :
    (A0' * B0 - A0 * B0') * X0 = 0 := by
  linear_combination B0 * h2 - B0' * h1

private lemma wronskian_mul_right_eq_zero {R : Type*} [CommRing R]
    {A0 B0 A0' B0' X0 Y0 : R}
    (h1 : A0 * X0 - B0 * Y0 = 0) (h2 : A0' * X0 - B0' * Y0 = 0) :
    (A0' * B0 - A0 * B0') * Y0 = 0 := by
  linear_combination A0 * h2 - A0' * h1

private lemma eq_zero_of_rename_u2EmbStep46_eq_zero [Infinite K]
    (C : MvPolynomial NonTop4 K) (hno : ∀ j : Fin 4, w3Sub j ∉ C.vars)
    (h0 : rename u2EmbStep46 C = 0) : C = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
  let a : InitialData 4 K := fun x ↦
    if hx : x.1 2 = true then g ⟨Fin.removeNth 2 x.1, removeNth_ne_top4V (2 : Fin 5) x⟩ else 0
  have hev := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_rename] at hev
  have hcongr : eval (a ∘ u2EmbStep46) C = eval g C := eval_congr_vars fun w hw ↦ by
    have hw_ne : ∀ j : Fin 4, w ≠ w3Sub j := fun j heq ↦ hno j (heq ▸ hw)
    have hlt := u2EmbStep46_lt w hw_ne
    simp only [comp_apply, u2EmbStep46, dite_eq_left hlt, a]
    rw [dite_eq_left (v5_insertNth_same 2 true w.1)]
    exact congrArg g (Subtype.ext (v5_removeNth_insertNth 2 true w.1))
  rwa [hcongr] at hev

set_option maxHeartbeats 800000 in
private lemma not_y1_step46_hlin_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    (hF_star : ∀ d : Fin 4, (∃ v ∈ F.vars, v.1 d = false) ∧ (∃ v ∈ F.vars, v.1 d = true))
    (B1 C₀ C₁ : MvPolynomial NonTop4 K)
    (hB1 : topBSub P = X (w3Sub 1) * B1)
    (hB1_deg : ∀ v, B1.degreeOf v ≤ 1)
    (hB1_no1 : w3Sub 1 ∉ B1.vars)
    (hB_full : topBSub P = X (w3Sub 1) * X (w3Sub 2) * X (w3Sub 3) * (X (w3Sub 0) * C₁ + C₀))
    (hC_no_w3 : ∀ j : Fin 4, w3Sub j ∉ C₀.vars ∧ w3Sub j ∉ C₁.vars)
    (hAy1_ne : evalZeroVar (w3Sub 1) (topASub P) ≠ 0)
    (hnd_all : ∀ m r : Fin 5, r ≠ m →
      ¬ rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r ∧
      ¬ rename (lowerInitSub m) F ∣ lowerB4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub m) F ∣ rename (lowerInitSub r) (wronskianSub P s)) :
    lowerA4 (polyFn P) 0 * rename u2EmbStep46 C₀ - lowerB4 (polyFn P) 0 * rename u2EmbStep46 C₁ = 0 := by
  have hMA := h.multiAffine
  have hF2_prime : Prime (rename (lowerInitSub 2) F) :=
    (irreducible_rename_of_injective (lowerInitSub_injective 2) hF_irr).prime
  have hcl2_B := not_y1_step46_hcl2_B h C₀ C₁ hB_full hC_no_w3
  have hF2_dvd_cl2B := not_y1_step46_hF2_dvd_cl2B h hF_irr hF_dvd hF_star B1 hB1 hB1_deg hB1_no1 hAy1_ne hnd_all
  rw [hcl2_B] at hF2_dvd_cl2B
  have hF2_dvd_lin : rename (lowerInitSub 2) F ∣
      lowerA4 (polyFn P) 0 * rename u2EmbStep46 C₀ - lowerB4 (polyFn P) 0 * rename u2EmbStep46 C₁ := by
    refine (hF2_prime.dvd_or_dvd hF2_dvd_cl2B).resolve_left fun hd ↦ ?_
    rcases hF2_prime.dvd_or_dvd hd with hd1 | hd4
    · rcases hF2_prime.dvd_or_dvd hd1 with hd1' | hd3
      · exact (hnd_all 2 1 (by decide)).2.1 (dvd_neg.mp hd1')
      · exact (hnd_all 2 3 (by decide)).2.1 (dvd_neg.mp hd3)
    · exact (hnd_all 2 4 (by decide)).2.1 (dvd_neg.mp hd4)
  obtain ⟨v0, hv0F, hv0_t⟩ := (hF_star 0).2
  have hx0_F2 : lowerInitSub 2 v0 ∈ (rename (lowerInitSub 2) F).vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective 2) F v0).mpr hv0F
  have hx0_bit0 : (lowerInitSub 2 v0).1 0 = true := by
    rw [lowerInitSub_bit 2 0 (by decide) v0, show dIdx5 2 0 (by decide) = 0 by decide]; exact hv0_t
  have hx0_bit2 : (lowerInitSub 2 v0).1 2 = false := lowerInitSub_bit_self 2 v0
  have hx0_not_lin : lowerInitSub 2 v0 ∉
      (lowerA4 (polyFn P) 0 * rename u2EmbStep46 C₀ - lowerB4 (polyFn P) 0 * rename u2EmbStep46 C₁).vars := by
    have hnotL0 (G : MvPolynomial NonTop4 K) : lowerInitSub 2 v0 ∉ (rename (lowerInitSub 0) G).vars := fun hm ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) G hm)
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) hw
      rw [lowerInitSub_bit_self 0 w, hx0_bit0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have hnotU2 (G : MvPolynomial NonTop4 K) (hno : ∀ j : Fin 4, w3Sub j ∉ G.vars) :
        lowerInitSub 2 v0 ∉ (rename u2EmbStep46 G).vars := fun hm ↦ by
      obtain ⟨w, hwG, hw⟩ := Finset.mem_image.mp (vars_rename u2EmbStep46 G hm)
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 2) hw
      rw [u2EmbStep46_bit2 w (fun j heq ↦ hno j (heq ▸ hwG)), hx0_bit2] at hb
      exact (fun h ↦ Bool.noConfusion h) hb
    intro hm
    rcases Finset.mem_union.mp (vars_sub_subset _ hm) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
      · rw [lowerA4_eq_rename_topASub hMA] at h1a; exact hnotL0 _ h1a
      · exact hnotU2 C₀ (fun j ↦ (hC_no_w3 j).1) h1b
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h2a | h2b
      · rw [lowerB4_eq_rename_topBSub hMA] at h2a; exact hnotL0 _ h2a
      · exact hnotU2 C₁ (fun j ↦ (hC_no_w3 j).2) h2b
  by_contra hne
  exact notMem_vars_of_dvd hne hF2_dvd_lin hx0_not_lin hx0_F2

private lemma not_y1_step46_hpd_eq {A0 B0 : MvPolynomial (InitialVertex 4) K}
    {C₀ C₁ : MvPolynomial NonTop4 K}
    (hC_no_w3 : ∀ j : Fin 4, w3Sub j ∉ C₀.vars ∧ w3Sub j ∉ C₁.vars)
    (hlin_zero : A0 * rename u2EmbStep46 C₀ - B0 * rename u2EmbStep46 C₁ = 0) :
    pderiv (lowerInitSub 0 (w3Sub 1)) A0 * rename u2EmbStep46 C₀ -
    pderiv (lowerInitSub 0 (w3Sub 1)) B0 * rename u2EmbStep46 C₁ = 0 := by
  have hp1_bit2 : (lowerInitSub 0 (w3Sub 1)).1 2 = false := by
    rw [lowerInitSub_bit 0 2 (by decide) (w3Sub 1), show dIdx5 0 2 (by decide) = 1 by decide]
    decide
  have hpd_u2 (G : MvPolynomial NonTop4 K) (hno : ∀ j : Fin 4, w3Sub j ∉ G.vars) :
      pderiv (lowerInitSub 0 (w3Sub 1)) (rename u2EmbStep46 G) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    obtain ⟨w, hwG, hw⟩ := Finset.mem_image.mp (vars_rename u2EmbStep46 G hm)
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 2) hw
    rw [u2EmbStep46_bit2 w (fun j heq ↦ hno j (heq ▸ hwG)), hp1_bit2] at hb
    exact (fun h ↦ Bool.noConfusion h) hb
  have hpd_eq := congrArg (pderiv (lowerInitSub 0 (w3Sub 1))) hlin_zero
  rw [map_zero, map_sub, pderiv_mul, pderiv_mul,
    hpd_u2 C₀ (fun j ↦ (hC_no_w3 j).1), hpd_u2 C₁ (fun j ↦ (hC_no_w3 j).2),
    mul_zero, add_zero, mul_zero, add_zero] at hpd_eq
  exact hpd_eq

set_option maxHeartbeats 800000 in
/-- Helper for `not_y1_dvd_B_of_full_star_F` (Steps 4–6): keeps `B1, C₀, C₁` abstract to avoid `whnf` blow-up. -/
private theorem not_y1_dvd_B_of_full_star_F_step46 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    (hF_star : ∀ d : Fin 4, (∃ v ∈ F.vars, v.1 d = false) ∧ (∃ v ∈ F.vars, v.1 d = true))
    (B1 C₀ C₁ : MvPolynomial NonTop4 K)
    (hB1 : topBSub P = X (w3Sub 1) * B1)
    (hB1_deg : ∀ v, B1.degreeOf v ≤ 1)
    (hB1_no1 : w3Sub 1 ∉ B1.vars)
    (hB_full : topBSub P = X (w3Sub 1) * X (w3Sub 2) * X (w3Sub 3) * (X (w3Sub 0) * C₁ + C₀))
    (hC_not_both : ¬ (C₀ = 0 ∧ C₁ = 0))
    (hC_no_w3 : ∀ j : Fin 4, w3Sub j ∉ C₀.vars ∧ w3Sub j ∉ C₁.vars)
    (hAy1_ne : evalZeroVar (w3Sub 1) (topASub P) ≠ 0)
    (hnd_all : ∀ m r : Fin 5, r ≠ m →
      ¬ rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r ∧
      ¬ rename (lowerInitSub m) F ∣ lowerB4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub m) F ∣ rename (lowerInitSub r) (wronskianSub P s)) :
    False := by
  have hMA := h.multiAffine
  have hlin_zero := not_y1_step46_hlin_zero h hF_irr hF_dvd hF_star B1 C₀ C₁ hB1 hB1_deg hB1_no1 hB_full hC_no_w3 hAy1_ne hnd_all
  have hpd_eq := not_y1_step46_hpd_eq hC_no_w3 hlin_zero
  have hpdA : pderiv (lowerInitSub 0 (w3Sub 1)) (lowerA4 (polyFn P) 0) =
      rename (lowerInitSub 0) (pderiv (w3Sub 1) (topASub P)) := by
    rw [lowerA4_eq_rename_topASub hMA]
    exact pderiv_rename_unique (fun x ↦ (lowerInitSub_injective 0).eq_iff) (topASub P)
  have hpdB : pderiv (lowerInitSub 0 (w3Sub 1)) (lowerB4 (polyFn P) 0) =
      rename (lowerInitSub 0) (pderiv (w3Sub 1) (topBSub P)) := by
    rw [lowerB4_eq_rename_topBSub hMA]
    exact pderiv_rename_unique (fun x ↦ (lowerInitSub_injective 0).eq_iff) (topBSub P)
  have hW_ne : rename (lowerInitSub 0) (wronskianSub P (w3Sub 1)) ≠ 0 :=
    fun h0 ↦ wronskianSub_ne_zero h.irreducible h.fullSupport hMA (w3Sub 1)
      (rename_injective _ (lowerInitSub_injective 0) (by rw [h0, map_zero]))
  have hW_eq : rename (lowerInitSub 0) (wronskianSub P (w3Sub 1)) =
      pderiv (lowerInitSub 0 (w3Sub 1)) (lowerA4 (polyFn P) 0) * lowerB4 (polyFn P) 0 -
      lowerA4 (polyFn P) 0 * pderiv (lowerInitSub 0 (w3Sub 1)) (lowerB4 (polyFn P) 0) := by
    rw [wronskianSub, map_sub, map_mul, map_mul, ← hpdA, ← hpdB,
      ← lowerA4_eq_rename_topASub hMA, ← lowerB4_eq_rename_topBSub hMA]
  have hW_C0 : rename (lowerInitSub 0) (wronskianSub P (w3Sub 1)) * rename u2EmbStep46 C₀ = 0 := by
    rw [hW_eq]; exact wronskian_mul_left_eq_zero hlin_zero hpd_eq
  have hW_C1 : rename (lowerInitSub 0) (wronskianSub P (w3Sub 1)) * rename u2EmbStep46 C₁ = 0 := by
    rw [hW_eq]; exact wronskian_mul_right_eq_zero hlin_zero hpd_eq
  exact hC_not_both
    ⟨eq_zero_of_rename_u2EmbStep46_eq_zero C₀ (fun j ↦ (hC_no_w3 j).1) ((mul_eq_zero.mp hW_C0).resolve_left hW_ne),
     eq_zero_of_rename_u2EmbStep46_eq_zero C₁ (fun j ↦ (hC_no_w3 j).2) ((mul_eq_zero.mp hW_C1).resolve_left hW_ne)⟩

set_option maxHeartbeats 800000 in
/-- **Sub-branch 4a-1 (`y₁ ∣ B` with full-signature `****` factor `F ∣ B`):** impossible! -/
theorem not_y1_dvd_B_of_full_star_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hBy1 : evalZeroVar (w3Sub 1) (topBSub P) = 0)
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    (hF_star : ∀ d : Fin 4, (∃ v ∈ F.vars, v.1 d = false) ∧ (∃ v ∈ F.vars, v.1 d = true)) :
    False := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hF_deg : ∀ v, F.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hF_dvd v).trans (hBdeg v)
  have hcop := coprime_topABSub h.irreducible h.fullSupport hMA
  have hAy_ne_of_By_zero (j : Fin 4) (hBy : evalZeroVar (w3Sub j) (topBSub P) = 0) :
      evalZeroVar (w3Sub j) (topASub P) ≠ 0 := fun hAy ↦ by
    have hXA : X (w3Sub j) ∣ topASub P := ⟨pderiv (w3Sub j) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub j)); rwa [hAy, add_zero] at h1⟩
    have hXB : X (w3Sub j) ∣ topBSub P := ⟨pderiv (w3Sub j) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub j)); rwa [hBy, add_zero] at h1⟩
    have hu := hcop.2.2 (X (w3Sub j)) hXA hXB
    obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  have hnd_all (m r : Fin 5) (hrm : r ≠ m) :
      ¬ rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r ∧
      ¬ rename (lowerInitSub m) F ∣ lowerB4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub m) F ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    have hex := (hF_star (dIdx5 m r hrm)).2
    refine ⟨?_, ?_, fun s ↦ not_dvd_lower_of_exists_bit_true hrm hex
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    · rw [lowerA4_eq_rename_topASub hMA]
      exact not_dvd_lower_of_exists_bit_true hrm hex (topASub_ne_zero' h)
    · rw [lowerB4_eq_rename_topBSub hMA]
      exact not_dvd_lower_of_exists_bit_true hrm hex hBne
  -- Step 1: On `H₂ = {F(L₂) = 0}`, `U₀` has `y₁ = Z₂ = 0` (`B(U₀) = 0, A(U₀) ≠ 0` → `T = 0`),
  -- so `B(U₃) = 0` on `H₂` → `y₂ ∣ B`!
  have hBy2 : evalZeroVar (w3Sub 2) (topBSub P) = 0 := by
    obtain ⟨v3, hv3F, hv3b⟩ := (hF_star (dIdx5 2 3 (by decide))).1
    obtain ⟨v0, hv0F, hv0b⟩ := (hF_star (dIdx5 2 0 (by decide))).1
    have hnd_Au0 : ¬ rename (lowerInitSub 2) F ∣ clearedUpperZero P 0 2 (topASub P) :=
      not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (0 : Fin 5) ≠ 2) hv0F hv0b
        (fun r hr2 _ ↦ ⟨(hnd_all 2 r hr2).1, fun _ ↦ (hnd_all 2 r hr2).2.2 _⟩) hAdeg
        (by simpa [show upSlot 0 2 = w3Sub 1 by decide] using hAy_ne_of_By_zero 1 hBy1)
    have h0 := eq_zero_of_eval_upperZero_on_F_nd h hF_irr hF_dvd (m := 2) (u := 3) (by decide)
      hv3F hv3b (fun r hr2 _ ↦ ⟨(hnd_all 2 r hr2).1, fun _ ↦ (hnd_all 2 r hr2).2.2 _⟩)
      (G := lowerA4 (polyFn P) 3 * clearedUpperZero P 0 2 (topASub P))
      (fun hd ↦ ((UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_rename_of_injective (lowerInitSub_injective 2) hF_irr)).dvd_or_dvd hd).elim
        (hnd_all 2 3 (by decide)).1 hnd_Au0)
      (topBSub P) fun a hF1 hA' hG' ↦ by
        set a' := update a (lowerInitSub 2 v3)
          (-eval a (evalZeroVar (lowerInitSub 2 v3) (rename (lowerInitSub 2) F)) /
            eval a (pderiv (lowerInitSub 2 v3) (rename (lowerInitSub 2) F)))
        have hF2_deg : (rename (lowerInitSub 2) F).degreeOf (lowerInitSub 2 v3) ≤ 1 :=
          (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 2) v3).le.trans (hF_deg v3)
        have hF2_0 : eval a' (rename (lowerInitSub 2) F) = 0 := eval_ratSub_self hF2_deg a hF1
        obtain ⟨q, hq⟩ := hF_dvd
        have hB2_0 : eval a' (lowerB4 (polyFn P) 2) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hF2_0, zero_mul]
        have hZ2_0 : lowerZ P id a' 2 = 0 := by unfold lowerZ; simp only [Function.comp_id]; rw [hB2_0, neg_zero, zero_div]
        have hAall : ∀ k : Fin 5, eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦ by
          by_cases hk3 : k = 3
          · subst hk3; exact left_ne_zero_of_mul (by simpa only [map_mul] using hG')
          · exact hA' k hk3
        have hAu0 : eval (uProf P a' 0) (topASub P) ≠ 0 := by
          have hcl := right_ne_zero_of_mul (by simpa only [map_mul] using hG')
          rw [eval_clearedUpperZero (by decide : (2 : Fin 5) ≠ 0) hAdeg a' (fun k _ _ ↦ hAall k)] at hcl
          have hne := right_ne_zero_of_mul hcl
          have hu0_z : uProf P a' 0 (upSlot 0 2) = 0 := by
            rw [uProf_upSlot P a' (by decide : (2 : Fin 5) ≠ 0), hZ2_0]
          exact eval_ne_zero_of_update_zero hu0_z hne
        have hBu0 : eval (uProf P a' 0) (topBSub P) = 0 := by
          have hdec := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 1))
          rw [hBy1, add_zero] at hdec
          rw [hdec, map_mul, eval_X, show w3Sub 1 = upSlot 0 2 by decide,
            uProf_upSlot P a' (by decide : (2 : Fin 5) ≠ 0), hZ2_0, zero_mul]
        have hcr := cross_uProf h a' hAall 0 3
        rw [hBu0, mul_zero] at hcr
        have hBu3 := (mul_eq_zero.mp hcr).resolve_left hAu0
        have hu3_z : uProf P a' 3 (upSlot 3 2) = 0 := by
          rw [uProf_upSlot P a' (by decide : (2 : Fin 5) ≠ 3), hZ2_0]
        exact eval_update_zero_eq_zero hu3_z hBu3
    simpa [show upSlot 3 2 = w3Sub 2 by decide] using h0
  -- Step 2: On `H₃ = {F(L₃) = 0}`, `U₀` has `y₂ = Z₃ = 0` (`B(U₀) = 0, A(U₀) ≠ 0` → `T = 0`),
  -- so `B(U₄) = 0` on `H₃` → `y₃ ∣ B`!
  have hBy3 : evalZeroVar (w3Sub 3) (topBSub P) = 0 := by
    obtain ⟨v4, hv4F, hv4b⟩ := (hF_star (dIdx5 3 4 (by decide))).1
    obtain ⟨v0, hv0F, hv0b⟩ := (hF_star (dIdx5 3 0 (by decide))).1
    have hnd_Au0 : ¬ rename (lowerInitSub 3) F ∣ clearedUpperZero P 0 3 (topASub P) :=
      not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (0 : Fin 5) ≠ 3) hv0F hv0b
        (fun r hr3 _ ↦ ⟨(hnd_all 3 r hr3).1, fun _ ↦ (hnd_all 3 r hr3).2.2 _⟩) hAdeg
        (by simpa [show upSlot 0 3 = w3Sub 2 by decide] using hAy_ne_of_By_zero 2 hBy2)
    have h0 := eq_zero_of_eval_upperZero_on_F_nd h hF_irr hF_dvd (m := 3) (u := 4) (by decide)
      hv4F hv4b (fun r hr3 _ ↦ ⟨(hnd_all 3 r hr3).1, fun _ ↦ (hnd_all 3 r hr3).2.2 _⟩)
      (G := lowerA4 (polyFn P) 4 * clearedUpperZero P 0 3 (topASub P))
      (fun hd ↦ ((UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_rename_of_injective (lowerInitSub_injective 3) hF_irr)).dvd_or_dvd hd).elim
        (hnd_all 3 4 (by decide)).1 hnd_Au0)
      (topBSub P) fun a hF1 hA' hG' ↦ by
        set a' := update a (lowerInitSub 3 v4)
          (-eval a (evalZeroVar (lowerInitSub 3 v4) (rename (lowerInitSub 3) F)) /
            eval a (pderiv (lowerInitSub 3 v4) (rename (lowerInitSub 3) F)))
        have hF3_deg : (rename (lowerInitSub 3) F).degreeOf (lowerInitSub 3 v4) ≤ 1 :=
          (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 3) v4).le.trans (hF_deg v4)
        have hF3_0 : eval a' (rename (lowerInitSub 3) F) = 0 := eval_ratSub_self hF3_deg a hF1
        obtain ⟨q, hq⟩ := hF_dvd
        have hB3_0 : eval a' (lowerB4 (polyFn P) 3) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hF3_0, zero_mul]
        have hZ3_0 : lowerZ P id a' 3 = 0 := by unfold lowerZ; simp only [Function.comp_id]; rw [hB3_0, neg_zero, zero_div]
        have hAall : ∀ k : Fin 5, eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦ by
          by_cases hk4 : k = 4
          · subst hk4; exact left_ne_zero_of_mul (by simpa only [map_mul] using hG')
          · exact hA' k hk4
        have hAu0 : eval (uProf P a' 0) (topASub P) ≠ 0 := by
          have hcl := right_ne_zero_of_mul (by simpa only [map_mul] using hG')
          rw [eval_clearedUpperZero (by decide : (3 : Fin 5) ≠ 0) hAdeg a' (fun k _ _ ↦ hAall k)] at hcl
          have hne := right_ne_zero_of_mul hcl
          have hu0_z : uProf P a' 0 (upSlot 0 3) = 0 := by
            rw [uProf_upSlot P a' (by decide : (3 : Fin 5) ≠ 0), hZ3_0]
          exact eval_ne_zero_of_update_zero hu0_z hne
        have hBu0 : eval (uProf P a' 0) (topBSub P) = 0 := by
          have hdec := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 2))
          rw [hBy2, add_zero] at hdec
          rw [hdec, map_mul, eval_X, show w3Sub 2 = upSlot 0 3 by decide,
            uProf_upSlot P a' (by decide : (3 : Fin 5) ≠ 0), hZ3_0, zero_mul]
        have hcr := cross_uProf h a' hAall 0 4
        rw [hBu0, mul_zero] at hcr
        have hBu4 := (mul_eq_zero.mp hcr).resolve_left hAu0
        have hu4_z : uProf P a' 4 (upSlot 4 3) = 0 := by
          rw [uProf_upSlot P a' (by decide : (3 : Fin 5) ≠ 4), hZ3_0]
        exact eval_update_zero_eq_zero hu4_z hBu4
    simpa [show upSlot 4 3 = w3Sub 3 by decide] using h0
  -- Step 3: Factor `B = X y₁ * X y₂ * X y₃ * (X y₀ * C₁ + C₀)` with `y₀..y₃ ∉ C₀.vars ∪ C₁.vars`!
  set B1 := pderiv (w3Sub 1) (topBSub P)
  have hB1 : topBSub P = X (w3Sub 1) * B1 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 1)); rwa [hBy1, add_zero] at h1
  have hB1_deg : ∀ v, B1.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le hBne ⟨X (w3Sub 1), by rw [hB1, mul_comm]⟩ v).trans (hBdeg v)
  have hB1_y2 : evalZeroVar (w3Sub 2) B1 = 0 := by
    have h1 := congrArg (evalZeroVar (w3Sub 2)) hB1
    rw [hBy2, map_mul, evalZeroVar, aeval_X, ite_eq_right (by decide : w3Sub 1 ≠ w3Sub 2)] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (X_ne_zero _)
  set B2 := pderiv (w3Sub 2) B1
  have hB2 : B1 = X (w3Sub 2) * B2 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB1_deg (w3Sub 2)); rwa [hB1_y2, add_zero] at h1
  have hB2_deg : ∀ v, B2.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le (right_ne_zero_of_mul (hB1 ▸ hBne)) ⟨X (w3Sub 2), by rw [hB2, mul_comm]⟩ v).trans (hB1_deg v)
  have hB2_y3 : evalZeroVar (w3Sub 3) B2 = 0 := by
    have h1 := congrArg (evalZeroVar (w3Sub 3)) (hB1.trans (by rw [hB2]))
    rw [hBy3, map_mul, map_mul, evalZeroVar, aeval_X, aeval_X,
      ite_eq_right (by decide : w3Sub 1 ≠ w3Sub 3), ite_eq_right (by decide : w3Sub 2 ≠ w3Sub 3)] at h1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_left (X_ne_zero _))).resolve_left (X_ne_zero _)
  set B3 := pderiv (w3Sub 3) B2
  have hB3 : B2 = X (w3Sub 3) * B3 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB2_deg (w3Sub 3)); rwa [hB2_y3, add_zero] at h1
  have hB3_ne : B3 ≠ 0 := by
    intro h0; apply hBne; rw [hB1, hB2, hB3, h0]; ring
  have hB3_deg : ∀ v, B3.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le (right_ne_zero_of_mul (hB2 ▸ right_ne_zero_of_mul (hB1 ▸ hBne)))
      ⟨X (w3Sub 3), by rw [hB3, mul_comm]⟩ v).trans (hB2_deg v)
  set C₁ := pderiv (w3Sub 0) B3
  set C₀ := evalZeroVar (w3Sub 0) B3
  have hB3_dec : B3 = X (w3Sub 0) * C₁ + C₀ := eq_X_mul_pderiv_add_evalZeroVar (hB3_deg (w3Sub 0))
  have hB_full : topBSub P = X (w3Sub 1) * X (w3Sub 2) * X (w3Sub 3) * (X (w3Sub 0) * C₁ + C₀) := by
    rw [hB1, hB2, hB3, hB3_dec]; ring
  have hB3_no_w3 : ∀ j : Fin 4, j ≠ 0 → w3Sub j ∉ B3.vars := by
    intro j hj
    have hB1_no1 : w3Sub 1 ∉ B1.vars := notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1))
    have hB2_no2 : w3Sub 2 ∉ B2.vars := notMem_vars_pderiv_of_degreeOf_le_one (hB1_deg (w3Sub 2))
    have hB3_no3 : w3Sub 3 ∉ B3.vars := notMem_vars_pderiv_of_degreeOf_le_one (hB2_deg (w3Sub 3))
    fin_cases j
    · exact absurd rfl hj
    · intro hmem; exact hB1_no1 (vars_pderiv_subset (w3Sub 2) B1 (vars_pderiv_subset (w3Sub 3) B2 hmem))
    · intro hmem; exact hB2_no2 (vars_pderiv_subset (w3Sub 3) B2 hmem)
    · exact hB3_no3
  have hC_no_w3 (j : Fin 4) : w3Sub j ∉ C₀.vars ∧ w3Sub j ∉ C₁.vars := by
    by_cases hj0 : j = 0
    · subst hj0
      exact ⟨notMem_vars_evalZeroVar (w3Sub 0) B3, notMem_vars_pderiv_of_degreeOf_le_one (hB3_deg (w3Sub 0))⟩
    · exact ⟨fun hm ↦ hB3_no_w3 j hj0 (vars_evalZeroVar_subset (w3Sub 0) B3 hm),
        fun hm ↦ hB3_no_w3 j hj0 (vars_pderiv_subset (w3Sub 0) B3 hm)⟩
  exact not_y1_dvd_B_of_full_star_F_step46 h hF_irr hF_dvd hF_star B1 C₀ C₁ hB1 hB1_deg
    (notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1))) hB_full
    (fun ⟨h0, h1⟩ ↦ hB3_ne (by rw [hB3_dec, h0, h1, mul_zero, add_zero]))
    hC_no_w3 (hAy_ne_of_By_zero 1 hBy1) hnd_all



end LeafBetaH2ClassAconstBranchIDeadInternal

end BranchIDead

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
