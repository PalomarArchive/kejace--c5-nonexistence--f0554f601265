module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart6

/-!
# Branch `(I-dead)`, Part 7: Case 3c direct-coordinate and linear-factor elimination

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

set_option maxHeartbeats 800000 in
/-- Case 3c helper 1: given `F = X w₁₃ - X w₂₃ ∣ B`, `W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = 0`,
and `U_{i₀}` (`i₀ ∈ {2, 3}`) nondeg on `F(L₀) = 0`, kills `W_v|_{y₀=0} = 0` for any direct
coordinate `v` with `v.1 3 = true` (`u₃, w₀₃, w₁₃, w₂₃`) whose `U₁`-vertex avoids `d_{i₀}`. -/
theorem case3c_kill_direct_bit3_true [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hNotBoth01 : ¬ (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0 ∧
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0))
    (hdvd : (X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))) ∣ topBSub P)
    (hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0)
    (hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0)
    {i₀ : Fin 5} (hi₀ : i₀ = 2 ∨ i₀ = 3)
    (hi₀_nd : ¬ rename (lowerInitSub 0) (X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))) ∣
                clearedUpperZero P i₀ 0 (topASub P) ∨
              ¬ rename (lowerInitSub 0) (X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))) ∣
                clearedUpperZero P i₀ 0 (topBSub P))
    (v : NonTop4) (hv3 : v.1 3 = true)
    (hwv : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4)
    (hpi₀ : (⟨Fin.insertNth 1 true v.1, hwv⟩ : InitialVertex 4).1 i₀ = false) :
    evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  set F : MvPolynomial NonTop4 K := X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))
  have hF_irr : Irreducible F := by
    have h1 := irreducible_linear_graph (K := K) (α := (1 : MvPolynomial NonTop4 K))
      (β := -X (w2Sub 2 3 (by decide))) (v := w2Sub 1 3 (by decide))
      one_ne_zero (by simp) (by intro hm; rw [vars_neg, vars_X, Finset.mem_singleton] at hm; exact absurd hm (by decide))
      (fun q hq _ ↦ isUnit_of_dvd_one hq)
    simpa [F, sub_eq_add_neg] using h1
  have hF_vars : F.vars = {w2Sub 1 3 (by decide), w2Sub 2 3 (by decide)} := by
    ext w; constructor
    · intro hw
      have h1 := vars_sub_subset _ hw
      rw [vars_X, vars_X] at h1; simpa using h1
    · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 1 3 (by decide)) F = 1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 2 3 (by decide) ≠ w2Sub 1 3 (by decide))]
        rw [h1] at hpd; exact one_ne_zero hpd
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 2 3 (by decide)) F = -1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 1 3 (by decide) ≠ w2Sub 2 3 (by decide))]
        rw [h1] at hpd; exact neg_ne_zero.mpr one_ne_zero hpd
  have hF0_eq_F1 : rename (lowerInitSub 0) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun w hw ↦ by
      rw [hF_vars] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> decide
  set F0 := rename (lowerInitSub 0) F
  set vstar : NonTop4 := w2Sub 1 3 (by decide)
  set xstar : InitialVertex 4 := lowerInitSub 0 vstar
  have hvF : vstar ∈ F.vars := by rw [hF_vars]; simp [vstar]
  have hF0_irr : Irreducible F0 := irreducible_rename_of_injective (lowerInitSub_injective 0) hF_irr
  have hF0_deg : F0.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 0) vstar).le.trans
      ((degreeOf_dvd_le hBne hdvd vstar).trans (hBdeg vstar))
  have hxF0 : xstar ∈ F0.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 0) F vstar).mpr hvF
  have hF_true123 (d : Fin 4) (hd : d ≠ 0) : ∃ w ∈ F.vars, w.1 d = true := by
    fin_cases d
    · exact absurd rfl hd
    · exact ⟨w2Sub 1 3 (by decide), by rw [hF_vars]; simp [vstar], by decide⟩
    · exact ⟨w2Sub 2 3 (by decide), by rw [hF_vars]; simp [vstar], by decide⟩
    · exact ⟨w2Sub 1 3 (by decide), by rw [hF_vars]; simp [vstar], by decide⟩
  have hLr0 (r : Fin 5) (hr0 : r ≠ 0) :
      ¬ F0 ∣ lowerA4 (polyFn P) r ∧
      (r ≠ 1 → ∀ s : NonTop4, ¬ F0 ∣ rename (lowerInitSub r) (wronskianSub P s)) := by
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨by rw [hF0_eq_F1]; exact not_dvd_lowerA4_self h hF_irr hdvd 1, fun h1 ↦ absurd rfl h1⟩
    · have hd_ne : dIdx5 0 r hr0 ≠ 0 := by revert r hr0 hr1; decide
      have hex := hF_true123 (dIdx5 0 r hr0) hd_ne
      refine ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true hr0 hex (topASub_ne_zero' h),
        fun _ s ↦ not_dvd_lower_of_exists_bit_true hr0 hex (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
  have hU1_nd : ¬ F0 ∣ clearedUpperZero P 1 0 (topASub P) ∨ ¬ F0 ∣ clearedUpperZero P 1 0 (topBSub P) := by
    have hAB0 : evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∨ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hNotBoth01 ⟨by rw [evalZeroVar_comm', hboth.1, map_zero], by rw [evalZeroVar_comm', hboth.2, map_zero]⟩
    rcases hAB0 with hA0 | hB0
    · exact Or.inl (not_dvd_clearedUpperZero_on_F h hF_irr hdvd (by decide) hvF (by decide)
        (fun r hr0 hr1 ↦ ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩) hAdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hA0))
    · exact Or.inr (not_dvd_clearedUpperZero_on_F h hF_irr hdvd (by decide) hvF (by decide)
        (fun r hr0 hr1 ↦ ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩) hBdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hB0))
  set p : InitialVertex 4 := ⟨Fin.insertNth 1 true v.1, hwv⟩
  have hp_bit1 : p.1 1 = true := v5_insertNth_same 1 true v.1
  have hp_bit4 : p.1 4 = true := by
    change Fin.insertNth (α := fun _ ↦ Bool) (1 : Fin 5) true v.1 4 = true
    have h4 : (4 : Fin 5) = (1 : Fin 5).succAbove 3 := by decide
    rw [h4, Fin.insertNth_apply_succAbove]; exact hv3
  have hp_not_F0 : p ∉ F0.vars := fun hm ↦ by
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) F hm)
    rw [hF_vars] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) hwe
    rw [hp_bit1] at hb
    rcases hw with rfl | rfl <;> exact (fun h ↦ Bool.noConfusion h) (by simpa using hb)
  have hp_ne_xstar : p ≠ xstar := fun he ↦ hp_not_F0 (he ▸ hxF0)
  have hhi₀0 : i₀ ≠ 0 := by rcases hi₀ with rfl | rfl <;> decide
  have hhi₀1 : i₀ ≠ 1 := by rcases hi₀ with rfl | rfl <;> decide
  have hup10 : upSlot 1 0 = w3Sub 0 := by decide
  have hupi0 : upSlot i₀ 0 = w3Sub 0 := by rcases hi₀ with rfl | rfl <;> decide
  have hup14 : upSlot 1 4 = w3Sub 3 := by decide
  have hupi4 : upSlot i₀ 4 = w3Sub 3 := by rcases hi₀ with rfl | rfl <;> decide
  have hcore (Ri₀ Ru : MvPolynomial NonTop4 K)
      (hRi₀ : Ri₀ = topASub P ∨ Ri₀ = topBSub P) (hRu : Ru = topASub P ∨ Ru = topBSub P)
      (hRi₀_nd : ¬ F0 ∣ clearedUpperZero P i₀ 0 Ri₀)
      (hRu_nd : ¬ F0 ∣ clearedUpperZero P 1 0 Ru) :
      evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
    have hRi₀_deg : ∀ w, Ri₀.degreeOf w ≤ 1 := by rcases hRi₀ with rfl | rfl; exact hAdeg; exact hBdeg
    have hRu_deg : ∀ w, Ru.degreeOf w ≤ 1 := by rcases hRu with rfl | rfl; exact hAdeg; exact hBdeg
    let G : MvPolynomial (InitialVertex 4) K :=
      lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 *
      clearedUpperZero P i₀ 0 Ri₀ * clearedUpperZero P 1 0 Ru
    have hG_nd : ¬ F0 ∣ G := fun hd ↦ by
      have hp0 := hF0_irr.prime
      rcases hp0.dvd_or_dvd hd with hL | hR
      · rcases hp0.dvd_or_dvd hL with hL2 | hR2
        · rcases hp0.dvd_or_dvd hL2 with hA0 | hA1
          · exact not_dvd_lowerA4_self h hF_irr hdvd 0 hA0
          · exact (hLr0 1 (by decide)).1 hA1
        · exact hRi₀_nd hR2
      · exact hRu_nd hR
    have hW0 : evalZeroVar (upSlot 1 0) (wronskianSub P v) = 0 := by
      refine eq_zero_of_eval_upperZero_on_F_nd h hF_irr hdvd (by decide : (1 : Fin 5) ≠ 0) hvF (by decide)
        (fun r hr0 hr1 ↦ ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩) hG_nd _
        fun a hF0₁ hA_ne haG ↦ ?_
      set a' := update a xstar (-eval a (evalZeroVar xstar F0) / eval a (pderiv xstar F0))
      dsimp only [G] at haG; simp only [map_mul] at haG
      have hF0_0 : eval a' F0 = 0 := eval_ratSub_self hF0_deg a hF0₁
      have hAall (r : Fin 5) : eval a' (lowerA4 (polyFn P) r) ≠ 0 := by
        fin_cases r
        · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
        · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
        · exact hA_ne 2 (by decide)
        · exact hA_ne 3 (by decide)
        · exact hA_ne 4 (by decide)
      have hZ0_0 : lowerZ P id a' 0 = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        have hB0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hF0_0, zero_mul]
        unfold lowerZ; simp only [Function.comp_id]; rw [hB0, neg_zero, zero_div]
      have hu1_y0 : uProf P a' 1 (w3Sub 0) = 0 := by rw [← hup10, uProf_upSlot P a' (by decide), hZ0_0]
      have hui_y0 : uProf P a' i₀ (w3Sub 0) = 0 := by rw [← hupi0, uProf_upSlot P a' hhi₀0.symm, hZ0_0]
      -- Pick `t ≠ a' p` avoiding the roots of `Q_all(update a' p t)`!
      let Qall : MvPolynomial (InitialVertex 4) K :=
        (∏ r : Fin 5, lowerA4 (polyFn P) r) * clearedUpperZero P i₀ 0 Ri₀ * clearedUpperZero P 1 0 Ru
      have hQall_a' : eval a' Qall ≠ 0 := by
        dsimp only [Qall]; simp only [map_mul, map_prod]
        refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hAall r) ?_) ?_
        · exact right_ne_zero_of_mul (left_ne_zero_of_mul haG)
        · exact right_ne_zero_of_mul haG
      let q : Polynomial K := aeval (fun w ↦ if w = p then Polynomial.X else Polynomial.C (a' w)) Qall
      have hev_q (t : K) : q.eval t = eval (update a' p t) Qall := by
        dsimp only [q]
        generalize Qall = Q_ind
        induction Q_ind using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
          by_cases hw : w = p
          · subst hw; simp
          · simp [hw]
      have hq_ne : q ≠ 0 := fun h0 ↦ hQall_a' (by
        have he := congrArg (Polynomial.eval (a' p)) h0
        rw [Polynomial.eval_zero, hev_q, update_eq_self] at he; exact he)
      obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset (insert (a' p) q.roots.toFinset)
      have ht_ne : t ≠ a' p := fun h1 ↦ ht_not (by subst h1; exact Finset.mem_insert_self _ _)
      have ht_q : eval (update a' p t) Qall ≠ 0 := fun h0 ↦
        ht_not (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr (by rw [Polynomial.IsRoot.def, hev_q]; exact h0))))
      set a'' := update a' p t
      dsimp only [Qall] at ht_q; simp only [map_mul, map_prod] at ht_q
      have hAall'' (r : Fin 5) : eval a'' (lowerA4 (polyFn P) r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul ht_q)) r (Finset.mem_univ r)
      have hF0_0'' : eval a'' F0 = 0 := by
        rw [eval_congr_vars (a := a'') (b := a') (fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp_not_F0 hw)), hF0_0]
      have hZ0_0'' : lowerZ P id a'' 0 = 0 := by
        obtain ⟨q', hq'⟩ := hdvd
        have hB0 : eval a'' (lowerB4 (polyFn P) 0) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hq', map_mul, map_mul, hF0_0'', zero_mul]
        unfold lowerZ; simp only [Function.comp_id]; rw [hB0, neg_zero, zero_div]
      have hZ4_eq : lowerZ P id a'' 4 = lowerZ P id a' 4 := by
        unfold lowerZ; simp only [Function.comp_id]; rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA]
        have heq (R' : MvPolynomial NonTop4 K) :
            eval a'' (rename (lowerInitSub 4) R') = eval a' (rename (lowerInitSub 4) R') :=
          eval_congr_vars fun w hw ↦ update_of_ne (fun hwe ↦ by
            obtain ⟨w', _, hw'⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R' hw)
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 4) (hw'.trans hwe)
            rw [lowerInitSub_bit_self 4 w', hp_bit4] at hb; exact (fun h ↦ Bool.noConfusion h) hb) t a'
        rw [heq, heq]
      have hRi₀_a' : eval (uProf P a' i₀) Ri₀ ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
        rw [eval_clearedUpperZero hhi₀0.symm hRi₀_deg a' (fun r _ _ ↦ hAall r)] at h1
        exact eval_ne_zero_of_update_zero (by rw [hupi0]; exact hui_y0) (right_ne_zero_of_mul h1)
      have hRi₀_a'' : eval (uProf P a'' i₀) Ri₀ ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul ht_q)
        rw [eval_clearedUpperZero hhi₀0.symm hRi₀_deg a'' (fun r _ _ ↦ hAall'' r)] at h1
        exact eval_ne_zero_of_update_zero (by rw [uProf_upSlot P a'' hhi₀0.symm, hZ0_0'']) (right_ne_zero_of_mul h1)
      have hRu_a'' : eval (uProf P a'' 1) Ru ≠ 0 := by
        have h1 := right_ne_zero_of_mul ht_q
        rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hRu_deg a'' (fun r _ _ ↦ hAall'' r)] at h1
        exact eval_ne_zero_of_update_zero (by rw [uProf_upSlot P a'' (by decide : (0 : Fin 5) ≠ 1), hZ0_0'']) (right_ne_zero_of_mul h1)
      -- `U_{i₀}(a')` and `U_{i₀}(a'')` agree on `y₀ = 0`, `y₃ = Z₄`, and ALL direct coords!
      have hi₀_cross : eval (uProf P a' i₀) (topASub P) * eval (uProf P a'' i₀) (topBSub P) -
          eval (uProf P a'' i₀) (topASub P) * eval (uProf P a' i₀) (topBSub P) = 0 := by
        refine sub_eq_zero.mpr (cross_eq_of_dead_diff_on_zeroSlot hMA 0 hui_y0
          (by rw [← hupi0, uProf_upSlot P a'' hhi₀0.symm, hZ0_0'']) fun w hw ↦ ?_)
        by_cases hlt : Cube.weight (Fin.insertNth i₀ true w.1) < 4
        · exfalso; apply hw
          rw [uProf_of_lt P a' i₀ w hlt, uProf_of_lt P a'' i₀ w hlt]
          dsimp only [a'']; symm; apply update_of_ne; intro he
          have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 i₀) he
          dsimp only at hb; rw [Fin.insertNth_apply_same, hpi₀] at hb; exact (fun h ↦ Bool.noConfusion h) hb
        · obtain ⟨heq, hki⟩ := eq_upSlot_of_not_lt i₀ w hlt
          generalize missCoord (Fin.insertNth i₀ true w.1) = k at heq hki
          rcases hi₀ with rfl | rfl <;>
            rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
          · exfalso; apply hw; rw [heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ0_0, hZ0_0'']
          · rw [heq]; simpa [show upSlot 2 1 = w3Sub 1 by decide] using hW1
          · exact absurd rfl hki
          · rw [heq]; simpa [show upSlot 2 3 = w3Sub 2 by decide] using hW2
          · exfalso; apply hw; rw [heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ4_eq]
          · exfalso; apply hw; rw [heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ0_0, hZ0_0'']
          · rw [heq]; simpa [show upSlot 3 1 = w3Sub 1 by decide] using hW1
          · rw [heq]; simpa [show upSlot 3 2 = w3Sub 2 by decide] using hW2
          · exact absurd rfl hki
          · exfalso; apply hw; rw [heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ4_eq]
      -- `U₁(a'')` and `g_mid := update (uProf P a' 1) v t` agree on `y₀ = 0`, `y₃ = Z₄`, and ALL direct coords!
      set g_mid := update (uProf P a' 1) v t
      have hv_ne_y0 : v ≠ w3Sub 0 := fun h1 ↦ by subst h1; exact absurd hwv (by decide)
      have hv_ne_y3 : v ≠ w3Sub 3 := fun h1 ↦ by subst h1; exact absurd hv3 (by decide)
      have hmid_cross : eval (uProf P a'' 1) (topASub P) * eval g_mid (topBSub P) -
          eval g_mid (topASub P) * eval (uProf P a'' 1) (topBSub P) = 0 := by
        refine sub_eq_zero.mpr (cross_eq_of_dead_diff_on_zeroSlot hMA 0
          (by rw [← hup10, uProf_upSlot P a'' (by decide), hZ0_0''])
          (by dsimp only [g_mid]; rw [update_of_ne hv_ne_y0.symm, hu1_y0]) fun w hw ↦ ?_)
        by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4
        · exfalso; apply hw
          by_cases hwv_eq : w = v
          · subst hwv_eq; dsimp only [g_mid, a'']; rw [update_self, uProf_of_lt P _ 1 w hwv, update_self]
          · dsimp only [g_mid]; rw [update_of_ne hwv_eq, uProf_of_lt P a'' 1 w hlt, uProf_of_lt P a' 1 w hlt]
            dsimp only [a'']; apply update_of_ne; intro he
            exact hwv_eq (Subtype.ext (by
              have h1 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 1 x.1) he
              simpa [p, Fin.removeNth_insertNth] using h1))
        · obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hlt
          generalize missCoord (Fin.insertNth (1 : Fin 5) true w.1) = k at heq hk1
          have hne_v : w ≠ v := fun h1 ↦ hlt (h1 ▸ hwv)
          rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
          · exfalso; apply hw; dsimp only [g_mid]; rw [update_of_ne hne_v, heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ0_0, hZ0_0'']
          · exact absurd rfl hk1
          · rw [heq]; simpa [show upSlot 1 2 = w3Sub 1 by decide] using hW1
          · rw [heq]; simpa [show upSlot 1 3 = w3Sub 2 by decide] using hW2
          · exfalso; apply hw; dsimp only [g_mid]; rw [update_of_ne hne_v, heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ4_eq]
      -- Chain `U₁(a') ~ U_{i₀}(a') ~ U_{i₀}(a'') ~ U₁(a'') ~ g_mid`!
      have hc1 : eval (uProf P a' 1) (topASub P) * eval (uProf P a' i₀) (topBSub P) -
          eval (uProf P a' i₀) (topASub P) * eval (uProf P a' 1) (topBSub P) = 0 := by
        have h1 := cross_uProf h a' hAall 1 i₀; linear_combination h1
      have hc2 : eval (uProf P a'' i₀) (topASub P) * eval (uProf P a'' 1) (topBSub P) -
          eval (uProf P a'' 1) (topASub P) * eval (uProf P a'' i₀) (topBSub P) = 0 := by
        have h1 := cross_uProf h a'' hAall'' i₀ 1; linear_combination h1
      have hc12 : eval (uProf P a' 1) (topASub P) * eval (uProf P a'' i₀) (topBSub P) -
          eval (uProf P a'' i₀) (topASub P) * eval (uProf P a' 1) (topBSub P) = 0 := by
        rcases hRi₀ with rfl | rfl
        · have hm : eval (uProf P a' i₀) (topASub P) *
              (eval (uProf P a' 1) (topASub P) * eval (uProf P a'' i₀) (topBSub P) -
               eval (uProf P a'' i₀) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
            linear_combination eval (uProf P a'' i₀) (topASub P) * hc1 + eval (uProf P a' 1) (topASub P) * hi₀_cross
          exact (mul_eq_zero.mp hm).resolve_left hRi₀_a'
        · have hm : eval (uProf P a' i₀) (topBSub P) *
              (eval (uProf P a' 1) (topASub P) * eval (uProf P a'' i₀) (topBSub P) -
               eval (uProf P a'' i₀) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
            linear_combination eval (uProf P a'' i₀) (topBSub P) * hc1 + eval (uProf P a' 1) (topBSub P) * hi₀_cross
          exact (mul_eq_zero.mp hm).resolve_left hRi₀_a'
      have hc123 : eval (uProf P a' 1) (topASub P) * eval (uProf P a'' 1) (topBSub P) -
          eval (uProf P a'' 1) (topASub P) * eval (uProf P a' 1) (topBSub P) = 0 := by
        rcases hRi₀ with rfl | rfl
        · have hm : eval (uProf P a'' i₀) (topASub P) *
              (eval (uProf P a' 1) (topASub P) * eval (uProf P a'' 1) (topBSub P) -
               eval (uProf P a'' 1) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
            linear_combination eval (uProf P a'' 1) (topASub P) * hc12 + eval (uProf P a' 1) (topASub P) * hc2
          exact (mul_eq_zero.mp hm).resolve_left hRi₀_a''
        · have hm : eval (uProf P a'' i₀) (topBSub P) *
              (eval (uProf P a' 1) (topASub P) * eval (uProf P a'' 1) (topBSub P) -
               eval (uProf P a'' 1) (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
            linear_combination eval (uProf P a'' 1) (topBSub P) * hc12 + eval (uProf P a' 1) (topBSub P) * hc2
          exact (mul_eq_zero.mp hm).resolve_left hRi₀_a''
      have hdiff0 : eval (uProf P a' 1) (topASub P) * eval g_mid (topBSub P) -
          eval g_mid (topASub P) * eval (uProf P a' 1) (topBSub P) = 0 := by
        rcases hRu with rfl | rfl
        · have hm : eval (uProf P a'' 1) (topASub P) *
              (eval (uProf P a' 1) (topASub P) * eval g_mid (topBSub P) -
               eval g_mid (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
            linear_combination eval g_mid (topASub P) * hc123 + eval (uProf P a' 1) (topASub P) * hmid_cross
          exact (mul_eq_zero.mp hm).resolve_left hRu_a''
        · have hm : eval (uProf P a'' 1) (topBSub P) *
              (eval (uProf P a' 1) (topASub P) * eval g_mid (topBSub P) -
               eval g_mid (topASub P) * eval (uProf P a' 1) (topBSub P)) = 0 := by
            linear_combination eval g_mid (topBSub P) * hc123 + eval (uProf P a' 1) (topBSub P) * hmid_cross
          exact (mul_eq_zero.mp hm).resolve_left hRu_a''
      have h2pt := eval_wronskianSub_two_point_diff' hMA v (uProf P a' 1) t (a' p)
      have hself : update (uProf P a' 1) v (a' p) = uProf P a' 1 := by
        rw [show a' p = uProf P a' 1 v from (uProf_of_lt P a' 1 v hwv).symm, update_eq_self]
      rw [hself] at h2pt
      have hW_0 : (t - a' p) * eval (uProf P a' 1) (wronskianSub P v) = 0 := by
        change _ = eval g_mid (topASub P) * eval (uProf P a' 1) (topBSub P) -
          eval (uProf P a' 1) (topASub P) * eval g_mid (topBSub P) at h2pt
        linear_combination h2pt - hdiff0
      have hW_res := (mul_eq_zero.mp hW_0).resolve_left (sub_ne_zero.mpr ht_ne)
      rw [← hup10] at hu1_y0
      exact eval_update_zero_eq_zero hu1_y0 hW_res
    simpa [hup10] using hW0
  rcases hi₀_nd with hA | hB <;> rcases hU1_nd with hA1 | hB1
  · exact hcore _ _ (Or.inl rfl) (Or.inl rfl) hA hA1
  · exact hcore _ _ (Or.inl rfl) (Or.inr rfl) hA hB1
  · exact hcore _ _ (Or.inr rfl) (Or.inl rfl) hB hA1
  · exact hcore _ _ (Or.inr rfl) (Or.inr rfl) hB hB1

set_option maxHeartbeats 1600000 in
/-- Case 3c helper 2: given `F = X w₁₃ - X w₂₃ ∣ B`, `W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = 0`,
and `U_{i₀}` (`i₀ ∈ {0, 2, 3}`) nondeg on `F(L₀) = 0`, kills `W_v|_{y₀=0} = 0` for any direct
coordinate `v` with `v.1 3 = false` (`b, u₀, u₁, u₂, w₀₁, w₀₂, w₁₂`) whose `U₁`-vertex avoids `d_{i₀}`,
using the `00000` (`baseInit`) `Z₄`-sweep + `p_v`-variation trick! -/
theorem case3c_kill_direct_bit3_false [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hNotBoth01 : ¬ (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0 ∧
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0))
    (hdvd : (X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))) ∣ topBSub P)
    (hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0)
    (hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0)
    {i₀ m₀ : Fin 5} (hi₀m₀ : (i₀ = 0 ∧ m₀ = 1) ∨ (i₀ = 2 ∧ m₀ = 0) ∨ (i₀ = 3 ∧ m₀ = 0))
    (hi₀_nd : ¬ rename (lowerInitSub 0) (X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))) ∣
                clearedUpperZero P i₀ m₀ (topASub P) ∨
              ¬ rename (lowerInitSub 0) (X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))) ∣
                clearedUpperZero P i₀ m₀ (topBSub P))
    (v : NonTop4) (hv3 : v.1 3 = false)
    (hwv : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4)
    (hpi₀ : (⟨Fin.insertNth 1 true v.1, hwv⟩ : InitialVertex 4).1 i₀ = false) :
    evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  set F : MvPolynomial NonTop4 K := X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))
  have hF_irr : Irreducible F := by
    have h1 := irreducible_linear_graph (K := K) (α := (1 : MvPolynomial NonTop4 K))
      (β := -X (w2Sub 2 3 (by decide))) (v := w2Sub 1 3 (by decide))
      one_ne_zero (by simp) (by intro hm; rw [vars_neg, vars_X, Finset.mem_singleton] at hm; exact absurd hm (by decide))
      (fun q hq _ ↦ isUnit_of_dvd_one hq)
    simpa [F, sub_eq_add_neg] using h1
  have hF_vars : F.vars = {w2Sub 1 3 (by decide), w2Sub 2 3 (by decide)} := by
    ext w; constructor
    · intro hw
      have h1 := vars_sub_subset _ hw
      rw [vars_X, vars_X] at h1; simpa using h1
    · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 1 3 (by decide)) F = 1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 2 3 (by decide) ≠ w2Sub 1 3 (by decide))]
        rw [h1] at hpd; exact one_ne_zero hpd
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 2 3 (by decide)) F = -1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 1 3 (by decide) ≠ w2Sub 2 3 (by decide))]
        rw [h1] at hpd; exact neg_ne_zero.mpr one_ne_zero hpd
  have hF0_eq_F1 : rename (lowerInitSub 0) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun w hw ↦ by
      rw [hF_vars] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> decide
  set F0 := rename (lowerInitSub 0) F
  set vstar : NonTop4 := w2Sub 1 3 (by decide)
  set xstar : InitialVertex 4 := lowerInitSub 0 vstar
  have hvF : vstar ∈ F.vars := by rw [hF_vars]; simp [vstar]
  have hF0_irr : Irreducible F0 := irreducible_rename_of_injective (lowerInitSub_injective 0) hF_irr
  have hF0_deg : F0.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 0) vstar).le.trans
      ((degreeOf_dvd_le hBne hdvd vstar).trans (hBdeg vstar))
  have hxF0 : xstar ∈ F0.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 0) F vstar).mpr hvF
  have hF_true123 (d : Fin 4) (hd : d ≠ 0) : ∃ w ∈ F.vars, w.1 d = true := by
    fin_cases d
    · exact absurd rfl hd
    · exact ⟨w2Sub 1 3 (by decide), by rw [hF_vars]; simp [vstar], by decide⟩
    · exact ⟨w2Sub 2 3 (by decide), by rw [hF_vars]; simp [vstar], by decide⟩
    · exact ⟨w2Sub 1 3 (by decide), by rw [hF_vars]; simp [vstar], by decide⟩
  have hLr0 (r : Fin 5) (hr0 : r ≠ 0) :
      ¬ F0 ∣ lowerA4 (polyFn P) r ∧
      (r ≠ 1 → ∀ s : NonTop4, ¬ F0 ∣ rename (lowerInitSub r) (wronskianSub P s)) := by
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨by rw [hF0_eq_F1]; exact not_dvd_lowerA4_self h hF_irr hdvd 1, fun h1 ↦ absurd rfl h1⟩
    · have hd_ne : dIdx5 0 r hr0 ≠ 0 := by revert r hr0 hr1; decide
      have hex := hF_true123 (dIdx5 0 r hr0) hd_ne
      refine ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true hr0 hex (topASub_ne_zero' h),
        fun _ s ↦ not_dvd_lower_of_exists_bit_true hr0 hex (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
  have hU1_nd : ¬ F0 ∣ clearedUpperZero P 1 0 (topASub P) ∨ ¬ F0 ∣ clearedUpperZero P 1 0 (topBSub P) := by
    have hAB0 : evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∨ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hNotBoth01 ⟨by rw [evalZeroVar_comm', hboth.1, map_zero], by rw [evalZeroVar_comm', hboth.2, map_zero]⟩
    rcases hAB0 with hA0 | hB0
    · exact Or.inl (not_dvd_clearedUpperZero_on_F h hF_irr hdvd (by decide) hvF (by decide)
        (fun r hr0 hr1 ↦ ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩) hAdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hA0))
    · exact Or.inr (not_dvd_clearedUpperZero_on_F h hF_irr hdvd (by decide) hvF (by decide)
        (fun r hr0 hr1 ↦ ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩) hBdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hB0))
  set p : InitialVertex 4 := ⟨Fin.insertNth 1 true v.1, hwv⟩
  set p₀ : InitialVertex 4 := lowerInitSub 4 w0Sub
  have hp_bit1 : p.1 1 = true := v5_insertNth_same 1 true v.1
  have hp_bit4 : p.1 4 = false := by
    change Fin.insertNth (α := fun _ ↦ Bool) (1 : Fin 5) true v.1 4 = false
    have h4 : (4 : Fin 5) = (1 : Fin 5).succAbove 3 := by decide
    rw [h4, Fin.insertNth_apply_succAbove]; exact hv3
  have hs4_ex : ∃ s4 : NonTop4, p = lowerInitSub 4 s4 :=
    ⟨⟨Fin.removeNth 4 p.1, removeNth_ne_top4V (4 : Fin 5) p⟩,
      Subtype.ext (insertNth_removeNth_of_eq 4 false p.1 hp_bit4).symm⟩
  obtain ⟨s4, hp_eq_s4⟩ := hs4_ex
  have hp_not_F0 : p ∉ F0.vars := fun hm ↦ by
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) F hm)
    rw [hF_vars] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) hwe
    rw [hp_bit1] at hb
    rcases hw with rfl | rfl <;> exact (fun h ↦ Bool.noConfusion h) (by simpa using hb)
  have hp₀_not_F0 : p₀ ∉ F0.vars := fun hm ↦ by
    obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) F hm)
    rw [hF_vars] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 4) hwe
    have hp₀4 : p₀.1 4 = false := by decide
    rw [hp₀4] at hb
    rcases hw with rfl | rfl <;> exact (fun h ↦ Bool.noConfusion h) (by simpa using hb)
  have hup10 : upSlot 1 0 = w3Sub 0 := by decide
  have hup14 : upSlot 1 4 = w3Sub 3 := by decide
  have hupi_m0 : upSlot i₀ m₀ = w3Sub 0 := by
    rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hupi_4 : upSlot i₀ 4 = w3Sub 3 := by
    rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hmi₀ : m₀ ≠ i₀ := by rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hv_ne_y0 : v ≠ w3Sub 0 := fun h1 ↦ by subst h1; exact absurd hwv (by decide)
  have hv_ne_y3 : v ≠ w3Sub 3 := fun h1 ↦ by subst h1; exact absurd hwv (by decide)
  have hcore (Ri₀ Ru : MvPolynomial NonTop4 K)
      (hRi₀ : Ri₀ = topASub P ∨ Ri₀ = topBSub P) (hRu : Ru = topASub P ∨ Ru = topBSub P)
      (hRi₀_nd : ¬ F0 ∣ clearedUpperZero P i₀ m₀ Ri₀)
      (hRu_nd : ¬ F0 ∣ clearedUpperZero P 1 0 Ru) :
      evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
    have hRi₀_deg : ∀ w, Ri₀.degreeOf w ≤ 1 := by rcases hRi₀ with rfl | rfl; exact hAdeg; exact hBdeg
    have hRu_deg : ∀ w, Ru.degreeOf w ≤ 1 := by rcases hRu with rfl | rfl; exact hAdeg; exact hBdeg
    let G : MvPolynomial (InitialVertex 4) K :=
      lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 *
      clearedUpperZero P i₀ m₀ Ri₀ * clearedUpperZero P 1 0 Ru *
      rename (lowerInitSub 4) (wronskianSub P w0Sub) *
      rename (lowerInitSub 4) (wronskianSub P s4)
    have hG_nd : ¬ F0 ∣ G := fun hd ↦ by
      have hp0 := hF0_irr.prime
      rcases hp0.dvd_or_dvd hd with hL1 | hWs4
      · rcases hp0.dvd_or_dvd hL1 with hL2 | hWw0
        · rcases hp0.dvd_or_dvd hL2 with hL3 | hRu0
          · rcases hp0.dvd_or_dvd hL3 with hL4 | hRi0
            · rcases hp0.dvd_or_dvd hL4 with hA0 | hA1
              · exact not_dvd_lowerA4_self h hF_irr hdvd 0 hA0
              · exact (hLr0 1 (by decide)).1 hA1
            · exact hRi₀_nd hRi0
          · exact hRu_nd hRu0
        · exact (hLr0 4 (by decide)).2 (by decide) w0Sub hWw0
      · exact (hLr0 4 (by decide)).2 (by decide) s4 hWs4
    have hW0 : evalZeroVar (upSlot 1 0) (wronskianSub P v) = 0 := by
      refine eq_zero_of_eval_upperZero_on_F_nd h hF_irr hdvd (by decide : (1 : Fin 5) ≠ 0) hvF (by decide)
        (fun r hr0 hr1 ↦ ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩) hG_nd _
        fun a hF0₁ hA_ne haG ↦ ?_
      set a' := update a xstar (-eval a (evalZeroVar xstar F0) / eval a (pderiv xstar F0))
      dsimp only [G] at haG; simp only [map_mul] at haG
      have hF0_0 : eval a' F0 = 0 := eval_ratSub_self hF0_deg a hF0₁
      have hAall (r : Fin 5) : eval a' (lowerA4 (polyFn P) r) ≠ 0 := by
        fin_cases r
        · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
        · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
        · exact hA_ne 2 (by decide)
        · exact hA_ne 3 (by decide)
        · exact hA_ne 4 (by decide)
      have hRi₀_cl : eval a' (clearedUpperZero P i₀ m₀ Ri₀) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
      have hRu_cl : eval a' (clearedUpperZero P 1 0 Ru) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      have hWw0_ne : eval a' (rename (lowerInitSub 4) (wronskianSub P w0Sub)) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul haG)
      have hWs4_ne : eval a' (rename (lowerInitSub 4) (wronskianSub P s4)) ≠ 0 :=
        right_ne_zero_of_mul haG
      have hZ01_zero (b : InitialData 4 K) (hbF : eval b F0 = 0) :
          lowerZ P id b 0 = 0 ∧ lowerZ P id b 1 = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        have hB0 : eval b (lowerB4 (polyFn P) 0) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hbF, zero_mul]
        have hB1 : eval b (lowerB4 (polyFn P) 1) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, ← hF0_eq_F1, hbF, zero_mul]
        exact ⟨by unfold lowerZ; simp only [Function.comp_id]; rw [hB0, neg_zero, zero_div], by unfold lowerZ; simp only [Function.comp_id]; rw [hB1, neg_zero, zero_div]⟩
      have hZ01_a' := hZ01_zero a' hF0_0
      have hu1_y0 : uProf P a' 1 (w3Sub 0) = 0 := by rw [← hup10, uProf_upSlot P a' (by decide), hZ01_a'.1]
      have hui_y0 : uProf P a' i₀ (w3Sub 0) = 0 := by
        rw [← hupi_m0, uProf_upSlot P a' hmi₀]
        rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hZ01_a'.2
        · exact hZ01_a'.1
        · exact hZ01_a'.1
      have hRi₀_a' : eval (uProf P a' i₀) Ri₀ ≠ 0 := by
        have h1 := hRi₀_cl
        rw [eval_clearedUpperZero hmi₀ hRi₀_deg a' (fun r _ _ ↦ hAall r)] at h1
        exact eval_ne_zero_of_update_zero (by rw [hupi_m0]; exact hui_y0) (right_ne_zero_of_mul h1)
      -- Helper: given `q : Polynomial K` nonzero and `x_v = lowerInitSub 4 s_v` with `W_{s_v}(L₄)(a') ≠ 0`,
      -- `s ↦ lowerZ P id (update a' x_v s) 4` is injective on `{s | q.eval s ≠ 0 ∧ lowerA4 4 ≠ 0}`!
      have hmob4 (x_v : InitialVertex 4) (s_v : NonTop4) (hx_eq : x_v = lowerInitSub 4 s_v)
          (hWv : eval a' (rename (lowerInitSub 4) (wronskianSub P s_v)) ≠ 0)
          (poly : Polynomial K) (q : Polynomial K) (hq : q ≠ 0)
          (hvan : ∀ s : K, q.eval s ≠ 0 → eval (update a' x_v s) (lowerA4 (polyFn P) 4) ≠ 0 →
            poly.eval (lowerZ P id (update a' x_v s) 4) = 0) : poly = 0 := by
        by_contra hne
        let qA : Polynomial K := aeval (fun w ↦ if w = x_v then Polynomial.X else Polynomial.C (a' w)) (lowerA4 (polyFn P) 4)
        have hev_qA (s : K) : qA.eval s = eval (update a' x_v s) (lowerA4 (polyFn P) 4) := by
          dsimp only [qA]
          induction (lowerA4 (polyFn P) 4) using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = x_v
            · subst hw; simp
            · simp [hw]
        have hqA_ne : qA ≠ 0 := fun h0 ↦ hAall 4 (by
          have he := congrArg (Polynomial.eval (a' x_v)) h0
          rw [Polynomial.eval_zero, hev_qA, update_eq_self] at he; exact he)
        let bad : Finset K := q.roots.toFinset ∪ qA.roots.toFinset
        have hgood (s : K) (hs : s ∉ bad) :
            q.eval s ≠ 0 ∧ eval (update a' x_v s) (lowerA4 (polyFn P) 4) ≠ 0 := by
          refine ⟨fun h0 ↦ hs (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))),
            fun h0 ↦ hs (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hqA_ne).mpr (by rw [Polynomial.IsRoot.def, hev_qA]; exact h0))))⟩
        let f : K → K := fun s ↦ lowerZ P id (update a' x_v s) 4
        have hinj : Set.InjOn f {s : K | s ∉ bad} := by
          intro s₁ hs₁ s₂ hs₂ heq
          have hA1 := (hgood s₁ hs₁).2; have hA2 := (hgood s₂ hs₂).2
          dsimp only [f, lowerZ] at heq; simp only [Function.comp_id] at heq
          have hcross : eval (update a' x_v s₁) (lowerA4 (polyFn P) 4) * eval (update a' x_v s₂) (lowerB4 (polyFn P) 4) -
              eval (update a' x_v s₂) (lowerA4 (polyFn P) 4) * eval (update a' x_v s₁) (lowerB4 (polyFn P) 4) = 0 := by
            rw [div_eq_div_iff hA1 hA2] at heq; linear_combination heq
          rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename, eval_rename, eval_rename] at hcross
          have hcomp (s : K) : update a' x_v s ∘ lowerInitSub 4 = update (a' ∘ lowerInitSub 4) s_v s := by
            funext w
            by_cases hw : w = s_v
            · subst hw; rw [comp_apply, ← hx_eq, update_self, update_self]
            · rw [comp_apply, update_of_ne (fun h1 : lowerInitSub 4 w = x_v ↦ hw (lowerInitSub_injective 4 (h1.trans hx_eq))),
                update_of_ne hw, comp_apply]
          rw [hcomp s₁, hcomp s₂] at hcross
          have h2 := eval_wronskianSub_two_point_diff' hMA s_v (a' ∘ lowerInitSub 4) s₁ s₂
          have hfac : (s₁ - s₂) * eval (a' ∘ lowerInitSub 4) (wronskianSub P s_v) = 0 := by linear_combination h2 + hcross
          rw [← eval_rename] at hfac
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hWv)
        have hsub : f '' {s : K | s ∉ bad} ⊆ (poly.roots.toFinset : Set K) := by
          rintro z ⟨s, hs, rfl⟩
          have hg := hgood s hs
          exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hvan s hg.1 hg.2)))
        exact (((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj)
          ((Finset.finite_toSet poly.roots.toFinset).subset hsub)
      let evalUni (f : NonTop4 → K) (R' : MvPolynomial NonTop4 K) : Polynomial K :=
        aeval (fun w ↦ if w = w3Sub 3 then Polynomial.X else Polynomial.C (f w)) R'
      have hev_evalUni (f : NonTop4 → K) (R' : MvPolynomial NonTop4 K) (z : K) :
          (evalUni f R').eval z = eval (update f (w3Sub 3) z) R' := by
        dsimp only [evalUni]
        induction R' using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
          by_cases hw : w = w3Sub 3
          · subst hw; simp
          · simp [hw]
      -- Step A (`00000` sweep): `cross(U₁(a')[y₃ ↦ z], U_{i₀}(a')[y₃ ↦ z]) = 0` for EVERY `z : K`!
      let Qz : Polynomial K :=
        evalUni (uProf P a' 1) (topASub P) * evalUni (uProf P a' i₀) (topBSub P) -
        evalUni (uProf P a' 1) (topBSub P) * evalUni (uProf P a' i₀) (topASub P)
      let Qall : MvPolynomial (InitialVertex 4) K :=
        (∏ r : Fin 5, lowerA4 (polyFn P) r) * clearedUpperZero P i₀ m₀ Ri₀ * clearedUpperZero P 1 0 Ru
      have hQall_a' : eval a' Qall ≠ 0 := by
        dsimp only [Qall]; simp only [map_mul, map_prod]
        exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hAall r) hRi₀_cl) hRu_cl
      have hQz0 : Qz = 0 := by
        let q0 : Polynomial K := aeval (fun w ↦ if w = p₀ then Polynomial.X else Polynomial.C (a' w)) Qall
        have hev_q0 (s : K) : q0.eval s = eval (update a' p₀ s) Qall := by
          dsimp only [q0]
          generalize Qall = Q_ind
          induction Q_ind using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = p₀
            · subst hw; simp
            · simp [hw]
        have hq0_ne : q0 ≠ 0 := fun h0 ↦ hQall_a' (by
          have he := congrArg (Polynomial.eval (a' p₀)) h0
          rw [Polynomial.eval_zero, hev_q0, update_eq_self] at he; exact he)
        refine hmob4 p₀ w0Sub rfl hWw0_ne Qz q0 hq0_ne fun s hs _ ↦ ?_
        rw [hev_q0] at hs
        set a_s := update a' p₀ s
        dsimp only [Qall] at hs; simp only [map_mul, map_prod] at hs
        have hAs (r : Fin 5) : eval a_s (lowerA4 (polyFn P) r) ≠ 0 :=
          Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hs)) r (Finset.mem_univ r)
        have hF0_s : eval a_s F0 = 0 := by
          rw [eval_congr_vars (a := a_s) (b := a') (fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp₀_not_F0 hw)), hF0_0]
        have hZ01_s := hZ01_zero a_s hF0_s
        have hRi₀_s : eval (uProf P a_s i₀) Ri₀ ≠ 0 := by
          have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
          rw [eval_clearedUpperZero hmi₀ hRi₀_deg a_s (fun r _ _ ↦ hAs r)] at h1
          have hz : uProf P a_s i₀ (upSlot i₀ m₀) = 0 := by
            rw [uProf_upSlot P a_s hmi₀]
            rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hZ01_s.2
            · exact hZ01_s.1
            · exact hZ01_s.1
          exact eval_ne_zero_of_update_zero hz (right_ne_zero_of_mul h1)
        have hRu_s : eval (uProf P a_s 1) Ru ≠ 0 := by
          have h1 := right_ne_zero_of_mul hs
          rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hRu_deg a_s (fun r _ _ ↦ hAs r)] at h1
          exact eval_ne_zero_of_update_zero (by rw [uProf_upSlot P a_s (by decide : (0 : Fin 5) ≠ 1), hZ01_s.1]) (right_ne_zero_of_mul h1)
        set g1 := update (uProf P a' 1) (w3Sub 3) (lowerZ P id a_s 4)
        set gi := update (uProf P a' i₀) (w3Sub 3) (lowerZ P id a_s 4)
        have hp₀_bit (k : Fin 5) : p₀.1 k = false := by revert k; decide
        have hc_u1 : eval g1 (topASub P) * eval (uProf P a_s 1) (topBSub P) -
            eval (uProf P a_s 1) (topASub P) * eval g1 (topBSub P) = 0 := by
          refine sub_eq_zero.mpr (cross_eq_of_dead_diff_on_zeroSlot hMA 0
            (by dsimp only [g1]; rw [update_of_ne (by decide : (w3Sub 0 : NonTop4) ≠ w3Sub 3), hu1_y0])
            (by rw [← hup10, uProf_upSlot P a_s (by decide), hZ01_s.1]) fun w hw ↦ ?_)
          by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4
          · exfalso; apply hw
            have hne3 : w ≠ w3Sub 3 := fun h1 ↦ (by decide : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4) (h1 ▸ hlt)
            dsimp only [g1]; rw [update_of_ne hne3, uProf_of_lt P a' 1 w hlt, uProf_of_lt P a_s 1 w hlt]
            dsimp only [a_s]; symm; apply update_of_ne; intro he
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) he
            dsimp only at hb; rw [Fin.insertNth_apply_same, hp₀_bit 1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          · obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hlt
            generalize missCoord (Fin.insertNth (1 : Fin 5) true w.1) = k at heq hk1
            rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
            · exfalso; apply hw; dsimp only [g1]; rw [heq, update_of_ne (by decide), uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ01_a'.1, hZ01_s.1]
            · exact absurd rfl hk1
            · rw [heq]; simpa [show upSlot 1 2 = w3Sub 1 by decide] using hW1
            · rw [heq]; simpa [show upSlot 1 3 = w3Sub 2 by decide] using hW2
            · exfalso; apply hw; dsimp only [g1]; rw [heq, hup14, update_self, ← hup14, uProf_upSlot P _ (by decide)]
        have hc_ui : eval (uProf P a_s i₀) (topASub P) * eval gi (topBSub P) -
            eval gi (topASub P) * eval (uProf P a_s i₀) (topBSub P) = 0 := by
          refine sub_eq_zero.mpr (cross_eq_of_dead_diff_on_zeroSlot hMA 0
            (by
              rw [← hupi_m0, uProf_upSlot P a_s hmi₀]
              rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hZ01_s.2
              · exact hZ01_s.1
              · exact hZ01_s.1)
            (by dsimp only [gi]; rw [update_of_ne (by decide : (w3Sub 0 : NonTop4) ≠ w3Sub 3), hui_y0]) fun w hw ↦ ?_)
          by_cases hlt : Cube.weight (Fin.insertNth i₀ true w.1) < 4
          · exfalso; apply hw
            have hne3 : w ≠ w3Sub 3 := fun h1 ↦ by
              subst h1; rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (by decide)
            dsimp only [gi]; rw [update_of_ne hne3, uProf_of_lt P a_s i₀ w hlt, uProf_of_lt P a' i₀ w hlt]
            dsimp only [a_s]; apply update_of_ne; intro he
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 i₀) he
            dsimp only at hb; rw [Fin.insertNth_apply_same, hp₀_bit i₀] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          · obtain ⟨heq, hki⟩ := eq_upSlot_of_not_lt i₀ w hlt
            generalize missCoord (Fin.insertNth i₀ true w.1) = k at heq hki
            rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
            · exact absurd rfl hki
            · exfalso; apply hw; dsimp only [gi]; rw [heq, update_of_ne (by decide), uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ01_s.2, hZ01_a'.2]
            · rw [heq]; simpa [show upSlot 0 2 = w3Sub 1 by decide] using hW1
            · rw [heq]; simpa [show upSlot 0 3 = w3Sub 2 by decide] using hW2
            · exfalso; apply hw; dsimp only [gi]; rw [heq, show upSlot 0 4 = w3Sub 3 by decide, update_self, ← show upSlot 0 4 = w3Sub 3 by decide, uProf_upSlot P _ (by decide)]
            · exfalso; apply hw; dsimp only [gi]; rw [heq, update_of_ne (by decide), uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ01_s.1, hZ01_a'.1]
            · rw [heq]; simpa [show upSlot 2 1 = w3Sub 1 by decide] using hW1
            · exact absurd rfl hki
            · rw [heq]; simpa [show upSlot 2 3 = w3Sub 2 by decide] using hW2
            · exfalso; apply hw; dsimp only [gi]; rw [heq, show upSlot 2 4 = w3Sub 3 by decide, update_self, ← show upSlot 2 4 = w3Sub 3 by decide, uProf_upSlot P _ (by decide)]
            · exfalso; apply hw; dsimp only [gi]; rw [heq, update_of_ne (by decide), uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ01_s.1, hZ01_a'.1]
            · rw [heq]; simpa [show upSlot 3 1 = w3Sub 1 by decide] using hW1
            · rw [heq]; simpa [show upSlot 3 2 = w3Sub 2 by decide] using hW2
            · exact absurd rfl hki
            · exfalso; apply hw; dsimp only [gi]; rw [heq, show upSlot 3 4 = w3Sub 3 by decide, update_self, ← show upSlot 3 4 = w3Sub 3 by decide, uProf_upSlot P _ (by decide)]
        have hc_s : eval (uProf P a_s 1) (topASub P) * eval (uProf P a_s i₀) (topBSub P) -
            eval (uProf P a_s i₀) (topASub P) * eval (uProf P a_s 1) (topBSub P) = 0 := by
          have h1 := cross_uProf h a_s hAs 1 i₀; linear_combination h1
        have hc_1 : eval g1 (topASub P) * eval (uProf P a_s i₀) (topBSub P) -
            eval (uProf P a_s i₀) (topASub P) * eval g1 (topBSub P) = 0 := by
          rcases hRu with rfl | rfl
          · have hm : eval (uProf P a_s 1) (topASub P) *
                (eval g1 (topASub P) * eval (uProf P a_s i₀) (topBSub P) -
                 eval (uProf P a_s i₀) (topASub P) * eval g1 (topBSub P)) = 0 := by
              linear_combination eval (uProf P a_s i₀) (topASub P) * hc_u1 + eval g1 (topASub P) * hc_s
            exact (mul_eq_zero.mp hm).resolve_left hRu_s
          · have hm : eval (uProf P a_s 1) (topBSub P) *
                (eval g1 (topASub P) * eval (uProf P a_s i₀) (topBSub P) -
                 eval (uProf P a_s i₀) (topASub P) * eval g1 (topBSub P)) = 0 := by
              linear_combination eval (uProf P a_s i₀) (topBSub P) * hc_u1 + eval g1 (topBSub P) * hc_s
            exact (mul_eq_zero.mp hm).resolve_left hRu_s
        have hc_2 : eval g1 (topASub P) * eval gi (topBSub P) -
            eval gi (topASub P) * eval g1 (topBSub P) = 0 := by
          rcases hRi₀ with rfl | rfl
          · have hm : eval (uProf P a_s i₀) (topASub P) *
                (eval g1 (topASub P) * eval gi (topBSub P) -
                 eval gi (topASub P) * eval g1 (topBSub P)) = 0 := by
              linear_combination eval gi (topASub P) * hc_1 + eval g1 (topASub P) * hc_ui
            exact (mul_eq_zero.mp hm).resolve_left hRi₀_s
          · have hm : eval (uProf P a_s i₀) (topBSub P) *
                (eval g1 (topASub P) * eval gi (topBSub P) -
                 eval gi (topASub P) * eval g1 (topBSub P)) = 0 := by
              linear_combination eval gi (topBSub P) * hc_1 + eval g1 (topBSub P) * hc_ui
            exact (mul_eq_zero.mp hm).resolve_left hRi₀_s
        simp only [Qz, Polynomial.eval_sub, Polynomial.eval_mul, hev_evalUni]
        linear_combination hc_2
      -- Step B (`p_v` sweep): `evalUni (uProf P a' 1) (wronskianSub P v) = 0`!
      let Wz : Polynomial K := evalUni (uProf P a' 1) (wronskianSub P v)
      have hWz0 : Wz = 0 := by
        let qRgi : Polynomial K := evalUni (uProf P a' i₀) Ri₀
        have hqRgi_ne : qRgi ≠ 0 := fun h0 ↦ hRi₀_a' (by
          have h4i₀ : (4 : Fin 5) ≠ i₀ := by rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
          have he := congrArg (Polynomial.eval (lowerZ P id a' 4)) h0
          rw [Polynomial.eval_zero, hev_evalUni, ← hupi_4, ← uProf_upSlot (r := i₀) P a' h4i₀, update_eq_self] at he
          exact he)
        let qp : Polynomial K :=
          (Polynomial.X - Polynomial.C (a' p)) *
          aeval (fun w ↦ if w = p then Polynomial.X else Polynomial.C (a' w)) Qall
        have hev_qp (t : K) : qp.eval t = (t - a' p) * eval (update a' p t) Qall := by
          dsimp only [qp]; simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          congr 1
          generalize Qall = Q_ind
          induction Q_ind using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = p
            · subst hw; simp
            · simp [hw]
        have hqp_ne : qp ≠ 0 := by
          refine mul_ne_zero (Polynomial.X_sub_C_ne_zero (a' p)) fun h0 ↦ hQall_a' ?_
          have he := congrArg (Polynomial.eval (a' p)) h0
          have hev_Q : (aeval (fun w ↦ if w = p then Polynomial.X else Polynomial.C (a' w)) Qall).eval (a' p) = eval a' Qall := by
            have h1 := hev_qp (a' p)
            -- direct induction:
            clear h1
            generalize Qall = Q_ind
            induction Q_ind using MvPolynomial.induction_on with
            | C c => simp
            | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
            | mul_X p₁ w hp₁ =>
              simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
              by_cases hw : w = p
              · subst hw; simp
              · simp [hw]
          rw [Polynomial.eval_zero, hev_Q] at he; exact he
        -- Also exclude finitely many `z` where `qRgi.eval z = 0` by multiplying `Wz` by `qRgi`!
        have hprod_Wz : qRgi * Wz = 0 := by
          refine hmob4 p s4 hp_eq_s4 hWs4_ne (qRgi * Wz) qp hqp_ne fun t ht _ ↦ ?_
          rw [hev_qp] at ht
          have ht_ne : t ≠ a' p := sub_ne_zero.mp (left_ne_zero_of_mul ht)
          have ht_q : eval (update a' p t) Qall ≠ 0 := right_ne_zero_of_mul ht
          set a_t := update a' p t
          dsimp only [Qall] at ht_q; simp only [map_mul, map_prod] at ht_q
          have hAt (r : Fin 5) : eval a_t (lowerA4 (polyFn P) r) ≠ 0 :=
            Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul ht_q)) r (Finset.mem_univ r)
          have hF0_t : eval a_t F0 = 0 := by
            rw [eval_congr_vars (a := a_t) (b := a') (fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp_not_F0 hw)), hF0_0]
          have hZ01_t := hZ01_zero a_t hF0_t
          have hRi₀_t : eval (uProf P a_t i₀) Ri₀ ≠ 0 := by
            have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul ht_q)
            rw [eval_clearedUpperZero hmi₀ hRi₀_deg a_t (fun r _ _ ↦ hAt r)] at h1
            have hz : uProf P a_t i₀ (upSlot i₀ m₀) = 0 := by
              rw [uProf_upSlot P a_t hmi₀]
              rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hZ01_t.2
              · exact hZ01_t.1
              · exact hZ01_t.1
            exact eval_ne_zero_of_update_zero hz (right_ne_zero_of_mul h1)
          have hRu_t : eval (uProf P a_t 1) Ru ≠ 0 := by
            have h1 := right_ne_zero_of_mul ht_q
            rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hRu_deg a_t (fun r _ _ ↦ hAt r)] at h1
            exact eval_ne_zero_of_update_zero (by rw [uProf_upSlot P a_t (by decide : (0 : Fin 5) ≠ 1), hZ01_t.1]) (right_ne_zero_of_mul h1)
          set z4 := lowerZ P id a_t 4
          set g1 := update (uProf P a' 1) (w3Sub 3) z4
          set gi := update (uProf P a' i₀) (w3Sub 3) z4
          set g1t := update g1 v t
          rw [Polynomial.eval_mul, hev_evalUni, hev_evalUni]
          by_cases hgi0 : eval gi Ri₀ = 0
          · rw [hgi0, zero_mul]
          · -- Chain `g1t ~ U₁(a_t) ~ U_{i₀}(a_t) ~ gi ~ g1`!
            have hc_g1t : eval g1t (topASub P) * eval (uProf P a_t 1) (topBSub P) -
                eval (uProf P a_t 1) (topASub P) * eval g1t (topBSub P) = 0 := by
              refine sub_eq_zero.mpr (cross_eq_of_dead_diff_on_zeroSlot hMA 0
                (by dsimp only [g1t, g1]; rw [update_of_ne hv_ne_y0.symm, update_of_ne (by decide : (w3Sub 0 : NonTop4) ≠ w3Sub 3), hu1_y0])
                (by rw [← hup10, uProf_upSlot P a_t (by decide), hZ01_t.1]) fun w hw ↦ ?_)
              by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4
              · exfalso; apply hw
                by_cases hwv_eq : w = v
                · subst hwv_eq; dsimp only [g1t, a_t]; rw [update_self, uProf_of_lt P _ 1 w hwv, update_self]
                · have hne3 : w ≠ w3Sub 3 := fun h1 ↦ (by decide : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4) (h1 ▸ hlt)
                  dsimp only [g1t, g1]; rw [update_of_ne hwv_eq, update_of_ne hne3, uProf_of_lt P a' 1 w hlt, uProf_of_lt P a_t 1 w hlt]
                  dsimp only [a_t]; symm; apply update_of_ne; intro he
                  exact hwv_eq (Subtype.ext (by
                    have h1 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 1 x.1) he
                    simpa [p, Fin.removeNth_insertNth] using h1))
              · obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hlt
                generalize missCoord (Fin.insertNth (1 : Fin 5) true w.1) = k at heq hk1
                have hnev : w ≠ v := fun h1 ↦ hlt (h1 ▸ hwv)
                rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
                · exfalso; apply hw; dsimp only [g1t, g1]; rw [update_of_ne hnev, heq, update_of_ne (by decide), uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ01_a'.1, hZ01_t.1]
                · exact absurd rfl hk1
                · rw [heq]; simpa [show upSlot 1 2 = w3Sub 1 by decide] using hW1
                · rw [heq]; simpa [show upSlot 1 3 = w3Sub 2 by decide] using hW2
                · exfalso; apply hw; dsimp only [g1t, g1]; rw [update_of_ne hnev, heq, hup14, update_self, ← hup14, uProf_upSlot P _ (by decide)]
            have hc_ui : eval (uProf P a_t i₀) (topASub P) * eval gi (topBSub P) -
                eval gi (topASub P) * eval (uProf P a_t i₀) (topBSub P) = 0 := by
              refine sub_eq_zero.mpr (cross_eq_of_dead_diff_on_zeroSlot hMA 0
                (by
                  rw [← hupi_m0, uProf_upSlot P a_t hmi₀]
                  rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hZ01_t.2
                  · exact hZ01_t.1
                  · exact hZ01_t.1)
                (by dsimp only [gi]; rw [update_of_ne (by decide : (w3Sub 0 : NonTop4) ≠ w3Sub 3), hui_y0]) fun w hw ↦ ?_)
              by_cases hlt : Cube.weight (Fin.insertNth i₀ true w.1) < 4
              · exfalso; apply hw
                have hne3 : w ≠ w3Sub 3 := fun h1 ↦ by
                  subst h1; rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd hlt (by decide)
                dsimp only [gi]; rw [update_of_ne hne3, uProf_of_lt P a_t i₀ w hlt, uProf_of_lt P a' i₀ w hlt]
                dsimp only [a_t]; apply update_of_ne; intro he
                have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 i₀) he
                dsimp only at hb; rw [Fin.insertNth_apply_same, hpi₀] at hb; exact (fun h ↦ Bool.noConfusion h) hb
              · obtain ⟨heq, hki⟩ := eq_upSlot_of_not_lt i₀ w hlt
                generalize missCoord (Fin.insertNth i₀ true w.1) = k at heq hki
                rcases hi₀m₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
                · exact absurd rfl hki
                · exfalso; apply hw; dsimp only [gi]; rw [heq, update_of_ne (by decide), uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ01_t.2, hZ01_a'.2]
                · rw [heq]; simpa [show upSlot 0 2 = w3Sub 1 by decide] using hW1
                · rw [heq]; simpa [show upSlot 0 3 = w3Sub 2 by decide] using hW2
                · exfalso; apply hw; dsimp only [gi]; rw [heq, show upSlot 0 4 = w3Sub 3 by decide, update_self, ← show upSlot 0 4 = w3Sub 3 by decide, uProf_upSlot P _ (by decide)]
                · exfalso; apply hw; dsimp only [gi]; rw [heq, update_of_ne (by decide), uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ01_t.1, hZ01_a'.1]
                · rw [heq]; simpa [show upSlot 2 1 = w3Sub 1 by decide] using hW1
                · exact absurd rfl hki
                · rw [heq]; simpa [show upSlot 2 3 = w3Sub 2 by decide] using hW2
                · exfalso; apply hw; dsimp only [gi]; rw [heq, show upSlot 2 4 = w3Sub 3 by decide, update_self, ← show upSlot 2 4 = w3Sub 3 by decide, uProf_upSlot P _ (by decide)]
                · exfalso; apply hw; dsimp only [gi]; rw [heq, update_of_ne (by decide), uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ01_t.1, hZ01_a'.1]
                · rw [heq]; simpa [show upSlot 3 1 = w3Sub 1 by decide] using hW1
                · rw [heq]; simpa [show upSlot 3 2 = w3Sub 2 by decide] using hW2
                · exact absurd rfl hki
                · exfalso; apply hw; dsimp only [gi]; rw [heq, show upSlot 3 4 = w3Sub 3 by decide, update_self, ← show upSlot 3 4 = w3Sub 3 by decide, uProf_upSlot P _ (by decide)]
            have hc_t : eval (uProf P a_t 1) (topASub P) * eval (uProf P a_t i₀) (topBSub P) -
                eval (uProf P a_t i₀) (topASub P) * eval (uProf P a_t 1) (topBSub P) = 0 := by
              have h1 := cross_uProf h a_t hAt 1 i₀; linear_combination h1
            have hc_gi_g1 : eval gi (topASub P) * eval g1 (topBSub P) -
                eval g1 (topASub P) * eval gi (topBSub P) = 0 := by
              have h1 := congrArg (Polynomial.eval z4) hQz0
              simp only [Qz, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, hev_evalUni] at h1
              linear_combination -h1
            have hc_1 : eval g1t (topASub P) * eval (uProf P a_t i₀) (topBSub P) -
                eval (uProf P a_t i₀) (topASub P) * eval g1t (topBSub P) = 0 := by
              rcases hRu with rfl | rfl
              · have hm : eval (uProf P a_t 1) (topASub P) *
                    (eval g1t (topASub P) * eval (uProf P a_t i₀) (topBSub P) -
                     eval (uProf P a_t i₀) (topASub P) * eval g1t (topBSub P)) = 0 := by
                  linear_combination eval (uProf P a_t i₀) (topASub P) * hc_g1t + eval g1t (topASub P) * hc_t
                exact (mul_eq_zero.mp hm).resolve_left hRu_t
              · have hm : eval (uProf P a_t 1) (topBSub P) *
                    (eval g1t (topASub P) * eval (uProf P a_t i₀) (topBSub P) -
                     eval (uProf P a_t i₀) (topASub P) * eval g1t (topBSub P)) = 0 := by
                  linear_combination eval (uProf P a_t i₀) (topBSub P) * hc_g1t + eval g1t (topBSub P) * hc_t
                exact (mul_eq_zero.mp hm).resolve_left hRu_t
            have hc_2 : eval g1t (topASub P) * eval gi (topBSub P) -
                eval gi (topASub P) * eval g1t (topBSub P) = 0 := by
              rcases hRi₀ with rfl | rfl
              · have hm : eval (uProf P a_t i₀) (topASub P) *
                    (eval g1t (topASub P) * eval gi (topBSub P) -
                     eval gi (topASub P) * eval g1t (topBSub P)) = 0 := by
                  linear_combination eval gi (topASub P) * hc_1 + eval g1t (topASub P) * hc_ui
                exact (mul_eq_zero.mp hm).resolve_left hRi₀_t
              · have hm : eval (uProf P a_t i₀) (topBSub P) *
                    (eval g1t (topASub P) * eval gi (topBSub P) -
                     eval gi (topASub P) * eval g1t (topBSub P)) = 0 := by
                  linear_combination eval gi (topBSub P) * hc_1 + eval g1t (topBSub P) * hc_ui
                exact (mul_eq_zero.mp hm).resolve_left hRi₀_t
            have hc_3 : eval g1t (topASub P) * eval g1 (topBSub P) -
                eval g1 (topASub P) * eval g1t (topBSub P) = 0 := by
              rcases hRi₀ with rfl | rfl
              · have hm : eval gi (topASub P) *
                    (eval g1t (topASub P) * eval g1 (topBSub P) -
                     eval g1 (topASub P) * eval g1t (topBSub P)) = 0 := by
                  linear_combination eval g1 (topASub P) * hc_2 + eval g1t (topASub P) * hc_gi_g1
                exact (mul_eq_zero.mp hm).resolve_left hgi0
              · have hm : eval gi (topBSub P) *
                    (eval g1t (topASub P) * eval g1 (topBSub P) -
                     eval g1 (topASub P) * eval g1t (topBSub P)) = 0 := by
                  linear_combination eval g1 (topBSub P) * hc_2 + eval g1t (topBSub P) * hc_gi_g1
                exact (mul_eq_zero.mp hm).resolve_left hgi0
            have h2pt := eval_wronskianSub_two_point_diff' hMA v g1 t (a' p)
            have hself : update g1 v (a' p) = g1 := by
              rw [show a' p = g1 v by dsimp only [g1]; rw [update_of_ne hv_ne_y3, uProf_of_lt P a' 1 v hwv], update_eq_self]
            rw [hself] at h2pt
            have hW_0 : (t - a' p) * eval g1 (wronskianSub P v) = 0 := by
              change _ = eval g1t (topASub P) * eval g1 (topBSub P) - eval g1 (topASub P) * eval g1t (topBSub P) at h2pt
              linear_combination h2pt + hc_3
            rw [(mul_eq_zero.mp hW_0).resolve_left (sub_ne_zero.mpr ht_ne), mul_zero]
        exact (mul_eq_zero.mp hprod_Wz).resolve_left hqRgi_ne
      have hres := congrArg (Polynomial.eval (lowerZ P id a' 4)) hWz0
      rw [Polynomial.eval_zero, hev_evalUni, ← hup14, ← uProf_upSlot (r := 1) P a' (by decide : (4 : Fin 5) ≠ 1), update_eq_self] at hres
      rw [← hup10] at hu1_y0
      exact eval_update_zero_eq_zero hu1_y0 hres
    simpa [hup10] using hW0
  rcases hi₀_nd with hA | hB <;> rcases hU1_nd with hA1 | hB1
  · exact hcore _ _ (Or.inl rfl) (Or.inl rfl) hA hA1
  · exact hcore _ _ (Or.inl rfl) (Or.inr rfl) hA hB1
  · exact hcore _ _ (Or.inr rfl) (Or.inl rfl) hB hA1
  · exact hcore _ _ (Or.inr rfl) (Or.inr rfl) hB hB1

/-- Case 3c master killer: once `A|_{y₀=0} = g * (a₀ + a₁ y₃)` and `B|_{y₀=0} = g * (b₀ + b₁ y₃)`
with `a₁ b₀ - a₀ b₁ ≠ 0`, ANY irreducible `Kf ∣ B` with `U_{u_hi}` (`u_hi ∈ {1, 2, 3}`) AND `U₄`
both nondeg on `Kf(L₀) = 0`, `L_r` (`r = 0..4`) having `A` unkilled, and either `L₄` or `L₃` having
`W_{y₁}` unkilled yields `False` (via `Kf(L₀) ∣ A(L₃) B(L₄) - B(L₃) A(L₄)` + `pderiv (edgeY5 1 4/3)`)! -/
theorem case3c_kill_y3_of_U_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {g : MvPolynomial NonTop4 K} {a₀ a₁ b₀ b₁ : K}
    (hA0_eq : evalZeroVar (w3Sub 0) (topASub P) = g * (C a₀ + C a₁ * X (w3Sub 3)))
    (hB0_eq : evalZeroVar (w3Sub 0) (topBSub P) = g * (C b₀ + C b₁ * X (w3Sub 3)))
    (hdet : a₁ * b₀ - a₀ * b₁ ≠ 0)
    {Kf : MvPolynomial NonTop4 K} (hKf_irr : Irreducible Kf) (hKf_dvd : Kf ∣ topBSub P)
    {vstar : NonTop4} (hvKf : vstar ∈ Kf.vars)
    {u_hi : Fin 5} (hu_hi : u_hi = 1 ∨ u_hi = 2 ∨ u_hi = 3)
    (hA_nd : ∀ r : Fin 5, ¬ rename (lowerInitSub 0) Kf ∣ lowerA4 (polyFn P) r)
    (hUhi_nd : ¬ rename (lowerInitSub 0) Kf ∣ clearedUpperZero P u_hi 0 (topASub P) ∨
               ¬ rename (lowerInitSub 0) Kf ∣ clearedUpperZero P u_hi 0 (topBSub P))
    (hU4_nd : ¬ rename (lowerInitSub 0) Kf ∣ clearedUpperZero P 4 0 (topASub P) ∨
              ¬ rename (lowerInitSub 0) Kf ∣ clearedUpperZero P 4 0 (topBSub P))
    (hW_nd : ¬ rename (lowerInitSub 0) Kf ∣ rename (lowerInitSub 4) (wronskianSub P (w3Sub 1)) ∨
             ¬ rename (lowerInitSub 0) Kf ∣ rename (lowerInitSub 3) (wronskianSub P (w3Sub 1))) :
    False := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  set Kf0 := rename (lowerInitSub 0) Kf
  set xstar := lowerInitSub 0 vstar
  have hKf0_irr : Irreducible Kf0 := irreducible_rename_of_injective (lowerInitSub_injective 0) hKf_irr
  have hKf0_deg : Kf0.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := Kf) (lowerInitSub_injective 0) vstar).le.trans
      ((degreeOf_dvd_le hBne hKf_dvd vstar).trans (hBdeg vstar))
  have hxKf0 : xstar ∈ Kf0.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 0) Kf vstar).mpr hvKf
  have hu0 : u_hi ≠ 0 := by rcases hu_hi with rfl | rfl | rfl <;> decide
  have hu4 : u_hi ≠ 4 := by rcases hu_hi with rfl | rfl | rfl <;> decide
  have hup_hi0 : upSlot u_hi 0 = w3Sub 0 := by rcases hu_hi with rfl | rfl | rfl <;> decide
  have hup_hi4 : upSlot u_hi 4 = w3Sub 3 := by rcases hu_hi with rfl | rfl | rfl <;> decide
  -- Step 1: `Kf0 ∣ lowerA4 3 * lowerB4 4 - lowerB4 3 * lowerA4 4`!
  have hdvd34 : Kf0 ∣ lowerA4 (polyFn P) 3 * lowerB4 (polyFn P) 4 -
      lowerB4 (polyFn P) 3 * lowerA4 (polyFn P) 4 := by
    have hcore (Rhi R4 : MvPolynomial NonTop4 K)
        (hRhi : Rhi = topASub P ∨ Rhi = topBSub P) (hR4 : R4 = topASub P ∨ R4 = topBSub P)
        (hRhi_nd : ¬ Kf0 ∣ clearedUpperZero P u_hi 0 Rhi)
        (hR4_nd : ¬ Kf0 ∣ clearedUpperZero P 4 0 R4) :
        Kf0 ∣ lowerA4 (polyFn P) 3 * lowerB4 (polyFn P) 4 -
          lowerB4 (polyFn P) 3 * lowerA4 (polyFn P) 4 := by
      have hRhi_deg : ∀ w, Rhi.degreeOf w ≤ 1 := by rcases hRhi with rfl | rfl; exact hAdeg; exact hBdeg
      have hR4_deg : ∀ w, R4.degreeOf w ≤ 1 := by rcases hR4 with rfl | rfl; exact hAdeg; exact hBdeg
      let Q : MvPolynomial (InitialVertex 4) K :=
        (∏ r : Fin 5, lowerA4 (polyFn P) r) * clearedUpperZero P u_hi 0 Rhi * clearedUpperZero P 4 0 R4
      have hQ_nd : ¬ Kf0 ∣ Q := fun hd ↦ by
        have hp := hKf0_irr.prime
        rcases hp.dvd_or_dvd hd with hL | hR
        · rcases hp.dvd_or_dvd hL with hP | hUhi
          · obtain ⟨r, _, hr⟩ := (hp.dvd_finsetProd_iff _).mp hP
            exact hA_nd r hr
          · exact hRhi_nd hUhi
        · exact hR4_nd hR
      refine dvd_of_eval_ratSub_eq_zero_nd hKf0_irr hKf0_deg hxKf0 hQ_nd fun a ha1 haQ ↦ ?_
      set a' := update a xstar (-eval a (evalZeroVar xstar Kf0) / eval a (pderiv xstar Kf0))
      have hKf0_0 : eval a' Kf0 = 0 := eval_ratSub_self hKf0_deg a ha1
      dsimp only [Q] at haQ; simp only [map_mul, map_prod] at haQ
      have hAall (r : Fin 5) : eval a' (lowerA4 (polyFn P) r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul haQ)) r (Finset.mem_univ r)
      have hZ0_0 : lowerZ P id a' 0 = 0 := by
        obtain ⟨q, hq⟩ := hKf_dvd
        have hB0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hKf0_0, zero_mul]
        unfold lowerZ; simp only [Function.comp_id]; rw [hB0, neg_zero, zero_div]
      have hhi_y0 : uProf P a' u_hi (w3Sub 0) = 0 := by rw [← hup_hi0, uProf_upSlot P a' hu0.symm, hZ0_0]
      have h4_y0 : uProf P a' 4 (w3Sub 0) = 0 := by rw [← show upSlot 4 0 = w3Sub 0 by decide, uProf_upSlot P a' (by decide), hZ0_0]
      have hhi_y3 : uProf P a' u_hi (w3Sub 3) = lowerZ P id a' 4 := by rw [← hup_hi4, uProf_upSlot P a' hu4.symm]
      have h4_y3 : uProf P a' 4 (w3Sub 3) = lowerZ P id a' 3 := by rw [← show upSlot 4 3 = w3Sub 3 by decide, uProf_upSlot P a' (by decide)]
      have hev_hi_A : eval (uProf P a' u_hi) (topASub P) = eval (uProf P a' u_hi) g * (a₀ + a₁ * lowerZ P id a' 4) := by
        rw [← eval_evalZeroVar_of_eq_zero hhi_y0, hA0_eq]; simp [hhi_y3]
      have hev_hi_B : eval (uProf P a' u_hi) (topBSub P) = eval (uProf P a' u_hi) g * (b₀ + b₁ * lowerZ P id a' 4) := by
        rw [← eval_evalZeroVar_of_eq_zero hhi_y0, hB0_eq]; simp [hhi_y3]
      have hev_4_A : eval (uProf P a' 4) (topASub P) = eval (uProf P a' 4) g * (a₀ + a₁ * lowerZ P id a' 3) := by
        rw [← eval_evalZeroVar_of_eq_zero h4_y0, hA0_eq]; simp [h4_y3]
      have hev_4_B : eval (uProf P a' 4) (topBSub P) = eval (uProf P a' 4) g * (b₀ + b₁ * lowerZ P id a' 3) := by
        rw [← eval_evalZeroVar_of_eq_zero h4_y0, hB0_eq]; simp [h4_y3]
      have hg_hi : eval (uProf P a' u_hi) g ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul haQ)
        rw [eval_clearedUpperZero hu0.symm hRhi_deg a' (fun r _ _ ↦ hAall r)] at h1
        have h2 := eval_ne_zero_of_update_zero (by rw [hup_hi0]; exact hhi_y0) (right_ne_zero_of_mul h1)
        rcases hRhi with rfl | rfl
        · rw [hev_hi_A] at h2; exact left_ne_zero_of_mul h2
        · rw [hev_hi_B] at h2; exact left_ne_zero_of_mul h2
      have hg_4 : eval (uProf P a' 4) g ≠ 0 := by
        have h1 := right_ne_zero_of_mul haQ
        rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 4) hR4_deg a' (fun r _ _ ↦ hAall r)] at h1
        have h2 := eval_ne_zero_of_update_zero (by rw [show upSlot 4 0 = w3Sub 0 by decide]; exact h4_y0) (right_ne_zero_of_mul h1)
        rcases hR4 with rfl | rfl
        · rw [hev_4_A] at h2; exact left_ne_zero_of_mul h2
        · rw [hev_4_B] at h2; exact left_ne_zero_of_mul h2
      have hcr := cross_uProf h a' hAall u_hi 4
      rw [hev_hi_A, hev_hi_B, hev_4_A, hev_4_B] at hcr
      have hfac : eval (uProf P a' u_hi) g * eval (uProf P a' 4) g * (a₁ * b₀ - a₀ * b₁) *
          (lowerZ P id a' 4 - lowerZ P id a' 3) = 0 := by linear_combination hcr
      have hZ_eq : lowerZ P id a' 4 = lowerZ P id a' 3 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (mul_ne_zero hg_hi hg_4) hdet))
      unfold lowerZ at hZ_eq; simp only [Function.comp_id] at hZ_eq
      have hA3 := hAall 3; have hA4 := hAall 4
      simp only [map_sub, map_mul]
      field_simp [hA3, hA4] at hZ_eq
      linear_combination -hZ_eq
    rcases hUhi_nd with hA | hB <;> rcases hU4_nd with hA4 | hB4
    · exact hcore _ _ (Or.inl rfl) (Or.inl rfl) hA hA4
    · exact hcore _ _ (Or.inl rfl) (Or.inr rfl) hA hB4
    · exact hcore _ _ (Or.inr rfl) (Or.inl rfl) hB hA4
    · exact hcore _ _ (Or.inr rfl) (Or.inr rfl) hB hB4
  -- Step 2: Differentiate `hdvd34` with respect to `edgeY5 1 4` (or `edgeY5 1 3`)!
  rcases hW_nd with hW4 | hW3
  · set pe : InitialVertex 4 := edgeY5 1 4 (by decide)
    have hpe_not_Kf0 : pe ∉ Kf0.vars := fun hm ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) Kf hm)
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) hw
      rw [lowerInitSub_bit_self 0 w, show pe.1 0 = true by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have hpe_not_L3 (R' : MvPolynomial NonTop4 K) : pe ∉ (rename (lowerInitSub 3) R').vars := fun hm ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) R' hm)
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 3) hw
      rw [lowerInitSub_bit_self 3 w, show pe.1 3 = true by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have hpd_A3 : pderiv pe (lowerA4 (polyFn P) 3) = 0 := by
      rw [lowerA4_eq_rename_topASub hMA]; exact pderiv_eq_zero_of_notMem_vars (hpe_not_L3 _)
    have hpd_B3 : pderiv pe (lowerB4 (polyFn P) 3) = 0 := by
      rw [lowerB4_eq_rename_topBSub hMA]; exact pderiv_eq_zero_of_notMem_vars (hpe_not_L3 _)
    have hpd_Kf0 : pderiv pe Kf0 = 0 := pderiv_eq_zero_of_notMem_vars hpe_not_Kf0
    obtain ⟨q, hq⟩ := hdvd34
    have hq_pd := congrArg (pderiv pe) hq
    simp only [map_sub, Derivation.leibniz, hpd_A3, hpd_B3, hpd_Kf0, smul_eq_mul, mul_zero,   add_zero] at hq_pd
    have hdvd_pd : Kf0 ∣ lowerA4 (polyFn P) 3 * pderiv pe (lowerB4 (polyFn P) 4) -
        lowerB4 (polyFn P) 3 * pderiv pe (lowerA4 (polyFn P) 4) := ⟨pderiv pe q, hq_pd⟩
    have hpd_A4 : pderiv pe (lowerA4 (polyFn P) 4) = rename (lowerInitSub 4) (pderiv (w3Sub 1) (topASub P)) := by
      rw [lowerA4_eq_rename_topASub hMA, show pe = lowerInitSub 4 (w3Sub 1) by decide]
      exact pderiv_rename_unique (fun x ↦ (lowerInitSub_injective 4).eq_iff) _
    have hpd_B4 : pderiv pe (lowerB4 (polyFn P) 4) = rename (lowerInitSub 4) (pderiv (w3Sub 1) (topBSub P)) := by
      rw [lowerB4_eq_rename_topBSub hMA, show pe = lowerInitSub 4 (w3Sub 1) by decide]
      exact pderiv_rename_unique (fun x ↦ (lowerInitSub_injective 4).eq_iff) _
    have hdvd_W : Kf0 ∣ lowerA4 (polyFn P) 3 * rename (lowerInitSub 4) (wronskianSub P (w3Sub 1)) := by
      have hid : lowerA4 (polyFn P) 3 * rename (lowerInitSub 4) (wronskianSub P (w3Sub 1)) =
          pderiv pe (lowerA4 (polyFn P) 4) *
            (lowerA4 (polyFn P) 3 * lowerB4 (polyFn P) 4 - lowerB4 (polyFn P) 3 * lowerA4 (polyFn P) 4) -
          lowerA4 (polyFn P) 4 *
            (lowerA4 (polyFn P) 3 * pderiv pe (lowerB4 (polyFn P) 4) - lowerB4 (polyFn P) 3 * pderiv pe (lowerA4 (polyFn P) 4)) := by
        rw [wronskianSub, map_sub, map_mul, map_mul, ← lowerA4_eq_rename_topASub hMA,
          ← lowerB4_eq_rename_topBSub hMA, ← hpd_A4, ← hpd_B4]; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right ⟨q, hq⟩ _) (dvd_mul_of_dvd_right hdvd_pd _)
    rcases hKf0_irr.prime.dvd_or_dvd hdvd_W with h3 | h4
    · exact hA_nd 3 h3
    · exact hW4 h4
  · set pe : InitialVertex 4 := edgeY5 1 3 (by decide)
    have hpe_not_Kf0 : pe ∉ Kf0.vars := fun hm ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) Kf hm)
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) hw
      rw [lowerInitSub_bit_self 0 w, show pe.1 0 = true by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have hpe_not_L4 (R' : MvPolynomial NonTop4 K) : pe ∉ (rename (lowerInitSub 4) R').vars := fun hm ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 4) R' hm)
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 4) hw
      rw [lowerInitSub_bit_self 4 w, show pe.1 4 = true by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have hpd_A4 : pderiv pe (lowerA4 (polyFn P) 4) = 0 := by
      rw [lowerA4_eq_rename_topASub hMA]; exact pderiv_eq_zero_of_notMem_vars (hpe_not_L4 _)
    have hpd_B4 : pderiv pe (lowerB4 (polyFn P) 4) = 0 := by
      rw [lowerB4_eq_rename_topBSub hMA]; exact pderiv_eq_zero_of_notMem_vars (hpe_not_L4 _)
    have hpd_Kf0 : pderiv pe Kf0 = 0 := pderiv_eq_zero_of_notMem_vars hpe_not_Kf0
    obtain ⟨q, hq⟩ := hdvd34
    have hq_pd := congrArg (pderiv pe) hq
    simp only [map_sub, Derivation.leibniz, hpd_A4, hpd_B4, hpd_Kf0, smul_eq_mul, mul_zero,  zero_add, add_zero] at hq_pd
    have hdvd_pd : Kf0 ∣ pderiv pe (lowerA4 (polyFn P) 3) * lowerB4 (polyFn P) 4 -
        pderiv pe (lowerB4 (polyFn P) 3) * lowerA4 (polyFn P) 4 := ⟨pderiv pe q, by linear_combination hq_pd⟩
    have hpd_A3 : pderiv pe (lowerA4 (polyFn P) 3) = rename (lowerInitSub 3) (pderiv (w3Sub 1) (topASub P)) := by
      rw [lowerA4_eq_rename_topASub hMA, show pe = lowerInitSub 3 (w3Sub 1) by decide]
      exact pderiv_rename_unique (fun x ↦ (lowerInitSub_injective 3).eq_iff) _
    have hpd_B3 : pderiv pe (lowerB4 (polyFn P) 3) = rename (lowerInitSub 3) (pderiv (w3Sub 1) (topBSub P)) := by
      rw [lowerB4_eq_rename_topBSub hMA, show pe = lowerInitSub 3 (w3Sub 1) by decide]
      exact pderiv_rename_unique (fun x ↦ (lowerInitSub_injective 3).eq_iff) _
    have hdvd_W : Kf0 ∣ lowerA4 (polyFn P) 4 * rename (lowerInitSub 3) (wronskianSub P (w3Sub 1)) := by
      have hid : lowerA4 (polyFn P) 4 * rename (lowerInitSub 3) (wronskianSub P (w3Sub 1)) =
          lowerA4 (polyFn P) 3 *
            (pderiv pe (lowerA4 (polyFn P) 3) * lowerB4 (polyFn P) 4 - pderiv pe (lowerB4 (polyFn P) 3) * lowerA4 (polyFn P) 4) -
          pderiv pe (lowerA4 (polyFn P) 3) *
            (lowerA4 (polyFn P) 3 * lowerB4 (polyFn P) 4 - lowerB4 (polyFn P) 3 * lowerA4 (polyFn P) 4) := by
        rw [wronskianSub, map_sub, map_mul, map_mul, ← lowerA4_eq_rename_topASub hMA,
          ← lowerB4_eq_rename_topBSub hMA, ← hpd_A3, ← hpd_B3]; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hdvd_pd _) (dvd_mul_of_dvd_right ⟨q, hq⟩ _)
    rcases hKf0_irr.prime.dvd_or_dvd hdvd_W with h4 | h3
    · exact hA_nd 4 h4
    · exact hW3 h3

set_option maxHeartbeats 800000 in
/-- Case 3c helper 3: handles the edge case where `b = C b₀ + C b₁ * X y₃ ∣ B` (`b₁ ≠ 0`),
`¬ (C b₀ + C b₁ * X w₁₂) ∣ g`, and `(C b₀ + C b₁ * X y₀) ∣ A` — killed cleanly via `clFull_cross P 1 4`
evaluated on `a(01110) = -b₀ / b₁` where `Z₀ = 0`, `A(L₄) = 0`, `B(L₄) ≠ 0`! -/
theorem case3c_kill_K0_dvd_A [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {g : MvPolynomial NonTop4 K} {a₀ a₁ b₀ b₁ : K}
    (hA0_eq : evalZeroVar (w3Sub 0) (topASub P) = g * (C a₀ + C a₁ * X (w3Sub 3)))
    (hB0_eq : evalZeroVar (w3Sub 0) (topBSub P) = g * (C b₀ + C b₁ * X (w3Sub 3)))
    (hdet : a₁ * b₀ - a₀ * b₁ ≠ 0) (hb₁ : b₁ ≠ 0)
    (hy3_g : w3Sub 3 ∉ g.vars) (hy0_g : w3Sub 0 ∉ g.vars)
    (hK_dvd_B : (C b₀ + C b₁ * X (w3Sub 3)) ∣ topBSub P)
    (hK0_dvd_A : (C b₀ + C b₁ * X (w3Sub 0)) ∣ topASub P)
    (hKw12_nd_g : ¬ (C b₀ + C b₁ * X (w2Sub 1 2 (by decide))) ∣ g) :
    False := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hAne := topASub_ne_zero' h
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    have hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0 := by rw [hA0_eq, h0, zero_mul]
    have hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0 := by rw [hB0_eq, h0, zero_mul]
    have hXA : X (w3Sub 0) ∣ topASub P := ⟨pderiv (w3Sub 0) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0)); rwa [hA0, add_zero] at h1⟩
    have hXB : X (w3Sub 0) ∣ topBSub P := ⟨pderiv (w3Sub 0) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0)); rwa [hB0, add_zero] at h1⟩
    exact (irreducible_X_sub (w3Sub 0)).not_isUnit
      ((coprime_topABSub h.irreducible h.fullSupport hMA).2.2 _ hXA hXB)
  -- `clNo4 S`: cleared evaluation of `S` (`w3Sub 3 ∉ S.vars`) on `U₁` without `lowerA4 4`.
  let clNo4Gen (LA LB : Fin 5 → MvPolynomial (InitialVertex 4) K) (S : MvPolynomial NonTop4 K) :
      MvPolynomial (InitialVertex 4) K :=
    ∑ d ∈ S.support, C (S.coeff d) *
      (∏ u ∈ Finset.univ.erase (w3Sub 3),
        if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
          (X ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else
          let k := missCoord (Fin.insertNth (1 : Fin 5) true u.1)
          if d u = 0 then LA k else -LB k)
  let clNo4 (S : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
    clNo4Gen (lowerA4 (polyFn P)) (lowerB4 (polyFn P)) S
  have hev_clNo4_gen (LA LB : Fin 5 → MvPolynomial (InitialVertex 4) K)
      {S : MvPolynomial NonTop4 K} (hSdeg : ∀ u, S.degreeOf u ≤ 1) (hy3S : w3Sub 3 ∉ S.vars)
      (a : InitialData 4 K) (haA : ∀ k : Fin 5, k ≠ 1 → k ≠ 4 → eval a (LA k) ≠ 0)
      (hZ : ∀ k : Fin 5, k ≠ 1 → k ≠ 4 → uProf P a 1 (upSlot 1 k) = -eval a (LB k) / eval a (LA k)) :
      eval a (clNo4Gen LA LB S) =
        (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 4, eval a (LA k)) *
        eval (update (uProf P a 1) (w3Sub 3) 0) S := by
    have hsum : eval (update (uProf P a 1) (w3Sub 3) 0) S =
        ∑ d ∈ S.support, S.coeff d * ∏ u ∈ Finset.univ.erase (w3Sub 3), (uProf P a 1 u) ^ d u := by
      conv_lhs => rw [S.as_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [monomial_eq, map_mul, eval_C, Finsupp.prod, map_prod]
      congr 1
      have hsub : d.support ⊆ Finset.univ.erase (w3Sub 3) := fun u hu ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hy3S (by
          rw [mem_vars_iff_mem_support]; exact ⟨d, hd, by rwa [← heq]⟩), Finset.mem_univ u⟩
      rw [← Finset.prod_subset hsub]
      · exact Finset.prod_congr rfl fun u hu ↦ by
          rw [map_pow, eval_X, update_of_ne (Finset.mem_erase.mp (hsub hu)).1]
      · intro u _ hu; simp [Finsupp.notMem_support_iff.mp hu]
    rw [hsum, Finset.mul_sum]; dsimp only [clNo4Gen]; rw [map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [map_mul, eval_C, map_prod]
    have hden : (∏ u ∈ Finset.univ.erase (w3Sub 3),
        if Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then (1 : K)
        else eval a (LA (missCoord (Fin.insertNth (1 : Fin 5) true u.1)))) =
        ∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 4, eval a (LA k) := by
      have hsub : ((Finset.univ.erase (1 : Fin 5)).erase 4).image (upSlot 1) ⊆ Finset.univ.erase (w3Sub 3) := by
        intro u hu; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        refine Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp hk).1 ?_, Finset.mem_univ _⟩
        exact upSlot_injective 1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (by decide)
          (heq.trans (by decide : w3Sub 3 = upSlot 1 4))
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_image (fun k₁ hk₁ k₂ hk₂ heq ↦
          upSlot_injective 1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk₁).2).1
            (Finset.mem_erase.mp (Finset.mem_erase.mp hk₂).2).1 heq)]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk1 : k ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        rw [ite_eq_right (not_lt_upSlot hk1), missCoord_upSlot hk1]
      · intro u hu hnot
        by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
        · exact ite_eq_left hw
        · exfalso; apply hnot
          obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 u hw
          set k := missCoord (Fin.insertNth 1 true u.1)
          have hk4 : k ≠ 4 := fun h4 ↦ (Finset.mem_erase.mp hu).1 (by rw [heq, h4]; decide)
          exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk4, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩⟩, heq.symm⟩
    have hpart : (∏ u ∈ Finset.univ.erase (w3Sub 3),
        eval a (if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
          (X ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ : MvPolynomial (InitialVertex 4) K) ^ d u
        else
          let k := missCoord (Fin.insertNth (1 : Fin 5) true u.1)
          if d u = 0 then LA k else -LB k)) =
        (∏ u ∈ Finset.univ.erase (w3Sub 3),
          if Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then (1 : K)
          else eval a (LA (missCoord (Fin.insertNth (1 : Fin 5) true u.1)))) *
        (∏ u ∈ Finset.univ.erase (w3Sub 3), (uProf P a 1 u) ^ d u) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
      · rw [dite_eq_left hw, ite_eq_left hw, one_mul, map_pow, eval_X, uProf_of_lt P a 1 u hw]
      · rw [dite_eq_right hw, ite_eq_right hw]
        obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 u hw
        set k := missCoord (Fin.insertNth 1 true u.1)
        have hk4 : k ≠ 4 := fun h4 ↦ (Finset.mem_erase.mp hu).1 (by rw [heq, h4]; decide)
        have hdu : d u = 0 ∨ d u = 1 := by have hle := (monomial_le_degreeOf u hd).trans (hSdeg u); omega
        have huZ : uProf P a 1 u = -eval a (LB k) / eval a (LA k) := by
          rw [heq]; exact hZ k hk1 hk4
        rcases hdu with hd0 | hd1
        · rw [ite_eq_left hd0, hd0, pow_zero, mul_one]
        · rw [ite_eq_right (by omega), hd1, pow_one, map_neg, huZ]
          have hAk : eval a (LA k) ≠ 0 := haA k hk1 hk4
          field_simp [hAk]
    rw [hpart, hden]; ring
  have hev_clNo4 {S : MvPolynomial NonTop4 K} (hSdeg : ∀ u, S.degreeOf u ≤ 1) (hy3S : w3Sub 3 ∉ S.vars)
      (a : InitialData 4 K) (haA : ∀ k : Fin 5, k ≠ 1 → k ≠ 4 → eval a (lowerA4 (polyFn P) k) ≠ 0) :
      eval a (clNo4 S) =
        (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 4, eval a (lowerA4 (polyFn P) k)) *
        eval (update (uProf P a 1) (w3Sub 3) 0) S :=
    hev_clNo4_gen (lowerA4 (polyFn P)) (lowerB4 (polyFn P)) hSdeg hy3S a haA
      (fun k hk1 _ ↦ by rw [uProf_upSlot P a hk1]; rfl)
  have hclFull_decomp {R : MvPolynomial NonTop4 K} (hRdeg : ∀ u, R.degreeOf u ≤ 1) :
      clFull P 1 R = lowerA4 (polyFn P) 4 * clNo4 (evalZeroVar (w3Sub 3) R) -
        lowerB4 (polyFn P) 4 * clNo4 (pderiv (w3Sub 3) R) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ k ∈ Finset.univ.erase (1 : Fin 5), lowerA4 (polyFn P) k)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [lowerA4_eq_rename_topASub hMA]
        exact (fun h0 ↦ hAne (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero])))) fun a ha ↦ ?_)
    have hA_ne (k : Fin 5) (hk1 : k ≠ 1) : eval a (lowerA4 (polyFn P) k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha) k (Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩)
    rw [map_sub, map_sub, map_mul, map_mul, eval_clFull 1 hRdeg a hA_ne,
      hev_clNo4 (fun w ↦ (degreeOf_evalZeroVar_le' _ _ _).trans (hRdeg w)) (notMem_vars_evalZeroVar _ _) a (fun k hk1 _ ↦ hA_ne k hk1),
      hev_clNo4 (fun w ↦ (degreeOf_pderiv_le' _ _ R).trans (hRdeg w)) (notMem_vars_pderiv_of_degreeOf_le_one (hRdeg (w3Sub 3))) a (fun k hk1 _ ↦ hA_ne k hk1)]
    have hprod_split : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) =
        eval a (lowerA4 (polyFn P) 4) * ∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 4, eval a (lowerA4 (polyFn P) k) := by
      rw [← Finset.mul_prod_erase (a := 4) (Finset.univ.erase (1 : Fin 5)) (fun k ↦ eval a (lowerA4 (polyFn P) k)) (by decide)]
    have hRev := congrArg (MvPolynomial.eval (uProf P a 1)) (eq_X_mul_pderiv_add_evalZeroVar (hRdeg (w3Sub 3)))
    simp only [map_add, map_mul, eval_X] at hRev
    have hev_pd : eval (uProf P a 1) (pderiv (w3Sub 3) R) = eval (update (uProf P a 1) (w3Sub 3) 0) (pderiv (w3Sub 3) R) :=
      eval_congr_vars fun w hw ↦ (by symm; apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hRdeg (w3Sub 3)) hw)
    have hev_ez : eval (uProf P a 1) (evalZeroVar (w3Sub 3) R) = eval (update (uProf P a 1) (w3Sub 3) 0) (evalZeroVar (w3Sub 3) R) :=
      eval_congr_vars fun w hw ↦ (by symm; apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w3Sub 3) R hw)
    have hy3_eq : uProf P a 1 (w3Sub 3) = -eval a (lowerB4 (polyFn P) 4) / eval a (lowerA4 (polyFn P) 4) := by
      rw [← show upSlot 1 4 = w3Sub 3 by decide, uProf_upSlot P a (by decide)]; rfl
    rw [hRev, hev_pd, hev_ez, hy3_eq, hprod_split]
    have hA4 := hA_ne 4 (by decide)
    field_simp [hA4]; ring
  -- Now work on the hyperplane `xstar = 01110 = lowerInitSub 0 (w3Sub 3) = lowerInitSub 4 (w3Sub 0)` = `-b₀ / b₁`!
  set xstar : InitialVertex 4 := lowerInitSub 0 (w3Sub 3)
  set Kx : MvPolynomial (InitialVertex 4) K := C b₀ + C b₁ * X xstar
  have hKx_irr : Irreducible Kx := by
    have h1 := irreducible_linear_graph (K := K) (α := C b₁) (β := C b₀) (v := xstar)
      (by simp [hb₁]) (by simp) (by simp) (fun q hq _ ↦ isUnit_of_dvd_one (by
        have hunit : IsUnit (C b₁ : MvPolynomial (InitialVertex 4) K) := (isUnit_iff_ne_zero.mpr hb₁).map C
        exact dvd_trans hq (hunit.dvd)))
    simpa [Kx, add_comm] using h1
  have hKx_eq_L0 : Kx = rename (lowerInitSub 0) (C b₀ + C b₁ * X (w3Sub 3)) := by simp [Kx, xstar]
  have hKx_eq_L4 : Kx = rename (lowerInitSub 4) (C b₀ + C b₁ * X (w3Sub 0)) := by
    simp [Kx, show xstar = lowerInitSub 4 (w3Sub 0) by decide]
  have hKx_nd_A (r : Fin 5) (hr4 : r ≠ 4) : ¬ Kx ∣ lowerA4 (polyFn P) r := by
    by_cases hr0 : r = 0
    · subst hr0; rw [hKx_eq_L0]
      have hKb_irr : Irreducible (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K) := by
        have h1 := irreducible_linear_graph (K := K) (α := C b₁) (β := C b₀) (v := w3Sub 3)
          (by simp [hb₁]) (by simp) (by simp) (fun q hq _ ↦ isUnit_of_dvd_one (dvd_trans hq ((isUnit_iff_ne_zero.mpr hb₁).map C).dvd))
        simpa [add_comm] using h1
      exact not_dvd_lowerA4_self h hKb_irr hK_dvd_B 0
    · rw [lowerA4_eq_rename_topASub hMA]
      have hx_not : xstar ∉ (rename (lowerInitSub r) (topASub P)).vars := fun hm ↦ by
        obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub r) (topASub P) hm)
        have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 r) hw
        have hxr : xstar.1 r = true := (by decide : ∀ r' : Fin 5, r' ≠ 0 → r' ≠ 4 → (lowerInitSub 0 (w3Sub 3)).1 r' = true) r hr0 hr4
        rw [lowerInitSub_bit_self r w, hxr] at hb; exact (fun h ↦ Bool.noConfusion h) hb
      have hx_in : xstar ∈ Kx.vars := by
        by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv xstar Kx = C b₁ := by simp [Kx]
        rw [h1] at hpd; exact hb₁ (by simpa using congrArg (MvPolynomial.eval 0) hpd)
      intro hd
      exact notMem_vars_of_dvd ((fun h0 ↦ hAne (rename_injective _ (lowerInitSub_injective r) (by rw [h0, map_zero])))) hd hx_not hx_in
  have hKx_nd_B4 : ¬ Kx ∣ lowerB4 (polyFn P) 4 := by
    rw [hKx_eq_L4, lowerB4_eq_rename_topBSub hMA]
    intro hd
    obtain ⟨q, hq⟩ := hd
    let inv4 := Function.invFun (lowerInitSub 4)
    have hinv : inv4 ∘ lowerInitSub 4 = id := funext (Function.leftInverse_invFun (lowerInitSub_injective 4))
    have h1 := congrArg (rename inv4) hq
    rw [map_mul, rename_rename, rename_rename, hinv, rename_id, AlgHom.id_apply, AlgHom.id_apply] at h1
    have hK0_irr : Irreducible (C b₀ + C b₁ * X (w3Sub 0) : MvPolynomial NonTop4 K) := by
      have h2 := irreducible_linear_graph (K := K) (α := C b₁) (β := C b₀) (v := w3Sub 0)
        (by simp [hb₁]) (by simp) (by simp) (fun q' hq' _ ↦ isUnit_of_dvd_one (dvd_trans hq' ((isUnit_iff_ne_zero.mpr hb₁).map C).dvd))
      simpa [add_comm] using h2
    exact hK0_irr.not_isUnit ((coprime_topABSub h.irreducible h.fullSupport hMA).2.2 _ hK0_dvd_A ⟨rename inv4 q, h1⟩)
  -- Check `clNo4 g` is not divisible by `Kx` (using `¬ (C b₀ + C b₁ * X w₁₂) ∣ g`, since `xstar` is `w₁₂` in `U₁`, and `L₂, L₃` are free of `xstar`!)
  -- Even simpler: pick a single point `a'` with `a' xstar = -b₀ / b₁`, `lowerA4 r (a') ≠ 0` (`r ≠ 4`), `lowerB4 4 (a') ≠ 0`, `g(U₁'(a')) ≠ 0`, `g(U₄(a')) ≠ 0`!
  have hU4_g_nd : ¬ Kx ∣ clearedUpperZero P 4 0 (topBSub P) := by
    have hKb_irr : Irreducible (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K) := by
      have h1 := irreducible_linear_graph (K := K) (α := C b₁) (β := C b₀) (v := w3Sub 3)
        (by simp [hb₁]) (by simp) (by simp) (fun q hq _ ↦ isUnit_of_dvd_one (dvd_trans hq ((isUnit_iff_ne_zero.mpr hb₁).map C).dvd))
      simpa [add_comm] using h1
    have hy3_in : w3Sub 3 ∈ (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K).vars := by
      by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
      have h1 : pderiv (w3Sub 3) (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K) = C b₁ := by simp
      rw [h1] at hpd; exact hb₁ (by simpa using congrArg (MvPolynomial.eval 0) hpd)
    rw [hKx_eq_L0]
    refine not_dvd_clearedUpperZero_on_F h hKb_irr hK_dvd_B (by decide : (4 : Fin 5) ≠ 0) hy3_in (by decide)
      (fun r hr0 hr4 ↦ ?_) hBdeg ?_
    · refine ⟨by rw [← hKx_eq_L0]; exact hKx_nd_A r hr4, fun _ ↦ ?_⟩
      exact not_dvd_lower_of_exists_bit_true hr0
        ⟨w3Sub 3, hy3_in, by revert r hr0 hr4; decide⟩
        (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)
    · rw [show upSlot 4 0 = w3Sub 0 by decide, hB0_eq]
      exact mul_ne_zero hg_ne fun h0 ↦ hb₁ (by
        have hpd := congrArg (pderiv (w3Sub 3)) h0
        simp  at hpd
        exact hpd)
  -- Check `¬ Kx ∣ clNo4 g`:
  have hg_deg : ∀ w, g.degreeOf w ≤ 1 := fun w ↦ by
    have hB0_ne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0 := by
      rw [hB0_eq]; exact mul_ne_zero hg_ne fun h0 ↦ hb₁ (by
        have hpd := congrArg (pderiv (w3Sub 3)) h0; simp  at hpd
        exact hpd)
    exact (degreeOf_dvd_le hB0_ne ⟨_, hB0_eq⟩ w).trans ((degreeOf_evalZeroVar_le' _ _ _).trans (hBdeg w))
  have hclNo4_g_nd : ¬ Kx ∣ clNo4 g := by
    intro hdvd_g
    -- Specialize `xstar ↦ -b₀/b₁` in `clNo4 g`: since `L₂, L₃` are free of `xstar` (`xstar.1 2 = xstar.1 3 = true`)
    -- and `xstar` is `w₁₂` in `d₁`, sweeping `Z₂` (via `edgeY5 1 2`) and `Z₃` (via `edgeY5 1 3`) forces
    -- `evalZeroVar_sub (w₁₂ ↦ -b₀/b₁) g = 0`, contradicting `hKw12_nd_g`!
    set g_sub : MvPolynomial NonTop4 K := aeval (fun w ↦ if w = w2Sub 1 2 (by decide) then C (-b₀ / b₁) else X w) g
    have hg_sub_ne : g_sub ≠ 0 := fun h0 ↦ hKw12_nd_g (by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hg_deg (w2Sub 1 2 (by decide)))
      have h2 := congrArg (aeval (fun w : NonTop4 ↦ if w = w2Sub 1 2 (by decide) then C (-b₀ / b₁) else X w)) h1
      have hpd_fix : aeval (fun w : NonTop4 ↦ if w = w2Sub 1 2 (by decide) then C (-b₀ / b₁) else X w)
          (pderiv (w2Sub 1 2 (by decide)) g) = pderiv (w2Sub 1 2 (by decide)) g := by
        have hid : ∀ w ∈ (pderiv (w2Sub 1 2 (by decide)) g).vars,
            (if w = w2Sub 1 2 (by decide) then (C (-b₀ / b₁) : MvPolynomial NonTop4 K) else X w) = X w :=
          fun w hw ↦ ite_eq_right (fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hg_deg (w2Sub 1 2 (by decide))) (by subst he; exact hw))
        calc _ = aeval X (pderiv (w2Sub 1 2 (by decide)) g) := by
                refine aeval_congr_vars (fun w hw ↦ hid w hw)
              _ = _ := by simp
      have hez_fix : aeval (fun w : NonTop4 ↦ if w = w2Sub 1 2 (by decide) then C (-b₀ / b₁) else X w)
          (evalZeroVar (w2Sub 1 2 (by decide)) g) = evalZeroVar (w2Sub 1 2 (by decide)) g := by
        calc _ = aeval X (evalZeroVar (w2Sub 1 2 (by decide)) g) := by
                refine aeval_congr_vars fun w hw ↦
                  ite_eq_right (fun he ↦ notMem_vars_evalZeroVar (w2Sub 1 2 (by decide)) g (by subst he; exact hw))
              _ = _ := by simp
      simp only [map_add, map_mul, aeval_X, ite_true, hpd_fix, hez_fix] at h2
      have h2' : evalZeroVar (w2Sub 1 2 (by decide)) g = -(C (-b₀ / b₁) * pderiv (w2Sub 1 2 (by decide)) g) :=
        eq_neg_of_add_eq_zero_right (h0.symm.trans h2).symm
      refine ⟨C (b₁⁻¹) * pderiv (w2Sub 1 2 (by decide)) g, ?_⟩
      conv_lhs => rw [h1, h2']
      have hC : (C b₀ : MvPolynomial NonTop4 K) = -(C b₁ * C (-b₀ / b₁)) := by rw [← map_mul, ← map_neg]; congr 1; field_simp [hb₁]
      have hC1 : C b₁ * C b₁⁻¹ = (1 : MvPolynomial NonTop4 K) := by rw [← map_mul, mul_inv_cancel₀ hb₁, map_one]
      calc X (w2Sub 1 2 (by decide)) * pderiv (w2Sub 1 2 (by decide)) g +
            -(C (-b₀ / b₁) * pderiv (w2Sub 1 2 (by decide)) g)
          = (C b₁ * C b₁⁻¹) * (X (w2Sub 1 2 (by decide)) * pderiv (w2Sub 1 2 (by decide)) g) -
            (C b₁ * C (-b₀ / b₁)) * (C b₁⁻¹ * pderiv (w2Sub 1 2 (by decide)) g) := by
              rw [hC1, one_mul, sub_eq_add_neg]; congr 1
              have hinv : (C b₁ : MvPolynomial NonTop4 K) * C (-b₀ / b₁) * C b₁⁻¹ = C (-b₀ / b₁) := by
                rw [mul_right_comm, hC1, one_mul]
              rw [← mul_assoc, hinv]
        _ = (C b₀ + C b₁ * X (w2Sub 1 2 (by decide))) * (C b₁⁻¹ * pderiv (w2Sub 1 2 (by decide)) g) := by
              rw [hC]; ring)
    -- Now use `eval_clNo4` on `{xstar ↦ -b₀/b₁}` and sweep `Z₂` (`edgeY5 1 2`), `Z₃` (`edgeY5 1 3`) to get `g_sub = 0`!
    let Hsub : MvPolynomial (InitialVertex 4) K :=
      lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 *
      rename (lowerInitSub 2) (wronskianSub P (w3Sub 1)) *
      rename (lowerInitSub 3) (wronskianSub P (w3Sub 1))
    have hHsub_nd : ¬ Kx ∣ Hsub := fun hd ↦ by
      have hp := hKx_irr.prime
      have hW_nd (r : Fin 5) (hr0 : r ≠ 0) (hr4 : r ≠ 4) : ¬ Kx ∣ rename (lowerInitSub r) (wronskianSub P (w3Sub 1)) := by
        rw [hKx_eq_L0]
        exact not_dvd_lower_of_exists_bit_true hr0
          ⟨w3Sub 3, by
            by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
            have h1 : pderiv (w3Sub 3) (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K) = C b₁ := by simp
            rw [h1] at hpd; exact hb₁ (by simpa using congrArg (MvPolynomial.eval 0) hpd),
            by revert r hr0 hr4; decide⟩
          (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)
      rcases hp.dvd_or_dvd hd with hL1 | hW3
      · rcases hp.dvd_or_dvd hL1 with hL2 | hW2
        · rcases hp.dvd_or_dvd hL2 with hL3 | hA3
          · rcases hp.dvd_or_dvd hL3 with hA0 | hA2
            · exact hKx_nd_A 0 (by decide) hA0
            · exact hKx_nd_A 2 (by decide) hA2
          · exact hKx_nd_A 3 (by decide) hA3
        · exact hW_nd 2 (by decide) (by decide) hW2
      · exact hW_nd 3 (by decide) (by decide) hW3
    let Hsub_at : MvPolynomial (InitialVertex 4) K :=
      aeval (fun w ↦ if w = xstar then C (-b₀ / b₁) else X w) Hsub
    have hev_Hsub_at (a : InitialData 4 K) : eval a Hsub_at = eval (update a xstar (-b₀ / b₁)) Hsub := by
      dsimp only [Hsub_at]
      generalize Hsub = Q_ind
      induction Q_ind using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = xstar
        · subst hw; simp
        · simp [hw]
    have hHsub_at_ne : Hsub_at ≠ 0 := fun h0 ↦ hHsub_nd (by
      have hKx_deg : Kx.degreeOf xstar ≤ 1 := by
        have h1 : Kx = C b₀ + C b₁ * X xstar := rfl
        rw [h1]; exact (degreeOf_add_le _ _ _).trans (max_le (by simp)
          ((degreeOf_mul_le _ _ _).trans (by simp )))
      have hx_Kx : xstar ∈ Kx.vars := by
        by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv xstar Kx = C b₁ := by simp [Kx]
        rw [h1] at hpd; exact hb₁ (by simpa using congrArg (MvPolynomial.eval 0) hpd)
      refine dvd_of_eval_ratSub_eq_zero_nd hKx_irr hKx_deg hx_Kx (Q := 1) (fun hu ↦ hKx_irr.not_isUnit (isUnit_of_dvd_one hu))
        fun a _ _ ↦ ?_
      have hpd : eval a (pderiv xstar Kx) = b₁ := by simp [Kx]
      have hez : eval a (evalZeroVar xstar Kx) = b₀ := by simp [Kx, evalZeroVar]
      rw [hpd, hez, ← hev_Hsub_at, h0, map_zero])
    -- At any `a` with `eval a Hsub_at ≠ 0`, `g(update (uProf P a' 1) y₃ 0) = 0`, where `a' = update a xstar (-b₀/b₁)`.
    have hbase (a : InitialData 4 K) (ha : eval a Hsub_at ≠ 0) :
        eval (update (uProf P (update a xstar (-b₀ / b₁)) 1) (w3Sub 3) 0) g = 0 := by
      rw [hev_Hsub_at] at ha; dsimp only [Hsub] at ha; simp only [map_mul] at ha
      set a' := update a xstar (-b₀ / b₁)
      have hA0 : eval a' (lowerA4 (polyFn P) 0) ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have hA2 : eval a' (lowerA4 (polyFn P) 2) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have hA3 : eval a' (lowerA4 (polyFn P) 3) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have hA_ne (k : Fin 5) (hk1 : k ≠ 1) (hk4 : k ≠ 4) : eval a' (lowerA4 (polyFn P) k) ≠ 0 := by
        fin_cases k
        · exact hA0
        · exact absurd rfl hk1
        · exact hA2
        · exact hA3
        · exact absurd rfl hk4
      have hKx0 : eval a' Kx = 0 := by simp [Kx, a']; field_simp [hb₁]; ring
      obtain ⟨q, hq⟩ := hdvd_g
      have hcl0 : eval a' (clNo4 g) = 0 := by rw [hq, map_mul, hKx0, zero_mul]
      rw [hev_clNo4 hg_deg hy3_g a' hA_ne] at hcl0
      have hprod_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 4, eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hA_ne k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
      exact (mul_eq_zero.mp hcl0).resolve_left hprod_ne
    -- Sweep `edgeY5 1 3` (`Z₃`, slot `w3Sub 2`) and `edgeY5 1 2` (`Z₂`, slot `w3Sub 1`), both ≠ `xstar` and avoiding `d₁`!
    have hmob (p : Polynomial K) (α β γ δ : K) (hdet' : α * δ - β * γ ≠ 0) (q : Polynomial K)
        (hq : q ≠ 0) (hp : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) :
        p = 0 := by
      by_contra hp_ne
      let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
      let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
      have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := fun h0 ↦ hdet' (by
        have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
        have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
        simp at hc0 hc1; rw [hc0, hc1]; ring)
      have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 :=
        ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))),
         fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
      have hinj : Set.InjOn f {t : K | t ∉ bad} := fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
        dsimp only [f] at heq
        have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet')
      have hsub : f '' {t : K | t ∉ bad} ⊆ (p.roots.toFinset : Set K) := by
        rintro z ⟨t, ht, rfl⟩; have hg := hgood t ht
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
      exact (((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj)
        ((Finset.finite_toSet p.roots.toFinset).subset hsub)
    have h1sw (r : Fin 5) (e : InitialVertex 4) (he_bit0 : e.1 0 = true) (he_bit1 : e.1 1 = false)
        (he_eq : e = lowerInitSub r (w3Sub 1)) (he_other : ∀ k : Fin 5, k ≠ 1 → k ≠ r → e.1 k = true)
        (hr1 : r ≠ 1) (hr4 : r ≠ 4)
        (b : InitialData 4 K) (hb : eval b Hsub_at ≠ 0)
        (hbW : eval (update b xstar (-b₀ / b₁)) (rename (lowerInitSub r) (wronskianSub P (w3Sub 1))) ≠ 0)
        (T : MvPolynomial NonTop4 K) (hy3T : w3Sub 3 ∉ T.vars)
        (hT : ∀ t : K, eval (update b e t) Hsub_at ≠ 0 →
          eval (update (uProf P (update (update b e t) xstar (-b₀ / b₁)) 1) (w3Sub 3) 0) T = 0) (z : K) :
        eval (update (update (uProf P (update b xstar (-b₀ / b₁)) 1) (w3Sub 3) 0) (upSlot 1 r) z) T = 0 := by
      set b' := update b xstar (-b₀ / b₁)
      have he_ne_x : e ≠ xstar := fun h1 ↦ by
        have h2 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h1
        rw [he_bit0, show xstar.1 0 = false by decide] at h2; exact (fun h ↦ Bool.noConfusion h) h2
      set α := eval (b' ∘ lowerInitSub r) (pderiv (w3Sub 1) (topASub P))
      set β := eval (b' ∘ lowerInitSub r) (evalZeroVar (w3Sub 1) (topASub P))
      set γ := eval (b' ∘ lowerInitSub r) (pderiv (w3Sub 1) (topBSub P))
      set δ := eval (b' ∘ lowerInitSub r) (evalZeroVar (w3Sub 1) (topBSub P))
      have hdet' : α * δ - β * γ ≠ 0 := by
        have hWeq : eval b' (rename (lowerInitSub r) (wronskianSub P (w3Sub 1))) = α * δ - β * γ := by
          rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
          have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub r)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 1)))
          have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub r)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 1)))
          simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
        rwa [← hWeq]
      let q : Polynomial K := aeval (fun w ↦ if w = e then Polynomial.X else Polynomial.C (b w)) Hsub_at
      have hev_q (t : K) : q.eval t = eval (update b e t) Hsub_at := by
        dsimp only [q]; generalize Hsub_at = Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
          by_cases hw : w = e
          · subst hw; simp
          · simp [hw]
      have hq_ne : q ≠ 0 := fun h0 ↦ hb (by
        have he := congrArg (Polynomial.eval (b e)) h0
        rw [Polynomial.eval_zero, hev_q, update_eq_self] at he; exact he)
      let p : Polynomial K := aeval (fun w ↦ if w = upSlot 1 r then Polynomial.X
        else Polynomial.C (update (uProf P b' 1) (w3Sub 3) 0 w)) T
      have hev_p (zv : K) : p.eval zv = eval (update (update (uProf P b' 1) (w3Sub 3) 0) (upSlot 1 r) zv) T := by
        dsimp only [p]; clear hy3T hT
        induction T using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
          by_cases hw : w = upSlot 1 r
          · subst hw; simp
          · simp [hw]
      have hp0 : p = 0 := hmob p α β γ δ hdet' q hq_ne fun t hqt _ ↦ by
        rw [hev_q] at hqt
        have hb't : update (update b e t) xstar (-b₀ / b₁) = update b' e t := update_comm he_ne_x _ _ b
        have hcomp : update b' e t ∘ lowerInitSub r = update (b' ∘ lowerInitSub r) (w3Sub 1) t := by
          funext w; by_cases hw : w = w3Sub 1
          · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
          · rw [comp_apply, update_of_ne (fun h1 ↦ hw (lowerInitSub_injective r (h1.trans he_eq))), update_of_ne hw, comp_apply]
        have hAt : eval (update b' e t) (lowerA4 (polyFn P) r) = α * t + β := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 1)))
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t) (pderiv (w3Sub 1) (topASub P)) = α :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w3Sub 1)) hw)
          have he0 : eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t) (evalZeroVar (w3Sub 1) (topASub P)) = β :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w3Sub 1) _ hw)
          rw [hpd, he0] at h1; rw [h1]; ring
        have hBt : eval (update b' e t) (lowerB4 (polyFn P) r) = γ * t + δ := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 1)))
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t) (pderiv (w3Sub 1) (topBSub P)) = γ :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1)) hw)
          have he0 : eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t) (evalZeroVar (w3Sub 1) (topBSub P)) = δ :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w3Sub 1) _ hw)
          rw [hpd, he0] at h1; rw [h1]; ring
        have h0 := hT t hqt
        rw [hb't] at h0
        rw [hev_p, ← h0]
        refine eval_congr_vars fun w hw ↦ ?_
        have hw3 : w ≠ w3Sub 3 := fun h1 ↦ hy3T (h1 ▸ hw)
        by_cases hwr : w = upSlot 1 r
        · subst hwr; rw [update_self, update_of_ne hw3, uProf_upSlot P _ hr1]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
        · rw [update_of_ne hwr, update_of_ne hw3, update_of_ne hw3]
          by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4
          · rw [uProf_of_lt P _ 1 w hlt, uProf_of_lt P _ 1 w hlt]
            symm; apply update_of_ne; intro he
            have hb1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) he
            dsimp only at hb1; rw [Fin.insertNth_apply_same, he_bit1] at hb1; exact (fun h ↦ Bool.noConfusion h) hb1
          · obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hlt
            set k := missCoord (Fin.insertNth 1 true w.1)
            have hkr : k ≠ r := fun h1 ↦ hwr (by rw [heq, h1])
            rw [heq, uProf_upSlot P _ hk1, uProf_upSlot P _ hk1]
            unfold lowerZ; simp only [Function.comp_id]; rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA]
            have hbit := he_other k hk1 hkr
            have hev_eq (R' : MvPolynomial NonTop4 K) :
                eval (update b' e t) (rename (lowerInitSub k) R') = eval b' (rename (lowerInitSub k) R') :=
              eval_congr_vars fun w' hw' ↦ update_of_ne (fun hwe ↦ by
                obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub k) R' hw')
                have hb2 := congrArg (fun x : InitialVertex 4 ↦ x.1 k) (hv'.trans hwe)
                rw [lowerInitSub_bit_self k v', hbit] at hb2; exact (fun h ↦ Bool.noConfusion h) hb2) t b'
            rw [hev_eq, hev_eq]
      rw [← hev_p, hp0, Polynomial.eval_zero]
    -- Sweep `r = 3` (`edgeY5 1 3`), then `r = 2` (`edgeY5 1 2`), then restrict `Hsub_at` to `d₁`!
    have h2sw (a : InitialData 4 K) (ha : eval a Hsub_at ≠ 0) (z₁ z₂ : K) :
        eval (update (update (update (uProf P (update a xstar (-b₀ / b₁)) 1) (w3Sub 3) 0)
          (w3Sub 1) z₁) (w3Sub 2) z₂) g = 0 := by
      let Q1 : MvPolynomial NonTop4 K := aeval (fun w ↦ if w = w3Sub 2 then C z₂ else X w) g
      have hev_Q1 (f : NonTop4 → K) : eval f Q1 = eval (update f (w3Sub 2) z₂) g := by
        dsimp only [Q1]
        generalize g = Q_ind
        induction Q_ind using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hw : w = w3Sub 2
          · subst hw; simp
          · simp [hw]
      have hy3_Q1 : w3Sub 3 ∉ Q1.vars := fun hm ↦ hy3_g (by
        have h1 := vars_aeval (f := fun w : NonTop4 ↦ if w = w3Sub 2 then (C z₂ : MvPolynomial NonTop4 K) else X w) (p := g) hm
        rw [Finset.mem_biUnion] at h1; obtain ⟨w, hw, hwm⟩ := h1
        by_cases hw2 : w = w3Sub 2
        · rw [ite_eq_left hw2, vars_C] at hwm; exact absurd hwm (Finset.notMem_empty _)
        · rw [ite_eq_right hw2, vars_X, Finset.mem_singleton] at hwm; exact hwm ▸ hw)
      have hstep3 (b : InitialData 4 K) (hb : eval b Hsub_at ≠ 0) :
          eval (update (uProf P (update b xstar (-b₀ / b₁)) 1) (w3Sub 3) 0) Q1 = 0 := by
        rw [hev_Q1]
        have hb' := hb; rw [hev_Hsub_at] at hb'; dsimp only [Hsub] at hb'; simp only [map_mul] at hb'
        simpa [show upSlot 1 3 = w3Sub 2 by decide] using
          h1sw 3 (edgeY5 1 3 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            b hb (right_ne_zero_of_mul hb') g hy3_g (fun t ht ↦ hbase (update b (edgeY5 1 3 (by decide)) t) ht) z₂
      have ha' := ha; rw [hev_Hsub_at] at ha'; dsimp only [Hsub] at ha'; simp only [map_mul] at ha'
      have hstep2 := h1sw 2 (edgeY5 1 2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a ha (right_ne_zero_of_mul (left_ne_zero_of_mul ha')) Q1 hy3_Q1
        (fun t ht ↦ hstep3 (update a (edgeY5 1 2 (by decide)) t) ht) z₁
      rw [hev_Q1] at hstep2
      simpa [show upSlot 1 2 = w3Sub 1 by decide] using hstep2
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hHsub_at_ne
    let emb (f : NonTop4 → K) : InitialData 4 K := fun x ↦
      if hx : x.1 1 = true then f ⟨Fin.removeNth 1 x.1, removeNth_ne_top4V (1 : Fin 5) x⟩
      else a₀ x
    let H_f : MvPolynomial NonTop4 K :=
      aeval (fun x : InitialVertex 4 ↦
        if hx : x.1 1 = true then X ⟨Fin.removeNth 1 x.1, removeNth_ne_top4V (1 : Fin 5) x⟩
        else C (a₀ x)) Hsub_at
    have hev_Hf (f : NonTop4 → K) : eval f H_f = eval (emb f) Hsub_at := by
      dsimp only [H_f, emb]
      generalize Hsub_at = Q_ind
      induction Q_ind using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ x hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hx : x.1 1 = true <;> simp [hx]
    have hHf_ne : H_f ≠ 0 := fun h0 ↦ ha₀ (by
      let f₀ : NonTop4 → K := fun w ↦ if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4 then a₀ ⟨Fin.insertNth 1 true w.1, hw⟩ else 0
      have he := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Hf] at he
      have hemb : emb f₀ = a₀ := by
        funext x; dsimp only [emb, f₀]; by_cases hx : x.1 1 = true
        · rw [dite_eq_left hx]
          have heq : Fin.insertNth (1 : Fin 5) true (Fin.removeNth (1 : Fin 5) x.1) = x.1 := insertNth_removeNth_of_eq (1 : Fin 5) true x.1 hx
          rw [dite_eq_left (by rw [heq]; exact x.2)]; exact congrArg a₀ (Subtype.ext heq)
        · rw [dite_eq_right hx]
      rwa [hemb] at he)
    have hprod0 : H_f * g_sub = 0 := by
      refine eq_zero_of_eval_eq_zero fun f ↦ ?_
      rw [map_mul]; by_cases hH : eval f H_f = 0
      · rw [hH, zero_mul]
      · rw [hev_Hf] at hH
        have h2 := h2sw (emb f) hH (f (w3Sub 1)) (f (w3Sub 2))
        have hev_gs : eval f g_sub = eval (update (update (update (uProf P (update (emb f) xstar (-b₀ / b₁)) 1) (w3Sub 3) 0)
            (w3Sub 1) (f (w3Sub 1))) (w3Sub 2) (f (w3Sub 2))) g := by
          have h1 : eval f g_sub = eval (update f (w2Sub 1 2 (by decide)) (-b₀ / b₁)) g := by
            dsimp only [g_sub]
            generalize g = Q_ind
            induction Q_ind using MvPolynomial.induction_on with
            | C c => simp
            | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
            | mul_X p₁ w hp₁ =>
              simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hw : w = w2Sub 1 2 (by decide)
              · subst hw; simp
              · simp [hw]
          rw [h1]
          refine eval_congr_vars fun w hw ↦ ?_
          have hw0 : w ≠ w3Sub 0 := fun h0 ↦ hy0_g (h0 ▸ hw)
          have hw3 : w ≠ w3Sub 3 := fun h3 ↦ hy3_g (h3 ▸ hw)
          by_cases hw2 : w = w3Sub 2
          · subst hw2; rw [update_self, update_of_ne (by decide)]
          · rw [update_of_ne hw2]
            by_cases hw1 : w = w3Sub 1
            · subst hw1; rw [update_self, update_of_ne (by decide)]
            · rw [update_of_ne hw1, update_of_ne hw3]
              have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4 := by
                by_contra hge
                obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hge
                generalize missCoord (Fin.insertNth 1 true w.1) = k at heq hk1
                fin_cases k
                · exact hw0 (by rw [heq]; decide)
                · exact absurd rfl hk1
                · exact hw1 (by rw [heq]; decide)
                · exact hw2 (by rw [heq]; decide)
                · exact hw3 (by rw [heq]; decide)
              rw [uProf_of_lt P _ 1 w hlt]
              by_cases hw12 : w = w2Sub 1 2 (by decide)
              · subst hw12; rw [update_self, show (⟨Fin.insertNth 1 true (w2Sub 1 2 (by decide)).1, hlt⟩ : InitialVertex 4) = xstar from Subtype.ext (by decide : (Fin.insertNth (α := fun _ ↦ Bool) (1 : Fin 5) true (w2Sub 1 2 (by decide)).1 : Vertex 5) = xstar.1), update_self]
              · rw [update_of_ne hw12, update_of_ne (fun hxe ↦ hw12 (Subtype.ext (by
                  have h3 := congrArg (fun z : InitialVertex 4 ↦ Fin.removeNth 1 z.1) hxe
                  rw [Fin.removeNth_insertNth] at h3; exact h3.trans (by decide))))]
                dsimp only [emb]; rw [dite_eq_left (v5_insertNth_same 1 true w.1)]
                exact congrArg f (Subtype.ext (v5_removeNth_insertNth 1 true w.1)).symm
        rw [hev_gs, h2, mul_zero]
    exact hg_sub_ne ((mul_eq_zero.mp hprod0).resolve_left hHf_ne)
  -- Now pick `a'` on `Kx = 0` where `lowerA4 r (a') ≠ 0` (`r ≠ 4`), `lowerB4 4 (a') ≠ 0`, `clNo4 g (a') ≠ 0`, `clearedUpperZero P 4 0 B (a') ≠ 0`!
  let Qbad : MvPolynomial (InitialVertex 4) K :=
    lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 1 * lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 *
    lowerB4 (polyFn P) 4 * clNo4 g * clearedUpperZero P 4 0 (topBSub P)
  have hQbad_nd : ¬ Kx ∣ Qbad := fun hd ↦ by
    have hp := hKx_irr.prime
    rcases hp.dvd_or_dvd hd with hL1 | hU4
    · rcases hp.dvd_or_dvd hL1 with hL2 | hcg
      · rcases hp.dvd_or_dvd hL2 with hL3 | hB4
        · rcases hp.dvd_or_dvd hL3 with hL4 | hA3
          · rcases hp.dvd_or_dvd hL4 with hL5 | hA2
            · rcases hp.dvd_or_dvd hL5 with hA0 | hA1
              · exact hKx_nd_A 0 (by decide) hA0
              · exact hKx_nd_A 1 (by decide) hA1
            · exact hKx_nd_A 2 (by decide) hA2
          · exact hKx_nd_A 3 (by decide) hA3
        · exact hKx_nd_B4 hB4
      · exact hclNo4_g_nd hcg
    · exact hU4_g_nd hU4
  have hQbad_at_ne : aeval (fun w ↦ if w = xstar then C (-b₀ / b₁) else X w) Qbad ≠ 0 := fun h0 ↦ hQbad_nd (by
    have hKx_deg : Kx.degreeOf xstar ≤ 1 := by
      have h1 : Kx = C b₀ + C b₁ * X xstar := rfl
      rw [h1]; exact (degreeOf_add_le _ _ _).trans (max_le (by simp)
        ((degreeOf_mul_le _ _ _).trans (by simp )))
    have hx_Kx : xstar ∈ Kx.vars := by
      by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
      have h1 : pderiv xstar Kx = C b₁ := by simp [Kx]
      rw [h1] at hpd; exact hb₁ (by simpa using congrArg (MvPolynomial.eval 0) hpd)
    refine dvd_of_eval_ratSub_eq_zero_nd hKx_irr hKx_deg hx_Kx (Q := 1) (fun hu ↦ hKx_irr.not_isUnit (isUnit_of_dvd_one hu))
      fun a _ _ ↦ ?_
    have hpd : eval a (pderiv xstar Kx) = b₁ := by simp [Kx]
    have hez : eval a (evalZeroVar xstar Kx) = b₀ := by simp [Kx, evalZeroVar]
    rw [hpd, hez]
    have hev : eval a (aeval (fun w ↦ if w = xstar then C (-b₀ / b₁) else X w) Qbad) = eval (update a xstar (-b₀ / b₁)) Qbad := by
      generalize Qbad = Q_ind
      induction Q_ind using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hw : w = xstar
        · subst hw; simp
        · simp [hw]
    rw [← hev, h0, map_zero])
  obtain ⟨a_init, ha_init⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQbad_at_ne
  set a' := update a_init xstar (-b₀ / b₁)
  have ha'_Q : eval a' Qbad ≠ 0 := by
    have hev : eval a_init (aeval (fun w ↦ if w = xstar then C (-b₀ / b₁) else X w) Qbad) = eval a' Qbad := by
      generalize Qbad = Q_ind
      induction Q_ind using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hw : w = xstar
        · subst hw; simp [a']
        · simp [hw, a']
    rwa [← hev]
  dsimp only [Qbad] at ha'_Q; simp only [map_mul] at ha'_Q
  have hA0_ne : eval a' (lowerA4 (polyFn P) 0) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha'_Q)))))
  have hA1_ne : eval a' (lowerA4 (polyFn P) 1) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha'_Q)))))
  have hA2_ne : eval a' (lowerA4 (polyFn P) 2) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha'_Q))))
  have hA3_ne : eval a' (lowerA4 (polyFn P) 3) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha'_Q)))
  have hB4_ne : eval a' (lowerB4 (polyFn P) 4) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha'_Q))
  have hclg_ne : eval a' (clNo4 g) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ha'_Q)
  have hU4B_ne : eval a' (clearedUpperZero P 4 0 (topBSub P)) ≠ 0 := right_ne_zero_of_mul ha'_Q
  have hA_ne4 (k : Fin 5) (hk4 : k ≠ 4) : eval a' (lowerA4 (polyFn P) k) ≠ 0 := by
    fin_cases k
    · exact hA0_ne
    · exact hA1_ne
    · exact hA2_ne
    · exact hA3_ne
    · exact absurd rfl hk4
  have hKx0 : eval a' Kx = 0 := by simp [Kx, a']; field_simp [hb₁]; ring
  have hA4_0 : eval a' (lowerA4 (polyFn P) 4) = 0 := by
    obtain ⟨q, hq⟩ := hK0_dvd_A
    rw [lowerA4_eq_rename_topASub hMA, hq, map_mul, map_mul, ← hKx_eq_L4, hKx0, zero_mul]
  have hB0_0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
    obtain ⟨q, hq⟩ := hK_dvd_B
    rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, ← hKx_eq_L0, hKx0, zero_mul]
  have hZ0_0 : lowerZ P id a' 0 = 0 := by unfold lowerZ; simp only [Function.comp_id]; rw [hB0_0, neg_zero, zero_div]
  -- Evaluate `clFull_cross P 1 4` at `a'`!
  have hcross := congrArg (MvPolynomial.eval a') (clFull_cross h 1 4)
  rw [hclFull_decomp hAdeg, hclFull_decomp hBdeg] at hcross
  simp only [map_mul, map_sub, hA4_0, zero_mul, zero_sub] at hcross
  rw [eval_clFull 4 hAdeg a' (fun k hk4 ↦ hA_ne4 k hk4), eval_clFull 4 hBdeg a' (fun k hk4 ↦ hA_ne4 k hk4),
    hev_clNo4 (fun w ↦ (degreeOf_pderiv_le' _ _ _).trans (hAdeg w)) (notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w3Sub 3))) a' (fun k _ hk4 ↦ hA_ne4 k hk4),
    hev_clNo4 (fun w ↦ (degreeOf_pderiv_le' _ _ _).trans (hBdeg w)) (notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 3))) a' (fun k _ hk4 ↦ hA_ne4 k hk4)] at hcross
  have h1y0 : update (uProf P a' 1) (w3Sub 3) 0 (w3Sub 0) = 0 := by
    rw [update_of_ne (by decide : (w3Sub 0 : NonTop4) ≠ w3Sub 3), ← show upSlot 1 0 = w3Sub 0 by decide, uProf_upSlot P a' (by decide), hZ0_0]
  have h4y0 : uProf P a' 4 (w3Sub 0) = 0 := by rw [← show upSlot 4 0 = w3Sub 0 by decide, uProf_upSlot P a' (by decide), hZ0_0]
  have hpdA_y0 : evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) (topASub P)) = g * C a₁ := by
    rw [evalZeroVar_pderiv' (by decide : (w3Sub 0 : NonTop4) ≠ w3Sub 3) (hAdeg (w3Sub 3)), hA0_eq, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars hy3_g, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    simp
  have hpdB_y0 : evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) (topBSub P)) = g * C b₁ := by
    rw [evalZeroVar_pderiv' (by decide : (w3Sub 0 : NonTop4) ≠ w3Sub 3) (hBdeg (w3Sub 3)), hB0_eq, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars hy3_g, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    simp
  have hev_pdA : eval (update (uProf P a' 1) (w3Sub 3) 0) (pderiv (w3Sub 3) (topASub P)) =
      eval (update (uProf P a' 1) (w3Sub 3) 0) g * a₁ := by
    rw [← eval_evalZeroVar_of_eq_zero h1y0, hpdA_y0]; simp
  have hev_pdB : eval (update (uProf P a' 1) (w3Sub 3) 0) (pderiv (w3Sub 3) (topBSub P)) =
      eval (update (uProf P a' 1) (w3Sub 3) 0) g * b₁ := by
    rw [← eval_evalZeroVar_of_eq_zero h1y0, hpdB_y0]; simp
  have hev_4A : eval (uProf P a' 4) (topASub P) = eval (uProf P a' 4) g * (a₀ + a₁ * uProf P a' 4 (w3Sub 3)) := by
    rw [← eval_evalZeroVar_of_eq_zero h4y0, hA0_eq]; simp
  have hev_4B : eval (uProf P a' 4) (topBSub P) = eval (uProf P a' 4) g * (b₀ + b₁ * uProf P a' 4 (w3Sub 3)) := by
    rw [← eval_evalZeroVar_of_eq_zero h4y0, hB0_eq]; simp
  rw [hev_pdA, hev_pdB, hev_4A, hev_4B] at hcross
  have hg1_ne : eval (update (uProf P a' 1) (w3Sub 3) 0) g ≠ 0 := by
    rw [hev_clNo4 hg_deg hy3_g a' (fun k _ hk4 ↦ hA_ne4 k hk4)] at hclg_ne
    exact right_ne_zero_of_mul hclg_ne
  have hg4_ne : eval (uProf P a' 4) g ≠ 0 := by
    rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 4) hBdeg a' (fun r hr4 _ ↦ hA_ne4 r hr4)] at hU4B_ne
    have h1 := eval_ne_zero_of_update_zero (by rw [show upSlot 4 0 = w3Sub 0 by decide]; exact h4y0) (right_ne_zero_of_mul hU4B_ne)
    rw [hev_4B] at h1; exact left_ne_zero_of_mul h1
  have hprod1_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 4, eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hA_ne4 k (Finset.mem_erase.mp hk).1
  have hprod4_ne : (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ hA_ne4 k (Finset.mem_erase.mp hk).1
  have hzero : eval a' (lowerB4 (polyFn P) 4) *
      (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 4, eval a' (lowerA4 (polyFn P) k)) *
      (∏ k ∈ Finset.univ.erase (4 : Fin 5), eval a' (lowerA4 (polyFn P) k)) *
      eval (update (uProf P a' 1) (w3Sub 3) 0) g * eval (uProf P a' 4) g * (a₁ * b₀ - a₀ * b₁) = 0 := by
    linear_combination -hcross
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hB4_ne hprod1_ne) hprod4_ne) hg1_ne) hg4_ne) hdet hzero

set_option maxHeartbeats 1600000 in
/-- Case 3c helper: kills any linear factor `Kw = C c₀ + C c₁ * X w₁₂ ∣ B` (`c₁ ≠ 0`) when
`(X w₁₃ - X w₂₃) ∣ g` and `y₀, y₃ ∉ g.vars`. Handles both `Kw12 = C b₀ + C b₁ * X w₁₂` (when `b₁ ≠ 0`)
and `X w₁₂` (`c₀ = 0, c₁ = 1`, when `b₁ = 0`). -/
theorem case3c_kill_Kw12_dvd_g [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hNotBoth01 : ¬ (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0 ∧
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0))
    {g : MvPolynomial NonTop4 K} {a₀ a₁ b₀ b₁ : K}
    (hA0_eq : evalZeroVar (w3Sub 0) (topASub P) = g * (C a₀ + C a₁ * X (w3Sub 3)))
    (hB0_eq : evalZeroVar (w3Sub 0) (topBSub P) = g * (C b₀ + C b₁ * X (w3Sub 3)))
    (hdet : a₁ * b₀ - a₀ * b₁ ≠ 0)
    (hy0_g : w3Sub 0 ∉ g.vars) (hy3_g : w3Sub 3 ∉ g.vars)
    (hg_ne : g ≠ 0) (hg_deg : ∀ v, g.degreeOf v ≤ 1)
    (hF_dvd_g : (X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))) ∣ g)
    {c₀ c₁ : K} (hc₁ : c₁ ≠ 0)
    (hKw_dvd_B : (C c₀ + C c₁ * X (w2Sub 1 2 (by decide))) ∣ topBSub P) :
    False := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hAne := topASub_ne_zero' h
  set Kw : MvPolynomial NonTop4 K := C c₀ + C c₁ * X (w2Sub 1 2 (by decide))
  set K23 : MvPolynomial NonTop4 K := C c₀ + C c₁ * X (w2Sub 2 3 (by decide))
  set F : MvPolynomial NonTop4 K := X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))
  have hKw_irr : Irreducible Kw := by
    have h1 := irreducible_linear_graph (K := K) (α := C c₁) (β := C c₀) (v := w2Sub 1 2 (by decide))
      (by simp [hc₁]) (by simp) (by simp)
      (fun q hq _ ↦ isUnit_of_dvd_one (dvd_trans hq ((isUnit_iff_ne_zero.mpr hc₁).map C).dvd))
    simpa [Kw, add_comm] using h1
  have hw12_in : w2Sub 1 2 (by decide) ∈ Kw.vars := by
    by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
    have h1 : pderiv (w2Sub 1 2 (by decide)) Kw = C c₁ := by simp [Kw]
    rw [h1] at hpd; exact hc₁ (by simpa using congrArg (MvPolynomial.eval 0) hpd)
  have hK23_irr : Irreducible K23 := by
    have h1 := irreducible_linear_graph (K := K) (α := C c₁) (β := C c₀) (v := w2Sub 2 3 (by decide))
      (by simp [hc₁]) (by simp) (by simp)
      (fun q hq _ ↦ isUnit_of_dvd_one (dvd_trans hq ((isUnit_iff_ne_zero.mpr hc₁).map C).dvd))
    simpa [K23, add_comm] using h1
  have hw23_in : w2Sub 2 3 (by decide) ∈ K23.vars := by
    by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
    have h1 : pderiv (w2Sub 2 3 (by decide)) K23 = C c₁ := by simp [K23]
    rw [h1] at hpd; exact hc₁ (by simpa using congrArg (MvPolynomial.eval 0) hpd)
  have hK23_not_var (u : NonTop4) (hu : u ≠ w2Sub 2 3 (by decide)) : u ∉ K23.vars := fun hm ↦ by
    rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
    · rw [vars_C] at h1; exact Finset.notMem_empty _ h1
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h2a | h2b
      · rw [vars_C] at h2a; exact Finset.notMem_empty _ h2a
      · rw [vars_X, Finset.mem_singleton] at h2b; exact hu h2b
  have hF_irr : Irreducible F := by
    have h1 := irreducible_linear_graph (K := K) (α := (1 : MvPolynomial NonTop4 K))
      (β := -X (w2Sub 2 3 (by decide))) (v := w2Sub 1 3 (by decide))
      one_ne_zero (by simp) (by intro hm; rw [vars_neg, vars_X, Finset.mem_singleton] at hm; exact absurd hm (by decide))
      (fun q hq _ ↦ isUnit_of_dvd_one hq)
    simpa [F, sub_eq_add_neg] using h1
  have hw13_in_F : w2Sub 1 3 (by decide) ∈ F.vars := by
    by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
    have h1 : pderiv (w2Sub 1 3 (by decide)) F = 1 := by
      simp [F,  pderiv_X_of_ne (by decide : w2Sub 2 3 (by decide) ≠ w2Sub 1 3 (by decide))]
    rw [h1] at hpd; exact one_ne_zero hpd
  have hw23_in_F : w2Sub 2 3 (by decide) ∈ F.vars := by
    by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
    have h1 : pderiv (w2Sub 2 3 (by decide)) F = -1 := by
      simp [F,  pderiv_X_of_ne (by decide : w2Sub 1 3 (by decide) ≠ w2Sub 2 3 (by decide))]
    rw [h1] at hpd; exact neg_ne_zero.mpr one_ne_zero hpd
  have hKw_eq01 : rename (lowerInitSub 0) Kw = rename (lowerInitSub 1) Kw := by
    simp [Kw, show lowerInitSub 0 (w2Sub 1 2 (by decide)) = lowerInitSub 1 (w2Sub 1 2 (by decide)) by decide]
  have hA_nd (r : Fin 5) : ¬ rename (lowerInitSub 0) Kw ∣ lowerA4 (polyFn P) r := by
    rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
    · exact not_dvd_lowerA4_self h hKw_irr hKw_dvd_B 0
    · rw [hKw_eq01]; exact not_dvd_lowerA4_self h hKw_irr hKw_dvd_B 1
    · rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 1 2 (by decide), hw12_in, by decide⟩ hAne
    · rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 1 2 (by decide), hw12_in, by decide⟩ hAne
    · -- `lowerInitSub 0 w₁₂ = (0,0,1,1,0) = lowerInitSub 4 w₂₃` ⇒ `K23 ∣ A` ⇒ `K23 ∣ g`, contradicting `F ∣ g` and `deg_{w₂₃} g ≤ 1`!
      intro hd
      have heq : rename (lowerInitSub 0) Kw = rename (lowerInitSub 4) K23 := by
        simp [Kw, K23, show lowerInitSub 0 (w2Sub 1 2 (by decide)) = lowerInitSub 4 (w2Sub 2 3 (by decide)) by decide]
      rw [heq, lowerA4_eq_rename_topASub hMA] at hd
      obtain ⟨q, hq⟩ := hd
      let inv4 := Function.invFun (lowerInitSub 4)
      have hinv : inv4 ∘ lowerInitSub 4 = id := funext (Function.leftInverse_invFun (lowerInitSub_injective 4))
      have h1 := congrArg (rename inv4) hq
      rw [map_mul, rename_rename, rename_rename, hinv, rename_id, AlgHom.id_apply, AlgHom.id_apply] at h1
      have hK23_A0 : K23 ∣ g * (C a₀ + C a₁ * X (w3Sub 3)) := by
        rw [← hA0_eq]; refine ⟨evalZeroVar (w3Sub 0) (rename inv4 q), ?_⟩
        rw [h1, map_mul, evalZeroVar_eq_self_of_notMem_vars (hK23_not_var _ (by decide))]
      rcases hK23_irr.prime.dvd_or_dvd hK23_A0 with hK_g | hK_a
      · obtain ⟨qF, hqF⟩ := hF_dvd_g
        rw [hqF] at hK_g
        rcases hK23_irr.prime.dvd_or_dvd hK_g with hK_F | hK_qF
        · have hass : Associated K23 F := hK23_irr.associated_of_dvd hF_irr hK_F
          exact notMem_vars_of_dvd hK23_irr.ne_zero hass.symm.dvd (hK23_not_var _ (by decide)) hw13_in_F
        · obtain ⟨r', hr'⟩ := hK_qF
          have hmul : F * K23 ∣ g := ⟨r', by rw [hqF, hr']; ring⟩
          have hdeg_le := degreeOf_dvd_le hg_ne hmul (w2Sub 2 3 (by decide))
          rw [degreeOf_mul_eq_add_of_domain hF_irr.ne_zero hK23_irr.ne_zero] at hdeg_le
          have h1' : 1 ≤ F.degreeOf (w2Sub 2 3 (by decide)) :=
            Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hw23_in_F)
          have h2' : 1 ≤ K23.degreeOf (w2Sub 2 3 (by decide)) :=
            Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hw23_in)
          have h3' := hg_deg (w2Sub 2 3 (by decide)); omega
      · have ha_ne : C a₀ + C a₁ * X (w3Sub 3) ≠ 0 := fun h0 ↦ hdet (by
          have h00 : a₀ = 0 := by simpa using congrArg (MvPolynomial.eval 0) h0
          have h01 : a₁ = 0 := by
            have hpd := congrArg (pderiv (w3Sub 3)) h0
            simp  at hpd; exact hpd
          rw [h00, h01]; ring)
        have hw23_not_a : w2Sub 2 3 (by decide) ∉ (C a₀ + C a₁ * X (w3Sub 3) : MvPolynomial NonTop4 K).vars := fun hm ↦ by
          rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1' | h2'
          · rw [vars_C] at h1'; exact Finset.notMem_empty _ h1'
          · rcases Finset.mem_union.mp (vars_mul _ _ h2') with h2a | h2b
            · rw [vars_C] at h2a; exact Finset.notMem_empty _ h2a
            · rw [vars_X, Finset.mem_singleton] at h2b; exact absurd h2b (by decide)
        exact notMem_vars_of_dvd ha_ne hK_a hw23_not_a hw23_in
  have hW_nd23 (r : Fin 5) (hr : r = 2 ∨ r = 3) (s : NonTop4) :
      ¬ rename (lowerInitSub 0) Kw ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    rcases hr with rfl | rfl
    · exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 1 2 (by decide), hw12_in, by decide⟩
        (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)
    · exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 1 2 (by decide), hw12_in, by decide⟩
        (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)
  have hU4_nd : ¬ rename (lowerInitSub 0) Kw ∣ clearedUpperZero P 4 0 (topASub P) ∨
                ¬ rename (lowerInitSub 0) Kw ∣ clearedUpperZero P 4 0 (topBSub P) := by
    have hAB01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) ≠ 0 ∨
                 evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) ≠ 0 := by
      by_contra hboth; push Not at hboth; exact hNotBoth01 hboth
    have hS_spec (r : Fin 5) (hr0 : r ≠ 0) (hr4 : r ≠ 4) :
        if r ∈ ({1} : Finset (Fin 5)) then rename (lowerInitSub 0) Kw ∣ lowerB4 (polyFn P) r
        else ∀ s : NonTop4, ¬ rename (lowerInitSub 0) Kw ∣ rename (lowerInitSub r) (wronskianSub P s) := by
      rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hr0
      · rw [ite_eq_left (by decide), hKw_eq01, lowerB4_eq_rename_topBSub hMA]
        obtain ⟨q, hq⟩ := hKw_dvd_B; exact ⟨rename (lowerInitSub 1) q, by rw [hq, map_mul]⟩
      · rw [ite_eq_right (by decide)]; exact hW_nd23 2 (Or.inl rfl)
      · rw [ite_eq_right (by decide)]; exact hW_nd23 3 (Or.inr rfl)
      · exact absurd rfl hr4
    have hspec_eq (R : MvPolynomial NonTop4 K) :
        aeval (fun w : NonTop4 ↦
          if w = upSlot 4 0 ∨ ∃ r ∈ ({1} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 4 ∧ w = upSlot 4 r
          then (0 : MvPolynomial NonTop4 K) else X w) R = evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R) := by
      generalize R = Q_ind
      induction Q_ind using MvPolynomial.induction_on with
      | C c => simp [evalZeroVar]
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, hp₁]
        by_cases hw0 : w = w3Sub 0
        · subst hw0; simp [show upSlot 4 0 = w3Sub 0 by decide, evalZeroVar, show w3Sub 0 ≠ w3Sub 1 by decide]
        · by_cases hw1 : w = w3Sub 1
          · subst hw1; simp [show upSlot 4 1 = w3Sub 1 by decide, evalZeroVar]
          · have hnc : ¬ (w = upSlot 4 0 ∨ ∃ r ∈ ({1} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 4 ∧ w = upSlot 4 r) := by
              simp [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 1 = w3Sub 1 by decide, hw0, hw1]
            rw [ite_eq_right hnc]; simp [evalZeroVar, hw0, hw1]
    rcases hAB01 with hA01 | hB01
    · exact Or.inl (not_dvd_clearedUpperZero_on_F_general h hKw_irr hKw_dvd_B (by decide) hw12_in (by decide) {1}
        (fun r _ _ ↦ hA_nd r) hS_spec hAdeg (by rw [hspec_eq]; exact hA01))
    · exact Or.inr (not_dvd_clearedUpperZero_on_F_general h hKw_irr hKw_dvd_B (by decide) hw12_in (by decide) {1}
        (fun r _ _ ↦ hA_nd r) hS_spec hBdeg (by rw [hspec_eq]; exact hB01))
  -- Prove `hU1_nd`: if `Kw(L₀)` divides BOTH `clearedUpperZero P 1 0 A` and `B`, then `Kw(L₀) ∣ clearedUpperZero P 1 0 g`;
  -- since `xstar = lowerInitSub 0 w₁₂ = (0,0,1,1,0)` has bit `1 = false` and `y₀, y₃ ∉ g.vars`, sweeping `Z₂, Z₃` forces `g = 0`!
  have hU1_nd : ¬ rename (lowerInitSub 0) Kw ∣ clearedUpperZero P 1 0 (topASub P) ∨
                ¬ rename (lowerInitSub 0) Kw ∣ clearedUpperZero P 1 0 (topBSub P) := by
    by_contra hboth; push Not at hboth
    have hKw0_irr := irreducible_rename_of_injective (lowerInitSub_injective 0) hKw_irr
    set xstar := lowerInitSub 0 (w2Sub 1 2 (by decide))
    have hx_in : xstar ∈ (rename (lowerInitSub 0) Kw).vars :=
      (mem_vars_rename_of_injective (lowerInitSub_injective 0) Kw (w2Sub 1 2 (by decide))).mpr hw12_in
    have hdeg_Kw0 : (rename (lowerInitSub 0) Kw).degreeOf xstar ≤ 1 :=
      (degreeOf_rename_of_injective (p := Kw) (lowerInitSub_injective 0) (w2Sub 1 2 (by decide))).le.trans
        ((degreeOf_dvd_le hBne hKw_dvd_B (w2Sub 1 2 (by decide))).trans (hBdeg (w2Sub 1 2 (by decide))))
    have hcl_g : rename (lowerInitSub 0) Kw ∣ clearedUpperZero P 1 0 g := by
      let Q : MvPolynomial (InitialVertex 4) K := ∏ r : Fin 5, lowerA4 (polyFn P) r
      have hQ_nd : ¬ rename (lowerInitSub 0) Kw ∣ Q := fun hd ↦ by
        obtain ⟨r, _, hr⟩ := (hKw0_irr.prime.dvd_finsetProd_iff _).mp hd; exact hA_nd r hr
      refine dvd_of_eval_ratSub_eq_zero_nd hKw0_irr hdeg_Kw0 hx_in hQ_nd fun a ha1 haQ ↦ ?_
      set a' := update a xstar (-eval a (evalZeroVar xstar (rename (lowerInitSub 0) Kw)) /
        eval a (pderiv xstar (rename (lowerInitSub 0) Kw)))
      have hKw0_0 : eval a' (rename (lowerInitSub 0) Kw) = 0 := eval_ratSub_self hdeg_Kw0 a ha1
      dsimp only [Q] at haQ; simp only [map_prod] at haQ
      have hAall (r : Fin 5) : eval a' (lowerA4 (polyFn P) r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp haQ r (Finset.mem_univ r)
      have hZ0_0 : lowerZ P id a' 0 = 0 := by
        obtain ⟨q, hq⟩ := hKw_dvd_B
        have hB0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hKw0_0, zero_mul]
        unfold lowerZ; simp only [Function.comp_id]; rw [hB0, neg_zero, zero_div]
      have hu1_y0 : uProf P a' 1 (w3Sub 0) = 0 := by rw [← show upSlot 1 0 = w3Sub 0 by decide, uProf_upSlot P a' (by decide), hZ0_0]
      obtain ⟨qA, hqA⟩ := hboth.1
      obtain ⟨qB, hqB⟩ := hboth.2
      have hu1_upd : update (uProf P a' 1) (upSlot 1 0) 0 = uProf P a' 1 := by
        funext w; by_cases hw : w = upSlot 1 0
        · subst hw; rw [update_self, show upSlot 1 0 = w3Sub 0 by decide, hu1_y0]
        · rw [update_of_ne hw]
      have hA1_0 : eval (uProf P a' 1) (topASub P) = 0 := by
        have h1 : eval a' (clearedUpperZero P 1 0 (topASub P)) = 0 := by rw [hqA, map_mul, hKw0_0, zero_mul]
        rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hAdeg a' (fun r _ _ ↦ hAall r), hu1_upd] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAall k)
      have hB1_0 : eval (uProf P a' 1) (topBSub P) = 0 := by
        have h1 : eval a' (clearedUpperZero P 1 0 (topBSub P)) = 0 := by rw [hqB, map_mul, hKw0_0, zero_mul]
        rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hBdeg a' (fun r _ _ ↦ hAall r), hu1_upd] at h1
        exact (mul_eq_zero.mp h1).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAall k)
      rw [← eval_evalZeroVar_of_eq_zero hu1_y0, hA0_eq] at hA1_0
      rw [← eval_evalZeroVar_of_eq_zero hu1_y0, hB0_eq] at hB1_0
      simp only [map_mul, map_add, eval_C, eval_X] at hA1_0 hB1_0
      have hg0 : eval (uProf P a' 1) g = 0 := by
        by_contra hgn
        have ha0' := (mul_eq_zero.mp hA1_0).resolve_left hgn
        have hb0' := (mul_eq_zero.mp hB1_0).resolve_left hgn
        exact hdet (by linear_combination -b₁ * ha0' + a₁ * hb0')
      rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hg_deg a' (fun r _ _ ↦ hAall r), hu1_upd, hg0, mul_zero]
    let Hsub : MvPolynomial (InitialVertex 4) K :=
      lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 *
      rename (lowerInitSub 2) (wronskianSub P (w3Sub 1)) *
      rename (lowerInitSub 3) (wronskianSub P (w3Sub 1))
    have hHsub_nd : ¬ rename (lowerInitSub 0) Kw ∣ Hsub := fun hd ↦ by
      have hp := hKw0_irr.prime
      rcases hp.dvd_or_dvd hd with hL1 | hW3
      · rcases hp.dvd_or_dvd hL1 with hL2 | hW2
        · rcases hp.dvd_or_dvd hL2 with hL3 | hA4
          · rcases hp.dvd_or_dvd hL3 with hA2 | hA3
            · exact hA_nd 2 hA2
            · exact hA_nd 3 hA3
          · exact hA_nd 4 hA4
        · exact hW_nd23 2 (Or.inl rfl) (w3Sub 1) hW2
      · exact hW_nd23 3 (Or.inr rfl) (w3Sub 1) hW3
    let Hsub_at : MvPolynomial (InitialVertex 4) K :=
      aeval (fun w ↦ if w = xstar then C (-c₀ / c₁) else X w) Hsub
    have hev_Hsub_at (a : InitialData 4 K) : eval a Hsub_at = eval (update a xstar (-c₀ / c₁)) Hsub := by
      dsimp only [Hsub_at]
      generalize Hsub = Q_ind
      induction Q_ind using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hw : w = xstar
        · subst hw; simp
        · simp [hw]
    have hHsub_at_ne : Hsub_at ≠ 0 := fun h0 ↦ hHsub_nd (by
      refine dvd_of_eval_ratSub_eq_zero_nd hKw0_irr hdeg_Kw0 hx_in (Q := 1)
        (fun hu ↦ hKw0_irr.not_isUnit (isUnit_of_dvd_one hu)) fun a _ _ ↦ ?_
      have hKw_eq : rename (lowerInitSub 0) Kw = C c₀ + C c₁ * X xstar := by simp [Kw, xstar]
      have hpd : eval a (pderiv xstar (rename (lowerInitSub 0) Kw)) = c₁ := by rw [hKw_eq]; simp
      have hez : eval a (evalZeroVar xstar (rename (lowerInitSub 0) Kw)) = c₀ := by rw [hKw_eq]; simp [evalZeroVar]
      rw [hpd, hez, ← hev_Hsub_at, h0, map_zero])
    have hbase (a : InitialData 4 K) (ha : eval a Hsub_at ≠ 0) :
        eval (uProf P (update a xstar (-c₀ / c₁)) 1) g = 0 := by
      rw [hev_Hsub_at] at ha
      set a' := update a xstar (-c₀ / c₁)
      dsimp only [Hsub] at ha; simp only [map_mul] at ha
      have hA2 : eval a' (lowerA4 (polyFn P) 2) ≠ 0 :=
        left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have hA3 : eval a' (lowerA4 (polyFn P) 3) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      have hA4 : eval a' (lowerA4 (polyFn P) 4) ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      have hA_ne (r : Fin 5) (hr0 : r ≠ 0) (hr1 : r ≠ 1) : eval a' (lowerA4 (polyFn P) r) ≠ 0 := by
        fin_cases r
        · exact absurd rfl hr0
        · exact absurd rfl hr1
        · exact hA2
        · exact hA3
        · exact hA4
      have hKw0_0 : eval a' (rename (lowerInitSub 0) Kw) = 0 := by
        rw [show rename (lowerInitSub 0) Kw = C c₀ + C c₁ * X xstar by simp [Kw, xstar]]
        simp [a']; field_simp [hc₁]; ring
      obtain ⟨q, hq⟩ := hcl_g
      have hcl0 : eval a' (clearedUpperZero P 1 0 g) = 0 := by rw [hq, map_mul, hKw0_0, zero_mul]
      rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hg_deg a' (fun k hk1 hk0 ↦ hA_ne k hk0 hk1)] at hcl0
      have hprod_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0, eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦
          hA_ne k (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have h0 := (mul_eq_zero.mp hcl0).resolve_left hprod_ne
      rw [← h0]; exact eval_congr_vars fun w hw ↦
        (update_of_ne (fun he ↦ by rw [show upSlot 1 0 = w3Sub 0 by decide] at he; exact hy0_g (he ▸ hw)) _ _).symm
    have hmob (p : Polynomial K) (α β γ δ : K) (hdet' : α * δ - β * γ ≠ 0) (q : Polynomial K)
        (hq : q ≠ 0) (hp : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) : p = 0 := by
      by_contra hp_ne
      let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
      let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
      have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := fun h0 ↦ hdet' (by
        have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
        have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
        simp at hc0 hc1; rw [hc0, hc1]; ring)
      have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 :=
        ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))),
         fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
      have hinj : Set.InjOn f {t : K | t ∉ bad} := fun t₁ ht₁ t₂ ht₂ heq ↦ by
        have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
        dsimp only [f] at heq
        have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
        exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet')
      have hsub : f '' {t : K | t ∉ bad} ⊆ (p.roots.toFinset : Set K) := by
        rintro z ⟨t, ht, rfl⟩; have hg := hgood t ht
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
      exact (((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj)
        ((Finset.finite_toSet p.roots.toFinset).subset hsub)
    have h1sw (r : Fin 5) (e : InitialVertex 4) (he_bit0 : e.1 0 = true) (he_bit1 : e.1 1 = false)
        (he_eq : e = lowerInitSub r (w3Sub 1)) (he_other : ∀ k : Fin 5, k ≠ 1 → k ≠ r → e.1 k = true)
        (hr1 : r ≠ 1) (b : InitialData 4 K) (hb : eval b Hsub_at ≠ 0)
        (hbW : eval (update b xstar (-c₀ / c₁)) (rename (lowerInitSub r) (wronskianSub P (w3Sub 1))) ≠ 0)
        (T : MvPolynomial NonTop4 K) (hy0T : w3Sub 0 ∉ T.vars) (hy3T : w3Sub 3 ∉ T.vars)
        (hT : ∀ t : K, eval (update b e t) Hsub_at ≠ 0 → eval (uProf P (update (update b e t) xstar (-c₀ / c₁)) 1) T = 0)
        (z : K) : eval (update (uProf P (update b xstar (-c₀ / c₁)) 1) (upSlot 1 r) z) T = 0 := by
      set b' := update b xstar (-c₀ / c₁)
      have he_ne_x : e ≠ xstar := fun h1 ↦ by
        have h2 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h1
        rw [he_bit0, show xstar.1 0 = false by dsimp only [xstar]; decide] at h2; exact (fun h ↦ Bool.noConfusion h) h2
      set α := eval (b' ∘ lowerInitSub r) (pderiv (w3Sub 1) (topASub P))
      set β := eval (b' ∘ lowerInitSub r) (evalZeroVar (w3Sub 1) (topASub P))
      set γ := eval (b' ∘ lowerInitSub r) (pderiv (w3Sub 1) (topBSub P))
      set δ := eval (b' ∘ lowerInitSub r) (evalZeroVar (w3Sub 1) (topBSub P))
      have hdet' : α * δ - β * γ ≠ 0 := by
        have hWeq : eval b' (rename (lowerInitSub r) (wronskianSub P (w3Sub 1))) = α * δ - β * γ := by
          rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
          have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub r)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 1)))
          have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub r)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 1)))
          simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
        rwa [← hWeq]
      let q : Polynomial K := aeval (fun w ↦ if w = e then Polynomial.X else Polynomial.C (b w)) Hsub_at
      have hev_q (t : K) : q.eval t = eval (update b e t) Hsub_at := by
        dsimp only [q]; generalize Hsub_at = Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]; by_cases hw : w = e
          · subst hw; simp
          · simp [hw]
      have hq_ne : q ≠ 0 := fun h0 ↦ hb (by
        have he := congrArg (Polynomial.eval (b e)) h0
        rw [Polynomial.eval_zero, hev_q, update_eq_self] at he; exact he)
      let p : Polynomial K := aeval (fun w ↦ if w = upSlot 1 r then Polynomial.X else Polynomial.C (uProf P b' 1 w)) T
      have hev_p (zv : K) : p.eval zv = eval (update (uProf P b' 1) (upSlot 1 r) zv) T := by
        dsimp only [p]; clear hy0T hy3T hT
        induction T using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]; by_cases hw : w = upSlot 1 r
          · subst hw; simp
          · simp [hw]
      have hp0 : p = 0 := hmob p α β γ δ hdet' q hq_ne fun t hqt _ ↦ by
        rw [hev_q] at hqt
        have hb't : update (update b e t) xstar (-c₀ / c₁) = update b' e t := update_comm he_ne_x _ _ b
        have hcomp : update b' e t ∘ lowerInitSub r = update (b' ∘ lowerInitSub r) (w3Sub 1) t := by
          funext w; by_cases hw : w = w3Sub 1
          · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
          · rw [comp_apply, update_of_ne (fun h1 ↦ hw (lowerInitSub_injective r (h1.trans he_eq))), update_of_ne hw, comp_apply]
        have hAt : eval (update b' e t) (lowerA4 (polyFn P) r) = α * t + β := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 1)))
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t) (pderiv (w3Sub 1) (topASub P)) = α :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w3Sub 1)) hw)
          have he0 : eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t) (evalZeroVar (w3Sub 1) (topASub P)) = β :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w3Sub 1) _ hw)
          rw [hpd, he0] at h1; rw [h1]; ring
        have hBt : eval (update b' e t) (lowerB4 (polyFn P) r) = γ * t + δ := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 1)))
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t) (pderiv (w3Sub 1) (topBSub P)) = γ :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1)) hw)
          have he0 : eval (update (b' ∘ lowerInitSub r) (w3Sub 1) t) (evalZeroVar (w3Sub 1) (topBSub P)) = δ :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w3Sub 1) _ hw)
          rw [hpd, he0] at h1; rw [h1]; ring
        have h0 := hT t hqt
        rw [hb't] at h0; rw [hev_p, ← h0]
        refine eval_congr_vars fun w hw ↦ ?_
        by_cases hwr : w = upSlot 1 r
        · subst hwr; rw [update_self, uProf_upSlot P _ hr1]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
        · rw [update_of_ne hwr]
          by_cases hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4
          · rw [uProf_of_lt P _ 1 w hlt, uProf_of_lt P _ 1 w hlt]
            symm; apply update_of_ne; intro he
            have hb1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) he
            dsimp only at hb1; rw [Fin.insertNth_apply_same, he_bit1] at hb1; exact (fun h ↦ Bool.noConfusion h) hb1
          · obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hlt
            set k := missCoord (Fin.insertNth 1 true w.1)
            have hkr : k ≠ r := fun h1 ↦ hwr (by rw [heq, h1])
            rw [heq, uProf_upSlot P _ hk1, uProf_upSlot P _ hk1]
            unfold lowerZ; simp only [Function.comp_id]; rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA]
            have hbit := he_other k hk1 hkr
            have hev_eq (R' : MvPolynomial NonTop4 K) :
                eval (update b' e t) (rename (lowerInitSub k) R') = eval b' (rename (lowerInitSub k) R') :=
              eval_congr_vars fun w' hw' ↦ update_of_ne (fun hwe ↦ by
                obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub k) R' hw')
                have hb2 := congrArg (fun x : InitialVertex 4 ↦ x.1 k) (hv'.trans hwe)
                rw [lowerInitSub_bit_self k v', hbit] at hb2; exact (fun h ↦ Bool.noConfusion h) hb2) t b'
            rw [hev_eq, hev_eq]
      rw [← hev_p, hp0, Polynomial.eval_zero]
    have h2sw (a : InitialData 4 K) (ha : eval a Hsub_at ≠ 0) (z₁ z₂ : K) :
        eval (update (update (uProf P (update a xstar (-c₀ / c₁)) 1) (w3Sub 1) z₁) (w3Sub 2) z₂) g = 0 := by
      let Q1 : MvPolynomial NonTop4 K := aeval (fun w ↦ if w = w3Sub 2 then C z₂ else X w) g
      have hev_Q1 (f : NonTop4 → K) : eval f Q1 = eval (update f (w3Sub 2) z₂) g := by
        dsimp only [Q1]
        generalize g = Q_ind
        induction Q_ind using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hw : w = w3Sub 2
          · subst hw; simp
          · simp [hw]
      have hvars_Q1 (u : NonTop4) (hu : u ∉ g.vars) : u ∉ Q1.vars := fun hm ↦ hu (by
        have h1 := vars_aeval (f := fun w : NonTop4 ↦ if w = w3Sub 2 then (C z₂ : MvPolynomial NonTop4 K) else X w) (p := g) hm
        rw [Finset.mem_biUnion] at h1; obtain ⟨w, hw, hwm⟩ := h1
        by_cases hw2 : w = w3Sub 2
        · rw [ite_eq_left hw2, vars_C] at hwm; exact absurd hwm (Finset.notMem_empty _)
        · rw [ite_eq_right hw2, vars_X, Finset.mem_singleton] at hwm; exact hwm ▸ hw)
      have hstep3 (b : InitialData 4 K) (hb : eval b Hsub_at ≠ 0) :
          eval (uProf P (update b xstar (-c₀ / c₁)) 1) Q1 = 0 := by
        rw [hev_Q1]; have hb' := hb; rw [hev_Hsub_at] at hb'; dsimp only [Hsub] at hb'; simp only [map_mul] at hb'
        simpa [show upSlot 1 3 = w3Sub 2 by decide] using
          h1sw 3 (edgeY5 1 3 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            b hb (right_ne_zero_of_mul hb') g hy0_g hy3_g (fun t ht ↦ hbase (update b (edgeY5 1 3 (by decide)) t) ht) z₂
      have ha' := ha; rw [hev_Hsub_at] at ha'; dsimp only [Hsub] at ha'; simp only [map_mul] at ha'
      have hstep2 := h1sw 2 (edgeY5 1 2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
        a ha (right_ne_zero_of_mul (left_ne_zero_of_mul ha')) Q1 (hvars_Q1 _ hy0_g) (hvars_Q1 _ hy3_g)
        (fun t ht ↦ hstep3 (update a (edgeY5 1 2 (by decide)) t) ht) z₁
      rw [hev_Q1] at hstep2; simpa [show upSlot 1 2 = w3Sub 1 by decide] using hstep2
    obtain ⟨a_init, ha_init⟩ := CubeType.exists_eval_ne_zero_iff.mpr hHsub_at_ne
    let emb (f : NonTop4 → K) : InitialData 4 K := fun x ↦
      if hx : x.1 1 = true then f ⟨Fin.removeNth 1 x.1, removeNth_ne_top4V (1 : Fin 5) x⟩
      else a_init x
    let H_f : MvPolynomial NonTop4 K :=
      aeval (fun x : InitialVertex 4 ↦
        if hx : x.1 1 = true then X ⟨Fin.removeNth 1 x.1, removeNth_ne_top4V (1 : Fin 5) x⟩
        else C (a_init x)) Hsub_at
    have hev_Hf (f : NonTop4 → K) : eval f H_f = eval (emb f) Hsub_at := by
      dsimp only [H_f, emb]
      generalize Hsub_at = Q_ind
      induction Q_ind using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ x hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hx : x.1 1 = true <;> simp [hx]
    have hHf_ne : H_f ≠ 0 := fun h0 ↦ ha_init (by
      let f₀ : NonTop4 → K := fun w ↦ if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4 then a_init ⟨Fin.insertNth 1 true w.1, hw⟩ else 0
      have he := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Hf] at he
      have hemb : emb f₀ = a_init := by
        funext x; dsimp only [emb, f₀]; by_cases hx : x.1 1 = true
        · rw [dite_eq_left hx]
          have heq : Fin.insertNth (1 : Fin 5) true (Fin.removeNth (1 : Fin 5) x.1) = x.1 := insertNth_removeNth_of_eq (1 : Fin 5) true x.1 hx
          rw [dite_eq_left (by rw [heq]; exact x.2)]; exact congrArg a_init (Subtype.ext heq)
        · rw [dite_eq_right hx]
      rwa [hemb] at he)
    have hprod0 : H_f * g = 0 := by
      refine eq_zero_of_eval_eq_zero fun f ↦ ?_
      rw [map_mul]; by_cases hH : eval f H_f = 0
      · rw [hH, zero_mul]
      · rw [hev_Hf] at hH
        have h2 := h2sw (emb f) hH (f (w3Sub 1)) (f (w3Sub 2))
        have hev_g : eval f g = eval (update (update (uProf P (update (emb f) xstar (-c₀ / c₁)) 1)
            (w3Sub 1) (f (w3Sub 1))) (w3Sub 2) (f (w3Sub 2))) g := by
          refine eval_congr_vars fun w hw ↦ ?_
          have hw0 : w ≠ w3Sub 0 := fun h0 ↦ hy0_g (h0 ▸ hw)
          have hw3 : w ≠ w3Sub 3 := fun h3 ↦ hy3_g (h3 ▸ hw)
          by_cases hw2 : w = w3Sub 2
          · subst hw2; rw [update_self]
          · rw [update_of_ne hw2]
            by_cases hw1 : w = w3Sub 1
            · subst hw1; rw [update_self]
            · rw [update_of_ne hw1]
              have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4 := by
                by_contra hge
                obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hge
                generalize missCoord (Fin.insertNth (1 : Fin 5) true w.1) = k at heq hk1
                rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
                · exact hw0 (by rw [heq]; decide)
                · exact absurd rfl hk1
                · exact hw1 (by rw [heq]; decide)
                · exact hw2 (by rw [heq]; decide)
                · exact hw3 (by rw [heq]; decide)
              rw [uProf_of_lt P _ 1 w hlt]
              have hne_x : (⟨Fin.insertNth 1 true w.1, hlt⟩ : InitialVertex 4) ≠ xstar := fun hxe ↦ by
                have hb := congrArg (fun z : InitialVertex 4 ↦ z.1 1) hxe
                have hx1 : xstar.1 1 = false := by dsimp only [xstar]; decide
                dsimp only at hb; rw [Fin.insertNth_apply_same, hx1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
              rw [update_of_ne hne_x]
              dsimp only [emb]; rw [dite_eq_left (v5_insertNth_same 1 true w.1)]
              exact (congrArg f (Subtype.ext (v5_removeNth_insertNth 1 true w.1))).symm
        rw [hev_g, h2, mul_zero]
    exact hg_ne ((mul_eq_zero.mp hprod0).resolve_left hHf_ne)
  exact case3c_kill_y3_of_U_pair h hA0_eq hB0_eq hdet hKw_irr hKw_dvd_B hw12_in (Or.inl rfl)
    hA_nd hU1_nd hU4_nd (Or.inr (hW_nd23 3 (Or.inr rfl) (w3Sub 1)))


end LeafBetaH2ClassAconstBranchIDeadInternal

end BranchIDead

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
