module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart4

/-!
# Branch `(I-dead)`, Part 5: Degenerate two-slot elimination and full-signature classification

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
/-- **Subcase 4a (`y₁ ∣ B` with `A|_{y₀=y₁=0} = 0`):** unconditionally forces `IsBranchII' P`! -/
private theorem branchII'_of_y1_dvd_B_and_A01_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (_hAs1 : rename s1Collapse4 (topASub P) ≠ 0) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hA01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0)
    (hBy1 : evalZeroVar (w3Sub 1) (topBSub P) = 0) :
    IsBranchII' P := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  by_cases hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0
  · have hB0_ne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0 := fun hB0 ↦ by
      have hXA : X (w3Sub 0) ∣ topASub P := ⟨pderiv (w3Sub 0) (topASub P), by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0)); rwa [hA0, add_zero] at h1⟩
      have hXB : X (w3Sub 0) ∣ topBSub P := ⟨pderiv (w3Sub 0) (topBSub P), by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0)); rwa [hB0, add_zero] at h1⟩
      have hu := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (w3Sub 0)) hXA hXB
      obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
      have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
      simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
      exact zero_ne_one h01
    exact isBranchII'_of_const_solve_y0 hMA (Or.inr ⟨hA0, hB0_ne⟩)
  by_cases hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0
  · exact isBranchII'_of_const_solve_y0 hMA (Or.inl ⟨hA0, 0, by simp [hB0]⟩)
  set B_rest := pderiv (w3Sub 1) (topBSub P)
  have hB_fac : topBSub P = X (w3Sub 1) * B_rest := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 1)); rwa [hBy1, add_zero] at h1
  have hBrest_ne : B_rest ≠ 0 := right_ne_zero_of_mul (hB_fac ▸ hBne)
  have hBrest_deg : ∀ v, B_rest.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le hBne ⟨X (w3Sub 1), by rw [hB_fac, mul_comm]⟩ v).trans (hBdeg v)
  have hBrest_s1 : rename s1Collapse4 B_rest = 0 := by
    have h1 := congrArg (rename s1Collapse4) hB_fac
    rw [hBs1, map_mul, rename_X, show s1Collapse4 (w3Sub 1) = w3Sub 1 by decide] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (X_ne_zero _)
  set B₁ := evalZeroVar (w3Sub 0) B_rest
  set B₀₁ := pderiv (w3Sub 0) B_rest
  have hBrest_dec : B_rest = X (w3Sub 0) * B₀₁ + B₁ := eq_X_mul_pderiv_add_evalZeroVar (hBrest_deg (w3Sub 0))
  have hB0_eq : evalZeroVar (w3Sub 0) (topBSub P) = X (w3Sub 1) * B₁ := by
    rw [hB_fac, map_mul, evalZeroVar, aeval_X, ite_eq_right (by decide : w3Sub 1 ≠ w3Sub 0)]; rfl
  have hB₁_ne : B₁ ≠ 0 := right_ne_zero_of_mul (hB0_eq ▸ hB0)
  have hAy1_ne : evalZeroVar (w3Sub 1) (topASub P) ≠ 0 := fun hAy1 ↦ by
    have hXA : X (w3Sub 1) ∣ topASub P := ⟨pderiv (w3Sub 1) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 1)); rwa [hAy1, add_zero] at h1⟩
    have hu := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (w3Sub 1)) hXA ⟨B_rest, hB_fac⟩
    obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  obtain ⟨F, hF_irr, hF_dvd_rest, hFs1⟩ := exists_irred_factor_rename_eq_zero hBrest_ne s1Collapse4 hBrest_s1
  have hF_dvd : F ∣ topBSub P := dvd_trans hF_dvd_rest ⟨X (w3Sub 1), by rw [hB_fac, mul_comm]⟩
  have hF_deg : ∀ v, F.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hF_dvd v).trans (hBdeg v)
  by_cases hex0_t : ∃ v ∈ F.vars, v.1 0 = true
  · exact absurd (not_y1_dvd_B_of_full_star_F h hBy1 hF_irr hF_dvd
      (s1_irred_factor_full_star_of_exists_bit0_true h hF_irr hF_dvd hFs1 hex0_t)) id
  push Not at hex0_t
  have hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false := fun v hv ↦ by
    have h1 := hex0_t v hv; revert h1; cases v.1 0 <;> simp
  obtain ⟨hF_no_m123, vstar, hvF, hv0⟩ := s1_irred_factor_no_minus123_no_plus0 h hF_irr hF_dvd hFs1
  set F2 := rename (lowerInitSub 2) F
  set xstar := lowerInitSub 2 vstar
  have hF2_irr : Irreducible F2 := irreducible_rename_of_injective (lowerInitSub_injective 2) hF_irr
  have hF2_prime : Prime F2 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF2_irr
  have hF2_deg : F2.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 2) vstar).le.trans (hF_deg vstar)
  have hxF2 : xstar ∈ F2.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 2) F vstar).mpr hvF
  have hF2_bit0 : ∀ w ∈ F2.vars, w.1 0 = false := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 2) F hw)
    rw [lowerInitSub_bit 2 0 (by decide) v, show dIdx5 2 0 (by decide) = 0 by decide]; exact hF_bit0 v hv
  have hF2_nd_Lr (r : Fin 5) (hr2 : r ≠ 2) (hr0 : r ≠ 0) :
      ¬ F2 ∣ lowerA4 (polyFn P) r ∧ ¬ F2 ∣ lowerB4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ F2 ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    have hd_ne : dIdx5 2 r hr2 ≠ 0 := by revert r hr2 hr0; decide
    have hex := hF_no_m123 (dIdx5 2 r hr2) hd_ne
    refine ⟨?_, ?_, fun s ↦ not_dvd_lower_of_exists_bit_true hr2 hex
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    · rw [lowerA4_eq_rename_topASub hMA]
      exact not_dvd_lower_of_exists_bit_true hr2 hex (topASub_ne_zero' h)
    · rw [lowerB4_eq_rename_topBSub hMA]
      exact not_dvd_lower_of_exists_bit_true hr2 hex hBne
  by_cases hF2_dvd_A0 : F2 ∣ lowerA4 (polyFn P) 0
  · exact absurd (not_F2_dvd_lowerA4_0_of_y1_dvd_B h hA01 hBy1 hAy1_ne hB0 hF_irr hF_dvd_rest hFs1 hF_bit0 hF2_dvd_A0) id
  have hF2_nd_A2 : ¬ F2 ∣ lowerA4 (polyFn P) 2 := not_dvd_lowerA4_self h hF_irr hF_dvd 2
  have hF2_dvd_B2 : F2 ∣ lowerB4 (polyFn P) 2 := by
    rw [lowerB4_eq_rename_topBSub hMA]; obtain ⟨q, hq⟩ := hF_dvd
    exact ⟨rename (lowerInitSub 2) q, by rw [hq, map_mul]⟩
  have hv_bit0 : vstar.1 (dIdx5 2 0 (by decide)) = false := by
    simpa [show dIdx5 2 0 (by decide) = (0 : Fin 4) by decide] using hv0
  have hF2_nd_Au0 : ¬ F2 ∣ clearedUpperZero P 0 2 (topASub P) :=
    not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (0 : Fin 5) ≠ 2) hvF hv_bit0
      (fun r hr2 hr0 ↦ ⟨(hF2_nd_Lr r hr2 hr0).1, fun _ ↦ (hF2_nd_Lr r hr2 hr0).2.2 _⟩) hAdeg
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
      rw [hA_ev, hprod]; have hA2 := hAall 2; field_simp [hA2]; ring
    have h1 : lowerA4 (polyFn P) 2 * clearedUpperZero P 0 2 (topASub P) =
        clFull P 0 (topASub P) + lowerB4 (polyFn P) 2 * clearedUpperZero P 0 2 (pderiv (w3Sub 1) (topASub P)) := by
      linear_combination -hdec_cl0A
    exact (hF2_prime.dvd_or_dvd (by rw [h1]; exact dvd_add hdvd (dvd_mul_of_dvd_left hF2_dvd_B2 _))).resolve_left hF2_nd_A2
  have hcl0_B_eq : clFull P 0 (topBSub P) = -lowerB4 (polyFn P) 2 * clearedUpperZero P 0 2 B_rest := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ k : Fin 5, lowerA4 (polyFn P) k)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [lowerA4_eq_rename_topASub hMA]
        exact (fun h0 ↦ (topASub_ne_zero' h) (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero])))) fun a ha ↦ ?_)
    have hAall : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha) k (Finset.mem_univ k)
    rw [map_sub, map_mul, map_neg, eval_clFull 0 hBdeg a (fun k _ ↦ hAall k),
      eval_clearedUpperZero (by decide : (2 : Fin 5) ≠ 0) hBrest_deg a (fun k _ _ ↦ hAall k)]
    have hB_ev : eval (uProf P a 0) (topBSub P) =
        (-eval a (lowerB4 (polyFn P) 2) / eval a (lowerA4 (polyFn P) 2)) *
        eval (update (uProf P a 0) (upSlot 0 2) 0) B_rest := by
      rw [hB_fac, map_mul, eval_X, show w3Sub 1 = upSlot 0 2 by decide,
        uProf_upSlot P a (by decide : (2 : Fin 5) ≠ 0)]
      have hc : eval (uProf P a 0) B_rest = eval (update (uProf P a 0) (upSlot 0 2) 0) B_rest :=
        eval_congr_vars fun w hw ↦
          (by symm; apply update_of_ne; intro h_u; rw [h_u] at hw; rw [← show w3Sub 1 = upSlot 0 2 by decide] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1)) hw)
      rw [hc]; rfl
    have hprod : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval a (lowerA4 (polyFn P) k)) =
        eval a (lowerA4 (polyFn P) 2) *
        (∏ k ∈ (Finset.univ.erase (0 : Fin 5)).erase 2, eval a (lowerA4 (polyFn P) k)) := by
      rw [← Finset.mul_prod_erase (a := 2) (Finset.univ.erase (0 : Fin 5)) (fun k ↦ eval a (lowerA4 (polyFn P) k)) (by decide)]
    rw [hB_ev, hprod]; have hA2 := hAall 2; field_simp [hA2]; ring
  have hB1_deg : ∀ v, (X (w3Sub 1) * B₁).degreeOf v ≤ 1 := fun v ↦ by
    rw [← hB0_eq]; exact (degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hBdeg v)
  have hB01_deg : ∀ v, (X (w3Sub 1) * B₀₁).degreeOf v ≤ 1 := fun v ↦ by
    have h1 : X (w3Sub 1) * B₀₁ = pderiv (w3Sub 0) (topBSub P) := by
      rw [hB_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    rw [h1]; exact (degreeOf_pderiv_le' (w3Sub 0) v _).trans (hBdeg v)
  have hcl2_B_eq : clFull P 2 (topBSub P) =
      lowerA4 (polyFn P) 0 * clearedUpperZero P 2 0 (X (w3Sub 1) * B₁) -
      lowerB4 (polyFn P) 0 * clearedUpperZero P 2 0 (X (w3Sub 1) * B₀₁) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ k : Fin 5, lowerA4 (polyFn P) k)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [lowerA4_eq_rename_topASub hMA]
        exact (fun h0 ↦ (topASub_ne_zero' h) (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero])))) fun a ha ↦ ?_)
    have hAall : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha) k (Finset.mem_univ k)
    rw [map_sub, map_sub, map_mul, map_mul, eval_clFull 2 hBdeg a (fun k _ ↦ hAall k),
      eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 2) hB1_deg a (fun k _ _ ↦ hAall k),
      eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 2) hB01_deg a (fun k _ _ ↦ hAall k)]
    have hB_ev : eval (uProf P a 2) (topBSub P) =
        eval (update (uProf P a 2) (upSlot 2 0) 0) (X (w3Sub 1) * B₁) +
        (-eval a (lowerB4 (polyFn P) 0) / eval a (lowerA4 (polyFn P) 0)) *
        eval (update (uProf P a 2) (upSlot 2 0) 0) (X (w3Sub 1) * B₀₁) := by
      have hdec : topBSub P = X (w3Sub 0) * (X (w3Sub 1) * B₀₁) + X (w3Sub 1) * B₁ := by
        rw [hB_fac, hBrest_dec]; ring
      conv_lhs => rw [hdec]
      rw [map_add, map_mul, eval_X, show w3Sub 0 = upSlot 2 0 by decide,
        uProf_upSlot P a (by decide : (0 : Fin 5) ≠ 2)]
      have hc1 : eval (uProf P a 2) (X (w3Sub 1) * B₁) =
          eval (update (uProf P a 2) (upSlot 2 0) 0) (X (w3Sub 1) * B₁) :=
        eval_congr_vars fun w hw ↦
          (by symm; apply update_of_ne; intro h_u; rw [h_u] at hw; rw [← hB0_eq, ← show w3Sub 0 = upSlot 2 0 by decide] at hw; exact notMem_vars_evalZeroVar (w3Sub 0) (topBSub P) hw)
      have hc2 : eval (uProf P a 2) (X (w3Sub 1) * B₀₁) =
          eval (update (uProf P a 2) (upSlot 2 0) 0) (X (w3Sub 1) * B₀₁) :=
        eval_congr_vars fun w hw ↦
          (by symm; apply update_of_ne; intro h_u; rw [h_u] at hw; have hpd_eq : X (w3Sub 1) * B₀₁ = pderiv (w3Sub 0) (topBSub P) := (by rw [hB_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), smul_eq_mul, smul_eq_mul, mul_zero, add_zero]); rw [hpd_eq, ← show w3Sub 0 = upSlot 2 0 by decide] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 0)) hw)
      rw [hc1, hc2]; unfold lowerZ; simp only [Function.comp_id]; ring
    have hprod : (∏ k ∈ Finset.univ.erase (2 : Fin 5), eval a (lowerA4 (polyFn P) k)) =
        eval a (lowerA4 (polyFn P) 0) *
        (∏ k ∈ (Finset.univ.erase (2 : Fin 5)).erase 0, eval a (lowerA4 (polyFn P) k)) := by
      rw [← Finset.mul_prod_erase (a := 0) (Finset.univ.erase (2 : Fin 5)) (fun k ↦ eval a (lowerA4 (polyFn P) k)) (by decide)]
    rw [hB_ev, hprod]; have hA0 := hAall 0; field_simp [hA0]; ring
  have hF2_dvd_cl2B : F2 ∣ clFull P 2 (topBSub P) := by
    have hcr := clFull_cross h 0 2
    have hd : F2 ∣ clFull P 0 (topASub P) * clFull P 2 (topBSub P) := by
      rw [hcr, hcl0_B_eq]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_neg.mpr hF2_dvd_B2) _) _
    exact (hF2_prime.dvd_or_dvd hd).resolve_left hF2_nd_cl0A
  -- Helper: `¬ F2 ∣ clearedUpperZero P 2 0 G` for any nonzero multiaffine `G` with `w3Sub 0 ∉ G.vars`!
  have hF2_nd_cl2 (G : MvPolynomial NonTop4 K) (hG_ne : G ≠ 0) (hG_deg : ∀ v, G.degreeOf v ≤ 1)
      (hG_no0 : w3Sub 0 ∉ G.vars) : ¬ F2 ∣ clearedUpperZero P 2 0 G := fun hdvd ↦ hG_ne (by
    have h0 := eq_zero_of_eval_on_Fm_bit0_false h (m := 2) (by decide) hF_irr hF_deg hF_bit0 hvF
      (fun r hr2 hr0 ↦ ⟨(hF2_nd_Lr r hr2 hr0).1, (hF2_nd_Lr r hr2 hr0).2.2⟩)
      (G := (1 : MvPolynomial (InitialVertex 4) K))
      (fun hd ↦ hF2_irr.not_isUnit (isUnit_of_dvd_one hd)) G fun a hF1 hA' _ ↦ by
        set a' := update a xstar (-eval a (evalZeroVar xstar F2) / eval a (pderiv xstar F2))
        obtain ⟨q, hq⟩ := hdvd
        have hcl0 : eval a' (clearedUpperZero P 2 0 G) = 0 := by
          rw [hq, map_mul, eval_ratSub_self hF2_deg a hF1, zero_mul]
        rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 2) hG_deg a' hA'] at hcl0
        exact (mul_eq_zero.mp hcl0).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)
    rwa [show upSlot 2 0 = w3Sub 0 by decide, evalZeroVar_eq_self_of_notMem_vars hG_no0] at h0)
  have hXB1_no0 : w3Sub 0 ∉ (X (w3Sub 1) * B₁).vars := by
    rw [← hB0_eq]; exact notMem_vars_evalZeroVar (w3Sub 0) (topBSub P)
  have hF2_nd_cl2B1 : ¬ F2 ∣ clearedUpperZero P 2 0 (X (w3Sub 1) * B₁) :=
    hF2_nd_cl2 (X (w3Sub 1) * B₁) (hB0_eq ▸ hB0) hB1_deg hXB1_no0
  -- Sub-branch B2 (`F2 ∣ lowerB4 0`): impossible!
  have hF2_nd_B0 : ¬ F2 ∣ lowerB4 (polyFn P) 0 := fun hB0_dvd ↦ hF2_nd_cl2B1 (by
    have h1 : lowerA4 (polyFn P) 0 * clearedUpperZero P 2 0 (X (w3Sub 1) * B₁) =
        clFull P 2 (topBSub P) + lowerB4 (polyFn P) 0 * clearedUpperZero P 2 0 (X (w3Sub 1) * B₀₁) := by
      linear_combination -hcl2_B_eq
    exact (hF2_prime.dvd_or_dvd (by rw [h1]; exact dvd_add hF2_dvd_cl2B (dvd_mul_of_dvd_left hB0_dvd _))).resolve_left
      hF2_dvd_A0)
  -- Also `B₀₁ ≠ 0`!
  have hB₀₁_ne : B₀₁ ≠ 0 := fun h0 ↦ hF2_nd_cl2B1 (by
    have hcl0 : clearedUpperZero P 2 0 (0 : MvPolynomial NonTop4 K) = 0 := by
      unfold clearedUpperZero; dsimp only; rw [map_zero, MvPolynomial.support_zero, Finset.sum_empty]
    rw [h0, mul_zero, hcl0, mul_zero, sub_zero] at hcl2_B_eq
    exact (hF2_prime.dvd_or_dvd (hcl2_B_eq ▸ hF2_dvd_cl2B)).resolve_left hF2_dvd_A0)
  -- Sub-branch B3: factor `(g, b₁, b₀₁) := exists_coprime_factor B₁ B₀₁ hB₁_ne`, kill all `bit 0 = true` vars
  -- from `b₁, b₀₁` on `{F2 = 0}`, then call `branchII'_of_y1_dvd_B_and_bit0_false_coprime`!
  obtain ⟨g, b₁, b₀₁, hg_ne, hb₁_ne, hB1_fac, hB01_fac, hb_cop⟩ := exists_coprime_factor B₁ B₀₁ hB₁_ne
  have hb₀₁_ne : b₀₁ ≠ 0 := right_ne_zero_of_mul (hB01_fac ▸ hB₀₁_ne)
  have hB_eq : topBSub P = X (w3Sub 1) * g * (b₀₁ * X (w3Sub 0) + b₁) := by
    rw [hB_fac, hBrest_dec, hB1_fac, hB01_fac]; ring
  have hB1_deg' : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hBrest_deg v)
  have hB01_deg' : ∀ v, B₀₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_pderiv_le' (w3Sub 0) v _).trans (hBrest_deg v)
  have hg_deg : ∀ v, g.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hB₁_ne ⟨b₁, hB1_fac⟩ v).trans (hB1_deg' v)
  have hb₁_deg : ∀ v, b₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hB₁_ne ⟨g, by rw [hB1_fac, mul_comm]⟩ v).trans (hB1_deg' v)
  have hb₀₁_deg : ∀ v, b₀₁.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hB₀₁_ne ⟨g, by rw [hB01_fac, mul_comm]⟩ v).trans (hB01_deg' v)
  have hg_no0 : w3Sub 0 ∉ g.vars := fun hm ↦
    notMem_vars_evalZeroVar (w3Sub 0) B_rest (by
      by_contra hn; exact notMem_vars_of_dvd hB₁_ne ⟨b₁, hB1_fac⟩ hn hm)
  have hg_no1 : w3Sub 1 ∉ g.vars := fun hm ↦
    notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1)) (by
      apply vars_evalZeroVar_subset (w3Sub 0) B_rest
      by_contra hn; exact notMem_vars_of_dvd hB₁_ne ⟨b₁, hB1_fac⟩ hn hm)
  have hb₁_no0 : w3Sub 0 ∉ b₁.vars := fun hm ↦
    notMem_vars_evalZeroVar (w3Sub 0) B_rest (by
      by_contra hn; exact notMem_vars_of_dvd hB₁_ne ⟨g, by rw [hB1_fac, mul_comm]⟩ hn hm)
  have hb₀₁_no0 : w3Sub 0 ∉ b₀₁.vars := fun hm ↦
    notMem_vars_pderiv_of_degreeOf_le_one (hBrest_deg (w3Sub 0)) (by
      by_contra hn; exact notMem_vars_of_dvd hB₀₁_ne ⟨g, by rw [hB01_fac, mul_comm]⟩ hn hm)
  have hb₁_no1 : w3Sub 1 ∉ b₁.vars := fun hm ↦
    notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1)) (by
      apply vars_evalZeroVar_subset (w3Sub 0) B_rest
      by_contra hn; exact notMem_vars_of_dvd hB₁_ne ⟨g, by rw [hB1_fac, mul_comm]⟩ hn hm)
  have hb₀₁_no1 : w3Sub 1 ∉ b₀₁.vars := fun hm ↦
    notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1)) (by
      apply vars_pderiv_subset (w3Sub 0) B_rest
      by_contra hn; exact notMem_vars_of_dvd hB₀₁_ne ⟨g, by rw [hB01_fac, mul_comm]⟩ hn hm)
  -- On `{F2 = 0}` (avoiding `D_bad`), `b₀₁(U₂) * Z₀ + b₁(U₂) = 0`!
  let D_bad : MvPolynomial (InitialVertex 4) K :=
    lowerA4 (polyFn P) 0 * lowerA4 (polyFn P) 2 * lowerB4 (polyFn P) 1 *
    clearedUpperZero P 0 2 (topASub P) * clearedUpperZero P 2 0 g
  have hF2_nd_Dbad : ¬ F2 ∣ D_bad := by
    intro hd
    rcases hF2_prime.dvd_or_dvd hd with hd1 | hdg
    · rcases hF2_prime.dvd_or_dvd hd1 with hd2 | hdu0
      · rcases hF2_prime.dvd_or_dvd hd2 with hd3 | hdB1
        · rcases hF2_prime.dvd_or_dvd hd3 with hdA0 | hdA2
          · exact hF2_dvd_A0 hdA0
          · exact hF2_nd_A2 hdA2
        · exact (hF2_nd_Lr 1 (by decide) (by decide)).2.1 hdB1
      · exact hF2_nd_Au0 hdu0
    · exact hF2_nd_cl2 g hg_ne hg_deg hg_no0 hdg
  have hlin_u2 (a : InitialData 4 K) (hF1 : eval a (pderiv xstar F2) ≠ 0)
      (hA' : ∀ r : Fin 5, r ≠ 2 → r ≠ 0 → eval (update a xstar (-eval a (evalZeroVar xstar F2) / eval a (pderiv xstar F2)))
        (lowerA4 (polyFn P) r) ≠ 0)
      (hD' : eval (update a xstar (-eval a (evalZeroVar xstar F2) / eval a (pderiv xstar F2))) D_bad ≠ 0) :
      let a' := update a xstar (-eval a (evalZeroVar xstar F2) / eval a (pderiv xstar F2))
      eval (update (uProf P a' 2) (upSlot 2 0) 0) b₀₁ * lowerZ P id a' 0 +
        eval (update (uProf P a' 2) (upSlot 2 0) 0) b₁ = 0 := by
    set a' := update a xstar (-eval a (evalZeroVar xstar F2) / eval a (pderiv xstar F2))
    have hD1 := left_ne_zero_of_mul (by simpa only [D_bad, map_mul] using hD')
    have hgcl_ne := right_ne_zero_of_mul (by simpa only [D_bad, map_mul] using hD')
    have hD2 := left_ne_zero_of_mul hD1
    have hu0_ne := right_ne_zero_of_mul hD1
    have hD3 := left_ne_zero_of_mul hD2
    have hB1_ne' := right_ne_zero_of_mul hD2
    have hA0_ne' := left_ne_zero_of_mul hD3
    have hA2_ne' := right_ne_zero_of_mul hD3
    have hAall : ∀ k : Fin 5, eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦ by
      by_cases hk2 : k = 2
      · subst hk2; exact hA2_ne'
      · by_cases hk0 : k = 0
        · subst hk0; exact hA0_ne'
        · exact hA' k hk2 hk0
    have hF0 : eval a' F2 = 0 := eval_ratSub_self hF2_deg a hF1
    obtain ⟨q, hq⟩ := hF_dvd
    have hB2_0 : eval a' (lowerB4 (polyFn P) 2) = 0 := by
      rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hF0, zero_mul]
    have hZ2_0 : lowerZ P id a' 2 = 0 := by unfold lowerZ; simp only [Function.comp_id]; rw [hB2_0, neg_zero, zero_div]
    have hAu0 : eval (uProf P a' 0) (topASub P) ≠ 0 := by
      rw [eval_clearedUpperZero (by decide : (2 : Fin 5) ≠ 0) hAdeg a' (fun k _ _ ↦ hAall k)] at hu0_ne
      have hne := right_ne_zero_of_mul hu0_ne
      have hz : uProf P a' 0 (upSlot 0 2) = 0 := by rw [uProf_upSlot P a' (by decide : (2 : Fin 5) ≠ 0), hZ2_0]
      exact eval_ne_zero_of_update_zero hz hne
    have hBu0 : eval (uProf P a' 0) (topBSub P) = 0 := by
      rw [hB_fac, map_mul, eval_X, show w3Sub 1 = upSlot 0 2 by decide,
        uProf_upSlot P a' (by decide : (2 : Fin 5) ≠ 0), hZ2_0, zero_mul]
    have hcr := cross_uProf h a' hAall 0 2
    rw [hBu0, mul_zero] at hcr
    have hBu2 : eval (uProf P a' 2) (topBSub P) = 0 := (mul_eq_zero.mp hcr).resolve_left hAu0
    rw [hB_eq, map_mul, map_mul, map_add, map_mul, eval_X, eval_X] at hBu2
    have hy1_ne : uProf P a' 2 (w3Sub 1) ≠ 0 := by
      rw [show w3Sub 1 = upSlot 2 1 by decide, uProf_upSlot P a' (by decide : (1 : Fin 5) ≠ 2)]
      unfold lowerZ; exact div_ne_zero (neg_ne_zero.mpr hB1_ne') (hAall 1)
    have hg_u2 : eval (uProf P a' 2) g ≠ 0 := by
      rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 2) hg_deg a' (fun k _ _ ↦ hAall k)] at hgcl_ne
      have hne := right_ne_zero_of_mul hgcl_ne
      have hc : eval (update (uProf P a' 2) (upSlot 2 0) 0) g = eval (uProf P a' 2) g :=
        eval_congr_vars fun w hw ↦ update_of_ne (fun h1 ↦ hg_no0 (by rwa [← show upSlot 2 0 = w3Sub 0 by decide, ← h1])) 0 _
      rwa [hc] at hne
    have hH0 := (mul_eq_zero.mp hBu2).resolve_left (mul_ne_zero hy1_ne hg_u2)
    rw [show w3Sub 0 = upSlot 2 0 by decide, uProf_upSlot P a' (by decide : (0 : Fin 5) ≠ 2)] at hH0
    have hc1 : eval (uProf P a' 2) b₁ = eval (update (uProf P a' 2) (upSlot 2 0) 0) b₁ :=
      eval_congr_vars fun w hw ↦ (update_of_ne (fun h1 ↦ hb₁_no0 (by rwa [← show upSlot 2 0 = w3Sub 0 by decide, ← h1])) 0 _).symm
    have hc01 : eval (uProf P a' 2) b₀₁ = eval (update (uProf P a' 2) (upSlot 2 0) 0) b₀₁ :=
      eval_congr_vars fun w hw ↦ (update_of_ne (fun h1 ↦ hb₀₁_no0 (by rwa [← show upSlot 2 0 = w3Sub 0 by decide, ← h1])) 0 _).symm
    rwa [hc1, hc01] at hH0
  -- Step 1: Kill `y₂` and `y₃` from `b₁, b₀₁` FIRST using `edgeY5 2 3` and `edgeY5 2 4`
  -- (each moves ONLY `Z₃` resp. `Z₄` while keeping `F2, Z₀`, and ALL other coords of `U₂` 100% FIXED)!
  have hkill_y23 (r : Fin 5) (hr : r = 3 ∨ r = 4) :
      upSlot 2 r ∉ b₁.vars ∧ upSlot 2 r ∉ b₀₁.vars := by
    set v := upSlot 2 r
    have hr2 : r ≠ 2 := by rcases hr with rfl | rfl <;> decide
    have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> decide
    set e := edgeY5 2 r hr2.symm
    set s := w3Sub 2
    have he_eq : e = lowerInitSub r s :=
      (by decide : ∀ (r' : Fin 5) (h' : (2 : Fin 5) ≠ r'), (r' = 3 ∨ r' = 4) → edgeY5 2 r' h' = lowerInitSub r' (w3Sub 2)) r hr2.symm hr
    have he_bit0 : e.1 0 = true :=
      (by decide : ∀ (r' : Fin 5) (h' : (2 : Fin 5) ≠ r'), (r' = 3 ∨ r' = 4) → (edgeY5 2 r' h').1 0 = true) r hr2.symm hr
    have he_bit2 : e.1 2 = false :=
      (by decide : ∀ (r' : Fin 5) (h' : (2 : Fin 5) ≠ r'), (r' = 3 ∨ r' = 4) → (edgeY5 2 r' h').1 2 = false) r hr2.symm hr
    have he_other : ∀ k : Fin 5, k ≠ 2 → k ≠ r → e.1 k = true :=
      (by decide : ∀ (r' : Fin 5) (h' : (2 : Fin 5) ≠ r'), (r' = 3 ∨ r' = 4) → ∀ k : Fin 5, k ≠ 2 → k ≠ r' → (edgeY5 2 r' h').1 k = true) r hr2.symm hr
    have he_not_F2 : e ∉ F2.vars := fun hm ↦ by
      have hb := hF2_bit0 e hm; rw [he_bit0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have he_ne_xstar : e ≠ xstar := fun heq ↦ he_not_F2 (heq ▸ hxF2)
    refine notMem_vars_of_coprime_wron_zero hb₁_ne hb_cop (hb₁_deg v) (hb₀₁_deg v) ?_
    set Wv := pderiv v b₁ * b₀₁ - b₁ * pderiv v b₀₁
    have hWv_no0 : w3Sub 0 ∉ Wv.vars := fun hm ↦ by
      rcases Finset.mem_union.mp (vars_sub_subset _ hm) with hL | hR
      · rcases Finset.mem_union.mp (vars_mul _ _ hL) with h1 | h2
        · exact hb₁_no0 (vars_pderiv_subset v b₁ h1)
        · exact hb₀₁_no0 h2
      · rcases Finset.mem_union.mp (vars_mul _ _ hR) with h1 | h2
        · exact hb₁_no0 h1
        · exact hb₀₁_no0 (vars_pderiv_subset v b₀₁ h2)
    have hF2_nd_G : ¬ F2 ∣ (D_bad * rename (lowerInitSub r) (wronskianSub P s)) := fun hd ↦
      (hF2_prime.dvd_or_dvd hd).elim hF2_nd_Dbad ((hF2_nd_Lr r hr2 hr0).2.2 s)
    have h0 := eq_zero_of_eval_on_Fm_bit0_false h (m := 2) (by decide) hF_irr hF_deg hF_bit0 hvF
      (fun k hk2 hk0 ↦ ⟨(hF2_nd_Lr k hk2 hk0).1, (hF2_nd_Lr k hk2 hk0).2.2⟩)
      (G := D_bad * rename (lowerInitSub r) (wronskianSub P s)) hF2_nd_G Wv fun a hF1 hA' hG' ↦ by
        set Fm₀ := evalZeroVar xstar F2
        set Fm₁ := pderiv xstar F2
        set a' := update a xstar (-eval a Fm₀ / eval a Fm₁)
        have hD' : eval a' D_bad ≠ 0 := left_ne_zero_of_mul (by simpa only [map_mul] using hG')
        have hW' : eval a' (rename (lowerInitSub r) (wronskianSub P s)) ≠ 0 :=
          right_ne_zero_of_mul (by simpa only [map_mul] using hG')
        -- Build univariate `q(t)` keeping `A(L_k) ≠ 0` (`k ≠ 2, 0`) and `D_bad ≠ 0` at `update a' e t`!
        let Qbig : MvPolynomial (InitialVertex 4) K :=
          (∏ k ∈ (Finset.univ.erase (2 : Fin 5)).erase 0, lowerA4 (polyFn P) k) * D_bad
        have hQbig_ne : eval a' Qbig ≠ 0 := by
          dsimp only [Qbig]; rw [map_mul, map_prod]
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1) hD'
        let q : Polynomial K := aeval (fun w ↦ if w = e then Polynomial.X else Polynomial.C (a' w)) Qbig
        have hev_q (t : K) : q.eval t = eval (update a' e t) Qbig := by
          dsimp only [q]
          induction Qbig using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = e
            · subst hw; simp
            · simp [hw]
        have hq_ne : q ≠ 0 := fun h0 ↦ hQbig_ne (by
          have hev := congrArg (Polynomial.eval (a' e)) h0
          rw [Polynomial.eval_zero, hev_q, update_eq_self] at hev; exact hev)
        set α := eval (a' ∘ lowerInitSub r) (pderiv s (topASub P))
        set β := eval (a' ∘ lowerInitSub r) (evalZeroVar s (topASub P))
        set γ := eval (a' ∘ lowerInitSub r) (pderiv s (topBSub P))
        set δ := eval (a' ∘ lowerInitSub r) (evalZeroVar s (topBSub P))
        have hdet : α * δ - β * γ ≠ 0 := by
          have hWeq : eval a' (rename (lowerInitSub r) (wronskianSub P s)) = α * δ - β * γ := by
            rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
            have hAev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub r)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s))
            have hBev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub r)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s))
            simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
          rwa [← hWeq]
        -- Since `q ≠ 0` and `α * δ - β * γ ≠ 0`, pick a `t : K` with `q.eval t ≠ 0`, `α * t + β ≠ 0`,
        -- AND `-(γ * t + δ)/(α * t + β) ≠ uProf P a' 2 v`!
        let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
        have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := fun h0 ↦ by
          have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
          have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
          simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
        let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
        have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
          refine ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))),
            fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
        have hinj : Set.InjOn f {t : K | t ∉ bad} := by
          intro t₁ ht₁ t₂ ht₂ heq
          have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
          dsimp only [f] at heq
          have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
            rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
          exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet)
        have hinf : (f '' {t : K | t ∉ bad}).Infinite :=
          ((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj
        have hdiff_ex : ∃ t : K, t ∉ bad ∧ f t ≠ uProf P a' 2 v := by
          by_contra hall; push Not at hall
          have hsub : f '' {t : K | t ∉ bad} ⊆ {uProf P a' 2 v} := by
            rintro z ⟨t, ht, rfl⟩; exact Set.mem_singleton_iff.mpr (hall t ht)
          exact hinf ((Set.finite_singleton _).subset hsub)
        obtain ⟨t, ht_not, hft_ne⟩ := hdiff_ex
        have hqt := (hgood t ht_not).1
        rw [hev_q] at hqt
        have hF1_t : eval (update a e t) Fm₁ ≠ 0 := by
          have hc : eval (update a e t) Fm₁ = eval a Fm₁ := eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact he_not_F2 (vars_pderiv_subset xstar F2 hw))
          rw [hc]; exact hF1
        have ha't : update (update a e t) xstar (-eval (update a e t) Fm₀ / eval (update a e t) Fm₁) = update a' e t := by
          have hc0 : eval (update a e t) Fm₀ = eval a Fm₀ := eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact he_not_F2 (vars_evalZeroVar_subset xstar F2 hw))
          have hc1 : eval (update a e t) Fm₁ = eval a Fm₁ := eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact he_not_F2 (vars_pderiv_subset xstar F2 hw))
          rw [hc0, hc1, update_comm he_ne_xstar]
        have hlin0 := hlin_u2 a hF1 hA' hD'
        have hlin1 := hlin_u2 (update a e t) hF1_t
          (fun k hk2 hk0 ↦ by
            rw [ha't]
            exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (by simpa only [Qbig, map_mul, map_prod] using hqt)) k
              (Finset.mem_erase.mpr ⟨hk0, Finset.mem_erase.mpr ⟨hk2, Finset.mem_univ k⟩⟩))
          (by rw [ha't]; exact right_ne_zero_of_mul (by simpa only [Qbig, map_mul, map_prod] using hqt))
        rw [ha't] at hlin1
        have hZ0_eq : lowerZ P id (update a' e t) 0 = lowerZ P id a' 0 := by
          unfold lowerZ; simp only [Function.comp_id]
          have hA0 : eval (update a' e t) (lowerA4 (polyFn P) 0) = eval a' (lowerA4 (polyFn P) 0) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            refine eval_congr_vars fun w _ ↦ ?_
            dsimp only [Function.comp_apply]
            refine update_of_ne (fun h1 ↦ ?_) t a'
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h1
            rw [lowerInitSub_bit_self 0 w, he_bit0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          have hB0 : eval (update a' e t) (lowerB4 (polyFn P) 0) = eval a' (lowerB4 (polyFn P) 0) := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
            refine eval_congr_vars fun w _ ↦ ?_
            dsimp only [Function.comp_apply]
            refine update_of_ne (fun h1 ↦ ?_) t a'
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h1
            rw [lowerInitSub_bit_self 0 w, he_bit0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          rw [hA0, hB0]
        have hZr_eq : lowerZ P id (update a' e t) r = f t := by
          have hcomp : update a' e t ∘ lowerInitSub r = update (a' ∘ lowerInitSub r) s t := by
            funext w
            by_cases hw : w = s
            · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
            · simp only [comp_apply]; rw [update_of_ne (fun he ↦ hw (lowerInitSub_injective r (he.trans he_eq))), update_of_ne hw]; rfl
          have hAt : eval (update a' e t) (lowerA4 (polyFn P) r) = α * t + β := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub r) s t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (a' ∘ lowerInitSub r) s t) (pderiv s (topASub P)) = α :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg s) hw)
            have hez : eval (update (a' ∘ lowerInitSub r) s t) (evalZeroVar s (topASub P)) = β :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s (topASub P) hw)
            rw [h1, hpd, hez]; ring
          have hBt : eval (update a' e t) (lowerB4 (polyFn P) r) = γ * t + δ := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub r) s t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (a' ∘ lowerInitSub r) s t) (pderiv s (topBSub P)) = γ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg s) hw)
            have hez : eval (update (a' ∘ lowerInitSub r) s t) (evalZeroVar s (topBSub P)) = δ :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s (topBSub P) hw)
            rw [h1, hpd, hez]; ring
          unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
        have hprof_eq : update (uProf P (update a' e t) 2) (upSlot 2 0) 0 =
            update (update (uProf P a' 2) (upSlot 2 0) 0) v (f t) := by
          funext w
          by_cases hw0 : w = upSlot 2 0
          · subst hw0
            have hne : upSlot 2 0 ≠ v := by dsimp only [v]; rcases hr with rfl | rfl <;> decide
            rw [update_self, update_of_ne hne, update_self]
          · rw [update_of_ne hw0, uProf_update_of_bit_false hMA a' 2 e he_bit2 t w]
            by_cases hw : Cube.weight (Fin.insertNth (2 : Fin 5) true w.1) < 4
            · rw [dite_eq_left hw]
              have hne : w ≠ v := fun h1 ↦ by subst h1; exact not_lt_upSlot hr2 hw
              rw [update_of_ne hne, update_of_ne hw0]
            · rw [dite_eq_right hw]
              obtain ⟨heq, hk2⟩ := eq_upSlot_of_not_lt 2 w hw
              set k := missCoord (Fin.insertNth 2 true w.1)
              by_cases hkr : k = r
              · subst hkr
                have hpk : e.1 k = false := by rw [he_eq]; exact lowerInitSub_bit_self k s
                rw [ite_eq_left hpk, heq, update_self, hZr_eq]
              · have hpk : e.1 k = true := he_other k hk2 hkr
                rw [ite_eq_right (by rw [hpk]; exact (fun h ↦ Bool.noConfusion h))]
                have hne : w ≠ v := fun h1 ↦ hkr (upSlot_injective 2 hk2 hr2 (heq.symm.trans h1))
                rw [update_of_ne hne, update_of_ne hw0, heq, uProf_upSlot P a' hk2]
        dsimp only at hlin1; rw [hprof_eq, hZ0_eq] at hlin1
        set g0 := update (uProf P a' 2) (upSlot 2 0) 0
        have hdiff_ne : f t - g0 v ≠ 0 := by
          have hv0 : v ≠ upSlot 2 0 := by dsimp only [v]; rcases hr with rfl | rfl <;> decide
          dsimp only [g0]; rw [update_of_ne hv0]; exact sub_ne_zero.mpr hft_ne
        have h1_lin := congrArg (MvPolynomial.eval (update g0 v (f t))) (eq_X_mul_pderiv_add_evalZeroVar (hb₁_deg v))
        have h0_lin := congrArg (MvPolynomial.eval g0) (eq_X_mul_pderiv_add_evalZeroVar (hb₁_deg v))
        have h1_lin0 := congrArg (MvPolynomial.eval (update g0 v (f t))) (eq_X_mul_pderiv_add_evalZeroVar (hb₀₁_deg v))
        have h0_lin0 := congrArg (MvPolynomial.eval g0) (eq_X_mul_pderiv_add_evalZeroVar (hb₀₁_deg v))
        simp only [map_add, map_mul, eval_X, update_self] at h1_lin h0_lin h1_lin0 h0_lin0
        have hpd1 : eval (update g0 v (f t)) (pderiv v b₁) = eval g0 (pderiv v b₁) :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hb₁_deg v) hw)
        have hez1 : eval (update g0 v (f t)) (evalZeroVar v b₁) = eval g0 (evalZeroVar v b₁) :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar v b₁ hw)
        have hpd0 : eval (update g0 v (f t)) (pderiv v b₀₁) = eval g0 (pderiv v b₀₁) :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hb₀₁_deg v) hw)
        have hez0 : eval (update g0 v (f t)) (evalZeroVar v b₀₁) = eval g0 (evalZeroVar v b₀₁) :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar v b₀₁ hw)
        rw [hpd1, hez1] at h1_lin; rw [hpd0, hez0] at h1_lin0
        have hdiff_rel : (f t - g0 v) * (eval g0 (pderiv v b₀₁) * lowerZ P id a' 0 + eval g0 (pderiv v b₁)) = 0 := by
          linear_combination hlin1 - hlin0 - lowerZ P id a' 0 * (h1_lin0 - h0_lin0) - (h1_lin - h0_lin)
        have hpd_rel : eval g0 (pderiv v b₀₁) * lowerZ P id a' 0 + eval g0 (pderiv v b₁) = 0 :=
          (mul_eq_zero.mp hdiff_rel).resolve_left hdiff_ne
        dsimp only [Wv]; rw [map_sub, map_mul, map_mul]
        linear_combination eval g0 b₀₁ * hpd_rel - eval g0 (pderiv v b₀₁) * hlin0
    rw [show upSlot 2 0 = w3Sub 0 by decide, evalZeroVar_eq_self_of_notMem_vars hWv_no0] at h0
    dsimp only [Wv] at h0; linear_combination -h0
  have hb_no_y2 : w3Sub 2 ∉ b₁.vars ∧ w3Sub 2 ∉ b₀₁.vars := by
    simpa [show upSlot 2 3 = w3Sub 2 by decide] using hkill_y23 3 (Or.inl rfl)
  have hb_no_y3 : w3Sub 3 ∉ b₁.vars ∧ w3Sub 3 ∉ b₀₁.vars := by
    simpa [show upSlot 2 4 = w3Sub 3 by decide] using hkill_y23 4 (Or.inr rfl)
  -- Step 2: Now `y₀, y₁, y₂, y₃ ∉ b₁.vars ∪ b₀₁.vars`, so `b₁(U₂)` and `b₀₁(U₂)` depend ONLY on direct coords!
  -- Kill the remaining 4 `bit 0 = true` vars `{u₀, w₀₁, w₀₂, w₀₃}` by varying `pv = ⟨Fin.insertNth 2 true v.1, _⟩`!
  have hkill_direct (v : NonTop4) (hv0 : v.1 0 = true) (hvlt : Cube.weight (Fin.insertNth (2 : Fin 5) true v.1) < 4) :
      v ∉ b₁.vars ∧ v ∉ b₀₁.vars := by
    refine notMem_vars_of_coprime_wron_zero hb₁_ne hb_cop (hb₁_deg v) (hb₀₁_deg v) ?_
    set Wv := pderiv v b₁ * b₀₁ - b₁ * pderiv v b₀₁
    have hWv_no0 : w3Sub 0 ∉ Wv.vars := fun hm ↦ by
      rcases Finset.mem_union.mp (vars_sub_subset _ hm) with hL | hR
      · rcases Finset.mem_union.mp (vars_mul _ _ hL) with h1 | h2
        · exact hb₁_no0 (vars_pderiv_subset v b₁ h1)
        · exact hb₀₁_no0 h2
      · rcases Finset.mem_union.mp (vars_mul _ _ hR) with h1 | h2
        · exact hb₁_no0 h1
        · exact hb₀₁_no0 (vars_pderiv_subset v b₀₁ h2)
    have h0 := eq_zero_of_eval_on_Fm_bit0_false h (m := 2) (by decide) hF_irr hF_deg hF_bit0 hvF
      (fun r hr2 hr0 ↦ ⟨(hF2_nd_Lr r hr2 hr0).1, (hF2_nd_Lr r hr2 hr0).2.2⟩)
      (G := D_bad) hF2_nd_Dbad Wv fun a hF1 hA' hD' ↦ by
        set Fm₀ := evalZeroVar xstar F2
        set Fm₁ := pderiv xstar F2
        set a' := update a xstar (-eval a Fm₀ / eval a Fm₁)
        set pv : InitialVertex 4 := ⟨Fin.insertNth 2 true v.1, hvlt⟩
        have hpv_bit0 : pv.1 0 = true :=
          (by decide : ∀ u : NonTop4, u.1 0 = true → (Fin.insertNth (α := fun _ ↦ Bool) (2 : Fin 5) true u.1) 0 = true) v hv0
        have hpv_not_F2 : pv ∉ F2.vars := fun hm ↦ by
          have hb := hF2_bit0 pv hm; rw [hpv_bit0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
        have hpv_ne_xstar : pv ≠ xstar := fun heq ↦ hpv_not_F2 (heq ▸ hxF2)
        let Qbig : MvPolynomial (InitialVertex 4) K :=
          (∏ k ∈ (Finset.univ.erase (2 : Fin 5)).erase 0, lowerA4 (polyFn P) k) * D_bad
        have hQbig_ne : eval a' Qbig ≠ 0 := by
          dsimp only [Qbig]; rw [map_mul, map_prod]
          exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1) hD'
        let q : Polynomial K := aeval (fun w ↦ if w = pv then Polynomial.X else Polynomial.C (a' w)) Qbig
        have hev_q (t : K) : q.eval t = eval (update a' pv t) Qbig := by
          dsimp only [q]
          induction Qbig using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = pv
            · subst hw; simp
            · simp [hw]
        have hq_ne : q ≠ 0 := fun h0 ↦ hQbig_ne (by
          have hev := congrArg (Polynomial.eval (a' pv)) h0
          rw [Polynomial.eval_zero, hev_q, update_eq_self] at hev; exact hev)
        obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset (q.roots.toFinset ∪ {a' pv})
        have hqt : q.eval t ≠ 0 := fun h0 ↦
          ht_not (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0)))
        have ht_ne : t ≠ a' pv := fun h0 ↦ ht_not (Finset.mem_union_right _ (Finset.mem_singleton.mpr h0))
        rw [hev_q] at hqt
        have hF1_t : eval (update a pv t) Fm₁ ≠ 0 := by
          have hc : eval (update a pv t) Fm₁ = eval a Fm₁ := eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hpv_not_F2 (vars_pderiv_subset xstar F2 hw))
          rw [hc]; exact hF1
        have ha't : update (update a pv t) xstar (-eval (update a pv t) Fm₀ / eval (update a pv t) Fm₁) = update a' pv t := by
          have hc0 : eval (update a pv t) Fm₀ = eval a Fm₀ := eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hpv_not_F2 (vars_evalZeroVar_subset xstar F2 hw))
          have hc1 : eval (update a pv t) Fm₁ = eval a Fm₁ := eval_congr_vars fun w hw ↦
            (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hpv_not_F2 (vars_pderiv_subset xstar F2 hw))
          rw [hc0, hc1, update_comm hpv_ne_xstar]
        have hlin0 := hlin_u2 a hF1 hA' hD'
        have hlin1 := hlin_u2 (update a pv t) hF1_t
          (fun k hk2 hk0 ↦ by
            rw [ha't]
            exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (by simpa only [Qbig, map_mul, map_prod] using hqt)) k
              (Finset.mem_erase.mpr ⟨hk0, Finset.mem_erase.mpr ⟨hk2, Finset.mem_univ k⟩⟩))
          (by rw [ha't]; exact right_ne_zero_of_mul (by simpa only [Qbig, map_mul, map_prod] using hqt))
        rw [ha't] at hlin1
        have hZ0_eq : lowerZ P id (update a' pv t) 0 = lowerZ P id a' 0 := by
          unfold lowerZ; simp only [Function.comp_id]
          have hA0 : eval (update a' pv t) (lowerA4 (polyFn P) 0) = eval a' (lowerA4 (polyFn P) 0) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            refine eval_congr_vars fun w _ ↦ ?_
            dsimp only [Function.comp_apply]
            refine update_of_ne (fun h1 ↦ ?_) t a'
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h1
            rw [lowerInitSub_bit_self 0 w, hpv_bit0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          have hB0 : eval (update a' pv t) (lowerB4 (polyFn P) 0) = eval a' (lowerB4 (polyFn P) 0) := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
            refine eval_congr_vars fun w _ ↦ ?_
            dsimp only [Function.comp_apply]
            refine update_of_ne (fun h1 ↦ ?_) t a'
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h1
            rw [lowerInitSub_bit_self 0 w, hpv_bit0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          rw [hA0, hB0]
        set g0 := update (uProf P a' 2) (upSlot 2 0) 0
        have hev_b (S : MvPolynomial NonTop4 K) (hS : ∀ j : Fin 4, w3Sub j ∉ S.vars) :
            eval (update (uProf P (update a' pv t) 2) (upSlot 2 0) 0) S = eval (update g0 v t) S := by
          refine eval_congr_vars fun w hw ↦ ?_
          have hlt : Cube.weight (Fin.insertNth (2 : Fin 5) true w.1) < 4 := by
            have hall : ∀ u : NonTop4, u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 ∨
                Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4 := by decide
            rcases hall w with h0 | h1 | h2 | h3 | hlt
            · exact absurd (h0 ▸ hw) (hS 0)
            · exact absurd (h1 ▸ hw) (hS 1)
            · exact absurd (h2 ▸ hw) (hS 2)
            · exact absurd (h3 ▸ hw) (hS 3)
            · exact hlt
          have hw0 : w ≠ upSlot 2 0 := fun h1 ↦ hS 0 (by rwa [← show upSlot 2 0 = w3Sub 0 by decide, ← h1])
          rw [update_of_ne hw0, uProf_of_lt P _ 2 w hlt]
          by_cases hwv : w = v
          · subst hwv; rw [update_self, update_self]
          · have hne_pv : (⟨Fin.insertNth 2 true w.1, hlt⟩ : InitialVertex 4) ≠ pv := fun h1 ↦ hwv (by
              have h2 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth 2 x.1) h1
              dsimp only [pv] at h2
              exact Subtype.ext (by simpa [Fin.removeNth_insertNth] using h2))
            rw [update_of_ne hne_pv, update_of_ne hwv]; dsimp only [g0]
            rw [update_of_ne hw0, uProf_of_lt P a' 2 w hlt]
        have hb1_no_all : ∀ j : Fin 4, w3Sub j ∉ b₁.vars := fun j ↦ by
          fin_cases j; exact hb₁_no0; exact hb₁_no1; exact hb_no_y2.1; exact hb_no_y3.1
        have hb01_no_all : ∀ j : Fin 4, w3Sub j ∉ b₀₁.vars := fun j ↦ by
          fin_cases j; exact hb₀₁_no0; exact hb₀₁_no1; exact hb_no_y2.2; exact hb_no_y3.2
        dsimp only at hlin1; rw [hev_b b₀₁ hb01_no_all, hev_b b₁ hb1_no_all, hZ0_eq] at hlin1
        have hdiff_ne : t - g0 v ≠ 0 := by
          have hv0_ne : v ≠ upSlot 2 0 := fun h1 ↦ not_lt_upSlot (by decide : (0 : Fin 5) ≠ 2) (h1 ▸ hvlt)
          dsimp only [g0]; rw [update_of_ne hv0_ne, uProf_of_lt P a' 2 v hvlt]
          exact sub_ne_zero.mpr ht_ne
        have h1_lin := congrArg (MvPolynomial.eval (update g0 v t)) (eq_X_mul_pderiv_add_evalZeroVar (hb₁_deg v))
        have h0_lin := congrArg (MvPolynomial.eval g0) (eq_X_mul_pderiv_add_evalZeroVar (hb₁_deg v))
        have h1_lin0 := congrArg (MvPolynomial.eval (update g0 v t)) (eq_X_mul_pderiv_add_evalZeroVar (hb₀₁_deg v))
        have h0_lin0 := congrArg (MvPolynomial.eval g0) (eq_X_mul_pderiv_add_evalZeroVar (hb₀₁_deg v))
        simp only [map_add, map_mul, eval_X, update_self] at h1_lin h0_lin h1_lin0 h0_lin0
        have hpd1 : eval (update g0 v t) (pderiv v b₁) = eval g0 (pderiv v b₁) :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hb₁_deg v) hw)
        have hez1 : eval (update g0 v t) (evalZeroVar v b₁) = eval g0 (evalZeroVar v b₁) :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar v b₁ hw)
        have hpd0 : eval (update g0 v t) (pderiv v b₀₁) = eval g0 (pderiv v b₀₁) :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hb₀₁_deg v) hw)
        have hez0 : eval (update g0 v t) (evalZeroVar v b₀₁) = eval g0 (evalZeroVar v b₀₁) :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar v b₀₁ hw)
        rw [hpd1, hez1] at h1_lin; rw [hpd0, hez0] at h1_lin0
        have hdiff_rel : (t - g0 v) * (eval g0 (pderiv v b₀₁) * lowerZ P id a' 0 + eval g0 (pderiv v b₁)) = 0 := by
          linear_combination hlin1 - hlin0 - lowerZ P id a' 0 * (h1_lin0 - h0_lin0) - (h1_lin - h0_lin)
        have hpd_rel : eval g0 (pderiv v b₀₁) * lowerZ P id a' 0 + eval g0 (pderiv v b₁) = 0 :=
          (mul_eq_zero.mp hdiff_rel).resolve_left hdiff_ne
        dsimp only [Wv]; rw [map_sub, map_mul, map_mul]
        linear_combination eval g0 b₀₁ * hpd_rel - eval g0 (pderiv v b₀₁) * hlin0
    rw [show upSlot 2 0 = w3Sub 0 by decide, evalZeroVar_eq_self_of_notMem_vars hWv_no0] at h0
    dsimp only [Wv] at h0; linear_combination -h0
  have hb_bit0 : ∀ w ∈ b₁.vars ∪ b₀₁.vars, w.1 0 = false ∧ w ≠ w3Sub 0 := fun w hw ↦ by
    refine ⟨?_, fun heq ↦ (Finset.mem_union.mp (heq ▸ hw)).elim hb₁_no0 hb₀₁_no0⟩
    by_contra hnot
    have ht : w.1 0 = true := by revert hnot; cases w.1 0 <;> simp
    have hcases : w = w3Sub 1 ∨ w = w3Sub 2 ∨ w = w3Sub 3 ∨
        Cube.weight (Fin.insertNth (2 : Fin 5) true w.1) < 4 :=
      (by decide : ∀ w' : NonTop4, w'.1 0 = true → w' = w3Sub 1 ∨ w' = w3Sub 2 ∨ w' = w3Sub 3 ∨
        Cube.weight (Fin.insertNth (2 : Fin 5) true w'.1) < 4) w ht
    rcases hcases with rfl | rfl | rfl | hlt
    · exact (Finset.mem_union.mp hw).elim hb₁_no1 hb₀₁_no1
    · exact (Finset.mem_union.mp hw).elim hb_no_y2.1 hb_no_y2.2
    · exact (Finset.mem_union.mp hw).elim hb_no_y3.1 hb_no_y3.2
    · exact (Finset.mem_union.mp hw).elim (hkill_direct w ht hlt).1 (hkill_direct w ht hlt).2
  exact branchII'_of_y1_dvd_B_and_bit0_false_coprime h hBy1 hA0 hB0 hA01 hB_eq
    hg_ne hb₁_ne hb₀₁_ne hg_no0 hg_no1 hb_bit0 hb_cop


set_option maxHeartbeats 800000 in
/-- Helper for Subcase 4b: if `F₀ ∣ B` is irreducible, `m ∈ {0, 1}`, `u ∈ {3, 4}`,
`∀ v ∈ F₀.vars, v.1 (dIdx5 m u) = true` (so `F₀(L_m)` lives entirely inside `d_u`),
`L_r` (`r ≠ m`) are unkilled by `F₀(L_m)`, and `F₀(L_m) ∣ clearedUpperZero P u m B`,
then `rename (u_of_L m u) F₀ ∣ evalZeroVar (upSlot u m) B`! -/
theorem irred_rename_dvd_evalZeroVar_of_dvd_clearedUpperZero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    {m u : Fin 5} (hm : m = 0 ∨ m = 1) (hu : u = 3 ∨ u = 4)
    {F₀ : MvPolynomial NonTop4 K} (hF_irr : Irreducible F₀) (hF_dvd : F₀ ∣ topBSub P)
    {vstar : NonTop4} (hvstar : vstar ∈ F₀.vars)
    (hF_bitu : ∀ v ∈ F₀.vars, v.1 (dIdx5 m u (by rcases hm with rfl | rfl <;> rcases hu with rfl | rfl <;> decide)) = true)
    (hLr : ∀ r : Fin 5, r ≠ m →
      ¬ rename (lowerInitSub m) F₀ ∣ lowerA4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub m) F₀ ∣ rename (lowerInitSub r) (wronskianSub P s))
    (hdvd_cl : rename (lowerInitSub m) F₀ ∣ clearedUpperZero P u m (topBSub P)) :
    let uOfL : NonTop4 → NonTop4 := fun v ↦
      if ht : Fin.removeNth u (lowerInitSub m v).1 ≠ top4V then ⟨Fin.removeNth u (lowerInitSub m v).1, ht⟩
      else w0Sub
    rename uOfL F₀ ∣ evalZeroVar (upSlot u m) (topBSub P) := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hmu : u ≠ m := by rcases hm with rfl | rfl <;> rcases hu with rfl | rfl <;> decide
  have hF_deg : ∀ v, F₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hF_dvd v).trans (hBdeg v)
  let uOfL : NonTop4 → NonTop4 := fun v ↦
    if ht : Fin.removeNth u (lowerInitSub m v).1 ≠ top4V then ⟨Fin.removeNth u (lowerInitSub m v).1, ht⟩
    else w0Sub
  have huOfL_ne_top (v : NonTop4) : Fin.removeNth u (lowerInitSub m v).1 ≠ top4V := by
    rcases hm with rfl | rfl <;> rcases hu with rfl | rfl <;> revert v <;> decide
  have huOfL_ins (v : NonTop4) (hv : v.1 (dIdx5 m u hmu) = true) :
      Fin.insertNth u true (uOfL v).1 = (lowerInitSub m v).1 := by
    have hbit : (lowerInitSub m v).1 u = true := by rw [lowerInitSub_bit m u hmu v]; exact hv
    ext i; dsimp only [uOfL]; rw [dite_eq_left (huOfL_ne_top v)]
    by_cases hi : i = u
    · subst hi; simp [hbit]
    · simp [Fin.insertNth,  hi]
  have huOfL_lt (v : NonTop4) (hv : v.1 (dIdx5 m u hmu) = true) :
      Cube.weight (Fin.insertNth u true (uOfL v).1) < 4 := by
    rw [huOfL_ins v hv]; exact (lowerInitSub m v).2
  have huOfL_inj : ∀ v₁ ∈ F₀.vars, ∀ v₂ ∈ F₀.vars, uOfL v₁ = uOfL v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 := huOfL_ins v₁ (hF_bitu v₁ hv₁)
    have h2 := huOfL_ins v₂ (hF_bitu v₂ hv₂)
    rw [heq] at h1
    exact lowerInitSub_injective m (Subtype.ext (h1.symm.trans h2))
  -- Build a bijection `uOfL_bij : NonTop4 → NonTop4` agreeing with `uOfL` on `{v | v.1 (dIdx5 m u hmu) = true}`
  -- so `rename uOfL F₀` is irreducible!
  set Fm := rename (lowerInitSub m) F₀
  set xstar := lowerInitSub m vstar
  have hFm_irr : Irreducible Fm := irreducible_rename_of_injective (lowerInitSub_injective m) hF_irr
  have hFm_deg : Fm.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F₀) (lowerInitSub_injective m) vstar).le.trans (hF_deg vstar)
  have hxFm : xstar ∈ Fm.vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective m) F₀ vstar).mpr hvstar
  have hFm_bitu : ∀ w ∈ Fm.vars, w.1 u = true := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) F₀ hw)
    rw [lowerInitSub_bit m u hmu v]; exact hF_bitu v hv
  -- Enumerate the 3 remaining slots `(Finset.univ.erase u).erase m`!
  have hslots : ∃ (rs : Fin 3 → Fin 5) (es : Fin 3 → InitialVertex 4) (ss : Fin 3 → NonTop4),
      (∀ j : Fin 3, rs j ≠ u ∧ rs j ≠ m) ∧
      (∀ k : Fin 5, k ≠ u → k ≠ m → ∃ j : Fin 3, rs j = k) ∧
      (∀ j : Fin 3, (es j).1 u = false ∧ es j = lowerInitSub (rs j) (ss j) ∧
        ∀ k : Fin 5, k ≠ u → k ≠ rs j → (es j).1 k = true) := by
    rcases hm with rfl | rfl <;> rcases hu with rfl | rfl
    · exact ⟨![1, 2, 4], ![edgeY5 3 1 (by decide), edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)],
        ![w3Sub 2, w3Sub 2, w3Sub 3], by decide, by decide, by decide⟩
    · exact ⟨![1, 2, 3], ![edgeY5 4 1 (by decide), edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)],
        ![w3Sub 3, w3Sub 3, w3Sub 3], by decide, by decide, by decide⟩
    · exact ⟨![0, 2, 4], ![edgeY5 3 0 (by decide), edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)],
        ![w3Sub 2, w3Sub 2, w3Sub 3], by decide, by decide, by decide⟩
    · exact ⟨![0, 2, 3], ![edgeY5 4 0 (by decide), edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)],
        ![w3Sub 3, w3Sub 3, w3Sub 3], by decide, by decide, by decide⟩
  obtain ⟨rs, es, ss, hrs_ne, hrs_surj, hes_prop⟩ := hslots
  have hes_not_Fm (j : Fin 3) : es j ∉ Fm.vars := fun hm' ↦ by
    have hb := hFm_bitu (es j) hm'; rw [(hes_prop j).1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
  have hes_ne_xstar (j : Fin 3) : es j ≠ xstar := fun heq ↦ hes_not_Fm j (heq ▸ hxFm)
  set Fm₀ := evalZeroVar xstar Fm
  set Fm₁ := pderiv xstar Fm
  have hFm₁_ne : Fm₁ ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one hFm_deg h0 hxFm
  let H : MvPolynomial (InitialVertex 4) K :=
    Fm₁ *
    (∏ j : Fin 3, ratSubClear Fm₀ Fm₁ xstar ((lowerA4 (polyFn P) (rs j)).degreeOf xstar) (lowerA4 (polyFn P) (rs j))) *
    (∏ j : Fin 3, ratSubClear Fm₀ Fm₁ xstar
      ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf xstar)
      (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))))
  have hH_ne : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero hFm₁_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm (hLr (rs j) (hrs_ne j).2).1))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        ratSubClear_ne_zero_of_not_dvd hFm_irr hFm_deg hxFm ((hLr (rs j) (hrs_ne j).2).2 (ss j)))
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
      refine ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0))),
        fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
    have hinj : Set.InjOn f {t : K | t ∉ bad} := by
      intro t₁ ht₁ t₂ ht₂ heq
      have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
      dsimp only [f] at heq
      have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
        rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
      exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet)
    have hsub : f '' {t : K | t ∉ bad} ⊆ (p.roots.toFinset : Set K) := by
      rintro z ⟨t, ht, rfl⟩
      have hg := hgood t ht
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
    exact (((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj)
      ((Finset.finite_toSet p.roots.toFinset).subset hsub)
  let toUni (a : InitialData 4 K) (v : InitialVertex 4) (S : MvPolynomial (InitialVertex 4) K) : Polynomial K :=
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
  have hFm₀_upd (a : InitialData 4 K) (j : Fin 3) (t : K) : eval (update a (es j) t) Fm₀ = eval a Fm₀ :=
    eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_Fm j (vars_evalZeroVar_subset xstar Fm hw))
  have hFm₁_upd (a : InitialData 4 K) (j : Fin 3) (t : K) : eval (update a (es j) t) Fm₁ = eval a Fm₁ :=
    eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_Fm j (vars_pderiv_subset xstar Fm hw))
  set B0 := evalZeroVar (upSlot u m) (topBSub P)
  have hQ0_van (a : InitialData 4 K) (haH : eval a H ≠ 0) :
      eval (update (uProf P (update a xstar (-eval a Fm₀ / eval a Fm₁)) u) (upSlot u m) 0) B0 = 0 := by
    dsimp only [H] at haH; simp only [map_mul, map_prod] at haH
    have h1 := left_ne_zero_of_mul haH
    have hFm₁ : eval a Fm₁ ≠ 0 := left_ne_zero_of_mul h1
    set a' := update a xstar (-eval a Fm₀ / eval a Fm₁)
    have hA' : ∀ k : Fin 5, k ≠ u → k ≠ m → eval a' (lowerA4 (polyFn P) k) ≠ 0 := by
      intro k hku hkm
      obtain ⟨j, rfl⟩ := hrs_surj k hku hkm
      have hAj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) j (Finset.mem_univ j)
      rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl a hFm₁] at hAj; exact right_ne_zero_of_mul hAj
    obtain ⟨q, hq⟩ := hdvd_cl
    have hcl0 : eval a' (clearedUpperZero P u m (topBSub P)) = 0 := by
      rw [hq, map_mul, eval_ratSub_self hFm_deg a hFm₁, zero_mul]
    rw [eval_clearedUpperZero hmu.symm hBdeg a' hA'] at hcl0
    have hB_0 := (mul_eq_zero.mp hcl0).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun k hk ↦
        hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)
    rwa [show B0 = evalZeroVar (upSlot u m) (topBSub P) from rfl, eval_evalZeroVar, update_idem]
  have h1step (j : Fin 3) (b : InitialData 4 K) (hbH : eval b H ≠ 0) (S : MvPolynomial NonTop4 K)
      (hS : ∀ t : K, eval (update b (es j) t) H ≠ 0 →
        eval (update (uProf P (update (update b (es j) t) xstar
          (-eval (update b (es j) t) Fm₀ / eval (update b (es j) t) Fm₁)) u) (upSlot u m) 0) S = 0) (z : K) :
      eval (update (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) u) (upSlot u m) 0)
        (upSlot u (rs j)) z) S = 0 := by
    set b' := update b xstar (-eval b Fm₀ / eval b Fm₁)
    have hbH' := hbH; dsimp only [H] at hbH'; simp only [map_mul, map_prod] at hbH'
    have hbFm₁ : eval b Fm₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hbH')
    have hbWcl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbH') j (Finset.mem_univ j)
    rw [eval_ratSubClear Fm₀ Fm₁ xstar le_rfl b hbFm₁] at hbWcl
    have hbW_ne : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) ≠ 0 := right_ne_zero_of_mul hbWcl
    have he_eq : es j = lowerInitSub (rs j) (ss j) := (hes_prop j).2.1
    set α := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topASub P))
    set β := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topASub P))
    set γ := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topBSub P))
    set δ := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topBSub P))
    have hdet : α * δ - β * γ ≠ 0 := by
      have hWeq : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) = α * δ - β * γ := by
        rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
        have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j))) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
        have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j))) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
        simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
      rwa [← hWeq]
    let q : Polynomial K := toUni b (es j) H
    have hq_ne : q ≠ 0 := fun h0 ↦ hbH (by
      have hev := congrArg (Polynomial.eval (b (es j))) h0
      rw [Polynomial.eval_zero, hev_toUni, update_eq_self] at hev; exact hev)
    let p : Polynomial K :=
      aeval (fun w ↦ if w = upSlot u (rs j) then Polynomial.X
        else Polynomial.C (update (uProf P b' u) (upSlot u m) 0 w)) S
    have hev_p (zval : K) : p.eval zval =
        eval (update (update (uProf P b' u) (upSlot u m) 0) (upSlot u (rs j)) zval) S := by
      dsimp only [p]; clear hS
      induction S using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
        by_cases hw : w = upSlot u (rs j)
        · subst hw; simp
        · simp [hw]
    have hp0 : p = 0 := hmob p α β γ δ hdet q hq_ne fun t hqt _ ↦ by
      rw [hev_toUni] at hqt
      have hb't : update (update b (es j) t) xstar
          (-eval (update b (es j) t) Fm₀ / eval (update b (es j) t) Fm₁) = update b' (es j) t := by
        rw [hFm₀_upd b j t, hFm₁_upd b j t, update_comm (hes_ne_xstar j)]
      have hcomp : update b' (es j) t ∘ lowerInitSub (rs j) = update (b' ∘ lowerInitSub (rs j)) (ss j) t := by
        funext w
        by_cases hw : w = ss j
        · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
        · rw [comp_apply, update_of_ne (fun he ↦ hw (lowerInitSub_injective (rs j) (he.trans he_eq))),
            update_of_ne hw, comp_apply]
      have hAt : eval (update b' (es j) t) (lowerA4 (polyFn P) (rs j)) = α * t + β := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
        have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
        simp only [map_add, map_mul, eval_X, update_self] at h1
        have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topASub P)) = α :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (ss j)) hw)
        have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topASub P)) = β :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topASub P) hw)
        rw [h1, hpd, hez]; ring
      have hBt : eval (update b' (es j) t) (lowerB4 (polyFn P) (rs j)) = γ * t + δ := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
        have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
        simp only [map_add, map_mul, eval_X, update_self] at h1
        have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topBSub P)) = γ :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (ss j)) hw)
        have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topBSub P)) = δ :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topBSub P) hw)
        rw [h1, hpd, hez]; ring
      have hprof_eq : update (uProf P (update b' (es j) t) u) (upSlot u m) 0 =
          update (update (uProf P b' u) (upSlot u m) 0) (upSlot u (rs j)) (-(γ * t + δ) / (α * t + β)) := by
        funext w
        by_cases hwm : w = upSlot u m
        · subst hwm
          have hne : upSlot u m ≠ upSlot u (rs j) := fun heq ↦
            (hrs_ne j).2 (upSlot_injective u hmu.symm (hrs_ne j).1 heq).symm
          rw [update_self, update_of_ne hne, update_self]
        · rw [update_of_ne hwm, uProf_update_of_bit_false hMA b' u (es j) (hes_prop j).1 t w]
          by_cases hw : Cube.weight (Fin.insertNth u true w.1) < 4
          · rw [dite_eq_left hw]
            have hne : w ≠ upSlot u (rs j) := fun h1 ↦ not_lt_upSlot (hrs_ne j).1 (h1 ▸ hw)
            rw [update_of_ne hne, update_of_ne hwm]
          · rw [dite_eq_right hw]
            obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hw
            set k := missCoord (Fin.insertNth u true w.1)
            by_cases hkr : k = rs j
            · have hpk : (es j).1 k = false := by rw [hkr, he_eq]; exact lowerInitSub_bit_self (rs j) (ss j)
              rw [ite_eq_left hpk, heq, hkr, update_self]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
            · have hpk : (es j).1 k = true := (hes_prop j).2.2 k hku hkr
              rw [ite_eq_right (by rw [hpk]; exact (fun h ↦ Bool.noConfusion h))]
              have hne : w ≠ upSlot u (rs j) := fun h1 ↦ hkr (upSlot_injective u hku (hrs_ne j).1 (heq.symm.trans h1))
              rw [update_of_ne hne, update_of_ne hwm, heq, uProf_upSlot P b' hku]
      rw [hev_p, ← hprof_eq, ← hb't]; exact hS t hqt
    rw [← hev_p, hp0, Polynomial.eval_zero]
  have hsweep (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₀ z₁ z₂ : K) :
      eval (update (update (update (update (uProf P (update a xstar (-eval a Fm₀ / eval a Fm₁)) u)
        (upSlot u m) 0) (upSlot u (rs 0)) z₀) (upSlot u (rs 1)) z₁) (upSlot u (rs 2)) z₂) B0 = 0 := by
    have hstep2 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
        eval (update (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) u)
          (upSlot u m) 0) (upSlot u (rs 2)) z₂) B0 = 0 :=
      h1step 2 b hbH B0 (fun t htH ↦ hQ0_van (update b (es 2) t) htH) z₂
    let Q1 : MvPolynomial NonTop4 K := aeval (update X (upSlot u (rs 2)) (C z₂)) B0
    have hev_Q1 (f : NonTop4 → K) : eval f Q1 = eval (update f (upSlot u (rs 2)) z₂) B0 := by
      dsimp only [Q1]
      induction B0 using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = upSlot u (rs 2)
        · subst hw; simp
        · simp [hw]
    have hstep1 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
        eval (update (update (uProf P (update b xstar (-eval b Fm₀ / eval b Fm₁)) u)
          (upSlot u m) 0) (upSlot u (rs 1)) z₁) Q1 = 0 :=
      h1step 1 b hbH Q1 (fun t htH ↦ by rw [hev_Q1]; exact hstep2 (update b (es 1) t) htH) z₁
    let Q2 : MvPolynomial NonTop4 K := aeval (update X (upSlot u (rs 1)) (C z₁)) Q1
    have hev_Q2 (f : NonTop4 → K) : eval f Q2 = eval (update f (upSlot u (rs 1)) z₁) Q1 := by
      dsimp only [Q2]
      induction Q1 using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = upSlot u (rs 1)
        · subst hw; simp
        · simp [hw]
    have hstep0 := h1step 0 a haH Q2 (fun t htH ↦ by rw [hev_Q2]; exact hstep1 (update a (es 0) t) htH) z₀
    rw [hev_Q2, hev_Q1] at hstep0; exact hstep0
  -- Restrict `H` to `NonTop4` (`bit u = 1`) so `B0` vanishes on `{rename uOfL F₀ = 0}`!
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hH_ne
  let emb (f : NonTop4 → K) : InitialData 4 K := fun x ↦
    if hx : x.1 u = true then f ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
    else a₀ x
  let H_on_f : MvPolynomial NonTop4 K :=
    aeval (fun x : InitialVertex 4 ↦
      if hx : x.1 u = true then X ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
      else C (a₀ x)) H
  have hev_Hf (f : NonTop4 → K) : eval f H_on_f = eval (emb f) H := by
    dsimp only [H_on_f, emb]
    induction H using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | mul_X p₁ x hp₁ =>
      simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hx : x.1 u = true <;> simp [hx]
  have hHf_ne : H_on_f ≠ 0 := by
    intro h0
    let f₀ : NonTop4 → K := fun w ↦
      if hw : Cube.weight (Fin.insertNth u true w.1) < 4 then a₀ ⟨Fin.insertNth u true w.1, hw⟩ else 0
    have hev := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Hf] at hev
    have hemb : emb f₀ = a₀ := by
      funext x; dsimp only [emb, f₀]
      by_cases hx : x.1 u = true
      · rw [dite_eq_left hx]
        have hx_eq : Fin.insertNth u true (Fin.removeNth u x.1) = x.1 := insertNth_removeNth_of_eq u true x.1 hx
        have hlt : Cube.weight (Fin.insertNth u true (Fin.removeNth u x.1)) < 4 := by rw [hx_eq]; exact x.2
        rw [dite_eq_left hlt]; exact congrArg a₀ (Subtype.ext hx_eq)
      · rw [dite_eq_right hx]
    rw [hemb] at hev; exact ha₀ hev
  -- Lift `uOfL` on `F₀.vars` to a bijection `φ : NonTop4 → NonTop4` to get `hFu_irr`, `hwstar_Fu`, `hFu_deg`!
  set Fu := rename uOfL F₀
  set wstar := uOfL vstar
  have hex_bij : ∃ φ : NonTop4 → NonTop4, Injective φ ∧ ∀ v ∈ F₀.vars, uOfL v = φ v := by
    have hcard : (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).card =
        ((Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).image uOfL).card :=
      (Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ by
        have h1 := huOfL_ins v₁ (Finset.mem_filter.mp hv₁).2
        have h2 := huOfL_ins v₂ (Finset.mem_filter.mp hv₂).2
        rw [heq] at h1; exact lowerInitSub_injective m (Subtype.ext (h1.symm.trans h2))).symm
    have hcomp_card : (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) ≠ true).card =
        (Finset.univ \ (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).image uOfL).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), ← hcard]
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset NonTop4))
        (fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true)
      simp only [ne_eq]; omega
    let e := Finset.equivOfCardEq hcomp_card
    let φ : NonTop4 → NonTop4 := fun v ↦
      if hv : v.1 (dIdx5 m u hmu) = true then uOfL v
      else (e ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1
    refine ⟨φ, ?_, fun v hv ↦ by dsimp only [φ]; rw [dite_eq_left (hF_bitu v hv)]⟩
    intro v₁ v₂ heq
    by_cases h1 : v₁.1 (dIdx5 m u hmu) = true
    · by_cases h2 : v₂.1 (dIdx5 m u hmu) = true
      · dsimp only [φ] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
        have hi1 := huOfL_ins v₁ h1; have hi2 := huOfL_ins v₂ h2; rw [heq] at hi1
        exact lowerInitSub_injective m (Subtype.ext (hi1.symm.trans hi2))
      · exfalso; dsimp only [φ] at heq; rw [dite_eq_left h1, dite_eq_right h2] at heq
        have hm1 : uOfL v₁ ∈ (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).image uOfL :=
          Finset.mem_image.mpr ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
        have hm2 := (e ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).2
        rw [← heq] at hm2; exact (Finset.mem_sdiff.mp hm2).2 hm1
    · by_cases h2 : v₂.1 (dIdx5 m u hmu) = true
      · exfalso; dsimp only [φ] at heq; rw [dite_eq_right h1, dite_eq_left h2] at heq
        have hm2 : uOfL v₂ ∈ (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).image uOfL :=
          Finset.mem_image.mpr ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
        have hm1 := (e ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).2
        rw [heq] at hm1; exact (Finset.mem_sdiff.mp hm1).2 hm2
      · dsimp only [φ] at heq; rw [dite_eq_right h1, dite_eq_right h2] at heq
        exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  obtain ⟨φ, hφ_inj, hφ_eq⟩ := hex_bij
  have hFu_eq : Fu = rename φ F₀ := rename_eq_of_eq_on_vars hφ_eq
  have hFu_irr : Irreducible Fu := hFu_eq ▸ irreducible_rename_of_injective hφ_inj hF_irr
  have hwstar_Fu : wstar ∈ Fu.vars := by
    rw [hFu_eq, show wstar = φ vstar from hφ_eq vstar hvstar]
    exact (mem_vars_rename_of_injective hφ_inj F₀ vstar).mpr hvstar
  have hFu_deg : Fu.degreeOf wstar ≤ 1 := by
    rw [hFu_eq, show wstar = φ vstar from hφ_eq vstar hvstar]
    exact (degreeOf_rename_of_injective (p := F₀) hφ_inj vstar).le.trans (hF_deg vstar)
  have hFu_eval (f : NonTop4 → K) : eval (emb f) Fm = eval f Fu := by
    rw [eval_rename, eval_rename]
    refine eval_congr_vars fun v hv ↦ ?_
    simp only [comp_apply, emb]
    have hbit : (lowerInitSub m v).1 u = true := by rw [lowerInitSub_bit m u hmu v]; exact hF_bitu v hv
    rw [dite_eq_left hbit]; dsimp only [uOfL]; rw [dite_eq_left (huOfL_ne_top v)]
  have hemb_upd (f : NonTop4 → K) (t : K) : update (emb f) xstar t = emb (update f wstar t) := by
    funext x; dsimp only [emb]
    by_cases hx : x = xstar
    · subst hx
      have hbit : xstar.1 u = true := hFm_bitu xstar hxFm
      rw [update_self, dite_eq_left hbit]; dsimp only [wstar, uOfL]; rw [dite_eq_left (huOfL_ne_top vstar), update_self]
    · rw [update_of_ne hx]
      by_cases hbit : x.1 u = true
      · rw [dite_eq_left hbit, dite_eq_left hbit]
        have hne : (⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩ : NonTop4) ≠ wstar := fun h1 ↦ hx (Subtype.ext (by
            have h2 := congrArg (fun z : NonTop4 ↦ Fin.insertNth (α := fun _ ↦ Bool) u true z.1) h1
            rw [huOfL_ins vstar (hF_bitu vstar hvstar)] at h2
            rw [← h2]; ext i; by_cases hi : i = u
            · subst hi; simp [hbit]
            · simp [Fin.insertNth,  hi]))
        rw [update_of_ne hne]
      · rw [dite_eq_right hbit, dite_eq_right hbit]
  -- `xstar ∉ H.vars`, so `wstar ∉ H_on_f.vars`, so `¬ Fu ∣ H_on_f`!
  have hFu_nd_Hf : ¬ Fu ∣ H_on_f := by
    have hx_not_rat (S : MvPolynomial (InitialVertex 4) K) (d : ℕ) :
        xstar ∉ (ratSubClear Fm₀ Fm₁ xstar d S).vars := fun hm ↦ by
      have hx0 : xstar ∉ Fm₀.vars := notMem_vars_evalZeroVar xstar Fm
      have hx1 : xstar ∉ Fm₁.vars := notMem_vars_pderiv_of_degreeOf_le_one hFm_deg
      unfold ratSubClear at hm
      have h1 := vars_sum_subset _ _ hm
      rw [Finset.mem_biUnion] at h1
      obtain ⟨k, _, hk⟩ := h1
      rcases Finset.mem_union.mp (vars_mul _ _ hk) with hL | hR
      · rcases Finset.mem_union.mp (vars_mul _ _ hL) with hL1 | hL2
        · rcases Finset.mem_union.mp (vars_mul _ _ hL1) with hC | hF0
          · rw [vars_C] at hC; exact Finset.notMem_empty _ hC
          · exact hx0 (vars_neg Fm₀ ▸ vars_pow _ _ hF0)
        · exact hx1 (vars_pow _ _ hL2)
      · have hp := vars_prod _ hR
        rw [Finset.mem_biUnion] at hp
        obtain ⟨w, hw, hwx⟩ := hp
        have hx := vars_pow _ _ hwx
        rw [vars_X, Finset.mem_singleton] at hx
        exact (Finset.ne_of_mem_erase hw) hx.symm
    have hx_not_H : xstar ∉ H.vars := fun hm ↦ by
      rcases Finset.mem_union.mp (vars_mul _ _ hm) with hL | hR
      · rcases Finset.mem_union.mp (vars_mul _ _ hL) with h1 | h2
        · exact notMem_vars_pderiv_of_degreeOf_le_one hFm_deg h1
        · have hp := vars_prod _ h2; rw [Finset.mem_biUnion] at hp
          obtain ⟨j, _, hj⟩ := hp; exact hx_not_rat _ _ hj
      · have hp := vars_prod _ hR; rw [Finset.mem_biUnion] at hp
        obtain ⟨j, _, hj⟩ := hp; exact hx_not_rat _ _ hj
    have hw_not_Hf : wstar ∉ H_on_f.vars := fun hm ↦ by
      have h1 := vars_aeval _ H hm; rw [Finset.mem_biUnion] at h1
      obtain ⟨x, hxH, hwx⟩ := h1
      by_cases hx : x.1 u = true
      · rw [dite_eq_left hx, vars_X, Finset.mem_singleton] at hwx
        have hxeq : x = xstar := Subtype.ext (by
          have h2 := congrArg (fun z : NonTop4 ↦ Fin.insertNth (α := fun _ ↦ Bool) u true z.1) hwx
          rw [huOfL_ins vstar (hF_bitu vstar hvstar)] at h2
          rw [h2]; ext i; by_cases hi : i = u
          · subst hi; simp [hx]
          · simp [Fin.insertNth,  hi])
        exact hx_not_H (hxeq ▸ hxH)
      · rw [dite_eq_right hx, vars_C] at hwx; exact Finset.notMem_empty _ hwx
    intro hdvd; exact notMem_vars_of_dvd hHf_ne hdvd hw_not_Hf hwstar_Fu
  -- Finally apply `dvd_of_eval_ratSub_eq_zero` to get `Fu ∣ B0`!
  refine dvd_of_eval_ratSub_eq_zero_nd hFu_irr hFu_deg hwstar_Fu hFu_nd_Hf fun f hFu₁ hHf' ↦ ?_
  have hF0_eq : eval f (evalZeroVar wstar Fu) = eval (emb f) Fm₀ := by
    rw [eval_evalZeroVar, ← hFu_eval, ← hemb_upd, eval_evalZeroVar]
  have hF1_eq : eval f (pderiv wstar Fu) = eval (emb f) Fm₁ := by
    have hdec1 := congrArg (MvPolynomial.eval (update f wstar 1)) (eq_X_mul_pderiv_add_evalZeroVar hFu_deg)
    have hdec0 := congrArg (MvPolynomial.eval (update f wstar 0)) (eq_X_mul_pderiv_add_evalZeroVar hFu_deg)
    simp only [map_add, map_mul, eval_X, update_self, one_mul, zero_mul, zero_add] at hdec1 hdec0
    have hc1 : eval (update f wstar 1) (pderiv wstar Fu) = eval f (pderiv wstar Fu) :=
      eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one hFu_deg hw)
    have hc0 : eval (update f wstar 1) (evalZeroVar wstar Fu) = eval (update f wstar 0) (evalZeroVar wstar Fu) :=
      eval_congr_vars fun w hw ↦ by
        have hne : w ≠ wstar := fun h_u ↦ notMem_vars_evalZeroVar wstar Fu (h_u ▸ hw)
        rw [update_of_ne hne, update_of_ne hne]
    rw [hc1, hc0] at hdec1
    have hm1 := congrArg (MvPolynomial.eval (update (emb f) xstar 1)) (eq_X_mul_pderiv_add_evalZeroVar hFm_deg)
    have hm0 := congrArg (MvPolynomial.eval (update (emb f) xstar 0)) (eq_X_mul_pderiv_add_evalZeroVar hFm_deg)
    simp only [map_add, map_mul, eval_X, update_self, one_mul, zero_mul, zero_add] at hm1 hm0
    have hmc1 : eval (update (emb f) xstar 1) Fm₁ = eval (emb f) Fm₁ :=
      eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one hFm_deg hw)
    have hmc0 : eval (update (emb f) xstar 1) Fm₀ = eval (update (emb f) xstar 0) Fm₀ :=
      eval_congr_vars fun w hw ↦ by
        have hne : w ≠ xstar := fun h_u ↦ notMem_vars_evalZeroVar xstar Fm (by dsimp only [Fm₀] at hw; exact h_u ▸ hw)
        rw [update_of_ne hne, update_of_ne hne]
    dsimp only [Fm₁, Fm₀] at hmc1 hmc0; rw [hmc1, hmc0] at hm1
    conv at hm1 => lhs; rw [hemb_upd, hFu_eval]
    conv at hm0 => lhs; rw [hemb_upd, hFu_eval]
    dsimp only [Fm₁]; linear_combination -(hdec1 - hdec0) + (hm1 - hm0)
  set t := -eval f (evalZeroVar wstar Fu) / eval f (pderiv wstar Fu)
  have ht_eq : t = -eval (emb f) Fm₀ / eval (emb f) Fm₁ := by dsimp only [t]; rw [hF0_eq, hF1_eq]
  have hH_ne_f : eval (emb (update f wstar t)) H ≠ 0 := by rwa [← hev_Hf]
  have hsw := hsweep (emb (update f wstar t)) hH_ne_f
    ((update f wstar t) (upSlot u (rs 0))) ((update f wstar t) (upSlot u (rs 1)))
    ((update f wstar t) (upSlot u (rs 2)))
  -- Notice `eval (emb (update f wstar t)) Fm₀ = eval (emb f) Fm₀` and `Fm₁` too!
  have hval_eq : update (emb (update f wstar t)) xstar
      (-eval (emb (update f wstar t)) Fm₀ / eval (emb (update f wstar t)) Fm₁) =
      emb (update f wstar t) := by
    have h0 : eval (emb (update f wstar t)) Fm₀ = eval (emb f) Fm₀ := by
      rw [← hemb_upd]; exact eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar xstar Fm hw)
    have h1 : eval (emb (update f wstar t)) Fm₁ = eval (emb f) Fm₁ := by
      rw [← hemb_upd]; exact eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one hFm_deg hw)
    rw [h0, h1, ← ht_eq, ← hemb_upd, update_idem]
  rw [hval_eq] at hsw
  have hcongr : eval (update f wstar t) B0 =
      eval (update (update (update (update (uProf P (emb (update f wstar t)) u) (upSlot u m) 0)
        (upSlot u (rs 0)) (update f wstar t (upSlot u (rs 0))))
        (upSlot u (rs 1)) (update f wstar t (upSlot u (rs 1))))
        (upSlot u (rs 2)) (update f wstar t (upSlot u (rs 2)))) B0 := by
    refine eval_congr_vars fun w hw ↦ ?_
    have hwm : w ≠ upSlot u m := fun h1 ↦ notMem_vars_evalZeroVar (upSlot u m) _ (h1 ▸ hw)
    by_cases hwr2 : w = upSlot u (rs 2)
    · subst hwr2; rw [update_self]
    · rw [update_of_ne hwr2]
      by_cases hwr1 : w = upSlot u (rs 1)
      · subst hwr1; rw [update_self]
      · rw [update_of_ne hwr1]
        by_cases hwr0 : w = upSlot u (rs 0)
        · subst hwr0; rw [update_self]
        · rw [update_of_ne hwr0, update_of_ne hwm]
          have hlt : Cube.weight (Fin.insertNth u true w.1) < 4 := by
            by_contra hnot
            obtain ⟨heq, hku⟩ := eq_upSlot_of_not_lt u w hnot
            set k := missCoord (Fin.insertNth u true w.1)
            by_cases hkm : k = m
            · exact hwm (heq.trans (hkm ▸ rfl))
            · obtain ⟨j, hj⟩ := hrs_surj k hku hkm
              fin_cases j
              · exact hwr0 (heq.trans (hj.symm ▸ rfl))
              · exact hwr1 (heq.trans (hj.symm ▸ rfl))
              · exact hwr2 (heq.trans (hj.symm ▸ rfl))
          rw [uProf_of_lt P _ u w hlt]
          dsimp only [emb]
          rw [dite_eq_left (v5_insertNth_same u true w.1)]
          exact (congrArg (update f wstar t) (Subtype.ext (v5_removeNth_insertNth u true w.1))).symm
  rw [hcongr, hsw]


set_option maxHeartbeats 800000 in
/-- **Master Section 4 theorem:** whenever `A|_{y₀=y₁=0} = 0` AND `B|_{y₀=y₁=0} = 0`,
`P` unconditionally lies in **Branch `(II')`**! -/
theorem branchII'_of_y0_y1_both_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hA01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0)
    (hB01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0) :
    IsBranchII' P := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  by_cases hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0
  · have hB0_ne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0 := fun hB0 ↦ by
      have hXA : X (w3Sub 0) ∣ topASub P := ⟨pderiv (w3Sub 0) (topASub P), by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0)); rwa [hA0, add_zero] at h1⟩
      have hXB : X (w3Sub 0) ∣ topBSub P := ⟨pderiv (w3Sub 0) (topBSub P), by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0)); rwa [hB0, add_zero] at h1⟩
      have hu := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (w3Sub 0)) hXA hXB
      obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
      have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
      simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
      exact zero_ne_one h01
    exact isBranchII'_of_const_solve_y0 hMA (Or.inr ⟨hA0, hB0_ne⟩)
  by_cases hB0 : evalZeroVar (w3Sub 0) (topBSub P) = 0
  · exact isBranchII'_of_const_solve_y0 hMA (Or.inl ⟨hA0, 0, by simp [hB0]⟩)
  by_cases hBy1 : evalZeroVar (w3Sub 1) (topBSub P) = 0
  · exact branchII'_of_y1_dvd_B_and_A01_zero h hAs1 hBs1 hA01 hBy1
  -- Subcase 4b: `A|_{y₀=0} ≠ 0`, `B|_{y₀=0} ≠ 0`, `B|_{y₁=0} ≠ 0`, `A|_{y₀=y₁=0} = B|_{y₀=y₁=0} = 0`!
  -- First record `W_{y₁}|_{y₀=0} = 0` and `W_{y₀}|_{y₁=0} = 0`!
  have hW1_y0 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 := by
    have hA_fac : evalZeroVar (w3Sub 0) (topASub P) = X (w3Sub 1) * pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P)) := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le' (w3Sub 0) (w3Sub 1) _).trans (hAdeg (w3Sub 1)))
      rwa [evalZeroVar_comm' (w3Sub 1) (w3Sub 0), hA01, add_zero] at h1
    have hB_fac : evalZeroVar (w3Sub 0) (topBSub P) = X (w3Sub 1) * pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topBSub P)) := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le' (w3Sub 0) (w3Sub 1) _).trans (hBdeg (w3Sub 1)))
      rwa [evalZeroVar_comm' (w3Sub 1) (w3Sub 0), hB01, add_zero] at h1
    unfold wronskianSub
    rw [map_sub, map_mul, map_mul,
      evalZeroVar_pderiv' (by decide : w3Sub 0 ≠ w3Sub 1) (hAdeg (w3Sub 1)),
      evalZeroVar_pderiv' (by decide : w3Sub 0 ≠ w3Sub 1) (hBdeg (w3Sub 1))]
    set pA := pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))
    set pB := pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topBSub P))
    rw [hA_fac, hB_fac]
    ring
  have hW0_y1 : evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 0)) = 0 := by
    have hA_fac : evalZeroVar (w3Sub 1) (topASub P) = X (w3Sub 0) * pderiv (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le' (w3Sub 1) (w3Sub 0) _).trans (hAdeg (w3Sub 0)))
      rwa [hA01, add_zero] at h1
    have hB_fac : evalZeroVar (w3Sub 1) (topBSub P) = X (w3Sub 0) * pderiv (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le' (w3Sub 1) (w3Sub 0) _).trans (hBdeg (w3Sub 0)))
      rwa [hB01, add_zero] at h1
    unfold wronskianSub
    rw [map_sub, map_mul, map_mul,
      evalZeroVar_pderiv' (by decide : w3Sub 1 ≠ w3Sub 0) (hAdeg (w3Sub 0)),
      evalZeroVar_pderiv' (by decide : w3Sub 1 ≠ w3Sub 0) (hBdeg (w3Sub 0))]
    set pA := pderiv (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P))
    set pB := pderiv (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P))
    rw [hA_fac, hB_fac]
    ring
  -- Pick irreducible `F₀ ∣ B` with `w3Sub 0 ∈ F₀.vars`; deduce `w3Sub 1 ∈ F₀.vars` and `F₀|_{y₀=y₁=0} = 0`!
  have hy0_B : w3Sub 0 ∈ (topBSub P).vars := by
    by_contra hnot; apply hBy1
    rw [← evalZeroVar_eq_self_of_notMem_vars hnot, evalZeroVar_comm' (w3Sub 1) (w3Sub 0)]; exact hB01
  obtain ⟨F₀, hF_irr, hF_dvd, hy0_F⟩ := exists_irred_dvd_mem_vars hBne hy0_B
  obtain ⟨Q, hBQ⟩ := hF_dvd
  have hdisj := multiaffine_factor_disjoint_vars hBne hBdeg hBQ
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hBQ ▸ hBne)
  have hy0_not_Q : w3Sub 0 ∉ Q.vars := hdisj.2.2 (w3Sub 0) hy0_F
  have hQy1_ne : evalZeroVar (w3Sub 1) Q ≠ 0 := fun h0 ↦ hBy1 (by rw [hBQ, map_mul, h0, mul_zero])
  have hF01_zero : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) F₀) = 0 := by
    have h1 := congrArg (fun S ↦ evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) S)) hBQ
    rw [hB01, map_mul, map_mul, evalZeroVar_eq_self_of_notMem_vars
      (fun hm ↦ hy0_not_Q (vars_evalZeroVar_subset (w3Sub 1) Q hm))] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hQy1_ne
  have hy1_F : w3Sub 1 ∈ F₀.vars := by
    by_contra hnot; apply hB0
    have hF0 : evalZeroVar (w3Sub 0) F₀ = 0 := by
      rw [← evalZeroVar_eq_self_of_notMem_vars hnot]; exact hF01_zero
    rw [hBQ, map_mul, hF0, zero_mul]
  have hy1_not_Q : w3Sub 1 ∉ Q.vars := hdisj.2.2 (w3Sub 1) hy1_F
  -- Since `y₀ = 1110, y₁ = 1101 ∈ F₀.vars`: for `m ∈ {0, 1}` and EVERY `r ≠ m`, `L_r` is 100% unkilled by `F₀(L_m)`!
  have hnd_L (m : Fin 5) (hm : m = 0 ∨ m = 1) (r : Fin 5) (hrm : r ≠ m) :
      ¬ rename (lowerInitSub m) F₀ ∣ lowerA4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub m) F₀ ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    have hex : ∃ v ∈ F₀.vars, v.1 (dIdx5 m r hrm) = true := by
      have h0 : ∀ (m' r' : Fin 5) (h' : r' ≠ m'), (m' = 0 ∨ m' = 1) →
          (w3Sub 0).1 (dIdx5 m' r' h') = true ∨ (w3Sub 1).1 (dIdx5 m' r' h') = true := by decide
      rcases h0 m r hrm hm with h0t | h1t
      · exact ⟨w3Sub 0, hy0_F, h0t⟩
      · exact ⟨w3Sub 1, hy1_F, h1t⟩
    refine ⟨?_, fun s ↦ not_dvd_lower_of_exists_bit_true hrm hex
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    rw [lowerA4_eq_rename_topASub hMA]
    exact not_dvd_lower_of_exists_bit_true hrm hex (topASub_ne_zero' h)
  -- On `m = 0`: `U₂` is unconditionally nondegenerate (`y₁.1 1 = false` and `B|_{y₀=0} ≠ 0`)!
  have hU2_nd_m0 : ¬ rename (lowerInitSub 0) F₀ ∣ clearedUpperZero P 2 0 (topBSub P) :=
    not_dvd_clearedUpperZero_on_F h hF_irr ⟨Q, hBQ⟩ (by decide : (2 : Fin 5) ≠ 0) hy1_F (by decide)
      (fun r hr0 _ ↦ ⟨(hnd_L 0 (Or.inl rfl) r hr0).1, fun _ ↦ (hnd_L 0 (Or.inl rfl) r hr0).2 _⟩)
      hBdeg (by simpa [show upSlot 2 0 = w3Sub 0 by decide] using hB0)
  -- Split on whether `U₄` is nondegenerate on `m = 0`!
  by_cases hU4_nd_m0 : ¬ rename (lowerInitSub 0) F₀ ∣ clearedUpperZero P 4 0 (topASub P) ∨
      ¬ rename (lowerInitSub 0) F₀ ∣ clearedUpperZero P 4 0 (topBSub P)
  · -- Sub-branch 4b-1: `U₄` nondeg on `m = 0` → `W_{y₃}|_{y₀=0} = 0` → `W_{y₂}|_{y₀=0} = 0` → `branchII'_of_w3_zero_on_y0_and_F`!
    have hW3_y0 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr ⟨Q, hBQ⟩ (m := 0) (i₀ := 4) (u := 1) (r_tgt := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 1 4 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hy0_F (by decide) (hnd_L 0 (Or.inl rfl)) hU4_nd_m0
        (fun r hr0 hr4 hpr ↦ by
          have hr1 : r = 1 := by revert r hr0 hr4 hpr; decide
          subst hr1; simpa [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 1 = w3Sub 1 by decide] using hW1_y0)
        (fun r hr0 hr1 hr4 hpr ↦ by exfalso; revert r hr0 hr1 hr4 hpr; decide)
      simpa [show upSlot 1 0 = w3Sub 0 by decide, show upSlot 1 4 = w3Sub 3 by decide] using h0
    have hW2_y0 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr ⟨Q, hBQ⟩ (m := 0) (i₀ := 4) (u := 1) (r_tgt := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (w2Init 0 2 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hy0_F (by decide) (hnd_L 0 (Or.inl rfl)) hU4_nd_m0
        (fun r hr0 hr4 hpr ↦ by
          have hr13 : r = 1 ∨ r = 3 := by revert r hr0 hr4 hpr; decide
          rcases hr13 with rfl | rfl
          · simpa [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 1 = w3Sub 1 by decide] using hW1_y0
          · simpa [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 3 = w3Sub 3 by decide] using hW3_y0)
        (fun r hr0 hr1 hr3 hpr ↦ by
          have hr4 : r = 4 := by revert r hr0 hr1 hr3 hpr; decide
          subst hr4; simpa [show upSlot 1 0 = w3Sub 0 by decide, show upSlot 1 4 = w3Sub 3 by decide] using hW3_y0)
      simpa [show upSlot 1 0 = w3Sub 0 by decide, show upSlot 1 3 = w3Sub 2 by decide] using h0
    exact branchII'_of_w3_zero_on_y0_and_F h hAs1 hBs1 hW1_y0 hW2_y0 hW3_y0 hF_irr ⟨Q, hBQ⟩
      hy0_F (by decide) (fun r hr0 ↦ (hnd_L 0 (Or.inl rfl) r hr0).1)
      (fun r hr0 _ _ ↦ (hnd_L 0 (Or.inl rfl) r hr0).2 _) (Or.inr hU2_nd_m0) (Or.inr rfl) hU4_nd_m0
  · -- Sub-branch 4b-2: `U₄` is degenerate on `m = 0` ⇒ `F₀^{0, 4} ∣ Q`, forcing BOTH `U₃` AND `U₄`
    -- nondegenerate on `m = 1`!
    push Not at hU4_nd_m0
    have hF_bit3 : ∀ v ∈ F₀.vars, v.1 3 = true := fun v hv ↦ by
      by_contra hnot
      have hbf : v.1 (dIdx5 0 4 (by decide)) = false := by
        rw [show dIdx5 0 4 (by decide) = (3 : Fin 4) by decide]; revert hnot; cases v.1 3 <;> simp
      exact not_dvd_clearedUpperZero_on_F h hF_irr ⟨Q, hBQ⟩ (by decide : (4 : Fin 5) ≠ 0) hv hbf
        (fun r hr0 _ ↦ ⟨(hnd_L 0 (Or.inl rfl) r hr0).1, fun _ ↦ (hnd_L 0 (Or.inl rfl) r hr0).2 _⟩)
        hBdeg (by simpa [show upSlot 4 0 = w3Sub 0 by decide] using hB0) hU4_nd_m0.2
    -- Deduce `F₀^{0, 4} ∣ Q` (irreducible, `w₂₃ ∈ vars`, ALL vars have `bit 0 = false`)!
    let u04 : NonTop4 → NonTop4 := fun v ↦
      if ht : Fin.removeNth 4 (lowerInitSub 0 v).1 ≠ top4V then ⟨Fin.removeNth 4 (lowerInitSub 0 v).1, ht⟩ else w0Sub
    have hd04_B0 : rename u04 F₀ ∣ evalZeroVar (w3Sub 0) (topBSub P) := by
      have h0 := irred_rename_dvd_evalZeroVar_of_dvd_clearedUpperZero h (m := 0) (u := 4) (Or.inl rfl) (Or.inr rfl)
        hF_irr ⟨Q, hBQ⟩ hy0_F (by simpa [show dIdx5 0 4 (by decide) = (3 : Fin 4) by decide] using hF_bit3)
        (hnd_L 0 (Or.inl rfl)) hU4_nd_m0.2
      rwa [show upSlot 4 0 = w3Sub 0 by decide] at h0
    -- Helper: prove `F₀^{m, u} ∣ Q` and get `w₂₃ ∈ (F₀^{m, u}).vars`, `uOfL y₁ ∈ (F₀^{m, u}).vars`!
    have hfactor_Q (m u : Fin 5) (hm : m = 0 ∨ m = 1) (hu : u = 3 ∨ u = 4)
        (hF_bu : ∀ v ∈ F₀.vars, v.1 (dIdx5 m u (by rcases hm with rfl | rfl <;> rcases hu with rfl | rfl <;> decide)) = true)
        (hd_cl : rename (lowerInitSub m) F₀ ∣ clearedUpperZero P u m (topBSub P)) :
        let uOfL : NonTop4 → NonTop4 := fun v ↦
          if ht : Fin.removeNth u (lowerInitSub m v).1 ≠ top4V then ⟨Fin.removeNth u (lowerInitSub m v).1, ht⟩ else w0Sub
        Irreducible (rename uOfL F₀) ∧ rename uOfL F₀ ∣ Q ∧
          w2Sub 2 3 (by decide) ∈ (rename uOfL F₀).vars ∧
          uOfL (w3Sub 1) ∈ (rename uOfL F₀).vars ∧
          ∀ w ∈ (rename uOfL F₀).vars, ∃ v ∈ F₀.vars, uOfL v = w := by
      have hmu : u ≠ m := by rcases hm with rfl | rfl <;> rcases hu with rfl | rfl <;> decide
      let uOfL : NonTop4 → NonTop4 := fun v ↦
        if ht : Fin.removeNth u (lowerInitSub m v).1 ≠ top4V then ⟨Fin.removeNth u (lowerInitSub m v).1, ht⟩ else w0Sub
      have hne_top (v : NonTop4) : Fin.removeNth u (lowerInitSub m v).1 ≠ top4V := by
        rcases hm with rfl | rfl <;> rcases hu with rfl | rfl <;> revert v <;> decide
      have hins (v : NonTop4) (hv : v.1 (dIdx5 m u hmu) = true) :
          Fin.insertNth u true (uOfL v).1 = (lowerInitSub m v).1 := by
        have hbit : (lowerInitSub m v).1 u = true := by rw [lowerInitSub_bit m u hmu v]; exact hv
        ext i; dsimp only [uOfL]; rw [dite_eq_left (hne_top v)]
        by_cases hi : i = u
        · subst hi; simp [hbit]
        · simp [Fin.insertNth,  hi]
      have hcard : (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).card =
          ((Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).image uOfL).card :=
        (Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦ by
          have h1 := hins v₁ (Finset.mem_filter.mp hv₁).2
          have h2 := hins v₂ (Finset.mem_filter.mp hv₂).2
          rw [heq] at h1; exact lowerInitSub_injective m (Subtype.ext (h1.symm.trans h2))).symm
      have hcomp_card : (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) ≠ true).card =
          (Finset.univ \ (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).image uOfL).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), ← hcard]
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset NonTop4))
          (fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true)
        simp only [ne_eq]; omega
      let e := Finset.equivOfCardEq hcomp_card
      let φ : NonTop4 → NonTop4 := fun v ↦
        if hv : v.1 (dIdx5 m u hmu) = true then uOfL v
        else (e ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1
      have hφ_inj : Injective φ := by
        intro v₁ v₂ heq
        by_cases h1 : v₁.1 (dIdx5 m u hmu) = true
        · by_cases h2 : v₂.1 (dIdx5 m u hmu) = true
          · dsimp only [φ] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
            have hi1 := hins v₁ h1; have hi2 := hins v₂ h2; rw [heq] at hi1
            exact lowerInitSub_injective m (Subtype.ext (hi1.symm.trans hi2))
          · exfalso; dsimp only [φ] at heq; rw [dite_eq_left h1, dite_eq_right h2] at heq
            have hm1 : uOfL v₁ ∈ (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).image uOfL :=
              Finset.mem_image.mpr ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
            have hm2 := (e ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).2
            rw [← heq] at hm2; exact (Finset.mem_sdiff.mp hm2).2 hm1
        · by_cases h2 : v₂.1 (dIdx5 m u hmu) = true
          · exfalso; dsimp only [φ] at heq; rw [dite_eq_right h1, dite_eq_left h2] at heq
            have hm2 : uOfL v₂ ∈ (Finset.univ.filter fun v : NonTop4 ↦ v.1 (dIdx5 m u hmu) = true).image uOfL :=
              Finset.mem_image.mpr ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
            have hm1 := (e ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).2
            rw [heq] at hm1; exact (Finset.mem_sdiff.mp hm1).2 hm2
          · dsimp only [φ] at heq; rw [dite_eq_right h1, dite_eq_right h2] at heq
            exact congrArg Subtype.val (e.injective (Subtype.ext heq))
      have hFu_eq : rename uOfL F₀ = rename φ F₀ := rename_eq_of_eq_on_vars fun v hv ↦ by
        dsimp only [φ]; rw [dite_eq_left (hF_bu v hv)]
      have hFu_irr : Irreducible (rename uOfL F₀) := hFu_eq ▸ irreducible_rename_of_injective hφ_inj hF_irr
      have hFu_prime : Prime (rename uOfL F₀) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hFu_irr
      have hd_B := irred_rename_dvd_evalZeroVar_of_dvd_clearedUpperZero h hm hu hF_irr ⟨Q, hBQ⟩ hy0_F hF_bu (hnd_L m hm) hd_cl
      have hQ_fix : evalZeroVar (upSlot u m) Q = Q := by
        apply evalZeroVar_eq_self_of_notMem_vars
        rcases hm with rfl | rfl <;> rcases hu with rfl | rfl
        · simpa [show upSlot 3 0 = w3Sub 0 by decide] using hy0_not_Q
        · simpa [show upSlot 4 0 = w3Sub 0 by decide] using hy0_not_Q
        · simpa [show upSlot 3 1 = w3Sub 1 by decide] using hy1_not_Q
        · simpa [show upSlot 4 1 = w3Sub 1 by decide] using hy1_not_Q
      rw [hBQ, map_mul, hQ_fix] at hd_B
      -- `rename uOfL F₀ ∤ evalZeroVar (upSlot u m) F₀` by variable count (`card` strictly larger than `F₀.vars.card - 1`)!
      have hFu_nd_F : ¬ rename uOfL F₀ ∣ evalZeroVar (upSlot u m) F₀ := by
        intro hdF
        have hF_ez_ne : evalZeroVar (upSlot u m) F₀ ≠ 0 := fun h0 ↦ by
          rcases hm with rfl | rfl <;> rcases hu with rfl | rfl
          · exact hB0 (by rw [hBQ, map_mul, show w3Sub 0 = upSlot 3 0 by decide, h0, zero_mul])
          · exact hB0 (by rw [hBQ, map_mul, show w3Sub 0 = upSlot 4 0 by decide, h0, zero_mul])
          · exact hBy1 (by rw [hBQ, map_mul, show w3Sub 1 = upSlot 3 1 by decide, h0, zero_mul])
          · exact hBy1 (by rw [hBQ, map_mul, show w3Sub 1 = upSlot 4 1 by decide, h0, zero_mul])
        have hsub : (rename uOfL F₀).vars ⊆ (evalZeroVar (upSlot u m) F₀).vars := fun w hw ↦ by
          by_contra hn; exact notMem_vars_of_dvd hF_ez_ne hdF hn hw
        have hcard_Fu : (rename uOfL F₀).vars.card = F₀.vars.card := by
          rw [hFu_eq]
          have heq : (rename φ F₀).vars = F₀.vars.image φ := by
            ext w; constructor
            · intro hw; exact vars_rename φ F₀ hw
            · intro hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
              exact (mem_vars_rename_of_injective hφ_inj F₀ v).mpr hv
          rw [heq, Finset.card_image_of_injective _ hφ_inj]
        have hssub : (evalZeroVar (upSlot u m) F₀).vars ⊂ F₀.vars := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨vars_evalZeroVar_subset _ F₀, fun heq ↦ ?_⟩
          have hmem : upSlot u m ∈ F₀.vars := by
            rcases hm with rfl | rfl <;> rcases hu with rfl | rfl
            · simpa [show upSlot 3 0 = w3Sub 0 by decide] using hy0_F
            · simpa [show upSlot 4 0 = w3Sub 0 by decide] using hy0_F
            · simpa [show upSlot 3 1 = w3Sub 1 by decide] using hy1_F
            · simpa [show upSlot 4 1 = w3Sub 1 by decide] using hy1_F
          exact notMem_vars_evalZeroVar (upSlot u m) F₀ (heq ▸ hmem)
        have hlt := Finset.card_lt_card hssub
        have hle := Finset.card_le_card hsub
        omega
      have hdQ : rename uOfL F₀ ∣ Q := (hFu_prime.dvd_or_dvd hd_B).resolve_left hFu_nd_F
      have hw23_in : w2Sub 2 3 (by decide) ∈ (rename uOfL F₀).vars := by
        have hmap0 : uOfL (w3Sub 0) = w2Sub 2 3 (by decide) := by
          rcases hm with rfl | rfl <;> rcases hu with rfl | rfl <;> decide
        rw [hFu_eq, ← hmap0, show uOfL (w3Sub 0) = φ (w3Sub 0) by dsimp only [φ]; rw [dite_eq_left (hF_bu _ hy0_F)]]
        exact (mem_vars_rename_of_injective hφ_inj F₀ (w3Sub 0)).mpr hy0_F
      have hy1_in : uOfL (w3Sub 1) ∈ (rename uOfL F₀).vars := by
        rw [hFu_eq, show uOfL (w3Sub 1) = φ (w3Sub 1) by dsimp only [φ]; rw [dite_eq_left (hF_bu _ hy1_F)]]
        exact (mem_vars_rename_of_injective hφ_inj F₀ (w3Sub 1)).mpr hy1_F
      refine ⟨hFu_irr, hdQ, hw23_in, hy1_in, fun w hw ↦ ?_⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename uOfL F₀ hw)
      exact ⟨v, hv, rfl⟩
    have h04 := hfactor_Q 0 4 (Or.inl rfl) (Or.inr rfl)
      (by simpa [show dIdx5 0 4 (by decide) = (3 : Fin 4) by decide] using hF_bit3) hU4_nd_m0.2
    -- Every variable of `rename u04 F₀` has `bit 0 = false`!
    have h04_bit0 : ∀ w ∈ (rename u04 F₀).vars, w.1 0 = false := fun w hw ↦ by
      obtain ⟨v, _, rfl⟩ := h04.2.2.2.2 w hw
      dsimp only [u04]
      exact (by decide : ∀ v' : NonTop4, (if ht : Fin.removeNth 4 (lowerInitSub 0 v').1 ≠ top4V then (⟨Fin.removeNth 4 (lowerInitSub 0 v').1, ht⟩ : NonTop4) else w0Sub).1 0 = false) v
    -- Deduce BOTH `U₄` AND `U₃` are NONDEGENERATE on `m = 1`!
    have hU_nd_m1 (u : Fin 5) (hu : u = 3 ∨ u = 4) :
        ¬ rename (lowerInitSub 1) F₀ ∣ clearedUpperZero P u 1 (topBSub P) := by
      intro hd_cl
      have hF_bu : ∀ v ∈ F₀.vars, v.1 (dIdx5 1 u (by rcases hu with rfl | rfl <;> decide)) = true := fun v hv ↦ by
        by_contra hnot
        have hbf : v.1 (dIdx5 1 u (by rcases hu with rfl | rfl <;> decide)) = false :=
          Bool.eq_false_iff.mpr hnot
        exact not_dvd_clearedUpperZero_on_F h hF_irr ⟨Q, hBQ⟩ (by rcases hu with rfl | rfl <;> decide) hv hbf
          (fun r hr1 _ ↦ ⟨(hnd_L 1 (Or.inr rfl) r hr1).1, fun _ ↦ (hnd_L 1 (Or.inr rfl) r hr1).2 _⟩)
          hBdeg (by rcases hu with rfl | rfl <;> simpa [show upSlot 3 1 = w3Sub 1 by decide,
            show upSlot 4 1 = w3Sub 1 by decide] using hBy1) hd_cl
      have h1u := hfactor_Q 1 u (Or.inr rfl) hu hF_bu hd_cl
      set F04 := rename u04 F₀
      set F1u := rename (fun v : NonTop4 ↦
        if ht : Fin.removeNth u (lowerInitSub 1 v).1 ≠ top4V then ⟨Fin.removeNth u (lowerInitSub 1 v).1, ht⟩ else w0Sub) F₀
      -- `F04` and `F1u` are NON-ASSOCIATED irreducible divisors of `Q` both containing `w₂₃`!
      have hnot_dvd : ¬ F04 ∣ F1u := by
        intro hd
        -- `F04` and `F1u` both irreducible ⇒ associated ⇒ `F1u.vars = F04.vars`,
        -- yet `u1u (w3Sub 1) = w2Sub 0 3` (`bit 0 = true`) is in `F1u.vars`, while all vars of `F04` have `bit 0 = false`!
        obtain ⟨c, hc⟩ := hd
        have hc_u : IsUnit c := (h1u.1.isUnit_or_isUnit hc).resolve_left h04.1.not_isUnit
        have hk := eq_C_of_isUnit hc_u; set k := c.coeff 0
        have hk_ne : k ≠ 0 := fun h0 ↦ h1u.1.ne_zero (by change F1u = 0; rw [hc, hk, h0, map_zero, mul_zero])
        have hw_in_04 : (if ht : Fin.removeNth u (lowerInitSub 1 (w3Sub 1)).1 ≠ top4V
            then ⟨Fin.removeNth u (lowerInitSub 1 (w3Sub 1)).1, ht⟩ else w0Sub) ∈ F04.vars := by
          have h1 : (if ht : Fin.removeNth u (lowerInitSub 1 (w3Sub 1)).1 ≠ top4V
              then ⟨Fin.removeNth u (lowerInitSub 1 (w3Sub 1)).1, ht⟩ else w0Sub) ∈ F1u.vars := h1u.2.2.2.1
          rw [hc, hk, mul_comm, vars_C_mul k hk_ne] at h1; exact h1
        have hb0 := h04_bit0 _ hw_in_04
        have hbt : (if ht : Fin.removeNth u (lowerInitSub 1 (w3Sub 1)).1 ≠ top4V
            then ⟨Fin.removeNth u (lowerInitSub 1 (w3Sub 1)).1, ht⟩ else w0Sub).1 0 = true := by
          rcases hu with rfl | rfl <;> decide
        rw [hbt] at hb0; exact (fun h ↦ Bool.noConfusion h) hb0
      obtain ⟨Q1, hQ1⟩ := h04.2.1
      have hF1u_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp h1u.1
      have hd_Q1 : F1u ∣ Q1 := (hF1u_prime.dvd_or_dvd (hQ1 ▸ h1u.2.1)).resolve_left fun hd ↦ by
        obtain ⟨c, hc⟩ := hd
        have hc_u : IsUnit c := (h04.1.isUnit_or_isUnit hc).resolve_left h1u.1.not_isUnit
        obtain ⟨cinv, hcinv⟩ := hc_u.exists_right_inv
        exact hnot_dvd ⟨cinv, by linear_combination -cinv * hc - F1u * hcinv⟩
      have hQ1_ne : Q1 ≠ 0 := right_ne_zero_of_mul (hQ1 ▸ hQ_ne)
      have hw23_Q1 : w2Sub 2 3 (by decide) ∈ Q1.vars := by
        by_contra hnot; exact notMem_vars_of_dvd hQ1_ne hd_Q1 hnot h1u.2.2.1
      exact (multiaffine_factor_disjoint_vars hQ_ne hdisj.2.1 hQ1).2.2 (w2Sub 2 3 (by decide)) h04.2.2.1 hw23_Q1
    have hU3_nd_m1 := hU_nd_m1 3 (Or.inl rfl)
    have hU4_nd_m1 := hU_nd_m1 4 (Or.inr rfl)
    -- Use `m = 1` to kill `W_{y₃}|_{y₀=0}` and `W_{y₂}|_{y₀=0}`!
    have hW3_y0 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr ⟨Q, hBQ⟩ (m := 1) (i₀ := 4) (u := 0) (r_tgt := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 0 4 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hy0_F (by decide) (hnd_L 1 (Or.inr rfl)) (Or.inr hU4_nd_m1)
        (fun r hr1 hr4 hpr ↦ by
          have hr0 : r = 0 := by revert r hr1 hr4 hpr; decide
          subst hr0; simpa [show upSlot 4 1 = w3Sub 1 by decide, show upSlot 4 0 = w3Sub 0 by decide] using hW0_y1)
        (fun r hr1 hr0 hr4 hpr ↦ by exfalso; revert r hr1 hr0 hr4 hpr; decide)
      simpa [show upSlot 0 1 = w3Sub 0 by decide, show upSlot 0 4 = w3Sub 3 by decide] using h0
    have hW2_y0 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr ⟨Q, hBQ⟩ (m := 1) (i₀ := 3) (u := 0) (r_tgt := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 0 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hy0_F (by decide) (hnd_L 1 (Or.inr rfl)) (Or.inr hU3_nd_m1)
        (fun r hr1 hr3 hpr ↦ by
          have hr0 : r = 0 := by revert r hr1 hr3 hpr; decide
          subst hr0; simpa [show upSlot 3 1 = w3Sub 1 by decide, show upSlot 3 0 = w3Sub 0 by decide] using hW0_y1)
        (fun r hr1 hr0 hr3 hpr ↦ by exfalso; revert r hr1 hr0 hr3 hpr; decide)
      simpa [show upSlot 0 1 = w3Sub 0 by decide, show upSlot 0 3 = w3Sub 2 by decide] using h0
    -- Now 13/14 Wronskians on `{y₀ = 0}` vanish (`phi1` + `direct_kill` on `m = 0, i₀ = 2`)!
    have hW_all_but_w01 (v : NonTop4) (hv0 : v ≠ w3Sub 0) (hv01 : v ≠ w2Sub 0 1 (by decide)) :
        evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
      by_cases hv_f : v.1 0 = false
      · exact phi1_direct_kill_bit0_false h hAs1 hBs1 hW1_y0 hW2_y0 hW3_y0 v hv_f hv0
      · have hv_t : v.1 0 = true := by revert hv_f; cases v.1 0 <;> simp
        have hcases : v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 ∨
            v = w1Sub 0 ∨ v = w2Sub 0 2 (by decide) ∨ v = w2Sub 0 3 (by decide) := by
          revert v hv_t hv01; decide
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hW1_y0
        · exact hW2_y0
        · exact hW3_y0
        · exact direct_kill_on_y0_of_F h hF_irr ⟨Q, hBQ⟩ hW1_y0 hW2_y0 hW3_y0 hy0_F (by decide)
            (fun r hr0 ↦ (hnd_L 0 (Or.inl rfl) r hr0).1)
            (fun r hr0 _ _ ↦ (hnd_L 0 (Or.inl rfl) r hr0).2 _)
            (i₀ := 2) (by decide) (by decide) (Or.inr hU2_nd_m0) (w1Sub 0) (by decide) (by decide) (by decide)
        · exact direct_kill_on_y0_of_F h hF_irr ⟨Q, hBQ⟩ hW1_y0 hW2_y0 hW3_y0 hy0_F (by decide)
            (fun r hr0 ↦ (hnd_L 0 (Or.inl rfl) r hr0).1)
            (fun r hr0 _ _ ↦ (hnd_L 0 (Or.inl rfl) r hr0).2 _)
            (i₀ := 2) (by decide) (by decide) (Or.inr hU2_nd_m0) (w2Sub 0 2 (by decide)) (by decide) (by decide) (by decide)
        · exact direct_kill_on_y0_of_F h hF_irr ⟨Q, hBQ⟩ hW1_y0 hW2_y0 hW3_y0 hy0_F (by decide)
            (fun r hr0 ↦ (hnd_L 0 (Or.inl rfl) r hr0).1)
            (fun r hr0 _ _ ↦ (hnd_L 0 (Or.inl rfl) r hr0).2 _)
            (i₀ := 2) (by decide) (by decide) (Or.inr hU2_nd_m0) (w2Sub 0 3 (by decide)) (by decide) (by decide) (by decide)
    -- Factor `A|_{y₀=0} = g * a(w₀₁)`, `B|_{y₀=0} = g * b(w₀₁)` (`a, b` coprime, only in `w₀₁`)!
    obtain ⟨g0, a0, b0, hg0_ne, ha0_ne, hA0_fac, hB0_fac, hab_cop⟩ :=
      exists_coprime_factor (evalZeroVar (w3Sub 0) (topASub P)) (evalZeroVar (w3Sub 0) (topBSub P)) hA0
    have hb0_ne : b0 ≠ 0 := right_ne_zero_of_mul (hB0_fac ▸ hB0)
    have ha0_deg : ∀ v, a0.degreeOf v ≤ 1 := fun v ↦
      (degreeOf_dvd_le hA0 ⟨g0, by rw [hA0_fac, mul_comm]⟩ v).trans ((degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hAdeg v))
    have hb0_deg : ∀ v, b0.degreeOf v ≤ 1 := fun v ↦
      (degreeOf_dvd_le hB0 ⟨g0, by rw [hB0_fac, mul_comm]⟩ v).trans ((degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hBdeg v))
    have hab_only_w01 : ∀ v : NonTop4, v ≠ w2Sub 0 1 (by decide) → v ∉ a0.vars ∧ v ∉ b0.vars := by
      intro v hv01
      by_cases hv0 : v = w3Sub 0
      · subst hv0
        exact ⟨fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) (topASub P) (by
            by_contra hn; exact notMem_vars_of_dvd hA0 ⟨g0, by rw [hA0_fac, mul_comm]⟩ hn hm),
          fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) (topBSub P) (by
            by_contra hn; exact notMem_vars_of_dvd hB0 ⟨g0, by rw [hB0_fac, mul_comm]⟩ hn hm)⟩
      · refine notMem_vars_of_coprime_wron_zero ha0_ne hab_cop (ha0_deg v) (hb0_deg v) ?_
        have hW := hW_all_but_w01 v hv0 hv01
        unfold wronskianSub at hW
        rw [map_sub, map_mul, map_mul, evalZeroVar_pderiv' (Ne.symm hv0) (hAdeg v), evalZeroVar_pderiv' (Ne.symm hv0) (hBdeg v),
          hA0_fac, hB0_fac, Derivation.leibniz, Derivation.leibniz] at hW
        simp only [smul_eq_mul] at hW
        have hfac : g0 * g0 * (pderiv v a0 * b0 - a0 * pderiv v b0) = 0 := by linear_combination hW
        have h0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hg0_ne hg0_ne)
        linear_combination -h0
    -- Kill `w₀₁` using `U₀` vs `U₄` on `{F₀(L₁) = 0}` with `p₁ = 00110` then `p₂ = 00111`!
    have hW_w01 : evalZeroVar (w3Sub 0) (wronskianSub P (w2Sub 0 1 (by decide))) = 0 := by
      have hab_w01 : pderiv (w2Sub 0 1 (by decide)) a0 * b0 - a0 * pderiv (w2Sub 0 1 (by decide)) b0 = 0 := by
        set F1 := rename (lowerInitSub 1) F₀
        set xstar := lowerInitSub 1 (w3Sub 0)
        have hF1_irr : Irreducible F1 := irreducible_rename_of_injective (lowerInitSub_injective 1) hF_irr
        have hF1_prime : Prime F1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF1_irr
        have hF1_deg : F1.degreeOf xstar ≤ 1 :=
          (degreeOf_rename_of_injective (p := F₀) (lowerInitSub_injective 1) (w3Sub 0)).le.trans (hdisj.1 (w3Sub 0))
        have hxF1 : xstar ∈ F1.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 1) F₀ (w3Sub 0)).mpr hy0_F
        have hU0_nd_m1 : ¬ F1 ∣ clearedUpperZero P 0 1 (topBSub P) :=
          not_dvd_clearedUpperZero_on_F h hF_irr ⟨Q, hBQ⟩ (by decide : (0 : Fin 5) ≠ 1) hy0_F (by decide)
            (fun r hr1 _ ↦ ⟨(hnd_L 1 (Or.inr rfl) r hr1).1, fun _ ↦ (hnd_L 1 (Or.inr rfl) r hr1).2 _⟩)
            hBdeg (by simpa [show upSlot 0 1 = w3Sub 0 by decide] using hB0)
        set F1₀ := evalZeroVar xstar F1
        set F1₁ := pderiv xstar F1
        have hF1₁_ne : F1₁ ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one hF1_deg h0 hxF1
        let D1 : MvPolynomial (InitialVertex 4) K :=
          (∏ r : Fin 5, lowerA4 (polyFn P) r) *
          clearedUpperZero P 0 1 (topBSub P) * clearedUpperZero P 4 1 (topBSub P) *
          rename (lowerInitSub 3) (wronskianSub P (w2Sub 1 2 (by decide)))
        have hF1_nd_D1 : ¬ F1 ∣ D1 := by
          intro hd
          rcases hF1_prime.dvd_or_dvd hd with hd1 | hdW
          · rcases hF1_prime.dvd_or_dvd hd1 with hd2 | hdu4
            · rcases hF1_prime.dvd_or_dvd hd2 with hdA | hdu0
              · obtain ⟨r, _, hdr⟩ := (hF1_prime.dvd_finsetProd_iff _).mp hdA
                by_cases hr1 : r = 1
                · subst hr1; exact not_dvd_lowerA4_self h hF_irr ⟨Q, hBQ⟩ 1 hdr
                · exact (hnd_L 1 (Or.inr rfl) r hr1).1 hdr
              · exact hU0_nd_m1 hdu0
            · exact hU4_nd_m1 hdu4
          · exact (hnd_L 1 (Or.inr rfl) 3 (by decide)).2 _ hdW
        let Gbig : MvPolynomial (InitialVertex 4) K := F1₁ * ratSubClear F1₀ F1₁ xstar (D1.degreeOf xstar) D1
        have hGbig_ne : Gbig ≠ 0 :=
          mul_ne_zero hF1₁_ne (ratSubClear_ne_zero_of_not_dvd hF1_irr hF1_deg hxF1 hF1_nd_D1)
        obtain ⟨a, haG⟩ := CubeType.exists_eval_ne_zero_iff.mpr hGbig_ne
        dsimp only [Gbig] at haG; simp only [map_mul] at haG
        have hF1₁_a : eval a F1₁ ≠ 0 := left_ne_zero_of_mul haG
        set a' := update a xstar (-eval a F1₀ / eval a F1₁)
        have hD1_a' : eval a' D1 ≠ 0 := by
          have h1 := right_ne_zero_of_mul haG
          rw [eval_ratSubClear F1₀ F1₁ xstar le_rfl a hF1₁_a] at h1; exact right_ne_zero_of_mul h1
        -- Helper: at any `b'` on `{F1 = 0}` with `eval b' D1 ≠ 0`, `a0(b' p2) * B(U₄) = b0(b' p2) * A(U₄)` and `B(U₄) ≠ 0`!
        set p1 : InitialVertex 4 := w2Init 1 2 (by decide)
        set p2 : InitialVertex 4 := edgeY5 3 4 (by decide)
        have hp1_not_F1 : p1 ∉ F1.vars := fun hm ↦ by
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) F₀ hm)
          have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) hv
          rw [lowerInitSub_bit_self 1 v, show p1.1 1 = true by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
        have hp2_not_F1 : p2 ∉ F1.vars := fun hm ↦ by
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) F₀ hm)
          have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) hv
          rw [lowerInitSub_bit_self 1 v, show p2.1 1 = true by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
        have hrel_on_F1 (b' : InitialData 4 K) (hF1_0 : eval b' F1 = 0) (hD' : eval b' D1 ≠ 0) :
            eval (fun _ ↦ b' p2) a0 * eval (uProf P b' 4) (topBSub P) =
              eval (fun _ ↦ b' p2) b0 * eval (uProf P b' 4) (topASub P) ∧
            eval (uProf P b' 4) (topBSub P) ≠ 0 ∧
            uProf P b' 4 (w3Sub 1) = 0 := by
          have h1 := left_ne_zero_of_mul (by simpa only [D1, map_mul] using hD')
          have h2 := left_ne_zero_of_mul h1
          have hu4_ne := right_ne_zero_of_mul h1
          have hAall : ∀ k : Fin 5, eval b' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
            Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using left_ne_zero_of_mul h2) k (Finset.mem_univ k)
          have hu0_ne := right_ne_zero_of_mul h2
          have hZ1_0 : lowerZ P id b' 1 = 0 := by
            unfold lowerZ; simp only [Function.comp_id]
            have hB1 : eval b' (lowerB4 (polyFn P) 1) = 0 := by
              rw [lowerB4_eq_rename_topBSub hMA, hBQ, map_mul, map_mul, hF1_0, zero_mul]
            rw [hB1, neg_zero, zero_div]
          have hu0_y0 : uProf P b' 0 (w3Sub 0) = 0 := by
            rw [show w3Sub 0 = upSlot 0 1 by decide, uProf_upSlot P b' (by decide : (1 : Fin 5) ≠ 0), hZ1_0]
          have hu4_y1 : uProf P b' 4 (w3Sub 1) = 0 := by
            rw [show w3Sub 1 = upSlot 4 1 by decide, uProf_upSlot P b' (by decide : (1 : Fin 5) ≠ 4), hZ1_0]
          have hBu0 : eval (uProf P b' 0) (topBSub P) ≠ 0 := by
            rw [eval_clearedUpperZero (by decide : (1 : Fin 5) ≠ 0) hBdeg b' (fun k _ _ ↦ hAall k)] at hu0_ne
            have hne := right_ne_zero_of_mul hu0_ne
            have hupd : update (uProf P b' 0) (upSlot 0 1) 0 = uProf P b' 0 := by
              rw [show upSlot 0 1 = w3Sub 0 by decide]; funext w; by_cases hw : w = w3Sub 0
              · subst hw; rw [update_self, hu0_y0]
              · rw [update_of_ne hw]
            rwa [hupd] at hne
          have hBu4 : eval (uProf P b' 4) (topBSub P) ≠ 0 := by
            rw [eval_clearedUpperZero (by decide : (1 : Fin 5) ≠ 4) hBdeg b' (fun k _ _ ↦ hAall k)] at hu4_ne
            have hne := right_ne_zero_of_mul hu4_ne
            have hupd : update (uProf P b' 4) (upSlot 4 1) 0 = uProf P b' 4 := by
              rw [show upSlot 4 1 = w3Sub 1 by decide]; funext w; by_cases hw : w = w3Sub 1
              · subst hw; rw [update_self, hu4_y1]
              · rw [update_of_ne hw]
            rwa [hupd] at hne
          have hA0_ev : eval (uProf P b' 0) (topASub P) = eval (uProf P b' 0) g0 * eval (fun _ ↦ b' p2) a0 := by
            have h' := congrArg (MvPolynomial.eval (uProf P b' 0)) hA0_fac
            rw [eval_evalZeroVar, ← hu0_y0, update_eq_self, map_mul] at h'
            rw [h']; congr 1
            refine eval_congr_vars fun w hw ↦ ?_
            have hweq : w = w2Sub 0 1 (by decide) := by
              by_contra hne; exact (hab_only_w01 w hne).1 hw
            subst hweq
            rw [uProf_of_lt P b' 0 _ (by decide)]
            exact congrArg b' (by decide)
          have hB0_ev : eval (uProf P b' 0) (topBSub P) = eval (uProf P b' 0) g0 * eval (fun _ ↦ b' p2) b0 := by
            have h' := congrArg (MvPolynomial.eval (uProf P b' 0)) hB0_fac
            rw [eval_evalZeroVar, ← hu0_y0, update_eq_self, map_mul] at h'
            rw [h']; congr 1
            refine eval_congr_vars fun w hw ↦ ?_
            have hweq : w = w2Sub 0 1 (by decide) := by
              by_contra hne; exact (hab_only_w01 w hne).2 hw
            subst hweq
            rw [uProf_of_lt P b' 0 _ (by decide)]
            exact congrArg b' (by decide)
          have hg0_u0 : eval (uProf P b' 0) g0 ≠ 0 := left_ne_zero_of_mul (hB0_ev ▸ hBu0)
          have hcr := cross_uProf h b' hAall 0 4
          rw [hA0_ev, hB0_ev] at hcr
          have hmul : eval (uProf P b' 0) g0 *
              (eval (fun _ ↦ b' p2) a0 * eval (uProf P b' 4) (topBSub P) -
                eval (fun _ ↦ b' p2) b0 * eval (uProf P b' 4) (topASub P)) = 0 := by linear_combination hcr
          exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hg0_u0), hBu4, hu4_y1⟩
        have hF1_0_a' : eval a' F1 = 0 := eval_ratSub_self hF1_deg a hF1₁_a
        have hbase := hrel_on_F1 a' hF1_0_a' hD1_a'
        -- Step A: Vary `p1 = 00110` to show `eval (uProf P a' 4) (wronskianSub P (w3Sub 3)) = 0`!
        have hW4_y3 : eval (uProf P a' 4) (wronskianSub P (w3Sub 3)) = 0 := by
          let q1 : Polynomial K := aeval (fun w ↦ if w = p1 then Polynomial.X else Polynomial.C (a' w)) D1
          have hev_q1 (t : K) : q1.eval t = eval (update a' p1 t) D1 := by
            dsimp only [q1]
            induction D1 using MvPolynomial.induction_on with
            | C c => simp
            | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
            | mul_X p₁ w hp₁ =>
              simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
              by_cases hw : w = p1
              · subst hw; simp
              · simp [hw]
          have hq1_ne : q1 ≠ 0 := fun h0 ↦ hD1_a' (by
            have hev := congrArg (Polynomial.eval (a' p1)) h0
            rw [Polynomial.eval_zero, hev_q1, update_eq_self] at hev; exact hev)
          have hW3_ne : eval a' (rename (lowerInitSub 3) (wronskianSub P (w2Sub 1 2 (by decide)))) ≠ 0 :=
            right_ne_zero_of_mul (by simpa only [D1, map_mul] using hD1_a')
          have hp1_eq : p1 = lowerInitSub 3 (w2Sub 1 2 (by decide)) := by decide
          set α := eval (a' ∘ lowerInitSub 3) (pderiv (w2Sub 1 2 (by decide)) (topASub P))
          set β := eval (a' ∘ lowerInitSub 3) (evalZeroVar (w2Sub 1 2 (by decide)) (topASub P))
          set γ := eval (a' ∘ lowerInitSub 3) (pderiv (w2Sub 1 2 (by decide)) (topBSub P))
          set δ := eval (a' ∘ lowerInitSub 3) (evalZeroVar (w2Sub 1 2 (by decide)) (topBSub P))
          have hdet : α * δ - β * γ ≠ 0 := by
            have hWeq : eval a' (rename (lowerInitSub 3) (wronskianSub P (w2Sub 1 2 (by decide)))) = α * δ - β * γ := by
              rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
              have hAev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub 3)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w2Sub 1 2 (by decide))))
              have hBev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub 3)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w2Sub 1 2 (by decide))))
              simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
            rwa [← hWeq]
          let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
          have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := fun h0 ↦ by
            have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) h0
            have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
            simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
          let bad : Finset K := q1.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
          have hgood (t : K) (ht : t ∉ bad) : q1.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
            refine ⟨fun h0 ↦ ht (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq1_ne).mpr h0))),
              fun h0 ↦ ht (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr (by simpa using h0))))⟩
          have hinj : Set.InjOn f {t : K | t ∉ bad} := by
            intro t₁ ht₁ t₂ ht₂ heq
            have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
            dsimp only [f] at heq
            have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
              rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
            exact sub_eq_zero.mp ((mul_eq_zero.mp (show (α * δ - β * γ) * (t₁ - t₂) = 0 by linear_combination hcross)).resolve_left hdet)
          have hinf : (f '' {t : K | t ∉ bad}).Infinite :=
            ((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj
          have hex_t : ∃ t : K, t ∉ bad ∧ f t ≠ uProf P a' 4 (w3Sub 3) := by
            by_contra hall; push Not at hall
            exact hinf ((Set.finite_singleton _).subset (by rintro z ⟨t, ht, rfl⟩; exact Set.mem_singleton_iff.mpr (hall t ht)))
          obtain ⟨t, ht_not, hft_ne⟩ := hex_t
          have hD1_t : eval (update a' p1 t) D1 ≠ 0 := by rw [← hev_q1]; exact (hgood t ht_not).1
          have hF1_t : eval (update a' p1 t) F1 = 0 := by
            have hc : eval (update a' p1 t) F1 = eval a' F1 :=
              eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp1_not_F1 hw)
            rw [hc, hF1_0_a']
          have hrel_t := hrel_on_F1 (update a' p1 t) hF1_t hD1_t
          rw [update_of_ne (by decide : p2 ≠ p1)] at hrel_t
          -- Cancel `b0(a' p2)` (nonzero since `b0(a' p2) * A(U₄) = a0(a' p2) * B(U₄)` and if `b0 = 0` then `a0 ≠ 0` gives `B(U₄) = 0`!)
          have hb0_ev_ne : eval (fun _ ↦ a' p2) b0 ≠ 0 ∨ eval (fun _ ↦ a' p2) a0 ≠ 0 := by
            by_contra hboth; push Not at hboth
            -- If both `a0` and `b0` vanish at `a' p2`, then `(X w₀₁ - C (a' p2))` divides both `a0` and `b0`, contradicting `hab_cop`!
            have hd_lin (S : MvPolynomial NonTop4 K) (hS_deg : S.degreeOf (w2Sub 0 1 (by decide)) ≤ 1)
                (hS_only : ∀ w ∈ S.vars, w = w2Sub 0 1 (by decide)) (hS0 : eval (fun _ ↦ a' p2) S = 0) :
                (X (w2Sub 0 1 (by decide)) - C (a' p2)) ∣ S := by
              have hdec := eq_X_mul_pderiv_add_evalZeroVar hS_deg
              have hc1 : ∃ c₁ : K, pderiv (w2Sub 0 1 (by decide)) S = C c₁ := by
                refine exists_C_of_vars_empty (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_)
                have hweq := hS_only w (vars_pderiv_subset _ S hw)
                exact notMem_vars_pderiv_of_degreeOf_le_one hS_deg (hweq ▸ hw)
              have hc0 : ∃ c₀ : K, evalZeroVar (w2Sub 0 1 (by decide)) S = C c₀ := by
                refine exists_C_of_vars_empty (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_)
                have hweq := hS_only w (vars_evalZeroVar_subset _ S hw)
                exact notMem_vars_evalZeroVar _ S (hweq ▸ hw)
              obtain ⟨c₁, hc1⟩ := hc1; obtain ⟨c₀, hc0⟩ := hc0
              rw [hc1, hc0] at hdec
              have hev := congrArg (MvPolynomial.eval (fun _ ↦ a' p2)) hdec
              simp only [hS0, map_add, map_mul, eval_X, eval_C] at hev
              refine ⟨C c₁, ?_⟩
              rw [hdec, sub_mul, ← map_mul, show a' p2 * c₁ = -c₀ by linear_combination -hev, map_neg]; ring
            have hu := hab_cop (X (w2Sub 0 1 (by decide)) - C (a' p2))
              (hd_lin a0 (ha0_deg _) (fun w hw ↦ by by_contra hne; exact (hab_only_w01 w hne).1 hw) hboth.2)
              (hd_lin b0 (hb0_deg _) (fun w hw ↦ by by_contra hne; exact (hab_only_w01 w hne).2 hw) hboth.1)
            obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
            have h01 := congrArg (MvPolynomial.eval (fun _ ↦ a' p2)) huinv
            simp only [map_mul, map_sub, eval_X, eval_C, map_one, sub_self, zero_mul] at h01
            exact zero_ne_one h01
          have hu4_cross : eval (uProf P a' 4) (topASub P) * eval (uProf P (update a' p1 t) 4) (topBSub P) =
              eval (uProf P (update a' p1 t) 4) (topASub P) * eval (uProf P a' 4) (topBSub P) := by
            rcases hb0_ev_ne with hbne | hane
            · have hmul : eval (fun _ ↦ a' p2) b0 *
                  (eval (uProf P a' 4) (topASub P) * eval (uProf P (update a' p1 t) 4) (topBSub P) -
                    eval (uProf P (update a' p1 t) 4) (topASub P) * eval (uProf P a' 4) (topBSub P)) = 0 := by
                linear_combination
                  -eval (uProf P (update a' p1 t) 4) (topBSub P) * hbase.1
                  + eval (uProf P a' 4) (topBSub P) * hrel_t.1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hbne)
            · have hmul : eval (fun _ ↦ a' p2) a0 *
                  (eval (uProf P a' 4) (topASub P) * eval (uProf P (update a' p1 t) 4) (topBSub P) -
                    eval (uProf P (update a' p1 t) 4) (topASub P) * eval (uProf P a' 4) (topBSub P)) = 0 := by
                linear_combination
                  eval (uProf P a' 4) (topASub P) * hrel_t.1
                  - eval (uProf P (update a' p1 t) 4) (topASub P) * hbase.1
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hane)
          -- Compare `uProf P (update a' p1 t) 4` with `update (uProf P a' 4) (w3Sub 3) (f t)`:
          -- they ONLY differ at `w3Sub 0` (`y₀`), where `W_{y₀}|_{y₁=0} = 0`!
          have hZ3_t : uProf P (update a' p1 t) 4 (w3Sub 3) = f t := by
            rw [show w3Sub 3 = upSlot 4 3 by decide, uProf_upSlot P _ (by decide : (3 : Fin 5) ≠ 4)]
            have hcomp : update a' p1 t ∘ lowerInitSub 3 = update (a' ∘ lowerInitSub 3) (w2Sub 1 2 (by decide)) t := by
              funext w
              by_cases hw : w = w2Sub 1 2 (by decide)
              · subst hw; rw [comp_apply, ← hp1_eq, update_self, update_self]
              · simp only [comp_apply]; rw [update_of_ne (fun he ↦ hw (lowerInitSub_injective 3 (he.trans hp1_eq))), update_of_ne hw]; rfl
            have hAt : eval (update a' p1 t) (lowerA4 (polyFn P) 3) = α * t + β := by
              rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
              have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub 3) (w2Sub 1 2 (by decide)) t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w2Sub 1 2 (by decide))))
              simp only [map_add, map_mul, eval_X, update_self] at h1
              have hpd : eval (update (a' ∘ lowerInitSub 3) (w2Sub 1 2 (by decide)) t) (pderiv (w2Sub 1 2 (by decide)) (topASub P)) = α :=
                eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w2Sub 1 2 (by decide))) hw)
              have hez : eval (update (a' ∘ lowerInitSub 3) (w2Sub 1 2 (by decide)) t) (evalZeroVar (w2Sub 1 2 (by decide)) (topASub P)) = β :=
                eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w2Sub 1 2 (by decide)) (topASub P) hw)
              rw [h1, hpd, hez]; ring
            have hBt : eval (update a' p1 t) (lowerB4 (polyFn P) 3) = γ * t + δ := by
              rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
              have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub 3) (w2Sub 1 2 (by decide)) t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w2Sub 1 2 (by decide))))
              simp only [map_add, map_mul, eval_X, update_self] at h1
              have hpd : eval (update (a' ∘ lowerInitSub 3) (w2Sub 1 2 (by decide)) t) (pderiv (w2Sub 1 2 (by decide)) (topBSub P)) = γ :=
                eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w2Sub 1 2 (by decide))) hw)
              have hez : eval (update (a' ∘ lowerInitSub 3) (w2Sub 1 2 (by decide)) t) (evalZeroVar (w2Sub 1 2 (by decide)) (topBSub P)) = δ :=
                eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w2Sub 1 2 (by decide)) (topBSub P) hw)
              rw [h1, hpd, hez]; ring
            unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
          have hmid_eq : eval (update (uProf P a' 4) (w3Sub 3) (f t)) (topASub P) *
                eval (uProf P (update a' p1 t) 4) (topBSub P) =
              eval (uProf P (update a' p1 t) 4) (topASub P) *
                eval (update (uProf P a' 4) (w3Sub 3) (f t)) (topBSub P) := by
            refine cross_eq_of_dead_diff_on_zeroSlot hMA 1
              (by rw [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), hbase.2.2]) hrel_t.2.2 fun w hw ↦ ?_
            by_cases hw3 : w = w3Sub 3
            · subst hw3; exfalso; apply hw; rw [update_self, hZ3_t]
            · rw [update_of_ne hw3] at hw
              rw [uProf_update_of_bit_false hMA a' 4 p1 (by decide) t w] at hw
              by_cases hlt : Cube.weight (Fin.insertNth (4 : Fin 5) true w.1) < 4
              · exfalso; apply hw; rw [dite_eq_left hlt]
              · rw [dite_eq_right hlt] at hw
                obtain ⟨heq, hk4⟩ := eq_upSlot_of_not_lt 4 w hlt
                set k := missCoord (Fin.insertNth 4 true w.1)
                have hk0 : k = 0 := by
                  by_contra hk0_ne
                  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 :=
                    (by decide : ∀ k' : Fin 5, k' ≠ 4 → k' ≠ 0 → k' = 1 ∨ k' = 2 ∨ k' = 3) k hk4 hk0_ne
                  rcases hk_cases with h1 | h2 | h3
                  · apply hw; rw [h1, ite_eq_right (by decide : ¬ p1.1 1 = false), heq, h1, uProf_upSlot P a' (by decide : (1 : Fin 5) ≠ 4)]
                  · apply hw; rw [h2, ite_eq_right (by decide : ¬ p1.1 2 = false), heq, h2, uProf_upSlot P a' (by decide : (2 : Fin 5) ≠ 4)]
                  · exact hw3 (heq.trans (by rw [h3]; decide))
                rw [heq, hk0, show upSlot 4 0 = w3Sub 0 by decide]; exact hW0_y1
          have h2pt_cross : eval (uProf P a' 4) (topASub P) * eval (update (uProf P a' 4) (w3Sub 3) (f t)) (topBSub P) =
              eval (update (uProf P a' 4) (w3Sub 3) (f t)) (topASub P) * eval (uProf P a' 4) (topBSub P) := by
            have hmul : eval (uProf P (update a' p1 t) 4) (topBSub P) *
                (eval (uProf P a' 4) (topASub P) * eval (update (uProf P a' 4) (w3Sub 3) (f t)) (topBSub P) -
                  eval (update (uProf P a' 4) (w3Sub 3) (f t)) (topASub P) * eval (uProf P a' 4) (topBSub P)) = 0 := by
              linear_combination
                eval (update (uProf P a' 4) (w3Sub 3) (f t)) (topBSub P) * hu4_cross
                - eval (uProf P a' 4) (topBSub P) * hmid_eq
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hrel_t.2.1)
          have h2pt := eval_wronskianSub_two_point_diff' hMA (w3Sub 3) (uProf P a' 4) (f t) (uProf P a' 4 (w3Sub 3))
          rw [update_eq_self] at h2pt
          have hW0 : (f t - uProf P a' 4 (w3Sub 3)) * eval (uProf P a' 4) (wronskianSub P (w3Sub 3)) = 0 := by
            linear_combination h2pt - h2pt_cross
          exact (mul_eq_zero.mp hW0).resolve_left (sub_ne_zero.mpr hft_ne)
        -- Step B: Vary `p2 = 00111` to kill `pderiv w₀₁ a0 * b0 - a0 * pderiv w₀₁ b0 = 0`!
        let q2 : Polynomial K := aeval (fun w ↦ if w = p2 then Polynomial.X else Polynomial.C (a' w)) D1
        have hev_q2 (t : K) : q2.eval t = eval (update a' p2 t) D1 := by
          dsimp only [q2]
          induction D1 using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = p2
            · subst hw; simp
            · simp [hw]
        have hq2_ne : q2 ≠ 0 := fun h0 ↦ hD1_a' (by
          have hev := congrArg (Polynomial.eval (a' p2)) h0
          rw [Polynomial.eval_zero, hev_q2, update_eq_self] at hev; exact hev)
        obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset (q2.roots.toFinset ∪ {a' p2})
        have hD1_t : eval (update a' p2 t) D1 ≠ 0 := by
          rw [← hev_q2]; exact fun h0 ↦ ht_not (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq2_ne).mpr h0)))
        have ht_ne : t ≠ a' p2 := fun h0 ↦ ht_not (Finset.mem_union_right _ (Finset.mem_singleton.mpr h0))
        have hF1_t : eval (update a' p2 t) F1 = 0 := by
          have hc : eval (update a' p2 t) F1 = eval a' F1 :=
            eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hp2_not_F1 hw)
          rw [hc, hF1_0_a']
        have hrel_t := hrel_on_F1 (update a' p2 t) hF1_t hD1_t
        rw [update_self] at hrel_t
        -- `uProf P (update a' p2 t) 4` ONLY differs from `uProf P a' 4` at `w3Sub 3` (`y₃`), where `W_{y₃} = 0`!
        have hu4_eq : uProf P (update a' p2 t) 4 = update (uProf P a' 4) (w3Sub 3) (uProf P (update a' p2 t) 4 (w3Sub 3)) := by
          funext w
          by_cases hw3 : w = w3Sub 3
          · subst hw3; rw [update_self]
          · rw [update_of_ne hw3, uProf_update_of_bit_false hMA a' 4 p2 (by decide) t w]
            by_cases hlt : Cube.weight (Fin.insertNth (4 : Fin 5) true w.1) < 4
            · rw [dite_eq_left hlt]
            · rw [dite_eq_right hlt]
              obtain ⟨heq, hk4⟩ := eq_upSlot_of_not_lt 4 w hlt
              set k := missCoord (Fin.insertNth 4 true w.1)
              have hk3 : k ≠ 3 := fun hk3 ↦ hw3 (heq.trans (hk3 ▸ (by decide : upSlot 4 3 = w3Sub 3)))
              have hp2k : p2.1 k = true := (by decide : ∀ k' : Fin 5, k' ≠ 4 → k' ≠ 3 → (edgeY5 3 4 (by decide)).1 k' = true) k hk4 hk3
              rw [ite_eq_right (by rw [hp2k]; exact (fun h ↦ Bool.noConfusion h)), heq, uProf_upSlot P a' hk4]
        have hu4_cross : eval (uProf P a' 4) (topASub P) * eval (uProf P (update a' p2 t) 4) (topBSub P) =
            eval (uProf P (update a' p2 t) 4) (topASub P) * eval (uProf P a' 4) (topBSub P) := by
          have h2pt := eval_wronskianSub_two_point_diff' hMA (w3Sub 3) (uProf P a' 4)
            (uProf P (update a' p2 t) 4 (w3Sub 3)) (uProf P a' 4 (w3Sub 3))
          rw [update_eq_self, ← hu4_eq, hW4_y3, mul_zero] at h2pt
          linear_combination h2pt
        have hab_cross : eval (fun _ ↦ t) a0 * eval (fun _ ↦ a' p2) b0 =
            eval (fun _ ↦ a' p2) a0 * eval (fun _ ↦ t) b0 := by
          have hmul : eval (uProf P a' 4) (topBSub P) * eval (uProf P (update a' p2 t) 4) (topBSub P) *
              (eval (fun _ ↦ t) a0 * eval (fun _ ↦ a' p2) b0 - eval (fun _ ↦ a' p2) a0 * eval (fun _ ↦ t) b0) = 0 := by
            linear_combination
              eval (uProf P a' 4) (topBSub P) * eval (fun _ ↦ a' p2) b0 * hrel_t.1
              - eval (uProf P (update a' p2 t) 4) (topBSub P) * eval (fun _ ↦ t) b0 * hbase.1
              - eval (fun _ ↦ a' p2) b0 * eval (fun _ ↦ t) b0 * hu4_cross
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hbase.2.1 hrel_t.2.1))
        -- Since `a0, b0` are linear in the SINGLE variable `w₀₁`, `a0(t) * b0(s) = a0(s) * b0(t)` for `t ≠ s`
        -- immediately kills `pderiv w₀₁ a0 * b0 - a0 * pderiv w₀₁ b0`!
        have ha0_lin : ∃ ca da : K, a0 = C ca * X (w2Sub 0 1 (by decide)) + C da := by
          have hdec := eq_X_mul_pderiv_add_evalZeroVar (ha0_deg (w2Sub 0 1 (by decide)))
          obtain ⟨ca, hca⟩ := exists_C_of_vars_empty (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
            by_cases hwe : w = w2Sub 0 1 (by decide)
            · exact notMem_vars_pderiv_of_degreeOf_le_one (ha0_deg _) (hwe ▸ hw)
            · exact (hab_only_w01 w hwe).1 (vars_pderiv_subset _ a0 hw))
          obtain ⟨da, hda⟩ := exists_C_of_vars_empty (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
            by_cases hwe : w = w2Sub 0 1 (by decide)
            · exact notMem_vars_evalZeroVar _ a0 (hwe ▸ hw)
            · exact (hab_only_w01 w hwe).1 (vars_evalZeroVar_subset _ a0 hw))
          exact ⟨ca, da, by rw [hdec, hca, hda]; ring⟩
        have hb0_lin : ∃ cb db : K, b0 = C cb * X (w2Sub 0 1 (by decide)) + C db := by
          have hdec := eq_X_mul_pderiv_add_evalZeroVar (hb0_deg (w2Sub 0 1 (by decide)))
          obtain ⟨cb, hcb⟩ := exists_C_of_vars_empty (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
            by_cases hwe : w = w2Sub 0 1 (by decide)
            · exact notMem_vars_pderiv_of_degreeOf_le_one (hb0_deg _) (hwe ▸ hw)
            · exact (hab_only_w01 w hwe).2 (vars_pderiv_subset _ b0 hw))
          obtain ⟨db, hdb⟩ := exists_C_of_vars_empty (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
            by_cases hwe : w = w2Sub 0 1 (by decide)
            · exact notMem_vars_evalZeroVar _ b0 (hwe ▸ hw)
            · exact (hab_only_w01 w hwe).2 (vars_evalZeroVar_subset _ b0 hw))
          exact ⟨cb, db, by rw [hdec, hcb, hdb]; ring⟩
        obtain ⟨ca, da, ha0_eq⟩ := ha0_lin; obtain ⟨cb, db, hb0_eq⟩ := hb0_lin
        rw [ha0_eq, hb0_eq] at hab_cross
        simp only [map_add, map_mul, eval_C, eval_X] at hab_cross
        have hdet0 : ca * db - da * cb = 0 := by
          have hfac : (t - a' p2) * (ca * db - da * cb) = 0 := by linear_combination hab_cross
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ht_ne)
        rw [ha0_eq, hb0_eq]
        simp only [map_add, Derivation.leibniz, pderiv_C, pderiv_X_self, smul_eq_mul,  mul_zero, add_zero, mul_one]
        have h1 : C ca * (C cb * X (w2Sub 0 1 (by decide)) + C db) -
            (C ca * X (w2Sub 0 1 (by decide)) + C da) * C cb = C (ca * db - da * cb) := by
          rw [map_sub, map_mul, map_mul]; ring
        rw [h1, hdet0, map_zero]
      unfold wronskianSub
      rw [map_sub, map_mul, map_mul,
        evalZeroVar_pderiv' (by decide : w3Sub 0 ≠ w2Sub 0 1 (by decide)) (hAdeg _),
        evalZeroVar_pderiv' (by decide : w3Sub 0 ≠ w2Sub 0 1 (by decide)) (hBdeg _),
        hA0_fac, hB0_fac, Derivation.leibniz, Derivation.leibniz]
      simp only [smul_eq_mul]
      linear_combination g0 * g0 * hab_w01
    refine ⟨⟨hW1_y0, hW2_y0, hW3_y0⟩, const_solve_of_all_wronskian_zero_on_y0' h fun v hv0 ↦ ?_⟩
    by_cases hv01 : v = w2Sub 0 1 (by decide)
    · subst hv01; exact hW_w01
    · exact hW_all_but_w01 v hv0 hv01

/-! ## 5. Face-signature classification & elimination of Branch `(I-dead)` -/

/-- **Case 1 (`sig(F) = '****'`):** any irreducible factor `F ∣ B` with full signature `****`
propagates ANY one of the 5 `(I-dead)` Wronskians to `{W_{y₁}|_{y₀=0}, W_{y₂}|_{y₀=0}, W_{y₃}|_{y₀=0}}`
and thence to full **Branch `(II')`**! -/
theorem branchII'_of_full_star_F [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F) (hF_dvd : F ∣ topBSub P)
    (hF_star : ∀ d : Fin 4, (∃ v ∈ F.vars, v.1 d = false) ∧ (∃ v ∈ F.vars, v.1 d = true))
    (hdead :
      evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 0)) = 0 ∨
      evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 2)) = 0 ∨
      evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 0)) = 0 ∨
      evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 3)) = 0 ∨
      evalZeroVar (w3Sub 3) (wronskianSub P (w3Sub 0)) = 0) :
    IsBranchII' P := by
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hcop := coprime_topABSub h.irreducible h.fullSupport hMA
  -- For every `m`, every `r ≠ m` has `L_r` unkilled by `F(L_m)`.
  have hLr (m r : Fin 5) (hrm : r ≠ m) :
      ¬ rename (lowerInitSub m) F ∣ lowerA4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub m) F ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    have hex := (hF_star (dIdx5 m r hrm)).2
    refine ⟨?_, fun s ↦ not_dvd_lower_of_exists_bit_true hrm hex
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    rw [lowerA4_eq_rename_topASub hMA]
    exact not_dvd_lower_of_exists_bit_true hrm hex (topASub_ne_zero' h)
  -- For every `m` and every `i₀ ≠ m`, `U_{i₀}` is unconditionally nondegenerate on `H_m`!
  have hUnd (m i₀ : Fin 5) (hi₀m : i₀ ≠ m) :
      ¬ rename (lowerInitSub m) F ∣ clearedUpperZero P i₀ m (topASub P) ∨
      ¬ rename (lowerInitSub m) F ∣ clearedUpperZero P i₀ m (topBSub P) := by
    obtain ⟨v, hvF, hvb⟩ := (hF_star (dIdx5 m i₀ hi₀m)).1
    by_cases hA0 : evalZeroVar (upSlot i₀ m) (topASub P) ≠ 0
    · exact Or.inl (not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd hi₀m hvF hvb
        (fun r hrm _ ↦ ⟨(hLr m r hrm).1, fun _ ↦ (hLr m r hrm).2 _⟩) hAdeg hA0)
    · push Not at hA0
      have hB0 : evalZeroVar (upSlot i₀ m) (topBSub P) ≠ 0 := fun hB0 ↦ by
        have hXA : X (upSlot i₀ m) ∣ topASub P := ⟨pderiv (upSlot i₀ m) (topASub P), by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (upSlot i₀ m)); rwa [hA0, add_zero] at h1⟩
        have hXB : X (upSlot i₀ m) ∣ topBSub P := ⟨pderiv (upSlot i₀ m) (topBSub P), by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (upSlot i₀ m)); rwa [hB0, add_zero] at h1⟩
        have hu := hcop.2.2 (X (upSlot i₀ m)) hXA hXB
        obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
        have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
        simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01; exact zero_ne_one h01
      exact Or.inr (not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd hi₀m hvF hvb
        (fun r hrm _ ↦ ⟨(hLr m r hrm).1, fun _ ↦ (hLr m r hrm).2 _⟩) hBdeg hB0)
  -- Helper: `(0, 1) → IsBranchII' P`!
  have h_of_01 (h01 : evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 0)) = 0) : IsBranchII' P := by
    obtain ⟨v0, hv0F, hv0b⟩ := (hF_star 0).1
    have hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 1) (i₀ := 2) (u := 0) (r_tgt := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 0 2 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hv0F (by simpa [show dIdx5 1 0 (by decide) = 0 by decide] using hv0b) (hLr 1) (hUnd 1 2 (by decide))
        (fun r hr1 hr2 hpr ↦ by
          have hr0 : r = 0 := by revert r hr1 hr2 hpr; decide
          subst hr0; simpa [show upSlot 2 1 = w3Sub 1 by decide, show upSlot 2 0 = w3Sub 0 by decide] using h01)
        (fun r hr1 hr0 hr2 hpr ↦ by exfalso; revert r hr1 hr0 hr2 hpr; decide)
      simpa [show upSlot 0 1 = w3Sub 0 by decide, show upSlot 0 2 = w3Sub 1 by decide] using h0
    have hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 1) (i₀ := 3) (u := 0) (r_tgt := 3)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 0 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hv0F (by simpa [show dIdx5 1 0 (by decide) = 0 by decide] using hv0b) (hLr 1) (hUnd 1 3 (by decide))
        (fun r hr1 hr3 hpr ↦ by
          have hr0 : r = 0 := by revert r hr1 hr3 hpr; decide
          subst hr0; simpa [show upSlot 3 1 = w3Sub 1 by decide, show upSlot 3 0 = w3Sub 0 by decide] using h01)
        (fun r hr1 hr0 hr3 hpr ↦ by exfalso; revert r hr1 hr0 hr3 hpr; decide)
      simpa [show upSlot 0 1 = w3Sub 0 by decide, show upSlot 0 3 = w3Sub 2 by decide] using h0
    have hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 1) (i₀ := 4) (u := 0) (r_tgt := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 0 4 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hv0F (by simpa [show dIdx5 1 0 (by decide) = 0 by decide] using hv0b) (hLr 1) (hUnd 1 4 (by decide))
        (fun r hr1 hr4 hpr ↦ by
          have hr0 : r = 0 := by revert r hr1 hr4 hpr; decide
          subst hr0; simpa [show upSlot 4 1 = w3Sub 1 by decide, show upSlot 4 0 = w3Sub 0 by decide] using h01)
        (fun r hr1 hr0 hr4 hpr ↦ by exfalso; revert r hr1 hr0 hr4 hpr; decide)
      simpa [show upSlot 0 1 = w3Sub 0 by decide, show upSlot 0 4 = w3Sub 3 by decide] using h0
    exact branchII'_of_w3_zero_on_y0_and_F h hAs1 hBs1 hW1 hW2 hW3 hF_irr hF_dvd
      hv0F hv0b (fun r hr0 ↦ (hLr 0 r hr0).1) (fun r hr0 _ _ ↦ (hLr 0 r hr0).2 _)
      (hUnd 0 2 (by decide)) (Or.inl rfl) (hUnd 0 3 (by decide))
  -- Helper: `(2, 1) → (0, 1)`!
  have h_21_to_01 (h21 : evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 2)) = 0) :
      evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 0)) = 0 := by
    obtain ⟨v0, hv0F, hv0b⟩ := (hF_star 0).1
    obtain ⟨v2, hv2F, hv2b⟩ := (hF_star 2).1
    have h02 : evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 0)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 2) (i₀ := 0) (u := 3) (r_tgt := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 0 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hv2F (by simpa [show dIdx5 2 3 (by decide) = 2 by decide] using hv2b) (hLr 2) (hUnd 2 0 (by decide))
        (fun r hr2 hr0 hpr ↦ by
          have hr3 : r = 3 := by revert r hr2 hr0 hpr; decide
          subst hr3; simpa [show upSlot 0 2 = w3Sub 1 by decide, show upSlot 0 3 = w3Sub 2 by decide] using h21)
        (fun r hr2 hr3 hr0 hpr ↦ by exfalso; revert r hr2 hr3 hr0 hpr; decide)
      simpa [show upSlot 3 2 = w3Sub 2 by decide, show upSlot 3 0 = w3Sub 0 by decide] using h0
    have h12 : evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 1)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 2) (i₀ := 1) (u := 3) (r_tgt := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 1 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hv2F (by simpa [show dIdx5 2 3 (by decide) = 2 by decide] using hv2b) (hLr 2) (hUnd 2 1 (by decide))
        (fun r hr2 hr1 hpr ↦ by
          have hr3 : r = 3 := by revert r hr2 hr1 hpr; decide
          subst hr3; simpa [show upSlot 1 2 = w3Sub 1 by decide, show upSlot 1 3 = w3Sub 2 by decide] using h21)
        (fun r hr2 hr3 hr1 hpr ↦ by exfalso; revert r hr2 hr3 hr1 hpr; decide)
      simpa [show upSlot 3 2 = w3Sub 2 by decide, show upSlot 3 1 = w3Sub 1 by decide] using h0
    have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 2) (i₀ := 3) (u := 0) (r_tgt := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (w2Init 2 4 (by decide)) (by decide) (by decide) (by decide) (by decide)
      hv0F (by simpa [show dIdx5 2 0 (by decide) = 0 by decide] using hv0b) (hLr 2) (hUnd 2 3 (by decide))
      (fun r hr2 hr3 hpr ↦ by
        have hr01 : r = 0 ∨ r = 1 := by revert r hr2 hr3 hpr; decide
        rcases hr01 with rfl | rfl
        · simpa [show upSlot 3 2 = w3Sub 2 by decide, show upSlot 3 0 = w3Sub 0 by decide] using h02
        · simpa [show upSlot 3 2 = w3Sub 2 by decide, show upSlot 3 1 = w3Sub 1 by decide] using h12)
      (fun r hr2 hr0 hr1 hpr ↦ by
        have hr3 : r = 3 := by revert r hr2 hr0 hr1 hpr; decide
        subst hr3; simpa [show upSlot 0 2 = w3Sub 1 by decide, show upSlot 0 3 = w3Sub 2 by decide] using h21)
    simpa [show upSlot 0 2 = w3Sub 1 by decide, show upSlot 0 1 = w3Sub 0 by decide] using h0
  -- Helper: `(0, 2) → (2, 1)`!
  have h_02_to_21 (h02 : evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 0)) = 0) :
      evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 2)) = 0 := by
    obtain ⟨v0, hv0F, hv0b⟩ := (hF_star 0).1
    have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 2) (i₀ := 3) (u := 0) (r_tgt := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (edgeY5 0 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
      hv0F (by simpa [show dIdx5 2 0 (by decide) = 0 by decide] using hv0b) (hLr 2) (hUnd 2 3 (by decide))
      (fun r hr2 hr3 hpr ↦ by
        have hr0 : r = 0 := by revert r hr2 hr3 hpr; decide
        subst hr0; simpa [show upSlot 3 2 = w3Sub 2 by decide, show upSlot 3 0 = w3Sub 0 by decide] using h02)
      (fun r hr2 hr0 hr3 hpr ↦ by exfalso; revert r hr2 hr0 hr3 hpr; decide)
    simpa [show upSlot 0 2 = w3Sub 1 by decide, show upSlot 0 3 = w3Sub 2 by decide] using h0
  -- Helper: `(3, 2) → (0, 2)`!
  have h_32_to_02 (h32 : evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 3)) = 0) :
      evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 0)) = 0 := by
    obtain ⟨v1, hv1F, hv1b⟩ := (hF_star 1).1
    obtain ⟨v3, hv3F, hv3b⟩ := (hF_star 3).1
    have h03 : evalZeroVar (w3Sub 3) (wronskianSub P (w3Sub 0)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 3) (i₀ := 0) (u := 4) (r_tgt := 0)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 0 4 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hv3F (by simpa [show dIdx5 3 4 (by decide) = 3 by decide] using hv3b) (hLr 3) (hUnd 3 0 (by decide))
        (fun r hr3 hr0 hpr ↦ by
          have hr4 : r = 4 := by revert r hr3 hr0 hpr; decide
          subst hr4; simpa [show upSlot 0 3 = w3Sub 2 by decide, show upSlot 0 4 = w3Sub 3 by decide] using h32)
        (fun r hr3 hr4 hr0 hpr ↦ by exfalso; revert r hr3 hr4 hr0 hpr; decide)
      simpa [show upSlot 4 3 = w3Sub 3 by decide, show upSlot 4 0 = w3Sub 0 by decide] using h0
    have h13 : evalZeroVar (w3Sub 3) (wronskianSub P (w3Sub 1)) = 0 := by
      have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 3) (i₀ := 1) (u := 4) (r_tgt := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (edgeY5 1 4 (by decide)) (by decide) (by decide) (by decide) (by decide)
        hv3F (by simpa [show dIdx5 3 4 (by decide) = 3 by decide] using hv3b) (hLr 3) (hUnd 3 1 (by decide))
        (fun r hr3 hr1 hpr ↦ by
          have hr4 : r = 4 := by revert r hr3 hr1 hpr; decide
          subst hr4; simpa [show upSlot 1 3 = w3Sub 2 by decide, show upSlot 1 4 = w3Sub 3 by decide] using h32)
        (fun r hr3 hr4 hr1 hpr ↦ by exfalso; revert r hr3 hr4 hr1 hpr; decide)
      simpa [show upSlot 4 3 = w3Sub 3 by decide, show upSlot 4 1 = w3Sub 1 by decide] using h0
    have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 3) (i₀ := 4) (u := 1) (r_tgt := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (w2Init 2 3 (by decide)) (by decide) (by decide) (by decide) (by decide)
      hv1F (by simpa [show dIdx5 3 1 (by decide) = 1 by decide] using hv1b) (hLr 3) (hUnd 3 4 (by decide))
      (fun r hr3 hr4 hpr ↦ by
        have hr01 : r = 0 ∨ r = 1 := by revert r hr3 hr4 hpr; decide
        rcases hr01 with rfl | rfl
        · simpa [show upSlot 4 3 = w3Sub 3 by decide, show upSlot 4 0 = w3Sub 0 by decide] using h03
        · simpa [show upSlot 4 3 = w3Sub 3 by decide, show upSlot 4 1 = w3Sub 1 by decide] using h13)
      (fun r hr3 hr1 hr0 hpr ↦ by
        have hr4 : r = 4 := by revert r hr3 hr1 hr0 hpr; decide
        subst hr4; simpa [show upSlot 1 3 = w3Sub 2 by decide, show upSlot 1 4 = w3Sub 3 by decide] using h32)
    simpa [show upSlot 1 3 = w3Sub 2 by decide, show upSlot 1 0 = w3Sub 0 by decide] using h0
  -- Helper: `(0, 3) → (3, 2)`!
  have h_03_to_32 (h03 : evalZeroVar (w3Sub 3) (wronskianSub P (w3Sub 0)) = 0) :
      evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 3)) = 0 := by
    obtain ⟨v0, hv0F, hv0b⟩ := (hF_star 0).1
    have h0 := zeroSlot_propagate_on_F h hF_irr hF_dvd (m := 3) (i₀ := 4) (u := 0) (r_tgt := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (edgeY5 0 4 (by decide)) (by decide) (by decide) (by decide) (by decide)
      hv0F (by simpa [show dIdx5 3 0 (by decide) = 0 by decide] using hv0b) (hLr 3) (hUnd 3 4 (by decide))
      (fun r hr3 hr4 hpr ↦ by
        have hr0 : r = 0 := by revert r hr3 hr4 hpr; decide
        subst hr0; simpa [show upSlot 4 3 = w3Sub 3 by decide, show upSlot 4 0 = w3Sub 0 by decide] using h03)
      (fun r hr3 hr0 hr4 hpr ↦ by exfalso; revert r hr3 hr0 hr4 hpr; decide)
    simpa [show upSlot 0 3 = w3Sub 2 by decide, show upSlot 0 4 = w3Sub 3 by decide] using h0
  rcases hdead with h01 | h21 | h02 | h32 | h03
  · exact h_of_01 h01
  · exact h_of_01 (h_21_to_01 h21)
  · exact h_of_01 (h_21_to_01 (h_02_to_21 h02))
  · exact h_of_01 (h_21_to_01 (h_02_to_21 (h_32_to_02 h32)))
  · exact h_of_01 (h_21_to_01 (h_02_to_21 (h_32_to_02 (h_03_to_32 h03))))


end LeafBetaH2ClassAconstBranchIDeadInternal

end BranchIDead

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
