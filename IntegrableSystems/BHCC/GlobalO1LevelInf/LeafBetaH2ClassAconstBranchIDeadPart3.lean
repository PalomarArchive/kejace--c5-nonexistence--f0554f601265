module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart2

/-!
# Branch `(I-dead)`, Part 3: Bit-zero pullback and one-slot sweep helpers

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
/-- **Sub-branch 4a-2a (`y₁ ∣ B`, `∀ v ∈ F.vars, v.1 0 = false`, `F(L₂) ∣ lowerA4 0`):** impossible! -/
theorem not_F2_dvd_lowerA4_0_of_y1_dvd_B [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0)
    (hBy1 : evalZeroVar (w3Sub 1) (topBSub P) = 0)
    (hAy1_ne : evalZeroVar (w3Sub 1) (topASub P) ≠ 0)
    (hB0_ne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    {F : MvPolynomial NonTop4 K} (hF_irr : Irreducible F)
    (hF_dvd_rest : F ∣ pderiv (w3Sub 1) (topBSub P))
    (hFs1 : rename s1Collapse4 F = 0)
    (hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false)
    (hF2_dvd_A0 : rename (lowerInitSub 2) F ∣ lowerA4 (polyFn P) 0) :
    False := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  set B_rest := pderiv (w3Sub 1) (topBSub P)
  have hB_fac : topBSub P = X (w3Sub 1) * B_rest := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 1)); rwa [hBy1, add_zero] at h1
  have hBrest_deg : ∀ v, B_rest.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le hBne ⟨X (w3Sub 1), by rw [hB_fac, mul_comm]⟩ v).trans (hBdeg v)
  have hF_dvd : F ∣ topBSub P := dvd_trans hF_dvd_rest ⟨X (w3Sub 1), by rw [hB_fac, mul_comm]⟩
  have hF_deg : ∀ v, F.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hF_dvd v).trans (hBdeg v)
  obtain ⟨hF_no_m123, vstar, hvF, hv0⟩ := s1_irred_factor_no_minus123_no_plus0 h hF_irr hF_dvd hFs1
  set B₁ := evalZeroVar (w3Sub 0) B_rest
  set B₀₁ := pderiv (w3Sub 0) B_rest
  have hBrest_dec : B_rest = X (w3Sub 0) * B₀₁ + B₁ := eq_X_mul_pderiv_add_evalZeroVar (hBrest_deg (w3Sub 0))
  have hB0_eq : evalZeroVar (w3Sub 0) (topBSub P) = X (w3Sub 1) * B₁ := by
    rw [hB_fac, map_mul, evalZeroVar, aeval_X, ite_eq_right (by decide : w3Sub 1 ≠ w3Sub 0)]; rfl
  have hB₁_ne : B₁ ≠ 0 := right_ne_zero_of_mul (hB0_eq ▸ hB0_ne)
  set F2 := rename (lowerInitSub 2) F
  have hF2_irr : Irreducible F2 := irreducible_rename_of_injective (lowerInitSub_injective 2) hF_irr
  have hF2_prime : Prime F2 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF2_irr
  have hF2_nd_Lr (r : Fin 5) (hr2 : r ≠ 2) (hr0 : r ≠ 0) :
      ¬ F2 ∣ lowerA4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ F2 ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    have hd_ne : dIdx5 2 r hr2 ≠ 0 := by revert r hr2 hr0; decide
    have hex := hF_no_m123 (dIdx5 2 r hr2) hd_ne
    refine ⟨?_, fun s ↦ not_dvd_lower_of_exists_bit_true hr2 hex
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    rw [lowerA4_eq_rename_topASub hMA]
    exact not_dvd_lower_of_exists_bit_true hr2 hex (topASub_ne_zero' h)
  have hF2_nd_A2 : ¬ F2 ∣ lowerA4 (polyFn P) 2 := not_dvd_lowerA4_self h hF_irr hF_dvd 2
  have hF2_dvd_B2 : F2 ∣ lowerB4 (polyFn P) 2 := by
    rw [lowerB4_eq_rename_topBSub hMA]; obtain ⟨q, hq⟩ := hF_dvd
    exact ⟨rename (lowerInitSub 2) q, by rw [hq, map_mul]⟩
  -- Step 1: `¬ F2 ∣ lowerB4 0` by coprimality of `A, B` on `L₀`.
  have hF2_nd_B0 : ¬ F2 ∣ lowerB4 (polyFn P) 0 := fun hB0_dvd ↦ by
    have hA0_dvd : F2 ∣ rename (lowerInitSub 0) (topASub P) := by
      rw [← lowerA4_eq_rename_topASub hMA]; exact hF2_dvd_A0
    have hB0_dvd' : F2 ∣ rename (lowerInitSub 0) (topBSub P) := by
      rw [← lowerB4_eq_rename_topBSub hMA]; exact hB0_dvd
    let g0 := Function.invFun (lowerInitSub 0)
    have hg0 : g0 ∘ lowerInitSub 0 = id := funext (Function.leftInverse_invFun (lowerInitSub_injective 0))
    have hF2_in_L0 : ∀ w ∈ F2.vars, ∃ u : NonTop4, lowerInitSub 0 u = w := fun w hw ↦ by
      have hA0_ne : rename (lowerInitSub 0) (topASub P) ≠ 0 :=
        (fun h0 ↦ (topASub_ne_zero' h) (rename_injective _ (lowerInitSub_injective 0) (by rw [h0, map_zero])))
      have hw' : w ∈ (rename (lowerInitSub 0) (topASub P)).vars := by
        by_contra hn; exact notMem_vars_of_dvd hA0_ne hA0_dvd hn hw
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) (topASub P) hw')
      exact ⟨u, hu⟩
    have hF2_pull : rename (lowerInitSub 0) (rename g0 F2) = F2 := by
      rw [rename_rename]
      have h1 := rename_eq_of_eq_on_vars (f := F2) (g₁ := lowerInitSub 0 ∘ g0) (g₂ := id) fun w hw ↦ by
        obtain ⟨u, rfl⟩ := hF2_in_L0 w hw
        simp only [comp_apply, id_eq]
        exact congrArg (lowerInitSub 0) (Function.leftInverse_invFun (lowerInitSub_injective 0) u)
      rwa [rename_id] at h1
    have hdA : rename g0 F2 ∣ topASub P := by
      obtain ⟨q, hq⟩ := hA0_dvd
      have h1 := congrArg (rename g0) hq
      rw [map_mul, rename_rename, hg0, rename_id, AlgHom.id_apply] at h1
      exact ⟨rename g0 q, h1⟩
    have hdB : rename g0 F2 ∣ topBSub P := by
      obtain ⟨q, hq⟩ := hB0_dvd'
      have h1 := congrArg (rename g0) hq
      rw [map_mul, rename_rename, hg0, rename_id, AlgHom.id_apply] at h1
      exact ⟨rename g0 q, h1⟩
    have hu := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (rename g0 F2) hdA hdB
    exact hF2_irr.not_isUnit (by rw [← hF2_pull]; exact hu.map (rename (lowerInitSub 0)))
  -- Step 2: `¬ F2 ∣ clFull 0 A` and `B₀₁ = 0`.
  have hv_bit0 : vstar.1 (dIdx5 2 0 (by decide)) = false := by
    simpa [show dIdx5 2 0 (by decide) = (0 : Fin 4) by decide] using hv0
  have hF2_nd_Au0 : ¬ F2 ∣ clearedUpperZero P 0 2 (topASub P) :=
    not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (0 : Fin 5) ≠ 2) hvF hv_bit0
      (fun r hr2 hr0 ↦ ⟨(hF2_nd_Lr r hr2 hr0).1, fun _ ↦ (hF2_nd_Lr r hr2 hr0).2 _⟩) hAdeg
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
  have hB01_deg : ∀ v, (X (w3Sub 1) * B₀₁).degreeOf v ≤ 1 := fun v ↦ by
    have h1 : X (w3Sub 1) * B₀₁ = pderiv (w3Sub 0) (topBSub P) := by
      rw [hB_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    rw [h1]; exact (degreeOf_pderiv_le' (w3Sub 0) v _).trans (hBdeg v)
  have hcl2_B_eq : clFull P 2 (topBSub P) =
      lowerA4 (polyFn P) 0 * clearedUpperZero P 2 0 (X (w3Sub 1) * B₁) -
      lowerB4 (polyFn P) 0 * clearedUpperZero P 2 0 (X (w3Sub 1) * B₀₁) := by
    have hB1_deg : ∀ v, (X (w3Sub 1) * B₁).degreeOf v ≤ 1 := fun v ↦ by
      rw [← hB0_eq]; exact (degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hBdeg v)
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
  have hF2_dvd_cl2B01 : F2 ∣ clearedUpperZero P 2 0 (X (w3Sub 1) * B₀₁) := by
    have h1 : lowerB4 (polyFn P) 0 * clearedUpperZero P 2 0 (X (w3Sub 1) * B₀₁) =
        lowerA4 (polyFn P) 0 * clearedUpperZero P 2 0 (X (w3Sub 1) * B₁) - clFull P 2 (topBSub P) := by
      linear_combination hcl2_B_eq
    have hd : F2 ∣ lowerB4 (polyFn P) 0 * clearedUpperZero P 2 0 (X (w3Sub 1) * B₀₁) := by
      rw [h1]; exact dvd_sub (dvd_mul_of_dvd_left hF2_dvd_A0 _) hF2_dvd_cl2B
    exact (hF2_prime.dvd_or_dvd hd).resolve_left hF2_nd_B0
  have hB01_zero : B₀₁ = 0 := by
    have h0 := eq_zero_of_eval_on_Fm_bit0_false h (m := 2) (by decide) hF_irr hF_deg hF_bit0 hvF
      hF2_nd_Lr (G := (1 : MvPolynomial (InitialVertex 4) K))
      (fun hd ↦ hF2_irr.not_isUnit (isUnit_of_dvd_one hd))
      (X (w3Sub 1) * B₀₁) fun a hF1 hA' _ ↦ by
        set a' := update a (lowerInitSub 2 vstar)
          (-eval a (evalZeroVar (lowerInitSub 2 vstar) F2) / eval a (pderiv (lowerInitSub 2 vstar) F2))
        have hF2_deg : F2.degreeOf (lowerInitSub 2 vstar) ≤ 1 :=
          (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 2) vstar).le.trans (hF_deg vstar)
        obtain ⟨q, hq⟩ := hF2_dvd_cl2B01
        have hcl0 : eval a' (clearedUpperZero P 2 0 (X (w3Sub 1) * B₀₁)) = 0 := by
          rw [hq, map_mul, eval_ratSub_self hF2_deg a hF1, zero_mul]
        rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 2) hB01_deg a' hA'] at hcl0
        exact (mul_eq_zero.mp hcl0).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)
    have hfix : evalZeroVar (upSlot 2 0) (X (w3Sub 1) * B₀₁) = X (w3Sub 1) * B₀₁ := by
      have h1 : X (w3Sub 1) * B₀₁ = pderiv (w3Sub 0) (topBSub P) := by
        rw [hB_fac, Derivation.leibniz, pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
          smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
      rw [show upSlot 2 0 = w3Sub 0 by decide, h1]
      exact evalZeroVar_eq_self_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 0)))
    rw [hfix] at h0
    exact (mul_eq_zero.mp h0).resolve_left (X_ne_zero _)
  -- Step 3–6: Now `B_rest = B₁`, so `B = X y₁ * B₁` (`y₀ ∉ B₁.vars`).
  -- Cancel `-lowerB4 2` from `clFull_cross h 0 1` to get `F2 ∣ clFull 1 A`, hence `F2 ∣ clearedUpperZero P 1 0 (∂_{y₀} A)`!
  have hBrest_eq_B1 : B_rest = B₁ := by rw [hBrest_dec, hB01_zero, mul_zero, zero_add]
  have hB1_deg : ∀ v, B₁.degreeOf v ≤ 1 := hBrest_eq_B1 ▸ hBrest_deg
  have hcl1_B_eq : clFull P 1 (topBSub P) = -lowerB4 (polyFn P) 2 * clearedUpperZero P 1 2 B₁ := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ k : Fin 5, lowerA4 (polyFn P) k)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [lowerA4_eq_rename_topASub hMA]
        exact (fun h0 ↦ (topASub_ne_zero' h) (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero])))) fun a ha ↦ ?_)
    have hAall : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha) k (Finset.mem_univ k)
    rw [map_sub, map_mul, map_neg, eval_clFull 1 hBdeg a (fun k _ ↦ hAall k),
      eval_clearedUpperZero (by decide : (2 : Fin 5) ≠ 1) hB1_deg a (fun k _ _ ↦ hAall k)]
    have hB_ev : eval (uProf P a 1) (topBSub P) =
        (-eval a (lowerB4 (polyFn P) 2) / eval a (lowerA4 (polyFn P) 2)) *
        eval (update (uProf P a 1) (upSlot 1 2) 0) B₁ := by
      rw [hB_fac, hBrest_eq_B1, map_mul, eval_X, show w3Sub 1 = upSlot 1 2 by decide,
        uProf_upSlot P a (by decide : (2 : Fin 5) ≠ 1)]
      have hc : eval (uProf P a 1) B₁ = eval (update (uProf P a 1) (upSlot 1 2) 0) B₁ :=
        eval_congr_vars fun w hw ↦
          (by symm; apply update_of_ne; intro h_u; rw [h_u] at hw; rw [← hBrest_eq_B1, ← show w3Sub 1 = upSlot 1 2 by decide] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1)) hw)
      rw [hc]; rfl
    have hprod : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) =
        eval a (lowerA4 (polyFn P) 2) *
        (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 2, eval a (lowerA4 (polyFn P) k)) := by
      rw [← Finset.mul_prod_erase (a := 2) (Finset.univ.erase (1 : Fin 5)) (fun k ↦ eval a (lowerA4 (polyFn P) k)) (by decide)]
    rw [hB_ev, hprod]; have hA2 := hAall 2; field_simp [hA2]; ring
  have hA0_dvd_cl1B1 : lowerA4 (polyFn P) 0 ∣ clearedUpperZero P 1 2 B₁ := by
    have hnot_u10 : upSlot 1 0 ∉ B₁.vars := by
      rw [show upSlot 1 0 = w3Sub 0 by decide]; exact notMem_vars_evalZeroVar (w3Sub 0) B_rest
    have hdeg0 : B₁.degreeOf (upSlot 1 0) = 0 := by
      by_contra hne; exact hnot_u10 (mem_vars_iff_degreeOf_ne_zero.mpr hne)
    dsimp only [clearedUpperZero]
    refine Finset.dvd_sum fun d hd ↦ ?_
    refine dvd_mul_of_dvd_right ?_ _
    have hmem : upSlot 1 0 ∈ (Finset.univ : Finset NonTop4) := Finset.mem_univ _
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
    rw [dite_eq_right (not_lt_upSlot (by decide : (0 : Fin 5) ≠ 1)),
      missCoord_upSlot (by decide : (0 : Fin 5) ≠ 1), ite_eq_right (by decide : (0 : Fin 5) ≠ 2)]
    have hd0 : d (upSlot 1 0) = 0 := Nat.le_zero.mp ((monomial_le_degreeOf (upSlot 1 0) hd).trans ((degreeOf_evalZeroVar_le' (upSlot 1 2) (upSlot 1 0) B₁).trans hdeg0.le))
    rw [ite_eq_left hd0]
  have hcr01 := clFull_cross h 0 1
  rw [hcl0_B_eq, hBrest_eq_B1, hcl1_B_eq] at hcr01
  have hB2_ne : -lowerB4 (polyFn P) 2 ≠ 0 := neg_ne_zero.mpr (by
    rw [lowerB4_eq_rename_topBSub hMA]
    exact (fun h0 ↦ hBne (rename_injective _ (lowerInitSub_injective 2) (by rw [h0, map_zero]))))
  have hcancel : clFull P 0 (topASub P) * clearedUpperZero P 1 2 B₁ =
      clFull P 1 (topASub P) * clearedUpperZero P 0 2 B₁ := by
    have hmul : -lowerB4 (polyFn P) 2 *
        (clFull P 0 (topASub P) * clearedUpperZero P 1 2 B₁ -
          clFull P 1 (topASub P) * clearedUpperZero P 0 2 B₁) = 0 := by
      linear_combination hcr01
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hB2_ne)
  have hF2_nd_cl0B1 : ¬ F2 ∣ clearedUpperZero P 0 2 B₁ :=
    not_dvd_clearedUpperZero_on_F h hF_irr hF_dvd (by decide : (0 : Fin 5) ≠ 2) hvF hv_bit0
      (fun r hr2 hr0 ↦ ⟨(hF2_nd_Lr r hr2 hr0).1, fun _ ↦ (hF2_nd_Lr r hr2 hr0).2 _⟩) hB1_deg
      (by
        have hnot : upSlot 0 2 ∉ B₁.vars := by
          rw [show upSlot 0 2 = w3Sub 1 by decide, ← hBrest_eq_B1]
          exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 1))
        rwa [evalZeroVar_eq_self_of_notMem_vars hnot])
  have hF2_dvd_cl1A : F2 ∣ clFull P 1 (topASub P) := by
    have hd : F2 ∣ clFull P 1 (topASub P) * clearedUpperZero P 0 2 B₁ := by
      rw [← hcancel]; exact dvd_mul_of_dvd_right (dvd_trans hF2_dvd_A0 hA0_dvd_cl1B1) _
    exact (hF2_prime.dvd_or_dvd hd).resolve_right hF2_nd_cl0B1
  have hdec_cl1A : clFull P 1 (topASub P) =
      lowerA4 (polyFn P) 0 * clearedUpperZero P 1 0 (topASub P) -
      lowerB4 (polyFn P) 0 * clearedUpperZero P 1 0 (pderiv (w3Sub 0) (topASub P)) := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ k : Fin 5, lowerA4 (polyFn P) k)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
        rw [lowerA4_eq_rename_topASub hMA]
        exact (fun h0 ↦ (topASub_ne_zero' h) (rename_injective _ (lowerInitSub_injective k) (by rw [h0, map_zero])))) fun a ha ↦ ?_)
    have hAall : ∀ k : Fin 5, eval a (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using ha) k (Finset.mem_univ k)
    rw [map_sub, map_sub, map_mul, map_mul, eval_clFull 1 hAdeg a (fun k _ ↦ hAall k),
      eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hAdeg a (fun k _ _ ↦ hAall k),
      eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1)
        (fun v ↦ (degreeOf_pderiv_le' (w3Sub 0) v _).trans (hAdeg v)) a (fun k _ _ ↦ hAall k)]
    have hA_ev : eval (uProf P a 1) (topASub P) =
        eval (update (uProf P a 1) (upSlot 1 0) 0) (topASub P) +
        (-eval a (lowerB4 (polyFn P) 0) / eval a (lowerA4 (polyFn P) 0)) *
        eval (update (uProf P a 1) (upSlot 1 0) 0) (pderiv (w3Sub 0) (topASub P)) := by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0))
      have hc : eval (uProf P a 1) (pderiv (w3Sub 0) (topASub P)) =
          eval (update (uProf P a 1) (upSlot 1 0) 0) (pderiv (w3Sub 0) (topASub P)) :=
        eval_congr_vars fun w hw ↦
          (by symm; apply update_of_ne; intro h_u; rw [h_u] at hw; rw [← show w3Sub 0 = upSlot 1 0 by decide] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w3Sub 0)) hw)
      conv_lhs => rw [hdec]
      rw [map_add, map_mul, eval_X, eval_evalZeroVar, hc,
        show w3Sub 0 = upSlot 1 0 by decide, uProf_upSlot P a (by decide : (0 : Fin 5) ≠ 1)]
      unfold lowerZ; simp only [Function.comp_id]; ring
    have hprod : (∏ k ∈ Finset.univ.erase (1 : Fin 5), eval a (lowerA4 (polyFn P) k)) =
        eval a (lowerA4 (polyFn P) 0) *
        (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0, eval a (lowerA4 (polyFn P) k)) := by
      rw [← Finset.mul_prod_erase (a := 0) (Finset.univ.erase (1 : Fin 5)) (fun k ↦ eval a (lowerA4 (polyFn P) k)) (by decide)]
    rw [hA_ev, hprod]; have hA0 := hAall 0; field_simp [hA0]; ring
  have hF2_dvd_cl1A0 : F2 ∣ clearedUpperZero P 1 0 (pderiv (w3Sub 0) (topASub P)) := by
    have h1 : lowerB4 (polyFn P) 0 * clearedUpperZero P 1 0 (pderiv (w3Sub 0) (topASub P)) =
        lowerA4 (polyFn P) 0 * clearedUpperZero P 1 0 (topASub P) - clFull P 1 (topASub P) := by
      linear_combination hdec_cl1A
    have hd : F2 ∣ lowerB4 (polyFn P) 0 * clearedUpperZero P 1 0 (pderiv (w3Sub 0) (topASub P)) := by
      rw [h1]; exact dvd_sub (dvd_mul_of_dvd_left hF2_dvd_A0 _) hF2_dvd_cl1A
    exact (hF2_prime.dvd_or_dvd hd).resolve_left hF2_nd_B0
  -- Step 7: Rule out `∀ v ∈ F.vars, v.1 1 = true` via `n0c_topASub_ne_zero h`!
  have hex_v1 : ∃ v ∈ F.vars, v.1 1 = false := by
    by_contra hall; push Not at hall
    have h1true : ∀ v ∈ F.vars, v.1 1 = true := fun v hv ↦ by
      have h1 := hall v hv; revert h1; cases v.1 1 <;> simp
    have hren_p : rename (pairCollapse4 (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide))) F = 0 := by
      have heq : rename s1Collapse4 F =
          rename (pairCollapse4 (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide))) F :=
        rename_eq_of_eq_on_vars fun v hv ↦
          (by decide : ∀ u : NonTop4, u.1 1 = true →
            s1Collapse4 u = pairCollapse4 (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide)) u) v (h1true v hv)
      rwa [← heq]
    have hdvd_w : (X (w2Sub 1 2 (by decide)) - X (w2Sub 1 3 (by decide))) ∣ F :=
      sub_X_dvd_of_multiaffine_pairCollapse (by decide) (hF_deg _) hren_p
    have hdvd_A0 : rename (lowerInitSub 2) (X (w2Sub 1 2 (by decide)) - X (w2Sub 1 3 (by decide))) ∣
        rename (lowerInitSub 0) (topASub P) := by
      have h1 : rename (lowerInitSub 2) (X (w2Sub 1 2 (by decide)) - X (w2Sub 1 3 (by decide))) ∣ F2 := by
        obtain ⟨q, hq⟩ := hdvd_w
        exact ⟨rename (lowerInitSub 2) q, by rw [show F2 = rename (lowerInitSub 2) F from rfl, hq, map_mul]⟩
      exact dvd_trans h1 (by rw [← lowerA4_eq_rename_topASub hMA]; exact hF2_dvd_A0)
    have hmap : rename (lowerInitSub 2) (X (w2Sub 1 2 (by decide)) - X (w2Sub 1 3 (by decide)) : MvPolynomial NonTop4 K) =
        rename (lowerInitSub 0) (X (w2Sub 0 2 (by decide)) - X (w2Sub 0 3 (by decide))) := by
      simp only [map_sub, rename_X]; congr 1 <;> exact congrArg X (by decide)
    rw [hmap] at hdvd_A0
    obtain ⟨q, hq⟩ := hdvd_A0
    let g0 := Function.invFun (lowerInitSub 0)
    have hg0 : g0 ∘ lowerInitSub 0 = id := funext (Function.leftInverse_invFun (lowerInitSub_injective 0))
    have hA_dvd : (X (w2Sub 0 2 (by decide)) - X (w2Sub 0 3 (by decide))) ∣ topASub P := by
      have h1 := congrArg (rename g0) hq
      rw [map_mul, rename_rename, rename_rename, hg0, rename_id, AlgHom.id_apply, AlgHom.id_apply] at h1
      exact ⟨rename g0 q, h1⟩
    obtain ⟨qA, hqA⟩ := hA_dvd
    apply n0c_topASub_ne_zero h
    rw [hqA, map_mul, map_sub, rename_X, rename_X,
      show n0c (w2Sub 0 3 (by decide)) = n0c (w2Sub 0 2 (by decide)) by decide, sub_self, zero_mul]
  obtain ⟨v1, hv1F, hv1_bit⟩ := hex_v1
  -- Step 8: 2-slot Möbius sweep on `U₁` (`y₀ = 0, y₁ = Z₂ = 0`, sweeping `Z₃, Z₄` via `edgeY5 1 3, edgeY5 1 4`)
  -- gives `evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P)) = 0`!
  set x1 := lowerInitSub 2 v1
  have hx1_F2 : x1 ∈ F2.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 2) F v1).mpr hv1F
  have hF2_deg1 : F2.degreeOf x1 ≤ 1 :=
    (degreeOf_rename_of_injective (p := F) (lowerInitSub_injective 2) v1).le.trans (hF_deg v1)
  have hx1_bit1 : x1.1 1 = false := by
    rw [lowerInitSub_bit 2 1 (by decide) v1, show dIdx5 2 1 (by decide) = 1 by decide]; exact hv1_bit
  have hF2_bit0 : ∀ w ∈ F2.vars, w.1 0 = false := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 2) F hw)
    rw [lowerInitSub_bit 2 0 (by decide) v, show dIdx5 2 0 (by decide) = 0 by decide]; exact hF_bit0 v hv
  set Fm₀ := evalZeroVar x1 F2
  set Fm₁ := pderiv x1 F2
  have hFm₁_ne : Fm₁ ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one hF2_deg1 h0 hx1_F2
  let rs : Fin 2 → Fin 5 := ![3, 4]
  let es : Fin 2 → InitialVertex 4 := ![edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
  let ss : Fin 2 → NonTop4 := ![w3Sub 1, w3Sub 1]
  have hes_not_F2 (j : Fin 2) : es j ∉ F2.vars := fun hm ↦ by
    have hb := hF2_bit0 (es j) hm
    have ht : (es j).1 0 = true := by fin_cases j <;> decide
    rw [ht] at hb; exact (fun h ↦ Bool.noConfusion h) hb
  have hes_ne_x1 (j : Fin 2) : es j ≠ x1 := fun heq ↦ hes_not_F2 j (heq ▸ hx1_F2)
  have hA2cl_ne : ratSubClear Fm₀ Fm₁ x1 ((lowerA4 (polyFn P) 2).degreeOf x1) (lowerA4 (polyFn P) 2) ≠ 0 :=
    ratSubClear_ne_zero_of_not_dvd hF2_irr hF2_deg1 hx1_F2 hF2_nd_A2
  have hAcl_ne (j : Fin 2) :
      ratSubClear Fm₀ Fm₁ x1 ((lowerA4 (polyFn P) (rs j)).degreeOf x1) (lowerA4 (polyFn P) (rs j)) ≠ 0 :=
    ratSubClear_ne_zero_of_not_dvd hF2_irr hF2_deg1 hx1_F2
      (hF2_nd_Lr (rs j) (by fin_cases j <;> decide) (by fin_cases j <;> decide)).1
  have hWcl_ne (j : Fin 2) :
      ratSubClear Fm₀ Fm₁ x1
        ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf x1)
        (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) ≠ 0 :=
    ratSubClear_ne_zero_of_not_dvd hF2_irr hF2_deg1 hx1_F2
      ((hF2_nd_Lr (rs j) (by fin_cases j <;> decide) (by fin_cases j <;> decide)).2 (ss j))
  let H : MvPolynomial (InitialVertex 4) K :=
    Fm₁ * ratSubClear Fm₀ Fm₁ x1 ((lowerA4 (polyFn P) 2).degreeOf x1) (lowerA4 (polyFn P) 2) *
    (∏ j : Fin 2, ratSubClear Fm₀ Fm₁ x1 ((lowerA4 (polyFn P) (rs j)).degreeOf x1) (lowerA4 (polyFn P) (rs j))) *
    (∏ j : Fin 2, ratSubClear Fm₀ Fm₁ x1
      ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf x1)
      (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))))
  have hH_ne : H ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hFm₁_ne hA2cl_ne)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAcl_ne j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hWcl_ne j)
  set Q0 := evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P))
  have hQ0_van (a : InitialData 4 K) (haH : eval a H ≠ 0) :
      eval (update (update (uProf P (update a x1 (-eval a Fm₀ / eval a Fm₁)) 1) (upSlot 1 0) 0)
        (upSlot 1 2) 0) Q0 = 0 := by
    dsimp only [H] at haH; simp only [map_mul, map_prod] at haH
    have h1 := left_ne_zero_of_mul haH
    have h2 := left_ne_zero_of_mul h1
    have hFm₁ : eval a Fm₁ ≠ 0 := left_ne_zero_of_mul h2
    set a' := update a x1 (-eval a Fm₀ / eval a Fm₁)
    have hA2' : eval a' (lowerA4 (polyFn P) 2) ≠ 0 := by
      have hcl := right_ne_zero_of_mul h2
      rw [eval_ratSubClear Fm₀ Fm₁ x1 le_rfl a hFm₁] at hcl; exact right_ne_zero_of_mul hcl
    have hA' : ∀ k : Fin 5, k ≠ 1 → k ≠ 0 → eval a' (lowerA4 (polyFn P) k) ≠ 0 := by
      intro k hk1 hk0
      have hk : k = 2 ∨ k = rs 0 ∨ k = rs 1 := by dsimp only [rs]; revert k hk1 hk0; decide
      rcases hk with rfl | rfl | rfl
      · exact hA2'
      · have hAj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) 0 (Finset.mem_univ 0)
        rw [eval_ratSubClear Fm₀ Fm₁ x1 le_rfl a hFm₁] at hAj; exact right_ne_zero_of_mul hAj
      · have hAj := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h1) 1 (Finset.mem_univ 1)
        rw [eval_ratSubClear Fm₀ Fm₁ x1 le_rfl a hFm₁] at hAj; exact right_ne_zero_of_mul hAj
    obtain ⟨q, hq⟩ := hF2_dvd_cl1A0
    have hF2_0 : eval a' F2 = 0 := eval_ratSub_self hF2_deg1 a hFm₁
    have hcl0 : eval a' (clearedUpperZero P 1 0 (pderiv (w3Sub 0) (topASub P))) = 0 := by
      rw [hq, map_mul, hF2_0, zero_mul]
    rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1)
      (fun v ↦ (degreeOf_pderiv_le' (w3Sub 0) v _).trans (hAdeg v)) a' hA'] at hcl0
    have hA0_ev := (mul_eq_zero.mp hcl0).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun k hk ↦
        hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)
    obtain ⟨qB, hqB⟩ := hF2_dvd_B2
    have hB2_0 : eval a' (lowerB4 (polyFn P) 2) = 0 := by rw [hqB, map_mul, hF2_0, zero_mul]
    have hZ2_0 : uProf P a' 1 (upSlot 1 2) = 0 := by
      rw [uProf_upSlot P a' (by decide : (2 : Fin 5) ≠ 1)]; unfold lowerZ; simp only [Function.comp_id]; rw [hB2_0, neg_zero, zero_div]
    rw [show Q0 = evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P)) from rfl, eval_evalZeroVar,
      show w3Sub 1 = upSlot 1 2 by decide, update_idem]
    have hupd_eq : update (update (uProf P a' 1) (upSlot 1 0) 0) (upSlot 1 2) 0 =
        update (uProf P a' 1) (upSlot 1 0) 0 := by
      have hv : update (uProf P a' 1) (upSlot 1 0) 0 (upSlot 1 2) = 0 := by
        rw [update_of_ne (by decide : upSlot 1 2 ≠ upSlot 1 0), hZ2_0]
      funext w; by_cases hw : w = upSlot 1 2
      · subst hw; rw [update_self, hv]
      · rw [update_of_ne hw]
    rw [hupd_eq]; exact hA0_ev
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
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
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
  have hFm₀_upd (a : InitialData 4 K) (j : Fin 2) (t : K) :
      eval (update a (es j) t) Fm₀ = eval a Fm₀ :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_F2 j (vars_evalZeroVar_subset x1 F2 hw))
  have hFm₁_upd (a : InitialData 4 K) (j : Fin 2) (t : K) :
      eval (update a (es j) t) Fm₁ = eval a Fm₁ :=
    eval_congr_vars fun w hw ↦
      (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_F2 j (vars_pderiv_subset x1 F2 hw))
  have h1step (j : Fin 2) (b : InitialData 4 K) (hbH : eval b H ≠ 0)
      (S : MvPolynomial NonTop4 K)
      (hS : ∀ t : K, eval (update b (es j) t) H ≠ 0 →
        eval (update (update (uProf P (update (update b (es j) t) x1
          (-eval (update b (es j) t) Fm₀ / eval (update b (es j) t) Fm₁)) 1)
          (upSlot 1 0) 0) (upSlot 1 2) 0) S = 0) (z : K) :
      eval (update (update (update (uProf P (update b x1 (-eval b Fm₀ / eval b Fm₁)) 1)
        (upSlot 1 0) 0) (upSlot 1 2) 0) (upSlot 1 (rs j)) z) S = 0 := by
    set b' := update b x1 (-eval b Fm₀ / eval b Fm₁)
    have hbH' := hbH; dsimp only [H] at hbH'; simp only [map_mul, map_prod] at hbH'
    have hbFm₁ : eval b Fm₁ ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hbH'))
    have hbWcl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbH') j (Finset.mem_univ j)
    rw [eval_ratSubClear Fm₀ Fm₁ x1 le_rfl b hbFm₁] at hbWcl
    have hbW_ne : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) ≠ 0 :=
      right_ne_zero_of_mul hbWcl
    have he_eq : es j = lowerInitSub (rs j) (ss j) := by fin_cases j <;> decide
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
      aeval (fun w ↦ if w = upSlot 1 (rs j) then Polynomial.X
        else Polynomial.C (update (update (uProf P b' 1) (upSlot 1 0) 0) (upSlot 1 2) 0 w)) S
    have hev_p (zval : K) : p.eval zval =
        eval (update (update (update (uProf P b' 1) (upSlot 1 0) 0) (upSlot 1 2) 0)
          (upSlot 1 (rs j)) zval) S := by
      dsimp only [p]; clear hS
      induction S using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
        by_cases hw : w = upSlot 1 (rs j)
        · subst hw; simp
        · simp [hw]
    have hp0 : p = 0 := hmob p α β γ δ hdet q hq_ne fun t hqt _ ↦ by
      rw [hev_toUni] at hqt
      have hb't : update (update b (es j) t) x1
          (-eval (update b (es j) t) Fm₀ / eval (update b (es j) t) Fm₁) = update b' (es j) t := by
        rw [hFm₀_upd b j t, hFm₁_upd b j t, update_comm (hes_ne_x1 j)]
      have hcomp : update b' (es j) t ∘ lowerInitSub (rs j) =
          update (b' ∘ lowerInitSub (rs j)) (ss j) t := by
        funext w
        by_cases hw : w = ss j
        · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
        · rw [comp_apply, update_of_ne (fun he ↦ hw (lowerInitSub_injective (rs j) (he.trans he_eq))),
            update_of_ne hw, comp_apply]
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
      have hprof_eq : update (update (uProf P (update b' (es j) t) 1) (upSlot 1 0) 0) (upSlot 1 2) 0 =
          update (update (update (uProf P b' 1) (upSlot 1 0) 0) (upSlot 1 2) 0) (upSlot 1 (rs j))
            (-(γ * t + δ) / (α * t + β)) := by
        funext w
        by_cases hw2 : w = upSlot 1 2
        · subst hw2
          have hne : upSlot 1 2 ≠ upSlot 1 (rs j) := by fin_cases j <;> decide
          rw [update_self, update_of_ne hne, update_self]
        · rw [update_of_ne hw2]
          by_cases hw0 : w = upSlot 1 0
          · subst hw0
            have hne : upSlot 1 0 ≠ upSlot 1 (rs j) := by fin_cases j <;> decide
            rw [update_self, update_of_ne hne, update_of_ne hw2, update_self]
          · rw [update_of_ne hw0]
            have hpu : (es j).1 1 = false := by fin_cases j <;> decide
            rw [uProf_update_of_bit_false hMA b' 1 (es j) hpu t w]
            by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4
            · rw [dite_eq_left hw]
              have hne : w ≠ upSlot 1 (rs j) := fun h1 ↦
                not_lt_upSlot (by fin_cases j <;> decide : rs j ≠ 1) (h1 ▸ hw)
              rw [update_of_ne hne, update_of_ne hw2, update_of_ne hw0]
            · rw [dite_eq_right hw]
              obtain ⟨heq, hk1⟩ := eq_upSlot_of_not_lt 1 w hw
              set k := missCoord (Fin.insertNth 1 true w.1)
              by_cases hkr : k = rs j
              · have hpk : (es j).1 k = false := by rw [hkr, he_eq]; exact lowerInitSub_bit_self (rs j) (ss j)
                rw [ite_eq_left hpk, heq, hkr, update_self]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
              · have hpk : (es j).1 k = true := by
                  have : ∀ (j' : Fin 2) (k' : Fin 5), k' ≠ 1 → k' ≠ rs j' → (es j').1 k' = true := by
                    dsimp only [rs, es]; decide
                  exact this j k hk1 hkr
                rw [ite_eq_right (by rw [hpk]; exact (fun h ↦ Bool.noConfusion h))]
                have hne : w ≠ upSlot 1 (rs j) := fun h1 ↦
                  hkr (upSlot_injective 1 hk1 (by fin_cases j <;> decide) (heq.symm.trans h1))
                rw [update_of_ne hne, update_of_ne hw2, update_of_ne hw0, heq, uProf_upSlot P b' hk1]
      rw [hev_p, ← hprof_eq, ← hb't]; exact hS t hqt
    rw [← hev_p, hp0, Polynomial.eval_zero]
  have hsweep (a : InitialData 4 K) (haH : eval a H ≠ 0) (z₀ z₁ : K) :
      eval (update (update (update (update (uProf P (update a x1 (-eval a Fm₀ / eval a Fm₁)) 1)
        (upSlot 1 0) 0) (upSlot 1 2) 0) (upSlot 1 (rs 0)) z₀) (upSlot 1 (rs 1)) z₁) Q0 = 0 := by
    have hstep1 (b : InitialData 4 K) (hbH : eval b H ≠ 0) :
        eval (update (update (update (uProf P (update b x1 (-eval b Fm₀ / eval b Fm₁)) 1)
          (upSlot 1 0) 0) (upSlot 1 2) 0) (upSlot 1 (rs 1)) z₁) Q0 = 0 :=
      h1step 1 b hbH Q0 (fun t htH ↦ hQ0_van (update b (es 1) t) htH) z₁
    let Q1 : MvPolynomial NonTop4 K := aeval (update X (upSlot 1 (rs 1)) (C z₁)) Q0
    have hev_Q1 (g : NonTop4 → K) : eval g Q1 = eval (update g (upSlot 1 (rs 1)) z₁) Q0 := by
      dsimp only [Q1]
      induction Q0 using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]
        by_cases hw : w = upSlot 1 (rs 1)
        · subst hw; simp
        · simp [hw]
    have hstep0 := h1step 0 a haH Q1 (fun t htH ↦ by rw [hev_Q1]; exact hstep1 (update a (es 0) t) htH) z₀
    rw [hev_Q1] at hstep0; exact hstep0
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hH_ne
  let emb (g : NonTop4 → K) : InitialData 4 K := fun x ↦
    if hx : x.1 1 = true then
      g ⟨Fin.removeNth 1 x.1, removeNth_ne_top4V (1 : Fin 5) x⟩
    else a₀ x
  let H_on_g : MvPolynomial NonTop4 K :=
    aeval (fun x : InitialVertex 4 ↦
      if hx : x.1 1 = true then
        X ⟨Fin.removeNth 1 x.1, removeNth_ne_top4V (1 : Fin 5) x⟩
      else C (a₀ x)) H
  have hev_Hg (g : NonTop4 → K) : eval g H_on_g = eval (emb g) H := by
    dsimp only [H_on_g, emb]
    induction H using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | mul_X p₁ x hp₁ =>
      simp only [map_mul, aeval_X, eval_X, hp₁]
      by_cases hx : x.1 1 = true <;> simp [hx]
  have hHg_ne : H_on_g ≠ 0 := by
    intro h0
    let g₀ : NonTop4 → K := fun w ↦
      if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4 then a₀ ⟨Fin.insertNth 1 true w.1, hw⟩ else 0
    have hev := congrArg (MvPolynomial.eval g₀) h0
    rw [map_zero, hev_Hg] at hev
    have hemb : emb g₀ = a₀ := by
      funext x; dsimp only [emb, g₀]
      by_cases hx : x.1 1 = true
      · rw [dite_eq_left hx]
        have hx_eq : Fin.insertNth (1 : Fin 5) true (Fin.removeNth (1 : Fin 5) x.1) = x.1 := insertNth_removeNth_of_eq (1 : Fin 5) true x.1 hx
        have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true (Fin.removeNth 1 x.1)) < 4 := by
          rw [hx_eq]; exact x.2
        rw [dite_eq_left hlt]; exact congrArg a₀ (Subtype.ext hx_eq)
      · rw [dite_eq_right hx]
    rw [hemb] at hev; exact ha₀ hev
  have hQ0_zero : Q0 = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := H_on_g) hHg_ne fun g hg ↦ ?_
    rw [hev_Hg] at hg
    have hsw := hsweep (emb g) hg (g (upSlot 1 (rs 0))) (g (upSlot 1 (rs 1)))
    have hcongr : eval g Q0 =
        eval (update (update (update (update (uProf P
            (update (emb g) x1 (-eval (emb g) Fm₀ / eval (emb g) Fm₁)) 1)
            (upSlot 1 0) 0) (upSlot 1 2) 0)
            (upSlot 1 (rs 0)) (g (upSlot 1 (rs 0))))
            (upSlot 1 (rs 1)) (g (upSlot 1 (rs 1)))) Q0 := by
      refine eval_congr_vars fun w hw ↦ ?_
      have hw0 : w ≠ upSlot 1 0 := fun h1 ↦ by
        dsimp only [Q0] at hw
        rw [h1, show upSlot 1 0 = w3Sub 0 by decide] at hw
        exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w3Sub 0))
          (vars_evalZeroVar_subset (w3Sub 1) (pderiv (w3Sub 0) (topASub P)) hw)
      have hw2 : w ≠ upSlot 1 2 := fun h1 ↦ by
        dsimp only [Q0] at hw
        rw [h1, show upSlot 1 2 = w3Sub 1 by decide] at hw
        exact notMem_vars_evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub P)) hw
      by_cases hwr1 : w = upSlot 1 (rs 1)
      · subst hwr1; rw [update_self]
      · rw [update_of_ne hwr1]
        by_cases hwr0 : w = upSlot 1 (rs 0)
        · subst hwr0; rw [update_self]
        · rw [update_of_ne hwr0, update_of_ne hw2, update_of_ne hw0]
          have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4 := by
            have hall : ∀ u : NonTop4, u = upSlot 1 0 ∨ u = upSlot 1 2 ∨ u = upSlot 1 3 ∨
                u = upSlot 1 4 ∨ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by decide
            rcases hall w with h0 | h2 | h3 | h4 | hlt
            · exact absurd h0 hw0
            · exact absurd h2 hw2
            · exact absurd h3 hwr0
            · exact absurd h4 hwr1
            · exact hlt
          have hx_ne : x1 ≠ ⟨Fin.insertNth 1 true w.1, hlt⟩ := fun heq ↦ by
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
            simp only [Fin.insertNth_apply_same] at hb
            rw [hx1_bit1] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          rw [uProf_of_lt P _ 1 w hlt, update_of_ne hx_ne.symm]
          dsimp only [emb]
          rw [dite_eq_left (v5_insertNth_same 1 true w.1)]
          exact (congrArg g (Subtype.ext (v5_removeNth_insertNth 1 true w.1))).symm
    rw [hcongr, hsw]
  -- Step 9: Combine `evalZeroVar y₁ (∂_{y₀} A) = 0` with `hA01` → `evalZeroVar y₁ A = 0`!
  apply hAy1_ne
  have hdec := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le' (w3Sub 1) (w3Sub 0) _).trans (hAdeg (w3Sub 0)))
  dsimp only [Q0] at hQ0_zero
  rw [← evalZeroVar_pderiv' (by decide : w3Sub 1 ≠ w3Sub 0) (hAdeg (w3Sub 0)),
    hQ0_zero, mul_zero, zero_add, hA01] at hdec
  exact hdec

/-- Helper embedding of `bit 0 = false, w ≠ y₀` coordinates into `U_m` (`m ∈ {2, 3, 4}`). -/
def uEmbSub (m : Fin 5) (w : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth m true w.1) < 4 then ⟨Fin.insertNth m true w.1, hw⟩
  else lowerInitSub m w0Sub

theorem uEmbSub_lt {m : Fin 5} {w : NonTop4} (hw0 : w.1 0 = false) (hwy0 : w ≠ w3Sub 0) :
    Cube.weight (Fin.insertNth m true w.1) < 4 := by
  revert m w hw0 hwy0; decide

private theorem uEmbSub_bit0 {m : Fin 5} (hm0 : m ≠ 0) {w : NonTop4} (hw0 : w.1 0 = false)
    (hwy0 : w ≠ w3Sub 0) : (uEmbSub m w).1 0 = false := by
  unfold uEmbSub; rw [dite_eq_left (uEmbSub_lt hw0 hwy0)]
  revert m hm0 w hw0 hwy0; decide

theorem uEmbSub_bitm {m : Fin 5} {w : NonTop4} (hw0 : w.1 0 = false) (hwy0 : w ≠ w3Sub 0) :
    (uEmbSub m w).1 m = true := by
  unfold uEmbSub; rw [dite_eq_left (uEmbSub_lt hw0 hwy0)]; exact v5_insertNth_same m true w.1

private theorem uEmbSub_eval {P : MvPolynomial (Vertex 4) K} (m : Fin 5)
    {G : MvPolynomial NonTop4 K} (hG : ∀ w ∈ G.vars, w.1 0 = false ∧ w ≠ w3Sub 0)
    (a : InitialData 4 K) : eval (uProf P a m) G = eval a (rename (uEmbSub m) G) := by
  rw [eval_rename]
  refine eval_congr_vars fun w hw ↦ ?_
  have hlt := uEmbSub_lt (m := m) (hG w hw).1 (hG w hw).2
  rw [uProf_of_lt P a m w hlt, comp_apply]; unfold uEmbSub; rw [dite_eq_left hlt]

/-- Reusable pullback of `B(U_m) = 0` on `{H(L_m) = 0}` along `L₀` for `m ∈ {2, 3, 4}` when
`B = X y₁ * g * (b₀₁ * X y₀ + b₁)` and `evalZeroVar (upSlot 0 m) B = 0`! -/
theorem pullback_H_relation [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (_hBy1 : evalZeroVar (w3Sub 1) (topBSub P) = 0)
    {g b₁ b₀₁ : MvPolynomial NonTop4 K}
    (hB_fac : topBSub P = X (w3Sub 1) * g * (b₀₁ * X (w3Sub 0) + b₁))
    (hg_ne : g ≠ 0) (_hb₁_ne : b₁ ≠ 0) (hb₀₁_ne : b₀₁ ≠ 0)
    (hg_no0 : w3Sub 0 ∉ g.vars)
    (hb_bit0 : ∀ w ∈ b₁.vars ∪ b₀₁.vars, w.1 0 = false ∧ w ≠ w3Sub 0)
    (hb_cop : ∀ q, q ∣ b₁ → q ∣ b₀₁ → IsUnit q)
    {m : Fin 5} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (hBym : evalZeroVar (upSlot 0 m) (topBSub P) = 0)
    (hH_nd_A0 : ¬ rename (lowerInitSub m) (b₀₁ * X (w3Sub 0) + b₁) ∣ lowerA4 (polyFn P) 0) :
    let g0 := Function.invFun (lowerInitSub 0)
    let ψ := g0 ∘ lowerInitSub m
    let φ := g0 ∘ uEmbSub m
    rename ψ (b₀₁ * X (w3Sub 0) + b₁) ∣
      topASub P * rename φ b₁ - topBSub P * rename φ b₀₁ := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hm0 : m ≠ 0 := by rcases hm with rfl | rfl | rfl <;> decide
  set H := b₀₁ * X (w3Sub 0) + b₁
  have hH_dvd : H ∣ topBSub P := ⟨X (w3Sub 1) * g, by rw [hB_fac, mul_comm]⟩
  have hH_deg : ∀ v, H.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hH_dvd v).trans (hBdeg v)
  have hb₁_no0 : w3Sub 0 ∉ b₁.vars := fun hm' ↦ (hb_bit0 _ (Finset.mem_union_left _ hm')).2 rfl
  have hb₀₁_no0 : w3Sub 0 ∉ b₀₁.vars := fun hm' ↦ (hb_bit0 _ (Finset.mem_union_right _ hm')).2 rfl
  have hH_irr : Irreducible H :=
    irreducible_linear_graph hb₀₁_ne hb₀₁_no0 hb₁_no0 (fun q h0 h1 ↦ hb_cop q h1 h0)
  have hy0_H : w3Sub 0 ∈ H.vars := by
    have hpd : pderiv (w3Sub 0) H = b₀₁ := by
      rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, Derivation.leibniz,
        pderiv_X_self, pderiv_eq_zero_of_notMem_vars hb₀₁_no0, pderiv_eq_zero_of_notMem_vars hb₁_no0]
      simp
    by_contra hnot
    exact hb₀₁_ne (by rw [← hpd, pderiv_eq_zero_of_notMem_vars hnot])
  have hH_bit0 : ∀ v ∈ H.vars, v.1 0 = false := fun v hv ↦ by
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
      · exact (hb_bit0 v (Finset.mem_union_right _ h1a)).1
      · rw [vars_X, Finset.mem_singleton] at h1b; rw [h1b]; decide
    · exact (hb_bit0 v (Finset.mem_union_left _ h2)).1
  set Hm := rename (lowerInitSub m) H
  set xstar := lowerInitSub m (w3Sub 0)
  have hHm_irr : Irreducible Hm := irreducible_rename_of_injective (lowerInitSub_injective m) hH_irr
  have hHm_prime : Prime Hm := UniqueFactorizationMonoid.irreducible_iff_prime.mp hHm_irr
  have hHm_deg : Hm.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := H) (lowerInitSub_injective m) (w3Sub 0)).le.trans (hH_deg (w3Sub 0))
  have hxHm : xstar ∈ Hm.vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective m) H (w3Sub 0)).mpr hy0_H
  -- For every `r ≠ m, r ≠ 0`, `xstar.1 r = true` (`w3Sub 0 = 1110`), so `L_r` is 100% unkilled by `Hm`!
  have hnd_Lr (r : Fin 5) (hrm : r ≠ m) (hr0 : r ≠ 0) :
      ¬ Hm ∣ lowerA4 (polyFn P) r ∧
      ¬ Hm ∣ lowerB4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ Hm ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    have hbit : (w3Sub 0).1 (dIdx5 m r hrm) = true := by
      have hd_ne : dIdx5 m r hrm ≠ 0 := by rcases hm with rfl | rfl | rfl <;> revert r hrm hr0 <;> decide
      revert hd_ne; generalize dIdx5 m r hrm = d; intro hd; revert d hd; decide
    have hex : ∃ v ∈ H.vars, v.1 (dIdx5 m r hrm) = true := ⟨w3Sub 0, hy0_H, hbit⟩
    refine ⟨?_, ?_, fun s ↦ not_dvd_lower_of_exists_bit_true hrm hex
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    · rw [lowerA4_eq_rename_topASub hMA]
      exact not_dvd_lower_of_exists_bit_true hrm hex (topASub_ne_zero' h)
    · rw [lowerB4_eq_rename_topBSub hMA]
      exact not_dvd_lower_of_exists_bit_true hrm hex hBne
  -- `U₀` has `A(U₀)|_{upSlot 0 m = 0} ≠ 0` by coprimality of `A, B`!
  have hAym_ne : evalZeroVar (upSlot 0 m) (topASub P) ≠ 0 := fun hAym ↦ by
    have hXA : X (upSlot 0 m) ∣ topASub P := ⟨pderiv (upSlot 0 m) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (upSlot 0 m)); rwa [hAym, add_zero] at h1⟩
    have hXB : X (upSlot 0 m) ∣ topBSub P := ⟨pderiv (upSlot 0 m) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (upSlot 0 m)); rwa [hBym, add_zero] at h1⟩
    have hu := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (upSlot 0 m)) hXA hXB
    obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  have hHm_nd_Au0 : ¬ Hm ∣ clearedUpperZero P 0 m (topASub P) :=
    not_dvd_clearedUpperZero_on_F h hH_irr hH_dvd hm0.symm hy0_H
      (by
        have hd0 : dIdx5 m 0 hm0.symm = 0 := dIdx5_zero m hm0.symm
        rw [hd0]; decide)
      (fun r hrm hr0 ↦ ⟨(hnd_Lr r hrm hr0).1, fun _ ↦ (hnd_Lr r hrm hr0).2.2 _⟩) hAdeg hAym_ne
  -- `¬ Hm ∣ clearedUpperZero P m 0 g` via `eq_zero_of_eval_on_Fm_bit0_false`!
  have hg_deg : ∀ v, g.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le hBne ⟨X (w3Sub 1) * H, by rw [hB_fac]; ring⟩ v).trans (hBdeg v)
  have hHm_nd_gm : ¬ Hm ∣ clearedUpperZero P m 0 g := fun hdvd ↦ by
    have h0 := eq_zero_of_eval_on_Fm_bit0_false h hm0 hH_irr hH_deg hH_bit0 hy0_H
      (fun r hrm hr0 ↦ ⟨(hnd_Lr r hrm hr0).1, (hnd_Lr r hrm hr0).2.2⟩)
      (G := (1 : MvPolynomial (InitialVertex 4) K))
      (fun hd ↦ hHm_irr.not_isUnit (isUnit_of_dvd_one hd))
      g fun a hF1 hA' _ ↦ by
        set a' := update a xstar (-eval a (evalZeroVar xstar Hm) / eval a (pderiv xstar Hm))
        obtain ⟨q, hq⟩ := hdvd
        have hcl0 : eval a' (clearedUpperZero P m 0 g) = 0 := by
          rw [hq, map_mul, eval_ratSub_self hHm_deg a hF1, zero_mul]
        rw [eval_clearedUpperZero hm0.symm hg_deg a' hA'] at hcl0
        exact (mul_eq_zero.mp hcl0).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)
    have hup0 : upSlot m 0 = w3Sub 0 := by rcases hm with rfl | rfl | rfl <;> decide
    rw [hup0, evalZeroVar_eq_self_of_notMem_vars hg_no0] at h0
    exact hg_ne h0
  -- Combine non-divisibility into `D := lowerA4 m * lowerA4 0 * lowerA4 1 * lowerB4 1 * lowerA4 r' * ...`
  let D : MvPolynomial (InitialVertex 4) K :=
    (∏ r : Fin 5, lowerA4 (polyFn P) r) * lowerB4 (polyFn P) 1 *
    clearedUpperZero P 0 m (topASub P) * clearedUpperZero P m 0 g
  have hHm_nd_D : ¬ Hm ∣ D := by
    intro hd
    rcases hHm_prime.dvd_or_dvd hd with hd1 | hdg
    · rcases hHm_prime.dvd_or_dvd hd1 with hd2 | hdu0
      · rcases hHm_prime.dvd_or_dvd hd2 with hdA | hdB1
        · obtain ⟨r, _, hdr⟩ := (hHm_prime.dvd_finsetProd_iff _).mp hdA
          by_cases hrm : r = m
          · subst hrm; exact not_dvd_lowerA4_self h hH_irr hH_dvd r hdr
          · by_cases hr0 : r = 0
            · subst hr0; exact hH_nd_A0 hdr
            · exact (hnd_Lr r hrm hr0).1 hdr
        · exact (hnd_Lr 1 (by rcases hm with rfl | rfl | rfl <;> decide) (by decide)).2.1 hdB1
      · exact hHm_nd_Au0 hdu0
    · exact hHm_nd_gm hdg
  -- By `dvd_of_eval_ratSub_eq_zero`, `Hm ∣ lowerA4 0 * rename (uEmbSub m) b₁ - lowerB4 0 * rename (uEmbSub m) b₀₁`!
  have hHm_dvd_lin : Hm ∣
      lowerA4 (polyFn P) 0 * rename (uEmbSub m) b₁ - lowerB4 (polyFn P) 0 * rename (uEmbSub m) b₀₁ := by
    refine dvd_of_eval_ratSub_eq_zero_nd hHm_irr hHm_deg hxHm hHm_nd_D fun a hF1 hD' ↦ ?_
    set a' := update a xstar (-eval a (evalZeroVar xstar Hm) / eval a (pderiv xstar Hm))
    have hF0 : eval a' Hm = 0 := eval_ratSub_self hHm_deg a hF1
    have hD1 := left_ne_zero_of_mul (by simpa only [D, map_mul] using hD')
    have hgm_ne := right_ne_zero_of_mul (by simpa only [D, map_mul] using hD')
    have hD2 := left_ne_zero_of_mul hD1
    have hu0_ne := right_ne_zero_of_mul hD1
    have hAall : ∀ k : Fin 5, eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using left_ne_zero_of_mul hD2) k (Finset.mem_univ k)
    have hB1_ne : eval a' (lowerB4 (polyFn P) 1) ≠ 0 := right_ne_zero_of_mul hD2
    obtain ⟨q, hq⟩ := hH_dvd
    have hBm_0 : eval a' (lowerB4 (polyFn P) m) = 0 := by
      rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hF0, zero_mul]
    have hZm_0 : lowerZ P id a' m = 0 := by unfold lowerZ; simp only [Function.comp_id]; rw [hBm_0, neg_zero, zero_div]
    have hAu0 : eval (uProf P a' 0) (topASub P) ≠ 0 := by
      rw [eval_clearedUpperZero hm0 hAdeg a' (fun k _ _ ↦ hAall k)] at hu0_ne
      have hne := right_ne_zero_of_mul hu0_ne
      have hz : uProf P a' 0 (upSlot 0 m) = 0 := by rw [uProf_upSlot P a' hm0, hZm_0]
      exact eval_ne_zero_of_update_zero hz hne
    have hBu0 : eval (uProf P a' 0) (topBSub P) = 0 := by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (upSlot 0 m))
      rw [hBym, add_zero] at hdec
      rw [hdec, map_mul, eval_X, uProf_upSlot P a' hm0, hZm_0, zero_mul]
    have hcr := cross_uProf h a' hAall 0 m
    rw [hBu0, mul_zero] at hcr
    have hBum : eval (uProf P a' m) (topBSub P) = 0 := (mul_eq_zero.mp hcr).resolve_left hAu0
    rw [hB_fac, map_mul, map_mul, map_add, map_mul, eval_X, eval_X] at hBum
    have hy1_um : uProf P a' m (w3Sub 1) ≠ 0 := by
      have hm1 : (1 : Fin 5) ≠ m := by rcases hm with rfl | rfl | rfl <;> decide
      rw [show w3Sub 1 = upSlot m 1 by rcases hm with rfl | rfl | rfl <;> decide, uProf_upSlot P a' hm1]
      unfold lowerZ; exact div_ne_zero (neg_ne_zero.mpr hB1_ne) (hAall 1)
    have hg_um : eval (uProf P a' m) g ≠ 0 := by
      rw [eval_clearedUpperZero hm0.symm hg_deg a' (fun k _ _ ↦ hAall k)] at hgm_ne
      have hne := right_ne_zero_of_mul hgm_ne
      have hcongr : eval (update (uProf P a' m) (upSlot m 0) 0) g = eval (uProf P a' m) g :=
        eval_congr_vars fun w hw ↦
          update_of_ne (fun h1 ↦ hg_no0 (by
            rwa [← show upSlot m 0 = w3Sub 0 by rcases hm with rfl | rfl | rfl <;> decide, ← h1])) 0 _
      rwa [hcongr] at hne
    have hH_um : eval (uProf P a' m) b₀₁ * uProf P a' m (w3Sub 0) + eval (uProf P a' m) b₁ = 0 :=
      (mul_eq_zero.mp hBum).resolve_left (mul_ne_zero hy1_um hg_um)
    rw [show w3Sub 0 = upSlot m 0 by rcases hm with rfl | rfl | rfl <;> decide,
      uProf_upSlot P a' hm0.symm,
      uEmbSub_eval m (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) a',
      uEmbSub_eval m (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) a'] at hH_um
    unfold lowerZ at hH_um; simp only [Function.comp_id] at hH_um
    have hA0_ne := hAall 0
    rw [map_sub, map_mul, map_mul]
    have hmul : eval a' (lowerA4 (polyFn P) 0) *
        (eval a' (rename (uEmbSub m) b₀₁) * (-eval a' (lowerB4 (polyFn P) 0) / eval a' (lowerA4 (polyFn P) 0)) +
          eval a' (rename (uEmbSub m) b₁)) = 0 := by rw [hH_um, mul_zero]
    field_simp [hA0_ne] at hmul
    linear_combination hmul
  -- Pull back along `lowerInitSub 0`!
  let g0 := Function.invFun (lowerInitSub 0)
  have hg0 : g0 ∘ lowerInitSub 0 = id := funext (Function.leftInverse_invFun (lowerInitSub_injective 0))
  obtain ⟨q, hq⟩ := hHm_dvd_lin
  have h1 := congrArg (rename g0) hq
  rw [map_sub, map_mul, map_mul, map_mul, lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
    rename_rename, rename_rename, rename_rename, rename_rename, rename_rename,
    hg0, rename_id, AlgHom.id_apply, AlgHom.id_apply] at h1
  exact ⟨rename g0 q, h1⟩

set_option maxHeartbeats 800000 in
/-- Reusable 1-slot sweep on `{H(L_m) = 0}` for `(m, u) ∈ {(2, 4), (2, 3), (3, 4)}`:
if `B = X y₁ * g * (b₀₁ * X y₀ + b₁)` with `evalZeroVar (upSlot u m) g ≠ 0`, `vstar ∈ b₁.vars ∪ b₀₁.vars`
with `(lowerInitSub m vstar).1 u = false` and `(uEmbSub m vstar).1 u = false`, then `vstar ∉ b₁.vars ∧ vstar ∉ b₀₁.vars`! -/
theorem kill_var_on_H_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {g b₁ b₀₁ : MvPolynomial NonTop4 K}
    (hB_fac : topBSub P = X (w3Sub 1) * g * (b₀₁ * X (w3Sub 0) + b₁))
    (hg_ne : g ≠ 0) (hb₁_ne : b₁ ≠ 0) (hb₀₁_ne : b₀₁ ≠ 0)
    (hg_no0 : w3Sub 0 ∉ g.vars) (hg_no1 : w3Sub 1 ∉ g.vars)
    (hb_bit0 : ∀ w ∈ b₁.vars ∪ b₀₁.vars, w.1 0 = false ∧ w ≠ w3Sub 0)
    (hb_cop : ∀ q, q ∣ b₁ → q ∣ b₀₁ → IsUnit q)
    {m u : Fin 5} (hmu : (m = 2 ∧ u = 4) ∨ (m = 2 ∧ u = 3) ∨ (m = 3 ∧ u = 4))
    (hBym : evalZeroVar (upSlot 0 m) (topBSub P) = 0)
    (hg_nd : evalZeroVar (upSlot u m) g ≠ 0)
    (hH_nd_A0 : ¬ rename (lowerInitSub m) (b₀₁ * X (w3Sub 0) + b₁) ∣ lowerA4 (polyFn P) 0)
    {vstar : NonTop4} (hv_in : vstar ∈ b₁.vars ∪ b₀₁.vars)
    (hvx_u : (lowerInitSub m vstar).1 u = false) :
    False := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hm0 : m ≠ 0 := by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hne_mu : m ≠ u := by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  set H := b₀₁ * X (w3Sub 0) + b₁
  have hH_dvd : H ∣ topBSub P := ⟨X (w3Sub 1) * g, by rw [hB_fac, mul_comm]⟩
  have hH_deg : ∀ v, H.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hH_dvd v).trans (hBdeg v)
  have hb₁_no0 : w3Sub 0 ∉ b₁.vars := fun hm' ↦ (hb_bit0 _ (Finset.mem_union_left _ hm')).2 rfl
  have hb₀₁_no0 : w3Sub 0 ∉ b₀₁.vars := fun hm' ↦ (hb_bit0 _ (Finset.mem_union_right _ hm')).2 rfl
  have hH_irr : Irreducible H :=
    irreducible_linear_graph hb₀₁_ne hb₀₁_no0 hb₁_no0 (fun q h0 h1 ↦ hb_cop q h1 h0)
  have hy0_H : w3Sub 0 ∈ H.vars := by
    have hpd : pderiv (w3Sub 0) H = b₀₁ := by
      rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, Derivation.leibniz,
        pderiv_X_self, pderiv_eq_zero_of_notMem_vars hb₀₁_no0, pderiv_eq_zero_of_notMem_vars hb₁_no0]
      simp
    by_contra hnot; exact hb₀₁_ne (by rw [← hpd, pderiv_eq_zero_of_notMem_vars hnot])
  have hv_H : vstar ∈ H.vars := by
    -- Either `vstar ∈ b₁.vars` (shows up at `y₀ = 0`) or `vstar ∈ b₀₁.vars` (shows up in `∂_{y₀} H = b₀₁`)!
    rcases Finset.mem_union.mp hv_in with hv1 | hv01
    · have hez : evalZeroVar (w3Sub 0) H = b₁ := by
        rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, evalZeroVar, aeval_X,
          ite_eq_left rfl, mul_zero, zero_add]
        exact evalZeroVar_eq_self_of_notMem_vars hb₁_no0
      exact vars_evalZeroVar_subset (w3Sub 0) H (hez ▸ hv1)
    · have hpd : pderiv (w3Sub 0) H = b₀₁ := by
        rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, Derivation.leibniz,
          pderiv_X_self, pderiv_eq_zero_of_notMem_vars hb₀₁_no0, pderiv_eq_zero_of_notMem_vars hb₁_no0]
        simp
      exact vars_pderiv_subset (w3Sub 0) H (hpd ▸ hv01)
  have hH_bit0 : ∀ v ∈ H.vars, v.1 0 = false := fun v hv ↦ by
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
      · exact (hb_bit0 v (Finset.mem_union_right _ h1a)).1
      · rw [vars_X, Finset.mem_singleton] at h1b; rw [h1b]; decide
    · exact (hb_bit0 v (Finset.mem_union_left _ h2)).1
  set Hm := rename (lowerInitSub m) H
  set xstar := lowerInitSub m vstar
  have hHm_irr : Irreducible Hm := irreducible_rename_of_injective (lowerInitSub_injective m) hH_irr
  have hHm_prime : Prime Hm := UniqueFactorizationMonoid.irreducible_iff_prime.mp hHm_irr
  have hHm_deg : Hm.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := H) (lowerInitSub_injective m) vstar).le.trans (hH_deg vstar)
  have hxHm : xstar ∈ Hm.vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective m) H vstar).mpr hv_H
  have hHm_bit0 : ∀ w ∈ Hm.vars, w.1 0 = false := fun w hw ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) H hw)
    rw [lowerInitSub_bit m 0 hm0.symm v, dIdx5_zero m hm0.symm]
    exact hH_bit0 v hv
  have hnd_Lr (r : Fin 5) (hrm : r ≠ m) (hr0 : r ≠ 0) :
      ¬ Hm ∣ lowerA4 (polyFn P) r ∧ ¬ Hm ∣ lowerB4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ Hm ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    have hbit : (w3Sub 0).1 (dIdx5 m r hrm) = true := by
      have hd_ne : dIdx5 m r hrm ≠ 0 := by
        rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> revert r hrm hr0 <;> decide
      revert hd_ne; generalize dIdx5 m r hrm = d; intro hd; revert d hd; decide
    have hex : ∃ v ∈ H.vars, v.1 (dIdx5 m r hrm) = true := ⟨w3Sub 0, hy0_H, hbit⟩
    refine ⟨?_, ?_, fun s ↦ not_dvd_lower_of_exists_bit_true hrm hex
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    · rw [lowerA4_eq_rename_topASub hMA]
      exact not_dvd_lower_of_exists_bit_true hrm hex (topASub_ne_zero' h)
    · rw [lowerB4_eq_rename_topBSub hMA]
      exact not_dvd_lower_of_exists_bit_true hrm hex hBne
  -- Step 1: 1-slot sweep proves `¬ Hm ∣ clearedUpperZero P u m g`!
  have hg_deg : ∀ v, g.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le hBne ⟨X (w3Sub 1) * H, by rw [hB_fac]; ring⟩ v).trans (hBdeg v)
  have hHm_nd_gu : ¬ Hm ∣ clearedUpperZero P u m g := by
    intro hdvd
    -- The unique slot `r_rem ∈ {2, 3, 4} \ {m, u}` and its edge `e_rem = edgeY5 u r_rem` (`bit 0 = 1 ∉ Hm.vars`)!
    have hrem : ∃ (r_rem : Fin 5) (e_rem : InitialVertex 4) (s_rem : NonTop4),
        r_rem ≠ m ∧ r_rem ≠ 0 ∧ r_rem ≠ u ∧
        e_rem.1 0 = true ∧ e_rem.1 u = false ∧
        e_rem = lowerInitSub r_rem s_rem ∧
        ∀ w : NonTop4, w ≠ upSlot u m → w ≠ upSlot u r_rem → w ≠ w3Sub 0 → w ≠ w3Sub 1 →
          Cube.weight (Fin.insertNth u true w.1) < 4 := by
      rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨3, edgeY5 4 3 (by decide), w3Sub 3, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩
      · exact ⟨4, edgeY5 3 4 (by decide), w3Sub 3, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩
      · exact ⟨2, edgeY5 4 2 (by decide), w3Sub 3, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide⟩
    obtain ⟨r_rem, e_rem, s_rem, hrm_rem, hr0_rem, hru_rem, he0, heu, he_eq, hall_lt⟩ := hrem
    have he_not_Hm : e_rem ∉ Hm.vars := fun hm' ↦ by
      have hb := hHm_bit0 e_rem hm'; rw [he0] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have he_ne_xstar : e_rem ≠ xstar := fun heq ↦ he_not_Hm (heq ▸ hxHm)
    set Hm₀ := evalZeroVar xstar Hm
    set Hm₁ := pderiv xstar Hm
    have hHm₁_ne : Hm₁ ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one hHm_deg h0 hxHm
    have hnd_A_all (k : Fin 5) (hkm : k ≠ m) : ¬ Hm ∣ lowerA4 (polyFn P) k := by
      by_cases hk0 : k = 0
      · subst hk0; exact hH_nd_A0
      · exact (hnd_Lr k hkm hk0).1
    let Qpoly : MvPolynomial (InitialVertex 4) K :=
      Hm₁ *
      (∏ k ∈ (Finset.univ.erase u).erase m,
        ratSubClear Hm₀ Hm₁ xstar ((lowerA4 (polyFn P) k).degreeOf xstar) (lowerA4 (polyFn P) k)) *
      ratSubClear Hm₀ Hm₁ xstar
        ((rename (lowerInitSub r_rem) (wronskianSub P s_rem)).degreeOf xstar)
        (rename (lowerInitSub r_rem) (wronskianSub P s_rem))
    have hQpoly_ne : Qpoly ≠ 0 :=
      mul_ne_zero (mul_ne_zero hHm₁_ne (Finset.prod_ne_zero_iff.mpr fun k hk ↦
        ratSubClear_ne_zero_of_not_dvd hHm_irr hHm_deg hxHm (hnd_A_all k (Finset.mem_erase.mp hk).1)))
        (ratSubClear_ne_zero_of_not_dvd hHm_irr hHm_deg hxHm ((hnd_Lr r_rem hrm_rem hr0_rem).2.2 s_rem))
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
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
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
    have hHm₀_upd (a : InitialData 4 K) (t : K) : eval (update a e_rem t) Hm₀ = eval a Hm₀ :=
      eval_congr_vars fun w hw ↦
        (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact he_not_Hm (vars_evalZeroVar_subset xstar Hm hw))
    have hHm₁_upd (a : InitialData 4 K) (t : K) : eval (update a e_rem t) Hm₁ = eval a Hm₁ :=
      eval_congr_vars fun w hw ↦
        (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact he_not_Hm (vars_pderiv_subset xstar Hm hw))
    set g0 := evalZeroVar (upSlot u m) g
    have hstep (b : InitialData 4 K) (hbQ : eval b Qpoly ≠ 0) (z : K) :
        eval (update (update (uProf P (update b xstar (-eval b Hm₀ / eval b Hm₁)) u) (upSlot u m) 0)
          (upSlot u r_rem) z) g0 = 0 := by
      set b' := update b xstar (-eval b Hm₀ / eval b Hm₁)
      have hbQ' := hbQ; dsimp only [Qpoly] at hbQ'; simp only [map_mul, map_prod] at hbQ'
      have hbHm₁ : eval b Hm₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hbQ')
      have hbWcl := right_ne_zero_of_mul hbQ'
      rw [eval_ratSubClear Hm₀ Hm₁ xstar le_rfl b hbHm₁] at hbWcl
      have hbW_ne : eval b' (rename (lowerInitSub r_rem) (wronskianSub P s_rem)) ≠ 0 := right_ne_zero_of_mul hbWcl
      set α := eval (b' ∘ lowerInitSub r_rem) (pderiv s_rem (topASub P))
      set β := eval (b' ∘ lowerInitSub r_rem) (evalZeroVar s_rem (topASub P))
      set γ := eval (b' ∘ lowerInitSub r_rem) (pderiv s_rem (topBSub P))
      set δ := eval (b' ∘ lowerInitSub r_rem) (evalZeroVar s_rem (topBSub P))
      have hdet : α * δ - β * γ ≠ 0 := by
        have hW_eq : eval b' (rename (lowerInitSub r_rem) (wronskianSub P s_rem)) = α * δ - β * γ := by
          rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
          have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub r_rem))
            (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s_rem))
          have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub r_rem))
            (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s_rem))
          simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
        rwa [← hW_eq]
      let q : Polynomial K := toUni b e_rem Qpoly
      have hq_ne : q ≠ 0 := fun h0 ↦ hbQ (by
        have hev := congrArg (Polynomial.eval (b e_rem)) h0
        rw [Polynomial.eval_zero, hev_toUni, update_eq_self] at hev; exact hev)
      let p : Polynomial K :=
        aeval (fun w ↦ if w = upSlot u r_rem then Polynomial.X
          else Polynomial.C (update (uProf P b' u) (upSlot u m) 0 w)) g0
      have hev_p (zval : K) : p.eval zval =
          eval (update (update (uProf P b' u) (upSlot u m) 0) (upSlot u r_rem) zval) g0 := by
        dsimp only [p]
        induction g0 using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
          by_cases hw : w = upSlot u r_rem
          · subst hw; simp
          · simp [hw]
      have hp0 : p = 0 := hmob p α β γ δ hdet q hq_ne fun t hqt _ ↦ by
        rw [hev_toUni] at hqt
        have hb't : update (update b e_rem t) xstar
            (-eval (update b e_rem t) Hm₀ / eval (update b e_rem t) Hm₁) = update b' e_rem t := by
          rw [hHm₀_upd b t, hHm₁_upd b t, update_comm he_ne_xstar]
        have hcomp : update b' e_rem t ∘ lowerInitSub r_rem = update (b' ∘ lowerInitSub r_rem) s_rem t := by
          funext w
          by_cases hw : w = s_rem
          · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
          · simp only [comp_apply]
            rw [update_of_ne (fun he ↦ hw (lowerInitSub_injective r_rem (he.trans he_eq))),
              update_of_ne hw]; rfl
        have hAt : eval (update b' e_rem t) (lowerA4 (polyFn P) r_rem) = α * t + β := by
          rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub r_rem) s_rem t))
            (eq_X_mul_pderiv_add_evalZeroVar (hAdeg s_rem))
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub r_rem) s_rem t) (pderiv s_rem (topASub P)) = α :=
            eval_congr_vars fun w hw ↦
              (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg s_rem) hw)
          have hez : eval (update (b' ∘ lowerInitSub r_rem) s_rem t) (evalZeroVar s_rem (topASub P)) = β :=
            eval_congr_vars fun w hw ↦
              (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s_rem (topASub P) hw)
          rw [h1, hpd, hez]; ring
        have hBt : eval (update b' e_rem t) (lowerB4 (polyFn P) r_rem) = γ * t + δ := by
          rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
          have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub r_rem) s_rem t))
            (eq_X_mul_pderiv_add_evalZeroVar (hBdeg s_rem))
          simp only [map_add, map_mul, eval_X, update_self] at h1
          have hpd : eval (update (b' ∘ lowerInitSub r_rem) s_rem t) (pderiv s_rem (topBSub P)) = γ :=
            eval_congr_vars fun w hw ↦
              (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg s_rem) hw)
          have hez : eval (update (b' ∘ lowerInitSub r_rem) s_rem t) (evalZeroVar s_rem (topBSub P)) = δ :=
            eval_congr_vars fun w hw ↦
              (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar s_rem (topBSub P) hw)
          rw [h1, hpd, hez]; ring
        have hqt' := hqt; dsimp only [Qpoly] at hqt'; simp only [map_mul, map_prod] at hqt'
        have htHm₁ : eval (update b e_rem t) Hm₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hqt')
        have hA' : ∀ k : Fin 5, k ≠ u → k ≠ m → eval (update b' e_rem t) (lowerA4 (polyFn P) k) ≠ 0 := by
          intro k hku hkm
          have hAk := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul hqt')) k
            (Finset.mem_erase.mpr ⟨hkm, Finset.mem_erase.mpr ⟨hku, Finset.mem_univ k⟩⟩)
          rw [eval_ratSubClear Hm₀ Hm₁ xstar le_rfl _ htHm₁, hb't] at hAk
          exact right_ne_zero_of_mul hAk
        obtain ⟨q', hq'⟩ := hdvd
        have hcl0 : eval (update b' e_rem t) (clearedUpperZero P u m g) = 0 := by
          rw [hq', map_mul, ← hb't, eval_ratSub_self hHm_deg _ htHm₁, zero_mul]
        rw [eval_clearedUpperZero hne_mu hg_deg _ hA'] at hcl0
        have hg_0 := (mul_eq_zero.mp hcl0).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)
        have hcongr : eval (update (update (uProf P b' u) (upSlot u m) 0) (upSlot u r_rem)
            (-(γ * t + δ) / (α * t + β))) g0 = eval (update (uProf P (update b' e_rem t) u) (upSlot u m) 0) g0 := by
          refine eval_congr_vars fun w hw ↦ ?_
          have hwm : w ≠ upSlot u m := fun h1 ↦ notMem_vars_evalZeroVar (upSlot u m) g (by subst h1; exact hw)
          have hw0 : w ≠ w3Sub 0 := fun h1 ↦ hg_no0 (vars_evalZeroVar_subset (upSlot u m) g (by subst h1; exact hw))
          have hw1 : w ≠ w3Sub 1 := fun h1 ↦ hg_no1 (vars_evalZeroVar_subset (upSlot u m) g (by subst h1; exact hw))
          by_cases hwr : w = upSlot u r_rem
          · subst hwr
            rw [update_self, update_of_ne hwm, uProf_upSlot P _ hru_rem]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
          · rw [update_of_ne hwr, update_of_ne hwm, update_of_ne hwm]
            have hlt := hall_lt w hwm hwr hw0 hw1
            rw [uProf_of_lt P _ u w hlt, uProf_of_lt P _ u w hlt]
            have hne : (⟨Fin.insertNth u true w.1, hlt⟩ : InitialVertex 4) ≠ e_rem := fun h1 ↦ by
              have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 u) h1
              simp only [Fin.insertNth_apply_same] at hb; rw [heu] at hb; exact (fun h ↦ Bool.noConfusion h) hb
            exact (update_of_ne hne t b').symm
        rw [hev_p, hcongr, show g0 = evalZeroVar (upSlot u m) g from rfl, eval_evalZeroVar, update_idem]
        exact hg_0
      rw [← hev_p, hp0, Polynomial.eval_zero]
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQpoly_ne
    let emb (f : NonTop4 → K) : InitialData 4 K := fun x ↦
      if hx : x.1 u = true then f ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
      else a₀ x
    let Q_on_f : MvPolynomial NonTop4 K :=
      aeval (fun x : InitialVertex 4 ↦
        if hx : x.1 u = true then X ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩
        else C (a₀ x)) Qpoly
    have hev_Qf (f : NonTop4 → K) : eval f Q_on_f = eval (emb f) Qpoly := by
      dsimp only [Q_on_f, emb]
      induction Qpoly using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X p₁ x hp₁ =>
        simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hx : x.1 u = true <;> simp [hx]
    have hQf_ne : Q_on_f ≠ 0 := by
      intro h0
      let f₀ : NonTop4 → K := fun w ↦
        if hw : Cube.weight (Fin.insertNth u true w.1) < 4 then a₀ ⟨Fin.insertNth u true w.1, hw⟩ else 0
      have hev := congrArg (MvPolynomial.eval f₀) h0
      rw [map_zero, hev_Qf] at hev
      have hemb : emb f₀ = a₀ := by
        funext x; dsimp only [emb, f₀]
        by_cases hx : x.1 u = true
        · rw [dite_eq_left hx]
          have hx_eq : Fin.insertNth u true (Fin.removeNth u x.1) = x.1 := insertNth_removeNth_of_eq u true x.1 hx
          have hlt : Cube.weight (Fin.insertNth u true (Fin.removeNth u x.1)) < 4 := by rw [hx_eq]; exact x.2
          rw [dite_eq_left hlt]; exact congrArg a₀ (Subtype.ext hx_eq)
        · rw [dite_eq_right hx]
      rw [hemb] at hev; exact ha₀ hev
    apply hg_nd
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Q_on_f) hQf_ne fun f hf ↦ ?_
    rw [hev_Qf] at hf
    have hsw := hstep (emb f) hf (f (upSlot u r_rem))
    have hcongr : eval f g0 = eval (update (update (uProf P
        (update (emb f) xstar (-eval (emb f) Hm₀ / eval (emb f) Hm₁)) u)
        (upSlot u m) 0) (upSlot u r_rem) (f (upSlot u r_rem))) g0 := by
      refine eval_congr_vars fun w hw ↦ ?_
      have hwm : w ≠ upSlot u m := fun h1 ↦ notMem_vars_evalZeroVar (upSlot u m) g (by subst h1; exact hw)
      have hw0 : w ≠ w3Sub 0 := fun h1 ↦ hg_no0 (vars_evalZeroVar_subset (upSlot u m) g (by subst h1; exact hw))
      have hw1 : w ≠ w3Sub 1 := fun h1 ↦ hg_no1 (vars_evalZeroVar_subset (upSlot u m) g (by subst h1; exact hw))
      by_cases hwr : w = upSlot u r_rem
      · subst hwr; rw [update_self]
      · rw [update_of_ne hwr, update_of_ne hwm]
        have hlt := hall_lt w hwm hwr hw0 hw1
        have hx_ne : xstar ≠ ⟨Fin.insertNth u true w.1, hlt⟩ := fun heq ↦ by
          have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 u) heq
          simp only [Fin.insertNth_apply_same] at hb; rw [hvx_u] at hb; exact (fun h ↦ Bool.noConfusion h) hb
        rw [uProf_of_lt P _ u w hlt, update_of_ne hx_ne.symm]
        dsimp only [emb]; rw [dite_eq_left (v5_insertNth_same u true w.1)]
        exact (congrArg f (Subtype.ext (v5_removeNth_insertNth u true w.1))).symm
    rw [hcongr, hsw]
  -- Step 2: `Hm ∣ rename (uEmbSub m) b₁ * rename (uEmbSub u) b₀₁ - rename (uEmbSub m) b₀₁ * rename (uEmbSub u) b₁`!
  -- Wait: on `{Hm = 0}`, BOTH `b₁(U_m) + Z₀ b₀₁(U_m) = 0` AND `b₁(U_u) + Z₀ b₀₁(U_u) = 0`!
  have hAym_ne : evalZeroVar (upSlot 0 m) (topASub P) ≠ 0 := fun hAym ↦ by
    have hXA : X (upSlot 0 m) ∣ topASub P := ⟨pderiv (upSlot 0 m) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (upSlot 0 m)); rwa [hAym, add_zero] at h1⟩
    have hXB : X (upSlot 0 m) ∣ topBSub P := ⟨pderiv (upSlot 0 m) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (upSlot 0 m)); rwa [hBym, add_zero] at h1⟩
    have hu := (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (upSlot 0 m)) hXA hXB
    obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01; exact zero_ne_one h01
  have hHm_nd_Au0 : ¬ Hm ∣ clearedUpperZero P 0 m (topASub P) :=
    not_dvd_clearedUpperZero_on_F h hH_irr hH_dvd hm0.symm hy0_H
      (by rw [dIdx5_zero m hm0.symm]; decide)
      (fun r hrm hr0 ↦ ⟨(hnd_Lr r hrm hr0).1, fun _ ↦ (hnd_Lr r hrm hr0).2.2 _⟩) hAdeg hAym_ne
  have hHm_nd_gm : ¬ Hm ∣ clearedUpperZero P m 0 g := fun hdvd ↦ by
    have h0 := eq_zero_of_eval_on_Fm_bit0_false h hm0 hH_irr hH_deg hH_bit0 hy0_H
      (fun r hrm hr0 ↦ ⟨(hnd_Lr r hrm hr0).1, (hnd_Lr r hrm hr0).2.2⟩)
      (G := (1 : MvPolynomial (InitialVertex 4) K))
      (fun hd ↦ hHm_irr.not_isUnit (isUnit_of_dvd_one hd))
      g fun a hF1 hA' _ ↦ by
        set a' := update a (lowerInitSub m (w3Sub 0))
          (-eval a (evalZeroVar (lowerInitSub m (w3Sub 0)) Hm) / eval a (pderiv (lowerInitSub m (w3Sub 0)) Hm))
        have hdeg0 : Hm.degreeOf (lowerInitSub m (w3Sub 0)) ≤ 1 :=
          (degreeOf_rename_of_injective (p := H) (lowerInitSub_injective m) (w3Sub 0)).le.trans (hH_deg (w3Sub 0))
        obtain ⟨q, hq⟩ := hdvd
        have hcl0 : eval a' (clearedUpperZero P m 0 g) = 0 := by
          rw [hq, map_mul, eval_ratSub_self hdeg0 a hF1, zero_mul]
        rw [eval_clearedUpperZero hm0.symm hg_deg a' hA'] at hcl0
        exact (mul_eq_zero.mp hcl0).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hA' k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)
    have hup0 : upSlot m 0 = w3Sub 0 := by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rw [hup0, evalZeroVar_eq_self_of_notMem_vars hg_no0] at h0; exact hg_ne h0
  let D : MvPolynomial (InitialVertex 4) K :=
    (∏ r : Fin 5, lowerA4 (polyFn P) r) * lowerB4 (polyFn P) 1 *
    clearedUpperZero P 0 m (topASub P) * clearedUpperZero P m 0 g * clearedUpperZero P u m g
  have hHm_nd_D : ¬ Hm ∣ D := by
    intro hd
    rcases hHm_prime.dvd_or_dvd hd with hd1 | hdu
    · rcases hHm_prime.dvd_or_dvd hd1 with hd2 | hdm
      · rcases hHm_prime.dvd_or_dvd hd2 with hd3 | hdu0
        · rcases hHm_prime.dvd_or_dvd hd3 with hdA | hdB1
          · obtain ⟨r, _, hdr⟩ := (hHm_prime.dvd_finsetProd_iff _).mp hdA
            by_cases hrm : r = m
            · subst hrm; exact not_dvd_lowerA4_self h hH_irr hH_dvd r hdr
            · by_cases hr0 : r = 0
              · subst hr0; exact hH_nd_A0 hdr
              · exact (hnd_Lr r hrm hr0).1 hdr
          · exact (hnd_Lr 1 (by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide) (by decide)).2.1 hdB1
        · exact hHm_nd_Au0 hdu0
      · exact hHm_nd_gm hdm
    · exact hHm_nd_gu hdu
  -- Note `p_v := uEmbSub m vstar` has `bit m = 1 ∉ Hm.vars` AND `bit u = 0 ∉ (uEmbSub u).vars`!
  have hcross_dvd : Hm ∣
      rename (uEmbSub m) b₁ * rename (uEmbSub u) b₀₁ - rename (uEmbSub m) b₀₁ * rename (uEmbSub u) b₁ := by
    refine dvd_of_eval_ratSub_eq_zero_nd hHm_irr hHm_deg hxHm hHm_nd_D fun a hF1 hD' ↦ ?_
    set a' := update a xstar (-eval a (evalZeroVar xstar Hm) / eval a (pderiv xstar Hm))
    have hF0 : eval a' Hm = 0 := eval_ratSub_self hHm_deg a hF1
    have hD1 := left_ne_zero_of_mul (by simpa only [D, map_mul] using hD')
    have hgu_ne := right_ne_zero_of_mul (by simpa only [D, map_mul] using hD')
    have hD2 := left_ne_zero_of_mul hD1
    have hgm_ne := right_ne_zero_of_mul hD1
    have hD3 := left_ne_zero_of_mul hD2
    have hu0_ne := right_ne_zero_of_mul hD2
    have hAall : ∀ k : Fin 5, eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using left_ne_zero_of_mul hD3) k (Finset.mem_univ k)
    have hB1_ne : eval a' (lowerB4 (polyFn P) 1) ≠ 0 := right_ne_zero_of_mul hD3
    obtain ⟨q, hq⟩ := hH_dvd
    have hBm_0 : eval a' (lowerB4 (polyFn P) m) = 0 := by
      rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hF0, zero_mul]
    have hZm_0 : lowerZ P id a' m = 0 := by unfold lowerZ; simp only [Function.comp_id]; rw [hBm_0, neg_zero, zero_div]
    have hAu0 : eval (uProf P a' 0) (topASub P) ≠ 0 := by
      rw [eval_clearedUpperZero hm0 hAdeg a' (fun k _ _ ↦ hAall k)] at hu0_ne
      have hne := right_ne_zero_of_mul hu0_ne
      have hz : uProf P a' 0 (upSlot 0 m) = 0 := by rw [uProf_upSlot P a' hm0, hZm_0]
      exact eval_ne_zero_of_update_zero hz hne
    have hBu0 : eval (uProf P a' 0) (topBSub P) = 0 := by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (upSlot 0 m))
      rw [hBym, add_zero] at hdec
      rw [hdec, map_mul, eval_X, uProf_upSlot P a' hm0, hZm_0, zero_mul]
    have hBum : eval (uProf P a' m) (topBSub P) = 0 := by
      have hcr := cross_uProf h a' hAall 0 m; rw [hBu0, mul_zero] at hcr
      exact (mul_eq_zero.mp hcr).resolve_left hAu0
    have hBuu : eval (uProf P a' u) (topBSub P) = 0 := by
      have hcr := cross_uProf h a' hAall 0 u; rw [hBu0, mul_zero] at hcr
      exact (mul_eq_zero.mp hcr).resolve_left hAu0
    have hy1_m : uProf P a' m (w3Sub 1) ≠ 0 := by
      rw [show w3Sub 1 = upSlot m 1 by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
        uProf_upSlot P a' (by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
      unfold lowerZ; exact div_ne_zero (neg_ne_zero.mpr hB1_ne) (hAall 1)
    have hy1_u : uProf P a' u (w3Sub 1) ≠ 0 := by
      rw [show w3Sub 1 = upSlot u 1 by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
        uProf_upSlot P a' (by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)]
      unfold lowerZ; exact div_ne_zero (neg_ne_zero.mpr hB1_ne) (hAall 1)
    have hg_m : eval (uProf P a' m) g ≠ 0 := by
      rw [eval_clearedUpperZero hm0.symm hg_deg a' (fun k _ _ ↦ hAall k)] at hgm_ne
      have hne := right_ne_zero_of_mul hgm_ne
      have hc : eval (update (uProf P a' m) (upSlot m 0) 0) g = eval (uProf P a' m) g :=
        eval_congr_vars fun w hw ↦ update_of_ne (fun h1 ↦ hg_no0 (by
          rwa [← show upSlot m 0 = w3Sub 0 by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide, ← h1])) 0 _
      rwa [hc] at hne
    have hg_u : eval (uProf P a' u) g ≠ 0 := by
      rw [eval_clearedUpperZero hne_mu hg_deg a' (fun k _ _ ↦ hAall k)] at hgu_ne
      have hne := right_ne_zero_of_mul hgu_ne
      have hz : uProf P a' u (upSlot u m) = 0 := by rw [uProf_upSlot P a' hne_mu, hZm_0]
      exact eval_ne_zero_of_update_zero hz hne
    rw [hB_fac, map_mul, map_mul, map_add, map_mul, eval_X, eval_X] at hBum hBuu
    have hHm_ev := (mul_eq_zero.mp hBum).resolve_left (mul_ne_zero hy1_m hg_m)
    have hHu_ev := (mul_eq_zero.mp hBuu).resolve_left (mul_ne_zero hy1_u hg_u)
    rw [show w3Sub 0 = upSlot m 0 by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
      uProf_upSlot P a' hm0.symm,
      uEmbSub_eval m (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) a',
      uEmbSub_eval m (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) a'] at hHm_ev
    rw [show w3Sub 0 = upSlot u 0 by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
      uProf_upSlot P a' (by rcases hmu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide),
      uEmbSub_eval u (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) a',
      uEmbSub_eval u (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) a'] at hHu_ev
    rw [map_sub, map_mul, map_mul]
    linear_combination
      eval a' (rename (uEmbSub u) b₀₁) * hHm_ev - eval a' (rename (uEmbSub m) b₀₁) * hHu_ev
  -- Step 3: Differentiate `rename (uEmbSub m) b₁ * rename (uEmbSub u) b₀₁ - rename (uEmbSub m) b₀₁ * rename (uEmbSub u) b₁`
  -- wrt `pv := uEmbSub m vstar` (`bit m = 1 ∉ Hm.vars`, `bit u = 0 ∉ (uEmbSub u).vars`)!
  set pv := uEmbSub m vstar
  have hpv_bitm : pv.1 m = true := uEmbSub_bitm (hb_bit0 vstar hv_in).1 (hb_bit0 vstar hv_in).2
  have hpv_bitu : pv.1 u = false := by
    have h1 := hvx_u
    unfold pv uEmbSub; rw [dite_eq_left (uEmbSub_lt (hb_bit0 vstar hv_in).1 (hb_bit0 vstar hv_in).2)]
    rw [lowerInitSub_bit m u hne_mu.symm vstar] at h1
    have h2 : ∀ (m' u' : Fin 5) (h' : u' ≠ m') (v : NonTop4),
        (Fin.insertNth (α := fun _ ↦ Bool) m' true v.1) u' = v.1 (dIdx5 m' u' h') := by decide
    dsimp only; rw [h2 m u hne_mu.symm vstar]; exact h1
  have hpv_not_Hm : pv ∉ Hm.vars := fun hm' ↦ by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub m) H hm')
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) hv
    rw [lowerInitSub_bit_self m v, hpv_bitm] at hb; exact (fun h ↦ Bool.noConfusion h) hb
  have hpv_not_u (S : MvPolynomial NonTop4 K) (hS : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0) :
      pv ∉ (rename (uEmbSub u) S).vars := fun hm' ↦ by
    obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp (vars_rename (uEmbSub u) S hm')
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 u) hw
    rw [uEmbSub_bitm (hS w hwS).1 (hS w hwS).2, hpv_bitu] at hb; exact (fun h ↦ Bool.noConfusion h) hb
  obtain ⟨q, hq⟩ := hcross_dvd
  have hpd := congrArg (pderiv pv) hq
  rw [map_sub, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars hpv_not_Hm,
    pderiv_eq_zero_of_notMem_vars (hpv_not_u b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw))),
    pderiv_eq_zero_of_notMem_vars (hpv_not_u b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)))] at hpd
  simp only [smul_eq_mul, mul_zero,  zero_add, add_zero] at hpd
  -- Cross-multiply `hq` and `hpd` to eliminate `rename (uEmbSub u) b₀₁, b₁`!
  have hW_dvd : Hm ∣
      (pderiv pv (rename (uEmbSub m) b₁) * rename (uEmbSub m) b₀₁ -
        rename (uEmbSub m) b₁ * pderiv pv (rename (uEmbSub m) b₀₁)) *
      rename (uEmbSub u) b₀₁ := by
    refine ⟨rename (uEmbSub m) b₀₁ * pderiv pv q - pderiv pv (rename (uEmbSub m) b₀₁) * q, ?_⟩
    linear_combination rename (uEmbSub m) b₀₁ * hpd - pderiv pv (rename (uEmbSub m) b₀₁) * hq
  have hW_eq_zero : pderiv pv (rename (uEmbSub m) b₁) * rename (uEmbSub m) b₀₁ -
      rename (uEmbSub m) b₁ * pderiv pv (rename (uEmbSub m) b₀₁) = 0 := by
    -- `rename (uEmbSub m) _` ONLY uses `bit m = 1`, while `Hm` has `bit m = 0`!
    -- Wait: first show `¬ Hm ∣ rename (uEmbSub u) b₀₁`? Even easier: `Hm` has `x_y0 = lowerInitSub m y₀`,
    -- which has `bit m = 0` AND `bit u = 1` (`y₀ = 1110`), wait — `lowerInitSub m vstar` has `bit m = 0` AND `bit u = 0`!
    -- SO `xstar ∉ (rename (uEmbSub m) _).vars` AND `xstar ∉ (rename (uEmbSub u) b₀₁).vars`!!
    have hx_not_m (S : MvPolynomial NonTop4 K) (hS : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0) :
        xstar ∉ (rename (uEmbSub m) S).vars := fun hm' ↦ by
      obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp (vars_rename (uEmbSub m) S hm')
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) hw
      rw [uEmbSub_bitm (hS w hwS).1 (hS w hwS).2, lowerInitSub_bit_self m vstar] at hb
      exact (fun h ↦ Bool.noConfusion h) hb
    have hx_not_u : xstar ∉ (rename (uEmbSub u) b₀₁).vars := fun hm' ↦ by
      obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp (vars_rename (uEmbSub u) b₀₁ hm')
      have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 u) hw
      rw [uEmbSub_bitm (hb_bit0 w (Finset.mem_union_right _ hwS)).1 (hb_bit0 w (Finset.mem_union_right _ hwS)).2,
        hvx_u] at hb
      exact (fun h ↦ Bool.noConfusion h) hb
    have hprod_zero : (pderiv pv (rename (uEmbSub m) b₁) * rename (uEmbSub m) b₀₁ -
        rename (uEmbSub m) b₁ * pderiv pv (rename (uEmbSub m) b₀₁)) * rename (uEmbSub u) b₀₁ = 0 := by
      by_contra hne
      apply notMem_vars_of_dvd hne hW_dvd _ hxHm
      intro hm'
      rcases Finset.mem_union.mp (vars_mul _ _ hm') with hL | hR
      · rcases Finset.mem_union.mp (vars_sub_subset _ hL) with hL1 | hL2
        · rcases Finset.mem_union.mp (vars_mul _ _ hL1) with h1 | h2
          · exact hx_not_m b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) (vars_pderiv_subset pv _ h1)
          · exact hx_not_m b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) h2
        · rcases Finset.mem_union.mp (vars_mul _ _ hL2) with h1 | h2
          · exact hx_not_m b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) h1
          · exact hx_not_m b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) (vars_pderiv_subset pv _ h2)
      · exact hx_not_u hR
    have hb01_u_ne : rename (uEmbSub u) b₀₁ ≠ 0 := fun h0 ↦ hb₀₁_ne (by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_
      let a : InitialData 4 K := fun x ↦
        if hx : x.1 u = true then f ⟨Fin.removeNth u x.1, removeNth_ne_top4V u x⟩ else 0
      have hev := congrArg (MvPolynomial.eval a) h0; rw [map_zero, eval_rename] at hev
      have hc : eval (a ∘ uEmbSub u) b₀₁ = eval f b₀₁ := eval_congr_vars fun w hw ↦ by
        have hlt := uEmbSub_lt (m := u) (hb_bit0 w (Finset.mem_union_right _ hw)).1 (hb_bit0 w (Finset.mem_union_right _ hw)).2
        simp only [comp_apply, uEmbSub, dite_eq_left hlt, a, dite_eq_left (v5_insertNth_same u true w.1)]
        exact congrArg f (Subtype.ext (v5_removeNth_insertNth u true w.1))
      rwa [hc] at hev)
    exact (mul_eq_zero.mp hprod_zero).resolve_right hb01_u_ne
  -- Pull back `hW_eq_zero` to `pderiv vstar b₁ * b₀₁ - b₁ * pderiv vstar b₀₁ = 0`!
  have hW_pull : pderiv vstar b₁ * b₀₁ - b₁ * pderiv vstar b₀₁ = 0 := by
    have huniq : ∀ w : NonTop4, w ∈ b₁.vars ∪ b₀₁.vars → (uEmbSub m w = pv ↔ w = vstar) := fun w hw ↦ by
      constructor
      · intro heq
        have hlt1 := uEmbSub_lt (m := m) (hb_bit0 w hw).1 (hb_bit0 w hw).2
        have hlt2 := uEmbSub_lt (m := m) (hb_bit0 vstar hv_in).1 (hb_bit0 vstar hv_in).2
        dsimp only [pv, uEmbSub] at heq; rw [dite_eq_left hlt1, dite_eq_left hlt2] at heq
        have h1 := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth m x.1) heq
        exact Subtype.ext (by simpa [Fin.removeNth_insertNth] using h1)
      · rintro rfl; rfl
    have hpd_ren (S : MvPolynomial NonTop4 K) (hS : S.vars ⊆ b₁.vars ∪ b₀₁.vars) :
        pderiv pv (rename (uEmbSub m) S) = rename (uEmbSub m) (pderiv vstar S) := by
      set gfun : NonTop4 → InitialVertex 4 :=
        fun w ↦ if w ∈ b₁.vars ∪ b₀₁.vars then uEmbSub m w else lowerInitSub m w0Sub
      have h1 : rename (uEmbSub m) S = rename gfun S :=
        rename_eq_of_eq_on_vars fun w hw ↦ (ite_eq_left (hS hw)).symm
      have h2 : rename (uEmbSub m) (pderiv vstar S) = rename gfun (pderiv vstar S) :=
        rename_eq_of_eq_on_vars fun w hw ↦ (ite_eq_left (hS (vars_pderiv_subset vstar S hw))).symm
      rw [h1, h2]
      have hval : gfun vstar = pv := ite_eq_left hv_in
      rw [← hval]
      refine pderiv_rename_unique (f := gfun) (v := vstar) (fun w ↦ ?_) S
      rw [hval]
      by_cases hw : w ∈ b₁.vars ∪ b₀₁.vars
      · dsimp only [gfun]; rw [ite_eq_left hw]; exact huniq w hw
      · dsimp only [gfun]; rw [ite_eq_right hw]
        refine ⟨fun heq ↦ ?_, fun heq ↦ absurd (heq ▸ hv_in) hw⟩
        have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
        rw [lowerInitSub_bit_self m w0Sub, hpv_bitm] at hb; exact absurd hb (fun h ↦ Bool.noConfusion h)
    rw [hpd_ren b₁ Finset.subset_union_left, hpd_ren b₀₁ Finset.subset_union_right,
      ← map_mul, ← map_mul, ← map_sub] at hW_eq_zero
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_
    let a : InitialData 4 K := fun x ↦
      if hx : x.1 m = true then f ⟨Fin.removeNth m x.1, removeNth_ne_top4V m x⟩ else 0
    have hev := congrArg (MvPolynomial.eval a) hW_eq_zero; rw [map_zero, eval_rename] at hev
    have hc : eval (a ∘ uEmbSub m) (pderiv vstar b₁ * b₀₁ - b₁ * pderiv vstar b₀₁) =
        eval f (pderiv vstar b₁ * b₀₁ - b₁ * pderiv vstar b₀₁) := eval_congr_vars fun w hw ↦ by
      have hw_in : w ∈ b₁.vars ∪ b₀₁.vars := by
        rcases Finset.mem_union.mp (vars_sub_subset _ hw) with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
          · exact Finset.mem_union_left _ (vars_pderiv_subset vstar b₁ h1a)
          · exact Finset.mem_union_right _ h1b
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h2a | h2b
          · exact Finset.mem_union_left _ h2a
          · exact Finset.mem_union_right _ (vars_pderiv_subset vstar b₀₁ h2b)
      have hlt := uEmbSub_lt (m := m) (hb_bit0 w hw_in).1 (hb_bit0 w hw_in).2
      simp only [comp_apply, uEmbSub, dite_eq_left hlt, a, dite_eq_left (v5_insertNth_same m true w.1)]
      exact congrArg f (Subtype.ext (v5_removeNth_insertNth m true w.1))
    rwa [hc] at hev
  have hb₁_deg : b₁.degreeOf vstar ≤ 1 := by
    have hB1_eq : evalZeroVar (w3Sub 0) (topBSub P) = X (w3Sub 1) * g * b₁ := by
      rw [hB_fac]; dsimp only [H]; rw [map_mul, map_mul, map_add, map_mul,
        show evalZeroVar (w3Sub 0) (X (w3Sub 1) : MvPolynomial NonTop4 K) = X (w3Sub 1) by simp [evalZeroVar, show w3Sub 1 ≠ w3Sub 0 by decide],
        show evalZeroVar (w3Sub 0) (X (w3Sub 0) : MvPolynomial NonTop4 K) = 0 by simp [evalZeroVar],
        mul_zero, zero_add, evalZeroVar_eq_self_of_notMem_vars hg_no0, evalZeroVar_eq_self_of_notMem_vars hb₁_no0]
    exact (degreeOf_dvd_le (by rw [hB1_eq]; exact mul_ne_zero (mul_ne_zero (X_ne_zero _) hg_ne) hb₁_ne)
      ⟨X (w3Sub 1) * g, by rw [hB1_eq, mul_comm]⟩ vstar).trans
      ((degreeOf_evalZeroVar_le' (w3Sub 0) vstar _).trans (hBdeg vstar))
  have hb₀₁_deg : b₀₁.degreeOf vstar ≤ 1 := by
    have hpd : pderiv (w3Sub 0) (topBSub P) = X (w3Sub 1) * g * b₀₁ := by
      rw [hB_fac, Derivation.leibniz, Derivation.leibniz,
        pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), pderiv_eq_zero_of_notMem_vars hg_no0,
        map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hb₀₁_no0,
        pderiv_eq_zero_of_notMem_vars hb₁_no0]
      simp
    exact (degreeOf_dvd_le (by rw [hpd]; exact mul_ne_zero (mul_ne_zero (X_ne_zero _) hg_ne) hb₀₁_ne)
      ⟨X (w3Sub 1) * g, by rw [hpd, mul_comm]⟩ vstar).trans
      ((degreeOf_pderiv_le' (w3Sub 0) vstar _).trans (hBdeg vstar))
  have hnot := notMem_vars_of_coprime_wron_zero hb₁_ne hb_cop hb₁_deg hb₀₁_deg (by linear_combination -hW_pull)
  rcases Finset.mem_union.mp hv_in with h1 | h2
  · exact hnot.1 h1
  · exact hnot.2 h2


end LeafBetaH2ClassAconstBranchIDeadInternal

end BranchIDead

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
