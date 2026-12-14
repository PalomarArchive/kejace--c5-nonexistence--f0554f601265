module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart7

/-!
# Branch `(I-dead)`, Part 8: Case 3c nondegeneracy and the public branch-elimination theorems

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

private lemma mobius_poly_eq_zero [Infinite K] (p : Polynomial K) (α β γ δ : K)
    (hdet' : α * δ - β * γ ≠ 0) (q : Polynomial K) (hq : q ≠ 0)
    (hp : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) :
    p = 0 := by
  classical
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

private lemma case3c_U1_cl_g_of_both_dvd [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {g : MvPolynomial NonTop4 K} {a₀ a₁ b₀ b₁ : K}
    (hA0_eq : evalZeroVar (w3Sub 0) (topASub P) = g * (C a₀ + C a₁ * X (w3Sub 3)))
    (hB0_eq : evalZeroVar (w3Sub 0) (topBSub P) = g * (C b₀ + C b₁ * X (w3Sub 3)))
    (hdet : a₁ * b₀ - a₀ * b₁ ≠ 0) (hg_deg : ∀ v, g.degreeOf v ≤ 1)
    (hb_irr : Irreducible (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K))
    (hy3_b : w3Sub 3 ∈ (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K).vars)
    (hb_dvd_B : (C b₀ + C b₁ * X (w3Sub 3)) ∣ topBSub P)
    (hA_nd : ∀ r : Fin 5, ¬ rename (lowerInitSub 0) (C b₀ + C b₁ * X (w3Sub 3)) ∣ lowerA4 (polyFn P) r)
    (hboth : rename (lowerInitSub 0) (C b₀ + C b₁ * X (w3Sub 3)) ∣ clearedUpperZero P 1 0 (topASub P) ∧
             rename (lowerInitSub 0) (C b₀ + C b₁ * X (w3Sub 3)) ∣ clearedUpperZero P 1 0 (topBSub P)) :
    rename (lowerInitSub 0) (C b₀ + C b₁ * X (w3Sub 3)) ∣ clearedUpperZero P 1 0 g := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  set Kf : MvPolynomial NonTop4 K := C b₀ + C b₁ * X (w3Sub 3)
  have hKf0_irr := irreducible_rename_of_injective (lowerInitSub_injective 0) hb_irr
  set xstar := lowerInitSub 0 (w3Sub 3)
  have hx_in : xstar ∈ (rename (lowerInitSub 0) Kf).vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective 0) Kf (w3Sub 3)).mpr hy3_b
  have hdeg_Kf0 : (rename (lowerInitSub 0) Kf).degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := Kf) (lowerInitSub_injective 0) (w3Sub 3)).le.trans
      ((degreeOf_dvd_le hBne hb_dvd_B (w3Sub 3)).trans (hBdeg (w3Sub 3)))
  let Q : MvPolynomial (InitialVertex 4) K := ∏ r : Fin 5, lowerA4 (polyFn P) r
  have hQ_nd : ¬ rename (lowerInitSub 0) Kf ∣ Q := fun hd ↦ by
    obtain ⟨r, _, hr⟩ := (hKf0_irr.prime.dvd_finsetProd_iff _).mp hd; exact hA_nd r hr
  refine dvd_of_eval_ratSub_eq_zero_nd hKf0_irr hdeg_Kf0 hx_in hQ_nd fun a ha1 haQ ↦ ?_
  set a' := update a xstar (-eval a (evalZeroVar xstar (rename (lowerInitSub 0) Kf)) /
    eval a (pderiv xstar (rename (lowerInitSub 0) Kf)))
  have hKf0_0 : eval a' (rename (lowerInitSub 0) Kf) = 0 := eval_ratSub_self hdeg_Kf0 a ha1
  dsimp only [Q] at haQ; simp only [map_prod] at haQ
  have hAall (r : Fin 5) : eval a' (lowerA4 (polyFn P) r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp haQ r (Finset.mem_univ r)
  have hZ0_0 : lowerZ P id a' 0 = 0 := by
    obtain ⟨q, hq⟩ := hb_dvd_B
    have hB0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
      rw [lowerB4_eq_rename_topBSub hMA, hq, map_mul, map_mul, hKf0_0, zero_mul]
    unfold lowerZ; simp only [Function.comp_id]; rw [hB0, neg_zero, zero_div]
  have hu1_y0 : uProf P a' 1 (w3Sub 0) = 0 := by rw [← show upSlot 1 0 = w3Sub 0 by decide, uProf_upSlot P a' (by decide), hZ0_0]
  obtain ⟨qA, hqA⟩ := hboth.1
  obtain ⟨qB, hqB⟩ := hboth.2
  have hu1_upd : update (uProf P a' 1) (upSlot 1 0) 0 = uProf P a' 1 := by
    funext w; by_cases hw : w = upSlot 1 0
    · subst hw; rw [update_self, show upSlot 1 0 = w3Sub 0 by decide, hu1_y0]
    · rw [update_of_ne hw]
  have hA1_0 : eval (uProf P a' 1) (topASub P) = 0 := by
    have h1 : eval a' (clearedUpperZero P 1 0 (topASub P)) = 0 := by rw [hqA, map_mul, hKf0_0, zero_mul]
    rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hAdeg a' (fun r _ _ ↦ hAall r), hu1_upd] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAall k)
  have hB1_0 : eval (uProf P a' 1) (topBSub P) = 0 := by
    have h1 : eval a' (clearedUpperZero P 1 0 (topBSub P)) = 0 := by rw [hqB, map_mul, hKf0_0, zero_mul]
    rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hBdeg a' (fun r _ _ ↦ hAall r), hu1_upd] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hAall k)
  rw [← eval_evalZeroVar_of_eq_zero hu1_y0, hA0_eq] at hA1_0
  rw [← eval_evalZeroVar_of_eq_zero hu1_y0, hB0_eq] at hB1_0
  simp only [map_mul, map_add, eval_C, eval_X] at hA1_0 hB1_0
  have hg0 : eval (uProf P a' 1) g = 0 := by
    by_contra hgn
    have ha0' := (mul_eq_zero.mp hA1_0).resolve_left hgn
    have hb0' := (mul_eq_zero.mp hB1_0).resolve_left hgn
    dsimp only [Kf] at hb0'; simp only [map_add, map_mul, eval_C, eval_X] at hb0'
    exact hdet (by linear_combination -b₁ * ha0' + a₁ * hb0')
  rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hg_deg a' (fun r _ _ ↦ hAall r), hu1_upd, hg0, mul_zero]

private lemma dvd_linear_of_aeval_sub_eq_zero [Infinite K] {g : MvPolynomial NonTop4 K}
    {v : NonTop4} {b₀ b₁ : K} (hb₁_ne : b₁ ≠ 0) (hg_deg : g.degreeOf v ≤ 1)
    (hg_sub0 : aeval (fun w ↦ if w = v then C (-b₀ / b₁) else X w) g = 0) :
    (C b₀ + C b₁ * X v) ∣ g := by
  have h1 := eq_X_mul_pderiv_add_evalZeroVar hg_deg
  have h2 : evalZeroVar v g = -(C (-b₀ / b₁) * pderiv v g) := by
    have hev_all : ∀ f : NonTop4 → K, eval f (evalZeroVar v g + C (-b₀ / b₁) * pderiv v g) = 0 := fun f ↦ by
      have h3 := congrArg (MvPolynomial.eval (update f v (-b₀ / b₁))) h1
      have hg_ev : eval (update f v (-b₀ / b₁)) g = 0 := by
        have h4 : eval f (aeval (fun w ↦ if w = v then C (-b₀ / b₁) else X w) g) = eval (update f v (-b₀ / b₁)) g := by
          generalize g = Q_ind
          induction Q_ind using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hw : w = v
            · subst hw; simp
            · simp [hw]
        rw [← h4, hg_sub0, map_zero]
      rw [hg_ev, map_add, map_mul, eval_X, update_self,
        eval_congr_vars (a := update f v (-b₀ / b₁)) (b := f)
          (fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one hg_deg hw)),
        eval_congr_vars (a := update f v (-b₀ / b₁)) (b := f)
          (fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar v g hw))] at h3
      simp only [map_add, map_mul, eval_C]; linear_combination -h3
    exact eq_neg_of_add_eq_zero_left (eq_zero_of_eval_eq_zero hev_all)
  refine ⟨C b₁⁻¹ * pderiv v g, ?_⟩
  conv_lhs => rw [h1, h2]
  have hC : (C b₀ : MvPolynomial NonTop4 K) = -(C b₁ * C (-b₀ / b₁)) := by rw [← map_mul, ← map_neg]; congr 1; field_simp [hb₁_ne]
  have hC1 : C b₁ * C b₁⁻¹ = (1 : MvPolynomial NonTop4 K) := by rw [← map_mul, mul_inv_cancel₀ hb₁_ne, map_one]
  calc X v * pderiv v g + -(C (-b₀ / b₁) * pderiv v g)
      = (C b₁ * C b₁⁻¹) * (X v * pderiv v g) - (C b₁ * C (-b₀ / b₁)) * (C b₁⁻¹ * pderiv v g) := by
          rw [hC1, one_mul, sub_eq_add_neg]; congr 1
          have hinv : (C b₁ : MvPolynomial NonTop4 K) * C (-b₀ / b₁) * C b₁⁻¹ = C (-b₀ / b₁) := by rw [mul_right_comm, hC1, one_mul]
          rw [← mul_assoc, hinv]
    _ = (C b₀ + C b₁ * X v) * (C b₁⁻¹ * pderiv v g) := by
          rw [hC]
          generalize (C b₁ : MvPolynomial NonTop4 K) = x1, (C b₁⁻¹ : MvPolynomial NonTop4 K) = x2,
            (C (-b₀ / b₁) : MvPolynomial NonTop4 K) = x3, (X v : MvPolynomial NonTop4 K) = x4,
            pderiv v g = x5
          ring

set_option maxHeartbeats 1600000 in
/-- Case 3c helper: proves `U₁` is nondegenerate on `Kf(L₀) = 0` (`Kf = C b₀ + C b₁ * X y₃`) when `¬ Kw12 ∣ g`. -/
private theorem case3c_U1_nd_of_not_Kw12 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {g : MvPolynomial NonTop4 K} {a₀ a₁ b₀ b₁ : K}
    (hA0_eq : evalZeroVar (w3Sub 0) (topASub P) = g * (C a₀ + C a₁ * X (w3Sub 3)))
    (hB0_eq : evalZeroVar (w3Sub 0) (topBSub P) = g * (C b₀ + C b₁ * X (w3Sub 3)))
    (hdet : a₁ * b₀ - a₀ * b₁ ≠ 0) (hb₁_ne : b₁ ≠ 0)
    (hy0_g : w3Sub 0 ∉ g.vars) (hy3_g : w3Sub 3 ∉ g.vars) (hg_deg : ∀ v, g.degreeOf v ≤ 1)
    (hb_irr : Irreducible (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K))
    (hy3_b : w3Sub 3 ∈ (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K).vars)
    (hb_dvd_B : (C b₀ + C b₁ * X (w3Sub 3)) ∣ topBSub P)
    (hA_nd : ∀ r : Fin 5, ¬ rename (lowerInitSub 0) (C b₀ + C b₁ * X (w3Sub 3)) ∣ lowerA4 (polyFn P) r)
    (hKw12 : ¬ (C b₀ + C b₁ * X (w2Sub 1 2 (by decide))) ∣ g) :
    ¬ rename (lowerInitSub 0) (C b₀ + C b₁ * X (w3Sub 3)) ∣ clearedUpperZero P 1 0 (topASub P) ∨
      ¬ rename (lowerInitSub 0) (C b₀ + C b₁ * X (w3Sub 3)) ∣ clearedUpperZero P 1 0 (topBSub P) := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  set Kf : MvPolynomial NonTop4 K := C b₀ + C b₁ * X (w3Sub 3)
  by_contra hboth; push Not at hboth
  have hKf0_irr := irreducible_rename_of_injective (lowerInitSub_injective 0) hb_irr
  set xstar := lowerInitSub 0 (w3Sub 3)
  have hx_in : xstar ∈ (rename (lowerInitSub 0) Kf).vars :=
    (mem_vars_rename_of_injective (lowerInitSub_injective 0) Kf (w3Sub 3)).mpr hy3_b
  have hdeg_Kf0 : (rename (lowerInitSub 0) Kf).degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := Kf) (lowerInitSub_injective 0) (w3Sub 3)).le.trans
      ((degreeOf_dvd_le hBne hb_dvd_B (w3Sub 3)).trans (hBdeg (w3Sub 3)))
  have hcl_g : rename (lowerInitSub 0) Kf ∣ clearedUpperZero P 1 0 g :=
    case3c_U1_cl_g_of_both_dvd h hA0_eq hB0_eq hdet hg_deg hb_irr hy3_b hb_dvd_B hA_nd hboth
  have hW23 (r : Fin 5) (hr : r = 2 ∨ r = 3) :
      ¬ rename (lowerInitSub 0) Kf ∣ rename (lowerInitSub r) (wronskianSub P (w3Sub 1)) := by
    rcases hr with rfl | rfl
    · exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 3, hy3_b, by decide⟩
        (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)
    · exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 3, hy3_b, by decide⟩
        (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)
  let Hsub : MvPolynomial (InitialVertex 4) K :=
    lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 * lowerA4 (polyFn P) 4 *
    rename (lowerInitSub 2) (wronskianSub P (w3Sub 1)) *
    rename (lowerInitSub 3) (wronskianSub P (w3Sub 1))
  have hHsub_nd : ¬ rename (lowerInitSub 0) Kf ∣ Hsub := fun hd ↦ by
    have hp := hKf0_irr.prime
    rcases hp.dvd_or_dvd hd with hL1 | hW3
    · rcases hp.dvd_or_dvd hL1 with hL2 | hW2
      · rcases hp.dvd_or_dvd hL2 with hL3 | hA4
        · rcases hp.dvd_or_dvd hL3 with hA2 | hA3
          · exact hA_nd 2 hA2
          · exact hA_nd 3 hA3
        · exact hA_nd 4 hA4
      · exact hW23 2 (Or.inl rfl) hW2
    · exact hW23 3 (Or.inr rfl) hW3
  let Hsub_at : MvPolynomial (InitialVertex 4) K :=
    aeval (fun w ↦ if w = xstar then C (-b₀ / b₁) else X w) Hsub
  have hev_Hsub_at (a : InitialData 4 K) : eval a Hsub_at = eval (update a xstar (-b₀ / b₁)) Hsub := by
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
    refine dvd_of_eval_ratSub_eq_zero_nd hKf0_irr hdeg_Kf0 hx_in (Q := 1)
      (fun hu ↦ hKf0_irr.not_isUnit (isUnit_of_dvd_one hu)) fun a _ _ ↦ ?_
    have hKf_eq : rename (lowerInitSub 0) Kf = C b₀ + C b₁ * X xstar := by simp [Kf, xstar]
    have hpd : eval a (pderiv xstar (rename (lowerInitSub 0) Kf)) = b₁ := by rw [hKf_eq]; simp
    have hez : eval a (evalZeroVar xstar (rename (lowerInitSub 0) Kf)) = b₀ := by rw [hKf_eq]; simp [evalZeroVar]
    rw [hpd, hez, ← hev_Hsub_at, h0, map_zero])
  have hbase (a : InitialData 4 K) (ha : eval a Hsub_at ≠ 0) :
      eval (uProf P (update a xstar (-b₀ / b₁)) 1) g = 0 := by
    rw [hev_Hsub_at] at ha
    set a' := update a xstar (-b₀ / b₁)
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
    have hKf0_0 : eval a' (rename (lowerInitSub 0) Kf) = 0 := by
      rw [show rename (lowerInitSub 0) Kf = C b₀ + C b₁ * X xstar by simp [Kf, xstar]]
      simp [a']; field_simp [hb₁_ne]; ring
    obtain ⟨q, hq⟩ := hcl_g
    have hcl0 : eval a' (clearedUpperZero P 1 0 g) = 0 := by rw [hq, map_mul, hKf0_0, zero_mul]
    rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hg_deg a' (fun k hk1 hk0 ↦ hA_ne k hk0 hk1)] at hcl0
    have hprod_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0, eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦
        hA_ne k (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have h0 := (mul_eq_zero.mp hcl0).resolve_left hprod_ne
    rw [← h0]; exact eval_congr_vars fun w hw ↦
      (update_of_ne (fun he ↦ by rw [show upSlot 1 0 = w3Sub 0 by decide] at he; exact hy0_g (he ▸ hw)) _ _).symm
  have hmob := @mobius_poly_eq_zero K _ _
  have h1sw (r : Fin 5) (e : InitialVertex 4) (he_bit0 : e.1 0 = true) (he_bit1 : e.1 1 = false)
      (he_eq : e = lowerInitSub r (w3Sub 1)) (he_other : ∀ k : Fin 5, k ≠ 1 → k ≠ r → e.1 k = true)
      (hr1 : r ≠ 1) (b : InitialData 4 K) (hb : eval b Hsub_at ≠ 0)
      (hbW : eval (update b xstar (-b₀ / b₁)) (rename (lowerInitSub r) (wronskianSub P (w3Sub 1))) ≠ 0)
      (T : MvPolynomial NonTop4 K) (hy0T : w3Sub 0 ∉ T.vars) (hy3T : w3Sub 3 ∉ T.vars)
      (hT : ∀ t : K, eval (update b e t) Hsub_at ≠ 0 → eval (uProf P (update (update b e t) xstar (-b₀ / b₁)) 1) T = 0)
      (z : K) : eval (update (uProf P (update b xstar (-b₀ / b₁)) 1) (upSlot 1 r) z) T = 0 := by
    set b' := update b xstar (-b₀ / b₁)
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
      eval (update (update (uProf P (update a xstar (-b₀ / b₁)) 1) (w3Sub 1) z₁) (w3Sub 2) z₂) g = 0 := by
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
        eval (uProf P (update b xstar (-b₀ / b₁)) 1) Q1 = 0 := by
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
  set g_sub : MvPolynomial NonTop4 K := aeval (fun w ↦ if w = w2Sub 1 2 (by decide) then C (-b₀ / b₁) else X w) g
  have hprod0 : H_f * g_sub = 0 := by
    refine eq_zero_of_eval_eq_zero fun f ↦ ?_
    rw [map_mul]; by_cases hH : eval f H_f = 0
    · rw [hH, zero_mul]
    · rw [hev_Hf] at hH
      have h2 := h2sw (emb f) hH (f (w3Sub 1)) (f (w3Sub 2))
      have hev_gs : eval f g_sub = eval (update (update (uProf P (update (emb f) xstar (-b₀ / b₁)) 1)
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
        rw [h1]; refine eval_congr_vars fun w hw ↦ ?_
        have hw0 : w ≠ w3Sub 0 := fun h0 ↦ hy0_g (h0 ▸ hw)
        have hw3 : w ≠ w3Sub 3 := fun h3 ↦ hy3_g (h3 ▸ hw)
        by_cases hw2 : w = w3Sub 2
        · subst hw2; rw [update_self, update_of_ne (by decide)]
        · rw [update_of_ne hw2]
          by_cases hw1 : w = w3Sub 1
          · subst hw1; rw [update_self, update_of_ne (by decide)]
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
            by_cases hw12 : w = w2Sub 1 2 (by decide)
            · subst hw12; rw [update_self, show (⟨Fin.insertNth 1 true (w2Sub 1 2 (by decide)).1, hlt⟩ : InitialVertex 4) = xstar from Subtype.ext (by dsimp only [xstar]; decide), update_self]
            · rw [update_of_ne hw12, update_of_ne (fun hxe ↦ hw12 (Subtype.ext (by
                have h3 := congrArg (fun z : InitialVertex 4 ↦ Fin.removeNth 1 z.1) hxe
                rw [Fin.removeNth_insertNth] at h3; exact h3.trans (by dsimp only [xstar]; decide))))]
              dsimp only [emb]; rw [dite_eq_left (v5_insertNth_same 1 true w.1)]
              exact (congrArg f (Subtype.ext (v5_removeNth_insertNth 1 true w.1))).symm
      rw [hev_gs, h2, mul_zero]
  have hg_sub0 : g_sub = 0 := (mul_eq_zero.mp hprod0).resolve_left hHf_ne
  exact hKw12 (dvd_linear_of_aeval_sub_eq_zero hb₁_ne (hg_deg (w2Sub 1 2 (by decide))) hg_sub0)

set_option maxHeartbeats 800000 in
/-- Case 3c helper: proves `U₄` is nondegenerate on `X y₂(L₀) = 0` when `B₀ = C b₀ * g` and `¬ X w₁₂ ∣ g`. -/
private theorem case3c_U4_nd_of_not_Xw12 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {g : MvPolynomial NonTop4 K} {b₀ : K}
    (hB0_g : evalZeroVar (w3Sub 0) (topBSub P) = C b₀ * g) (hb₀_ne : b₀ ≠ 0)
    (hy0_g : w3Sub 0 ∉ g.vars) (hy3_g : w3Sub 3 ∉ g.vars)
    (hA_nd : ∀ r : Fin 5, ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ lowerA4 (polyFn P) r)
    (hXw12_g : ¬ X (w2Sub 1 2 (by decide)) ∣ g) :
    ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ clearedUpperZero P 4 0 (topASub P) ∨
      ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ clearedUpperZero P 4 0 (topBSub P) := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  refine Or.inr fun hdvd_4B ↦ hXw12_g ?_
  set x0 := lowerInitSub 0 (w3Sub 2)
  have hW12 (r : Fin 5) (hr : r = 1 ∨ r = 2) :
      ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ rename (lowerInitSub r) (wronskianSub P (w3Sub 3)) := by
    rcases hr with rfl | rfl
    · exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, by simp, by decide⟩
        (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)
    · exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, by simp, by decide⟩
        (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)
  let Hsub : MvPolynomial (InitialVertex 4) K :=
    lowerA4 (polyFn P) 1 * lowerA4 (polyFn P) 2 * lowerA4 (polyFn P) 3 *
    rename (lowerInitSub 1) (wronskianSub P (w3Sub 3)) *
    rename (lowerInitSub 2) (wronskianSub P (w3Sub 3))
  have hX0_irr : Irreducible (rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K)) :=
    irreducible_rename_of_injective (lowerInitSub_injective 0) (irreducible_X_sub _)
  have hHsub_nd : ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ Hsub := fun hd ↦ by
    have hp := hX0_irr.prime
    rcases hp.dvd_or_dvd hd with hL1 | hW2
    · rcases hp.dvd_or_dvd hL1 with hL2 | hW1
      · rcases hp.dvd_or_dvd hL2 with hL3 | hA3
        · rcases hp.dvd_or_dvd hL3 with hA1 | hA2
          · exact hA_nd 1 hA1
          · exact hA_nd 2 hA2
        · exact hA_nd 3 hA3
      · exact hW12 1 (Or.inl rfl) hW1
    · exact hW12 2 (Or.inr rfl) hW2
  have hHsub0_ne : evalZeroVar x0 Hsub ≠ 0 := fun h0 ↦ hHsub_nd (by
    rw [show rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) = X x0 by simp [x0]]
    exact dvd_of_evalZeroVar_eq_zero h0)
  have hbase (a : InitialData 4 K) (ha : eval a (evalZeroVar x0 Hsub) ≠ 0) :
      eval (uProf P (update a x0 0) 4) g = 0 := by
    rw [eval_evalZeroVar] at ha
    set a' := update a x0 0
    dsimp only [Hsub] at ha; simp only [map_mul] at ha
    have hA_ne (r : Fin 5) (hr0 : r ≠ 0) (hr4 : r ≠ 4) : eval a' (lowerA4 (polyFn P) r) ≠ 0 := by
      fin_cases r
      · exact absurd rfl hr0
      · exact left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha)))
      · exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul ha))
      · exact absurd rfl hr4
    obtain ⟨q, hq⟩ := hdvd_4B
    have hcl0 : eval a' (clearedUpperZero P 4 0 (topBSub P)) = 0 := by
      rw [hq, map_mul, show eval a' (rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K)) = 0 by simp [x0, a'], zero_mul]
    rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 4) hBdeg a' (fun k hk4 hk0 ↦ hA_ne k hk0 hk4)] at hcl0
    have hprod_ne : (∏ k ∈ (Finset.univ.erase (4 : Fin 5)).erase 0, eval a' (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦
        hA_ne k (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have h0 := (mul_eq_zero.mp hcl0).resolve_left hprod_ne
    rw [show upSlot 4 0 = w3Sub 0 by decide, ← eval_evalZeroVar, hB0_g, map_mul, eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left hb₀_ne
  have hmob := @mobius_poly_eq_zero K _ _
  have h1sw (r : Fin 5) (e : InitialVertex 4) (he_bit0 : e.1 0 = true) (he_bit4 : e.1 4 = false)
      (he_eq : e = lowerInitSub r (w3Sub 3)) (he_other : ∀ k : Fin 5, k ≠ 4 → k ≠ r → e.1 k = true)
      (hr4 : r ≠ 4) (b : InitialData 4 K) (hb : eval b (evalZeroVar x0 Hsub) ≠ 0)
      (hbW : eval (update b x0 0) (rename (lowerInitSub r) (wronskianSub P (w3Sub 3))) ≠ 0)
      (T : MvPolynomial NonTop4 K) (hy0T : w3Sub 0 ∉ T.vars) (hy3T : w3Sub 3 ∉ T.vars)
      (hT : ∀ t : K, eval (update b e t) (evalZeroVar x0 Hsub) ≠ 0 → eval (uProf P (update (update b e t) x0 0) 4) T = 0)
      (z : K) : eval (update (uProf P (update b x0 0) 4) (upSlot 4 r) z) T = 0 := by
    set b' := update b x0 0
    have he_ne_x : e ≠ x0 := fun h1 ↦ by
      have h2 := congrArg (fun x : InitialVertex 4 ↦ x.1 0) h1
      rw [he_bit0, show x0.1 0 = false by dsimp only [x0]; decide] at h2; exact (fun h ↦ Bool.noConfusion h) h2
    set α := eval (b' ∘ lowerInitSub r) (pderiv (w3Sub 3) (topASub P))
    set β := eval (b' ∘ lowerInitSub r) (evalZeroVar (w3Sub 3) (topASub P))
    set γ := eval (b' ∘ lowerInitSub r) (pderiv (w3Sub 3) (topBSub P))
    set δ := eval (b' ∘ lowerInitSub r) (evalZeroVar (w3Sub 3) (topBSub P))
    have hdet' : α * δ - β * γ ≠ 0 := by
      have hWeq : eval b' (rename (lowerInitSub r) (wronskianSub P (w3Sub 3))) = α * δ - β * γ := by
        rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
        have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub r)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 3)))
        have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub r)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 3)))
        simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
      rwa [← hWeq]
    let q : Polynomial K := aeval (fun w ↦ if w = e then Polynomial.X else Polynomial.C (b w)) (evalZeroVar x0 Hsub)
    have hev_q (t : K) : q.eval t = eval (update b e t) (evalZeroVar x0 Hsub) := by
      dsimp only [q]; generalize evalZeroVar x0 Hsub = Q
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
    let p : Polynomial K := aeval (fun w ↦ if w = upSlot 4 r then Polynomial.X else Polynomial.C (uProf P b' 4 w)) T
    have hev_p (zv : K) : p.eval zv = eval (update (uProf P b' 4) (upSlot 4 r) zv) T := by
      dsimp only [p]; clear hy0T hy3T hT
      induction T using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]; by_cases hw : w = upSlot 4 r
        · subst hw; simp
        · simp [hw]
    have hp0 : p = 0 := hmob p α β γ δ hdet' q hq_ne fun t hqt _ ↦ by
      rw [hev_q] at hqt
      have hb't : update (update b e t) x0 0 = update b' e t := update_comm he_ne_x _ _ b
      have hcomp : update b' e t ∘ lowerInitSub r = update (b' ∘ lowerInitSub r) (w3Sub 3) t := by
        funext w; by_cases hw : w = w3Sub 3
        · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
        · rw [comp_apply, update_of_ne (fun h1 ↦ hw (lowerInitSub_injective r (h1.trans he_eq))), update_of_ne hw, comp_apply]
      have hAt : eval (update b' e t) (lowerA4 (polyFn P) r) = α * t + β := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
        have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub r) (w3Sub 3) t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 3)))
        simp only [map_add, map_mul, eval_X, update_self] at h1
        have hpd : eval (update (b' ∘ lowerInitSub r) (w3Sub 3) t) (pderiv (w3Sub 3) (topASub P)) = α :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w3Sub 3)) hw)
        have he0 : eval (update (b' ∘ lowerInitSub r) (w3Sub 3) t) (evalZeroVar (w3Sub 3) (topASub P)) = β :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w3Sub 3) _ hw)
        rw [hpd, he0] at h1; rw [h1]; ring
      have hBt : eval (update b' e t) (lowerB4 (polyFn P) r) = γ * t + δ := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
        have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub r) (w3Sub 3) t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 3)))
        simp only [map_add, map_mul, eval_X, update_self] at h1
        have hpd : eval (update (b' ∘ lowerInitSub r) (w3Sub 3) t) (pderiv (w3Sub 3) (topBSub P)) = γ :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 3)) hw)
        have he0 : eval (update (b' ∘ lowerInitSub r) (w3Sub 3) t) (evalZeroVar (w3Sub 3) (topBSub P)) = δ :=
          eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w3Sub 3) _ hw)
        rw [hpd, he0] at h1; rw [h1]; ring
      have h0 := hT t hqt
      rw [hb't] at h0; rw [hev_p, ← h0]
      refine eval_congr_vars fun w hw ↦ ?_
      by_cases hwr : w = upSlot 4 r
      · subst hwr; rw [update_self, uProf_upSlot P _ hr4]; unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
      · rw [update_of_ne hwr]
        by_cases hlt : Cube.weight (Fin.insertNth (4 : Fin 5) true w.1) < 4
        · rw [uProf_of_lt P _ 4 w hlt, uProf_of_lt P _ 4 w hlt]
          symm; apply update_of_ne; intro he
          have hb1 := congrArg (fun x : InitialVertex 4 ↦ x.1 4) he
          dsimp only at hb1; rw [Fin.insertNth_apply_same, he_bit4] at hb1; exact (fun h ↦ Bool.noConfusion h) hb1
        · obtain ⟨heq, hk4⟩ := eq_upSlot_of_not_lt 4 w hlt
          set k := missCoord (Fin.insertNth 4 true w.1)
          have hkr : k ≠ r := fun h1 ↦ hwr (by rw [heq, h1])
          rw [heq, uProf_upSlot P _ hk4, uProf_upSlot P _ hk4]
          unfold lowerZ; simp only [Function.comp_id]; rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA]
          have hbit := he_other k hk4 hkr
          have hev_eq (R' : MvPolynomial NonTop4 K) :
              eval (update b' e t) (rename (lowerInitSub k) R') = eval b' (rename (lowerInitSub k) R') :=
            eval_congr_vars fun w' hw' ↦ update_of_ne (fun hwe ↦ by
              obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub k) R' hw')
              have hb2 := congrArg (fun x : InitialVertex 4 ↦ x.1 k) (hv'.trans hwe)
              rw [lowerInitSub_bit_self k v', hbit] at hb2; exact (fun h ↦ Bool.noConfusion h) hb2) t b'
          rw [hev_eq, hev_eq]
    rw [← hev_p, hp0, Polynomial.eval_zero]
  have h2sw (a : InitialData 4 K) (ha : eval a (evalZeroVar x0 Hsub) ≠ 0) (z₁ z₂ : K) :
      eval (update (update (uProf P (update a x0 0) 4) (w3Sub 1) z₁) (w3Sub 2) z₂) g = 0 := by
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
    have hstep2 (b : InitialData 4 K) (hb : eval b (evalZeroVar x0 Hsub) ≠ 0) :
        eval (uProf P (update b x0 0) 4) Q1 = 0 := by
      rw [hev_Q1]; have hb' := hb; rw [eval_evalZeroVar] at hb'; dsimp only [Hsub] at hb'; simp only [map_mul] at hb'
      simpa [show upSlot 4 2 = w3Sub 2 by decide] using
        h1sw 2 (edgeY5 4 2 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
          b hb (right_ne_zero_of_mul hb') g hy0_g hy3_g (fun t ht ↦ hbase (update b (edgeY5 4 2 (by decide)) t) ht) z₂
    have ha' := ha; rw [eval_evalZeroVar] at ha'; dsimp only [Hsub] at ha'; simp only [map_mul] at ha'
    have hstep1 := h1sw 1 (edgeY5 4 1 (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
      a ha (right_ne_zero_of_mul (left_ne_zero_of_mul ha')) Q1 (hvars_Q1 _ hy0_g) (hvars_Q1 _ hy3_g)
      (fun t ht ↦ hstep2 (update a (edgeY5 4 1 (by decide)) t) ht) z₁
    rw [hev_Q1] at hstep1; simpa [show upSlot 4 1 = w3Sub 1 by decide] using hstep1
  obtain ⟨a_init, ha_init⟩ := CubeType.exists_eval_ne_zero_iff.mpr hHsub0_ne
  let emb (f : NonTop4 → K) : InitialData 4 K := fun x ↦
    if hx : x.1 4 = true then f ⟨Fin.removeNth 4 x.1, removeNth_ne_top4V (4 : Fin 5) x⟩
    else a_init x
  let H_f : MvPolynomial NonTop4 K :=
    aeval (fun x : InitialVertex 4 ↦
      if hx : x.1 4 = true then X ⟨Fin.removeNth 4 x.1, removeNth_ne_top4V (4 : Fin 5) x⟩
      else C (a_init x)) (evalZeroVar x0 Hsub)
  have hev_Hf (f : NonTop4 → K) : eval f H_f = eval (emb f) (evalZeroVar x0 Hsub) := by
    dsimp only [H_f, emb]
    generalize (evalZeroVar x0 Hsub) = Q_ind
    induction Q_ind using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
    | mul_X p₁ x hp₁ =>
      simp only [map_mul, aeval_X, eval_X, hp₁]; by_cases hx : x.1 4 = true <;> simp [hx]
  have hHf_ne : H_f ≠ 0 := fun h0 ↦ ha_init (by
    let f₀ : NonTop4 → K := fun w ↦ if hw : Cube.weight (Fin.insertNth (4 : Fin 5) true w.1) < 4 then a_init ⟨Fin.insertNth 4 true w.1, hw⟩ else 0
    have he := congrArg (MvPolynomial.eval f₀) h0; rw [map_zero, hev_Hf] at he
    have hemb : emb f₀ = a_init := by
      funext x; dsimp only [emb, f₀]; by_cases hx : x.1 4 = true
      · rw [dite_eq_left hx]
        have heq : Fin.insertNth (4 : Fin 5) true (Fin.removeNth (4 : Fin 5) x.1) = x.1 := insertNth_removeNth_of_eq (4 : Fin 5) true x.1 hx
        rw [dite_eq_left (by rw [heq]; exact x.2)]; exact congrArg a_init (Subtype.ext heq)
      · rw [dite_eq_right hx]
    rwa [hemb] at he)
  have hprod0 : H_f * evalZeroVar (w2Sub 1 2 (by decide)) g = 0 := by
    refine eq_zero_of_eval_eq_zero fun f ↦ ?_
    rw [map_mul]; by_cases hH : eval f H_f = 0
    · rw [hH, zero_mul]
    · rw [hev_Hf] at hH
      have h2 := h2sw (emb f) hH (f (w3Sub 1)) (f (w3Sub 2))
      have hev_g0 : eval f (evalZeroVar (w2Sub 1 2 (by decide)) g) =
          eval (update (update (uProf P (update (emb f) x0 0) 4) (w3Sub 1) (f (w3Sub 1))) (w3Sub 2) (f (w3Sub 2))) g := by
        rw [eval_evalZeroVar]; refine eval_congr_vars fun w hw ↦ ?_
        have hw0 : w ≠ w3Sub 0 := fun h0 ↦ hy0_g (h0 ▸ hw)
        have hw3 : w ≠ w3Sub 3 := fun h3 ↦ hy3_g (h3 ▸ hw)
        by_cases hw2 : w = w3Sub 2
        · subst hw2; rw [update_self, update_of_ne (by decide)]
        · rw [update_of_ne hw2]
          by_cases hw1 : w = w3Sub 1
          · subst hw1; rw [update_self, update_of_ne (by decide)]
          · rw [update_of_ne hw1]
            have hlt : Cube.weight (Fin.insertNth (4 : Fin 5) true w.1) < 4 := by
              by_contra hge
              obtain ⟨heq, hk4⟩ := eq_upSlot_of_not_lt 4 w hge
              generalize missCoord (Fin.insertNth (4 : Fin 5) true w.1) = k at heq hk4
              rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
              · exact hw0 (by rw [heq]; decide)
              · exact hw1 (by rw [heq]; decide)
              · exact hw2 (by rw [heq]; decide)
              · exact hw3 (by rw [heq]; decide)
              · exact absurd rfl hk4
            rw [uProf_of_lt P _ 4 w hlt]
            by_cases hw12 : w = w2Sub 1 2 (by decide)
            · subst hw12; rw [update_self, show (⟨Fin.insertNth 4 true (w2Sub 1 2 (by decide)).1, hlt⟩ : InitialVertex 4) = x0 from Subtype.ext (by dsimp only [x0]; decide), update_self]
            · rw [update_of_ne hw12, update_of_ne (fun hxe ↦ hw12 (Subtype.ext (by
                have h3 := congrArg (fun z : InitialVertex 4 ↦ Fin.removeNth 4 z.1) hxe
                rw [Fin.removeNth_insertNth] at h3; exact h3.trans (by dsimp only [x0]; decide))))]
              dsimp only [emb]; rw [dite_eq_left (v5_insertNth_same 4 true w.1)]
              exact (congrArg f (Subtype.ext (v5_removeNth_insertNth 4 true w.1))).symm
      rw [hev_g0, h2, mul_zero]
  exact dvd_of_evalZeroVar_eq_zero ((mul_eq_zero.mp hprod0).resolve_left hHf_ne)

set_option maxHeartbeats 1600000 in
/-- Case 3c helper (Step 3.5, Subcase B2): kills an irreducible factor `F' ∣ B` with
`u₂, u₃ ∈ F'.vars`, `∃ v ∈ F'.vars, v.1 0 = true`, and `∀ v ∈ F'.vars, v.1 1 = false`,
using `F'(L₁) = F'(L₂)` and varying `pe = lowerInitSub 4 (w3Sub 2)` in `cross_uProf 0 4`. -/
private theorem case3c_kill_F'_bit0_true_bit1_false [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {g : MvPolynomial NonTop4 K} {a₀ a₁ b₀ : K}
    (hA0_eq : evalZeroVar (w3Sub 0) (topASub P) = g * (C a₀ + C a₁ * X (w3Sub 3)))
    (hB0_g : evalZeroVar (w3Sub 0) (topBSub P) = C b₀ * g)
    (hb₀_ne : b₀ ≠ 0) (ha₁_ne : a₁ ≠ 0)
    (hg_y1_ne : evalZeroVar (w3Sub 1) g ≠ 0)
    (hg_y12_ne : evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) g) ≠ 0)
    {F' : MvPolynomial NonTop4 K} (hF'_irr : Irreducible F') (hF'_dvd_B : F' ∣ topBSub P)
    (hu2_F' : w1Sub 2 ∈ F'.vars) (hu3_F' : w1Sub 3 ∈ F'.vars)
    (hex0 : ∃ v ∈ F'.vars, v.1 0 = true)
    (hno1 : ∀ v ∈ F'.vars, v.1 1 = false) :
    False := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hAne := topASub_ne_zero' h
  set F1 := rename (lowerInitSub 1) F'
  have hF1_irr : Irreducible F1 := irreducible_rename_of_injective (lowerInitSub_injective 1) hF'_irr
  have hF1_eq_F2 : F1 = rename (lowerInitSub 2) F' :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ u : NonTop4, u.1 1 = false → lowerInitSub 1 u = lowerInitSub 2 u) v (hno1 v hv)
  have hLr (r : Fin 5) (hr1 : r ≠ 1) (hr2 : r ≠ 2) :
      ¬ F1 ∣ lowerA4 (polyFn P) r ∧ ∀ s : NonTop4, ¬ F1 ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) (by simpa [show dIdx5 1 0 (by decide) = 0 by decide] using hex0) hAne,
        fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) (by simpa [show dIdx5 1 0 (by decide) = 0 by decide] using hex0) (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    · exact absurd rfl hr1
    · exact absurd rfl hr2
    · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w1Sub 2, hu2_F', by decide⟩ hAne,
        fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w1Sub 2, hu2_F', by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w1Sub 3, hu3_F', by decide⟩ hAne,
        fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w1Sub 3, hu3_F', by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
  have hA_nd (r : Fin 5) : ¬ F1 ∣ lowerA4 (polyFn P) r := by
    rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
    · exact (hLr 0 (by decide) (by decide)).1
    · exact not_dvd_lowerA4_self h hF'_irr hF'_dvd_B 1
    · rw [hF1_eq_F2]; exact not_dvd_lowerA4_self h hF'_irr hF'_dvd_B 2
    · exact (hLr 3 (by decide) (by decide)).1
    · exact (hLr 4 (by decide) (by decide)).1
  have hB2_dvd : F1 ∣ lowerB4 (polyFn P) 2 := by
    rw [hF1_eq_F2, lowerB4_eq_rename_topBSub hMA]
    obtain ⟨q, hq⟩ := hF'_dvd_B; exact ⟨rename (lowerInitSub 2) q, by rw [hq, map_mul]⟩
  have hU0B_nd : ¬ F1 ∣ clearedUpperZero P 0 1 (topBSub P) := by
    refine not_dvd_clearedUpperZero_on_F_general_m h hF'_irr hF'_dvd_B (Or.inr rfl) (by decide : (0 : Fin 5) ≠ 1) hu2_F' (by decide) {2}
      (fun r _ _ ↦ hA_nd r) (fun r hr1 hr0 ↦ ?_) hBdeg ?_
    · rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hr0
      · exact absurd rfl hr1
      · rw [ite_eq_left (by decide)]; exact hB2_dvd
      · rw [ite_eq_right (by decide)]; exact (hLr 3 (by decide) (by decide)).2
      · rw [ite_eq_right (by decide)]; exact (hLr 4 (by decide) (by decide)).2
    · have hspec : aeval (fun w : NonTop4 ↦
          if w = upSlot 0 1 ∨ ∃ r ∈ ({2} : Finset (Fin 5)), r ≠ 1 ∧ r ≠ 0 ∧ w = upSlot 0 r
          then (0 : MvPolynomial NonTop4 K) else X w) (topBSub P) = evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topBSub P)) := by
        generalize (topBSub P) = Q_ind
        induction Q_ind using MvPolynomial.induction_on with
        | C c => simp [evalZeroVar]
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, hp₁]
          by_cases hw0 : w = w3Sub 0
          · subst hw0; rw [ite_eq_left (Or.inl (by decide))]; simp [evalZeroVar]
          · by_cases hw1 : w = w3Sub 1
            · subst hw1; rw [ite_eq_left (Or.inr ⟨2, by decide, by decide, by decide, by decide⟩)]; simp [evalZeroVar, hw0]
            · have hnc : ¬ (w = upSlot 0 1 ∨ ∃ r ∈ ({2} : Finset (Fin 5)), r ≠ 1 ∧ r ≠ 0 ∧ w = upSlot 0 r) := by
                simp [show upSlot 0 1 = w3Sub 0 by decide, show upSlot 0 2 = w3Sub 1 by decide, hw0, hw1]
              rw [ite_eq_right hnc]; simp [evalZeroVar, hw0, hw1]
      rw [hspec, hB0_g, map_mul, evalZeroVar_C]
      exact mul_ne_zero (by simp [hb₀_ne]) hg_y1_ne
  have hU4B_nd : ¬ F1 ∣ clearedUpperZero P 4 1 (topBSub P) := by
    refine not_dvd_clearedUpperZero_on_F_general_m h hF'_irr hF'_dvd_B (Or.inr rfl) (by decide : (4 : Fin 5) ≠ 1) hu2_F' (by decide) {2}
      (fun r _ _ ↦ hA_nd r) (fun r hr1 hr4 ↦ ?_) hBdeg ?_
    · rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
      · rw [ite_eq_right (by decide)]; exact (hLr 0 (by decide) (by decide)).2
      · exact absurd rfl hr1
      · rw [ite_eq_left (by decide)]; exact hB2_dvd
      · rw [ite_eq_right (by decide)]; exact (hLr 3 (by decide) (by decide)).2
      · exact absurd rfl hr4
    · have hspec : aeval (fun w : NonTop4 ↦
          if w = upSlot 4 1 ∨ ∃ r ∈ ({2} : Finset (Fin 5)), r ≠ 1 ∧ r ≠ 4 ∧ w = upSlot 4 r
          then (0 : MvPolynomial NonTop4 K) else X w) (topBSub P) = evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) (topBSub P)) := by
        generalize (topBSub P) = Q_ind
        induction Q_ind using MvPolynomial.induction_on with
        | C c => simp [evalZeroVar]
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, hp₁]
          by_cases hw1 : w = w3Sub 1
          · subst hw1; rw [ite_eq_left (Or.inl (by decide))]; simp [evalZeroVar, show w3Sub 1 ≠ w3Sub 2 by decide]
          · by_cases hw2 : w = w3Sub 2
            · subst hw2; rw [ite_eq_left (Or.inr ⟨2, by decide, by decide, by decide, by decide⟩)]; simp [evalZeroVar]
            · have hnc : ¬ (w = upSlot 4 1 ∨ ∃ r ∈ ({2} : Finset (Fin 5)), r ≠ 1 ∧ r ≠ 4 ∧ w = upSlot 4 r) := by
                simp [show upSlot 4 1 = w3Sub 1 by decide, show upSlot 4 2 = w3Sub 2 by decide, hw1, hw2]
              rw [ite_eq_right hnc]; simp [evalZeroVar, hw1, hw2]
      rw [hspec]; intro h0
      have h1 := congrArg (evalZeroVar (w3Sub 0)) h0
      rw [map_zero, evalZeroVar_comm', evalZeroVar_comm' (u := w3Sub 0) (v := w3Sub 2),
        hB0_g, map_mul, map_mul, evalZeroVar_C, evalZeroVar_C] at h1
      exact mul_ne_zero (by simp [hb₀_ne]) hg_y12_ne h1
  set xstar := lowerInitSub 1 (w1Sub 2)
  have hxF1 : xstar ∈ F1.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 1) F' (w1Sub 2)).mpr hu2_F'
  have hF1_deg : F1.degreeOf xstar ≤ 1 :=
    (degreeOf_rename_of_injective (p := F') (lowerInitSub_injective 1) (w1Sub 2)).le.trans
      ((degreeOf_dvd_le hBne hF'_dvd_B (w1Sub 2)).trans (hBdeg (w1Sub 2)))
  let Q : MvPolynomial (InitialVertex 4) K :=
    (∏ r : Fin 5, lowerA4 (polyFn P) r) * clearedUpperZero P 0 1 (topBSub P) *
    clearedUpperZero P 4 1 (topBSub P) * rename (lowerInitSub 4) (wronskianSub P (w3Sub 2))
  have hQ_nd : ¬ F1 ∣ Q := fun hd ↦ by
    have hp := hF1_irr.prime
    rcases hp.dvd_or_dvd hd with hL1 | hW4
    · rcases hp.dvd_or_dvd hL1 with hL2 | hU4
      · rcases hp.dvd_or_dvd hL2 with hP | hU0
        · obtain ⟨r, _, hr⟩ := (hp.dvd_finsetProd_iff _).mp hP; exact hA_nd r hr
        · exact hU0B_nd hU0
      · exact hU4B_nd hU4
    · exact (hLr 4 (by decide) (by decide)).2 (w3Sub 2) hW4
  have hex_a : ∃ a : InitialData 4 K, eval a (pderiv xstar F1) ≠ 0 ∧
      eval (update a xstar (-eval a (evalZeroVar xstar F1) / eval a (pderiv xstar F1))) Q ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hQ_nd (dvd_of_eval_ratSub_eq_zero_nd hF1_irr hF1_deg hxF1 (Q := 1)
      (fun hu ↦ hF1_irr.not_isUnit (isUnit_of_dvd_one hu)) fun a ha1 _ ↦ hnone a ha1)
  obtain ⟨a, ha1, haQ⟩ := hex_a
  set a' := update a xstar (-eval a (evalZeroVar xstar F1) / eval a (pderiv xstar F1))
  have hF1_0 : eval a' F1 = 0 := eval_ratSub_self hF1_deg a ha1
  dsimp only [Q] at haQ; simp only [map_mul, map_prod] at haQ
  have hAall (r : Fin 5) : eval a' (lowerA4 (polyFn P) r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haQ))) r (Finset.mem_univ r)
  have hU0B_a' : eval a' (clearedUpperZero P 0 1 (topBSub P)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haQ))
  have hU4B_a' : eval a' (clearedUpperZero P 4 1 (topBSub P)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul haQ)
  have hW4_a' : eval a' (rename (lowerInitSub 4) (wronskianSub P (w3Sub 2))) ≠ 0 :=
    right_ne_zero_of_mul haQ
  have hZ12_of_F1 (b : InitialData 4 K) (hF1b : eval b F1 = 0) :
      lowerZ P id b 1 = 0 ∧ lowerZ P id b 2 = 0 := by
    have hB1 : eval b (lowerB4 (polyFn P) 1) = 0 := by
      rw [lowerB4_eq_rename_topBSub hMA]; obtain ⟨q, hq⟩ := hF'_dvd_B
      rw [hq, map_mul, map_mul, hF1b, zero_mul]
    have hB2 : eval b (lowerB4 (polyFn P) 2) = 0 := by
      obtain ⟨q, hq⟩ := hB2_dvd; rw [hq, map_mul, hF1b, zero_mul]
    exact ⟨by unfold lowerZ; simp only [Function.comp_id]; rw [hB1, neg_zero, zero_div],
           by unfold lowerZ; simp only [Function.comp_id]; rw [hB2, neg_zero, zero_div]⟩
  have hZ12_a' := hZ12_of_F1 a' hF1_0
  have hB4_ne : eval (uProf P a' 4) (topBSub P) ≠ 0 := by
    rw [eval_clearedUpperZero (by decide : (1 : Fin 5) ≠ 4) hBdeg a' (fun r _ _ ↦ hAall r)] at hU4B_a'
    exact eval_ne_zero_of_update_zero (by rw [uProf_upSlot P a' (by decide : (1 : Fin 5) ≠ 4), hZ12_a'.1]) (right_ne_zero_of_mul hU4B_a')
  set pe : InitialVertex 4 := lowerInitSub 4 (w3Sub 2)
  have hpe_bit0 : pe.1 0 = true := by dsimp only [pe]; decide
  have hpe_bit1 : pe.1 1 = true := by dsimp only [pe]; decide
  have hpe_bit3 : pe.1 3 = true := by dsimp only [pe]; decide
  have hpe_bit4 : pe.1 4 = false := by dsimp only [pe]; decide
  let q_t : Polynomial K :=
    aeval (fun w ↦ if w = pe then Polynomial.X else Polynomial.C (a' w))
      ((∏ r : Fin 5, lowerA4 (polyFn P) r) * clearedUpperZero P 0 1 (topBSub P))
  have hev_qt (t : K) : q_t.eval t = eval (update a' pe t) ((∏ r : Fin 5, lowerA4 (polyFn P) r) * clearedUpperZero P 0 1 (topBSub P)) := by
    dsimp only [q_t]
    generalize ((∏ r : Fin 5, lowerA4 (polyFn P) r) * clearedUpperZero P 0 1 (topBSub P)) = Q_ind
    induction Q_ind using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
    | mul_X p₁ w hp₁ =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]; by_cases hw : w = pe
      · subst hw; simp
      · simp [hw]
  have hqt_ne : q_t ≠ 0 := fun h0 ↦ by
    have he := congrArg (Polynomial.eval (a' pe)) h0
    rw [Polynomial.eval_zero, hev_qt, update_eq_self, map_mul, map_prod] at he
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hAall r) hU0B_a' he
  set α := eval (a' ∘ lowerInitSub 4) (pderiv (w3Sub 2) (topASub P))
  set β := eval (a' ∘ lowerInitSub 4) (evalZeroVar (w3Sub 2) (topASub P))
  set γ := eval (a' ∘ lowerInitSub 4) (pderiv (w3Sub 2) (topBSub P))
  set δ := eval (a' ∘ lowerInitSub 4) (evalZeroVar (w3Sub 2) (topBSub P))
  have hdet' : α * δ - β * γ ≠ 0 := by
    have hWeq : eval a' (rename (lowerInitSub 4) (wronskianSub P (w3Sub 2))) = α * δ - β * γ := by
      rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
      have hAev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub 4)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 2)))
      have hBev := congrArg (MvPolynomial.eval (a' ∘ lowerInitSub 4)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 2)))
      simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
    rwa [← hWeq]
  let P_lin : Polynomial K :=
    Polynomial.C (a₀ * eval (uProf P a' 4) (topBSub P) - b₀ * eval (uProf P a' 4) (topASub P)) +
    Polynomial.C (a₁ * eval (uProf P a' 4) (topBSub P)) * Polynomial.X
  have hPlin0 : P_lin = 0 := mobius_poly_eq_zero P_lin α β γ δ hdet' q_t hqt_ne fun t hqt _ ↦ by
    rw [hev_qt, map_mul, map_prod] at hqt
    set a_t := update a' pe t
    have hAt (r : Fin 5) : eval a_t (lowerA4 (polyFn P) r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hqt) r (Finset.mem_univ r)
    have hF1_t : eval a_t F1 = 0 := by
      rw [eval_congr_vars (a := a_t) (b := a') fun w hw ↦ update_of_ne (fun hwe ↦ by
        obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) F' hw)
        have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 1) (hv'.trans hwe)
        rw [lowerInitSub_bit_self 1 v', hpe_bit1] at hb; exact (fun h ↦ Bool.noConfusion h) hb) t a', hF1_0]
    have hZ12_t := hZ12_of_F1 a_t hF1_t
    have hu0_y0 : uProf P a_t 0 (w3Sub 0) = 0 := by rw [← show upSlot 0 1 = w3Sub 0 by decide, uProf_upSlot P a_t (by decide), hZ12_t.1]
    have hu0_y3 : uProf P a_t 0 (w3Sub 3) = lowerZ P id a_t 4 := by rw [← show upSlot 0 4 = w3Sub 3 by decide, uProf_upSlot P a_t (by decide)]
    have hev_0A : eval (uProf P a_t 0) (topASub P) = eval (uProf P a_t 0) g * (a₀ + a₁ * lowerZ P id a_t 4) := by
      rw [← eval_evalZeroVar_of_eq_zero hu0_y0, hA0_eq]; simp [hu0_y3]
    have hev_0B : eval (uProf P a_t 0) (topBSub P) = b₀ * eval (uProf P a_t 0) g := by
      rw [← eval_evalZeroVar_of_eq_zero hu0_y0, hB0_g]; simp
    have hg0_ne : eval (uProf P a_t 0) g ≠ 0 := by
      have h1 := right_ne_zero_of_mul hqt
      rw [eval_clearedUpperZero (by decide : (1 : Fin 5) ≠ 0) hBdeg a_t (fun r _ _ ↦ hAt r)] at h1
      have h2 := eval_ne_zero_of_update_zero (by rw [show upSlot 0 1 = w3Sub 0 by decide]; exact hu0_y0) (right_ne_zero_of_mul h1)
      rw [hev_0B] at h2; exact right_ne_zero_of_mul h2
    have hu4_eq : uProf P a_t 4 = uProf P a' 4 := by
      funext w
      by_cases hlt : Cube.weight (Fin.insertNth (4 : Fin 5) true w.1) < 4
      · rw [uProf_of_lt P a_t 4 w hlt, uProf_of_lt P a' 4 w hlt]
        dsimp only [a_t]; apply update_of_ne; intro he
        have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 4) he
        dsimp only at hb; rw [Fin.insertNth_apply_same, hpe_bit4] at hb; exact (fun h ↦ Bool.noConfusion h) hb
      · obtain ⟨heq, hk4⟩ := eq_upSlot_of_not_lt 4 w hlt
        generalize missCoord (Fin.insertNth (4 : Fin 5) true w.1) = k at heq hk4
        have hev_L (r : Fin 5) (hbit : pe.1 r = true) (R' : MvPolynomial NonTop4 K) :
            eval a_t (rename (lowerInitSub r) R') = eval a' (rename (lowerInitSub r) R') :=
          eval_congr_vars fun w' hw' ↦ update_of_ne (fun hwe ↦ by
            obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub r) R' hw')
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 r) (hv'.trans hwe)
            rw [lowerInitSub_bit_self r v', hbit] at hb; exact (fun h ↦ Bool.noConfusion h) hb) t a'
        rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
        · rw [heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide)]
          unfold lowerZ; simp only [Function.comp_id]; rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, hev_L 0 hpe_bit0, hev_L 0 hpe_bit0]
        · rw [heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ12_t.1, hZ12_a'.1]
        · rw [heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide), hZ12_t.2, hZ12_a'.2]
        · rw [heq, uProf_upSlot P _ (by decide), uProf_upSlot P _ (by decide)]
          unfold lowerZ; simp only [Function.comp_id]; rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, hev_L 3 hpe_bit3, hev_L 3 hpe_bit3]
        · exact absurd rfl hk4
    have hcomp : a_t ∘ lowerInitSub 4 = update (a' ∘ lowerInitSub 4) (w3Sub 2) t := by
      funext w; by_cases hw : w = w3Sub 2
      · subst hw; rw [comp_apply]; dsimp only [a_t, pe]; rw [update_self, update_self]
      · rw [comp_apply]; dsimp only [a_t]
        rw [update_of_ne (fun h1 ↦ hw (lowerInitSub_injective 4 h1)), update_of_ne hw, comp_apply]
    have hAt4 : eval a_t (lowerA4 (polyFn P) 4) = α * t + β := by
      rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
      have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub 4) (w3Sub 2) t)) (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 2)))
      simp only [map_add, map_mul, eval_X, update_self] at h1
      have hpd : eval (update (a' ∘ lowerInitSub 4) (w3Sub 2) t) (pderiv (w3Sub 2) (topASub P)) = α :=
        eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w3Sub 2)) hw)
      have he0 : eval (update (a' ∘ lowerInitSub 4) (w3Sub 2) t) (evalZeroVar (w3Sub 2) (topASub P)) = β :=
        eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w3Sub 2) _ hw)
      rw [hpd, he0] at h1; rw [h1]; ring
    have hBt4 : eval a_t (lowerB4 (polyFn P) 4) = γ * t + δ := by
      rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
      have h1 := congrArg (MvPolynomial.eval (update (a' ∘ lowerInitSub 4) (w3Sub 2) t)) (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 2)))
      simp only [map_add, map_mul, eval_X, update_self] at h1
      have hpd : eval (update (a' ∘ lowerInitSub 4) (w3Sub 2) t) (pderiv (w3Sub 2) (topBSub P)) = γ :=
        eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 2)) hw)
      have he0 : eval (update (a' ∘ lowerInitSub 4) (w3Sub 2) t) (evalZeroVar (w3Sub 2) (topBSub P)) = δ :=
        eval_congr_vars fun w hw ↦ (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (w3Sub 2) _ hw)
      rw [hpd, he0] at h1; rw [h1]; ring
    have hZ4_t : lowerZ P id a_t 4 = -(γ * t + δ) / (α * t + β) := by
      unfold lowerZ; simp only [Function.comp_id]; rw [hAt4, hBt4]
    have hcr := cross_uProf h a_t hAt 0 4
    rw [hev_0A, hev_0B, hu4_eq] at hcr
    have hfac : eval (uProf P a_t 0) g *
        ((a₀ + a₁ * lowerZ P id a_t 4) * eval (uProf P a' 4) (topBSub P) - b₀ * eval (uProf P a' 4) (topASub P)) = 0 := by
      linear_combination hcr
    have hlin_t := (mul_eq_zero.mp hfac).resolve_left hg0_ne
    simp only [P_lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← hZ4_t]
    linear_combination hlin_t
  have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) hPlin0
  simp [P_lin] at hc1
  exact hc1.elim ha₁_ne hB4_ne

set_option maxHeartbeats 2400000 in
/-- **Case 3c (`(w₁₃ - w₂₃) ∣ B`):** unconditionally forces `IsBranchII' P`! -/
private theorem branchII'_of_w13_sub_w23_dvd_B [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0) (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hNotBoth01 : ¬ (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0 ∧
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0))
    (hLam23B : rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P))) = 0)
    (hdvd : (X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))) ∣ topBSub P) :
    IsBranchII' P := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  have hAne := topASub_ne_zero' h
  set F : MvPolynomial NonTop4 K := X (w2Sub 1 3 (by decide)) - X (w2Sub 2 3 (by decide))
  have hF_irr : Irreducible F := by
    have h1 := irreducible_linear_graph (K := K) (α := (1 : MvPolynomial NonTop4 K))
      (β := -X (w2Sub 2 3 (by decide))) (v := w2Sub 1 3 (by decide))
      one_ne_zero (by simp) (by intro hm; rw [vars_neg, vars_X, Finset.mem_singleton] at hm; exact absurd hm (by decide))
      (fun q hq _ ↦ isUnit_of_dvd_one hq)
    simpa [F, sub_eq_add_neg] using h1
  have hF_vars : F.vars = {w2Sub 1 3 (by decide), w2Sub 2 3 (by decide)} := by
    ext v; constructor
    · intro hv
      have h1 := vars_sub_subset _ hv
      rw [vars_X, vars_X] at h1; simpa using h1
    · intro hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 1 3 (by decide)) F = 1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 2 3 (by decide) ≠ w2Sub 1 3 (by decide))]
        rw [h1] at hpd; exact one_ne_zero hpd
      · by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 2 3 (by decide)) F = -1 := by
          simp [F,  pderiv_X_of_ne (by decide : w2Sub 1 3 (by decide) ≠ w2Sub 2 3 (by decide))]
        rw [h1] at hpd; exact neg_ne_zero.mpr one_ne_zero hpd
  have hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false := fun v hv ↦ by
    rw [hF_vars] at hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> decide
  have hF_true123 : ∀ d : Fin 4, d ≠ 0 → ∃ v ∈ F.vars, v.1 d = true := fun d hd ↦ by
    fin_cases d
    · exact absurd rfl hd
    · exact ⟨w2Sub 1 3 (by decide), by rw [hF_vars]; simp, by decide⟩
    · exact ⟨w2Sub 2 3 (by decide), by rw [hF_vars]; simp, by decide⟩
    · exact ⟨w2Sub 1 3 (by decide), by rw [hF_vars]; simp, by decide⟩
  have hF0_eq_F1 : rename (lowerInitSub 0) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ w : NonTop4, w.1 0 = false → lowerInitSub 0 w = lowerInitSub 1 w) v (hF_bit0 v hv)
  have hLr0 (r : Fin 5) (hr0 : r ≠ 0) :
      ¬ rename (lowerInitSub 0) F ∣ lowerA4 (polyFn P) r ∧
      (r ≠ 1 → ∀ s : NonTop4, ¬ rename (lowerInitSub 0) F ∣ rename (lowerInitSub r) (wronskianSub P s)) := by
    by_cases hr1 : r = 1
    · subst hr1; exact ⟨by rw [hF0_eq_F1]; exact not_dvd_lowerA4_self h hF_irr hdvd 1, fun h1 ↦ absurd rfl h1⟩
    · have hd_ne : dIdx5 0 r hr0 ≠ 0 := by revert r hr0 hr1; decide
      have hex := hF_true123 (dIdx5 0 r hr0) hd_ne
      refine ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true hr0 hex hAne,
        fun _ s ↦ not_dvd_lower_of_exists_bit_true hr0 hex (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
  have h2 := kill_y0_slot_of_bit0_false_F h hNotBoth01 hF_irr hdvd hF_bit0 hF_true123 (u := 2) (Or.inl rfl)
    ⟨w2Sub 2 3 (by decide), by rw [hF_vars]; simp, by decide⟩
  have h3 := kill_y0_slot_of_bit0_false_F h hNotBoth01 hF_irr hdvd hF_bit0 hF_true123 (u := 3) (Or.inr (Or.inl rfl))
    ⟨w2Sub 1 3 (by decide), by rw [hF_vars]; simp, by decide⟩
  have hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 := by
    simpa [show upSlot 1 2 = w3Sub 1 by decide] using h2.2
  have hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 := by
    simpa [show upSlot 1 3 = w3Sub 2 by decide] using h3.2
  -- If `W_{y₃}|_{y₀=0} = 0`, immediately get `IsBranchII' P`!
  by_cases hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0
  · exact branchII'_of_w3_zero_on_y0_and_F h hAs1 hBs1 hW1 hW2 hW3 hF_irr hdvd
      (by rw [hF_vars]; simp : w2Sub 1 3 (by decide) ∈ F.vars) (by decide)
      (fun r hr0 ↦ (hLr0 r hr0).1) (fun r hr0 hr1 _ ↦ (hLr0 r hr0).2 hr1 _)
      h2.1 (Or.inl rfl) h3.1
  -- Otherwise `W_{y₃}|_{y₀=0} ≠ 0`: derive `False`!
  exfalso
  -- Step 1: Kill all 11 direct Wronskians on `{y₀ = 0}`, leaving ONLY `y₃`!
  have hU0_nd : ¬ rename (lowerInitSub 0) F ∣ clearedUpperZero P 0 1 (topASub P) ∨
                ¬ rename (lowerInitSub 0) F ∣ clearedUpperZero P 0 1 (topBSub P) := by
    have hAB0 : evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∨ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hNotBoth01 ⟨by rw [evalZeroVar_comm', hboth.1, map_zero], by rw [evalZeroVar_comm', hboth.2, map_zero]⟩
    rw [hF0_eq_F1]
    rcases hAB0 with hA0 | hB0
    · exact Or.inl (not_dvd_clearedUpperZero_on_F h hF_irr hdvd (by decide : (0 : Fin 5) ≠ 1)
        (by rw [hF_vars]; simp : w2Sub 1 3 (by decide) ∈ F.vars) (by decide)
        (fun r hr1 hr0 ↦ by rw [← hF0_eq_F1]; exact ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩)
        hAdeg (by simpa [show upSlot 0 1 = w3Sub 0 by decide] using hA0))
    · exact Or.inr (not_dvd_clearedUpperZero_on_F h hF_irr hdvd (by decide : (0 : Fin 5) ≠ 1)
        (by rw [hF_vars]; simp : w2Sub 1 3 (by decide) ∈ F.vars) (by decide)
        (fun r hr1 hr0 ↦ by rw [← hF0_eq_F1]; exact ⟨(hLr0 r hr0).1, fun _ ↦ (hLr0 r hr0).2 hr1 _⟩)
        hBdeg (by simpa [show upSlot 0 1 = w3Sub 0 by decide] using hB0))
  have hW_all (v : NonTop4) (hv0 : v ≠ w3Sub 0) (hv3 : v ≠ w3Sub 3) :
      evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
    have hcases :
        v = w3Sub 1 ∨ v = w3Sub 2 ∨
        v = w1Sub 3 ∨ v = w2Sub 0 3 (by decide) ∨ v = w2Sub 2 3 (by decide) ∨ v = w2Sub 1 3 (by decide) ∨
        v = w0Sub ∨ v = w1Sub 0 ∨ v = w1Sub 2 ∨ v = w2Sub 0 2 (by decide) ∨
        v = w1Sub 1 ∨ v = w2Sub 0 1 (by decide) ∨ v = w2Sub 1 2 (by decide) := by
      revert v hv0 hv3; decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hW1
    · exact hW2
    · exact case3c_kill_direct_bit3_true h hNotBoth01 hdvd hW1 hW2 (Or.inl rfl) h2.1 (w1Sub 3) (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_true h hNotBoth01 hdvd hW1 hW2 (Or.inl rfl) h2.1 (w2Sub 0 3 (by decide)) (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_true h hNotBoth01 hdvd hW1 hW2 (Or.inl rfl) h2.1 (w2Sub 2 3 (by decide)) (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_true h hNotBoth01 hdvd hW1 hW2 (Or.inr rfl) h3.1 (w2Sub 1 3 (by decide)) (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_false h hNotBoth01 hdvd hW1 hW2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2.1 w0Sub (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_false h hNotBoth01 hdvd hW1 hW2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2.1 (w1Sub 0) (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_false h hNotBoth01 hdvd hW1 hW2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2.1 (w1Sub 2) (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_false h hNotBoth01 hdvd hW1 hW2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h2.1 (w2Sub 0 2 (by decide)) (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_false h hNotBoth01 hdvd hW1 hW2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) h3.1 (w1Sub 1) (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_false h hNotBoth01 hdvd hW1 hW2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) h3.1 (w2Sub 0 1 (by decide)) (by decide) (by decide) (by decide)
    · exact case3c_kill_direct_bit3_false h hNotBoth01 hdvd hW1 hW2 (Or.inl ⟨rfl, rfl⟩) hU0_nd (w2Sub 1 2 (by decide)) (by decide) (by decide) (by decide)
  -- Step 2: Factor `A₀ = g * (a₀ + a₁ y₃)`, `B₀ = g * (b₀ + b₁ y₃)` with `a₁ b₀ - a₀ b₁ ≠ 0`!
  set A0 := evalZeroVar (w3Sub 0) (topASub P)
  set B0 := evalZeroVar (w3Sub 0) (topBSub P)
  have hW3_eq : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) =
      pderiv (w3Sub 3) A0 * B0 - A0 * pderiv (w3Sub 3) B0 := by
    rw [wronskianSub, map_sub, map_mul, map_mul,
      evalZeroVar_pderiv' (by decide) (hAdeg (w3Sub 3)), evalZeroVar_pderiv' (by decide) (hBdeg (w3Sub 3))]
  have hA0_ne : A0 ≠ 0 := fun h0 ↦ hW3 (by rw [hW3_eq, h0, map_zero, zero_mul, zero_mul, sub_zero])
  have hB0_ne : B0 ≠ 0 := fun h0 ↦ hW3 (by rw [hW3_eq, h0, map_zero, mul_zero, mul_zero, sub_zero])
  obtain ⟨g, a, b, hg_ne, ha_ne, hA0_fac, hB0_fac, hab_cop⟩ := exists_coprime_factor A0 B0 hA0_ne
  have hb_ne : b ≠ 0 := fun h0 ↦ hB0_ne (by rw [hB0_fac, h0, mul_zero])
  have ha_deg : ∀ v, a.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hA0_ne ⟨g, by rw [hA0_fac, mul_comm]⟩ v).trans ((degreeOf_evalZeroVar_le' _ _ _).trans (hAdeg v))
  have hb_deg : ∀ v, b.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hB0_ne ⟨g, by rw [hB0_fac, mul_comm]⟩ v).trans ((degreeOf_evalZeroVar_le' _ _ _).trans (hBdeg v))
  have hg_deg : ∀ v, g.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hA0_ne ⟨a, hA0_fac⟩ v).trans ((degreeOf_evalZeroVar_le' _ _ _).trans (hAdeg v))
  have hy0_g : w3Sub 0 ∉ g.vars := notMem_vars_of_dvd hA0_ne ⟨a, hA0_fac⟩ (notMem_vars_evalZeroVar _ _)
  have ha_vars : ∀ v ∈ a.vars, v = w3Sub 3 := fun v hv ↦ by
    by_contra hv3
    have hv0 : v ≠ w3Sub 0 := fun h0 ↦ notMem_vars_of_dvd hA0_ne ⟨g, by rw [hA0_fac, mul_comm]⟩ (notMem_vars_evalZeroVar _ _) (h0 ▸ hv)
    have hWv := hW_all v hv0 hv3
    rw [wronskianSub, map_sub, map_mul, map_mul, evalZeroVar_pderiv' (Ne.symm hv0) (hAdeg v), evalZeroVar_pderiv' (Ne.symm hv0) (hBdeg v)] at hWv
    change pderiv v A0 * B0 - A0 * pderiv v B0 = 0 at hWv
    rw [hA0_fac, hB0_fac, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hWv
    have hfac : g * g * (pderiv v a * b - a * pderiv v b) = 0 := by linear_combination hWv
    have hab : pderiv v a * b - a * pderiv v b = 0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hg_ne hg_ne)
    exact (notMem_vars_of_coprime_wron_zero ha_ne hab_cop (ha_deg v) (hb_deg v) (by linear_combination -hab)).1 hv
  have hb_vars : ∀ v ∈ b.vars, v = w3Sub 3 := fun v hv ↦ by
    by_contra hv3
    have hv0 : v ≠ w3Sub 0 := fun h0 ↦ notMem_vars_of_dvd hB0_ne ⟨g, by rw [hB0_fac, mul_comm]⟩ (notMem_vars_evalZeroVar _ _) (h0 ▸ hv)
    have hWv := hW_all v hv0 hv3
    rw [wronskianSub, map_sub, map_mul, map_mul, evalZeroVar_pderiv' (Ne.symm hv0) (hAdeg v), evalZeroVar_pderiv' (Ne.symm hv0) (hBdeg v)] at hWv
    change pderiv v A0 * B0 - A0 * pderiv v B0 = 0 at hWv
    rw [hA0_fac, hB0_fac, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hWv
    have hfac : g * g * (pderiv v a * b - a * pderiv v b) = 0 := by linear_combination hWv
    have hab : pderiv v a * b - a * pderiv v b = 0 := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hg_ne hg_ne)
    exact (notMem_vars_of_coprime_wron_zero ha_ne hab_cop (ha_deg v) (hb_deg v) (by linear_combination -hab)).2 hv
  have hlin_y3 (q : MvPolynomial NonTop4 K) (hq_deg : q.degreeOf (w3Sub 3) ≤ 1)
      (hq_vars : ∀ v ∈ q.vars, v = w3Sub 3) : ∃ c₀ c₁ : K, q = C c₀ + C c₁ * X (w3Sub 3) := by
    have hpd_v : (pderiv (w3Sub 3) q).vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have h1 := hq_vars v (vars_pderiv_subset (w3Sub 3) q hv)
      exact notMem_vars_pderiv_of_degreeOf_le_one hq_deg (h1 ▸ hv)
    have hez_v : (evalZeroVar (w3Sub 3) q).vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have h1 := hq_vars v (vars_evalZeroVar_subset (w3Sub 3) q hv)
      exact notMem_vars_evalZeroVar (w3Sub 3) q (h1 ▸ hv)
    obtain ⟨c₁, hc₁⟩ := exists_C_of_vars_empty hpd_v
    obtain ⟨c₀, hc₀⟩ := exists_C_of_vars_empty hez_v
    refine ⟨c₀, c₁, ?_⟩
    have h1 := eq_X_mul_pderiv_add_evalZeroVar hq_deg
    rw [hc₁, hc₀] at h1; rw [h1]; ring
  obtain ⟨a₀, a₁, ha_eq⟩ := hlin_y3 a (ha_deg (w3Sub 3)) ha_vars
  obtain ⟨b₀, b₁, hb_eq⟩ := hlin_y3 b (hb_deg (w3Sub 3)) hb_vars
  have hA0_eq : evalZeroVar (w3Sub 0) (topASub P) = g * (C a₀ + C a₁ * X (w3Sub 3)) := by rw [← ha_eq]; exact hA0_fac
  have hB0_eq : evalZeroVar (w3Sub 0) (topBSub P) = g * (C b₀ + C b₁ * X (w3Sub 3)) := by rw [← hb_eq]; exact hB0_fac
  have hdet : a₁ * b₀ - a₀ * b₁ ≠ 0 := fun h0 ↦ hW3 (by
    rw [hW3_eq, hA0_fac, hB0_fac, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hfac : (g * pderiv (w3Sub 3) a + a * pderiv (w3Sub 3) g) * (g * b) -
        g * a * (g * pderiv (w3Sub 3) b + b * pderiv (w3Sub 3) g) =
        g * g * (pderiv (w3Sub 3) a * b - a * pderiv (w3Sub 3) b) := by ring
    rw [hfac, ha_eq, hb_eq]
    have hpa : pderiv (w3Sub 3) (C a₀ + C a₁ * X (w3Sub 3)) = C a₁ := by simp
    have hpb : pderiv (w3Sub 3) (C b₀ + C b₁ * X (w3Sub 3)) = C b₁ := by simp
    rw [hpa, hpb]
    have hsub : C a₁ * (C b₀ + C b₁ * X (w3Sub 3)) - (C a₀ + C a₁ * X (w3Sub 3)) * C b₁ =
        C (a₁ * b₀ - a₀ * b₁) := by rw [map_sub, map_mul, map_mul]; ring
    rw [hsub, h0, map_zero, mul_zero])
  -- Step 3: Factor `B = B_high * B_low` (`y₀ ∉ B_low.vars`, `B_high = 1 ∨ (Irreducible B_high ∧ y₀ ∈ B_high.vars)`).
  have hB_split : ∃ B_high B_low : MvPolynomial NonTop4 K,
      topBSub P = B_high * B_low ∧ w3Sub 0 ∉ B_low.vars ∧
      (B_high = 1 ∨ (Irreducible B_high ∧ w3Sub 0 ∈ B_high.vars)) := by
    by_cases hy0 : w3Sub 0 ∈ (topBSub P).vars
    · set C1 := pderiv (w3Sub 0) (topBSub P)
      set C0 := evalZeroVar (w3Sub 0) (topBSub P)
      have hC1_ne : C1 ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one (hBdeg (w3Sub 0)) h0 hy0
      obtain ⟨B_low, c₁, c₀, _, hc1_ne, hC1_fac, hC0_fac, hc_cop⟩ := exists_coprime_factor C1 C0 hC1_ne
      have hy0_Blow : w3Sub 0 ∉ B_low.vars := notMem_vars_of_dvd hC1_ne ⟨c₁, hC1_fac⟩ (notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 0)))
      have hy0_c1 : w3Sub 0 ∉ c₁.vars := notMem_vars_of_dvd hC1_ne ⟨B_low, by rw [hC1_fac, mul_comm]⟩ (notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 0)))
      have hy0_c0 : w3Sub 0 ∉ c₀.vars := fun hm ↦ by
        by_cases hC0 : C0 = 0
        · rw [hC0] at hC0_fac; have hc0_0 : c₀ = 0 := (mul_eq_zero.mp hC0_fac.symm).resolve_left (fun h1 ↦ hC1_ne (by rw [hC1_fac, h1, zero_mul]))
          rw [hc0_0, MvPolynomial.vars_0] at hm; exact Finset.notMem_empty _ hm
        · exact notMem_vars_of_dvd hC0 ⟨B_low, by rw [hC0_fac, mul_comm]⟩ (notMem_vars_evalZeroVar _ _) hm
      set B_high := c₁ * X (w3Sub 0) + c₀
      have hBh_irr : Irreducible B_high := irreducible_linear_graph hc1_ne hy0_c1 hy0_c0 hc_cop
      have hy0_Bh : w3Sub 0 ∈ B_high.vars := by
        by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w3Sub 0) B_high = c₁ := by
          simp [B_high, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hy0_c1, pderiv_eq_zero_of_notMem_vars hy0_c0]
        rw [h1] at hpd; exact hc1_ne hpd
      refine ⟨B_high, B_low, ?_, hy0_Blow, Or.inr ⟨hBh_irr, hy0_Bh⟩⟩
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0))
      rw [h1, show pderiv (w3Sub 0) (topBSub P) = B_low * c₁ from hC1_fac,
        show evalZeroVar (w3Sub 0) (topBSub P) = B_low * c₀ from hC0_fac]; ring
    · exact ⟨1, topBSub P, (one_mul _).symm, hy0, Or.inl rfl⟩
  obtain ⟨B_high, B_low, hB_fac, hy0_Blow, hBh_cases⟩ := hB_split
  have hB0_split : B0 = evalZeroVar (w3Sub 0) B_high * B_low := by
    change evalZeroVar (w3Sub 0) (topBSub P) = _
    rw [hB_fac, map_mul, evalZeroVar_eq_self_of_notMem_vars hy0_Blow]
  -- Step 3.1: Prove `∀ v ∈ B_high.vars, v.1 3 = true`!
  have hBh_bit3 : ∀ v ∈ B_high.vars, v.1 3 = true := by
    intro v hv
    by_contra hv_nt
    have hv_f : v.1 3 = false := by revert hv_nt; cases v.1 3 <;> simp
    rcases hBh_cases with rfl | ⟨hBh_irr, hy0_Bh⟩
    · simp at hv
    · have hBh_dvd : B_high ∣ topBSub P := ⟨B_low, hB_fac⟩
      have hLr_234 (r : Fin 5) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
          ¬ rename (lowerInitSub 0) B_high ∣ lowerA4 (polyFn P) r ∧
          ∀ s : NonTop4, ¬ rename (lowerInitSub 0) B_high ∣ rename (lowerInitSub r) (wronskianSub P s) := by
        have hbit : (w3Sub 0).1 (dIdx5 0 r hr0) = true := by revert r hr0 hr1; decide
        refine ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true hr0 ⟨w3Sub 0, hy0_Bh, hbit⟩ hAne,
          fun s ↦ not_dvd_lower_of_exists_bit_true hr0 ⟨w3Sub 0, hy0_Bh, hbit⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
      have hA_nd (r : Fin 5) : ¬ rename (lowerInitSub 0) B_high ∣ lowerA4 (polyFn P) r := by
        by_cases hr0 : r = 0
        · subst hr0; exact not_dvd_lowerA4_self h hBh_irr hBh_dvd 0
        · by_cases hr1 : r = 1
          · subst hr1
            by_cases hex0 : ∃ w ∈ B_high.vars, w.1 0 = true
            · rw [lowerA4_eq_rename_topASub hMA]
              exact not_dvd_lower_of_exists_bit_true (by decide) (by simpa [show dIdx5 0 1 (by decide) = 0 by decide] using hex0) hAne
            · push Not at hex0
              have heq : rename (lowerInitSub 0) B_high = rename (lowerInitSub 1) B_high :=
                rename_eq_of_eq_on_vars fun w hw ↦
                  (by decide : ∀ u : NonTop4, u.1 0 = false → lowerInitSub 0 u = lowerInitSub 1 u) w
                    (by have := hex0 w hw; revert this; cases w.1 0 <;> simp)
              rw [heq]; exact not_dvd_lowerA4_self h hBh_irr hBh_dvd 1
          · exact (hLr_234 r hr0 hr1).1
      have hU1_nd : ¬ rename (lowerInitSub 0) B_high ∣ clearedUpperZero P 1 0 (topASub P) ∨
                    ¬ rename (lowerInitSub 0) B_high ∣ clearedUpperZero P 1 0 (topBSub P) :=
        Or.inl (not_dvd_clearedUpperZero_on_F h hBh_irr hBh_dvd (by decide) hy0_Bh (by decide)
          (fun r hr0 hr1 ↦ ⟨(hLr_234 r hr0 hr1).1, fun _ ↦ (hLr_234 r hr0 hr1).2 _⟩) hAdeg
          (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hA0_ne))
      have hU4_nd : ¬ rename (lowerInitSub 0) B_high ∣ clearedUpperZero P 4 0 (topASub P) ∨
                    ¬ rename (lowerInitSub 0) B_high ∣ clearedUpperZero P 4 0 (topBSub P) := by
        by_cases hex0 : ∃ w ∈ B_high.vars, w.1 0 = true
        · refine Or.inl (not_dvd_clearedUpperZero_on_F h hBh_irr hBh_dvd (by decide : (4 : Fin 5) ≠ 0) hv
            (by simpa [show dIdx5 0 4 (by decide) = 3 by decide] using hv_f)
            (fun r hr0 hr4 ↦ ?_) hAdeg (by simpa [show upSlot 4 0 = w3Sub 0 by decide] using hA0_ne))
          by_cases hr1 : r = 1
          · subst hr1
            exact ⟨hA_nd 1, fun _ ↦ not_dvd_lower_of_exists_bit_true (by decide)
              (by simpa [show dIdx5 0 1 (by decide) = 0 by decide] using hex0)
              (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)⟩
          · exact ⟨(hLr_234 r hr0 hr1).1, fun _ ↦ (hLr_234 r hr0 hr1).2 _⟩
        · push Not at hex0
          have heq01 : rename (lowerInitSub 0) B_high = rename (lowerInitSub 1) B_high :=
            rename_eq_of_eq_on_vars fun w hw ↦
              (by decide : ∀ u : NonTop4, u.1 0 = false → lowerInitSub 0 u = lowerInitSub 1 u) w
                (by have := hex0 w hw; revert this; cases w.1 0 <;> simp)
          have hAB01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) ≠ 0 ∨
                       evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) ≠ 0 := by
            by_contra hboth; push Not at hboth; exact hNotBoth01 hboth
          have hS_spec (r : Fin 5) (hr0 : r ≠ 0) (hr4 : r ≠ 4) :
              if r ∈ ({1} : Finset (Fin 5)) then rename (lowerInitSub 0) B_high ∣ lowerB4 (polyFn P) r
              else ∀ s : NonTop4, ¬ rename (lowerInitSub 0) B_high ∣ rename (lowerInitSub r) (wronskianSub P s) := by
            by_cases hr1 : r = 1
            · subst hr1; rw [ite_eq_left (by simp), lowerB4_eq_rename_topBSub hMA, heq01]
              exact ⟨rename (lowerInitSub 1) B_low, by rw [hB_fac, map_mul]⟩
            · rw [ite_eq_right (by simp [hr1])]; exact (hLr_234 r hr0 hr1).2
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
          · exact Or.inl (not_dvd_clearedUpperZero_on_F_general h hBh_irr hBh_dvd (by decide) hv
              (by simpa [show dIdx5 0 4 (by decide) = 3 by decide] using hv_f) {1}
              (fun r _ _ ↦ hA_nd r) hS_spec hAdeg (by rw [hspec_eq]; exact hA01))
          · exact Or.inr (not_dvd_clearedUpperZero_on_F_general h hBh_irr hBh_dvd (by decide) hv
              (by simpa [show dIdx5 0 4 (by decide) = 3 by decide] using hv_f) {1}
              (fun r _ _ ↦ hA_nd r) hS_spec hBdeg (by rw [hspec_eq]; exact hB01))
      exact case3c_kill_y3_of_U_pair h hA0_eq hB0_eq hdet hBh_irr hBh_dvd hy0_Bh (Or.inl rfl)
        hA_nd hU1_nd hU4_nd (Or.inl ((hLr_234 4 (by decide) (by decide)).2 (w3Sub 1)))
  -- Step 3.2: Prove `b₁ = 0` (`b` is a nonzero constant, `y₃ ∉ g.vars`, `y₃ ∉ B.vars`)!
  have hb₁_zero : b₁ = 0 := by
    by_contra hb₁_ne
    have hb_irr : Irreducible (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K) := by
      have h1 := irreducible_linear_graph (K := K) (α := C b₁) (β := C b₀) (v := w3Sub 3)
        (by simp [hb₁_ne]) (by simp) (by simp)
        (fun q hq _ ↦ isUnit_of_dvd_one (dvd_trans hq ((isUnit_iff_ne_zero.mpr hb₁_ne).map C).dvd))
      simpa [add_comm] using h1
    have hy3_b : w3Sub 3 ∈ (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K).vars := by
      by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
      have h1 : pderiv (w3Sub 3) (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K) = C b₁ := by simp
      rw [h1] at hpd; exact hb₁_ne (by simpa using congrArg (MvPolynomial.eval 0) hpd)
    have hb_dvd_Blow : (C b₀ + C b₁ * X (w3Sub 3)) ∣ B_low := by
      have hdB0 : (C b₀ + C b₁ * X (w3Sub 3)) ∣ evalZeroVar (w3Sub 0) B_high * B_low := by
        rw [← hB0_split, show B0 = evalZeroVar (w3Sub 0) (topBSub P) from rfl, hB0_eq]; exact dvd_mul_left _ _
      rcases hb_irr.prime.dvd_or_dvd hdB0 with hBh | hBl
      · exfalso
        have hBh0_ne : evalZeroVar (w3Sub 0) B_high ≠ 0 := fun h0 ↦ hB0_ne (by rw [hB0_split, h0, zero_mul])
        have hy3_in := vars_evalZeroVar_subset (w3Sub 0) B_high (notMem_vars_of_dvd hBh0_ne hBh |> fun h1 ↦ by
          by_contra hnot; exact h1 hnot hy3_b)
        exact absurd (hBh_bit3 (w3Sub 3) hy3_in) (by decide)
      · exact hBl
    have hb_dvd_B : (C b₀ + C b₁ * X (w3Sub 3)) ∣ topBSub P := dvd_trans hb_dvd_Blow ⟨B_high, by rw [hB_fac, mul_comm]⟩
    have hy3_g : w3Sub 3 ∉ g.vars := fun hm ↦ by
      have hdeg := degreeOf_mul_eq_add_of_domain hg_ne (show C b₀ + C b₁ * X (w3Sub 3) ≠ 0 from hb_irr.ne_zero) (w3Sub 3)
      rw [← hB0_eq] at hdeg
      change B0.degreeOf (w3Sub 3) = _ at hdeg
      have hle : B0.degreeOf (w3Sub 3) ≤ 1 := (degreeOf_evalZeroVar_le' _ _ _).trans (hBdeg (w3Sub 3))
      have hg1 : 1 ≤ g.degreeOf (w3Sub 3) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hm)
      have hb1 : 1 ≤ (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K).degreeOf (w3Sub 3) :=
        Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hy3_b)
      omega
    have hF_dvd_g' : F ∣ g := by
      have hdB0 : F ∣ g * (C b₀ + C b₁ * X (w3Sub 3)) := by
        rw [← hB0_eq]; obtain ⟨q, hq⟩ := hdvd
        refine ⟨evalZeroVar (w3Sub 0) q, ?_⟩
        rw [hq, map_mul, evalZeroVar_eq_self_of_notMem_vars (by rw [hF_vars]; simp; decide)]
      rcases hF_irr.prime.dvd_or_dvd hdB0 with hFg | hFb
      · exact hFg
      · exfalso
        have hw13_not_b : w2Sub 1 3 (by decide) ∉ (C b₀ + C b₁ * X (w3Sub 3) : MvPolynomial NonTop4 K).vars := fun hm ↦ by
          rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
          · rw [vars_C] at h1; exact Finset.notMem_empty _ h1
          · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h2a | h2b
            · rw [vars_C] at h2a; exact Finset.notMem_empty _ h2a
            · rw [vars_X, Finset.mem_singleton] at h2b; exact absurd h2b (by decide)
        exact notMem_vars_of_dvd hb_irr.ne_zero hFb hw13_not_b (by rw [hF_vars]; simp)
    -- Split on whether `Kw12 := C b₀ + C b₁ * X w₁₂ ∣ g`:
    set Kw12 : MvPolynomial NonTop4 K := C b₀ + C b₁ * X (w2Sub 1 2 (by decide))
    by_cases hKw12 : Kw12 ∣ g
    · have hKw12_irr : Irreducible Kw12 := by
        have h1 := irreducible_linear_graph (K := K) (α := C b₁) (β := C b₀) (v := w2Sub 1 2 (by decide))
          (by simp [hb₁_ne]) (by simp) (by simp)
          (fun q hq _ ↦ isUnit_of_dvd_one (dvd_trans hq ((isUnit_iff_ne_zero.mpr hb₁_ne).map C).dvd))
        simpa [Kw12, add_comm] using h1
      have hw12_in : w2Sub 1 2 (by decide) ∈ Kw12.vars := by
        by_contra hnot; have hpd := pderiv_eq_zero_of_notMem_vars hnot
        have h1 : pderiv (w2Sub 1 2 (by decide)) Kw12 = C b₁ := by simp [Kw12]
        rw [h1] at hpd; exact hb₁_ne (by simpa using congrArg (MvPolynomial.eval 0) hpd)
      have hKw12_dvd_B : Kw12 ∣ topBSub P := by
        have hdB0 : Kw12 ∣ evalZeroVar (w3Sub 0) B_high * B_low := by
          rw [← hB0_split, show B0 = evalZeroVar (w3Sub 0) (topBSub P) from rfl, hB0_eq]; exact dvd_mul_of_dvd_left hKw12 _
        rcases hKw12_irr.prime.dvd_or_dvd hdB0 with hBh | hBl
        · exfalso
          have hBh0_ne : evalZeroVar (w3Sub 0) B_high ≠ 0 := fun h0 ↦ hB0_ne (by rw [hB0_split, h0, zero_mul])
          have hm := vars_evalZeroVar_subset (w3Sub 0) B_high (by
            by_contra hnot; exact notMem_vars_of_dvd hBh0_ne hBh hnot hw12_in)
          exact absurd (hBh_bit3 (w2Sub 1 2 (by decide)) hm) (by decide)
        · exact dvd_trans hBl ⟨B_high, by rw [hB_fac, mul_comm]⟩
      exact case3c_kill_Kw12_dvd_g h hNotBoth01 hA0_eq hB0_eq hdet hy0_g hy3_g hg_ne hg_deg hF_dvd_g' hb₁_ne hKw12_dvd_B
    · -- `¬ Kw12 ∣ g`: check whether `(C b₀ + C b₁ * X y₀) ∣ A`!
      by_cases hK0_A : (C b₀ + C b₁ * X (w3Sub 0)) ∣ topASub P
      · exact case3c_kill_K0_dvd_A h hA0_eq hB0_eq hdet hb₁_ne hy3_g hy0_g hb_dvd_B hK0_A hKw12
      · -- Now `Kf := C b₀ + C b₁ * X y₃ ∣ B` has `¬ Kf(L₀) ∣ lowerA4 r` for ALL `r : Fin 5`!
        set Kf : MvPolynomial NonTop4 K := C b₀ + C b₁ * X (w3Sub 3)
        have hA_nd (r : Fin 5) : ¬ rename (lowerInitSub 0) Kf ∣ lowerA4 (polyFn P) r := by
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
          · exact not_dvd_lowerA4_self h hb_irr hb_dvd_B 0
          · rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 3, hy3_b, by decide⟩ hAne
          · rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 3, hy3_b, by decide⟩ hAne
          · rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 3, hy3_b, by decide⟩ hAne
          · intro hd; apply hK0_A
            have heq : rename (lowerInitSub 0) Kf = rename (lowerInitSub 4) (C b₀ + C b₁ * X (w3Sub 0)) := by
              simp [Kf, show lowerInitSub 0 (w3Sub 3) = lowerInitSub 4 (w3Sub 0) by decide]
            rw [heq, lowerA4_eq_rename_topASub hMA] at hd
            obtain ⟨q, hq⟩ := hd
            let inv4 := Function.invFun (lowerInitSub 4)
            have hinv : inv4 ∘ lowerInitSub 4 = id := funext (Function.leftInverse_invFun (lowerInitSub_injective 4))
            have h1 := congrArg (rename inv4) hq
            rw [map_mul, rename_rename, rename_rename, hinv, rename_id, AlgHom.id_apply, AlgHom.id_apply] at h1
            exact ⟨rename inv4 q, h1⟩
        have hU4_nd : ¬ rename (lowerInitSub 0) Kf ∣ clearedUpperZero P 4 0 (topASub P) ∨
                      ¬ rename (lowerInitSub 0) Kf ∣ clearedUpperZero P 4 0 (topBSub P) :=
          Or.inl (not_dvd_clearedUpperZero_on_F h hb_irr hb_dvd_B (by decide : (4 : Fin 5) ≠ 0) hy3_b (by decide)
            (fun r hr0 hr4 ↦ ⟨hA_nd r, fun _ ↦ not_dvd_lower_of_exists_bit_true hr0
              ⟨w3Sub 3, hy3_b, by revert r hr0 hr4; decide⟩
              (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)⟩) hAdeg
            (by simpa [show upSlot 4 0 = w3Sub 0 by decide] using hA0_ne))
        have hU1_nd : ¬ rename (lowerInitSub 0) Kf ∣ clearedUpperZero P 1 0 (topASub P) ∨
                      ¬ rename (lowerInitSub 0) Kf ∣ clearedUpperZero P 1 0 (topBSub P) :=
          case3c_U1_nd_of_not_Kw12 h hA0_eq hB0_eq hdet hb₁_ne hy0_g hy3_g hg_deg hb_irr hy3_b hb_dvd_B hA_nd hKw12
        exact case3c_kill_y3_of_U_pair h hA0_eq hB0_eq hdet hb_irr hb_dvd_B hy3_b (Or.inl rfl)
          hA_nd hU1_nd hU4_nd (Or.inr (not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 3, hy3_b, by decide⟩
            (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)))
  -- Now `b₁ = 0`, `b₀ ≠ 0`, `a₁ ≠ 0`, `B₀ = C b₀ * g`, `y₃ ∉ g.vars`!
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ hdet (by rw [h0, hb₁_zero]; ring)
  have ha₁_ne : a₁ ≠ 0 := fun h0 ↦ hdet (by rw [h0, hb₁_zero]; ring)
  have hB0_g : B0 = C b₀ * g := by change evalZeroVar (w3Sub 0) (topBSub P) = _; rw [hB0_eq, hb₁_zero, map_zero, zero_mul, add_zero, mul_comm]
  have hy3_g : w3Sub 3 ∉ g.vars := fun hm ↦ by
    have ha_ne' : C a₀ + C a₁ * X (w3Sub 3) ≠ 0 := fun h0 ↦ ha₁_ne (by
      have hpd := congrArg (pderiv (w3Sub 3)) h0; simp  at hpd; exact hpd)
    have hdeg := degreeOf_mul_eq_add_of_domain hg_ne ha_ne' (w3Sub 3)
    rw [← hA0_eq] at hdeg
    change A0.degreeOf (w3Sub 3) = _ at hdeg
    have hle : A0.degreeOf (w3Sub 3) ≤ 1 := (degreeOf_evalZeroVar_le' _ _ _).trans (hAdeg (w3Sub 3))
    have hg1 : 1 ≤ g.degreeOf (w3Sub 3) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hm)
    have ha1 : 1 ≤ (C a₀ + C a₁ * X (w3Sub 3) : MvPolynomial NonTop4 K).degreeOf (w3Sub 3) := Nat.pos_of_ne_zero fun h0 ↦ ha₁_ne (by
      have hpd : pderiv (w3Sub 3) (C a₀ + C a₁ * X (w3Sub 3) : MvPolynomial NonTop4 K) = C a₁ := by simp
      have hnot : w3Sub 3 ∉ (C a₀ + C a₁ * X (w3Sub 3) : MvPolynomial NonTop4 K).vars :=
        fun hm' ↦ mem_vars_iff_degreeOf_ne_zero.mp hm' h0
      rw [pderiv_eq_zero_of_notMem_vars hnot] at hpd; simpa using congrArg (MvPolynomial.eval 0) hpd.symm)
    omega
  -- Reusable helper: `g ∣ B0` with `B0 = C b₀ * g` (`b₀ ≠ 0`), so `F ∣ g` and `F ∣ B_high|_{y₀=0} * B_low`!
  have hF_dvd_g : F ∣ g := by
    have hdB0 : F ∣ B0 := by
      obtain ⟨q, hq⟩ := hdvd
      refine ⟨evalZeroVar (w3Sub 0) q, ?_⟩
      change evalZeroVar (w3Sub 0) (topBSub P) = _
      rw [hq, map_mul, evalZeroVar_eq_self_of_notMem_vars (by rw [hF_vars]; simp; decide)]
    rw [hB0_g] at hdB0
    obtain ⟨q, hq⟩ := hdB0
    refine ⟨C b₀⁻¹ * q, ?_⟩
    have h1 := congrArg (C b₀⁻¹ * ·) hq
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb₀_ne, map_one, one_mul] at h1
    rw [h1]; ring
  -- Reusable sub-helper: kills `B_high` whenever `y₂ ∈ B_high.vars` (used in both Step 3.3 and Step 3.4)!
  have hkill_Bh_of_y2 (hBh_irr : Irreducible B_high) (hy0_Bh : w3Sub 0 ∈ B_high.vars) (hy2_Bh : w3Sub 2 ∈ B_high.vars) : False := by
    have hBh_dvd : B_high ∣ topBSub P := ⟨B_low, hB_fac⟩
    have hLr (r : Fin 5) (hr0 : r ≠ 0) :
        ¬ rename (lowerInitSub 0) B_high ∣ lowerA4 (polyFn P) r ∧
        ∀ s : NonTop4, ¬ rename (lowerInitSub 0) B_high ∣ rename (lowerInitSub r) (wronskianSub P s) := by
      fin_cases r
      · exact absurd rfl hr0
      · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, hy2_Bh, by decide⟩ hAne,
          fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, hy2_Bh, by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
      · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 0, hy0_Bh, by decide⟩ hAne,
          fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 0, hy0_Bh, by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
      · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 0, hy0_Bh, by decide⟩ hAne,
          fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 0, hy0_Bh, by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
      · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 0, hy0_Bh, by decide⟩ hAne,
          fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 0, hy0_Bh, by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    have hA_nd (r : Fin 5) : ¬ rename (lowerInitSub 0) B_high ∣ lowerA4 (polyFn P) r := by
      by_cases hr0 : r = 0
      · subst hr0; exact not_dvd_lowerA4_self h hBh_irr hBh_dvd 0
      · exact (hLr r hr0).1
    have hU1_nd : ¬ rename (lowerInitSub 0) B_high ∣ clearedUpperZero P 1 0 (topASub P) ∨
                  ¬ rename (lowerInitSub 0) B_high ∣ clearedUpperZero P 1 0 (topBSub P) :=
      Or.inl (not_dvd_clearedUpperZero_on_F h hBh_irr hBh_dvd (by decide) hy0_Bh (by decide)
        (fun r hr0 _ ↦ ⟨(hLr r hr0).1, fun _ ↦ (hLr r hr0).2 _⟩) hAdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hA0_ne))
    by_cases hU4_nd : ¬ rename (lowerInitSub 0) B_high ∣ clearedUpperZero P 4 0 (topASub P) ∨
                      ¬ rename (lowerInitSub 0) B_high ∣ clearedUpperZero P 4 0 (topBSub P)
    · exact case3c_kill_y3_of_U_pair h hA0_eq hB0_eq hdet hBh_irr hBh_dvd hy0_Bh (Or.inl rfl)
        hA_nd hU1_nd hU4_nd (Or.inl ((hLr 4 (by decide)).2 (w3Sub 1)))
    · push Not at hU4_nd
      -- `B_high(L₀) ∣ clearedUpperZero P 4 0 B`, and `∀ v ∈ B_high.vars, v.1 3 = true`!
      have hdvd' := irred_rename_dvd_evalZeroVar_of_dvd_clearedUpperZero h (m := 0) (u := 4) (Or.inl rfl) (Or.inr rfl)
        hBh_irr hBh_dvd hy0_Bh (fun v hv ↦ by simpa [show dIdx5 0 4 (by decide) = 3 by decide] using hBh_bit3 v hv)
        hLr hU4_nd.2
      dsimp only at hdvd'
      set u4OfL0 : NonTop4 → NonTop4 := fun v ↦
        if ht : Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v).1 ≠ top4V then ⟨Fin.removeNth 4 (lowerInitSub 0 v).1, ht⟩ else w0Sub
      set Kf' := rename u4OfL0 B_high
      -- Lift `u4OfL0` to a bijection `φ` on `{v | v.1 3 = true}` to show `Irreducible Kf'` and compute its vars!
      have hu4_inj_all : ∀ v₁ v₂ : NonTop4, v₁.1 3 = true → v₂.1 3 = true → u4OfL0 v₁ = u4OfL0 v₂ → v₁ = v₂ := by
        intro v₁ v₂ h1 h2 heq
        dsimp only [u4OfL0] at heq
        have hne1 : Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₁).1 ≠ top4V := by
          intro htop
          have hb := congrArg (fun x : Vertex 4 ↦ x 0) htop
          have h0 : (Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₁).1) 0 = false := by
            simpa [Fin.removeNth] using lowerInitSub_bit_self 0 v₁
          rw [h0] at hb; exact (by decide : false ≠ top4V 0) hb
        have hne2 : Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₂).1 ≠ top4V := by
          intro htop
          have hb := congrArg (fun x : Vertex 4 ↦ x 0) htop
          have h0 : (Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₂).1) 0 = false := by
            simpa [Fin.removeNth] using lowerInitSub_bit_self 0 v₂
          rw [h0] at hb; exact (by decide : false ≠ top4V 0) hb
        rw [dite_eq_left hne1, dite_eq_left hne2] at heq
        have hrem : Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₁).1 = Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₂).1 :=
          congrArg Subtype.val heq
        have hb4_1 : (lowerInitSub 0 v₁).1 4 = true := by
          rw [lowerInitSub_bit 0 4 (by decide) v₁, show dIdx5 0 4 (by decide) = 3 by decide]; exact h1
        have hb4_2 : (lowerInitSub 0 v₂).1 4 = true := by
          rw [lowerInitSub_bit 0 4 (by decide) v₂, show dIdx5 0 4 (by decide) = 3 by decide]; exact h2
        have hL : lowerInitSub 0 v₁ = lowerInitSub 0 v₂ := Subtype.ext (funext fun i ↦ by
          by_cases hi : i = 4
          · subst hi; rw [hb4_1, hb4_2]
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            exact congrFun hrem j)
        exact lowerInitSub_injective 0 hL
      have hu4_inj : ∀ v₁ ∈ B_high.vars, ∀ v₂ ∈ B_high.vars, u4OfL0 v₁ = u4OfL0 v₂ → v₁ = v₂ :=
        fun v₁ hv₁ v₂ hv₂ heq ↦ hu4_inj_all v₁ v₂ (hBh_bit3 v₁ hv₁) (hBh_bit3 v₂ hv₂) heq
      have hex_bij : ∃ φ : NonTop4 → NonTop4, Injective φ ∧ ∀ v ∈ B_high.vars, u4OfL0 v = φ v := by
        have hcard : (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).card =
            ((Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).image u4OfL0).card :=
          (Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦
            hu4_inj_all v₁ v₂ (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2 heq).symm
        have hcomp : (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 ≠ true).card =
            (Finset.univ \ (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).image u4OfL0).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), ← hcard]
          have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset NonTop4)) (fun v : NonTop4 ↦ v.1 3 = true)
          change (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).card +
            (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 ≠ true).card = _ at hsum
          omega
        let e := Finset.equivOfCardEq hcomp
        let φ : NonTop4 → NonTop4 := fun v ↦
          if hv : v.1 3 = true then u4OfL0 v else (e ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1
        refine ⟨φ, ?_, fun v hv ↦ by dsimp only [φ]; rw [dite_eq_left (hBh_bit3 v hv)]⟩
        intro v₁ v₂ heq
        by_cases h1 : v₁.1 3 = true
        · by_cases h2 : v₂.1 3 = true
          · dsimp only [φ] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq; exact hu4_inj_all v₁ v₂ h1 h2 heq
          · exfalso; dsimp only [φ] at heq; rw [dite_eq_left h1, dite_eq_right h2] at heq
            have hm1 : u4OfL0 v₁ ∈ (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).image u4OfL0 :=
              Finset.mem_image.mpr ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
            have hm2 := (e ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).2
            rw [← heq] at hm2; exact (Finset.mem_sdiff.mp hm2).2 hm1
        · by_cases h2 : v₂.1 3 = true
          · exfalso; dsimp only [φ] at heq; rw [dite_eq_right h1, dite_eq_left h2] at heq
            have hm2 : u4OfL0 v₂ ∈ (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).image u4OfL0 :=
              Finset.mem_image.mpr ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
            have hm1 := (e ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).2
            rw [heq] at hm1; exact (Finset.mem_sdiff.mp hm1).2 hm2
          · dsimp only [φ] at heq; rw [dite_eq_right h1, dite_eq_right h2] at heq
            exact congrArg Subtype.val (e.injective (Subtype.ext heq))
      obtain ⟨φ, hφ_inj, hφ_eq⟩ := hex_bij
      have hKf'_eq : Kf' = rename φ B_high := rename_eq_of_eq_on_vars hφ_eq
      have hKf'_irr : Irreducible Kf' := hKf'_eq ▸ irreducible_rename_of_injective hφ_inj hBh_irr
      have hw12_Kf' : w2Sub 1 2 (by decide) ∈ Kf'.vars := by
        rw [hKf'_eq, show w2Sub 1 2 (by decide) = φ (w3Sub 2) from (by dsimp only [u4OfL0]; decide : w2Sub 1 2 (by decide) = u4OfL0 (w3Sub 2)).trans (hφ_eq (w3Sub 2) hy2_Bh)]
        exact (mem_vars_rename_of_injective hφ_inj B_high (w3Sub 2)).mpr hy2_Bh
      have hw23_Kf' : w2Sub 2 3 (by decide) ∈ Kf'.vars := by
        rw [hKf'_eq, show w2Sub 2 3 (by decide) = φ (w3Sub 0) from (by dsimp only [u4OfL0]; decide : w2Sub 2 3 (by decide) = u4OfL0 (w3Sub 0)).trans (hφ_eq (w3Sub 0) hy0_Bh)]
        exact (mem_vars_rename_of_injective hφ_inj B_high (w3Sub 0)).mpr hy0_Bh
      have hKf'_bit0 : ∀ w ∈ Kf'.vars, w.1 0 = false := fun w hw ↦ by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename u4OfL0 B_high hw)
        dsimp only [u4OfL0]
        exact (by decide : ∀ v' : NonTop4, (if ht : Fin.removeNth 4 (lowerInitSub 0 v').1 ≠ top4V then (⟨Fin.removeNth 4 (lowerInitSub 0 v').1, ht⟩ : NonTop4) else w0Sub).1 0 = false) v
      have hKf'_dvd_B : Kf' ∣ topBSub P := by
        have hdB0 : Kf' ∣ evalZeroVar (w3Sub 0) B_high * B_low := by
          rw [← hB0_split]; simpa [show upSlot 4 0 = w3Sub 0 by decide] using hdvd'
        rcases hKf'_irr.prime.dvd_or_dvd hdB0 with hBh' | hBl
        · exfalso
          have hBh0_ne : evalZeroVar (w3Sub 0) B_high ≠ 0 := fun h0 ↦ hB0_ne (by rw [hB0_split, h0, zero_mul])
          have hm := vars_evalZeroVar_subset (w3Sub 0) B_high (by
            by_contra hnot; exact notMem_vars_of_dvd hBh0_ne hBh' hnot hw12_Kf')
          exact absurd (hBh_bit3 (w2Sub 1 2 (by decide)) hm) (by decide)
        · exact dvd_trans hBl ⟨B_high, by rw [hB_fac, mul_comm]⟩
      have hKf'_eq01 : rename (lowerInitSub 0) Kf' = rename (lowerInitSub 1) Kf' :=
        rename_eq_of_eq_on_vars fun w hw ↦
          (by decide : ∀ u : NonTop4, u.1 0 = false → lowerInitSub 0 u = lowerInitSub 1 u) w (hKf'_bit0 w hw)
      have hLr' (r : Fin 5) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
          ¬ rename (lowerInitSub 0) Kf' ∣ lowerA4 (polyFn P) r ∧
          ∀ s : NonTop4, ¬ rename (lowerInitSub 0) Kf' ∣ rename (lowerInitSub r) (wronskianSub P s) := by
        fin_cases r
        · exact absurd rfl hr0
        · exact absurd rfl hr1
        · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 1 2 (by decide), hw12_Kf', by decide⟩ hAne,
            fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 1 2 (by decide), hw12_Kf', by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
        · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 1 2 (by decide), hw12_Kf', by decide⟩ hAne,
            fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 1 2 (by decide), hw12_Kf', by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
        · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 2 3 (by decide), hw23_Kf', by decide⟩ hAne,
            fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w2Sub 2 3 (by decide), hw23_Kf', by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
      have hA_nd' (r : Fin 5) : ¬ rename (lowerInitSub 0) Kf' ∣ lowerA4 (polyFn P) r := by
        by_cases hr0 : r = 0
        · subst hr0; exact not_dvd_lowerA4_self h hKf'_irr hKf'_dvd_B 0
        · by_cases hr1 : r = 1
          · subst hr1; rw [hKf'_eq01]; exact not_dvd_lowerA4_self h hKf'_irr hKf'_dvd_B 1
          · exact (hLr' r hr0 hr1).1
      have hU1_nd' : ¬ rename (lowerInitSub 0) Kf' ∣ clearedUpperZero P 1 0 (topASub P) ∨
                     ¬ rename (lowerInitSub 0) Kf' ∣ clearedUpperZero P 1 0 (topBSub P) :=
        Or.inl (not_dvd_clearedUpperZero_on_F h hKf'_irr hKf'_dvd_B (by decide) hw12_Kf' (by decide)
          (fun r hr0 hr1 ↦ ⟨(hLr' r hr0 hr1).1, fun _ ↦ (hLr' r hr0 hr1).2 _⟩) hAdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hA0_ne))
      have hU4_nd' : ¬ rename (lowerInitSub 0) Kf' ∣ clearedUpperZero P 4 0 (topASub P) ∨
                     ¬ rename (lowerInitSub 0) Kf' ∣ clearedUpperZero P 4 0 (topBSub P) := by
        have hAB01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) ≠ 0 ∨
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) ≠ 0 := by
          by_contra hboth; push Not at hboth; exact hNotBoth01 hboth
        have hS_spec (r : Fin 5) (hr0 : r ≠ 0) (hr4 : r ≠ 4) :
            if r ∈ ({1} : Finset (Fin 5)) then rename (lowerInitSub 0) Kf' ∣ lowerB4 (polyFn P) r
            else ∀ s : NonTop4, ¬ rename (lowerInitSub 0) Kf' ∣ rename (lowerInitSub r) (wronskianSub P s) := by
          by_cases hr1 : r = 1
          · subst hr1; rw [ite_eq_left (by decide), hKf'_eq01, lowerB4_eq_rename_topBSub hMA]
            obtain ⟨q, hq⟩ := hKf'_dvd_B; exact ⟨rename (lowerInitSub 1) q, by rw [hq, map_mul]⟩
          · rw [ite_eq_right (by simp [hr1])]; exact (hLr' r hr0 hr1).2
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
        · exact Or.inl (not_dvd_clearedUpperZero_on_F_general h hKf'_irr hKf'_dvd_B (by decide) hw12_Kf' (by decide) {1}
            (fun r _ _ ↦ hA_nd' r) hS_spec hAdeg (by rw [hspec_eq]; exact hA01))
        · exact Or.inr (not_dvd_clearedUpperZero_on_F_general h hKf'_irr hKf'_dvd_B (by decide) hw12_Kf' (by decide) {1}
            (fun r _ _ ↦ hA_nd' r) hS_spec hBdeg (by rw [hspec_eq]; exact hB01))
      exact case3c_kill_y3_of_U_pair h hA0_eq hB0_eq hdet hKf'_irr hKf'_dvd_B hw12_Kf' (Or.inl rfl)
        hA_nd' hU1_nd' hU4_nd' (Or.inl ((hLr' 4 (by decide) (by decide)).2 (w3Sub 1)))
  -- Step 3.3: Prove `evalZeroVar y₂ g ≠ 0`!
  have hg_y2_ne : evalZeroVar (w3Sub 2) g ≠ 0 := by
    intro hg_y2
    have hXy2_g : X (w3Sub 2) ∣ g := ⟨pderiv (w3Sub 2) g, by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hg_deg (w3Sub 2)); rwa [hg_y2, add_zero] at h1⟩
    have hXy2_B0 : X (w3Sub 2) ∣ evalZeroVar (w3Sub 0) B_high * B_low := by
      rw [← hB0_split, hB0_g]; exact dvd_mul_of_dvd_right hXy2_g _
    rcases (irreducible_X_sub (w3Sub 2)).prime.dvd_or_dvd hXy2_B0 with hBh | hBl
    · rcases hBh_cases with rfl | ⟨hBh_irr, hy0_Bh⟩
      · have : evalZeroVar (w3Sub 0) (1 : MvPolynomial NonTop4 K) = 1 := map_one _
        rw [this] at hBh; exact (irreducible_X_sub (w3Sub 2)).not_isUnit (isUnit_of_dvd_one hBh)
      · have hBh0_ne : evalZeroVar (w3Sub 0) B_high ≠ 0 := fun h0 ↦ hB0_ne (by rw [hB0_split, h0, zero_mul])
        have hy2_Bh : w3Sub 2 ∈ B_high.vars := vars_evalZeroVar_subset (w3Sub 0) B_high (by
          by_contra hnot; exact notMem_vars_of_dvd hBh0_ne hBh hnot (by simp))
        exact hkill_Bh_of_y2 hBh_irr hy0_Bh hy2_Bh
    · have hXy2_B : X (w3Sub 2) ∣ topBSub P := dvd_trans hBl ⟨B_high, by rw [hB_fac, mul_comm]⟩
      -- Split on whether `X w₁₂ ∣ g`:
      by_cases hXw12_g : X (w2Sub 1 2 (by decide)) ∣ g
      · have hXw12_B : X (w2Sub 1 2 (by decide)) ∣ topBSub P := by
          have hdB0 : X (w2Sub 1 2 (by decide)) ∣ evalZeroVar (w3Sub 0) B_high * B_low := by
            rw [← hB0_split, hB0_g]; exact dvd_mul_of_dvd_right hXw12_g _
          rcases (irreducible_X_sub (w2Sub 1 2 (by decide))).prime.dvd_or_dvd hdB0 with hBh' | hBl'
          · exfalso
            have hBh0_ne : evalZeroVar (w3Sub 0) B_high ≠ 0 := fun h0 ↦ hB0_ne (by rw [hB0_split, h0, zero_mul])
            have hm : w2Sub 1 2 (by decide) ∈ B_high.vars := vars_evalZeroVar_subset (w3Sub 0) B_high (by
              by_contra hnot; exact notMem_vars_of_dvd hBh0_ne hBh' hnot (by simp))
            exact absurd (hBh_bit3 (w2Sub 1 2 (by decide)) hm) (by decide)
          · exact dvd_trans hBl' ⟨B_high, by rw [hB_fac, mul_comm]⟩
        exact case3c_kill_Kw12_dvd_g h hNotBoth01 hA0_eq hB0_eq hdet hy0_g hy3_g hg_ne hg_deg hF_dvd_g
          (c₀ := 0) (c₁ := 1) one_ne_zero
          (show (C (0 : K) + C (1 : K) * X (w2Sub 1 2 (by decide))) ∣ topBSub P by simpa using hXw12_B)
      · -- `¬ X w₁₂ ∣ g`: apply `case3c_kill_y3_of_U_pair` to `Kf = X y₂`, `u_hi = 3`!
        have hA_nd (r : Fin 5) : ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ lowerA4 (polyFn P) r := by
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl
          · exact not_dvd_lowerA4_self h (irreducible_X_sub _) hXy2_B 0
          · rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, by simp, by decide⟩ hAne
          · rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, by simp, by decide⟩ hAne
          · intro hd; apply hA0_ne
            have heq : rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) = rename (lowerInitSub 3) (X (w3Sub 0)) := by
              simp [show lowerInitSub 0 (w3Sub 2) = lowerInitSub 3 (w3Sub 0) by decide]
            rw [heq, lowerA4_eq_rename_topASub hMA] at hd
            obtain ⟨q, hq⟩ := hd
            let inv3 := Function.invFun (lowerInitSub 3)
            have hinv : inv3 ∘ lowerInitSub 3 = id := funext (Function.leftInverse_invFun (lowerInitSub_injective 3))
            have h1 := congrArg (rename inv3) hq
            rw [map_mul, rename_rename, rename_rename, hinv, rename_id, AlgHom.id_apply, AlgHom.id_apply] at h1
            change evalZeroVar (w3Sub 0) (topASub P) = 0
            rw [h1, map_mul, evalZeroVar_X_self, zero_mul]
          · rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, by simp, by decide⟩ hAne
        have hU3_nd : ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ clearedUpperZero P 3 0 (topASub P) ∨
                      ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ clearedUpperZero P 3 0 (topBSub P) :=
          Or.inl (not_dvd_clearedUpperZero_on_F h (irreducible_X_sub _) hXy2_B (by decide : (3 : Fin 5) ≠ 0) (vstar := w3Sub 2) (by simp) (by decide)
            (fun r hr0 hr3 ↦ ⟨hA_nd r, fun _ ↦ not_dvd_lower_of_exists_bit_true hr0
              ⟨w3Sub 2, by simp, by revert r hr0 hr3; decide⟩
              (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)⟩) hAdeg
            (by simpa [show upSlot 3 0 = w3Sub 0 by decide] using hA0_ne))
        have hU4_nd : ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ clearedUpperZero P 4 0 (topASub P) ∨
                      ¬ rename (lowerInitSub 0) (X (w3Sub 2) : MvPolynomial NonTop4 K) ∣ clearedUpperZero P 4 0 (topBSub P) :=
          case3c_U4_nd_of_not_Xw12 h hB0_g hb₀_ne hy0_g hy3_g hA_nd hXw12_g
        exact case3c_kill_y3_of_U_pair h hA0_eq hB0_eq hdet (irreducible_X_sub _) hXy2_B (vstar := w3Sub 2) (by simp) (Or.inr (Or.inr rfl))
          hA_nd hU3_nd hU4_nd (Or.inl (not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, by simp, by decide⟩
            (wronskianSub_ne_zero h.irreducible h.fullSupport hMA _)))
  -- Step 3.4: Prove `evalZeroVar y₁ g ≠ 0` (3 lines from `hNotBoth01`!) AND `evalZeroVar y₁ (evalZeroVar y₂ g) ≠ 0`!
  have hg_y1_ne : evalZeroVar (w3Sub 1) g ≠ 0 := fun hg1 ↦ hNotBoth01 ⟨by
    rw [evalZeroVar_comm', show evalZeroVar (w3Sub 0) (topASub P) = g * (C a₀ + C a₁ * X (w3Sub 3)) from hA0_eq, map_mul, hg1, zero_mul],
    by rw [evalZeroVar_comm', show evalZeroVar (w3Sub 0) (topBSub P) = C b₀ * g from hB0_g, map_mul, hg1, mul_zero]⟩
  have hg_y12_ne : evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) g) ≠ 0 := by
    intro hg12
    -- Factor `g` into irreducibles to find an irreducible `F₁₂ ∣ g` with `evalZeroVar y₁ (evalZeroVar y₂ F₁₂) = 0`!
    obtain ⟨s, hs_prime, hs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors g hg_ne
    have hprod_0 : evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) s.prod) = 0 := by
      obtain ⟨u, hu⟩ := hs_ass
      have h1 := congrArg (fun p ↦ evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) p)) hu
      rw [map_mul, map_mul, hg12] at h1
      have hu_ne : evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) (u : MvPolynomial NonTop4 K)) ≠ 0 :=
        ((u.isUnit.map (evalZeroVar (w3Sub 2))).map (evalZeroVar (w3Sub 1))).ne_zero
      exact (mul_eq_zero.mp h1).resolve_right hu_ne
    rw [map_multiset_prod, map_multiset_prod] at hprod_0
    have h0mem := Multiset.prod_eq_zero_iff.mp hprod_0
    rw [Multiset.mem_map] at h0mem
    obtain ⟨q1, hq1_mem, hF12_0⟩ := h0mem
    rw [Multiset.mem_map] at hq1_mem
    obtain ⟨F12, hF12_mem, rfl⟩ := hq1_mem
    have hF12_irr : Irreducible F12 := (hs_prime F12 hF12_mem).irreducible
    have hF12_dvd_g : F12 ∣ g := dvd_trans (Multiset.dvd_prod hF12_mem) hs_ass.dvd
    have hy1_F12 : w3Sub 1 ∈ F12.vars := by
      by_contra hnot
      have heq : evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) F12) = evalZeroVar (w3Sub 2) F12 :=
        evalZeroVar_eq_self_of_notMem_vars (fun hm ↦ hnot (vars_evalZeroVar_subset (w3Sub 2) F12 hm))
      rw [heq] at hF12_0
      obtain ⟨q, hq⟩ := hF12_dvd_g
      exact hg_y2_ne (by rw [hq, map_mul, hF12_0, zero_mul])
    have hy2_F12 : w3Sub 2 ∈ F12.vars := by
      by_contra hnot
      have heq : evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) F12) = evalZeroVar (w3Sub 1) F12 := by
        rw [evalZeroVar_eq_self_of_notMem_vars hnot]
      rw [heq] at hF12_0
      obtain ⟨q, hq⟩ := hF12_dvd_g
      exact hg_y1_ne (by rw [hq, map_mul, hF12_0, zero_mul])
    have hF12_B0 : F12 ∣ evalZeroVar (w3Sub 0) B_high * B_low := by
      rw [← hB0_split, hB0_g]; exact dvd_mul_of_dvd_right hF12_dvd_g _
    rcases hF12_irr.prime.dvd_or_dvd hF12_B0 with hBh | hBl
    · rcases hBh_cases with rfl | ⟨hBh_irr, hy0_Bh⟩
      · rw [map_one] at hBh; exact hF12_irr.not_isUnit (isUnit_of_dvd_one hBh)
      · have hBh0_ne : evalZeroVar (w3Sub 0) B_high ≠ 0 := fun h0 ↦ hB0_ne (by rw [hB0_split, h0, zero_mul])
        have hy2_Bh : w3Sub 2 ∈ B_high.vars := vars_evalZeroVar_subset (w3Sub 0) B_high (by
          by_contra hnot; exact notMem_vars_of_dvd hBh0_ne hBh hnot hy2_F12)
        exact hkill_Bh_of_y2 hBh_irr hy0_Bh hy2_Bh
    · have hF12_B : F12 ∣ topBSub P := dvd_trans hBl ⟨B_high, by rw [hB_fac, mul_comm]⟩
      have hLr (r : Fin 5) (hr0 : r ≠ 0) :
          ¬ rename (lowerInitSub 0) F12 ∣ lowerA4 (polyFn P) r ∧
          ∀ s : NonTop4, ¬ rename (lowerInitSub 0) F12 ∣ rename (lowerInitSub r) (wronskianSub P s) := by
        fin_cases r
        · exact absurd rfl hr0
        · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 1, hy1_F12, by decide⟩ hAne,
            fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 1, hy1_F12, by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
        · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, hy2_F12, by decide⟩ hAne,
            fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 2, hy2_F12, by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
        · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 1, hy1_F12, by decide⟩ hAne,
            fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 1, hy1_F12, by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
        · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 1, hy1_F12, by decide⟩ hAne,
            fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w3Sub 1, hy1_F12, by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
      have hA_nd (r : Fin 5) : ¬ rename (lowerInitSub 0) F12 ∣ lowerA4 (polyFn P) r := by
        by_cases hr0 : r = 0
        · subst hr0; exact not_dvd_lowerA4_self h hF12_irr hF12_B 0
        · exact (hLr r hr0).1
      -- `U₃` is ALWAYS nondeg (since `y₂.1 2 = false` = `y₂.1 (dIdx5 0 3)`)!
      have hU3_nd : ¬ rename (lowerInitSub 0) F12 ∣ clearedUpperZero P 3 0 (topASub P) ∨
                    ¬ rename (lowerInitSub 0) F12 ∣ clearedUpperZero P 3 0 (topBSub P) :=
        Or.inl (not_dvd_clearedUpperZero_on_F h hF12_irr hF12_B (by decide : (3 : Fin 5) ≠ 0) hy2_F12 (by decide)
          (fun r hr0 _ ↦ ⟨(hLr r hr0).1, fun _ ↦ (hLr r hr0).2 _⟩) hAdeg (by simpa [show upSlot 3 0 = w3Sub 0 by decide] using hA0_ne))
      -- `U₄` is ALSO nondeg (if deg, `irred_rename_dvd_evalZeroVar_of_dvd_clearedUpperZero` gives `Kf' ∣ g` with `w₁₂, w₁₃ ∈ Kf'.vars`, contradicting `F ∣ g` and `g.degreeOf w₁₃ ≤ 1`!)
      have hU4_nd : ¬ rename (lowerInitSub 0) F12 ∣ clearedUpperZero P 4 0 (topASub P) ∨
                    ¬ rename (lowerInitSub 0) F12 ∣ clearedUpperZero P 4 0 (topBSub P) := by
        by_contra hboth; push Not at hboth
        have hF12_bit3 : ∀ v ∈ F12.vars, v.1 3 = true := fun v hv ↦ by
          by_contra hnt
          have hf : v.1 3 = false := by revert hnt; cases v.1 3 <;> simp
          exact (not_dvd_clearedUpperZero_on_F h hF12_irr hF12_B (by decide : (4 : Fin 5) ≠ 0) hv
            (by simpa [show dIdx5 0 4 (by decide) = 3 by decide] using hf)
            (fun r hr0 _ ↦ ⟨(hLr r hr0).1, fun _ ↦ (hLr r hr0).2 _⟩) hAdeg
            (by simpa [show upSlot 4 0 = w3Sub 0 by decide] using hA0_ne)) hboth.1
        have hdvd' := irred_rename_dvd_evalZeroVar_of_dvd_clearedUpperZero h (m := 0) (u := 4) (Or.inl rfl) (Or.inr rfl)
          hF12_irr hF12_B hy1_F12 (fun v hv ↦ by simpa [show dIdx5 0 4 (by decide) = 3 by decide] using hF12_bit3 v hv)
          hLr hboth.2
        dsimp only at hdvd'
        set u4OfL0 : NonTop4 → NonTop4 := fun v ↦
          if ht : Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v).1 ≠ top4V then ⟨Fin.removeNth 4 (lowerInitSub 0 v).1, ht⟩ else w0Sub
        set Kf' := rename u4OfL0 F12
        have hu4_inj_all : ∀ v₁ v₂ : NonTop4, v₁.1 3 = true → v₂.1 3 = true → u4OfL0 v₁ = u4OfL0 v₂ → v₁ = v₂ := by
          intro v₁ v₂ h1 h2 heq
          dsimp only [u4OfL0] at heq
          have hne1 : Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₁).1 ≠ top4V := by
            intro htop
            have hb := congrArg (fun x : Vertex 4 ↦ x 0) htop
            have h0 : (Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₁).1) 0 = false := by
              simpa [Fin.removeNth] using lowerInitSub_bit_self 0 v₁
            rw [h0] at hb; exact (by decide : false ≠ top4V 0) hb
          have hne2 : Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₂).1 ≠ top4V := by
            intro htop
            have hb := congrArg (fun x : Vertex 4 ↦ x 0) htop
            have h0 : (Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₂).1) 0 = false := by
              simpa [Fin.removeNth] using lowerInitSub_bit_self 0 v₂
            rw [h0] at hb; exact (by decide : false ≠ top4V 0) hb
          rw [dite_eq_left hne1, dite_eq_left hne2] at heq
          have hrem : Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₁).1 = Fin.removeNth (4 : Fin 5) (lowerInitSub 0 v₂).1 :=
            congrArg Subtype.val heq
          have hb4_1 : (lowerInitSub 0 v₁).1 4 = true := by
            rw [lowerInitSub_bit 0 4 (by decide) v₁, show dIdx5 0 4 (by decide) = 3 by decide]; exact h1
          have hb4_2 : (lowerInitSub 0 v₂).1 4 = true := by
            rw [lowerInitSub_bit 0 4 (by decide) v₂, show dIdx5 0 4 (by decide) = 3 by decide]; exact h2
          have hL : lowerInitSub 0 v₁ = lowerInitSub 0 v₂ := Subtype.ext (funext fun i ↦ by
            by_cases hi : i = 4
            · subst hi; rw [hb4_1, hb4_2]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
              exact congrFun hrem j)
          exact lowerInitSub_injective 0 hL
        have hex_bij : ∃ φ : NonTop4 → NonTop4, Injective φ ∧ ∀ v ∈ F12.vars, u4OfL0 v = φ v := by
          have hcard : (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).card =
              ((Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).image u4OfL0).card :=
            (Finset.card_image_of_injOn fun v₁ hv₁ v₂ hv₂ heq ↦
              hu4_inj_all v₁ v₂ (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2 heq).symm
          have hcomp : (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 ≠ true).card =
              (Finset.univ \ (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).image u4OfL0).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), ← hcard]
            have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset NonTop4)) (fun v : NonTop4 ↦ v.1 3 = true)
            change (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).card +
              (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 ≠ true).card = _ at hsum
            omega
          let e := Finset.equivOfCardEq hcomp
          let φ : NonTop4 → NonTop4 := fun v ↦
            if hv : v.1 3 = true then u4OfL0 v else (e ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩).1
          refine ⟨φ, ?_, fun v hv ↦ by dsimp only [φ]; rw [dite_eq_left (hF12_bit3 v hv)]⟩
          intro v₁ v₂ heq
          by_cases h1 : v₁.1 3 = true
          · by_cases h2 : v₂.1 3 = true
            · dsimp only [φ] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq; exact hu4_inj_all v₁ v₂ h1 h2 heq
            · exfalso; dsimp only [φ] at heq; rw [dite_eq_left h1, dite_eq_right h2] at heq
              have hm1 : u4OfL0 v₁ ∈ (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).image u4OfL0 :=
                Finset.mem_image.mpr ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
              have hm2 := (e ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).2
              rw [← heq] at hm2; exact (Finset.mem_sdiff.mp hm2).2 hm1
          · by_cases h2 : v₂.1 3 = true
            · exfalso; dsimp only [φ] at heq; rw [dite_eq_right h1, dite_eq_left h2] at heq
              have hm2 : u4OfL0 v₂ ∈ (Finset.univ.filter fun v : NonTop4 ↦ v.1 3 = true).image u4OfL0 :=
                Finset.mem_image.mpr ⟨v₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
              have hm1 := (e ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).2
              rw [heq] at hm1; exact (Finset.mem_sdiff.mp hm1).2 hm2
            · dsimp only [φ] at heq; rw [dite_eq_right h1, dite_eq_right h2] at heq
              exact congrArg Subtype.val (e.injective (Subtype.ext heq))
        obtain ⟨φ, hφ_inj, hφ_eq⟩ := hex_bij
        have hKf'_eq : Kf' = rename φ F12 := rename_eq_of_eq_on_vars hφ_eq
        have hKf'_irr : Irreducible Kf' := hKf'_eq ▸ irreducible_rename_of_injective hφ_inj hF12_irr
        have hw12_Kf' : w2Sub 1 2 (by decide) ∈ Kf'.vars := by
          rw [hKf'_eq, show w2Sub 1 2 (by decide) = φ (w3Sub 2) from (by dsimp only [u4OfL0]; decide : w2Sub 1 2 (by decide) = u4OfL0 (w3Sub 2)).trans (hφ_eq (w3Sub 2) hy2_F12)]
          exact (mem_vars_rename_of_injective hφ_inj F12 (w3Sub 2)).mpr hy2_F12
        have hw13_Kf' : w2Sub 1 3 (by decide) ∈ Kf'.vars := by
          rw [hKf'_eq, show w2Sub 1 3 (by decide) = φ (w3Sub 1) from (by dsimp only [u4OfL0]; decide : w2Sub 1 3 (by decide) = u4OfL0 (w3Sub 1)).trans (hφ_eq (w3Sub 1) hy1_F12)]
          exact (mem_vars_rename_of_injective hφ_inj F12 (w3Sub 1)).mpr hy1_F12
        have hKf'_dvd_g : Kf' ∣ g := by
          have hdB0 : Kf' ∣ C b₀ * g := by rw [← hB0_g]; simpa [show upSlot 4 0 = w3Sub 0 by decide] using hdvd'
          obtain ⟨q, hq⟩ := hdB0
          refine ⟨C b₀⁻¹ * q, ?_⟩
          have h1 := congrArg (C b₀⁻¹ * ·) hq
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb₀_ne, map_one, one_mul] at h1
          rw [h1]; ring
        -- Both `F ∣ g` and `Kf' ∣ g` are irreducible and share `w₁₃`, so `Associated Kf' F`, contradicting `w₁₂ ∈ Kf'.vars \ F.vars`!
        have hass : Associated Kf' F := by
          by_contra hnass
          have hmul_dvd : F * Kf' ∣ g := by
            obtain ⟨q, hq⟩ := hF_dvd_g
            have hK_q : Kf' ∣ q := by
              rw [hq] at hKf'_dvd_g
              rcases hKf'_irr.prime.dvd_or_dvd hKf'_dvd_g with hKF | hKq
              · exact absurd (hKf'_irr.associated_of_dvd hF_irr hKF) hnass
              · exact hKq
            obtain ⟨r, hr⟩ := hK_q; exact ⟨r, by rw [hq, hr]; ring⟩
          have hdeg_le := degreeOf_dvd_le hg_ne hmul_dvd (w2Sub 1 3 (by decide))
          rw [degreeOf_mul_eq_add_of_domain hF_irr.ne_zero hKf'_irr.ne_zero] at hdeg_le
          have h1 : 1 ≤ F.degreeOf (w2Sub 1 3 (by decide)) :=
            Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp (by rw [hF_vars]; simp))
          have h2 : 1 ≤ Kf'.degreeOf (w2Sub 1 3 (by decide)) :=
            Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hw13_Kf')
          have h3 := hg_deg (w2Sub 1 3 (by decide)); omega
        exact notMem_vars_of_dvd hF_irr.ne_zero hass.dvd (by rw [hF_vars]; simp; decide) hw12_Kf'
      exact case3c_kill_y3_of_U_pair h hA0_eq hB0_eq hdet hF12_irr hF12_B hy1_F12 (Or.inr (Or.inr rfl))
        hA_nd hU3_nd hU4_nd (Or.inl ((hLr 4 (by decide)).2 (w3Sub 1)))
  -- Step 3.5: Final kill via `hLam23B`!
  have hLam23_g : rename pairCollapse23 (evalZeroVar (w3Sub 1) g) = 0 := by
    rw [evalZeroVar_comm', show evalZeroVar (w3Sub 0) (topBSub P) = C b₀ * g from hB0_g,
      map_mul, map_mul, evalZeroVar_C, rename_C] at hLam23B
    exact (mul_eq_zero.mp hLam23B).resolve_left (by simp [hb₀_ne])
  obtain ⟨s, hs_prime, hs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors g hg_ne
  have hprod_0 : rename pairCollapse23 (evalZeroVar (w3Sub 1) s.prod) = 0 := by
    obtain ⟨u, hu⟩ := hs_ass
    have h1 := congrArg (fun p ↦ rename pairCollapse23 (evalZeroVar (w3Sub 1) p)) hu
    rw [map_mul, map_mul, hLam23_g] at h1
    have hu_ne : rename pairCollapse23 (evalZeroVar (w3Sub 1) (u : MvPolynomial NonTop4 K)) ≠ 0 :=
      ((u.isUnit.map (evalZeroVar (w3Sub 1))).map (rename pairCollapse23)).ne_zero
    exact (mul_eq_zero.mp h1).resolve_right hu_ne
  rw [map_multiset_prod, map_multiset_prod] at hprod_0
  have h0mem := Multiset.prod_eq_zero_iff.mp hprod_0
  rw [Multiset.mem_map] at h0mem
  obtain ⟨q1, hq1_mem, hF'_0⟩ := h0mem
  rw [Multiset.mem_map] at hq1_mem
  obtain ⟨F', hF'_mem, rfl⟩ := hq1_mem
  have hF'_irr : Irreducible F' := (hs_prime F' hF'_mem).irreducible
  have hF'_dvd_g : F' ∣ g := dvd_trans (Multiset.dvd_prod hF'_mem) hs_ass.dvd
  have hF'_y1_ne : evalZeroVar (w3Sub 1) F' ≠ 0 := fun h0 ↦ hg_y1_ne (by
    obtain ⟨q, hq⟩ := hF'_dvd_g; rw [hq, map_mul, h0, zero_mul])
  have hF'_deg : ∀ v, (evalZeroVar (w3Sub 1) F').degreeOf v ≤ 1 := fun v ↦
    (degreeOf_evalZeroVar_le' _ _ _).trans ((degreeOf_dvd_le hg_ne hF'_dvd_g v).trans (hg_deg v))
  have hdvd_u23 : (X (w1Sub 2) - X (w1Sub 3)) ∣ evalZeroVar (w3Sub 1) F' :=
    sub_X_dvd_of_multiaffine_pairCollapse (u := w1Sub 2) (v := w1Sub 3) (by decide) (hF'_deg _) hF'_0
  have hu2_F' : w1Sub 2 ∈ F'.vars := vars_evalZeroVar_subset (w3Sub 1) F' (by
    by_contra hnot
    exact notMem_vars_of_dvd hF'_y1_ne hdvd_u23 hnot (by
      by_contra hno; have hpd := pderiv_eq_zero_of_notMem_vars hno
      have h1 : pderiv (w1Sub 2) (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) = 1 := by
        simp [ pderiv_X_of_ne (by decide : w1Sub 3 ≠ w1Sub 2)]
      rw [h1] at hpd; exact one_ne_zero hpd))
  have hu3_F' : w1Sub 3 ∈ F'.vars := vars_evalZeroVar_subset (w3Sub 1) F' (by
    by_contra hnot
    exact notMem_vars_of_dvd hF'_y1_ne hdvd_u23 hnot (by
      by_contra hno; have hpd := pderiv_eq_zero_of_notMem_vars hno
      have h1 : pderiv (w1Sub 3) (X (w1Sub 2) - X (w1Sub 3) : MvPolynomial NonTop4 K) = -1 := by
        simp [ pderiv_X_of_ne (by decide : w1Sub 2 ≠ w1Sub 3)]
      rw [h1] at hpd; exact neg_ne_zero.mpr one_ne_zero hpd))
  have hF'_dvd_B : F' ∣ topBSub P := by
    have hdB0 : F' ∣ evalZeroVar (w3Sub 0) B_high * B_low := by
      rw [← hB0_split, hB0_g]; exact dvd_mul_of_dvd_right hF'_dvd_g _
    rcases hF'_irr.prime.dvd_or_dvd hdB0 with hBh | hBl
    · exfalso
      have hBh0_ne : evalZeroVar (w3Sub 0) B_high ≠ 0 := fun h0 ↦ hB0_ne (by rw [hB0_split, h0, zero_mul])
      have hm := vars_evalZeroVar_subset (w3Sub 0) B_high (by
        by_contra hnot; exact notMem_vars_of_dvd hBh0_ne hBh hnot hu2_F')
      exact absurd (hBh_bit3 (w1Sub 2) hm) (by decide)
    · exact dvd_trans hBl ⟨B_high, by rw [hB_fac, mul_comm]⟩
  -- Check `L₃, L₄` are unconditionally unkilled by `F'(L₀)` (via `u₂.1 2 = true`, `u₃.1 3 = true`)!
  have hLr34 (r : Fin 5) (hr : r = 3 ∨ r = 4) :
      ¬ rename (lowerInitSub 0) F' ∣ lowerA4 (polyFn P) r ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub 0) F' ∣ rename (lowerInitSub r) (wronskianSub P s) := by
    rcases hr with rfl | rfl
    · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w1Sub 2, hu2_F', by decide⟩ hAne,
        fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w1Sub 2, hu2_F', by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    · exact ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) ⟨w1Sub 3, hu3_F', by decide⟩ hAne,
        fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) ⟨w1Sub 3, hu3_F', by decide⟩ (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
  -- Subcase B2 (`∃ v ∈ F'.vars, v.1 0 = true` and `∀ v ∈ F'.vars, v.1 1 = false`): killed directly via `F'(L₁) = F'(L₂)`!
  by_cases hB2 : (∃ v ∈ F'.vars, v.1 0 = true) ∧ (∀ v ∈ F'.vars, v.1 1 = false)
  · exact case3c_kill_F'_bit0_true_bit1_false h hA0_eq hB0_g hb₀_ne ha₁_ne hg_y1_ne hg_y12_ne
      hF'_irr hF'_dvd_B hu2_F' hu3_F' hB2.1 hB2.2
  -- For `r ∈ {1, 2}`, EITHER `L_r` is unkilled OR `F'(L₀) = F'(L_r) ∣ B(L_r)`!
  have h1_dich : (¬ rename (lowerInitSub 0) F' ∣ lowerA4 (polyFn P) 1 ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub 0) F' ∣ rename (lowerInitSub 1) (wronskianSub P s)) ∨
      (¬ rename (lowerInitSub 0) F' ∣ lowerA4 (polyFn P) 1 ∧ rename (lowerInitSub 0) F' ∣ lowerB4 (polyFn P) 1) := by
    by_cases hex0 : ∃ v ∈ F'.vars, v.1 0 = true
    · exact Or.inl ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) (by simpa [show dIdx5 0 1 (by decide) = 0 by decide] using hex0) hAne,
        fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) (by simpa [show dIdx5 0 1 (by decide) = 0 by decide] using hex0) (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    · push Not at hex0
      have heq01 : rename (lowerInitSub 0) F' = rename (lowerInitSub 1) F' :=
        rename_eq_of_eq_on_vars fun v hv ↦
          (by decide : ∀ u : NonTop4, u.1 0 = false → lowerInitSub 0 u = lowerInitSub 1 u) v
            (by have := hex0 v hv; revert this; cases v.1 0 <;> simp)
      refine Or.inr ⟨by rw [heq01]; exact not_dvd_lowerA4_self h hF'_irr hF'_dvd_B 1, ?_⟩
      rw [heq01, lowerB4_eq_rename_topBSub hMA]; obtain ⟨q, hq⟩ := hF'_dvd_B; exact ⟨rename (lowerInitSub 1) q, by rw [hq, map_mul]⟩
  have h2_dich : (¬ rename (lowerInitSub 0) F' ∣ lowerA4 (polyFn P) 2 ∧
      ∀ s : NonTop4, ¬ rename (lowerInitSub 0) F' ∣ rename (lowerInitSub 2) (wronskianSub P s)) ∨
      (¬ rename (lowerInitSub 0) F' ∣ lowerA4 (polyFn P) 2 ∧ rename (lowerInitSub 0) F' ∣ lowerB4 (polyFn P) 2) := by
    by_cases hex1 : ∃ v ∈ F'.vars, v.1 1 = true
    · exact Or.inl ⟨by rw [lowerA4_eq_rename_topASub hMA]; exact not_dvd_lower_of_exists_bit_true (by decide) (by simpa [show dIdx5 0 2 (by decide) = 1 by decide] using hex1) hAne,
        fun s ↦ not_dvd_lower_of_exists_bit_true (by decide) (by simpa [show dIdx5 0 2 (by decide) = 1 by decide] using hex1) (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
    · push Not at hex1
      have hno1 : ∀ v ∈ F'.vars, v.1 1 = false := fun v hv ↦ by have := hex1 v hv; revert this; cases v.1 1 <;> simp
      have hno0 : ∀ v ∈ F'.vars, v.1 0 = false := fun v hv ↦ by
        by_contra hnt
        exact hB2 ⟨⟨v, hv, by revert hnt; cases v.1 0 <;> simp⟩, hno1⟩
      have heq02 : rename (lowerInitSub 0) F' = rename (lowerInitSub 2) F' :=
        rename_eq_of_eq_on_vars fun v hv ↦
          (by decide : ∀ u : NonTop4, u.1 0 = false → u.1 1 = false → lowerInitSub 0 u = lowerInitSub 2 u) v
            (hno0 v hv) (hno1 v hv)
      refine Or.inr ⟨by rw [heq02]; exact not_dvd_lowerA4_self h hF'_irr hF'_dvd_B 2, ?_⟩
      rw [heq02, lowerB4_eq_rename_topBSub hMA]; obtain ⟨q, hq⟩ := hF'_dvd_B; exact ⟨rename (lowerInitSub 2) q, by rw [hq, map_mul]⟩
  have hA_nd (r : Fin 5) : ¬ rename (lowerInitSub 0) F' ∣ lowerA4 (polyFn P) r := by
    fin_cases r
    · exact not_dvd_lowerA4_self h hF'_irr hF'_dvd_B 0
    · rcases h1_dich with h1 | h1; exact h1.1; exact h1.1
    · rcases h2_dich with h2 | h2; exact h2.1; exact h2.1
    · exact (hLr34 3 (Or.inl rfl)).1
    · exact (hLr34 4 (Or.inr rfl)).1
  -- Both `U₁` and `U₄` are nondegenerate on `F'(L₀) = 0` via `not_dvd_clearedUpperZero_on_F_general` (using `u₂.1 0 = false` and `u₂.1 3 = false`)!
  have hU1_nd : ¬ rename (lowerInitSub 0) F' ∣ clearedUpperZero P 1 0 (topASub P) ∨
                ¬ rename (lowerInitSub 0) F' ∣ clearedUpperZero P 1 0 (topBSub P) := by
    rcases h2_dich with ⟨_, hW2_nd⟩ | ⟨_, hB2_dvd⟩
    · exact Or.inr (not_dvd_clearedUpperZero_on_F h hF'_irr hF'_dvd_B (by decide : (1 : Fin 5) ≠ 0) hu2_F' (by decide)
        (fun r hr0 hr1 ↦ by
          fin_cases r
          · exact absurd rfl hr0
          · exact absurd rfl hr1
          · exact ⟨hA_nd 2, fun _ ↦ hW2_nd _⟩
          · exact ⟨hA_nd 3, fun _ ↦ (hLr34 3 (Or.inl rfl)).2 _⟩
          · exact ⟨hA_nd 4, fun _ ↦ (hLr34 4 (Or.inr rfl)).2 _⟩)
        hBdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hB0_ne))
    · refine Or.inr (not_dvd_clearedUpperZero_on_F_general h hF'_irr hF'_dvd_B (by decide) hu2_F' (by decide) {2}
        (fun r _ _ ↦ hA_nd r) (fun r hr0 hr1 ↦ ?_) hBdeg ?_)
      · fin_cases r
        · exact absurd rfl hr0
        · exact absurd rfl hr1
        · rw [ite_eq_left (by decide)]; exact hB2_dvd
        · rw [ite_eq_right (by decide)]; exact (hLr34 3 (Or.inl rfl)).2
        · rw [ite_eq_right (by decide)]; exact (hLr34 4 (Or.inr rfl)).2
      · have hspec : aeval (fun w : NonTop4 ↦
            if w = upSlot 1 0 ∨ ∃ r ∈ ({2} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 1 ∧ w = upSlot 1 r
            then (0 : MvPolynomial NonTop4 K) else X w) (topBSub P) = evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topBSub P)) := by
          generalize (topBSub P) = Q_ind
          induction Q_ind using MvPolynomial.induction_on with
          | C c => simp [evalZeroVar]
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, hp₁]
            by_cases hw0 : w = w3Sub 0
            · subst hw0; simp [show upSlot 1 0 = w3Sub 0 by decide, evalZeroVar]
            · by_cases hw1 : w = w3Sub 1
              · subst hw1; rw [ite_eq_left (Or.inr ⟨2, by decide, by decide, by decide, by decide⟩)]; simp [evalZeroVar, hw0]
              · have hnc : ¬ (w = upSlot 1 0 ∨ ∃ r ∈ ({2} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 1 ∧ w = upSlot 1 r) := by
                  simp [show upSlot 1 0 = w3Sub 0 by decide, show upSlot 1 2 = w3Sub 1 by decide, hw0, hw1]
                rw [ite_eq_right hnc]; simp [evalZeroVar, hw0, hw1]
        rw [hspec, show evalZeroVar (w3Sub 0) (topBSub P) = C b₀ * g from hB0_g, map_mul, evalZeroVar_C]
        exact mul_ne_zero (by simp [hb₀_ne]) hg_y1_ne
  have hU4_nd : ¬ rename (lowerInitSub 0) F' ∣ clearedUpperZero P 4 0 (topASub P) ∨
                ¬ rename (lowerInitSub 0) F' ∣ clearedUpperZero P 4 0 (topBSub P) := by
    rcases h1_dich with ⟨_, hW1_nd⟩ | ⟨_, hB1_dvd⟩ <;> rcases h2_dich with ⟨_, hW2_nd⟩ | ⟨_, hB2_dvd⟩
    · exact Or.inr (not_dvd_clearedUpperZero_on_F h hF'_irr hF'_dvd_B (by decide : (4 : Fin 5) ≠ 0) hu2_F' (by decide)
        (fun r hr0 hr4 ↦ by
          fin_cases r
          · exact absurd rfl hr0
          · exact ⟨hA_nd 1, fun _ ↦ hW1_nd _⟩
          · exact ⟨hA_nd 2, fun _ ↦ hW2_nd _⟩
          · exact ⟨hA_nd 3, fun _ ↦ (hLr34 3 (Or.inl rfl)).2 _⟩
          · exact absurd rfl hr4)
        hBdeg (by simpa [show upSlot 4 0 = w3Sub 0 by decide] using hB0_ne))
    · refine Or.inr (not_dvd_clearedUpperZero_on_F_general h hF'_irr hF'_dvd_B (by decide) hu2_F' (by decide) {2}
        (fun r _ _ ↦ hA_nd r) (fun r hr0 hr4 ↦ ?_) hBdeg ?_)
      · fin_cases r
        · exact absurd rfl hr0
        · rw [ite_eq_right (by decide)]; exact hW1_nd
        · rw [ite_eq_left (by decide)]; exact hB2_dvd
        · rw [ite_eq_right (by decide)]; exact (hLr34 3 (Or.inl rfl)).2
        · exact absurd rfl hr4
      · have hspec : aeval (fun w : NonTop4 ↦
            if w = upSlot 4 0 ∨ ∃ r ∈ ({2} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 4 ∧ w = upSlot 4 r
            then (0 : MvPolynomial NonTop4 K) else X w) (topBSub P) = evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 0) (topBSub P)) := by
          generalize (topBSub P) = Q_ind
          induction Q_ind using MvPolynomial.induction_on with
          | C c => simp [evalZeroVar]
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, hp₁]
            by_cases hw0 : w = w3Sub 0
            · subst hw0; simp [show upSlot 4 0 = w3Sub 0 by decide, evalZeroVar]
            · by_cases hw2 : w = w3Sub 2
              · subst hw2; rw [ite_eq_left (Or.inr ⟨2, by decide, by decide, by decide, by decide⟩)]; simp [evalZeroVar, hw0]
              · have hnc : ¬ (w = upSlot 4 0 ∨ ∃ r ∈ ({2} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 4 ∧ w = upSlot 4 r) := by
                  simp [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 2 = w3Sub 2 by decide, hw0, hw2]
                rw [ite_eq_right hnc]; simp [evalZeroVar, hw0, hw2]
        rw [hspec, show evalZeroVar (w3Sub 0) (topBSub P) = C b₀ * g from hB0_g, map_mul, evalZeroVar_C]
        exact mul_ne_zero (by simp [hb₀_ne]) hg_y2_ne
    · refine Or.inr (not_dvd_clearedUpperZero_on_F_general h hF'_irr hF'_dvd_B (by decide) hu2_F' (by decide) {1}
        (fun r _ _ ↦ hA_nd r) (fun r hr0 hr4 ↦ ?_) hBdeg ?_)
      · fin_cases r
        · exact absurd rfl hr0
        · rw [ite_eq_left (by decide)]; exact hB1_dvd
        · rw [ite_eq_right (by decide)]; exact hW2_nd
        · rw [ite_eq_right (by decide)]; exact (hLr34 3 (Or.inl rfl)).2
        · exact absurd rfl hr4
      · have hspec : aeval (fun w : NonTop4 ↦
            if w = upSlot 4 0 ∨ ∃ r ∈ ({1} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 4 ∧ w = upSlot 4 r
            then (0 : MvPolynomial NonTop4 K) else X w) (topBSub P) = evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topBSub P)) := by
          generalize (topBSub P) = Q_ind
          induction Q_ind using MvPolynomial.induction_on with
          | C c => simp [evalZeroVar]
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, hp₁]
            by_cases hw0 : w = w3Sub 0
            · subst hw0; simp [show upSlot 4 0 = w3Sub 0 by decide, evalZeroVar]
            · by_cases hw1 : w = w3Sub 1
              · subst hw1; rw [ite_eq_left (Or.inr ⟨1, by decide, by decide, by decide, by decide⟩)]; simp [evalZeroVar, hw0]
              · have hnc : ¬ (w = upSlot 4 0 ∨ ∃ r ∈ ({1} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 4 ∧ w = upSlot 4 r) := by
                  simp [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 1 = w3Sub 1 by decide, hw0, hw1]
                rw [ite_eq_right hnc]; simp [evalZeroVar, hw0, hw1]
        rw [hspec, show evalZeroVar (w3Sub 0) (topBSub P) = C b₀ * g from hB0_g, map_mul, evalZeroVar_C]
        exact mul_ne_zero (by simp [hb₀_ne]) hg_y1_ne
    · refine Or.inr (not_dvd_clearedUpperZero_on_F_general h hF'_irr hF'_dvd_B (by decide) hu2_F' (by decide) {1, 2}
        (fun r _ _ ↦ hA_nd r) (fun r hr0 hr4 ↦ ?_) hBdeg ?_)
      · fin_cases r
        · exact absurd rfl hr0
        · rw [ite_eq_left (by decide)]; exact hB1_dvd
        · rw [ite_eq_left (by decide)]; exact hB2_dvd
        · rw [ite_eq_right (by decide)]; exact (hLr34 3 (Or.inl rfl)).2
        · exact absurd rfl hr4
      · have hspec : aeval (fun w : NonTop4 ↦
            if w = upSlot 4 0 ∨ ∃ r ∈ ({1, 2} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 4 ∧ w = upSlot 4 r
            then (0 : MvPolynomial NonTop4 K) else X w) (topBSub P) =
            evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) (evalZeroVar (w3Sub 0) (topBSub P))) := by
          generalize (topBSub P) = Q_ind
          induction Q_ind using MvPolynomial.induction_on with
          | C c => simp [evalZeroVar]
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, hp₁]
            by_cases hw0 : w = w3Sub 0
            · subst hw0; simp [show upSlot 4 0 = w3Sub 0 by decide, evalZeroVar]
            · by_cases hw1 : w = w3Sub 1
              · subst hw1; rw [ite_eq_left (Or.inr ⟨1, by decide, by decide, by decide, by decide⟩)]; simp [evalZeroVar, hw0, show w3Sub 1 ≠ w3Sub 2 by decide]
              · by_cases hw2 : w = w3Sub 2
                · subst hw2; rw [ite_eq_left (Or.inr ⟨2, by decide, by decide, by decide, by decide⟩)]; simp [evalZeroVar, hw0]
                · have hnc : ¬ (w = upSlot 4 0 ∨ ∃ r ∈ ({1, 2} : Finset (Fin 5)), r ≠ 0 ∧ r ≠ 4 ∧ w = upSlot 4 r) := by
                    simp [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 1 = w3Sub 1 by decide,
                      show upSlot 4 2 = w3Sub 2 by decide, hw0, hw1, hw2]
                  rw [ite_eq_right hnc]; simp [evalZeroVar, hw0, hw1, hw2]
        rw [hspec, show evalZeroVar (w3Sub 0) (topBSub P) = C b₀ * g from hB0_g, map_mul, map_mul, evalZeroVar_C, evalZeroVar_C]
        exact mul_ne_zero (by simp [hb₀_ne]) hg_y12_ne
  exact case3c_kill_y3_of_U_pair h hA0_eq hB0_eq hdet hF'_irr hF'_dvd_B hu2_F' (Or.inl rfl)
    hA_nd hU1_nd hU4_nd (Or.inl ((hLr34 4 (Or.inr rfl)).2 (w3Sub 1)))

end LeafBetaH2ClassAconstBranchIDeadInternal

open LeafBetaH2ClassAconstBranchIDeadInternal

/-! ## 6. Master Branch `(I-dead)` Elimination Theorems -/

/-- **Complete elimination of Class `(A-const)` Branch `(I-dead)` over arbitrary characteristic:**
any `AllDegCandidate P` with `P|_{S₁} = h · x` (`rename s1Collapse4 A ≠ 0`, `rename s1Collapse4 B = 0`)
satisfying `Λ₂₃(0)` and any one of the 5 codimension-1 dead-Wronskian disjuncts of Branch `(I-dead)`
unconditionally falls into **Branch `(II')`** (`W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = W_{y₃}|_{y₀=0} = 0`
and constant solve on `{y₀ = 0}`)! -/
theorem branchIDead_implies_branchII' [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (_hLam23A : rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P))) = 0)
    (hLam23B : rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P))) = 0)
    (hdead :
      evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 0)) = 0 ∨
      evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 2)) = 0 ∨
      evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 0)) = 0 ∨
      evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 3)) = 0 ∨
      evalZeroVar (w3Sub 3) (wronskianSub P (w3Sub 0)) = 0) :
    (evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0) ∧
    ((evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
        ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P))) ∨
      (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)) := by
  classical
  -- Step 1: Handle the degenerate codimension-2 case `A|_{y₀=y₁=0} = B|_{y₀=y₁=0} = 0`!
  by_cases hBoth01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0 ∧
                     evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P)) = 0
  · exact branchII'_of_y0_y1_both_zero h hAs1 hBs1 hBoth01.1 hBoth01.2
  -- Step 2: Pick an irreducible factor `F ∣ topBSub P` with `rename s1Collapse4 F = 0`!
  obtain ⟨F, hF_irr, hF_dvd, hFs1⟩ := exists_irred_factor_rename_eq_zero (topBSub_ne_zero' h) s1Collapse4 hBs1
  have hF_deg : ∀ v, F.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le (topBSub_ne_zero' h) hF_dvd v).trans (degreeOf_topBSub_le_one h.multiAffine v)
  obtain ⟨hF_true123, _⟩ := s1_irred_factor_no_minus123_no_plus0 h hF_irr hF_dvd hFs1
  -- Step 3: 4-way signature classification of `F`:
  by_cases hex0 : ∃ v ∈ F.vars, v.1 0 = true
  · -- Case 1: full signature `****`!
    exact branchII'_of_full_star_F h hAs1 hBs1 hF_irr hF_dvd
      (s1_irred_factor_full_star_of_exists_bit0_true h hF_irr hF_dvd hFs1 hex0) hdead
  · -- `∀ v ∈ F.vars, v.1 0 = false`:
    push Not at hex0
    have hF_bit0 : ∀ v ∈ F.vars, v.1 0 = false := fun v hv ↦ by
      have h1 := hex0 v hv; revert h1; cases v.1 0 <;> simp
    by_cases hstar123 : ∀ d : Fin 4, d ≠ 0 → ∃ v ∈ F.vars, v.1 d = false
    · -- Case 2: signature `-***`!
      exact branchII'_of_minus_star3_F h hAs1 hBs1 hBoth01 hF_irr hF_dvd hF_bit0
        (fun d hd ↦ ⟨hstar123 d hd, hF_true123 d hd⟩)
    · -- Case 3: `∃ d ≠ 0, ∀ v ∈ F.vars, v.1 d = true` ⇒ `F` is divisible by one of the 3 `w`-differences!
      push Not at hstar123
      obtain ⟨d, hd0, hall_d⟩ := hstar123
      have hF_bitd : ∀ v ∈ F.vars, v.1 d = true := fun v hv ↦ by
        have h1 := hall_d v hv; revert h1; cases v.1 d <;> simp
      fin_cases d
      · exact absurd rfl hd0
      · -- Case 3a (`d = 1`): `(X w₁₂ - X w₁₃) ∣ F ∣ B`!
        have hpair : rename (pairCollapse4 (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide))) F = 0 := by
          rw [← hFs1]
          exact rename_eq_of_eq_on_vars fun v hv ↦
            (by decide : ∀ u : NonTop4, u.1 0 = false → u.1 1 = true →
              pairCollapse4 (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide)) u = s1Collapse4 u)
              v (hF_bit0 v hv) (hF_bitd v hv)
        exact branchII'_of_w12_sub_w13_dvd_B h hAs1 hBs1 hBoth01
          (dvd_trans (sub_X_dvd_of_multiaffine_pairCollapse (by decide) (hF_deg _) hpair) hF_dvd)
      · -- Case 3b (`d = 2`): `(X w₁₂ - X w₂₃) ∣ F ∣ B`!
        have hpair : rename (pairCollapse4 (w2Sub 1 2 (by decide)) (w2Sub 2 3 (by decide))) F = 0 := by
          let φ : NonTop4 ≃ NonTop4 := Equiv.swap (w1Sub 1) (w1Sub 2)
          have heq : rename φ (rename (pairCollapse4 (w2Sub 1 2 (by decide)) (w2Sub 2 3 (by decide))) F) = 0 := by
            rw [rename_rename, ← hFs1]
            exact rename_eq_of_eq_on_vars fun v hv ↦
              (by decide : ∀ u : NonTop4, u.1 0 = false → u.1 2 = true →
                φ (pairCollapse4 (w2Sub 1 2 (by decide)) (w2Sub 2 3 (by decide)) u) = s1Collapse4 u)
                v (hF_bit0 v hv) (hF_bitd v hv)
          exact rename_injective φ φ.injective (by rw [heq, map_zero])
        exact branchII'_of_w12_sub_w23_dvd_B h hAs1 hBs1 hBoth01
          (dvd_trans (sub_X_dvd_of_multiaffine_pairCollapse (by decide) (hF_deg _) hpair) hF_dvd)
      · -- Case 3c (`d = 3`): `(X w₁₃ - X w₂₃) ∣ F ∣ B`!
        have hpair : rename (pairCollapse4 (w2Sub 1 3 (by decide)) (w2Sub 2 3 (by decide))) F = 0 := by
          let φ : NonTop4 ≃ NonTop4 :=
            (Equiv.swap (w1Sub 1) (w1Sub 3)).trans (Equiv.swap (w2Sub 1 2 (by decide)) (w2Sub 1 3 (by decide)))
          have heq : rename φ (rename (pairCollapse4 (w2Sub 1 3 (by decide)) (w2Sub 2 3 (by decide))) F) = 0 := by
            rw [rename_rename, ← hFs1]
            exact rename_eq_of_eq_on_vars fun v hv ↦
              (by decide : ∀ u : NonTop4, u.1 0 = false → u.1 3 = true →
                φ (pairCollapse4 (w2Sub 1 3 (by decide)) (w2Sub 2 3 (by decide)) u) = s1Collapse4 u)
                v (hF_bit0 v hv) (hF_bitd v hv)
          exact rename_injective φ φ.injective (by rw [heq, map_zero])
        exact branchII'_of_w13_sub_w23_dvd_B h hAs1 hBs1 hBoth01 hLam23B
          (dvd_trans (sub_X_dvd_of_multiaffine_pairCollapse (by decide) (hF_deg _) hpair) hF_dvd)

/-- **Pure-Branch-`(II')` reduction of `GapLeafBetaClassAconst K`:**
combining `gapLeafBetaClassAconst_of_narrow` with `branchIDead_implies_branchII'` eliminates
Branch `(I-dead)` completely over every infinite field `K` of arbitrary characteristic! -/
theorem gapLeafBetaClassAconst_of_branchII' [Infinite K]
    (hBranchII' : ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
      ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
      rename s1Collapse4 (topASub P) ≠ 0 →
      rename s1Collapse4 (topBSub P) = 0 →
      (evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 ∧
        evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 ∧
        evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0) →
      ((evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
          ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P))) ∨
        (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)) →
      False) :
    GapLeafBetaClassAconst K := by
  refine gapLeafBetaClassAconst_of_narrow fun P h h5c hnI1 hn4 hAs1 hBs1 hdisj ↦ ?_
  rcases hdisj with ⟨⟨hLamA, hLamB⟩, hdead⟩ | ⟨hW, hconst⟩
  · obtain ⟨hW, hconst⟩ := branchIDead_implies_branchII' h hAs1 hBs1 hLamA hLamB hdead
    exact hBranchII' P h h5c hnI1 hn4 hAs1 hBs1 hW hconst
  · exact hBranchII' P h h5c hnI1 hn4 hAs1 hBs1 hW hconst


end BranchIDead

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
