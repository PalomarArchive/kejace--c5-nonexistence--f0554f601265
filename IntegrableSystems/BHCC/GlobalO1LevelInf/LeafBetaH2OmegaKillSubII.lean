module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2SubcaseIINarrow
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2Omega6Kill

/-!
# Leaf `(β)` `H₂` Class `(A-nc)` Subcase-II: `Ω₆` Kill & Exact 4-Case Dichotomy

Builds on `LeafBetaH2SubcaseIINarrow` and `LeafBetaH2Omega6Kill` over any infinite field `K`
of arbitrary characteristic:

1. **Part 1 (`classAnc_subcaseII_not_omega6_diag`):**
   Using the `T₀`-diagonal placement `dT0Collapse5` (`a₁ = a₂ = a₃ = a₄ = U`, `a₀` free)
   restricted to `{O_init 0 = 0, a₂₃₄ = μ(U)}`, proves that `(CA|_D, CB|_D)` CANNOT vanish on all
   four `S₁`-blocks `B₀, B₁, B₂, B₃`.
   - Immediate corollary: **`MA ≠ 0`** and **`CA ≠ 0`** unconditionally in
     `GapLeafBetaClassAncSubcaseIINarrow K` (eliminating the `MA = 0` branch 100%).
2. **Part 2 (Pure polynomial algebra on `D`, arbitrary characteristic):**
   - `multiaffine_zero_of_three_blocks_missing_var`: no nonzero multiaffine polynomial in the six
     `w`-variables missing a `w₀`-variable of one block can vanish on the other three blocks
     (eliminates `|nonZ| = 1`).
   - `multiaffine_diag_zero_of_three_blocks_mobius`: for any nonconstant coprime Möbius pair
     `(α(t), β(t))` of degree `≤ 1` (`p s - q r ≠ 0`) over any field `K` of any characteristic
     (including char 2), any multiaffine `(mA, mB)` in `(w₀₁, w₀₂, w₀₃)` satisfying the
     proportionality equations on `B₁, B₂, B₃` vanishes identically on `{w₀₁ = w₀₂ = w₀₃}`.
   - **`classAnc_subcaseII_four_case_dichotomy`**: reduces `GapLeafBetaClassAncSubcaseIINarrow K`
     unconditionally to `MA ≠ 0` and the exact four explicit cases for `(mA|_D, mB|_D)`:
     1. `mA|_D · β(w₀₁) = mB|_D · α(w₀₁)` (`w₀₁` alive),
     2. `mA|_D · β(w₀₂) = mB|_D · α(w₀₂)` (`w₀₂` alive),
     3. `mA|_D · β(w₀₃) = mB|_D · α(w₀₃)` (`w₀₃` alive),
     4. `mA|_D(U, t, t, t) = mB|_D(U, t, t, t) = 0`, `(mA|_D, mB|_D)|_{B₃} ≠ (0, 0)`,
        `mA|_D|_{B₃} β(t) = mB|_D|_{B₃} α(t)`, and (`w₀₂` or `w₀₃` alive in `(MA, MB)`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

noncomputable section

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

section LeafBetaH2OmegaKillSubII

variable {K : Type*} [Field K]

/-! ## 1. `dT0Collapse5` placement and cleared rational profile helpers -/

private theorem degreeOf_eq_zero_iff' {σ : Type*} [DecidableEq σ] (v : σ)
    (F : MvPolynomial σ K) : F.degreeOf v = 0 ↔ v ∉ F.vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]

private theorem degreeOf_evalZeroVar_le' {σ : Type*} [DecidableEq σ] (w₀ v : σ)
    (F : MvPolynomial σ K) : (evalZeroVar w₀ F).degreeOf v ≤ F.degreeOf v := by
  classical
  by_cases hvw : v = w₀
  · subst hvw
    have h0 : (evalZeroVar v F).degreeOf v = 0 :=
      not_not.mp (mem_vars_iff_degreeOf_ne_zero.not.mp (notMem_vars_evalZeroVar v F))
    omega
  · rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hc := mem_support_iff.mp hm
    rw [F.as_sum, map_sum, coeff_sum] at hc
    obtain ⟨d, hd, hdm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hdm' : d = m := by
      unfold evalZeroVar at hdm
      rw [aeval_monomial] at hdm
      by_cases hdw : d w₀ = 0
      · have hprod : (d.prod fun u k ↦ (if u = w₀ then (0 : MvPolynomial σ K) else X u) ^ k) =
            monomial d 1 := by
          rw [monomial_eq, C_1, one_mul]
          refine Finsupp.prod_congr fun u hu ↦ ?_
          have hne : u ≠ w₀ := fun h ↦ (Finsupp.mem_support_iff.mp hu) (h ▸ hdw)
          simp [hne]
        rw [hprod, ← C_eq_algebraMap, C_mul_monomial, mul_one, coeff_monomial] at hdm
        by_contra hne; exact hdm (if_neg hne)
      · have h0 : (d.prod fun u k ↦ (if u = w₀ then (0 : MvPolynomial σ K) else X u) ^ k) = 0 :=
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdw)
            (by simp [zero_pow hdw])
        rw [h0, mul_zero, MvPolynomial.coeff_zero] at hdm
        exact absurd rfl hdm
    rw [← hdm']; exact monomial_le_degreeOf v hd

private theorem eval_poly_aeval {σ : Type*} (f : σ → Polynomial K) (x : K)
    (F : MvPolynomial σ K) :
    (aeval f F).eval x = eval (fun v ↦ (f v).eval x) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v hp => simp [map_mul, Polynomial.eval_mul, aeval_X, eval_X, hp]

private theorem vars_evalZeroVar_subset {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (F : MvPolynomial σ K) : (evalZeroVar w₀ F).vars ⊆ F.vars := by
  intro v hv
  rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
  have hle := degreeOf_evalZeroVar_le' w₀ v F
  omega

private theorem notMem_vars_aeval_of_forall {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → MvPolynomial τ K} {w : τ} (hf : ∀ u, w ∉ (f u).vars) (F : MvPolynomial σ K) :
    w ∉ (aeval f F).vars := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add]; intro hm
    exact (Finset.mem_union.mp (vars_add_subset _ _ hm)).elim hp hq
  | mul_X p u hp =>
    rw [map_mul, aeval_X]; intro hm
    exact (Finset.mem_union.mp (vars_mul _ _ hm)).elim hp (hf u)

/-- The `T₀`-diagonal 5-cube collapse: `a₁ = a₂ = a₃ = a₄ = U`, `a₀` and all weight-2/3 vertices
free. Lower `0` lies on `D`; lowers `1, 2, 3, 4` lie on `T₀`. -/
def dT0Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 2 ∨ w = w1Init 3 ∨ w = w1Init 4 then w1Init 1 else w

private theorem dT0_lower0_facD : ∀ u : NonTop4,
    dT0Collapse5 (lowerInitSub 0 u) = collEmb dT0Collapse5 diagCollapse 0 (diagCollapse u) := by
  decide

private theorem collEmb_dT0_0_injective :
    Injective (collEmb dT0Collapse5 diagCollapse 0) := by decide

private theorem dT0_lower_facT0 : ∀ k : Fin 5, k ≠ 0 → ∀ u : NonTop4,
    dT0Collapse5 (lowerInitSub k u) = collEmb dT0Collapse5 tripleCollapse k (tripleCollapse u) := by
  decide

private theorem collEmb_dT0_T0_injective : ∀ k : Fin 5, k ≠ 0 →
    Injective (collEmb dT0Collapse5 tripleCollapse k) := by decide

private def inclDT0U0 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
    dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 2
  else if u = w3Sub 2 then w1Init 3
  else w1Init 4

private theorem inclDT0U0_injective : Injective inclDT0U0 := by decide

private def inclDT0U1 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
    dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 0
  else if u = w3Sub 2 then w1Init 2
  else w1Init 3

private theorem inclDT0U1_injective : Injective inclDT0U1 := by decide

private theorem inclDT0U0_eq_of_lt (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
    inclDT0U0 u = dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ := by
  dsimp only [inclDT0U0]; exact dif_pos hw

private theorem inclDT0U1_eq_of_lt (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) :
    inclDT0U1 u = dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ := by
  dsimp only [inclDT0U1]; exact dif_pos hw

private theorem clearRat_ne_zero_of_not_dvd_O0 [Infinite K] {F : MvPolynomial (InitialVertex 4) K}
    (hF : F ≠ 0) {v : InitialVertex 4} (hv_O0 : v ∈ (O_init (K := K) 0).vars) (hv_F : v ∉ F.vars) :
    clearSlot (w2Init 3 4 (by decide))
      (pderiv (w2Init 3 4 (by decide)) (O_init (K := K) 0))
      (evalZeroVar (w2Init 3 4 (by decide)) (O_init (K := K) 0)) F ≠ 0 := by
  intro h0
  have hO1 : (O_init (K := K) 0).degreeOf (w2Init 3 4 (by decide)) ≤ 1 := by
    have h1 := degreeOf_O_init_le_one (K := K) 0 0
    have heq : lowerInitSub 0 (lagW2Sub 0) = w2Init 3 4 (by decide) := by decide
    rwa [heq] at h1
  have hOd : pderiv (w2Init 3 4 (by decide)) (O_init (K := K) 0) ≠ 0 := by
    have h1 := pderiv_O_init_ne_zero (K := K) 0 0
    have heq : lowerInitSub 0 (lagW2Sub 0) = w2Init 3 4 (by decide) := by decide
    rwa [heq] at h1
  have hdvd : O_init (K := K) 0 ∣ F := dvd_of_clearSlot_eq_zero (prime_O_init 0) hO1 hOd h0
  exact notMem_vars_of_dvd hF hdvd hv_F hv_O0

private theorem w2Init_mem_vars_O0 (i : Fin 6) :
    lowerInitSub 0 (lagW2Sub i) ∈ (O_init (K := K) 0).vars := by
  have hne := pderiv_O_init_ne_zero (K := K) 0 i
  by_contra hnot
  exact hne (pderiv_eq_zero_of_notMem_vars hnot)

private theorem clearRatProf_aux_degreeOf_CA [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β CA CB : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hCA_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topASub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    (hCB_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topBSub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB) :
    (∀ v : NonTop4, CA.degreeOf v ≤ 1 ∧ CB.degreeOf v ≤ 1) ∧
    (∀ v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4),
      v ∉ CA.vars ∧ v ∉ CB.vars) := by
  have hα_subA : α.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
    subst hvW; decide
  have hβ_subA : β.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
    subst hvW; decide
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  have hα₀_ne : α₀ ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hα₀_sub : α₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hu)
    subst huW; decide
  have hβ₀_sub : β₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hu)
    subst huW; decide
  have hQne (σ : NonTop4) (hσ : σ ≠ w1Sub 1) : α₀ * X σ + β₀ ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv σ) h0
    rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ (Finset.mem_singleton.mp (hα₀_sub h'))),
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ (Finset.mem_singleton.mp (hβ₀_sub h')))] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    exact hα₀_ne hpd
  have hQ123_ne : (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hQne _ (by decide)) (hQne _ (by decide))) (hQne _ (by decide))
  obtain ⟨_, _, _, _, CA', CB', _, hC_noY, hCA_u1, hCB_u1, hCA'_eq, hCB'_eq⟩ :=
    classAnc_mobius_and_t0_factor h hhS hα hAeq hBeq hcop hα_subA hβ_subA hnc
  have hCA_u : CA' = CA := mul_left_cancel₀ hQ123_ne (hCA'_eq.symm.trans hCA_eq)
  have hCB_u : CB' = CB := mul_left_cancel₀ hQ123_ne (hCB'_eq.symm.trans hCB_eq)
  rw [hCA_u] at hC_noY hCA_u1
  rw [hCB_u] at hC_noY hCB_u1
  have hMA_P := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA_P w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA_P v
  have hcl_not_u23 (R C_R : MvPolynomial NonTop4 K) (v : NonTop4) (hv : v = w1Sub 2 ∨ v = w1Sub 3)
      (hCeq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) =
        (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R) :
      v ∉ C_R.vars := by
    by_cases hC0 : C_R = 0
    · rw [hC0, vars_0]; exact Finset.notMem_empty _
    · have hne : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) ≠ 0 :=
        hCeq ▸ mul_ne_zero hQ123_ne hC0
      have hnot_tr (F : MvPolynomial NonTop4 K) : v ∉ (rename tripleCollapse F).vars := by
        intro hmem; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename tripleCollapse F hmem)
        exact (by decide : ∀ v : NonTop4, v = w1Sub 2 ∨ v = w1Sub 3 →
          ∀ u : NonTop4, tripleCollapse u ≠ v) v hv u heq
      have hnot_cl : v ∉ (clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R)).vars := by
        intro hmem
        have hcomp := clearOneSlot_comp_coll tripleCollapse id (w3Sub 0) (by decide) α₀ β₀ R
        rw [Function.id_comp] at hcomp; rw [← hcomp] at hmem
        unfold clearOneSlot at hmem
        rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hαv | hrv
          · exact (by decide : ∀ v : NonTop4, v = w1Sub 2 ∨ v = w1Sub 3 → v ≠ w1Sub 1) v hv
              (Finset.mem_singleton.mp (hα₀_sub hαv))
          · exact hnot_tr _ hrv
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with hβv | hrv
          · exact (by decide : ∀ v : NonTop4, v = w1Sub 2 ∨ v = w1Sub 3 → v ≠ w1Sub 1) v hv
              (Finset.mem_singleton.mp (hβ₀_sub hβv))
          · exact hnot_tr _ hrv
      exact notMem_vars_of_dvd hne ⟨_, by rw [hCeq, mul_comm]⟩ hnot_cl
  have hno6 : ∀ v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4),
      v ∉ CA.vars ∧ v ∉ CB.vars := by
    intro v hv
    by_cases hy : v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4)
    · exact hC_noY v hy
    · have hu23 : v = w1Sub 2 ∨ v = w1Sub 3 :=
        (by decide : ∀ v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4),
          v ∉ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) →
          v = w1Sub 2 ∨ v = w1Sub 3) v hv hy
      exact ⟨hcl_not_u23 _ CA v hu23 hCA_eq, hcl_not_u23 _ CB v hu23 hCB_eq⟩
  have hdeg_other (R C_R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
      (hCeq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) =
        (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R)
      (hCu1 : C_R.degreeOf (w1Sub 1) ≤ 1)
      (hno : ∀ v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4),
        v ∉ C_R.vars) (v : NonTop4) : C_R.degreeOf v ≤ 1 := by
    by_cases hv1 : v = w1Sub 1
    · exact hv1 ▸ hCu1
    · by_cases hv6 : v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4)
      · rw [(degreeOf_eq_zero_iff' v C_R).mpr (hno v hv6)]; exact Nat.zero_le 1
      · by_cases hC0 : C_R = 0
        · rw [hC0, degreeOf_zero]; exact Nat.zero_le 1
        · have hne : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) ≠ 0 :=
            hCeq ▸ mul_ne_zero hQ123_ne hC0
          have hdvd : C_R.degreeOf v ≤ (clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R)).degreeOf v :=
            degreeOf_dvd_le hne ⟨(α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) *
              (α₀ * X (w3Sub 3) + β₀), by rw [hCeq, mul_comm]⟩ v
          refine hdvd.trans ?_
          have hcomp := clearOneSlot_comp_coll tripleCollapse id (w3Sub 0) (by decide) α₀ β₀ R
          rw [Function.id_comp] at hcomp; rw [← hcomp]
          unfold clearOneSlot
          have hvα : α₀.degreeOf v = 0 := (degreeOf_eq_zero_iff' v α₀).mpr fun h' ↦
            hv1 (Finset.mem_singleton.mp (hα₀_sub h'))
          have hvβ : β₀.degreeOf v = 0 := (degreeOf_eq_zero_iff' v β₀).mpr fun h' ↦
            hv1 (Finset.mem_singleton.mp (hβ₀_sub h'))
          have htr_v : tripleCollapse v = v :=
            (by decide : ∀ v : NonTop4, v ≠ w1Sub 1 →
              v ∉ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4) →
              tripleCollapse v = v) v hv1 hv6
          have htr_pre : ∀ x : NonTop4, tripleCollapse x = tripleCollapse v → x = v :=
            (by decide : ∀ v : NonTop4, v ≠ w1Sub 1 →
              v ∉ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4) →
              ∀ x : NonTop4, tripleCollapse x = tripleCollapse v → x = v) v hv1 hv6
          have hdeg_ae : (aeval (fun w ↦ if w = w3Sub 0 then (0 : MvPolynomial NonTop4 K) else X w) R).degreeOf v ≤ 1 := by
            exact (degreeOf_evalZeroVar_le' (w3Sub 0) v R).trans (hR v)
          have hdeg_pd : (pderiv (w3Sub 0) R).degreeOf v ≤ 1 :=
            (degreeOf_pderiv_le' (w3Sub 0) v R).trans (hR v)
          have htr1 : (rename tripleCollapse (aeval (fun w ↦ if w = w3Sub 0 then (0 : MvPolynomial NonTop4 K) else X w) R)).degreeOf v ≤ 1 := by
            have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse
              (aeval (fun w ↦ if w = w3Sub 0 then (0 : MvPolynomial NonTop4 K) else X w) R) v htr_pre
            rw [htr_v] at h1; exact h1.trans hdeg_ae
          have htr2 : (rename tripleCollapse (pderiv (w3Sub 0) R)).degreeOf v ≤ 1 := by
            have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse (pderiv (w3Sub 0) R) v htr_pre
            rw [htr_v] at h1; exact h1.trans hdeg_pd
          refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
          · exact (degreeOf_mul_le v _ _).trans (by omega)
          · exact (degreeOf_mul_le v _ _).trans (by omega)
  exact ⟨fun v ↦ ⟨hdeg_other _ CA hAdeg hCA_eq hCA_u1 (fun w hw ↦ (hno6 w hw).1) v,
    hdeg_other _ CB hBdeg hCB_eq hCB_u1 (fun w hw ↦ (hno6 w hw).2) v⟩, hno6⟩

/-! ## 2. Part 1: Complete pure-kernel kill of `Ω₆ ∣ (CA|_D, CB|_D)` (including `MA = 0`) -/

private def clearRatProf2 (d : ℕ) (num den : NonTop4 → MvPolynomial (InitialVertex 4) K)
    (F : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  ∑ m ∈ F.support, C (F.coeff m) *
    ∏ v : NonTop4, (num v) ^ (m v) * (den v) ^ (d - m v)

private theorem eval_clearRatProf2 (d : ℕ) (num den : NonTop4 → MvPolynomial (InitialVertex 4) K)
    {F : MvPolynomial NonTop4 K} (hF : ∀ v, F.degreeOf v ≤ d)
    (a : InitialData 4 K) (hden : ∀ v, eval a (den v) ≠ 0) :
    eval a (clearRatProf2 d num den F) =
      (∏ v : NonTop4, (eval a (den v)) ^ d) *
        eval (fun v ↦ eval a (num v) / eval a (den v)) F := by
  classical
  unfold clearRatProf2
  rw [map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [map_mul, eval_C, map_prod, map_pow, eval_monomial]
  have hprod_eq : m.prod (fun v e ↦ (eval a (num v) / eval a (den v)) ^ e) =
      ∏ v : NonTop4, (eval a (num v) / eval a (den v)) ^ (m v) :=
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
  rw [hprod_eq]
  have hterm (v : NonTop4) :
      (eval a (den v)) ^ d * (eval a (num v) / eval a (den v)) ^ (m v) =
        (eval a (num v)) ^ (m v) * (eval a (den v)) ^ (d - m v) := by
    have hmv : m v ≤ d := (monomial_le_degreeOf v hm).trans (hF v)
    rw [div_pow]
    have hpow : (eval a (den v)) ^ d = (eval a (den v)) ^ (m v) * (eval a (den v)) ^ (d - m v) := by
      rw [← pow_add, Nat.add_sub_cancel' hmv]
    rw [hpow]
    field_simp [pow_ne_zero (m v) (hden v)]
  calc F.coeff m * ∏ v : NonTop4, eval a (num v) ^ m v * eval a (den v) ^ (d - m v)
      = F.coeff m * ∏ v : NonTop4, (eval a (den v) ^ d * (eval a (num v) / eval a (den v)) ^ m v) := by
        congr 1; refine Finset.prod_congr rfl fun v _ ↦ (hterm v).symm
    _ = F.coeff m * ((∏ v : NonTop4, eval a (den v) ^ d) *
          ∏ v : NonTop4, (eval a (num v) / eval a (den v)) ^ m v) := by
        rw [Finset.prod_mul_distrib]
    _ = (∏ v : NonTop4, eval a (den v) ^ d) *
          (F.coeff m * ∏ v : NonTop4, (eval a (num v) / eval a (den v)) ^ m v) := by
        ring

private theorem rat_ratio_inj2 {D N : MvPolynomial (InitialVertex 4) K} {e : InitialVertex 4}
    (hD : D.degreeOf e ≤ 1) (hN : N.degreeOf e ≤ 1) (a : InitialData 4 K)
    (hW : eval a (pderiv e D * N - D * pderiv e N) ≠ 0)
    {t₁ t₂ : K} (h1 : eval (update a e t₁) D ≠ 0) (h2 : eval (update a e t₂) D ≠ 0)
    (heq : -eval (update a e t₁) N / eval (update a e t₁) D =
      -eval (update a e t₂) N / eval (update a e t₂) D) : t₁ = t₂ := by
  have hcr : eval (update a e t₁) N * eval (update a e t₂) D =
      eval (update a e t₂) N * eval (update a e t₁) D := by
    have h := (div_eq_div_iff h1 h2).mp heq; linear_combination -h
  have hD1 := eval_update_of_degreeOf_le_one hD a t₁
  have hD2 := eval_update_of_degreeOf_le_one hD a t₂
  have hN1 := eval_update_of_degreeOf_le_one hN a t₁
  have hN2 := eval_update_of_degreeOf_le_one hN a t₂
  have hDa := eval_update_of_degreeOf_le_one hD a (a e)
  have hNa := eval_update_of_degreeOf_le_one hN a (a e)
  rw [update_eq_self] at hDa hNa
  rw [map_sub, map_mul, map_mul] at hW
  have hW0 : eval a (pderiv e D) * eval (update a e 0) N -
      eval (update a e 0) D * eval a (pderiv e N) ≠ 0 := by
    intro h0; apply hW; rw [hDa, hNa]; linear_combination h0
  have hfac : (t₂ - t₁) * (eval a (pderiv e D) * eval (update a e 0) N -
      eval (update a e 0) D * eval a (pderiv e N)) = 0 := by
    rw [hD1, hD2, hN1, hN2] at hcr; linear_combination hcr
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hW0)).symm

private theorem pderiv_rename_unique2 {f : NonTop4 → InitialVertex 4} {s : NonTop4}
    (huniq : ∀ u : NonTop4, f u = f s ↔ u = s) (F : MvPolynomial NonTop4 K) :
    pderiv (f s) (rename f F) = rename f (pderiv s F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w hp =>
    simp only [Derivation.leibniz, map_add, map_mul, rename_X, smul_eq_mul, hp, pderiv_X]
    by_cases hw : w = s
    · subst hw; simp only [Pi.single_eq_same, map_one]
    · have hne : f w ≠ f s := fun heq ↦ hw ((huniq w).mp heq)
      simp only [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hne, map_zero]

set_option maxHeartbeats 2400000 in
/-- **Part 1 (`Ω₆`-Factor Kill on `(CA|_D, CB|_D)` in Subcase II):**
Over any infinite field `K` (arbitrary characteristic), `(CA|_D, CB|_D)` CANNOT vanish on all four
`S₁`-blocks `B₀, B₁, B₂, B₃` of `D`. -/
theorem classAnc_subcaseII_not_omega6_diag [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β CA CB MA MB : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hCA_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topASub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    (hCB_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topBSub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB)
    (hCD_ne : rename diagCollapse CA ≠ 0 ∨ rename diagCollapse CB ≠ 0)
    (h5var : MA ≠ 0 → ∃ g g' mA mB : MvPolynomial NonTop4 K,
      g ≠ 0 ∧ g' ≠ 0 ∧ mA ≠ 0 ∧
      MA = g * mA ∧ MB = g * mB ∧
      CA = g' * rename tripleCollapse mA ∧ CB = g' * rename tripleCollapse mB ∧
      (∀ q, q ∣ mA → q ∣ mB → IsUnit q) ∧
      mA.vars ⊆ fiveSurvivingVars ∧ mB.vars ⊆ fiveSurvivingVars ∧
      (∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1) ∧
      rename s1Collapse4 g' = 0 ∧ rename diagCollapse g' ≠ 0)
    (hMA_t0 : rename tripleCollapse MA =
      (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
      (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    -- Vanishing of `(CA, CB)` on all 4 `S₁`-blocks of `D`
    (hB0A : ∀ x₀ x₁ t w3 w4 w5 y, eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) CA = 0)
    (hB1A : ∀ x₀ x₁ t w1 w2 w5 y, eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) CA = 0)
    (hB2A : ∀ x₀ x₁ t w0 w2 w4 y, eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) CA = 0)
    (hB3A : ∀ x₀ x₁ t w0 w1 w3 y, eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) CA = 0)
    (hB0B : ∀ x₀ x₁ t w3 w4 w5 y, eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) CB = 0)
    (hB1B : ∀ x₀ x₁ t w1 w2 w5 y, eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) CB = 0)
    (hB2B : ∀ x₀ x₁ t w0 w2 w4 y, eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) CB = 0)
    (hB3B : ∀ x₀ x₁ t w0 w1 w3 y, eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) CB = 0) :
    False := by
  have hMA_P := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA_P w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA_P v
  obtain ⟨hC_deg, hC_no6⟩ :=
    clearRatProf_aux_degreeOf_CA h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq hCA_eq hCB_eq
  -- By `w1Diag_eq_mul_omega6`, `CA` and `CB` vanish at EVERY point of `D ∩ {Ω₆ = 0}`!
  have hCA_O0 (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) (hO : eval w omega6Poly = 0) :
      eval (w1DiagProfile x₀ x₁ w y) CA = 0 := by
    rw [w1Diag_eq_mul_omega6 (fun v ↦ (hC_deg v).1) x₀ x₁ y (hB0A x₀ x₁ · · · · y)
      (hB1A x₀ x₁ · · · · y) (hB2A x₀ x₁ · · · · y) (hB3A x₀ x₁ · · · · y) w, hO, mul_zero]
  have hCB_O0 (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) (hO : eval w omega6Poly = 0) :
      eval (w1DiagProfile x₀ x₁ w y) CB = 0 := by
    rw [w1Diag_eq_mul_omega6 (fun v ↦ (hC_deg v).2) x₀ x₁ y (hB0B x₀ x₁ · · · · y)
      (hB1B x₀ x₁ · · · · y) (hB2B x₀ x₁ · · · · y) (hB3B x₀ x₁ · · · · y) w, hO, mul_zero]
  -- Setup `O₀ = O_init 0`, `w34 = w2Init 3 4`, `c1 = ∂_{w34} O₀`, `c0 = O₀|_{w34=0}`
  set w34 : InitialVertex 4 := w2Init 3 4 (by decide)
  set O0 : MvPolynomial (InitialVertex 4) K := O_init (K := K) 0
  set c1 : MvPolynomial (InitialVertex 4) K := pderiv w34 O0
  set c0 : MvPolynomial (InitialVertex 4) K := evalZeroVar w34 O0
  have hw34_eq : lowerInitSub 0 (lagW2Sub 0) = w34 := by decide
  have hO0_deg1 : O0.degreeOf w34 ≤ 1 := by
    dsimp only [O0]; rw [← hw34_eq]; exact degreeOf_O_init_le_one (K := K) 0 0
  have hc1_ne : c1 ≠ 0 := by
    dsimp only [c1, O0]; rw [← hw34_eq]; exact pderiv_O_init_ne_zero (K := K) 0 0
  have hc1_no : w34 ∉ c1.vars := notMem_vars_pderiv_of_degreeOf_le_one hO0_deg1
  have hc0_no : w34 ∉ c0.vars := notMem_vars_evalZeroVar w34 O0
  have hO0_decomp : O0 = X w34 * c1 + c0 := eq_X_mul_pderiv_add_evalZeroVar hO0_deg1
  -- Map `α₀, β₀` to `w1Init 1` (`U`)
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  set αU : MvPolynomial (InitialVertex 4) K := rename (dT0Collapse5 ∘ lowerInitSub 1) α₀
  set βU : MvPolynomial (InitialVertex 4) K := rename (dT0Collapse5 ∘ lowerInitSub 1) β₀
  have hα₀_ne : α₀ ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hα₀_sub : α₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hu)
    subst huW; decide
  have hβ₀_sub : β₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hu)
    subst huW; decide
  have hαU_sub : αU.vars ⊆ ({w1Init 1} : Finset (InitialVertex 4)) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename _ α₀ hv)
    have hu1 : u = w1Sub 1 := Finset.mem_singleton.mp (hα₀_sub hu)
    subst hu1; decide
  have hβU_sub : βU.vars ⊆ ({w1Init 1} : Finset (InitialVertex 4)) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename _ β₀ hv)
    have hu1 : u = w1Sub 1 := Finset.mem_singleton.mp (hβ₀_sub hu)
    subst hu1; decide
  have hαU_ne : αU ≠ 0 := fun h0 ↦ hα₀_ne <|
    rename_eq_zero_of_injOn_vars (f := dT0Collapse5 ∘ lowerInitSub 1) hα₀_sub
      (fun x hx y hy _ ↦ by
        rw [Finset.mem_coe, Finset.mem_singleton] at hx hy; rw [hx, hy]) h0
  -- Lower `2, 3, 4` slopes and Wronskians on `dT0Collapse5` (`T₀`)
  set A2 := rename (dT0Collapse5 ∘ lowerInitSub 2) (topASub P)
  set B2 := rename (dT0Collapse5 ∘ lowerInitSub 2) (topBSub P)
  set A3 := rename (dT0Collapse5 ∘ lowerInitSub 3) (topASub P)
  set B3 := rename (dT0Collapse5 ∘ lowerInitSub 3) (topBSub P)
  set A4 := rename (dT0Collapse5 ∘ lowerInitSub 4) (topASub P)
  set B4 := rename (dT0Collapse5 ∘ lowerInitSub 4) (topBSub P)
  have hAT0_ne : rename tripleCollapse (topASub P) ≠ 0 := fun h0 ↦
    tripleAlive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA_P (by decide) h0)
  have hAk_ne (k : Fin 5) (hk : k ≠ 0) : rename (dT0Collapse5 ∘ lowerInitSub k) (topASub P) ≠ 0 :=
    lower_rename_ne_zero_of_fac (dT0_lower_facT0 k hk) (collEmb_dT0_T0_injective k hk) hAT0_ne
  have hWk_y0 (k : Fin 5) (hk : k ≠ 0) :
      rename (dT0Collapse5 ∘ lowerInitSub k) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (dT0_lower_facT0 k hk) (collEmb_dT0_T0_injective k hk)
      (tripleAlive_y0 h)
  have hWk_y1 (k : Fin 5) (hk : k ≠ 0) :
      rename (dT0Collapse5 ∘ lowerInitSub k) (wronskianSub P (w3Sub 1)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (dT0_lower_facT0 k hk) (collEmb_dT0_T0_injective k hk)
      (tripleAlive_y1 h)
  -- Helper: any polynomial in `rename (dT0Collapse5 ∘ lowerInitSub k) R` (`k ∈ {1..4}`) avoids a
  -- variable of `O₀`, hence its `clearSlot w34 c1 c0` is nonzero whenever it is nonzero!
  have hnot_O0_low (k : Fin 5) (hk : k ≠ 0) (R : MvPolynomial NonTop4 K)
      (hR : rename (dT0Collapse5 ∘ lowerInitSub k) R ≠ 0) :
      clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub k) R) ≠ 0 := by
    fin_cases k
    · exact absurd rfl hk
    · -- `k = 1` misses `w2Init 1 2 = lowerInitSub 0 (lagW2Sub 5)`
      refine clearRat_ne_zero_of_not_dvd_O0 hR (w2Init_mem_vars_O0 5) ?_
      intro hv; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ R hv)
      exact (by decide : ∀ u : NonTop4, dT0Collapse5 (lowerInitSub 1 u) ≠ lowerInitSub 0 (lagW2Sub 5)) u heq
    · -- `k = 2` misses `w2Init 1 2 = lowerInitSub 0 (lagW2Sub 5)`
      refine clearRat_ne_zero_of_not_dvd_O0 hR (w2Init_mem_vars_O0 5) ?_
      intro hv; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ R hv)
      exact (by decide : ∀ u : NonTop4, dT0Collapse5 (lowerInitSub 2 u) ≠ lowerInitSub 0 (lagW2Sub 5)) u heq
    · -- `k = 3` misses `w2Init 1 3 = lowerInitSub 0 (lagW2Sub 4)`
      refine clearRat_ne_zero_of_not_dvd_O0 hR (w2Init_mem_vars_O0 4) ?_
      intro hv; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ R hv)
      exact (by decide : ∀ u : NonTop4, dT0Collapse5 (lowerInitSub 3 u) ≠ lowerInitSub 0 (lagW2Sub 4)) u heq
    · -- `k = 4` misses `w2Init 1 4 = lowerInitSub 0 (lagW2Sub 3)`
      refine clearRat_ne_zero_of_not_dvd_O0 hR (w2Init_mem_vars_O0 3) ?_
      intro hv; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ R hv)
      exact (by decide : ∀ u : NonTop4, dT0Collapse5 (lowerInitSub 4 u) ≠ lowerInitSub 0 (lagW2Sub 3)) u heq
  -- Also `clearSlot w34 c1 c0` of `αU` and of `Q1, Q2, Q3` on `L₁` are nonzero!
  have hcl_αU : clearSlot w34 c1 c0 αU ≠ 0 := by
    refine clearRat_ne_zero_of_not_dvd_O0 hαU_ne (w2Init_mem_vars_O0 5) ?_
    intro hv; exact absurd (hαU_sub hv) (by decide)
  -- `L₁` `CA, CB` on `dT0Collapse5`
  set C1A := rename (dT0Collapse5 ∘ lowerInitSub 1) CA
  set C1B := rename (dT0Collapse5 ∘ lowerInitSub 1) CB
  have hC1_ne : C1A ≠ 0 ∨ C1B ≠ 0 := by
    rcases hCD_ne with hA | hB
    · left; intro h0; apply hA
      have hCA0 : CA = 0 := by
        have hfac : rename (dT0Collapse5 ∘ lowerInitSub 1) (rename tripleCollapse CA) = C1A := by
          rw [rename_rename]
          exact rename_eq_of_eq_on_vars fun u _ ↦ by
            exact (by decide : ∀ u : NonTop4, dT0Collapse5 (lowerInitSub 1 (tripleCollapse u)) =
              dT0Collapse5 (lowerInitSub 1 u)) u
        have hCA_tr : rename tripleCollapse CA = CA := by
          have h1 : rename tripleCollapse CA = rename id CA :=
            rename_eq_of_eq_on_vars fun v hv ↦ by
              have hv2 : v ≠ w1Sub 2 := fun e ↦ (hC_no6 (w1Sub 2) (by decide)).1 (e ▸ hv)
              have hv3 : v ≠ w1Sub 3 := fun e ↦ (hC_no6 (w1Sub 3) (by decide)).1 (e ▸ hv)
              exact (by decide : ∀ v : NonTop4, v ≠ w1Sub 2 → v ≠ w1Sub 3 → tripleCollapse v = v) v hv2 hv3
          rwa [rename_id, AlgHom.id_apply] at h1
        rw [hCA_tr] at hfac
        by_contra hne
        exact lower_rename_ne_zero_of_fac (dT0_lower_facT0 1 (by decide))
          (collEmb_dT0_T0_injective 1 (by decide)) (hCA_tr.symm ▸ hne) h0
      rw [hCA0, map_zero]
    · right; intro h0; apply hB
      have hCB0 : CB = 0 := by
        have hCB_tr : rename tripleCollapse CB = CB := by
          have h1 : rename tripleCollapse CB = rename id CB :=
            rename_eq_of_eq_on_vars fun v hv ↦ by
              have hv2 : v ≠ w1Sub 2 := fun e ↦ (hC_no6 (w1Sub 2) (by decide)).2 (e ▸ hv)
              have hv3 : v ≠ w1Sub 3 := fun e ↦ (hC_no6 (w1Sub 3) (by decide)).2 (e ▸ hv)
              exact (by decide : ∀ v : NonTop4, v ≠ w1Sub 2 → v ≠ w1Sub 3 → tripleCollapse v = v) v hv2 hv3
          rwa [rename_id, AlgHom.id_apply] at h1
        by_contra hne
        exact lower_rename_ne_zero_of_fac (dT0_lower_facT0 1 (by decide))
          (collEmb_dT0_T0_injective 1 (by decide)) (hCB_tr.symm ▸ hne) h0
      rw [hCB0, map_zero]
  -- Pointwise datum `d(a)` on `dT0Collapse5` with `w34 := -c0/c1` (so `O₀ = 0`) and `a₂₃₄ := -βU/αU`
  let dO (a : InitialData 4 K) : InitialData 4 K :=
    update (update (a ∘ dT0Collapse5) w34 (-eval a c0 / eval a c1))
      (edgeY5 0 1 (by decide)) (-eval a βU / eval a αU)
  -- Helper: on `dO a`, `eval (dO a) R = eval (update a w34 (-c0/c1)) R` for any `R` free of `edgeY5 0 1`
  have hdO_at (a : InitialData 4 K) (w : InitialVertex 4) (hw1 : w ≠ edgeY5 0 1 (by decide)) :
      dO a w = update (a ∘ dT0Collapse5) w34 (-eval a c0 / eval a c1) w :=
    update_of_ne hw1 _ _
  have hdO_O0 (a : InitialData 4 K) (hc1a : eval a c1 ≠ 0) :
      eval (wLower (dO a) 0) omega6Poly = 0 := by
    rw [← eval_O_init 0 (dO a)]
    have hcomp : ∀ v ∈ O0.vars, dO a v = update a w34 (-eval a c0 / eval a c1) v := by
      intro v hv
      have hne1 : v ≠ edgeY5 0 1 (by decide) := by
        intro heq; subst heq
        have hmem := vars_rename _ _ hv
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        exact (by decide : ∀ i : Fin 6, lowerInitSub 0 (lagW2Sub i) ≠ edgeY5 0 1 (by decide)) i hi
      rw [hdO_at a v hne1]
      by_cases hvw : v = w34
      · subst hvw; simp
      · rw [update_of_ne hvw, update_of_ne hvw, comp_apply]
        have hfix : dT0Collapse5 v = v := by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
          exact (by decide : ∀ i : Fin 6, dT0Collapse5 (lowerInitSub 0 (lagW2Sub i)) =
            lowerInitSub 0 (lagW2Sub i)) i
        rw [hfix]
    change eval (dO a) O0 = 0
    rw [eval_eq_of_eq_on_vars hcomp, hO0_decomp, map_add, map_mul, eval_X, update_self,
      eval_update_of_notMem_vars hc1_no, eval_update_of_notMem_vars hc0_no]
    field_simp [hc1a]; ring
  -- `L₀` is degenerate at `dO a` whenever `hc1a : eval a c1 ≠ 0` and `hαa : eval a αU ≠ 0`
  have hL0_deg (a : InitialData 4 K) (hc1a : eval a c1 ≠ 0) (hαa : eval a αU ≠ 0) :
      eval (dO a) (lowerA4 (polyFn P) 0) = 0 ∧ eval (dO a) (lowerB4 (polyFn P) 0) = 0 := by
    have hprof0 : dO a ∘ lowerInitSub 0 =
        w1DiagProfile (dO a emptyInit) (dO a (w1Init 1)) (wLower (dO a) 0) (yLower (dO a) 0) := by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ lowerInitSub 0 u = emptyInit) ∨
          (Cube.weight u.1 = 1 ∧ dT0Collapse5 (lowerInitSub 0 u) = w1Init 1 ∧
            lowerInitSub 0 u ≠ w34 ∧ lowerInitSub 0 u ≠ edgeY5 0 1 (by decide)) ∨
          (Cube.weight u.1 = 2 ∧ lowerInitSub 0 u = lowerInitSub 0 (lagW2Sub (lagW2Idx u.1))) ∨
          (Cube.weight u.1 = 3 ∧ lowerInitSub 0 u = lowerInitSub 0 (w3Sub (lagW3Idx u.1))) := by
        decide
      rcases hcase u with ⟨hw0, heq⟩ | ⟨hw1, hd, hnw, hne⟩ | ⟨hw2, heq⟩ | ⟨hw3, heq⟩
      · simp [comp_apply, w1DiagProfile, hw0, heq]
      · simp only [comp_apply, w1DiagProfile, hw1, show ¬ (1 = 0) by decide, ↓reduceIte]
        rw [hdO_at a _ hne, update_of_ne hnw, hdO_at a (w1Init 1) (by decide),
          update_of_ne (by decide : w1Init 1 ≠ w34), comp_apply, comp_apply, hd,
          (by decide : dT0Collapse5 (w1Init 1) = w1Init 1)]
      · simp only [comp_apply, w1DiagProfile, hw2, show ¬ (2 = 0) by decide,
          show ¬ (2 = 1) by decide, ↓reduceIte, wLower]
        rw [heq]
      · simp only [comp_apply, w1DiagProfile, hw3, show ¬ (3 = 0) by decide,
          show ¬ (3 = 1) by decide, show ¬ (3 = 2) by decide, ↓reduceIte, yLower]
        rw [heq]
    have htr0 : (dO a ∘ lowerInitSub 0) ∘ tripleCollapse = dO a ∘ lowerInitSub 0 := by
      rw [hprof0]; funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 1 ∧ Cube.weight (tripleCollapse u).1 = 1) ∨
          tripleCollapse u = u := by decide
      rcases hcase u with ⟨hw1, hwt⟩ | heq
      · simp [comp_apply, w1DiagProfile, hw1, hwt]
      · simp [comp_apply, heq]
    have hα0_ev : eval (dO a ∘ lowerInitSub 0) α₀ = eval a αU := by
      dsimp only [αU]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hα₀_sub hv)
      subst hv1
      have h1 : lowerInitSub 0 (w1Sub 1) = w1Init 2 := by decide
      have h2 : dT0Collapse5 (w1Init 2) = w1Init 1 := by decide
      have h3 : dT0Collapse5 (lowerInitSub 1 (w1Sub 1)) = w1Init 1 := by decide
      simp only [comp_apply, h1, hdO_at a (w1Init 2) (by decide),
        update_of_ne (by decide : w1Init 2 ≠ w34), h2, h3]
    have hβ0_ev : eval (dO a ∘ lowerInitSub 0) β₀ = eval a βU := by
      dsimp only [βU]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hβ₀_sub hv)
      subst hv1
      have h1 : lowerInitSub 0 (w1Sub 1) = w1Init 2 := by decide
      have h2 : dT0Collapse5 (w1Init 2) = w1Init 1 := by decide
      have h3 : dT0Collapse5 (lowerInitSub 1 (w1Sub 1)) = w1Init 1 := by decide
      simp only [comp_apply, h1, hdO_at a (w1Init 2) (by decide),
        update_of_ne (by decide : w1Init 2 ≠ w34), h2, h3]
    have hy0_0 : (dO a ∘ lowerInitSub 0) (w3Sub 0) = -eval a βU / eval a αU := by
      have h1 : lowerInitSub 0 (w3Sub 0) = edgeY5 0 1 (by decide) := by decide
      simp [comp_apply, h1, dO]
    have hvan (R C_R : MvPolynomial NonTop4 K) (hRdeg : R.degreeOf (w3Sub 0) ≤ 1)
        (hCeq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) =
          (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R)
        (hC0 : eval (dO a ∘ lowerInitSub 0) C_R = 0) :
        eval (dO a ∘ lowerInitSub 0) R = 0 := by
      have hRtr : (rename tripleCollapse R).degreeOf (w3Sub 0) ≤ 1 := by
        have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse R (w3Sub 0) (by decide)
        have hfix : tripleCollapse (w3Sub 0) = w3Sub 0 := by decide
        rw [hfix] at h1; exact h1.trans hRdeg
      have hev := congrArg (MvPolynomial.eval (dO a ∘ lowerInitSub 0)) hCeq
      rw [eval_clearOneSlot id (w3Sub 0) α₀ β₀ hRtr _ (hα0_ev.symm ▸ hαa), Function.comp_id,
        hα0_ev, hβ0_ev, ← hy0_0, update_eq_self, eval_rename (p := R),
        htr0, map_mul, hC0, mul_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_left hαa
    rw [lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename, eval_rename]
    refine ⟨hvan _ CA (hAdeg _) hCA_eq ?_, hvan _ CB (hBdeg _) hCB_eq ?_⟩
    · rw [hprof0]; exact hCA_O0 _ _ _ _ (hdO_O0 a hc1a)
    · rw [hprof0]; exact hCB_O0 _ _ _ _ (hdO_O0 a hc1a)
  -- On `dO a`, `L₁` evaluates to `Q₁ Q₂ Q₃ · (C1A, C1B) / αU`!
  set a' : InitialData 4 K → InitialData 4 K := fun a ↦ update a w34 (-eval a c0 / eval a c1)
  have hL1_eval (a : InitialData 4 K) (hαa : eval a αU ≠ 0) (R C_R : MvPolynomial NonTop4 K)
      (hRdeg : R.degreeOf (w3Sub 0) ≤ 1) (hC_no0 : w3Sub 0 ∉ C_R.vars)
      (hCeq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) =
        (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R) :
      eval a αU * eval (dO a ∘ lowerInitSub 1) R =
        (eval a αU * a (edgeY5 1 2 (by decide)) + eval a βU) *
        (eval a αU * a (edgeY5 1 3 (by decide)) + eval a βU) *
        (eval a αU * a (edgeY5 1 4 (by decide)) + eval a βU) *
        eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 1) C_R) := by
    have htr1 : (dO a ∘ lowerInitSub 1) ∘ tripleCollapse = dO a ∘ lowerInitSub 1 := by
      funext u
      have hcase : ∀ u : NonTop4,
          (dT0Collapse5 (lowerInitSub 1 (tripleCollapse u)) = dT0Collapse5 (lowerInitSub 1 u) ∧
           lowerInitSub 1 (tripleCollapse u) ≠ w34 ∧ lowerInitSub 1 u ≠ w34 ∧
           lowerInitSub 1 (tripleCollapse u) ≠ edgeY5 0 1 (by decide) ∧
           lowerInitSub 1 u ≠ edgeY5 0 1 (by decide)) ∨
          tripleCollapse u = u := by decide
      rcases hcase u with ⟨hd, hnw1, hnw2, hne1, hne2⟩ | heq
      · simp only [comp_apply]
        rw [hdO_at a _ hne1, hdO_at a _ hne2, update_of_ne hnw1, update_of_ne hnw2,
          comp_apply, comp_apply, hd]
      · simp [comp_apply, heq]
    have hα1_ev : eval (dO a ∘ lowerInitSub 1) α₀ = eval a αU := by
      dsimp only [αU]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hα₀_sub hv)
      subst hv1
      have h1 : lowerInitSub 1 (w1Sub 1) = w1Init 2 := by decide
      have h2 : dT0Collapse5 (w1Init 2) = w1Init 1 := by decide
      simp only [comp_apply, h1, hdO_at a (w1Init 2) (by decide),
        update_of_ne (by decide : w1Init 2 ≠ w34), h2]
    have hβ1_ev : eval (dO a ∘ lowerInitSub 1) β₀ = eval a βU := by
      dsimp only [βU]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hβ₀_sub hv)
      subst hv1
      have h1 : lowerInitSub 1 (w1Sub 1) = w1Init 2 := by decide
      have h2 : dT0Collapse5 (w1Init 2) = w1Init 1 := by decide
      simp only [comp_apply, h1, hdO_at a (w1Init 2) (by decide),
        update_of_ne (by decide : w1Init 2 ≠ w34), h2]
    have hy0_1 : (dO a ∘ lowerInitSub 1) (w3Sub 0) = -eval a βU / eval a αU := by
      have h1 : lowerInitSub 1 (w3Sub 0) = edgeY5 0 1 (by decide) := by decide
      simp [comp_apply, h1, dO]
    have hy_val1 : (dO a ∘ lowerInitSub 1) (w3Sub 1) = a (edgeY5 1 2 (by decide)) := by
      have h1 : lowerInitSub 1 (w3Sub 1) = edgeY5 1 2 (by decide) := by decide
      have h2 : dT0Collapse5 (edgeY5 1 2 (by decide)) = edgeY5 1 2 (by decide) := by decide
      rw [comp_apply, h1, hdO_at a _ (by decide), update_of_ne (by decide), comp_apply, h2]
    have hy_val2 : (dO a ∘ lowerInitSub 1) (w3Sub 2) = a (edgeY5 1 3 (by decide)) := by
      have h1 : lowerInitSub 1 (w3Sub 2) = edgeY5 1 3 (by decide) := by decide
      have h2 : dT0Collapse5 (edgeY5 1 3 (by decide)) = edgeY5 1 3 (by decide) := by decide
      rw [comp_apply, h1, hdO_at a _ (by decide), update_of_ne (by decide), comp_apply, h2]
    have hy_val3 : (dO a ∘ lowerInitSub 1) (w3Sub 3) = a (edgeY5 1 4 (by decide)) := by
      have h1 : lowerInitSub 1 (w3Sub 3) = edgeY5 1 4 (by decide) := by decide
      have h2 : dT0Collapse5 (edgeY5 1 4 (by decide)) = edgeY5 1 4 (by decide) := by decide
      rw [comp_apply, h1, hdO_at a _ (by decide), update_of_ne (by decide), comp_apply, h2]
    have hC1_ev : eval (dO a ∘ lowerInitSub 1) C_R =
        eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 1) C_R) := by
      rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hv0 : v ≠ w3Sub 0 := fun e ↦ hC_no0 (e ▸ hv)
      have hne1 : lowerInitSub 1 v ≠ edgeY5 0 1 (by decide) :=
        (by decide : ∀ v : NonTop4, v ≠ w3Sub 0 → lowerInitSub 1 v ≠ edgeY5 0 1 (by decide)) v hv0
      rw [comp_apply, hdO_at a _ hne1]
      by_cases hvw : lowerInitSub 1 v = w34
      · rw [comp_apply, comp_apply, hvw, show dT0Collapse5 w34 = w34 by decide]; simp [a']
      · have hnw : dT0Collapse5 (lowerInitSub 1 v) ≠ w34 :=
          (by decide : ∀ v : NonTop4, lowerInitSub 1 v ≠ w34 →
            dT0Collapse5 (lowerInitSub 1 v) ≠ w34) v hvw
        simp only [comp_apply, a', update_of_ne hvw, update_of_ne hnw]
    have hRtr : (rename tripleCollapse R).degreeOf (w3Sub 0) ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse R (w3Sub 0) (by decide)
      have hfix : tripleCollapse (w3Sub 0) = w3Sub 0 := by decide
      rw [hfix] at h1; exact h1.trans hRdeg
    have hev := congrArg (MvPolynomial.eval (dO a ∘ lowerInitSub 1)) hCeq
    rw [eval_clearOneSlot id (w3Sub 0) α₀ β₀ hRtr _ (hα1_ev.symm ▸ hαa), Function.comp_id,
      hα1_ev, hβ1_ev, ← hy0_1, update_eq_self, eval_rename (p := R), htr1] at hev
    simp only [map_mul, map_add, eval_X, hα1_ev, hβ1_ev] at hev
    rw [hy_val1, hy_val2, hy_val3, hC1_ev] at hev
    exact hev
  -- On `dO a`, lowers `2, 3, 4` evaluate as `eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub k) R)`
  have hL234_eval (a : InitialData 4 K) (k : Fin 5) (hk : k = 2 ∨ k = 3 ∨ k = 4)
      (R : MvPolynomial NonTop4 K) :
      eval (dO a ∘ lowerInitSub k) R = eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub k) R) := by
    rw [eval_rename]
    refine eval_eq_of_eq_on_vars fun v _ ↦ ?_
    have hne1 : lowerInitSub k v ≠ edgeY5 0 1 (by decide) :=
      (by decide : ∀ k : Fin 5, k = 2 ∨ k = 3 ∨ k = 4 → ∀ v : NonTop4,
        lowerInitSub k v ≠ edgeY5 0 1 (by decide)) k hk v
    rw [comp_apply, hdO_at a _ hne1]
    by_cases hvw : lowerInitSub k v = w34
    · rw [comp_apply, comp_apply, hvw, show dT0Collapse5 w34 = w34 by decide]; simp [a']
    · have hnw : dT0Collapse5 (lowerInitSub k v) ≠ w34 :=
        (by decide : ∀ k : Fin 5, k = 2 ∨ k = 3 ∨ k = 4 → ∀ v : NonTop4,
          lowerInitSub k v ≠ w34 → dT0Collapse5 (lowerInitSub k v) ≠ w34) k hk v hvw
      simp only [comp_apply, a', update_of_ne hvw, update_of_ne hnw]
  -- Define upper-`1` profile on `dO a` with `y₀ := c₀`
  let num1 (c₀ : K) : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
    if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
      X (dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩)
    else if u = w3Sub 0 then C c₀
    else if u = w3Sub 1 then -B2
    else if u = w3Sub 2 then -B3
    else -B4
  let den1 : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
    if Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then 1
    else if u = w3Sub 0 then 1
    else if u = w3Sub 1 then A2
    else if u = w3Sub 2 then A3
    else A4
  let prof1 (a : InitialData 4 K) (c₀ : K) : NonTop4 → K :=
    fun u ↦ eval a (num1 c₀ u) / eval a (den1 u)
  have hprof1_lt (a : InitialData 4 K) (c₀ : K) (u : NonTop4)
      (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) :
      prof1 a c₀ u = a (dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩) := by
    dsimp only [prof1, num1, den1]
    simp only [hw, ↓reduceDIte, ↓reduceIte, eval_X, map_one, div_one]
  have hprof1_y0 (a : InitialData 4 K) (c₀ : K) : prof1 a c₀ (w3Sub 0) = c₀ := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, eval_C, map_one, div_one]
  have hprof1_y1 (a : InitialData 4 K) (c₀ : K) : prof1 a c₀ (w3Sub 1) = -eval a B2 / eval a A2 := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 1 ≠ w3Sub 0), map_neg]
  have hprof1_y2 (a : InitialData 4 K) (c₀ : K) : prof1 a c₀ (w3Sub 2) = -eval a B3 / eval a A3 := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 2 ≠ w3Sub 0),
      (by decide : w3Sub 2 ≠ w3Sub 1), map_neg]
  have hprof1_y3 (a : InitialData 4 K) (c₀ : K) : prof1 a c₀ (w3Sub 3) = -eval a B4 / eval a A4 := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 3 ≠ w3Sub 0),
      (by decide : w3Sub 3 ≠ w3Sub 1), (by decide : w3Sub 3 ≠ w3Sub 2), map_neg]
  have hden1_ne (a : InitialData 4 K) (h2 : eval a A2 ≠ 0) (h3 : eval a A3 ≠ 0)
      (h4 : eval a A4 ≠ 0) (u : NonTop4) : eval a (den1 u) ≠ 0 := by
    dsimp only [den1]; split_ifs <;> simp [h2, h3, h4]
  -- Helper: if `W_{y₀}(P)(prof1 (a' a) 0) = 0` on a nonempty open locus, contradict `wronskianSub_ne_zero`!
  have hfalse_of_U1_W0_zero (G : MvPolynomial (InitialVertex 4) K) (hG : G ≠ 0)
      (hzero : ∀ a : InitialData 4 K, eval a G ≠ 0 → eval a c1 ≠ 0 →
        eval (a' a) A2 ≠ 0 → eval (a' a) A3 ≠ 0 → eval (a' a) A4 ≠ 0 →
        eval (prof1 (a' a) 0) (wronskianSub P (w3Sub 0)) = 0) : False := by
    set W0 := wronskianSub P (w3Sub 0)
    have hW0_no_y0 : w3Sub 0 ∉ W0.vars := by
      have hW_deg : ∀ g : NonTop4 → K, ∀ t : K, eval (update g (w3Sub 0) t) W0 = eval g W0 := by
        intro g t; dsimp only [W0]
        rw [eval_wronskianSub_two_point hMA_P (w3Sub 0),
          eval_wronskianSub_two_point hMA_P (w3Sub 0)]
        simp only [update_idem]
      have hsub : W0 = evalZeroVar (w3Sub 0) W0 := sub_eq_zero.mp <|
        CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
          one_ne_zero fun g _ ↦ by
            rw [map_sub, eval_evalZeroVar, hW_deg g 0, sub_self]
      rw [hsub]; exact notMem_vars_evalZeroVar _ _
    have hW0_deg (u : NonTop4) : W0.degreeOf u ≤ 2 := by
      dsimp only [W0]; rw [wronskianSub]
      refine (degreeOf_sub_le u _ _).trans (max_le ?_ ?_)
      · exact (degreeOf_mul_le u _ _).trans
          (Nat.add_le_add ((degreeOf_pderiv_le' (w3Sub 0) u _).trans (hAdeg u)) (hBdeg u))
      · exact (degreeOf_mul_le u _ _).trans
          (Nat.add_le_add (hAdeg u) ((degreeOf_pderiv_le' (w3Sub 0) u _).trans (hBdeg u)))
    -- Cleared polynomial `clearSlot w34 c1 c0 (clearRatProf2 2 (num1 0) den1 W0) = 0`!
    have hcl_W0 : clearSlot w34 c1 c0 (clearRatProf2 2 (num1 0) den1 W0) = 0 := by
      set Gopen := G * c1 * clearSlot w34 c1 c0 A2 * clearSlot w34 c1 c0 A3 * clearSlot w34 c1 c0 A4
      have hGopen_ne : Gopen ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG hc1_ne)
          (hnot_O0_low 2 (by decide) _ (hAk_ne 2 (by decide))))
          (hnot_O0_low 3 (by decide) _ (hAk_ne 3 (by decide))))
          (hnot_O0_low 4 (by decide) _ (hAk_ne 4 (by decide)))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
      dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_mul, map_mul] at ha
      have hGa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1
      have hc1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).2
      have h2a : eval (a' a) A2 ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
        rw [eval_clearSlot w34 c1 c0 A2 a hc1a] at h1; exact right_ne_zero_of_mul h1
      have h3a : eval (a' a) A3 ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
        rw [eval_clearSlot w34 c1 c0 A3 a hc1a] at h1; exact right_ne_zero_of_mul h1
      have h4a : eval (a' a) A4 ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp ha).2
        rw [eval_clearSlot w34 c1 c0 A4 a hc1a] at h1; exact right_ne_zero_of_mul h1
      rw [eval_clearSlot w34 c1 c0 _ a hc1a,
        eval_clearRatProf2 2 (num1 0) den1 hW0_deg (a' a) (hden1_ne _ h2a h3a h4a),
        hzero a hGa hc1a h2a h3a h4a, mul_zero, mul_zero]
    -- At ANY `a` with `c1, A2, A3, A4 ≠ 0` on `a' a`, `eval (prof1 (a' a) 0) W0 = 0`!
    have hW0_at (a : InitialData 4 K) (hc1a : eval a c1 ≠ 0)
        (h2a : eval (a' a) A2 ≠ 0) (h3a : eval (a' a) A3 ≠ 0) (h4a : eval (a' a) A4 ≠ 0) :
        eval (prof1 (a' a) 0) W0 = 0 := by
      have hev := congrArg (MvPolynomial.eval a) hcl_W0
      rw [map_zero, eval_clearSlot w34 c1 c0 _ a hc1a,
        eval_clearRatProf2 2 (num1 0) den1 hW0_deg (a' a) (hden1_ne _ h2a h3a h4a)] at hev
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hc1a))).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 2 (hden1_ne _ h2a h3a h4a v))
    -- Sweep `y₃` (`e4 = edgeY5 1 4`), `y₂` (`e3 = edgeY5 1 3`), `y₁` (`e2 = edgeY5 1 2`)!
    -- Notice NONE of `e4, e3, e2` appear in `c0, c1, w34`, so `a' (update a e t) = update (a' a) e t`!
    have ha'_upd (a : InitialData 4 K) (e : InitialVertex 4)
        (he_O0 : e ∉ O0.vars) (he_w : e ≠ w34) (t : K) :
        a' (update a e t) = update (a' a) e t := by
      have hc0e : e ∉ c0.vars := fun h' ↦ he_O0 (vars_evalZeroVar_subset w34 O0 h')
      have hc1e : e ∉ c1.vars := fun h' ↦ he_O0 (vars_pderiv_subset w34 O0 h')
      dsimp only [a']
      rw [eval_update_of_notMem_vars hc0e, eval_update_of_notMem_vars hc1e, update_comm he_w]
    have hnot_e_O0 (e : InitialVertex 4) (he : e = edgeY5 1 2 (by decide) ∨
        e = edgeY5 1 3 (by decide) ∨ e = edgeY5 1 4 (by decide)) : e ∉ O0.vars := by
      intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
      exact (by decide : ∀ e : InitialVertex 4,
        (e = edgeY5 1 2 (by decide) ∨ e = edgeY5 1 3 (by decide) ∨ e = edgeY5 1 4 (by decide)) →
        ∀ i : Fin 6, lowerInitSub 0 (lagW2Sub i) ≠ e) e he i hi
    -- Generic 1-step sweep for `k ∈ {4, 3, 2}` at `e = edgeY5 1 k` (`w3Sub 1` of `L_k`)
    have hsw4 (c : InitialData 4 K) (hc1 : eval c c1 ≠ 0)
        (h2 : eval (a' c) A2 ≠ 0) (h3 : eval (a' c) A3 ≠ 0) (h4 : eval (a' c) A4 ≠ 0)
        (hW4 : eval (a' c) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0)
        (z₃ : K) : eval (update (prof1 (a' c) 0) (w3Sub 3) z₃) W0 = 0 := by
      set e4 : InitialVertex 4 := edgeY5 1 4 (by decide)
      set G4 := A2 * A3 * A4
      have hG4c : eval (a' c) G4 ≠ 0 := by
        dsimp only [G4]; rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h2 h3) h4
      set T : Set K := {t : K | eval (update (a' c) e4 t) G4 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line G4 (a' c) e4 hG4c).infinite_compl
      have huniq4 : ∀ u : NonTop4, (dT0Collapse5 ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 1 := by decide
      have he4_eq : (dT0Collapse5 ∘ lowerInitSub 4) (w3Sub 1) = e4 := (huniq4 _).mpr rfl
      have hA4_deg : A4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 1)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
      have hB4_deg : B4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 1)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
      have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
          rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1)) := by
        have hu : ∀ u, (dT0Collapse5 ∘ lowerInitSub 4) u = (dT0Collapse5 ∘ lowerInitSub 4) (w3Sub 1) ↔
            u = w3Sub 1 := fun u ↦ by rw [he4_eq]; exact huniq4 u
        rw [← he4_eq, pderiv_rename_unique2 hu, pderiv_rename_unique2 hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have ht_all (t : K) (ht : t ∈ T) :
          eval (update (a' c) e4 t) A2 ≠ 0 ∧ eval (update (a' c) e4 t) A3 ≠ 0 ∧
          eval (update (a' c) e4 t) A4 ≠ 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at ht; rw [map_mul, map_mul] at ht
        exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
      have hinj : Set.InjOn (fun t : K ↦ -eval (update (a' c) e4 t) B4 / eval (update (a' c) e4 t) A4) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj2 hA4_deg hB4_deg (a' c) (hW4_eq.symm ▸ hW4)
          (ht_all t₁ ht₁).2.2 (ht_all t₂ ht₂).2.2 heq
      have hQ0 : uniSlice (w3Sub 3) (prof1 (a' c) 0) W0 = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY
        show (uniSlice (w3Sub 3) _ _).eval _ = 0
        rw [uniSlice_eval]
        have hta := ht_all t ht
        have ha'_t : a' (update c e4 t) = update (a' c) e4 t :=
          ha'_upd c e4 (hnot_e_O0 _ (Or.inr (Or.inr rfl))) (by decide) t
        have hc1_t : eval (update c e4 t) c1 ≠ 0 := by
          have hc1e : e4 ∉ c1.vars := fun h' ↦
            hnot_e_O0 e4 (Or.inr (Or.inr rfl)) (vars_pderiv_subset w34 O0 h')
          rwa [eval_update_of_notMem_vars hc1e]
        have hW := hW0_at (update c e4 t) hc1_t (ha'_t ▸ hta.1) (ha'_t ▸ hta.2.1) (ha'_t ▸ hta.2.2)
        rw [ha'_t] at hW; rw [← hW]
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no_y0 (e ▸ hu)
        by_cases hu3 : u = w3Sub 3
        · subst hu3; rw [update_self, hprof1_y3]
        · rw [update_of_ne hu3]
          by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
          · have hne : dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ e4 :=
              (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 4 (by decide)) u hw
            rw [hprof1_lt _ _ _ hw, hprof1_lt _ _ _ hw, update_of_ne hne]
          · have hcases : u = w3Sub 1 ∨ u = w3Sub 2 :=
              (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
                u ≠ w3Sub 0 → u ≠ w3Sub 3 → u = w3Sub 1 ∨ u = w3Sub 2) u hw hu0 hu3
            rcases hcases with rfl | rfl
            · have hnot (R : MvPolynomial NonTop4 K) : e4 ∉ (rename (dT0Collapse5 ∘ lowerInitSub 2) R).vars := by
                intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                exact (by decide : ∀ v : NonTop4, dT0Collapse5 (lowerInitSub 2 v) ≠ edgeY5 1 4 (by decide)) v hv
              rw [hprof1_y1, hprof1_y1, eval_update_of_notMem_vars (hnot _), eval_update_of_notMem_vars (hnot _)]
            · have hnot (R : MvPolynomial NonTop4 K) : e4 ∉ (rename (dT0Collapse5 ∘ lowerInitSub 3) R).vars := by
                intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                exact (by decide : ∀ v : NonTop4, dT0Collapse5 (lowerInitSub 3 v) ≠ edgeY5 1 4 (by decide)) v hv
              rw [hprof1_y2, hprof1_y2, eval_update_of_notMem_vars (hnot _), eval_update_of_notMem_vars (hnot _)]
      have := congrArg (Polynomial.eval z₃) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval] at this
    have hsw34 (c : InitialData 4 K) (hc1 : eval c c1 ≠ 0)
        (h2 : eval (a' c) A2 ≠ 0) (h3 : eval (a' c) A3 ≠ 0) (h4 : eval (a' c) A4 ≠ 0)
        (hW3 : eval (a' c) (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) ≠ 0)
        (hW4 : eval (a' c) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0)
        (z₂ z₃ : K) : eval (update (update (prof1 (a' c) 0) (w3Sub 2) z₂) (w3Sub 3) z₃) W0 = 0 := by
      set e3 : InitialVertex 4 := edgeY5 1 3 (by decide)
      set G3 := A2 * A3 * A4 * rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
      have hG3c : eval (a' c) G3 ≠ 0 := by
        dsimp only [G3]; rw [map_mul, map_mul, map_mul]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h4) hW4
      set T : Set K := {t : K | eval (update (a' c) e3 t) G3 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line G3 (a' c) e3 hG3c).infinite_compl
      have huniq3 : ∀ u : NonTop4, (dT0Collapse5 ∘ lowerInitSub 3) u = e3 ↔ u = w3Sub 1 := by decide
      have he3_eq : (dT0Collapse5 ∘ lowerInitSub 3) (w3Sub 1) = e3 := (huniq3 _).mpr rfl
      have hA3_deg : A3.degreeOf e3 ≤ 1 := by
        rw [← he3_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 1)
          (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hAdeg _)
      have hB3_deg : B3.degreeOf e3 ≤ 1 := by
        rw [← he3_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 1)
          (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hBdeg _)
      have hW3_eq : pderiv e3 A3 * B3 - A3 * pderiv e3 B3 =
          rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1)) := by
        have hu : ∀ u, (dT0Collapse5 ∘ lowerInitSub 3) u = (dT0Collapse5 ∘ lowerInitSub 3) (w3Sub 1) ↔
            u = w3Sub 1 := fun u ↦ by rw [he3_eq]; exact huniq3 u
        rw [← he3_eq, pderiv_rename_unique2 hu, pderiv_rename_unique2 hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have ht_all (t : K) (ht : t ∈ T) :
          eval (update (a' c) e3 t) A2 ≠ 0 ∧ eval (update (a' c) e3 t) A3 ≠ 0 ∧
          eval (update (a' c) e3 t) A4 ≠ 0 ∧
          eval (update (a' c) e3 t) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at ht
        rw [map_mul, map_mul, map_mul] at ht
        exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
      have hinj : Set.InjOn (fun t : K ↦ -eval (update (a' c) e3 t) B3 / eval (update (a' c) e3 t) A3) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj2 hA3_deg hB3_deg (a' c) (hW3_eq.symm ▸ hW3)
          (ht_all t₁ ht₁).2.1 (ht_all t₂ ht₂).2.1 heq
      have hQ0 : uniSlice (w3Sub 2) (update (prof1 (a' c) 0) (w3Sub 3) z₃) W0 = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY
        show (uniSlice (w3Sub 2) _ _).eval _ = 0
        rw [uniSlice_eval]
        have hta := ht_all t ht
        have ha'_t : a' (update c e3 t) = update (a' c) e3 t :=
          ha'_upd c e3 (hnot_e_O0 _ (Or.inr (Or.inl rfl))) (by decide) t
        have hc1_t : eval (update c e3 t) c1 ≠ 0 := by
          have hc1e : e3 ∉ c1.vars := fun h' ↦
            hnot_e_O0 e3 (Or.inr (Or.inl rfl)) (vars_pderiv_subset w34 O0 h')
          rwa [eval_update_of_notMem_vars hc1e]
        have hW := hsw4 (update c e3 t) hc1_t (ha'_t ▸ hta.1) (ha'_t ▸ hta.2.1)
          (ha'_t ▸ hta.2.2.1) (ha'_t ▸ hta.2.2.2) z₃
        rw [ha'_t] at hW; rw [← hW]
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no_y0 (e ▸ hu)
        by_cases hu3 : u = w3Sub 3
        · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), update_self, update_self]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2; rw [update_self, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), hprof1_y2]
          · simp only [update_of_ne hu2, update_of_ne hu3]
            by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
            · have hne : dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ e3 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                  dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 3 (by decide)) u hw
              rw [hprof1_lt _ _ _ hw, hprof1_lt _ _ _ hw, update_of_ne hne]
            · have hu1 : u = w3Sub 1 :=
                (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
                  u ≠ w3Sub 0 → u ≠ w3Sub 2 → u ≠ w3Sub 3 → u = w3Sub 1) u hw hu0 hu2 hu3
              subst hu1
              have hnot (R : MvPolynomial NonTop4 K) : e3 ∉ (rename (dT0Collapse5 ∘ lowerInitSub 2) R).vars := by
                intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                exact (by decide : ∀ v : NonTop4, dT0Collapse5 (lowerInitSub 2 v) ≠ edgeY5 1 3 (by decide)) v hv
              rw [hprof1_y1, hprof1_y1, eval_update_of_notMem_vars (hnot _), eval_update_of_notMem_vars (hnot _)]
      have := congrArg (Polynomial.eval z₂) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
    -- Final sweep `y₁` via `e2 = edgeY5 1 2` → `rename inclDT0U1 W0 = 0`!
    have hren1 : rename inclDT0U1 W0 = 0 := by
      set G234 := c1 * clearSlot w34 c1 c0 A2 * clearSlot w34 c1 c0 A3 * clearSlot w34 c1 c0 A4 *
        clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1))) *
        clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) *
        clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1)))
      have hG234_ne : G234 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1_ne
          (hnot_O0_low 2 (by decide) _ (hAk_ne 2 (by decide))))
          (hnot_O0_low 3 (by decide) _ (hAk_ne 3 (by decide))))
          (hnot_O0_low 4 (by decide) _ (hAk_ne 4 (by decide))))
          (hnot_O0_low 2 (by decide) _ (hWk_y1 2 (by decide))))
          (hnot_O0_low 3 (by decide) _ (hWk_y1 3 (by decide))))
          (hnot_O0_low 4 (by decide) _ (hWk_y1 4 (by decide)))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG234_ne fun a ha ↦ ?_
      dsimp only [G234] at ha
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
      have hc1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).1
      have h2a : eval (a' a) A2 ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).2
        rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
      have h3a : eval (a' a) A3 ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
        rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
      have h4a : eval (a' a) A4 ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp ha).1).1).1).2
        rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
      have hW2a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1))) ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
        rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
      have hW3a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
        rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
      have hW4a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp ha).2
        rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
      set e2 : InitialVertex 4 := edgeY5 1 2 (by decide)
      set G2 := A2 * A3 * A4 *
        rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1)) *
        rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
      have hG2a : eval (a' a) G2 ≠ 0 := by
        dsimp only [G2]; rw [map_mul, map_mul, map_mul, map_mul]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2a h3a) h4a) hW3a) hW4a
      set T : Set K := {t : K | eval (update (a' a) e2 t) G2 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line G2 (a' a) e2 hG2a).infinite_compl
      have huniq2 : ∀ u : NonTop4, (dT0Collapse5 ∘ lowerInitSub 2) u = e2 ↔ u = w3Sub 1 := by decide
      have he2_eq : (dT0Collapse5 ∘ lowerInitSub 2) (w3Sub 1) = e2 := (huniq2 _).mpr rfl
      have hA2_deg : A2.degreeOf e2 ≤ 1 := by
        rw [← he2_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 1)
          (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hAdeg _)
      have hB2_deg : B2.degreeOf e2 ≤ 1 := by
        rw [← he2_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 1)
          (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hBdeg _)
      have hW2_eq : pderiv e2 A2 * B2 - A2 * pderiv e2 B2 =
          rename (dT0Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1)) := by
        have hu : ∀ u, (dT0Collapse5 ∘ lowerInitSub 2) u = (dT0Collapse5 ∘ lowerInitSub 2) (w3Sub 1) ↔
            u = w3Sub 1 := fun u ↦ by rw [he2_eq]; exact huniq2 u
        rw [← he2_eq, pderiv_rename_unique2 hu, pderiv_rename_unique2 hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have ht_all (t : K) (ht : t ∈ T) :
          eval (update (a' a) e2 t) A2 ≠ 0 ∧ eval (update (a' a) e2 t) A3 ≠ 0 ∧
          eval (update (a' a) e2 t) A4 ≠ 0 ∧
          eval (update (a' a) e2 t) (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) ≠ 0 ∧
          eval (update (a' a) e2 t) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G2] at ht
        rw [map_mul, map_mul, map_mul, map_mul] at ht
        exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
      have hinj : Set.InjOn (fun t : K ↦ -eval (update (a' a) e2 t) B2 / eval (update (a' a) e2 t) A2) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj2 hA2_deg hB2_deg (a' a) (hW2_eq.symm ▸ hW2a)
          (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
      set y₂ := a (inclDT0U1 (w3Sub 2))
      set y₃ := a (inclDT0U1 (w3Sub 3))
      have hQ0 : uniSlice (w3Sub 1) (update (update (prof1 (a' a) 0) (w3Sub 2) y₂) (w3Sub 3) y₃) W0 = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY
        show (uniSlice (w3Sub 1) _ _).eval _ = 0
        rw [uniSlice_eval]
        have hta := ht_all t ht
        have ha'_t : a' (update a e2 t) = update (a' a) e2 t :=
          ha'_upd a e2 (hnot_e_O0 _ (Or.inl rfl)) (by decide) t
        have hc1_t : eval (update a e2 t) c1 ≠ 0 := by
          have hc1e : e2 ∉ c1.vars := fun h' ↦
            hnot_e_O0 e2 (Or.inl rfl) (vars_pderiv_subset w34 O0 h')
          rwa [eval_update_of_notMem_vars hc1e]
        have hW := hsw34 (update a e2 t) hc1_t (ha'_t ▸ hta.1) (ha'_t ▸ hta.2.1)
          (ha'_t ▸ hta.2.2.1) (ha'_t ▸ hta.2.2.2.1) (ha'_t ▸ hta.2.2.2.2) y₂ y₃
        rw [ha'_t] at hW; rw [← hW]
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no_y0 (e ▸ hu)
        by_cases hu3 : u = w3Sub 3
        · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1), update_self, update_self]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2; rw [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
              update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), update_self,
              update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), update_self]
          · by_cases hu1 : u = w3Sub 1
            · subst hu1; rw [update_self, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
                update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), hprof1_y1]
            · simp only [update_of_ne hu1, update_of_ne hu3, update_of_ne hu2]
              have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
                (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 →
                  u ≠ w3Sub 3 → Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
              have hne : dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ e2 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                  dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 2 (by decide)) u hw
              rw [hprof1_lt _ _ _ hw, hprof1_lt _ _ _ hw, update_of_ne hne]
      have hev0 := congrArg (Polynomial.eval (a (inclDT0U1 (w3Sub 1)))) hQ0
      rw [Polynomial.eval_zero, uniSlice_eval] at hev0
      rw [eval_rename, ← hev0]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no_y0 (e ▸ hu)
      by_cases hu1 : u = w3Sub 1
      · subst hu1; simp
      · by_cases hu3 : u = w3Sub 3
        · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1), y₃]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2; simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
              update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), y₂]
          · simp only [update_of_ne hu1, update_of_ne hu3, update_of_ne hu2]
            have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
              (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 →
                u ≠ w3Sub 3 → Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
            have hnw : dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ w34 :=
              (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                dT0Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ w2Init 3 4 (by decide)) u hw
            rw [comp_apply, inclDT0U1_eq_of_lt u hw, hprof1_lt _ _ _ hw]; dsimp only [a']; rw [update_of_ne hnw]
    exact wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P (w3Sub 0)
      ((map_eq_zero_iff _ (rename_injective _ inclDT0U1_injective)).mp hren1)
  -- Helper: sweep `y₁, y₂, y₃` on `U₀` (`a₁₃₄, a₁₂₄, a₁₂₃`, `tripleAlive_y0`) for any `F` with
  -- `deg ≤ 1` vanishing at `(U₀ direct, y₀ := Z₁(a), y₁ := Z₂, y₂ := Z₃, y₃ := Z₄)`!
  -- Here `num0_y0 / den0_y0` is independent of `a₁₃₄, a₁₂₄, a₁₂₃, w34`!
  -- We split into `CA = 0` (`C1A = 0, C1B ≠ 0`, infinite `Z₁`) vs `CA ≠ 0` (`MA ≠ 0`, `Z₁ = -mB/mA`).
  by_cases hCA0 : CA = 0
  · -- **Subcase `CA = 0` (`C1A = 0`, `C1B ≠ 0`):** `A(L₁) = 0, B(L₁) ≠ 0`, so `U₀` gets `pderiv y₀ (A, B)`!
    have hC1B_ne : C1B ≠ 0 := hC1_ne.resolve_left (by simp [C1A, hCA0])
    have hCB_ne : CB ≠ 0 := fun h0 ↦ hC1B_ne (by simp [C1B, h0])
    let num0 : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
      if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
        X (dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩)
      else if u = w3Sub 0 then 0
      else if u = w3Sub 1 then -B2
      else if u = w3Sub 2 then -B3
      else -B4
    let den0 : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
      if Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then 1
      else if u = w3Sub 0 then 1
      else if u = w3Sub 1 then A2
      else if u = w3Sub 2 then A3
      else A4
    let prof0 (a : InitialData 4 K) : NonTop4 → K := fun u ↦ eval a (num0 u) / eval a (den0 u)
    have hprof0_lt (a : InitialData 4 K) (u : NonTop4)
        (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
        prof0 a u = a (dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩) := by
      dsimp only [prof0, num0, den0]
      simp only [hw, ↓reduceDIte, ↓reduceIte, eval_X, map_one, div_one]
    have hprof0_y1 (a : InitialData 4 K) : prof0 a (w3Sub 1) = -eval a B2 / eval a A2 := by
      have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) < 4 := by decide
      dsimp only [prof0, num0, den0]
      simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 1 ≠ w3Sub 0), map_neg]
    have hprof0_y2 (a : InitialData 4 K) : prof0 a (w3Sub 2) = -eval a B3 / eval a A3 := by
      have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) < 4 := by decide
      dsimp only [prof0, num0, den0]
      simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 2 ≠ w3Sub 0),
        (by decide : w3Sub 2 ≠ w3Sub 1), map_neg]
    have hprof0_y3 (a : InitialData 4 K) : prof0 a (w3Sub 3) = -eval a B4 / eval a A4 := by
      have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) < 4 := by decide
      dsimp only [prof0, num0, den0]
      simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 3 ≠ w3Sub 0),
        (by decide : w3Sub 3 ≠ w3Sub 1), (by decide : w3Sub 3 ≠ w3Sub 2), map_neg]
    have hden0_ne (a : InitialData 4 K) (h2 : eval a A2 ≠ 0) (h3 : eval a A3 ≠ 0)
        (h4 : eval a A4 ≠ 0) (u : NonTop4) : eval a (den0 u) ≠ 0 := by
      dsimp only [den0]; split_ifs <;> simp [h2, h3, h4]
    set U0pA := clearSlot w34 c1 c0 (clearRatProf2 1 num0 den0 (pderiv (w3Sub 0) (topASub P)))
    set U0pB := clearSlot w34 c1 c0 (clearRatProf2 1 num0 den0 (pderiv (w3Sub 0) (topBSub P)))
    by_cases hU0p : U0pA ≠ 0 ∨ U0pB ≠ 0
    · -- `U₀` derivative nondegenerate → `W_{y₀}(U₁) = 0` → contradict via `hfalse_of_U1_W0_zero`!
      set Q123 : MvPolynomial (InitialVertex 4) K :=
        (αU * X (edgeY5 1 2 (by decide)) + βU) *
        (αU * X (edgeY5 1 3 (by decide)) + βU) *
        (αU * X (edgeY5 1 4 (by decide)) + βU)
      have hQ_fac_ne (e : InitialVertex 4) (he : e ≠ w1Init 1) : αU * X e + βU ≠ 0 := by
        intro h0
        have hpd := congrArg (pderiv e) h0
        rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars (fun h' ↦ he (Finset.mem_singleton.mp (hαU_sub h'))),
          pderiv_eq_zero_of_notMem_vars (fun h' ↦ he (Finset.mem_singleton.mp (hβU_sub h')))] at hpd
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
        exact hαU_ne hpd
      have hQ123_ne : Q123 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hQ_fac_ne _ (by decide)) (hQ_fac_ne _ (by decide)))
          (hQ_fac_ne _ (by decide))
      have hcl_C1B : clearSlot w34 c1 c0 C1B ≠ 0 := hnot_O0_low 1 (by decide) CB hC1B_ne
      -- Pick the nonzero of `U0pA, U0pB`
      obtain ⟨G0, hG0_ne, hG0_pt⟩ : ∃ G0 : MvPolynomial (InitialVertex 4) K, G0 ≠ 0 ∧
          ∀ a : InitialData 4 K, eval a G0 ≠ 0 → eval a c1 ≠ 0 →
            eval (a' a) A2 ≠ 0 → eval (a' a) A3 ≠ 0 → eval (a' a) A4 ≠ 0 →
            eval (prof0 (a' a)) (pderiv (w3Sub 0) (topASub P)) ≠ 0 ∨
            eval (prof0 (a' a)) (pderiv (w3Sub 0) (topBSub P)) ≠ 0 := by
        rcases hU0p with hA | hB
        · refine ⟨U0pA, hA, fun a ha hc1a h2a h3a h4a ↦ Or.inl ?_⟩
          rw [eval_clearSlot w34 c1 c0 _ a hc1a,
            eval_clearRatProf2 1 num0 den0
              (fun v ↦ (degreeOf_pderiv_le' (w3Sub 0) v _).trans (hAdeg v)) (a' a)
              (hden0_ne _ h2a h3a h4a)] at ha
          exact right_ne_zero_of_mul (right_ne_zero_of_mul ha)
        · refine ⟨U0pB, hB, fun a ha hc1a h2a h3a h4a ↦ Or.inr ?_⟩
          rw [eval_clearSlot w34 c1 c0 _ a hc1a,
            eval_clearRatProf2 1 num0 den0
              (fun v ↦ (degreeOf_pderiv_le' (w3Sub 0) v _).trans (hBdeg v)) (a' a)
              (hden0_ne _ h2a h3a h4a)] at ha
          exact right_ne_zero_of_mul (right_ne_zero_of_mul ha)
      refine hfalse_of_U1_W0_zero (G0 * αU * Q123 * clearSlot w34 c1 c0 C1B)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hG0_ne hαU_ne) hQ123_ne) hcl_C1B)
        fun a ha hc1a h2a h3a h4a ↦ ?_
      rw [map_mul, map_mul, map_mul] at ha
      have hG0a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1
      have hαa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
      have hQ123a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have hC1Ba : eval (a' a) C1B ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp ha).2
        rw [eval_clearSlot w34 c1 c0 C1B a hc1a] at h1; exact right_ne_zero_of_mul h1
      have hL0 := hL0_deg a hc1a hαa
      have hA1_0 : eval (dO a) (lowerA4 (polyFn P) 1) = 0 := by
        have h1 := hL1_eval a hαa (topASub P) CA (hAdeg _) (hC_no6 (w3Sub 0) (by decide)).1 hCA_eq
        rw [hCA0, map_zero, map_zero, mul_zero] at h1
        rw [lowerA4_eq_rename_topASub hMA_P, eval_rename]
        exact (mul_eq_zero.mp h1).resolve_left hαa
      have hB1_ne : eval (dO a) (lowerB4 (polyFn P) 1) ≠ 0 := by
        have h1 := hL1_eval a hαa (topBSub P) CB (hBdeg _) (hC_no6 (w3Sub 0) (by decide)).2 hCB_eq
        rw [lowerB4_eq_rename_topBSub hMA_P, eval_rename]
        intro h0; rw [h0, mul_zero] at h1
        dsimp only [Q123] at hQ123a; simp only [map_mul, map_add, eval_X] at hQ123a
        exact mul_ne_zero hQ123a hC1Ba h1.symm
      have hlow234 (j : Fin 5) (hj0 : j ≠ 0) (hj1 : j ≠ 1) : eval (dO a) (lowerA4 (polyFn P) j) ≠ 0 := by
        have h234 : j = 2 ∨ j = 3 ∨ j = 4 :=
          (by decide : ∀ j : Fin 5, j ≠ 0 → j ≠ 1 → j = 2 ∨ j = 3 ∨ j = 4) j hj0 hj1
        rw [lowerA4_eq_rename_topASub hMA_P, eval_rename, hL234_eval a j h234]
        rcases h234 with rfl | rfl | rfl
        · exact h2a
        · exact h3a
        · exact h4a
      -- Cross identity at `c₀ ∈ {0, 1}` using `indet_elim_pointwise` + `eval_upperA4_of_lowerA4_zero`
      have hcr (c : K) :
          eval (prof0 (a' a)) (pderiv (w3Sub 0) (topASub P)) *
            eval (update (prof1 (a' a) 0) (w3Sub 0) c) (topBSub P) =
          eval (prof0 (a' a)) (pderiv (w3Sub 0) (topBSub P)) *
            eval (update (prof1 (a' a) 0) (w3Sub 0) c) (topASub P) := by
        have hc := indet_elim_pointwise h (by decide : (0 : Fin 5) ≠ 1) c (dO a)
          (by rw [hL0.1, hL0.2, mul_zero, add_zero])
        rw [crossSubst4, map_sub, map_mul, map_mul,
          eval_upperB4Subst_of_lowerA4_ne_zero hMA_P (dO a) (by decide : (0 : Fin 5) ≠ 1) c hlow234,
          eval_upperA4Subst_of_lowerA4_ne_zero hMA_P (dO a) (by decide : (0 : Fin 5) ≠ 1) c hlow234] at hc
        -- Match `upperA4/B4 (dO a) 0` via `eval_clearedCollapseUpper_of_lowerA_zero` (with `φ = id`)!
        have hEA0 : eval (dO a) (upperA4 (polyFn P) 0) =
            (-eval (dO a) (lowerB4 (polyFn P) 1)) *
            (∏ k ∈ (Finset.univ.erase (0 : Fin 5)).erase 1, eval (dO a) (lowerA4 (polyFn P) k)) *
            eval (prof0 (a' a)) (pderiv (w3Sub 0) (topASub P)) := by
          have h1 := eval_clearedCollapseUpper_of_lowerA_zero id (r := 0) (j₀ := 1) (by decide)
            (topASub P) hAdeg (dO a) hA1_0 (fun k hk0 hk1 ↦ hlow234 k hk0 hk1)
          rw [clearedCollapseUpper_eq_rename_upperA4 h id 0, rename_id, AlgHom.id_apply] at h1
          have hup : upSlot 0 1 = w3Sub 0 := by decide
          rw [hup] at h1
          have hprof_eq : eval (collapseUpperProf P id (dO a) 0) (pderiv (w3Sub 0) (topASub P)) =
              eval (prof0 (a' a)) (pderiv (w3Sub 0) (topASub P)) := by
            refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
            have hu0 : u ≠ w3Sub 0 := fun e ↦
              notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (w3Sub 0)) (e ▸ hu)
            unfold collapseUpperProf
            by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
            · simp only [hw, ↓reduceDIte, id_eq]
              have hne1 : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide) :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                  (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide)) u hw
              have hnw : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ w34 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                  (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ w2Init 3 4 (by decide)) u hw
              have hnw' : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ w34 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                  dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ w2Init 3 4 (by decide)) u hw
              rw [hdO_at a _ hne1, update_of_ne hnw, comp_apply, hprof0_lt _ _ hw]; dsimp only [a']; rw [update_of_ne hnw']
            · simp only [hw, ↓reduceDIte]
              have hcases : u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
                (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                  u ≠ w3Sub 0 → u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3) u hw hu0
              rcases hcases with rfl | rfl | rfl
              · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2 := by decide
                rw [hm, hprof0_y1, Function.comp_id,
                  lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
                  eval_rename, eval_rename,
                  hL234_eval a 2 (Or.inl rfl), hL234_eval a 2 (Or.inl rfl)]
              · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 3 := by decide
                rw [hm, hprof0_y2, Function.comp_id,
                  lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
                  eval_rename, eval_rename,
                  hL234_eval a 3 (Or.inr (Or.inl rfl)), hL234_eval a 3 (Or.inr (Or.inl rfl))]
              · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) = 4 := by decide
                rw [hm, hprof0_y3, Function.comp_id,
                  lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
                  eval_rename, eval_rename,
                  hL234_eval a 4 (Or.inr (Or.inr rfl)), hL234_eval a 4 (Or.inr (Or.inr rfl))]
          rwa [Function.comp_id, hprof_eq] at h1
        have hEB0 : eval (dO a) (upperB4 (polyFn P) 0) =
            (-eval (dO a) (lowerB4 (polyFn P) 1)) *
            (∏ k ∈ (Finset.univ.erase (0 : Fin 5)).erase 1, eval (dO a) (lowerA4 (polyFn P) k)) *
            eval (prof0 (a' a)) (pderiv (w3Sub 0) (topBSub P)) := by
          have h1 := eval_clearedCollapseUpper_of_lowerA_zero id (r := 0) (j₀ := 1) (by decide)
            (topBSub P) hBdeg (dO a) hA1_0 (fun k hk0 hk1 ↦ hlow234 k hk0 hk1)
          rw [clearedCollapseUpper_eq_rename_upperB4 h id 0, rename_id, AlgHom.id_apply] at h1
          have hup : upSlot 0 1 = w3Sub 0 := by decide
          rw [hup] at h1
          have hprof_eq : eval (collapseUpperProf P id (dO a) 0) (pderiv (w3Sub 0) (topBSub P)) =
              eval (prof0 (a' a)) (pderiv (w3Sub 0) (topBSub P)) := by
            refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
            have hu0 : u ≠ w3Sub 0 := fun e ↦
              notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (w3Sub 0)) (e ▸ hu)
            unfold collapseUpperProf
            by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
            · simp only [hw, ↓reduceDIte, id_eq]
              have hne1 : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide) :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                  (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide)) u hw
              have hnw : (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ w34 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                  (⟨Fin.insertNth 0 true u.1, hw⟩ : InitialVertex 4) ≠ w2Init 3 4 (by decide)) u hw
              have hnw' : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ w34 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                  dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ w2Init 3 4 (by decide)) u hw
              rw [hdO_at a _ hne1, update_of_ne hnw, comp_apply, hprof0_lt _ _ hw]; dsimp only [a']; rw [update_of_ne hnw']
            · simp only [hw, ↓reduceDIte]
              have hcases : u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
                (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                  u ≠ w3Sub 0 → u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3) u hw hu0
              rcases hcases with rfl | rfl | rfl
              · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2 := by decide
                rw [hm, hprof0_y1, Function.comp_id,
                  lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
                  eval_rename, eval_rename,
                  hL234_eval a 2 (Or.inl rfl), hL234_eval a 2 (Or.inl rfl)]
              · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 3 := by decide
                rw [hm, hprof0_y2, Function.comp_id,
                  lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
                  eval_rename, eval_rename,
                  hL234_eval a 3 (Or.inr (Or.inl rfl)), hL234_eval a 3 (Or.inr (Or.inl rfl))]
              · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) = 4 := by decide
                rw [hm, hprof0_y3, Function.comp_id,
                  lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
                  eval_rename, eval_rename,
                  hL234_eval a 4 (Or.inr (Or.inr rfl)), hL234_eval a 4 (Or.inr (Or.inr rfl))]
          rwa [Function.comp_id, hprof_eq] at h1
        have hf1 : (fun v : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then dO a ⟨_, hw⟩
            else if missCoord (Fin.insertNth 1 true v.1) = 0 then c
            else -eval (dO a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1))) /
                  eval (dO a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1)))) =
            update (prof1 (a' a) 0) (w3Sub 0) c := by
          funext v
          by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4
          · simp only [hw, ↓reduceDIte]
            have hv0 : v ≠ w3Sub 0 :=
              (by decide : ∀ v : NonTop4, Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
                v ≠ w3Sub 0) v hw
            have hne1 : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide) :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide)) v hw
            have hnw : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w34 :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w2Init 3 4 (by decide)) v hw
            have hnw' : dT0Collapse5 ⟨Fin.insertNth 1 true v.1, hw⟩ ≠ w34 :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                dT0Collapse5 ⟨Fin.insertNth 1 true v.1, hw⟩ ≠ w2Init 3 4 (by decide)) v hw
            rw [hdO_at a _ hne1, update_of_ne hnw, comp_apply, update_of_ne hv0,
              hprof1_lt _ _ _ hw]; dsimp only [a']; rw [update_of_ne hnw']
          · simp only [hw, ↓reduceDIte]
            have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 :=
              (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
                v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) v hw
            rcases hcases with rfl | rfl | rfl | rfl
            · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
              simp [hm]
            · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2 := by decide
              rw [hm, if_neg (by decide), update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), hprof1_y1,
                lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename,
                eval_rename, hL234_eval a 2 (Or.inl rfl), hL234_eval a 2 (Or.inl rfl)]
            · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3 := by decide
              rw [hm, if_neg (by decide), update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), hprof1_y2,
                lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename,
                eval_rename, hL234_eval a 3 (Or.inr (Or.inl rfl)), hL234_eval a 3 (Or.inr (Or.inl rfl))]
            · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4 := by decide
              rw [hm, if_neg (by decide), update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0), hprof1_y3,
                lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename,
                eval_rename, hL234_eval a 4 (Or.inr (Or.inr rfl)), hL234_eval a 4 (Or.inr (Or.inr rfl))]
        rw [hEA0, hEB0, hf1] at hc
        have hpr_ne : (∏ k ∈ (Finset.univ.erase (0 : Fin 5)).erase 1, eval (dO a) (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hlow234 k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
        have hpr1_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0, eval (dO a) (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦
            hlow234 k (Finset.mem_erase.mp hk).1 (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hfac_ne := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hB1_ne) hpr_ne) hpr1_ne
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hc)).resolve_left hfac_ne)
      have hc0 := hcr 0; have hc1 := hcr 1
      rw [eval_wronskianSub_two_point hMA_P (w3Sub 0) (prof1 (a' a) 0)]
      rcases hG0_pt a hG0a hc1a h2a h3a h4a with hpA | hpB
      · refine (mul_eq_zero.mp (?_ : eval (prof0 (a' a)) (pderiv (w3Sub 0) (topASub P)) * _ = 0)).resolve_left hpA
        linear_combination eval (update (prof1 (a' a) 0) (w3Sub 0) 1) (topASub P) * hc0 -
          eval (update (prof1 (a' a) 0) (w3Sub 0) 0) (topASub P) * hc1
      · refine (mul_eq_zero.mp (?_ : eval (prof0 (a' a)) (pderiv (w3Sub 0) (topBSub P)) * _ = 0)).resolve_left hpB
        linear_combination eval (update (prof1 (a' a) 0) (w3Sub 0) 1) (topBSub P) * hc0 -
          eval (update (prof1 (a' a) 0) (w3Sub 0) 0) (topBSub P) * hc1
    · -- `U0pA = 0 ∧ U0pB = 0`: sweep `y₁, y₂, y₃` on `U₀` (`a₁₃₄, a₁₂₄, a₁₂₃`, `tripleAlive_y0`)
      -- → `pderiv y₀ (topASub P) = 0 ∧ pderiv y₀ (topBSub P) = 0` → contradicts `wronskianSub_ne_zero`!
      have hU0pA : U0pA = 0 := not_not.mp (not_or.mp hU0p).1
      have hU0pB : U0pB = 0 := not_not.mp (not_or.mp hU0p).2
      have hpd_zero (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
          (hU : clearSlot w34 c1 c0 (clearRatProf2 1 num0 den0 (pderiv (w3Sub 0) R)) = 0) :
          pderiv (w3Sub 0) R = 0 := by
        set F := pderiv (w3Sub 0) R
        have hF_no0 : w3Sub 0 ∉ F.vars := notMem_vars_pderiv_of_degreeOf_le_one (hR (w3Sub 0))
        have hF_deg (v : NonTop4) : F.degreeOf v ≤ 1 := (degreeOf_pderiv_le' (w3Sub 0) v R).trans (hR v)
        have hF_at (a : InitialData 4 K) (hc1a : eval a c1 ≠ 0)
            (h2a : eval (a' a) A2 ≠ 0) (h3a : eval (a' a) A3 ≠ 0) (h4a : eval (a' a) A4 ≠ 0) :
            eval (prof0 (a' a)) F = 0 := by
          have hev := congrArg (MvPolynomial.eval a) hU
          rw [map_zero, eval_clearSlot w34 c1 c0 _ a hc1a,
            eval_clearRatProf2 1 num0 den0 hF_deg (a' a) (hden0_ne _ h2a h3a h4a)] at hev
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hc1a))).resolve_left
            (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden0_ne _ h2a h3a h4a v))
        -- Notice `e4 = edgeY5 0 4`, `e3 = edgeY5 0 3`, `e2 = edgeY5 0 2` are ALL disjoint from `O₀, w34`!
        have hnot_e0_O0 (e : InitialVertex 4) (he : e = edgeY5 0 2 (by decide) ∨
            e = edgeY5 0 3 (by decide) ∨ e = edgeY5 0 4 (by decide)) : e ∉ O0.vars := by
          intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
          exact (by decide : ∀ e : InitialVertex 4,
            (e = edgeY5 0 2 (by decide) ∨ e = edgeY5 0 3 (by decide) ∨ e = edgeY5 0 4 (by decide)) →
            ∀ i : Fin 6, lowerInitSub 0 (lagW2Sub i) ≠ e) e he i hi
        have ha'_u0 (a : InitialData 4 K) (e : InitialVertex 4)
            (he_O0 : e ∉ O0.vars) (he_w : e ≠ w34) (t : K) :
            a' (update a e t) = update (a' a) e t := by
          have hc0e : e ∉ c0.vars := fun h' ↦ he_O0 (vars_evalZeroVar_subset w34 O0 h')
          have hc1e : e ∉ c1.vars := fun h' ↦ he_O0 (vars_pderiv_subset w34 O0 h')
          dsimp only [a']
          rw [eval_update_of_notMem_vars hc0e, eval_update_of_notMem_vars hc1e, update_comm he_w]
        -- Sweep `y₃` (`e4 = edgeY5 0 4`), `y₂` (`e3 = edgeY5 0 3`), `y₁` (`e2 = edgeY5 0 2`)
        have hsw4 (c : InitialData 4 K) (hc1 : eval c c1 ≠ 0)
            (h2 : eval (a' c) A2 ≠ 0) (h3 : eval (a' c) A3 ≠ 0) (h4 : eval (a' c) A4 ≠ 0)
            (hW4 : eval (a' c) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0)
            (z₃ : K) : eval (update (prof0 (a' c)) (w3Sub 3) z₃) F = 0 := by
          set e4 : InitialVertex 4 := edgeY5 0 4 (by decide)
          set G4 := A2 * A3 * A4
          have hG4c : eval (a' c) G4 ≠ 0 := by
            dsimp only [G4]; rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h2 h3) h4
          set T : Set K := {t : K | eval (update (a' c) e4 t) G4 = 0}ᶜ
          have hTinf : T.Infinite := (finite_bad_line G4 (a' c) e4 hG4c).infinite_compl
          have huniq4 : ∀ u : NonTop4, (dT0Collapse5 ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 0 := by decide
          have he4_eq : (dT0Collapse5 ∘ lowerInitSub 4) (w3Sub 0) = e4 := (huniq4 _).mpr rfl
          have hA4_deg : A4.degreeOf e4 ≤ 1 := by
            rw [← he4_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
              (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
          have hB4_deg : B4.degreeOf e4 ≤ 1 := by
            rw [← he4_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
              (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
          have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
              rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) := by
            have hu : ∀ u, (dT0Collapse5 ∘ lowerInitSub 4) u = (dT0Collapse5 ∘ lowerInitSub 4) (w3Sub 0) ↔
                u = w3Sub 0 := fun u ↦ by rw [he4_eq]; exact huniq4 u
            rw [← he4_eq, pderiv_rename_unique2 hu, pderiv_rename_unique2 hu, wronskianSub,
              map_sub, map_mul, map_mul]
          have ht_all (t : K) (ht : t ∈ T) :
              eval (update (a' c) e4 t) A2 ≠ 0 ∧ eval (update (a' c) e4 t) A3 ≠ 0 ∧
              eval (update (a' c) e4 t) A4 ≠ 0 := by
            simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at ht; rw [map_mul, map_mul] at ht
            exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1,
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
          have hinj : Set.InjOn (fun t : K ↦ -eval (update (a' c) e4 t) B4 / eval (update (a' c) e4 t) A4) T :=
            fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj2 hA4_deg hB4_deg (a' c) (hW4_eq.symm ▸ hW4)
              (ht_all t₁ ht₁).2.2 (ht_all t₂ ht₂).2.2 heq
          have hQ0 : uniSlice (w3Sub 3) (prof0 (a' c)) F = 0 := by
            refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
            obtain ⟨t, ht, rfl⟩ := hY
            show (uniSlice (w3Sub 3) _ _).eval _ = 0
            rw [uniSlice_eval]
            have hta := ht_all t ht
            have ha'_t : a' (update c e4 t) = update (a' c) e4 t :=
              ha'_u0 c e4 (hnot_e0_O0 _ (Or.inr (Or.inr rfl))) (by decide) t
            have hc1_t : eval (update c e4 t) c1 ≠ 0 := by
              have hc1e : e4 ∉ c1.vars := fun h' ↦
                hnot_e0_O0 e4 (Or.inr (Or.inr rfl)) (vars_pderiv_subset w34 O0 h')
              rwa [eval_update_of_notMem_vars hc1e]
            have hF0 := hF_at (update c e4 t) hc1_t (ha'_t ▸ hta.1) (ha'_t ▸ hta.2.1) (ha'_t ▸ hta.2.2)
            rw [ha'_t] at hF0; rw [← hF0]
            refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
            have hu0 : u ≠ w3Sub 0 := fun e ↦ hF_no0 (e ▸ hu)
            by_cases hu3 : u = w3Sub 3
            · subst hu3; rw [update_self, hprof0_y3]
            · rw [update_of_ne hu3]
              by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
              · have hne : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e4 :=
                  (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                    dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 4 (by decide)) u hw
                rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
              · have hcases : u = w3Sub 1 ∨ u = w3Sub 2 :=
                  (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                    u ≠ w3Sub 0 → u ≠ w3Sub 3 → u = w3Sub 1 ∨ u = w3Sub 2) u hw hu0 hu3
                rcases hcases with rfl | rfl
                · have hnot (Q : MvPolynomial NonTop4 K) : e4 ∉ (rename (dT0Collapse5 ∘ lowerInitSub 2) Q).vars := by
                    intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                    exact (by decide : ∀ v : NonTop4, dT0Collapse5 (lowerInitSub 2 v) ≠ edgeY5 0 4 (by decide)) v hv
                  rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot _), eval_update_of_notMem_vars (hnot _)]
                · have hnot (Q : MvPolynomial NonTop4 K) : e4 ∉ (rename (dT0Collapse5 ∘ lowerInitSub 3) Q).vars := by
                    intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                    exact (by decide : ∀ v : NonTop4, dT0Collapse5 (lowerInitSub 3 v) ≠ edgeY5 0 4 (by decide)) v hv
                  rw [hprof0_y2, hprof0_y2, eval_update_of_notMem_vars (hnot _), eval_update_of_notMem_vars (hnot _)]
          have := congrArg (Polynomial.eval z₃) hQ0
          rwa [Polynomial.eval_zero, uniSlice_eval] at this
        have hsw34 (c : InitialData 4 K) (hc1 : eval c c1 ≠ 0)
            (h2 : eval (a' c) A2 ≠ 0) (h3 : eval (a' c) A3 ≠ 0) (h4 : eval (a' c) A4 ≠ 0)
            (hW3 : eval (a' c) (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) ≠ 0)
            (hW4 : eval (a' c) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0)
            (z₂ z₃ : K) : eval (update (update (prof0 (a' c)) (w3Sub 2) z₂) (w3Sub 3) z₃) F = 0 := by
          set e3 : InitialVertex 4 := edgeY5 0 3 (by decide)
          set G3 := A2 * A3 * A4 * rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
          have hG3c : eval (a' c) G3 ≠ 0 := by
            dsimp only [G3]; rw [map_mul, map_mul, map_mul]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h4) hW4
          set T : Set K := {t : K | eval (update (a' c) e3 t) G3 = 0}ᶜ
          have hTinf : T.Infinite := (finite_bad_line G3 (a' c) e3 hG3c).infinite_compl
          have huniq3 : ∀ u : NonTop4, (dT0Collapse5 ∘ lowerInitSub 3) u = e3 ↔ u = w3Sub 0 := by decide
          have he3_eq : (dT0Collapse5 ∘ lowerInitSub 3) (w3Sub 0) = e3 := (huniq3 _).mpr rfl
          have hA3_deg : A3.degreeOf e3 ≤ 1 := by
            rw [← he3_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
              (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hAdeg _)
          have hB3_deg : B3.degreeOf e3 ≤ 1 := by
            rw [← he3_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
              (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hBdeg _)
          have hW3_eq : pderiv e3 A3 * B3 - A3 * pderiv e3 B3 =
              rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) := by
            have hu : ∀ u, (dT0Collapse5 ∘ lowerInitSub 3) u = (dT0Collapse5 ∘ lowerInitSub 3) (w3Sub 0) ↔
                u = w3Sub 0 := fun u ↦ by rw [he3_eq]; exact huniq3 u
            rw [← he3_eq, pderiv_rename_unique2 hu, pderiv_rename_unique2 hu, wronskianSub,
              map_sub, map_mul, map_mul]
          have ht_all (t : K) (ht : t ∈ T) :
              eval (update (a' c) e3 t) A2 ≠ 0 ∧ eval (update (a' c) e3 t) A3 ≠ 0 ∧
              eval (update (a' c) e3 t) A4 ≠ 0 ∧
              eval (update (a' c) e3 t) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0 := by
            simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at ht
            rw [map_mul, map_mul, map_mul] at ht
            exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1,
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
          have hinj : Set.InjOn (fun t : K ↦ -eval (update (a' c) e3 t) B3 / eval (update (a' c) e3 t) A3) T :=
            fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj2 hA3_deg hB3_deg (a' c) (hW3_eq.symm ▸ hW3)
              (ht_all t₁ ht₁).2.1 (ht_all t₂ ht₂).2.1 heq
          have hQ0 : uniSlice (w3Sub 2) (update (prof0 (a' c)) (w3Sub 3) z₃) F = 0 := by
            refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
            obtain ⟨t, ht, rfl⟩ := hY
            show (uniSlice (w3Sub 2) _ _).eval _ = 0
            rw [uniSlice_eval]
            have hta := ht_all t ht
            have ha'_t : a' (update c e3 t) = update (a' c) e3 t :=
              ha'_u0 c e3 (hnot_e0_O0 _ (Or.inr (Or.inl rfl))) (by decide) t
            have hc1_t : eval (update c e3 t) c1 ≠ 0 := by
              have hc1e : e3 ∉ c1.vars := fun h' ↦
                hnot_e0_O0 e3 (Or.inr (Or.inl rfl)) (vars_pderiv_subset w34 O0 h')
              rwa [eval_update_of_notMem_vars hc1e]
            have hF0 := hsw4 (update c e3 t) hc1_t (ha'_t ▸ hta.1) (ha'_t ▸ hta.2.1)
              (ha'_t ▸ hta.2.2.1) (ha'_t ▸ hta.2.2.2) z₃
            rw [ha'_t] at hF0; rw [← hF0]
            refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
            have hu0 : u ≠ w3Sub 0 := fun e ↦ hF_no0 (e ▸ hu)
            by_cases hu3 : u = w3Sub 3
            · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), update_self, update_self]
            · by_cases hu2 : u = w3Sub 2
              · subst hu2; rw [update_self, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), hprof0_y2]
              · simp only [update_of_ne hu2, update_of_ne hu3]
                by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
                · have hne : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e3 :=
                    (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                      dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 3 (by decide)) u hw
                  rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
                · have hu1 : u = w3Sub 1 :=
                    (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                      u ≠ w3Sub 0 → u ≠ w3Sub 2 → u ≠ w3Sub 3 → u = w3Sub 1) u hw hu0 hu2 hu3
                  subst hu1
                  have hnot (Q : MvPolynomial NonTop4 K) : e3 ∉ (rename (dT0Collapse5 ∘ lowerInitSub 2) Q).vars := by
                    intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                    exact (by decide : ∀ v : NonTop4, dT0Collapse5 (lowerInitSub 2 v) ≠ edgeY5 0 3 (by decide)) v hv
                  rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot _), eval_update_of_notMem_vars (hnot _)]
          have := congrArg (Polynomial.eval z₂) hQ0
          rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
        have hren0 : rename inclDT0U0 F = 0 := by
          set G234 := c1 * clearSlot w34 c1 c0 A2 * clearSlot w34 c1 c0 A3 * clearSlot w34 c1 c0 A4 *
            clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0))) *
            clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) *
            clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)))
          have hG234_ne : G234 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc1_ne
              (hnot_O0_low 2 (by decide) _ (hAk_ne 2 (by decide))))
              (hnot_O0_low 3 (by decide) _ (hAk_ne 3 (by decide))))
              (hnot_O0_low 4 (by decide) _ (hAk_ne 4 (by decide))))
              (hnot_O0_low 2 (by decide) _ (hWk_y0 2 (by decide))))
              (hnot_O0_low 3 (by decide) _ (hWk_y0 3 (by decide))))
              (hnot_O0_low 4 (by decide) _ (hWk_y0 4 (by decide)))
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG234_ne fun a ha ↦ ?_
          dsimp only [G234] at ha
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
          have hc1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).1
          have h2a : eval (a' a) A2 ≠ 0 := by
            have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).2
            rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
          have h3a : eval (a' a) A3 ≠ 0 := by
            have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
            rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
          have h4a : eval (a' a) A4 ≠ 0 := by
            have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp ha).1).1).1).2
            rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
          have hW2a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0))) ≠ 0 := by
            have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
            rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
          have hW3a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) ≠ 0 := by
            have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
            rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
          have hW4a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0 := by
            have h1 := (mul_ne_zero_iff.mp ha).2
            rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
          set e2 : InitialVertex 4 := edgeY5 0 2 (by decide)
          set G2 := A2 * A3 * A4 *
            rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) *
            rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
          have hG2a : eval (a' a) G2 ≠ 0 := by
            dsimp only [G2]; rw [map_mul, map_mul, map_mul, map_mul]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2a h3a) h4a) hW3a) hW4a
          set T : Set K := {t : K | eval (update (a' a) e2 t) G2 = 0}ᶜ
          have hTinf : T.Infinite := (finite_bad_line G2 (a' a) e2 hG2a).infinite_compl
          have huniq2 : ∀ u : NonTop4, (dT0Collapse5 ∘ lowerInitSub 2) u = e2 ↔ u = w3Sub 0 := by decide
          have he2_eq : (dT0Collapse5 ∘ lowerInitSub 2) (w3Sub 0) = e2 := (huniq2 _).mpr rfl
          have hA2_deg : A2.degreeOf e2 ≤ 1 := by
            rw [← he2_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
              (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hAdeg _)
          have hB2_deg : B2.degreeOf e2 ≤ 1 := by
            rw [← he2_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
              (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hBdeg _)
          have hW2_eq : pderiv e2 A2 * B2 - A2 * pderiv e2 B2 =
              rename (dT0Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) := by
            have hu : ∀ u, (dT0Collapse5 ∘ lowerInitSub 2) u = (dT0Collapse5 ∘ lowerInitSub 2) (w3Sub 0) ↔
                u = w3Sub 0 := fun u ↦ by rw [he2_eq]; exact huniq2 u
            rw [← he2_eq, pderiv_rename_unique2 hu, pderiv_rename_unique2 hu, wronskianSub,
              map_sub, map_mul, map_mul]
          have ht_all (t : K) (ht : t ∈ T) :
              eval (update (a' a) e2 t) A2 ≠ 0 ∧ eval (update (a' a) e2 t) A3 ≠ 0 ∧
              eval (update (a' a) e2 t) A4 ≠ 0 ∧
              eval (update (a' a) e2 t) (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) ≠ 0 ∧
              eval (update (a' a) e2 t) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0 := by
            simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G2] at ht
            rw [map_mul, map_mul, map_mul, map_mul] at ht
            exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1,
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
          have hinj : Set.InjOn (fun t : K ↦ -eval (update (a' a) e2 t) B2 / eval (update (a' a) e2 t) A2) T :=
            fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj2 hA2_deg hB2_deg (a' a) (hW2_eq.symm ▸ hW2a)
              (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
          set y₂ := a (inclDT0U0 (w3Sub 2))
          set y₃ := a (inclDT0U0 (w3Sub 3))
          have hQ0 : uniSlice (w3Sub 1) (update (update (prof0 (a' a)) (w3Sub 2) y₂) (w3Sub 3) y₃) F = 0 := by
            refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
            obtain ⟨t, ht, rfl⟩ := hY
            show (uniSlice (w3Sub 1) _ _).eval _ = 0
            rw [uniSlice_eval]
            have hta := ht_all t ht
            have ha'_t : a' (update a e2 t) = update (a' a) e2 t :=
              ha'_u0 a e2 (hnot_e0_O0 _ (Or.inl rfl)) (by decide) t
            have hc1_t : eval (update a e2 t) c1 ≠ 0 := by
              have hc1e : e2 ∉ c1.vars := fun h' ↦
                hnot_e0_O0 e2 (Or.inl rfl) (vars_pderiv_subset w34 O0 h')
              rwa [eval_update_of_notMem_vars hc1e]
            have hF0 := hsw34 (update a e2 t) hc1_t (ha'_t ▸ hta.1) (ha'_t ▸ hta.2.1)
              (ha'_t ▸ hta.2.2.1) (ha'_t ▸ hta.2.2.2.1) (ha'_t ▸ hta.2.2.2.2) y₂ y₃
            rw [ha'_t] at hF0; rw [← hF0]
            refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
            have hu0 : u ≠ w3Sub 0 := fun e ↦ hF_no0 (e ▸ hu)
            by_cases hu3 : u = w3Sub 3
            · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1), update_self, update_self]
            · by_cases hu2 : u = w3Sub 2
              · subst hu2; rw [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
                  update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), update_self,
                  update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), update_self]
              · by_cases hu1 : u = w3Sub 1
                · subst hu1; rw [update_self, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
                    update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), hprof0_y1]
                · simp only [update_of_ne hu1, update_of_ne hu3, update_of_ne hu2]
                  have hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
                    (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 →
                      u ≠ w3Sub 3 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
                  have hne : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e2 :=
                    (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                      dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 2 (by decide)) u hw
                  rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
          have hev0 := congrArg (Polynomial.eval (a (inclDT0U0 (w3Sub 1)))) hQ0
          rw [Polynomial.eval_zero, uniSlice_eval] at hev0
          rw [eval_rename, ← hev0]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun e ↦ hF_no0 (e ▸ hu)
          by_cases hu1 : u = w3Sub 1
          · subst hu1; simp
          · by_cases hu3 : u = w3Sub 3
            · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1), y₃]
            · by_cases hu2 : u = w3Sub 2
              · subst hu2; simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
                  update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), y₂]
              · simp only [update_of_ne hu1, update_of_ne hu3, update_of_ne hu2]
                have hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
                  (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 →
                    u ≠ w3Sub 3 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
                have hnw : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ w34 :=
                  (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                    dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ w2Init 3 4 (by decide)) u hw
                rw [comp_apply, inclDT0U0_eq_of_lt u hw, hprof0_lt _ _ hw]; dsimp only [a']; rw [update_of_ne hnw]
        exact (map_eq_zero_iff _ (rename_injective _ inclDT0U0_injective)).mp hren0
      have hpA0 := hpd_zero (topASub P) hAdeg hU0pA
      have hpB0 := hpd_zero (topBSub P) hBdeg hU0pB
      apply wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P (w3Sub 0)
      rw [wronskianSub, hpA0, hpB0, zero_mul, mul_zero, sub_self]
  · -- **Subcase `CA ≠ 0` (hence `MA ≠ 0`):** `Z₁ = -mB/mA`, independent of `w34` and `y₁, y₂, y₃`!
    have hMA_ne : MA ≠ 0 := by
      intro h0; rw [h0, map_zero] at hMA_t0
      have hQne (σ : NonTop4) (hσ : σ ≠ w1Sub 1) : α₀ * X σ + β₀ ≠ 0 := by
        intro hq
        have hpd := congrArg (pderiv σ) hq
        rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ (Finset.mem_singleton.mp (hα₀_sub h'))),
          pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ (Finset.mem_singleton.mp (hβ₀_sub h')))] at hpd
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
        exact hα₀_ne hpd
      exact hCA0 ((mul_eq_zero.mp hMA_t0.symm).resolve_left
        (mul_ne_zero (hQne _ (by decide)) (hQne _ (by decide))))
    obtain ⟨_, g', mA, mB, _, hg'_ne, hmA_ne, _, _, hCA_fac, hCB_fac, hm_cop,
      hmA_sub, hmB_sub, _, _, _⟩ := h5var hMA_ne
    -- Lift `mA, mB` to `L₁` on `dT0Collapse5` (vars ⊆ `{a₀, U, a₀₂, a₀₃, a₀₄}`, disjoint from `O₀`!)
    set m1A := rename (dT0Collapse5 ∘ lowerInitSub 1) (rename tripleCollapse mA)
    set m1B := rename (dT0Collapse5 ∘ lowerInitSub 1) (rename tripleCollapse mB)
    have hm1_vars (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
        (rename (dT0Collapse5 ∘ lowerInitSub 1) (rename tripleCollapse F)).vars ⊆
          ({w1Init 0, w1Init 1, w2Init 0 2 (by decide), w2Init 0 3 (by decide),
            w2Init 0 4 (by decide)} : Finset (InitialVertex 4)) := by
      intro w hw; rw [rename_rename] at hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename _ F hw)
      exact (by decide : ∀ v ∈ fiveSurvivingVars,
        dT0Collapse5 (lowerInitSub 1 (tripleCollapse v)) ∈
          ({w1Init 0, w1Init 1, w2Init 0 2 (by decide), w2Init 0 3 (by decide),
            w2Init 0 4 (by decide)} : Finset (InitialVertex 4))) v (hF hv)
    have hm1A_ne : m1A ≠ 0 := by
      intro h0; dsimp only [m1A] at h0; rw [rename_rename] at h0
      have hinj : Set.InjOn (dT0Collapse5 ∘ lowerInitSub 1 ∘ tripleCollapse)
          (fiveSurvivingVars : Set NonTop4) := by
        intro x hx y hy hxy
        exact (by decide : ∀ x ∈ fiveSurvivingVars, ∀ y ∈ fiveSurvivingVars,
          dT0Collapse5 (lowerInitSub 1 (tripleCollapse x)) =
            dT0Collapse5 (lowerInitSub 1 (tripleCollapse y)) → x = y) x hx y hy hxy
      exact hmA_ne (rename_eq_zero_of_injOn_vars hmA_sub hinj h0)
    have hm1A_no_w34 : w34 ∉ m1A.vars := fun h' ↦ absurd (hm1_vars mA hmA_sub h') (by decide)
    have hm1B_no_w34 : w34 ∉ m1B.vars := fun h' ↦ absurd (hm1_vars mB hmB_sub h') (by decide)
    have hC1A_ne : C1A ≠ 0 := by
      have hCA_tr : rename tripleCollapse CA = CA := by
        have h1 : rename tripleCollapse CA = rename id CA :=
          rename_eq_of_eq_on_vars fun v hv ↦ by
            have hv2 : v ≠ w1Sub 2 := fun e ↦ (hC_no6 (w1Sub 2) (by decide)).1 (e ▸ hv)
            have hv3 : v ≠ w1Sub 3 := fun e ↦ (hC_no6 (w1Sub 3) (by decide)).1 (e ▸ hv)
            exact (by decide : ∀ v : NonTop4, v ≠ w1Sub 2 → v ≠ w1Sub 3 → tripleCollapse v = v) v hv2 hv3
        rwa [rename_id, AlgHom.id_apply] at h1
      exact lower_rename_ne_zero_of_fac (dT0_lower_facT0 1 (by decide))
        (collEmb_dT0_T0_injective 1 (by decide)) (hCA_tr.symm ▸ hCA0)
    have hcl_C1A : clearSlot w34 c1 c0 C1A ≠ 0 := hnot_O0_low 1 (by decide) CA hC1A_ne
    -- Define `prof0` on `dT0Collapse5` with `y₀ := -m1B / m1A`!
    let num0 : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
      if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
        X (dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩)
      else if u = w3Sub 0 then -m1B
      else if u = w3Sub 1 then -B2
      else if u = w3Sub 2 then -B3
      else -B4
    let den0 : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
      if Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then 1
      else if u = w3Sub 0 then m1A
      else if u = w3Sub 1 then A2
      else if u = w3Sub 2 then A3
      else A4
    let prof0 (a : InitialData 4 K) : NonTop4 → K := fun u ↦ eval a (num0 u) / eval a (den0 u)
    have hprof0_lt (a : InitialData 4 K) (u : NonTop4)
        (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
        prof0 a u = a (dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩) := by
      dsimp only [prof0, num0, den0]
      simp only [hw, ↓reduceDIte, ↓reduceIte, eval_X, map_one, div_one]
    have hprof0_y0 (a : InitialData 4 K) : prof0 a (w3Sub 0) = -eval a m1B / eval a m1A := by
      have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) < 4 := by decide
      dsimp only [prof0, num0, den0]
      simp only [hn, ↓reduceDIte, ↓reduceIte, map_neg]
    have hprof0_y1 (a : InitialData 4 K) : prof0 a (w3Sub 1) = -eval a B2 / eval a A2 := by
      have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) < 4 := by decide
      dsimp only [prof0, num0, den0]
      simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 1 ≠ w3Sub 0), map_neg]
    have hprof0_y2 (a : InitialData 4 K) : prof0 a (w3Sub 2) = -eval a B3 / eval a A3 := by
      have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) < 4 := by decide
      dsimp only [prof0, num0, den0]
      simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 2 ≠ w3Sub 0),
        (by decide : w3Sub 2 ≠ w3Sub 1), map_neg]
    have hprof0_y3 (a : InitialData 4 K) : prof0 a (w3Sub 3) = -eval a B4 / eval a A4 := by
      have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) < 4 := by decide
      dsimp only [prof0, num0, den0]
      simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 3 ≠ w3Sub 0),
        (by decide : w3Sub 3 ≠ w3Sub 1), (by decide : w3Sub 3 ≠ w3Sub 2), map_neg]
    have hden0_ne (a : InitialData 4 K) (h1 : eval a m1A ≠ 0) (h2 : eval a A2 ≠ 0)
        (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0) (u : NonTop4) : eval a (den0 u) ≠ 0 := by
      dsimp only [den0]; split_ifs <;> simp [h1, h2, h3, h4]
    set U0A := clearSlot w34 c1 c0 (clearRatProf2 1 num0 den0 (topASub P))
    set U0B := clearSlot w34 c1 c0 (clearRatProf2 1 num0 den0 (topBSub P))
    by_cases hU0_ne : U0A ≠ 0 ∨ U0B ≠ 0
    · -- `U₀` nondegenerate → `W_{y₀}(U₁) = 0` → contradict via `hfalse_of_U1_W0_zero`!
      set Q123 : MvPolynomial (InitialVertex 4) K :=
        (αU * X (edgeY5 1 2 (by decide)) + βU) *
        (αU * X (edgeY5 1 3 (by decide)) + βU) *
        (αU * X (edgeY5 1 4 (by decide)) + βU)
      have hQ_fac_ne (e : InitialVertex 4) (he : e ≠ w1Init 1) : αU * X e + βU ≠ 0 := by
        intro h0
        have hpd := congrArg (pderiv e) h0
        rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars (fun h' ↦ he (Finset.mem_singleton.mp (hαU_sub h'))),
          pderiv_eq_zero_of_notMem_vars (fun h' ↦ he (Finset.mem_singleton.mp (hβU_sub h')))] at hpd
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
        exact hαU_ne hpd
      have hQ123_ne : Q123 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hQ_fac_ne _ (by decide)) (hQ_fac_ne _ (by decide)))
          (hQ_fac_ne _ (by decide))
      obtain ⟨G0, hG0_ne, hG0_pt⟩ : ∃ G0 : MvPolynomial (InitialVertex 4) K, G0 ≠ 0 ∧
          ∀ a : InitialData 4 K, eval a G0 ≠ 0 → eval a c1 ≠ 0 →
            eval (a' a) m1A ≠ 0 → eval (a' a) A2 ≠ 0 → eval (a' a) A3 ≠ 0 → eval (a' a) A4 ≠ 0 →
            eval (prof0 (a' a)) (topASub P) ≠ 0 ∨ eval (prof0 (a' a)) (topBSub P) ≠ 0 := by
        rcases hU0_ne with hA | hB
        · refine ⟨U0A, hA, fun a ha hc1a h1a h2a h3a h4a ↦ Or.inl ?_⟩
          rw [eval_clearSlot w34 c1 c0 _ a hc1a,
            eval_clearRatProf2 1 num0 den0 hAdeg (a' a) (hden0_ne _ h1a h2a h3a h4a)] at ha
          exact right_ne_zero_of_mul (right_ne_zero_of_mul ha)
        · refine ⟨U0B, hB, fun a ha hc1a h1a h2a h3a h4a ↦ Or.inr ?_⟩
          rw [eval_clearSlot w34 c1 c0 _ a hc1a,
            eval_clearRatProf2 1 num0 den0 hBdeg (a' a) (hden0_ne _ h1a h2a h3a h4a)] at ha
          exact right_ne_zero_of_mul (right_ne_zero_of_mul ha)
      refine hfalse_of_U1_W0_zero (G0 * αU * Q123 * clearSlot w34 c1 c0 C1A)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hG0_ne hαU_ne) hQ123_ne) hcl_C1A)
        fun a ha hc1a h2a h3a h4a ↦ ?_
      rw [map_mul, map_mul, map_mul] at ha
      have hG0a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1
      have hαa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
      have hQ123a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have hC1Aa : eval (a' a) C1A ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp ha).2
        rw [eval_clearSlot w34 c1 c0 C1A a hc1a] at h1; exact right_ne_zero_of_mul h1
      have hm1Aa : eval (a' a) m1A ≠ 0 := by
        have h1 : C1A = rename (dT0Collapse5 ∘ lowerInitSub 1) g' * m1A := by
          dsimp only [C1A, m1A]; rw [hCA_fac, map_mul]
        rw [h1, map_mul] at hC1Aa; exact right_ne_zero_of_mul hC1Aa
      have hg'1a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 1) g') ≠ 0 := by
        have h1 : C1A = rename (dT0Collapse5 ∘ lowerInitSub 1) g' * m1A := by
          dsimp only [C1A, m1A]; rw [hCA_fac, map_mul]
        rw [h1, map_mul] at hC1Aa; exact left_ne_zero_of_mul hC1Aa
      have hL0 := hL0_deg a hc1a hαa
      have hA1_ne : eval (dO a) (lowerA4 (polyFn P) 1) ≠ 0 := by
        have h1 := hL1_eval a hαa (topASub P) CA (hAdeg _) (hC_no6 (w3Sub 0) (by decide)).1 hCA_eq
        rw [lowerA4_eq_rename_topASub hMA_P, eval_rename]
        intro h0; rw [h0, mul_zero] at h1
        dsimp only [Q123] at hQ123a; simp only [map_mul, map_add, eval_X] at hQ123a
        exact mul_ne_zero hQ123a hC1Aa h1.symm
      have hZ1_eq : -eval (dO a) (lowerB4 (polyFn P) 1) / eval (dO a) (lowerA4 (polyFn P) 1) =
          -eval (a' a) m1B / eval (a' a) m1A := by
        have h1A := hL1_eval a hαa (topASub P) CA (hAdeg _) (hC_no6 (w3Sub 0) (by decide)).1 hCA_eq
        have h1B := hL1_eval a hαa (topBSub P) CB (hBdeg _) (hC_no6 (w3Sub 0) (by decide)).2 hCB_eq
        rw [lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename, eval_rename]
        have hA1' : eval (dO a ∘ lowerInitSub 1) (topASub P) ≠ 0 := by
          rwa [lowerA4_eq_rename_topASub hMA_P, eval_rename] at hA1_ne
        have hC1A_f : eval (a' a) C1A = eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 1) g') *
            eval (a' a) m1A := by dsimp only [C1A, m1A]; rw [hCA_fac, map_mul, map_mul]
        have hC1B_f : eval (a' a) C1B = eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 1) g') *
            eval (a' a) m1B := by dsimp only [C1B, m1B]; rw [hCB_fac, map_mul, map_mul]
        field_simp [hA1', hm1Aa]
        have hmul : eval a αU * (eval (dO a ∘ lowerInitSub 1) (topBSub P) * eval (a' a) m1A -
            eval (a' a) m1B * eval (dO a ∘ lowerInitSub 1) (topASub P)) = 0 := by
          have h1A' : eval a αU * eval (dO a ∘ lowerInitSub 1) (topASub P) =
              (eval a αU * a (edgeY5 1 2 (by decide)) + eval a βU) *
              (eval a αU * a (edgeY5 1 3 (by decide)) + eval a βU) *
              (eval a αU * a (edgeY5 1 4 (by decide)) + eval a βU) *
              (eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 1) g') * eval (a' a) m1A) := by
            rwa [← hC1A_f]
          have h1B' : eval a αU * eval (dO a ∘ lowerInitSub 1) (topBSub P) =
              (eval a αU * a (edgeY5 1 2 (by decide)) + eval a βU) *
              (eval a αU * a (edgeY5 1 3 (by decide)) + eval a βU) *
              (eval a αU * a (edgeY5 1 4 (by decide)) + eval a βU) *
              (eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 1) g') * eval (a' a) m1B) := by
            rwa [← hC1B_f]
          linear_combination eval (a' a) m1A * h1B' - eval (a' a) m1B * h1A'
        linear_combination -(mul_eq_zero.mp hmul).resolve_left hαa
      have hlowA0 (j : Fin 5) (hj0 : j ≠ 0) : eval (dO a) (lowerA4 (polyFn P) j) ≠ 0 := by
        fin_cases j
        · exact absurd rfl hj0
        · exact hA1_ne
        · change eval (dO a) (lowerA4 (polyFn P) 2) ≠ 0
          rw [lowerA4_eq_rename_topASub hMA_P, eval_rename, hL234_eval a 2 (Or.inl rfl)]; exact h2a
        · change eval (dO a) (lowerA4 (polyFn P) 3) ≠ 0
          rw [lowerA4_eq_rename_topASub hMA_P, eval_rename, hL234_eval a 3 (Or.inr (Or.inl rfl))]; exact h3a
        · change eval (dO a) (lowerA4 (polyFn P) 4) ≠ 0
          rw [lowerA4_eq_rename_topASub hMA_P, eval_rename, hL234_eval a 4 (Or.inr (Or.inr rfl))]; exact h4a
      have hcr (c : K) :
          eval (prof0 (a' a)) (topASub P) * eval (update (prof1 (a' a) 0) (w3Sub 0) c) (topBSub P) =
          eval (prof0 (a' a)) (topBSub P) * eval (update (prof1 (a' a) 0) (w3Sub 0) c) (topASub P) := by
        have hc := indet_elim_pointwise h (by decide : (0 : Fin 5) ≠ 1) c (dO a)
          (by rw [hL0.1, hL0.2, mul_zero, add_zero])
        rw [crossSubst4, map_sub, map_mul, map_mul,
          eval_upperB4Subst_of_lowerA4_ne_zero hMA_P (dO a) (by decide : (0 : Fin 5) ≠ 1) c
            (fun j hj0 _ ↦ hlowA0 j hj0),
          eval_upperA4Subst_of_lowerA4_ne_zero hMA_P (dO a) (by decide : (0 : Fin 5) ≠ 1) c
            (fun j hj0 _ ↦ hlowA0 j hj0),
          eval_upperA4_of_lowerA4_ne_zero hMA_P (dO a) 0 hlowA0,
          eval_upperB4_of_lowerA4_ne_zero hMA_P (dO a) 0 hlowA0] at hc
        have hf0 : (fun v : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then dO a ⟨_, hw⟩
            else -eval (dO a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth 0 true v.1))) /
                  eval (dO a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth 0 true v.1)))) =
            prof0 (a' a) := by
          funext v
          by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4
          · simp only [hw, ↓reduceDIte]
            have hne1 : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide) :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
                (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide)) v hw
            have hnw : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w34 :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
                (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w2Init 3 4 (by decide)) v hw
            have hnw' : dT0Collapse5 ⟨Fin.insertNth 0 true v.1, hw⟩ ≠ w34 :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
                dT0Collapse5 ⟨Fin.insertNth 0 true v.1, hw⟩ ≠ w2Init 3 4 (by decide)) v hw
            rw [hdO_at a _ hne1, update_of_ne hnw, comp_apply, hprof0_lt _ _ hw]; dsimp only [a']; rw [update_of_ne hnw']
          · simp only [hw, ↓reduceDIte]
            have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 :=
              (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 →
                v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) v hw
            rcases hcases with rfl | rfl | rfl | rfl
            · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
              rw [hm, hprof0_y0, hZ1_eq]
            · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2 := by decide
              rw [hm, hprof0_y1, lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
                eval_rename, eval_rename, hL234_eval a 2 (Or.inl rfl), hL234_eval a 2 (Or.inl rfl)]
            · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 3 := by decide
              rw [hm, hprof0_y2, lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
                eval_rename, eval_rename, hL234_eval a 3 (Or.inr (Or.inl rfl)),
                hL234_eval a 3 (Or.inr (Or.inl rfl))]
            · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) = 4 := by decide
              rw [hm, hprof0_y3, lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
                eval_rename, eval_rename, hL234_eval a 4 (Or.inr (Or.inr rfl)),
                hL234_eval a 4 (Or.inr (Or.inr rfl))]
        have hf1 : (fun v : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then dO a ⟨_, hw⟩
            else if missCoord (Fin.insertNth 1 true v.1) = 0 then c
            else -eval (dO a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1))) /
                  eval (dO a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1)))) =
            update (prof1 (a' a) 0) (w3Sub 0) c := by
          funext v
          by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4
          · simp only [hw, ↓reduceDIte]
            have hv0 : v ≠ w3Sub 0 :=
              (by decide : ∀ v : NonTop4, Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
                v ≠ w3Sub 0) v hw
            have hne1 : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide) :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide)) v hw
            have hnw : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w34 :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w2Init 3 4 (by decide)) v hw
            have hnw' : dT0Collapse5 ⟨Fin.insertNth 1 true v.1, hw⟩ ≠ w34 :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                dT0Collapse5 ⟨Fin.insertNth 1 true v.1, hw⟩ ≠ w2Init 3 4 (by decide)) v hw
            rw [hdO_at a _ hne1, update_of_ne hnw, comp_apply, update_of_ne hv0,
              hprof1_lt _ _ _ hw]; dsimp only [a']; rw [update_of_ne hnw']
          · simp only [hw, ↓reduceDIte]
            have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 :=
              (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
                v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) v hw
            rcases hcases with rfl | rfl | rfl | rfl
            · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
              simp [hm]
            · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2 := by decide
              rw [hm, if_neg (by decide), update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), hprof1_y1,
                lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename,
                eval_rename, hL234_eval a 2 (Or.inl rfl), hL234_eval a 2 (Or.inl rfl)]
            · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3 := by decide
              rw [hm, if_neg (by decide), update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), hprof1_y2,
                lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename,
                eval_rename, hL234_eval a 3 (Or.inr (Or.inl rfl)), hL234_eval a 3 (Or.inr (Or.inl rfl))]
            · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4 := by decide
              rw [hm, if_neg (by decide), update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0), hprof1_y3,
                lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename,
                eval_rename, hL234_eval a 4 (Or.inr (Or.inr rfl)), hL234_eval a 4 (Or.inr (Or.inr rfl))]
        rw [hf0, hf1] at hc
        have hpr0_ne : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval (dO a) (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlowA0 k (Finset.mem_erase.mp hk).1
        have hpr1_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0, eval (dO a) (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlowA0 k (Finset.mem_erase.mp hk).1
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hc)).resolve_left
          (mul_ne_zero hpr0_ne hpr1_ne))
      have hc0 := hcr 0; have hc1 := hcr 1
      rw [eval_wronskianSub_two_point hMA_P (w3Sub 0) (prof1 (a' a) 0)]
      rcases hG0_pt a hG0a hc1a hm1Aa h2a h3a h4a with hA0 | hB0
      · refine (mul_eq_zero.mp (?_ : eval (prof0 (a' a)) (topASub P) * _ = 0)).resolve_left hA0
        linear_combination eval (update (prof1 (a' a) 0) (w3Sub 0) 1) (topASub P) * hc0 -
          eval (update (prof1 (a' a) 0) (w3Sub 0) 0) (topASub P) * hc1
      · refine (mul_eq_zero.mp (?_ : eval (prof0 (a' a)) (topBSub P) * _ = 0)).resolve_left hB0
        linear_combination eval (update (prof1 (a' a) 0) (w3Sub 0) 1) (topBSub P) * hc0 -
          eval (update (prof1 (a' a) 0) (w3Sub 0) 0) (topBSub P) * hc1
    · -- **`U0A = 0 ∧ U0B = 0`**: sweep `y₁, y₂, y₃` on `U₀` (`a₁₃₄, a₁₂₄, a₁₂₃`, `tripleAlive_y0`)
      -- → for generic `U₀ ∈ K`, `(pA y₀ + pB)` divides BOTH `topASub P` and `topBSub P` → contradicts `coprime_topABSub`!
      have hU0A : U0A = 0 := not_not.mp (not_or.mp hU0_ne).1
      have hU0B : U0B = 0 := not_not.mp (not_or.mp hU0_ne).2
      -- Map `mA, mB` at fixed `U₀ ∈ K` into `NonTop4` (`u₀ ↦ b, w₀₁ ↦ u₁, w₀₂ ↦ u₂, w₀₃ ↦ u₃, u₂ ↦ U₀`)
      obtain ⟨p0, hp0⟩ := CubeType.exists_eval_ne_zero_iff.mpr hmA_ne
      set U₀ : K := p0 (w1Sub 2)
      let evalU (F : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
        aeval (fun v : NonTop4 ↦
          if v = w1Sub 0 then X bSub
          else if v = w1Sub 2 then C U₀
          else if v = w2Sub 0 1 (by decide) then X (w1Sub 1)
          else if v = w2Sub 0 2 (by decide) then X (w1Sub 2)
          else if v = w2Sub 0 3 (by decide) then X (w1Sub 3)
          else 0) F
      set qA := evalU mA
      set qB := evalU mB
      have hqA_ne : qA ≠ 0 := by
        intro h0
        let g : NonTop4 → K := fun v ↦
          if v = bSub then p0 (w1Sub 0)
          else if v = w1Sub 1 then p0 (w2Sub 0 1 (by decide))
          else if v = w1Sub 2 then p0 (w2Sub 0 2 (by decide))
          else if v = w1Sub 3 then p0 (w2Sub 0 3 (by decide))
          else 0
        have hev := congrArg (MvPolynomial.eval g) h0
        rw [map_zero] at hev
        have heq : eval g qA = eval p0 mA := by
          dsimp only [qA, evalU]; rw [eval_aeval_eq]
          refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
          have hmem := hmA_sub hv
          simp only [fiveSurvivingVars, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · simp [g]
          · simp [g, U₀, (by decide : w1Sub 2 ≠ w1Sub 0)]
          · simp [g, (by decide : w2Sub 0 1 (by decide) ≠ w1Sub 0),
              (by decide : w2Sub 0 1 (by decide) ≠ w1Sub 2),
              (by decide : w1Sub 1 ≠ bSub)]
          · simp [g, (by decide : w2Sub 0 2 (by decide) ≠ w1Sub 0),
              (by decide : w2Sub 0 2 (by decide) ≠ w1Sub 2),
              (by decide : w2Sub 0 2 (by decide) ≠ w2Sub 0 1 (by decide)),
              (by decide : w1Sub 2 ≠ bSub), (by decide : w1Sub 2 ≠ w1Sub 1)]
          · simp [g, (by decide : w2Sub 0 3 (by decide) ≠ w1Sub 0),
              (by decide : w2Sub 0 3 (by decide) ≠ w1Sub 2),
              (by decide : w2Sub 0 3 (by decide) ≠ w2Sub 0 1 (by decide)),
              (by decide : w2Sub 0 3 (by decide) ≠ w2Sub 0 2 (by decide)),
              (by decide : w1Sub 3 ≠ bSub), (by decide : w1Sub 3 ≠ w1Sub 1),
              (by decide : w1Sub 3 ≠ w1Sub 2)]
        exact hp0 (heq ▸ hev)
      have hq_no_y0 (F : MvPolynomial NonTop4 K) : w3Sub 0 ∉ (evalU F).vars :=
        notMem_vars_aeval_of_forall (fun u ↦ by
          split_ifs
          · intro hm; rw [vars_X] at hm; exact absurd (Finset.mem_singleton.mp hm) (by decide)
          · rw [vars_C]; exact Finset.notMem_empty _
          · intro hm; rw [vars_X] at hm; exact absurd (Finset.mem_singleton.mp hm) (by decide)
          · intro hm; rw [vars_X] at hm; exact absurd (Finset.mem_singleton.mp hm) (by decide)
          · intro hm; rw [vars_X] at hm; exact absurd (Finset.mem_singleton.mp hm) (by decide)
          · rw [vars_0]; exact Finset.notMem_empty _) F
      -- Sweep `y₃, y₂, y₁` on `U₀` for `R ∈ {topASub P, topBSub P}` → `clearOneSlot id y₀ qA qB R = 0`!
      have hcl_R (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
          (hU : clearSlot w34 c1 c0 (clearRatProf2 1 num0 den0 R) = 0) :
          clearOneSlot id (w3Sub 0) qA qB R = 0 := by
        have hR_at (a : InitialData 4 K) (hc1a : eval a c1 ≠ 0)
            (h1a : eval (a' a) m1A ≠ 0) (h2a : eval (a' a) A2 ≠ 0)
            (h3a : eval (a' a) A3 ≠ 0) (h4a : eval (a' a) A4 ≠ 0) :
            eval (prof0 (a' a)) R = 0 := by
          have hev := congrArg (MvPolynomial.eval a) hU
          rw [map_zero, eval_clearSlot w34 c1 c0 _ a hc1a,
            eval_clearRatProf2 1 num0 den0 hR (a' a) (hden0_ne _ h1a h2a h3a h4a)] at hev
          exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hc1a))).resolve_left
            (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden0_ne _ h1a h2a h3a h4a v))
        have hnot_e0_O0 (e : InitialVertex 4) (he : e = edgeY5 0 2 (by decide) ∨
            e = edgeY5 0 3 (by decide) ∨ e = edgeY5 0 4 (by decide)) : e ∉ O0.vars := by
          intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
          exact (by decide : ∀ e : InitialVertex 4,
            (e = edgeY5 0 2 (by decide) ∨ e = edgeY5 0 3 (by decide) ∨ e = edgeY5 0 4 (by decide)) →
            ∀ i : Fin 6, lowerInitSub 0 (lagW2Sub i) ≠ e) e he i hi
        have ha'_u0 (a : InitialData 4 K) (e : InitialVertex 4)
            (he_O0 : e ∉ O0.vars) (he_w : e ≠ w34) (t : K) :
            a' (update a e t) = update (a' a) e t := by
          have hc0e : e ∉ c0.vars := fun h' ↦ he_O0 (vars_evalZeroVar_subset w34 O0 h')
          have hc1e : e ∉ c1.vars := fun h' ↦ he_O0 (vars_pderiv_subset w34 O0 h')
          dsimp only [a']
          rw [eval_update_of_notMem_vars hc0e, eval_update_of_notMem_vars hc1e, update_comm he_w]
        have hm1_no_e0 (e : InitialVertex 4) (he : e = edgeY5 0 2 (by decide) ∨
            e = edgeY5 0 3 (by decide) ∨ e = edgeY5 0 4 (by decide)) : e ∉ m1A.vars ∧ e ∉ m1B.vars :=
          ⟨fun h' ↦ (by decide : ∀ e : InitialVertex 4,
              (e = edgeY5 0 2 (by decide) ∨ e = edgeY5 0 3 (by decide) ∨ e = edgeY5 0 4 (by decide)) →
              e ∉ ({w1Init 0, w1Init 1, w2Init 0 2 (by decide), w2Init 0 3 (by decide),
                w2Init 0 4 (by decide)} : Finset (InitialVertex 4))) e he (hm1_vars mA hmA_sub h'),
           fun h' ↦ (by decide : ∀ e : InitialVertex 4,
              (e = edgeY5 0 2 (by decide) ∨ e = edgeY5 0 3 (by decide) ∨ e = edgeY5 0 4 (by decide)) →
              e ∉ ({w1Init 0, w1Init 1, w2Init 0 2 (by decide), w2Init 0 3 (by decide),
                w2Init 0 4 (by decide)} : Finset (InitialVertex 4))) e he (hm1_vars mB hmB_sub h')⟩
        -- Sweep `y₃, y₂, y₁` via `edgeY5 0 4`, `edgeY5 0 3`, `edgeY5 0 2` (fixing `m1A, m1B, U₀ direct`!)
        have hsw4 (c : InitialData 4 K) (hc1 : eval c c1 ≠ 0) (h1 : eval (a' c) m1A ≠ 0)
            (h2 : eval (a' c) A2 ≠ 0) (h3 : eval (a' c) A3 ≠ 0) (h4 : eval (a' c) A4 ≠ 0)
            (hW4 : eval (a' c) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0)
            (z₃ : K) : eval (update (prof0 (a' c)) (w3Sub 3) z₃) R = 0 := by
          set e4 : InitialVertex 4 := edgeY5 0 4 (by decide)
          set G4 := A2 * A3 * A4
          have hG4c : eval (a' c) G4 ≠ 0 := by
            dsimp only [G4]; rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h2 h3) h4
          set T : Set K := {t : K | eval (update (a' c) e4 t) G4 = 0}ᶜ
          have hTinf : T.Infinite := (finite_bad_line G4 (a' c) e4 hG4c).infinite_compl
          have huniq4 : ∀ u : NonTop4, (dT0Collapse5 ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 0 := by decide
          have he4_eq : (dT0Collapse5 ∘ lowerInitSub 4) (w3Sub 0) = e4 := (huniq4 _).mpr rfl
          have hA4_deg : A4.degreeOf e4 ≤ 1 := by
            rw [← he4_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
              (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
          have hB4_deg : B4.degreeOf e4 ≤ 1 := by
            rw [← he4_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
              (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
          have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
              rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) := by
            have hu : ∀ u, (dT0Collapse5 ∘ lowerInitSub 4) u = (dT0Collapse5 ∘ lowerInitSub 4) (w3Sub 0) ↔
                u = w3Sub 0 := fun u ↦ by rw [he4_eq]; exact huniq4 u
            rw [← he4_eq, pderiv_rename_unique2 hu, pderiv_rename_unique2 hu, wronskianSub,
              map_sub, map_mul, map_mul]
          have ht_all (t : K) (ht : t ∈ T) :
              eval (update (a' c) e4 t) A2 ≠ 0 ∧ eval (update (a' c) e4 t) A3 ≠ 0 ∧
              eval (update (a' c) e4 t) A4 ≠ 0 := by
            simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at ht; rw [map_mul, map_mul] at ht
            exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1,
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
          have hinj : Set.InjOn (fun t : K ↦ -eval (update (a' c) e4 t) B4 / eval (update (a' c) e4 t) A4) T :=
            fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj2 hA4_deg hB4_deg (a' c) (hW4_eq.symm ▸ hW4)
              (ht_all t₁ ht₁).2.2 (ht_all t₂ ht₂).2.2 heq
          have hQ0 : uniSlice (w3Sub 3) (prof0 (a' c)) R = 0 := by
            refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
            obtain ⟨t, ht, rfl⟩ := hY
            show (uniSlice (w3Sub 3) _ _).eval _ = 0
            rw [uniSlice_eval]
            have hta := ht_all t ht
            have ha'_t : a' (update c e4 t) = update (a' c) e4 t :=
              ha'_u0 c e4 (hnot_e0_O0 _ (Or.inr (Or.inr rfl))) (by decide) t
            have hc1_t : eval (update c e4 t) c1 ≠ 0 := by
              have hc1e : e4 ∉ c1.vars := fun h' ↦
                hnot_e0_O0 e4 (Or.inr (Or.inr rfl)) (vars_pderiv_subset w34 O0 h')
              rwa [eval_update_of_notMem_vars hc1e]
            have h1_t : eval (a' (update c e4 t)) m1A ≠ 0 := by
              rw [ha'_t, eval_update_of_notMem_vars (hm1_no_e0 _ (Or.inr (Or.inr rfl))).1]; exact h1
            have hR0 := hR_at (update c e4 t) hc1_t h1_t (ha'_t ▸ hta.1) (ha'_t ▸ hta.2.1) (ha'_t ▸ hta.2.2)
            rw [ha'_t] at hR0; rw [← hR0]
            refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
            by_cases hu3 : u = w3Sub 3
            · subst hu3; rw [update_self, hprof0_y3]
            · rw [update_of_ne hu3]
              by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
              · have hne : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e4 :=
                  (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                    dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 4 (by decide)) u hw
                rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
              · have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 :=
                  (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                    u ≠ w3Sub 3 → u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2) u hw hu3
                rcases hcases with rfl | rfl | rfl
                · rw [hprof0_y0, hprof0_y0,
                    eval_update_of_notMem_vars (hm1_no_e0 _ (Or.inr (Or.inr rfl))).2,
                    eval_update_of_notMem_vars (hm1_no_e0 _ (Or.inr (Or.inr rfl))).1]
                · have hnot (Q : MvPolynomial NonTop4 K) : e4 ∉ (rename (dT0Collapse5 ∘ lowerInitSub 2) Q).vars := by
                    intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                    exact (by decide : ∀ v : NonTop4, dT0Collapse5 (lowerInitSub 2 v) ≠ edgeY5 0 4 (by decide)) v hv
                  rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot _), eval_update_of_notMem_vars (hnot _)]
                · have hnot (Q : MvPolynomial NonTop4 K) : e4 ∉ (rename (dT0Collapse5 ∘ lowerInitSub 3) Q).vars := by
                    intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                    exact (by decide : ∀ v : NonTop4, dT0Collapse5 (lowerInitSub 3 v) ≠ edgeY5 0 4 (by decide)) v hv
                  rw [hprof0_y2, hprof0_y2, eval_update_of_notMem_vars (hnot _), eval_update_of_notMem_vars (hnot _)]
          have := congrArg (Polynomial.eval z₃) hQ0
          rwa [Polynomial.eval_zero, uniSlice_eval] at this
        have hsw34 (c : InitialData 4 K) (hc1 : eval c c1 ≠ 0) (h1 : eval (a' c) m1A ≠ 0)
            (h2 : eval (a' c) A2 ≠ 0) (h3 : eval (a' c) A3 ≠ 0) (h4 : eval (a' c) A4 ≠ 0)
            (hW3 : eval (a' c) (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) ≠ 0)
            (hW4 : eval (a' c) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0)
            (z₂ z₃ : K) : eval (update (update (prof0 (a' c)) (w3Sub 2) z₂) (w3Sub 3) z₃) R = 0 := by
          set e3 : InitialVertex 4 := edgeY5 0 3 (by decide)
          set G3 := A2 * A3 * A4 * rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
          have hG3c : eval (a' c) G3 ≠ 0 := by
            dsimp only [G3]; rw [map_mul, map_mul, map_mul]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h4) hW4
          set T : Set K := {t : K | eval (update (a' c) e3 t) G3 = 0}ᶜ
          have hTinf : T.Infinite := (finite_bad_line G3 (a' c) e3 hG3c).infinite_compl
          have huniq3 : ∀ u : NonTop4, (dT0Collapse5 ∘ lowerInitSub 3) u = e3 ↔ u = w3Sub 0 := by decide
          have he3_eq : (dT0Collapse5 ∘ lowerInitSub 3) (w3Sub 0) = e3 := (huniq3 _).mpr rfl
          have hA3_deg : A3.degreeOf e3 ≤ 1 := by
            rw [← he3_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
              (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hAdeg _)
          have hB3_deg : B3.degreeOf e3 ≤ 1 := by
            rw [← he3_eq]
            exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
              (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hBdeg _)
          have hW3_eq : pderiv e3 A3 * B3 - A3 * pderiv e3 B3 =
              rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) := by
            have hu : ∀ u, (dT0Collapse5 ∘ lowerInitSub 3) u = (dT0Collapse5 ∘ lowerInitSub 3) (w3Sub 0) ↔
                u = w3Sub 0 := fun u ↦ by rw [he3_eq]; exact huniq3 u
            rw [← he3_eq, pderiv_rename_unique2 hu, pderiv_rename_unique2 hu, wronskianSub,
              map_sub, map_mul, map_mul]
          have ht_all (t : K) (ht : t ∈ T) :
              eval (update (a' c) e3 t) A2 ≠ 0 ∧ eval (update (a' c) e3 t) A3 ≠ 0 ∧
              eval (update (a' c) e3 t) A4 ≠ 0 ∧
              eval (update (a' c) e3 t) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0 := by
            simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at ht
            rw [map_mul, map_mul, map_mul] at ht
            exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1,
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
          have hinj : Set.InjOn (fun t : K ↦ -eval (update (a' c) e3 t) B3 / eval (update (a' c) e3 t) A3) T :=
            fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj2 hA3_deg hB3_deg (a' c) (hW3_eq.symm ▸ hW3)
              (ht_all t₁ ht₁).2.1 (ht_all t₂ ht₂).2.1 heq
          have hQ0 : uniSlice (w3Sub 2) (update (prof0 (a' c)) (w3Sub 3) z₃) R = 0 := by
            refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
            obtain ⟨t, ht, rfl⟩ := hY
            show (uniSlice (w3Sub 2) _ _).eval _ = 0
            rw [uniSlice_eval]
            have hta := ht_all t ht
            have ha'_t : a' (update c e3 t) = update (a' c) e3 t :=
              ha'_u0 c e3 (hnot_e0_O0 _ (Or.inr (Or.inl rfl))) (by decide) t
            have hc1_t : eval (update c e3 t) c1 ≠ 0 := by
              have hc1e : e3 ∉ c1.vars := fun h' ↦
                hnot_e0_O0 e3 (Or.inr (Or.inl rfl)) (vars_pderiv_subset w34 O0 h')
              rwa [eval_update_of_notMem_vars hc1e]
            have h1_t : eval (a' (update c e3 t)) m1A ≠ 0 := by
              rw [ha'_t, eval_update_of_notMem_vars (hm1_no_e0 _ (Or.inr (Or.inl rfl))).1]; exact h1
            have hR0 := hsw4 (update c e3 t) hc1_t h1_t (ha'_t ▸ hta.1) (ha'_t ▸ hta.2.1)
              (ha'_t ▸ hta.2.2.1) (ha'_t ▸ hta.2.2.2) z₃
            rw [ha'_t] at hR0; rw [← hR0]
            refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
            by_cases hu3 : u = w3Sub 3
            · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), update_self, update_self]
            · by_cases hu2 : u = w3Sub 2
              · subst hu2; rw [update_self, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), hprof0_y2]
              · simp only [update_of_ne hu2, update_of_ne hu3]
                by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
                · have hne : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e3 :=
                    (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                      dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 3 (by decide)) u hw
                  rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
                · have hcases : u = w3Sub 0 ∨ u = w3Sub 1 :=
                    (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                      u ≠ w3Sub 2 → u ≠ w3Sub 3 → u = w3Sub 0 ∨ u = w3Sub 1) u hw hu2 hu3
                  rcases hcases with rfl | rfl
                  · rw [hprof0_y0, hprof0_y0,
                      eval_update_of_notMem_vars (hm1_no_e0 _ (Or.inr (Or.inl rfl))).2,
                      eval_update_of_notMem_vars (hm1_no_e0 _ (Or.inr (Or.inl rfl))).1]
                  · have hnot (Q : MvPolynomial NonTop4 K) : e3 ∉ (rename (dT0Collapse5 ∘ lowerInitSub 2) Q).vars := by
                      intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
                      exact (by decide : ∀ v : NonTop4, dT0Collapse5 (lowerInitSub 2 v) ≠ edgeY5 0 3 (by decide)) v hv
                    rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot _), eval_update_of_notMem_vars (hnot _)]
          have := congrArg (Polynomial.eval z₂) hQ0
          rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
        -- Sweep `y₁` via `e2 = edgeY5 0 2` → `clearOneSlot id y₀ qA qB R = 0`!
        have hren0 : rename inclDT0U0 (clearOneSlot id (w3Sub 0) qA qB R) = 0 := by
          -- Even simpler: evaluate `clearOneSlot inclDT0U0 (w3Sub 0) m1A m1B R` at `w1Init 1 := U₀`!
          -- Note `w1Init 1` is OUTSIDE the image of `inclDT0U0`!
          have hu1_not_img : ∀ u : NonTop4, inclDT0U0 u ≠ w1Init 1 := by decide
          -- First prove `clearOneSlot inclDT0U0 (w3Sub 0) m1A m1B R = 0` on all of `InitialVertex 4`!
          have hcl_init : clearOneSlot inclDT0U0 (w3Sub 0) m1A m1B R = 0 := by
            set G234 := c1 * m1A * clearSlot w34 c1 c0 A2 * clearSlot w34 c1 c0 A3 * clearSlot w34 c1 c0 A4 *
              clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0))) *
              clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) *
              clearSlot w34 c1 c0 (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)))
            have hG234_ne : G234 ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
                (mul_ne_zero hc1_ne hm1A_ne)
                (hnot_O0_low 2 (by decide) _ (hAk_ne 2 (by decide))))
                (hnot_O0_low 3 (by decide) _ (hAk_ne 3 (by decide))))
                (hnot_O0_low 4 (by decide) _ (hAk_ne 4 (by decide))))
                (hnot_O0_low 2 (by decide) _ (hWk_y0 2 (by decide))))
                (hnot_O0_low 3 (by decide) _ (hWk_y0 3 (by decide))))
                (hnot_O0_low 4 (by decide) _ (hWk_y0 4 (by decide)))
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG234_ne fun a ha ↦ ?_
            dsimp only [G234] at ha
            rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
            have hc1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).1).1
            have hm1Aa : eval a m1A ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).1).2
            have hm1Aa' : eval (a' a) m1A ≠ 0 := by rwa [eval_update_of_notMem_vars hm1A_no_w34]
            have h2a : eval (a' a) A2 ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
                (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).2
              rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
            have h3a : eval (a' a) A3 ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
                (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
              rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
            have h4a : eval (a' a) A4 ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
                (mul_ne_zero_iff.mp ha).1).1).1).2
              rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
            have hW2a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0))) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
              rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
            have hW3a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
              rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
            have hW4a : eval (a' a) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0 := by
              have h1 := (mul_ne_zero_iff.mp ha).2
              rw [eval_clearSlot w34 c1 c0 _ a hc1a] at h1; exact right_ne_zero_of_mul h1
            rw [eval_clearOneSlot inclDT0U0 (w3Sub 0) m1A m1B (hR (w3Sub 0)) a hm1Aa]
            set e2 : InitialVertex 4 := edgeY5 0 2 (by decide)
            set G2 := A2 * A3 * A4 *
              rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) *
              rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
            have hG2a : eval (a' a) G2 ≠ 0 := by
              dsimp only [G2]; rw [map_mul, map_mul, map_mul, map_mul]
              exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2a h3a) h4a) hW3a) hW4a
            set T : Set K := {t : K | eval (update (a' a) e2 t) G2 = 0}ᶜ
            have hTinf : T.Infinite := (finite_bad_line G2 (a' a) e2 hG2a).infinite_compl
            have huniq2 : ∀ u : NonTop4, (dT0Collapse5 ∘ lowerInitSub 2) u = e2 ↔ u = w3Sub 0 := by decide
            have he2_eq : (dT0Collapse5 ∘ lowerInitSub 2) (w3Sub 0) = e2 := (huniq2 _).mpr rfl
            have hA2_deg : A2.degreeOf e2 ≤ 1 := by
              rw [← he2_eq]
              exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
                (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hAdeg _)
            have hB2_deg : B2.degreeOf e2 ≤ 1 := by
              rw [← he2_eq]
              exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
                (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hBdeg _)
            have hW2_eq : pderiv e2 A2 * B2 - A2 * pderiv e2 B2 =
                rename (dT0Collapse5 ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) := by
              have hu : ∀ u, (dT0Collapse5 ∘ lowerInitSub 2) u = (dT0Collapse5 ∘ lowerInitSub 2) (w3Sub 0) ↔
                  u = w3Sub 0 := fun u ↦ by rw [he2_eq]; exact huniq2 u
              rw [← he2_eq, pderiv_rename_unique2 hu, pderiv_rename_unique2 hu, wronskianSub,
                map_sub, map_mul, map_mul]
            have ht_all (t : K) (ht : t ∈ T) :
                eval (update (a' a) e2 t) A2 ≠ 0 ∧ eval (update (a' a) e2 t) A3 ≠ 0 ∧
                eval (update (a' a) e2 t) A4 ≠ 0 ∧
                eval (update (a' a) e2 t) (rename (dT0Collapse5 ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) ≠ 0 ∧
                eval (update (a' a) e2 t) (rename (dT0Collapse5 ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0 := by
              simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G2] at ht
              rw [map_mul, map_mul, map_mul, map_mul] at ht
              exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1,
                (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
                (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
                (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
            have hinj : Set.InjOn (fun t : K ↦ -eval (update (a' a) e2 t) B2 / eval (update (a' a) e2 t) A2) T :=
              fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj2 hA2_deg hB2_deg (a' a) (hW2_eq.symm ▸ hW2a)
                (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
            set y₂ := a (inclDT0U0 (w3Sub 2))
            set y₃ := a (inclDT0U0 (w3Sub 3))
            have hQ0 : uniSlice (w3Sub 1) (update (update (prof0 (a' a)) (w3Sub 2) y₂) (w3Sub 3) y₃) R = 0 := by
              refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
              obtain ⟨t, ht, rfl⟩ := hY
              show (uniSlice (w3Sub 1) _ _).eval _ = 0
              rw [uniSlice_eval]
              have hta := ht_all t ht
              have ha'_t : a' (update a e2 t) = update (a' a) e2 t :=
                ha'_u0 a e2 (hnot_e0_O0 _ (Or.inl rfl)) (by decide) t
              have hc1_t : eval (update a e2 t) c1 ≠ 0 := by
                have hc1e : e2 ∉ c1.vars := fun h' ↦
                  hnot_e0_O0 e2 (Or.inl rfl) (vars_pderiv_subset w34 O0 h')
                rwa [eval_update_of_notMem_vars hc1e]
              have h1_t : eval (a' (update a e2 t)) m1A ≠ 0 := by
                rw [ha'_t, eval_update_of_notMem_vars (hm1_no_e0 _ (Or.inl rfl)).1]; exact hm1Aa'
              have hR0 := hsw34 (update a e2 t) hc1_t h1_t (ha'_t ▸ hta.1) (ha'_t ▸ hta.2.1)
                (ha'_t ▸ hta.2.2.1) (ha'_t ▸ hta.2.2.2.1) (ha'_t ▸ hta.2.2.2.2) y₂ y₃
              rw [ha'_t] at hR0; rw [← hR0]
              refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
              by_cases hu3 : u = w3Sub 3
              · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1), update_self, update_self]
              · by_cases hu2 : u = w3Sub 2
                · subst hu2; rw [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
                    update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), update_self,
                    update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), update_self]
                · by_cases hu1 : u = w3Sub 1
                  · subst hu1; rw [update_self, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
                      update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), hprof0_y1]
                  · simp only [update_of_ne hu1, update_of_ne hu3, update_of_ne hu2]
                    by_cases hu0 : u = w3Sub 0
                    · subst hu0
                      rw [hprof0_y0, hprof0_y0,
                        eval_update_of_notMem_vars (hm1_no_e0 _ (Or.inl rfl)).2,
                        eval_update_of_notMem_vars (hm1_no_e0 _ (Or.inl rfl)).1]
                    · have hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
                        (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 →
                          u ≠ w3Sub 3 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
                      have hne : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e2 :=
                        (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                          dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 2 (by decide)) u hw
                      rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
            have hev0 := congrArg (Polynomial.eval (a (inclDT0U0 (w3Sub 1)))) hQ0
            rw [Polynomial.eval_zero, uniSlice_eval] at hev0
            have hprof_eq : update (a ∘ inclDT0U0) (w3Sub 0) (-eval a m1B / eval a m1A) =
                update (update (update (prof0 (a' a)) (w3Sub 2) y₂) (w3Sub 3) y₃) (w3Sub 1)
                  (a (inclDT0U0 (w3Sub 1))) := by
              funext u
              by_cases hu1 : u = w3Sub 1
              · subst hu1; simp [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0)]
              · by_cases hu3 : u = w3Sub 3
                · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0),
                    update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1), y₃]
                · by_cases hu2 : u = w3Sub 2
                  · subst hu2; simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
                      update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
                      update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), y₂]
                  · by_cases hu0 : u = w3Sub 0
                    · subst hu0
                      simp only [update_self, update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
                        update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
                        update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), hprof0_y0]
                      dsimp only [a']
                      rw [eval_update_of_notMem_vars hm1A_no_w34, eval_update_of_notMem_vars hm1B_no_w34]
                    · simp only [update_of_ne hu0, update_of_ne hu1, update_of_ne hu3, update_of_ne hu2]
                      have hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
                        (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 →
                          u ≠ w3Sub 3 → Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
                      have hnw : dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ w34 :=
                        (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                          dT0Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ w2Init 3 4 (by decide)) u hw
                      rw [comp_apply, inclDT0U0_eq_of_lt u hw, hprof0_lt _ _ hw]; dsimp only [a']; rw [update_of_ne hnw]
            rw [hprof_eq, hev0, mul_zero]
          -- Specialize `hcl_init` at `w1Init 1 := U₀` (`w1Init 1` is outside `inclDT0U0`!)
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
            one_ne_zero fun a _ ↦ ?_
          have hev := congrArg (MvPolynomial.eval (update a (w1Init 1) U₀)) hcl_init
          rw [map_zero] at hev
          have hmv (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
              eval (update a (w1Init 1) U₀) (rename (dT0Collapse5 ∘ lowerInitSub 1) (rename tripleCollapse F)) =
                eval a (rename inclDT0U0 (evalU F)) := by
            rw [rename_rename, eval_rename, eval_rename]; dsimp only [evalU]; rw [eval_aeval_eq]
            refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
            have hmem := hF hv
            simp only [fiveSurvivingVars, Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl
            · have h1 : dT0Collapse5 (lowerInitSub 1 (tripleCollapse (w1Sub 0))) = w1Init 0 := by decide
              have h2 : inclDT0U0 bSub = w1Init 0 := by decide
              simp [comp_apply, h1, h2, update_of_ne (by decide : w1Init 0 ≠ w1Init 1)]
            · have h1 : dT0Collapse5 (lowerInitSub 1 (tripleCollapse (w1Sub 2))) = w1Init 1 := by decide
              simp [comp_apply, h1, (by decide : w1Sub 2 ≠ w1Sub 0)]
            · have h1 : dT0Collapse5 (lowerInitSub 1 (tripleCollapse (w2Sub 0 1 (by decide)))) =
                  w2Init 0 2 (by decide) := by decide
              have h2 : inclDT0U0 (w1Sub 1) = w2Init 0 2 (by decide) := by decide
              simp [comp_apply, h1, h2, update_of_ne (by decide : w2Init 0 2 (by decide) ≠ w1Init 1),
                (by decide : w2Sub 0 1 (by decide) ≠ w1Sub 0),
                (by decide : w2Sub 0 1 (by decide) ≠ w1Sub 2)]
            · have h1 : dT0Collapse5 (lowerInitSub 1 (tripleCollapse (w2Sub 0 2 (by decide)))) =
                  w2Init 0 3 (by decide) := by decide
              have h2 : inclDT0U0 (w1Sub 2) = w2Init 0 3 (by decide) := by decide
              simp [comp_apply, h1, h2, update_of_ne (by decide : w2Init 0 3 (by decide) ≠ w1Init 1),
                (by decide : w2Sub 0 2 (by decide) ≠ w1Sub 0),
                (by decide : w2Sub 0 2 (by decide) ≠ w1Sub 2),
                (by decide : w2Sub 0 2 (by decide) ≠ w2Sub 0 1 (by decide))]
            · have h1 : dT0Collapse5 (lowerInitSub 1 (tripleCollapse (w2Sub 0 3 (by decide)))) =
                  w2Init 0 4 (by decide) := by decide
              have h2 : inclDT0U0 (w1Sub 3) = w2Init 0 4 (by decide) := by decide
              simp [comp_apply, h1, h2, update_of_ne (by decide : w2Init 0 4 (by decide) ≠ w1Init 1),
                (by decide : w2Sub 0 3 (by decide) ≠ w1Sub 0),
                (by decide : w2Sub 0 3 (by decide) ≠ w1Sub 2),
                (by decide : w2Sub 0 3 (by decide) ≠ w2Sub 0 1 (by decide)),
                (by decide : w2Sub 0 3 (by decide) ≠ w2Sub 0 2 (by decide))]
          have hren_upd (G : MvPolynomial NonTop4 K) :
              eval (update a (w1Init 1) U₀) (rename inclDT0U0 G) = eval a (rename inclDT0U0 G) := by
            rw [eval_rename, eval_rename]
            refine eval_eq_of_eq_on_vars fun u _ ↦ by
              simp only [comp_apply]; exact update_of_ne (hu1_not_img u) U₀ a
          unfold clearOneSlot at hev ⊢
          simp only [rename_id, AlgHom.id_apply, map_sub, map_mul, rename_rename, Function.comp_id] at hev ⊢
          rw [hmv mA hmA_sub, hmv mB hmB_sub, hren_upd, hren_upd] at hev
          exact hev
        exact (map_eq_zero_iff _ (rename_injective _ inclDT0U0_injective)).mp hren0
      have hclA := hcl_R (topASub P) hAdeg hU0A
      have hclB := hcl_R (topBSub P) hBdeg hU0B
      -- Factor out `gcd(qA, qB)` and contradict `coprime_topABSub`!
      obtain ⟨d, pA, pB, hd_ne, hpA_ne, hqA_fac, hqB_fac, hp_cop⟩ :=
        exists_coprime_factor qA qB hqA_ne
      have hp_cl (R : MvPolynomial NonTop4 K) (hcl : clearOneSlot id (w3Sub 0) qA qB R = 0) :
          clearOneSlot id (w3Sub 0) pA pB R = 0 := by
        unfold clearOneSlot at hcl ⊢
        simp only [rename_id, AlgHom.id_apply] at hcl ⊢
        rw [hqA_fac, hqB_fac] at hcl
        exact (mul_eq_zero.mp (by linear_combination hcl)).resolve_left hd_ne
      have hdiv (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1)
          (hcl : clearOneSlot id (w3Sub 0) pA pB R = 0) :
          (pA * X (w3Sub 0) + pB) ∣ R := by
        unfold clearOneSlot at hcl; simp only [rename_id, AlgHom.id_apply] at hcl
        exact dvd_of_linear_graph_rel hpA_ne hp_cop hR (sub_eq_zero.mp hcl)
      have hunit := (coprime_topABSub h.irreducible h.fullSupport hMA_P).2.2
        (pA * X (w3Sub 0) + pB) (hdiv _ (hAdeg _) (hp_cl _ hclA)) (hdiv _ (hBdeg _) (hp_cl _ hclB))
      have hpA_no0 : w3Sub 0 ∉ pA.vars :=
        notMem_vars_of_dvd hqA_ne ⟨d, by rw [hqA_fac, mul_comm]⟩ (hq_no_y0 mA)
      have hpB_no0 : w3Sub 0 ∉ pB.vars := by
        by_cases hqB0 : qB = 0
        · have hpB0 : pB = 0 := (mul_eq_zero.mp (hqB_fac.symm.trans hqB0)).resolve_left hd_ne
          rw [hpB0, vars_0]; exact Finset.notMem_empty _
        · exact notMem_vars_of_dvd hqB0 ⟨d, by rw [hqB_fac, mul_comm]⟩ (hq_no_y0 mB)
      have hpd_ne : pderiv (w3Sub 0) (pA * X (w3Sub 0) + pB) ≠ 0 := by
        rw [map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars hpA_no0, pderiv_eq_zero_of_notMem_vars hpB_no0]
        simpa [smul_eq_mul] using hpA_ne
      have hc := eq_C_of_isUnit hunit
      rw [hc, pderiv_C] at hpd_ne
      exact hpd_ne rfl

/-! ## 3. Part 2: Pure polynomial algebra on `D` (arbitrary characteristic) -/

/-- **6-line `|nonZ| = 1` kill (arbitrary characteristic):**
If a multiaffine polynomial `G` in the 6 `w`-variables vanishes on three `S₁`-blocks of `D` and
does not depend on one of the two `w₀`-variables of the fourth block, then `G = 0`. -/
private theorem multiaffine_w_zero_of_three_blocks [Infinite K]
    {G : MvPolynomial NonTop4 K}
    (hGdeg : ∀ v : NonTop4, Cube.weight v.1 = 2 → G.degreeOf v ≤ 1)
    {a b c x y z : NonTop4}
    (hdist : a ≠ b ∧ a ≠ c ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z ∧
             b ≠ c ∧ b ≠ x ∧ b ≠ y ∧ b ≠ z ∧
             c ≠ x ∧ c ≠ y ∧ c ≠ z ∧
             x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (hdeg6 : G.degreeOf a ≤ 1 ∧ G.degreeOf b ≤ 1 ∧ G.degreeOf c ≤ 1 ∧
             G.degreeOf x ≤ 1 ∧ G.degreeOf y ≤ 1 ∧ G.degreeOf z ≤ 1)
    -- `a ∉ G.vars`, and `G` vanishes on `{x = y = z}`, `{b = c = z}`, `{a = c = y}`
    (ha : a ∉ G.vars)
    (hB0 : ∀ g : NonTop4 → K, g x = g y → g y = g z → eval g G = 0)
    (hB1 : ∀ g : NonTop4 → K, g b = g c → g c = g z → eval g G = 0)
    (hB2 : ∀ g : NonTop4 → K, g a = g c → g c = g y → eval g G = 0) :
    G = 0 := by
  -- From `hB2` and `a ∉ G.vars`, `G` vanishes whenever `g c = g y` → `(X c - X y) ∣ G`!
  have hcy_dvd : (X c - X y) ∣ G := by
    have hcl : clearOneSlot id c (1 : MvPolynomial NonTop4 K) (-X y) G = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
        one_ne_zero fun g _ ↦ ?_
      rw [eval_clearOneSlot id c 1 (-X y) hdeg6.2.2.1 g (by simp), Function.comp_id]
      simp only [map_one, map_neg, eval_X, neg_neg, div_one, one_mul]
      have h1 := hB2 (update (update g c (g y)) a (g y)) (by simp [hdist.2.1.symm])
        (by simp [hdist.2.2.2.2.2.2.2.2.2.2.1.symm, hdist.2.2.2.1.symm, hdist.2.1.symm])
      rwa [eval_update_of_notMem_vars ha] at h1
    unfold clearOneSlot at hcl; simp only [rename_id, AlgHom.id_apply] at hcl
    have h1 := dvd_of_linear_graph_rel (one_ne_zero (α := MvPolynomial NonTop4 K))
      (fun q hq _ ↦ isUnit_of_dvd_one hq) hdeg6.2.2.1 (sub_eq_zero.mp hcl)
    simpa [one_mul, sub_eq_add_neg] using h1
  obtain ⟨H, hGH⟩ := hcy_dvd
  have hcy_ne : (X c - X y : MvPolynomial NonTop4 K) ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hdist.2.2.2.2.2.2.2.2.2.2.1 (X_injective heq)
  have hH_no_c : c ∉ H.vars := by
    by_cases hG0 : G = 0
    · have hH0 : H = 0 := (mul_eq_zero.mp (hGH.symm.trans hG0)).resolve_left hcy_ne
      rw [hH0, vars_0]; exact Finset.notMem_empty _
    · have hH_ne : H ≠ 0 := fun h0 ↦ hG0 (by rw [hGH, h0, mul_zero])
      have hdeg := degreeOf_mul_eq (n := c) hcy_ne hH_ne
      rw [← hGH] at hdeg
      have hdc : (X c - X y : MvPolynomial NonTop4 K).degreeOf c = 1 := by
        apply le_antisymm
        · refine (degreeOf_sub_le c _ _).trans (max_le ?_ ?_)
          · rw [degreeOf_X_self]
          · rw [MvPolynomial.degreeOf_X_of_ne hdist.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.zero_le 1
        · have hpd : pderiv c (X c - X y : MvPolynomial NonTop4 K) ≠ 0 := by
            rw [map_sub, pderiv_X_self, pderiv_X_of_ne hdist.2.2.2.2.2.2.2.2.2.2.1.symm, sub_zero]
            exact one_ne_zero
          have hmem : c ∈ (X c - X y : MvPolynomial NonTop4 K).vars := by
            by_contra hnot; exact hpd (pderiv_eq_zero_of_notMem_vars hnot)
          exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hmem)
      rw [hdc] at hdeg
      have hH0 : H.degreeOf c = 0 := by have := hdeg6.2.2.1; omega
      exact (degreeOf_eq_zero_iff' c H).mp hH0
  have hH_no_y : y ∉ H.vars := by
    by_cases hG0 : G = 0
    · have hH0 : H = 0 := (mul_eq_zero.mp (hGH.symm.trans hG0)).resolve_left hcy_ne
      rw [hH0, vars_0]; exact Finset.notMem_empty _
    · have hH_ne : H ≠ 0 := fun h0 ↦ hG0 (by rw [hGH, h0, mul_zero])
      have hdeg := degreeOf_mul_eq (n := y) hcy_ne hH_ne
      rw [← hGH] at hdeg
      have hdy : (X c - X y : MvPolynomial NonTop4 K).degreeOf y = 1 := by
        apply le_antisymm
        · refine (degreeOf_sub_le y _ _).trans (max_le ?_ ?_)
          · rw [MvPolynomial.degreeOf_X_of_ne hdist.2.2.2.2.2.2.2.2.2.2.1.symm]; exact Nat.zero_le 1
          · rw [degreeOf_X_self]
        · have hpd : pderiv y (X c - X y : MvPolynomial NonTop4 K) ≠ 0 := by
            rw [map_sub, pderiv_X_of_ne hdist.2.2.2.2.2.2.2.2.2.2.1, pderiv_X_self, zero_sub]
            exact neg_ne_zero.mpr one_ne_zero
          have hmem : y ∈ (X c - X y : MvPolynomial NonTop4 K).vars := by
            by_contra hnot; exact hpd (pderiv_eq_zero_of_notMem_vars hnot)
          exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hmem)
      rw [hdy] at hdeg
      have hH0 : H.degreeOf y = 0 := by have := hdeg6.2.2.2.2.1; omega
      exact (degreeOf_eq_zero_iff' y H).mp hH0
  have hH_deg_x : H.degreeOf x ≤ 1 := by
    by_cases hG0 : G = 0
    · have hH0 : H = 0 := (mul_eq_zero.mp (hGH.symm.trans hG0)).resolve_left hcy_ne
      rw [hH0, degreeOf_zero]; exact Nat.zero_le 1
    · exact (degreeOf_dvd_le hG0 ⟨X c - X y, by rw [hGH, mul_comm]⟩ x).trans hdeg6.2.2.2.1
  have hH_deg_z : H.degreeOf z ≤ 1 := by
    by_cases hG0 : G = 0
    · have hH0 : H = 0 := (mul_eq_zero.mp (hGH.symm.trans hG0)).resolve_left hcy_ne
      rw [hH0, degreeOf_zero]; exact Nat.zero_le 1
    · exact (degreeOf_dvd_le hG0 ⟨X c - X y, by rw [hGH, mul_comm]⟩ z).trans hdeg6.2.2.2.2.2
  -- From `hB0` (`x = y = z`) and `y ∉ H.vars`, `(X x - X z) ∣ H`!
  have hxz_dvd : (X x - X z) ∣ H := by
    have hcl : clearOneSlot id x (1 : MvPolynomial NonTop4 K) (-X z) H = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (g := X c - X z) (sub_ne_zero.mpr fun heq ↦ hdist.2.2.2.2.2.2.2.2.2.2.2.1 (X_injective heq))
        fun g hg ↦ ?_
      rw [eval_clearOneSlot id x 1 (-X z) hH_deg_x g (by simp), Function.comp_id]
      simp only [map_one, map_neg, eval_X, neg_neg, div_one, one_mul]
      have h0 := hB0 (update (update g x (g z)) y (g z))
        (by simp [hdist.2.2.2.2.2.2.2.2.2.2.2.2.1])
        (by simp [hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm, hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm])
      rw [hGH, map_mul, map_sub, eval_X, eval_X,
        update_of_ne hdist.2.2.2.2.2.2.2.2.2.2.1, update_of_ne hdist.2.2.2.2.2.2.2.2.2.1,
        update_self, eval_update_of_notMem_vars hH_no_y] at h0
      rw [map_sub, eval_X, eval_X] at hg
      exact (mul_eq_zero.mp h0).resolve_left hg
    unfold clearOneSlot at hcl; simp only [rename_id, AlgHom.id_apply] at hcl
    have h1 := dvd_of_linear_graph_rel (one_ne_zero (α := MvPolynomial NonTop4 K))
      (fun q hq _ ↦ isUnit_of_dvd_one hq) hH_deg_x (sub_eq_zero.mp hcl)
    simpa [one_mul, sub_eq_add_neg] using h1
  obtain ⟨L, hHL⟩ := hxz_dvd
  have hxz_ne : (X x - X z : MvPolynomial NonTop4 K) ≠ 0 :=
    sub_ne_zero.mpr fun heq ↦ hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (X_injective heq)
  have hL_no_x : x ∉ L.vars := by
    by_cases hH0 : H = 0
    · have hL0 : L = 0 := (mul_eq_zero.mp (hHL.symm.trans hH0)).resolve_left hxz_ne
      rw [hL0, vars_0]; exact Finset.notMem_empty _
    · have hL_ne : L ≠ 0 := fun h0 ↦ hH0 (by rw [hHL, h0, mul_zero])
      have hdeg := degreeOf_mul_eq (n := x) hxz_ne hL_ne
      rw [← hHL] at hdeg
      have hdx : (X x - X z : MvPolynomial NonTop4 K).degreeOf x = 1 := by
        apply le_antisymm
        · refine (degreeOf_sub_le x _ _).trans (max_le ?_ ?_)
          · rw [degreeOf_X_self]
          · rw [MvPolynomial.degreeOf_X_of_ne hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact Nat.zero_le 1
        · have hpd : pderiv x (X x - X z : MvPolynomial NonTop4 K) ≠ 0 := by
            rw [map_sub, pderiv_X_self, pderiv_X_of_ne hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, sub_zero]
            exact one_ne_zero
          have hmem : x ∈ (X x - X z : MvPolynomial NonTop4 K).vars := by
            by_contra hnot; exact hpd (pderiv_eq_zero_of_notMem_vars hnot)
          exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hmem)
      rw [hdx] at hdeg
      exact (degreeOf_eq_zero_iff' x L).mp (by omega)
  have hL_no_z : z ∉ L.vars := by
    by_cases hH0 : H = 0
    · have hL0 : L = 0 := (mul_eq_zero.mp (hHL.symm.trans hH0)).resolve_left hxz_ne
      rw [hL0, vars_0]; exact Finset.notMem_empty _
    · have hL_ne : L ≠ 0 := fun h0 ↦ hH0 (by rw [hHL, h0, mul_zero])
      have hdeg := degreeOf_mul_eq (n := z) hxz_ne hL_ne
      rw [← hHL] at hdeg
      have hdz : (X x - X z : MvPolynomial NonTop4 K).degreeOf z = 1 := by
        apply le_antisymm
        · refine (degreeOf_sub_le z _ _).trans (max_le ?_ ?_)
          · rw [MvPolynomial.degreeOf_X_of_ne hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm]; exact Nat.zero_le 1
          · rw [degreeOf_X_self]
        · have hpd : pderiv z (X x - X z : MvPolynomial NonTop4 K) ≠ 0 := by
            rw [map_sub, pderiv_X_of_ne hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1, pderiv_X_self, zero_sub]
            exact neg_ne_zero.mpr one_ne_zero
          have hmem : z ∈ (X x - X z : MvPolynomial NonTop4 K).vars := by
            by_contra hnot; exact hpd (pderiv_eq_zero_of_notMem_vars hnot)
          exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hmem)
      rw [hdz] at hdeg
      exact (degreeOf_eq_zero_iff' z L).mp (by omega)
  have hL_no_c : c ∉ L.vars := by
    by_cases hH0 : H = 0
    · have hL0 : L = 0 := (mul_eq_zero.mp (hHL.symm.trans hH0)).resolve_left hxz_ne
      rw [hL0, vars_0]; exact Finset.notMem_empty _
    · exact notMem_vars_of_dvd hH0 ⟨X x - X z, by rw [hHL, mul_comm]⟩ hH_no_c
  -- From `hB1` (`b = c = z`) and `c, z ∉ L.vars`, `L = 0`!
  have hL0 : L = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (X b - X y) * (X x - X b))
      (mul_ne_zero (sub_ne_zero.mpr fun heq ↦ hdist.2.2.2.2.2.2.2.1 (X_injective heq))
        (sub_ne_zero.mpr fun heq ↦ hdist.2.2.2.2.2.2.1.symm (X_injective heq))) fun g hg ↦ ?_
    simp only [map_mul, map_sub, eval_X] at hg
    have h0 := hB1 (update (update g c (g b)) z (g b))
      (by simp [hdist.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.2.2.2.2.2.2.1, hdist.2.2.2.2.2.1])
      (by simp [hdist.2.2.2.2.2.2.2.2.2.2.2.1])
    rw [hGH, hHL, map_mul, map_mul, map_sub, map_sub, eval_X, eval_X, eval_X, eval_X,
      update_of_ne hdist.2.2.2.2.2.2.2.2.2.2.2.1, update_self,
      update_of_ne hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.2, update_of_ne hdist.2.2.2.2.2.2.2.2.2.2.1.symm,
      update_of_ne hdist.2.2.2.2.2.2.2.2.2.2.2.2.2.1, update_of_ne hdist.2.2.2.2.2.2.2.2.2.1.symm,
      update_self, eval_update_of_notMem_vars hL_no_z, eval_update_of_notMem_vars hL_no_c] at h0
    exact (mul_eq_zero.mp (mul_eq_zero.mp h0 |> (·.resolve_left (mul_ne_zero_iff.mp hg).1))).resolve_left
      (mul_ne_zero_iff.mp hg).2
  rw [hGH, hHL, hL0, mul_zero, mul_zero]

/-- **10-line General-Möbius 3-Block Diagonal-Vanishing Identity (arbitrary characteristic):**
If `mA, mB` are multiaffine in `(a, b, c)` and satisfy `mA β(t) = mB α(t)` on all three diagonals
`b = c = t`, `a = c = t`, `a = b = t`, where `α(t) = p t + q`, `β(t) = r t + s` with
`p s - q r ≠ 0`, then `mA(t, t, t) = 0` and `mB(t, t, t) = 0` identically! -/
theorem multiaffine_diag_zero_of_three_blocks_mobius
    {R : Type*} [CommRing R] [IsDomain R]
    {p q r s : R} (hdet : p * s - q * r ≠ 0)
    (A₀ Aₐ A_b A_c Aₐ_b Aₐ_c A_bc Aₐ_bc B₀ Bₐ B_b B_c Bₐ_b Bₐ_c B_bc Bₐ_bc : R)
    -- `B₁` (`b = c = t`): coeffs of `a⁰ t⁰, a⁰ t¹, a⁰ t², a⁰ t³, a¹ t⁰, a¹ t¹, a¹ t², a¹ t³`
    (h1_00 : s * A₀ = q * B₀)
    (h1_01 : r * A₀ + s * (A_b + A_c) = p * B₀ + q * (B_b + B_c))
    (h1_02 : r * (A_b + A_c) + s * A_bc = p * (B_b + B_c) + q * B_bc)
    (h1_03 : r * A_bc = p * B_bc)
    (h1_10 : s * Aₐ = q * Bₐ)
    (h1_11 : r * Aₐ + s * (Aₐ_b + Aₐ_c) = p * Bₐ + q * (Bₐ_b + Bₐ_c))
    (h1_12 : r * (Aₐ_b + Aₐ_c) + s * Aₐ_bc = p * (Bₐ_b + Bₐ_c) + q * Bₐ_bc)
    (h1_13 : r * Aₐ_bc = p * Bₐ_bc)
    -- `B₂` (`a = c = t`): needed coeffs
    (h2_02 : r * (Aₐ + A_c) + s * Aₐ_c = p * (Bₐ + B_c) + q * Bₐ_c)
    (h2_03 : r * Aₐ_c = p * Bₐ_c)
    (h2_10 : s * A_b = q * B_b)
    (h2_11 : r * A_b + s * (Aₐ_b + A_bc) = p * B_b + q * (Bₐ_b + B_bc))
    -- `B₃` (`a = b = t`): needed coeffs
    (h3_02 : r * (Aₐ + A_b) + s * Aₐ_b = p * (Bₐ + B_b) + q * Bₐ_b)
    (h3_03 : r * Aₐ_b = p * Bₐ_b)
    (h3_10 : s * A_c = q * B_c)
    (h3_11 : r * A_c + s * (Aₐ_c + A_bc) = p * B_c + q * (Bₐ_c + B_bc)) :
    A₀ = 0 ∧ Aₐ + A_b + A_c = 0 ∧ Aₐ_b + Aₐ_c + A_bc = 0 ∧ Aₐ_bc = 0 ∧
    B₀ = 0 ∧ Bₐ + B_b + B_c = 0 ∧ Bₐ_b + Bₐ_c + B_bc = 0 ∧ Bₐ_bc = 0 := by
  have hpair (u v : R) (h1 : s * u = q * v) (h2 : r * u = p * v) : u = 0 ∧ v = 0 := by
    have hu : (p * s - q * r) * u = 0 := by linear_combination p * h1 - q * h2
    have hv : (p * s - q * r) * v = 0 := by linear_combination r * h1 - s * h2
    exact ⟨(mul_eq_zero.mp hu).resolve_left hdet, (mul_eq_zero.mp hv).resolve_left hdet⟩
  have h0 : A₀ = 0 ∧ B₀ = 0 :=
    hpair A₀ B₀ h1_00 (by linear_combination h1_01 - h2_10 - h3_10)
  have h3 : Aₐ_bc = 0 ∧ Bₐ_bc = 0 :=
    hpair Aₐ_bc Bₐ_bc (by linear_combination h1_12 - h3_03 - h2_03) h1_13
  have h1 : Aₐ + A_b + A_c = 0 ∧ Bₐ + B_b + B_c = 0 :=
    hpair _ _ (by linear_combination h1_10 + h2_10 + h3_10)
      (by linear_combination h2_02 + h3_02 - h1_11)
  have h2 : Aₐ_b + Aₐ_c + A_bc = 0 ∧ Bₐ_b + Bₐ_c + B_bc = 0 :=
    hpair _ _ (by linear_combination h2_11 + h3_11 - h1_02)
      (by linear_combination h3_03 + h2_03 + h1_03)
  exact ⟨h0.1, h1.1, h2.1, h3.1, h0.2, h1.2, h2.2, h3.2⟩

set_option maxHeartbeats 2400000 in
/-- **Exact 4-Case Dichotomy for `GapLeafBetaClassAncSubcaseIINarrow K`:**
Unconditionally eliminates `MA = 0`, eliminates `Ω₆ ∣ (CA|_D, CB|_D)`, and eliminates `|nonZ| = 1`,
leaving ONLY the four explicit cases for `(mA|_D, mB|_D)`! -/
theorem classAnc_subcaseII_four_case_dichotomy [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β CA CB MA MB hS1 hS2 hS3 : MvPolynomial NonTop4 K}
    (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hα_W : α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1)
    (hβ_W : β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hQ0_dvd : (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS)
    (hCA_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topASub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    (hCB_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topBSub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB)
    (hMA_t0 : rename tripleCollapse MA =
      (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
      (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    (hCD_ne : rename diagCollapse CA ≠ 0 ∨ rename diagCollapse CB ≠ 0)
    (h5var : MA ≠ 0 → ∃ g g' mA mB : MvPolynomial NonTop4 K,
      g ≠ 0 ∧ g' ≠ 0 ∧ mA ≠ 0 ∧
      MA = g * mA ∧ MB = g * mB ∧
      CA = g' * rename tripleCollapse mA ∧ CB = g' * rename tripleCollapse mB ∧
      (∀ q, q ∣ mA → q ∣ mB → IsUnit q) ∧
      mA.vars ⊆ fiveSurvivingVars ∧ mB.vars ⊆ fiveSurvivingVars ∧
      (∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1) ∧
      rename s1Collapse4 g' = 0 ∧ rename diagCollapse g' ≠ 0)
    (hS1A : rename s1Collapse1 (topASub P) = hS1 * rename swapW12W02Equiv α)
    (hS1B : rename s1Collapse1 (topBSub P) = hS1 * rename swapW12W02Equiv β)
    (hS2A : rename s1Collapse2 (topASub P) = hS2 * rename swapW12W01Equiv α)
    (hS2B : rename s1Collapse2 (topBSub P) = hS2 * rename swapW12W01Equiv β)
    (hS3A : rename s1Collapse3 (topASub P) = hS3 * rename swapW12W01Equiv α)
    (hS3B : rename s1Collapse3 (topBSub P) = hS3 * rename swapW12W01Equiv β) :
    ∃ g g' mA mB : MvPolynomial NonTop4 K,
      MA ≠ 0 ∧ g ≠ 0 ∧ g' ≠ 0 ∧ mA ≠ 0 ∧
      MA = g * mA ∧ MB = g * mB ∧
      CA = g' * rename tripleCollapse mA ∧ CB = g' * rename tripleCollapse mB ∧
      (∀ q, q ∣ mA → q ∣ mB → IsUnit q) ∧
      mA.vars ⊆ fiveSurvivingVars ∧ mB.vars ⊆ fiveSurvivingVars ∧
      (∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1) ∧
      rename s1Collapse4 g' = 0 ∧ rename diagCollapse g' ≠ 0 ∧
      ( -- Case 1: `F|_D = μ(w₀₁)` (`w₀₁` alive)
        (rename diagCollapse mA * rename swapW12W01Equiv β =
          rename diagCollapse mB * rename swapW12W01Equiv α) ∨
        -- Case 2: `F|_D = μ(w₀₂)` (`w₀₂` alive)
        (rename diagCollapse mA * rename swapW12W02Equiv β =
          rename diagCollapse mB * rename swapW12W02Equiv α) ∨
        -- Case 3: `F|_D = μ(w₀₃)` (`w₀₃` alive)
        (rename diagCollapse mA * rename (Equiv.swap (w2Sub 1 2 (by decide)) (w2Sub 0 3 (by decide))) β =
          rename diagCollapse mB * rename (Equiv.swap (w2Sub 1 2 (by decide)) (w2Sub 0 3 (by decide))) α) ∨
        -- Case 4: 3-block cross-ratio (`mA|_D(U,t,t,t) = mB|_D(U,t,t,t) = 0`, `B₃` nonzero, `w₀₂` or `w₀₃` alive)
        ((∀ g : NonTop4 → K, g (w2Sub 0 1 (by decide)) = g (w2Sub 0 2 (by decide)) →
            g (w2Sub 0 2 (by decide)) = g (w2Sub 0 3 (by decide)) →
            eval g (rename diagCollapse mA) = 0 ∧ eval g (rename diagCollapse mB) = 0) ∧
         (∃ g : NonTop4 → K, g (w2Sub 0 1 (by decide)) = g (w2Sub 0 2 (by decide)) ∧
            (eval g (rename diagCollapse mA) ≠ 0 ∨ eval g (rename diagCollapse mB) ≠ 0)) ∧
         (∀ g : NonTop4 → K, g (w2Sub 0 1 (by decide)) = g (w2Sub 0 2 (by decide)) →
            eval g (rename diagCollapse mA) * eval g (rename swapW12W01Equiv β) =
              eval g (rename diagCollapse mB) * eval g (rename swapW12W01Equiv α)) ∧
         (pderiv (w2Sub 0 2 (by decide)) MA * MB - MA * pderiv (w2Sub 0 2 (by decide)) MB ≠ 0 ∨
          pderiv (w2Sub 0 3 (by decide)) MA * MB - MA * pderiv (w2Sub 0 3 (by decide)) MB ≠ 0))) := by
  have hMA_P := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA_P w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA_P v
  obtain ⟨hC_deg, hC_no6⟩ :=
    clearRatProf_aux_degreeOf_CA h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq hCA_eq hCB_eq
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  have hα₀_ne : α₀ ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hα₀_sub : α₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hu)
    subst huW; decide
  have hβ₀_sub : β₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hu)
    subst huW; decide
  have hQne (σ : NonTop4) (hσ : σ ≠ w1Sub 1) : α₀ * X σ + β₀ ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv σ) h0
    rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ (Finset.mem_singleton.mp (hα₀_sub h'))),
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ (Finset.mem_singleton.mp (hβ₀_sub h')))] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    exact hα₀_ne hpd
  have hQ123_ne : (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hQne _ (by decide)) (hQne _ (by decide))) (hQne _ (by decide))
  -- Helper: on `B₀`, `CA = CB = 0` (from `Q₀ ∣ hS`), and on `B₁, B₂, B₃`, `CA · β(t) = CB · α(t)`!
  have hC_B0 (x₀ x₁ t w3 w4 w5 : K) (y : Fin 4 → K) :
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) CA = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) CB = 0 := by
    -- `s1Collapse4` kills `CA, CB` because `Q₀ ∣ hS`
    have hcl_s1 (R C_R f : MvPolynomial NonTop4 K) (hRdeg : R.degreeOf (w3Sub 0) ≤ 1)
        (hf0 : w3Sub 0 ∉ f.vars) (hReq : rename s1Collapse4 R = hS * f)
        (hCeq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) =
          (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R) :
        rename s1Collapse4 C_R = 0 := by
      have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
      have hs1_deg : (rename s1Collapse4 (topASub P)).degreeOf (w3Sub 0) ≤ 1 := by
        have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub P) (w3Sub 0) (by decide)
        have hfix : s1Collapse4 (w3Sub 0) = w3Sub 0 := by decide
        rw [hfix] at h1; exact h1.trans (hAdeg _)
      have hhS_deg : hS.degreeOf (w3Sub 0) ≤ 1 :=
        (degreeOf_dvd_le hAS ⟨α, hAeq⟩ (w3Sub 0)).trans hs1_deg
      have hH₀_zero : clearOneSlot id (w3Sub 0) α₀ β₀ hS = 0 := by
        obtain ⟨q, hq⟩ := hQ0_dvd
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα₀_ne fun g hg ↦ ?_
        rw [eval_clearOneSlot id (w3Sub 0) α₀ β₀ hhS_deg g hg, Function.comp_id, hq,
          map_mul, map_add, map_mul, eval_X, update_self,
          eval_update_of_notMem_vars (fun h' ↦ absurd (hα₀_sub h') (by decide)),
          eval_update_of_notMem_vars (fun h' ↦ absurd (hβ₀_sub h') (by decide))]
        have h0 : eval g α₀ * (-eval g β₀ / eval g α₀) + eval g β₀ = 0 := by field_simp [hg]; ring
        rw [h0, zero_mul, mul_zero]
      have hs1_α₀ : rename s1Collapse4 α₀ = α₀ := by
        have h1 : rename s1Collapse4 α₀ = rename id α₀ :=
          rename_eq_of_eq_on_vars fun v hv ↦ by
            have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hα₀_sub hv)
            subst hv1; decide
        rwa [rename_id, AlgHom.id_apply] at h1
      have hs1_β₀ : rename s1Collapse4 β₀ = β₀ := by
        have h1 : rename s1Collapse4 β₀ = rename id β₀ :=
          rename_eq_of_eq_on_vars fun v hv ↦ by
            have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hβ₀_sub hv)
            subst hv1; decide
        rwa [rename_id, AlgHom.id_apply] at h1
      have h1 := congrArg (rename s1Collapse4) hCeq
      have hrc : rename s1Collapse4 (clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R)) =
          clearOneSlot s1Collapse4 (w3Sub 0) (rename s1Collapse4 α₀) (rename s1Collapse4 β₀)
            (rename tripleCollapse R) := by
        unfold clearOneSlot; simp only [map_sub, map_mul, rename_rename, Function.comp_id]
      rw [hrc, hs1_α₀, hs1_β₀] at h1
      have hcomp := clearOneSlot_comp_coll s1Collapse4 id (w3Sub 0) (by decide) α₀ β₀
        (rename tripleCollapse R)
      rw [Function.id_comp, rename_rename,
        (funext (by decide) : s1Collapse4 ∘ tripleCollapse = s1Collapse4), hReq] at hcomp
      have hmr : clearOneSlot id (w3Sub 0) α₀ β₀ (hS * f) = clearOneSlot id (w3Sub 0) α₀ β₀ hS * f := by
        have hae : aeval (fun w ↦ if w = w3Sub 0 then (0 : MvPolynomial NonTop4 K) else X w) f = f := by
          have ha : aeval (X : NonTop4 → MvPolynomial NonTop4 K) f = f := by simp
          conv_rhs => rw [← ha]
          refine aeval_eq_of_eq_on_vars fun w hw ↦ ?_
          have hne : w ≠ w3Sub 0 := fun e ↦ hf0 (e ▸ hw); simp [hne]
        unfold clearOneSlot
        simp only [rename_id, AlgHom.id_apply, map_mul, hae, Derivation.leibniz,
          pderiv_eq_zero_of_notMem_vars hf0, smul_eq_mul, mul_zero, zero_add]; ring
      rw [hmr, hH₀_zero, zero_mul] at hcomp
      rw [hcomp] at h1
      simp only [map_mul, map_add, rename_X, hs1_α₀, hs1_β₀,
        (by decide : s1Collapse4 (w3Sub 1) = w3Sub 1),
        (by decide : s1Collapse4 (w3Sub 2) = w3Sub 2),
        (by decide : s1Collapse4 (w3Sub 3) = w3Sub 3)] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hQ123_ne
    have hCAs1 := hcl_s1 (topASub P) CA α (hAdeg _) (fun h' ↦ absurd (hα_subW h') (by decide)) hAeq hCA_eq
    have hCBs1 := hcl_s1 (topBSub P) CB β (hBdeg _) (fun h' ↦ absurd (hβ_subW h') (by decide)) hBeq hCB_eq
    let g := w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y
    have hg : g ∘ s1Collapse4 = g := by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ s1Collapse4 u = u) ∨
          (Cube.weight u.1 = 1 ∧ Cube.weight (s1Collapse4 u).1 = 1) ∨
          (Cube.weight u.1 = 2 ∧
            ((lagW2Idx u.1 ≤ 2 ∧ Cube.weight (s1Collapse4 u).1 = 2 ∧ lagW2Idx (s1Collapse4 u).1 ≤ 2) ∨
             s1Collapse4 u = u)) ∨
          (Cube.weight u.1 = 3 ∧ s1Collapse4 u = u) := by decide
      rcases hcase u with ⟨_, hs⟩ | ⟨hw1, hws⟩ | ⟨hw2, hc2⟩ | ⟨_, hs⟩
      · simp [comp_apply, hs]
      · simp [comp_apply, g, w1DiagProfile, hw1, hws]
      · rcases hc2 with ⟨hle1, hws, hle2⟩ | hs
        · simp only [comp_apply, g, w1DiagProfile, hw2, hws,
            show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte]
          have hval (i : Fin 6) (hi : i ≤ 2) : (![t, t, t, w3, w4, w5] : Fin 6 → K) i = t := by
            fin_cases i <;> simp_all
          rw [hval _ hle1, hval _ hle2]
        · simp [comp_apply, hs]
      · simp [comp_apply, hs]
    exact ⟨by have := congrArg (MvPolynomial.eval g) hCAs1; rwa [map_zero, eval_rename, hg] at this,
           by have := congrArg (MvPolynomial.eval g) hCBs1; rwa [map_zero, eval_rename, hg] at this⟩
  -- Helper: on `B₁, B₂, B₃`, `CA · β(t) = CB · α(t)`!
  -- Let `α_t(t), β_t(t)` be the evaluations of `α, β` at `w2Sub 1 2 ↦ t`
  let αVal (t : K) : K := eval (fun _ ↦ t) α
  let βVal (t : K) : K := eval (fun _ ↦ t) β
  have hC_prop_block (s1c : NonTop4 → NonTop4) (sw : NonTop4 ≃ NonTop4) (hSi : MvPolynomial NonTop4 K)
      (hSiA : rename s1c (topASub P) = hSi * rename sw α)
      (hSiB : rename s1c (topBSub P) = hSi * rename sw β)
      (hsw_W : sw (w2Sub 1 2 (by decide)) ≠ w3Sub 0)
      (w : K → K → K → K → Fin 6 → K)
      (hg_s1c : ∀ x₀ x₁ t a b c y, w1DiagProfile x₀ x₁ (w t a b c) y ∘ s1c =
        w1DiagProfile x₀ x₁ (w t a b c) y)
      (hg_sw : ∀ x₀ x₁ t a b c y, w1DiagProfile x₀ x₁ (w t a b c) y (sw (w2Sub 1 2 (by decide))) = t) :
      ∀ x₀ x₁ t a b c y,
        eval (w1DiagProfile x₀ x₁ (w t a b c) y) CA * βVal t =
          eval (w1DiagProfile x₀ x₁ (w t a b c) y) CB * αVal t := by
    -- Express `CA · β(sw W) - CB · α(sw W)` at `w1DiagProfile x₀ x₁ (w t a b c) y`!
    -- At fixed `(x₀, t, a, b, c)`, vary `x₁` and `y` on the open set `α(x₁) ≠ 0, Q₁, Q₂, Q₃ ≠ 0`!
    -- Even better: for fixed `x₀, t, a, b, c`, view `x₁ ↦ eval (w1DiagProfile x₀ x₁ (w t a b c) (fun _ ↦ 0)) ...`
    -- as a univariate polynomial in `x₁`!
    intro x₀ x₁ t a b c y
    -- Since `y₀..y₃ ∉ CA.vars, CB.vars`, value is independent of `y`!
    have hC_indep_y (F : MvPolynomial NonTop4 K) (hF : ∀ v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4), v ∉ F.vars)
        (x₁' : K) (y₁ y₂ : Fin 4 → K) :
        eval (w1DiagProfile x₀ x₁' (w t a b c) y₁) F = eval (w1DiagProfile x₀ x₁' (w t a b c) y₂) F := by
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hnw3 : Cube.weight v.1 ≠ 3 := by
        intro hw3
        have hv3 : v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) :=
          (by decide : ∀ v : NonTop4, Cube.weight v.1 = 3 →
            v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4)) v hw3
        exact hF v hv3 hv
      dsimp only [w1DiagProfile]
      have h012 : Cube.weight v.1 = 0 ∨ Cube.weight v.1 = 1 ∨ Cube.weight v.1 = 2 :=
        (by decide : ∀ v : NonTop4, Cube.weight v.1 ≠ 3 →
          Cube.weight v.1 = 0 ∨ Cube.weight v.1 = 1 ∨ Cube.weight v.1 = 2) v hnw3
      rcases h012 with hw0 | hw1 | hw2
      · simp [hw0]
      · simp [hw1]
      · simp [hw2]
    -- Show equality holds for ALL `x₁'` with `αVal x₁' ≠ 0`, then use polynomial identity in `x₁'`!
    have hpt (x₁' : K) (hαx : αVal x₁' ≠ 0) :
        eval (w1DiagProfile x₀ x₁' (w t a b c) y) CA * βVal t =
          eval (w1DiagProfile x₀ x₁' (w t a b c) y) CB * αVal t := by
      -- Pick `y'` avoiding `-βVal x₁' / αVal x₁'`
      obtain ⟨y', hy'⟩ : ∃ y' : K, αVal x₁' * y' + βVal x₁' ≠ 0 := by
        by_cases h0 : βVal x₁' = 0
        · exact ⟨1, by rw [h0, add_zero, mul_one]; exact hαx⟩
        · exact ⟨0, by rw [mul_zero, zero_add]; exact h0⟩
      let g := w1DiagProfile x₀ x₁' (w t a b c) (fun _ ↦ y')
      have hαg : eval g α₀ = αVal x₁' := by
        dsimp only [α₀, αVal]; rw [eval_rename]
        refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
        have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
        subst hvW
        have hs : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
        have hw1 : Cube.weight (w1Sub 1).1 = 1 := by decide
        simp [comp_apply, hs, g, w1DiagProfile, hw1]
      have hβg : eval g β₀ = βVal x₁' := by
        dsimp only [β₀, βVal]; rw [eval_rename]
        refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
        have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
        subst hvW
        have hs : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
        have hw1 : Cube.weight (w1Sub 1).1 = 1 := by decide
        simp [comp_apply, hs, g, w1DiagProfile, hw1]
      have htr_g : g ∘ tripleCollapse = g := by
        funext u
        have hcase : ∀ u : NonTop4,
            (Cube.weight u.1 = 1 ∧ Cube.weight (tripleCollapse u).1 = 1) ∨
            tripleCollapse u = u := by decide
        rcases hcase u with ⟨hw1, hwt⟩ | heq
        · simp [comp_apply, g, w1DiagProfile, hw1, hwt]
        · simp [comp_apply, heq]
      have hRtr (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
          (rename tripleCollapse R).degreeOf (w3Sub 0) ≤ 1 := by
        have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse R (w3Sub 0) (by decide)
        have hfix : tripleCollapse (w3Sub 0) = w3Sub 0 := by decide
        rw [hfix] at h1; exact h1.trans hR
      -- Evaluate `hCA_eq` and `hCB_eq` at `g`
      have hevA := congrArg (MvPolynomial.eval g) hCA_eq
      rw [eval_clearOneSlot id (w3Sub 0) α₀ β₀ (hRtr _ (hAdeg _)) g (hαg.symm ▸ hαx),
        Function.comp_id, eval_rename (p := topASub P)] at hevA
      have hevB := congrArg (MvPolynomial.eval g) hCB_eq
      rw [eval_clearOneSlot id (w3Sub 0) α₀ β₀ (hRtr _ (hBdeg _)) g (hαg.symm ▸ hαx),
        Function.comp_id, eval_rename (p := topBSub P)] at hevB
      set g0 := update g (w3Sub 0) (-eval g β₀ / eval g α₀)
      have htr_g0 : g0 ∘ tripleCollapse = g0 := by
        funext u
        by_cases hu : u = w3Sub 0
        · subst hu; simp [comp_apply, (by decide : tripleCollapse (w3Sub 0) = w3Sub 0)]
        · have htu : tripleCollapse u ≠ w3Sub 0 :=
            (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → tripleCollapse u ≠ w3Sub 0) u hu
          simp only [comp_apply, g0, update_of_ne hu, update_of_ne htu]
          exact congrFun htr_g u
      have hs1c_g0 : g0 ∘ s1c = g0 := by
        have hg0_prof : g0 = w1DiagProfile x₀ x₁' (w t a b c)
            (update (fun _ ↦ y') 0 (-eval g β₀ / eval g α₀)) := by
          funext u
          by_cases hu : u = w3Sub 0
          · subst hu
            have hw3 : Cube.weight (w3Sub 0).1 = 3 := by decide
            have hi0 : lagW3Idx (w3Sub 0).1 = 0 := by decide
            simp [g0, w1DiagProfile, hw3, hi0]
          · dsimp only [g0]; rw [update_of_ne hu]
            dsimp only [g, w1DiagProfile]
            split_ifs with h0 h1 h2
            · rfl
            · rfl
            · rfl
            · have hi : lagW3Idx u.1 ≠ 0 := by
                have hw3 : Cube.weight u.1 = 3 :=
                  (by decide : ∀ u : NonTop4, Cube.weight u.1 ≠ 0 → Cube.weight u.1 ≠ 1 →
                    Cube.weight u.1 ≠ 2 → Cube.weight u.1 = 3) u h0 h1 h2
                exact (by decide : ∀ u : NonTop4, Cube.weight u.1 = 3 → u ≠ w3Sub 0 →
                  lagW3Idx u.1 ≠ 0) u hw3 hu
              rw [update_of_ne hi]
        rw [hg0_prof]; exact hg_s1c x₀ x₁' t a b c _
      rw [htr_g0] at hevA hevB
      -- On `g0`, `A(g0) · βVal t = B(g0) · αVal t` from `hSiA, hSiB`!
      have hcr_g0 : eval g0 (topASub P) * βVal t = eval g0 (topBSub P) * αVal t := by
        have hA0 := congrArg (MvPolynomial.eval g0) hSiA
        have hB0 := congrArg (MvPolynomial.eval g0) hSiB
        rw [eval_rename, hs1c_g0, map_mul] at hA0 hB0
        have hαsw : eval g0 (rename sw α) = αVal t := by
          dsimp only [αVal]; rw [eval_rename]
          refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
          have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
          subst hvW
          rw [comp_apply]; dsimp only [g0]; rw [update_of_ne hsw_W]; exact hg_sw x₀ x₁' t a b c _
        have hβsw : eval g0 (rename sw β) = βVal t := by
          dsimp only [βVal]; rw [eval_rename]
          refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
          have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
          subst hvW
          rw [comp_apply]; dsimp only [g0]; rw [update_of_ne hsw_W]; exact hg_sw x₀ x₁' t a b c _
        rw [hαsw] at hA0; rw [hβsw] at hB0
        rw [hA0, hB0]; ring
      -- Cancel `αVal x₁' ≠ 0` and `(αVal x₁' * y' + βVal x₁')^3 ≠ 0`!
      have hQ123g : eval g ((α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀)) ≠ 0 := by
        simp only [map_mul, map_add, eval_X, hαg, hβg]
        have hy1 : g (w3Sub 1) = y' := by
          have hw : Cube.weight (w3Sub 1).1 = 3 := by decide
          simp [g, w1DiagProfile, hw]
        have hy2 : g (w3Sub 2) = y' := by
          have hw : Cube.weight (w3Sub 2).1 = 3 := by decide
          simp [g, w1DiagProfile, hw]
        have hy3 : g (w3Sub 3) = y' := by
          have hw : Cube.weight (w3Sub 3).1 = 3 := by decide
          simp [g, w1DiagProfile, hw]
        rw [hy1, hy2, hy3]; exact mul_ne_zero (mul_ne_zero hy' hy') hy'
      rw [map_mul] at hevA hevB
      have hCg : eval g CA * βVal t = eval g CB * αVal t := by
        refine mul_left_cancel₀ hQ123g ?_
        have hmul : eval g α₀ * (eval g0 (topASub P) * βVal t - eval g0 (topBSub P) * αVal t) = 0 := by
          rw [hcr_g0, sub_self, mul_zero]
        linear_combination βVal t * hevA.symm - αVal t * hevB.symm + hmul
      rw [hC_indep_y CA (fun v hv ↦ (hC_no6 v (by revert v hv; decide)).1) x₁' y (fun _ ↦ y'),
          hC_indep_y CB (fun v hv ↦ (hC_no6 v (by revert v hv; decide)).2) x₁' y (fun _ ↦ y')]
      exact hCg
    -- Lift from `αVal x₁' ≠ 0` to ALL `x₁` via univariate polynomial vanishing on infinite set!
    let P_x1 : Polynomial K :=
      Polynomial.C (βVal t) * aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 0 then Polynomial.C x₀
        else if Cube.weight v.1 = 1 then Polynomial.X
        else if Cube.weight v.1 = 2 then Polynomial.C (w t a b c (lagW2Idx v.1))
        else Polynomial.C (y (lagW3Idx v.1))) CA -
      Polynomial.C (αVal t) * aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 0 then Polynomial.C x₀
        else if Cube.weight v.1 = 1 then Polynomial.X
        else if Cube.weight v.1 = 2 then Polynomial.C (w t a b c (lagW2Idx v.1))
        else Polynomial.C (y (lagW3Idx v.1))) CB
    have hP_eval (x₁' : K) : P_x1.eval x₁' =
        eval (w1DiagProfile x₀ x₁' (w t a b c) y) CA * βVal t -
          eval (w1DiagProfile x₀ x₁' (w t a b c) y) CB * αVal t := by
      have hevF (F : MvPolynomial NonTop4 K) :
          (aeval (fun v : NonTop4 ↦
            if Cube.weight v.1 = 0 then Polynomial.C x₀
            else if Cube.weight v.1 = 1 then Polynomial.X
            else if Cube.weight v.1 = 2 then Polynomial.C (w t a b c (lagW2Idx v.1))
            else Polynomial.C (y (lagW3Idx v.1))) F).eval x₁' =
          eval (w1DiagProfile x₀ x₁' (w t a b c) y) F := by
        rw [eval_poly_aeval]
        refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun v ↦ ?_)
        dsimp only [w1DiagProfile]
        split_ifs <;> simp
      dsimp only [P_x1]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hevF]
      ring
    -- `αVal` has at most finitely many zeros (since `α ≠ 0` and `α.vars ⊆ {w2Sub 1 2}`)
    let αPoly : Polynomial K := aeval (fun _ : NonTop4 ↦ Polynomial.X) α
    have hαPoly_ev (x₁' : K) : αPoly.eval x₁' = αVal x₁' := by
      dsimp only [αPoly, αVal]
      rw [eval_poly_aeval]
      refine congrArg (fun g ↦ MvPolynomial.eval g α) (funext fun v ↦ by simp)
    have hαPoly_ne : αPoly ≠ 0 := by
      intro h0
      obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα
      have hev := congrArg (Polynomial.eval (p (w2Sub 1 2 (by decide)))) h0
      rw [Polynomial.eval_zero, hαPoly_ev] at hev
      apply hp; rw [← hev]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      rw [Finset.mem_singleton.mp (hα_subW hv)]
    have hinf : {x₁' : K | αVal x₁' ≠ 0}.Infinite := by
      classical
      have hfin : {x₁' : K | αVal x₁' = 0}.Finite := by
        refine (αPoly.roots.toFinset.finite_toSet).subset fun x₁' hx ↦ ?_
        rw [Set.mem_setOf_eq, ← hαPoly_ev] at hx
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hαPoly_ne).mpr hx)
      exact hfin.infinite_compl
    have hP0 : P_x1 = 0 := Polynomial.eq_zero_of_infinite_isRoot P_x1
      (hinf.mono fun x₁' hx ↦ by show P_x1.eval x₁' = 0; rw [hP_eval]; exact sub_eq_zero.mpr (hpt x₁' hx))
    have := congrArg (Polynomial.eval x₁) hP0
    rw [Polynomial.eval_zero, hP_eval] at this
    exact sub_eq_zero.mp this
  -- Apply `hC_prop_block` to `B₁, B₂, B₃`!
  have hC_B1 := hC_prop_block s1Collapse1 swapW12W02Equiv hS1 hS1A hS1B (by decide)
    (fun t w1 w2 w5 ↦ ![t, w1, w2, t, t, w5])
    (fun x₀ x₁ t w1 w2 w5 y ↦ by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ s1Collapse1 u = u) ∨
          (Cube.weight u.1 = 1 ∧ Cube.weight (s1Collapse1 u).1 = 1) ∨
          (Cube.weight u.1 = 2 ∧
            (((lagW2Idx u.1 = 0 ∨ lagW2Idx u.1 = 3 ∨ lagW2Idx u.1 = 4) ∧
              Cube.weight (s1Collapse1 u).1 = 2 ∧
              (lagW2Idx (s1Collapse1 u).1 = 0 ∨ lagW2Idx (s1Collapse1 u).1 = 3 ∨
                lagW2Idx (s1Collapse1 u).1 = 4)) ∨ s1Collapse1 u = u)) ∨
          (Cube.weight u.1 = 3 ∧ s1Collapse1 u = u) := by decide
      rcases hcase u with ⟨_, hs⟩ | ⟨hw1, hws⟩ | ⟨hw2, hc2⟩ | ⟨_, hs⟩
      · simp [comp_apply, hs]
      · simp [comp_apply, w1DiagProfile, hw1, hws]
      · rcases hc2 with ⟨h1, hws, h2⟩ | hs
        · simp only [comp_apply, w1DiagProfile, hw2, hws,
            show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte]
          have hval (i : Fin 6) (hi : i = 0 ∨ i = 3 ∨ i = 4) :
              (![t, w1, w2, t, t, w5] : Fin 6 → K) i = t := by rcases hi with rfl | rfl | rfl <;> rfl
          rw [hval _ h1, hval _ h2]
        · simp [comp_apply, hs]
      · simp [comp_apply, hs])
    (fun x₀ x₁ t w1 w2 w5 y ↦ by
      have hs : swapW12W02Equiv (w2Sub 1 2 (by decide)) = w2Sub 0 2 (by decide) := by decide
      have hw : Cube.weight (w2Sub 0 2 (by decide)).1 = 2 := by decide
      have hi : lagW2Idx (w2Sub 0 2 (by decide)).1 = 4 := by decide
      simp [hs, w1DiagProfile, hw, hi])
  have hC_B2 := hC_prop_block s1Collapse2 swapW12W01Equiv hS2 hS2A hS2B (by decide)
    (fun t w0 w2 w4 ↦ ![w0, t, w2, t, w4, t])
    (fun x₀ x₁ t w0 w2 w4 y ↦ by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ s1Collapse2 u = u) ∨
          (Cube.weight u.1 = 1 ∧ Cube.weight (s1Collapse2 u).1 = 1) ∨
          (Cube.weight u.1 = 2 ∧
            (((lagW2Idx u.1 = 1 ∨ lagW2Idx u.1 = 3 ∨ lagW2Idx u.1 = 5) ∧
              Cube.weight (s1Collapse2 u).1 = 2 ∧
              (lagW2Idx (s1Collapse2 u).1 = 1 ∨ lagW2Idx (s1Collapse2 u).1 = 3 ∨
                lagW2Idx (s1Collapse2 u).1 = 5)) ∨ s1Collapse2 u = u)) ∨
          (Cube.weight u.1 = 3 ∧ s1Collapse2 u = u) := by decide
      rcases hcase u with ⟨_, hs⟩ | ⟨hw1, hws⟩ | ⟨hw2, hc2⟩ | ⟨_, hs⟩
      · simp [comp_apply, hs]
      · simp [comp_apply, w1DiagProfile, hw1, hws]
      · rcases hc2 with ⟨h1, hws, h2⟩ | hs
        · simp only [comp_apply, w1DiagProfile, hw2, hws,
            show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte]
          have hval (i : Fin 6) (hi : i = 1 ∨ i = 3 ∨ i = 5) :
              (![w0, t, w2, t, w4, t] : Fin 6 → K) i = t := by rcases hi with rfl | rfl | rfl <;> rfl
          rw [hval _ h1, hval _ h2]
        · simp [comp_apply, hs]
      · simp [comp_apply, hs])
    (fun x₀ x₁ t w0 w2 w4 y ↦ by
      have hs : swapW12W01Equiv (w2Sub 1 2 (by decide)) = w2Sub 0 1 (by decide) := by decide
      have hw : Cube.weight (w2Sub 0 1 (by decide)).1 = 2 := by decide
      have hi : lagW2Idx (w2Sub 0 1 (by decide)).1 = 5 := by decide
      simp [hs, w1DiagProfile, hw, hi])
  have hC_B3 := hC_prop_block s1Collapse3 swapW12W01Equiv hS3 hS3A hS3B (by decide)
    (fun t w0 w1 w3 ↦ ![w0, w1, t, w3, t, t])
    (fun x₀ x₁ t w0 w1 w3 y ↦ by
      funext u
      have hcase : ∀ u : NonTop4,
          (Cube.weight u.1 = 0 ∧ s1Collapse3 u = u) ∨
          (Cube.weight u.1 = 1 ∧ Cube.weight (s1Collapse3 u).1 = 1) ∨
          (Cube.weight u.1 = 2 ∧
            (((lagW2Idx u.1 = 2 ∨ lagW2Idx u.1 = 4 ∨ lagW2Idx u.1 = 5) ∧
              Cube.weight (s1Collapse3 u).1 = 2 ∧
              (lagW2Idx (s1Collapse3 u).1 = 2 ∨ lagW2Idx (s1Collapse3 u).1 = 4 ∨
                lagW2Idx (s1Collapse3 u).1 = 5)) ∨ s1Collapse3 u = u)) ∨
          (Cube.weight u.1 = 3 ∧ s1Collapse3 u = u) := by decide
      rcases hcase u with ⟨_, hs⟩ | ⟨hw1, hws⟩ | ⟨hw2, hc2⟩ | ⟨_, hs⟩
      · simp [comp_apply, hs]
      · simp [comp_apply, w1DiagProfile, hw1, hws]
      · rcases hc2 with ⟨h1, hws, h2⟩ | hs
        · simp only [comp_apply, w1DiagProfile, hw2, hws,
            show ¬ (2 = 0) by decide, show ¬ (2 = 1) by decide, ↓reduceIte]
          have hval (i : Fin 6) (hi : i = 2 ∨ i = 4 ∨ i = 5) :
              (![w0, w1, t, w3, t, t] : Fin 6 → K) i = t := by rcases hi with rfl | rfl | rfl <;> rfl
          rw [hval _ h1, hval _ h2]
        · simp [comp_apply, hs]
      · simp [comp_apply, hs])
    (fun x₀ x₁ t w0 w1 w3 y ↦ by
      have hs : swapW12W01Equiv (w2Sub 1 2 (by decide)) = w2Sub 0 1 (by decide) := by decide
      have hw : Cube.weight (w2Sub 0 1 (by decide)).1 = 2 := by decide
      have hi : lagW2Idx (w2Sub 0 1 (by decide)).1 = 5 := by decide
      simp [hs, w1DiagProfile, hw, hi])
  -- Extract explicit Möbius coefficients `α = p W + q`, `β = r W + s` with `p s - q r ≠ 0`
  set wW : NonTop4 := w2Sub 1 2 (by decide)
  have hconst_of_vars_empty (F : MvPolynomial NonTop4 K) (hF : F.vars = ∅) :
      F = C (eval (fun _ ↦ 0) F) := sub_eq_zero.mp <|
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ by
        rw [map_sub, eval_C, eval_eq_of_eq_on_vars (fun v hv ↦ by simp [hF] at hv), sub_self]
  set p : K := eval (fun _ ↦ 0) (pderiv wW α)
  set q : K := eval (fun _ ↦ 0) (evalZeroVar wW α)
  set r : K := eval (fun _ ↦ 0) (pderiv wW β)
  set s : K := eval (fun _ ↦ 0) (evalZeroVar wW β)
  have hα_lin : α = C p * X wW + C q := by
    have hpd_e : (pderiv wW α).vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have hvW : v = wW := Finset.mem_singleton.mp (hα_subW (vars_pderiv_subset wW α hv))
      exact notMem_vars_pderiv_of_degreeOf_le_one hα_W (hvW ▸ hv)
    have hz_e : (evalZeroVar wW α).vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have hvW : v = wW := Finset.mem_singleton.mp (hα_subW (vars_evalZeroVar_subset wW α hv))
      exact notMem_vars_evalZeroVar wW α (hvW ▸ hv)
    have hdec := eq_X_mul_pderiv_add_evalZeroVar hα_W
    rw [hconst_of_vars_empty _ hpd_e, hconst_of_vars_empty _ hz_e, mul_comm] at hdec
    exact hdec
  have hβ_lin : β = C r * X wW + C s := by
    have hpd_e : (pderiv wW β).vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have hvW : v = wW := Finset.mem_singleton.mp (hβ_subW (vars_pderiv_subset wW β hv))
      exact notMem_vars_pderiv_of_degreeOf_le_one hβ_W (hvW ▸ hv)
    have hz_e : (evalZeroVar wW β).vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have hvW : v = wW := Finset.mem_singleton.mp (hβ_subW (vars_evalZeroVar_subset wW β hv))
      exact notMem_vars_evalZeroVar wW β (hvW ▸ hv)
    have hdec := eq_X_mul_pderiv_add_evalZeroVar hβ_W
    rw [hconst_of_vars_empty _ hpd_e, hconst_of_vars_empty _ hz_e, mul_comm] at hdec
    exact hdec
  have hαVal_eq (t : K) : αVal t = p * t + q := by
    dsimp only [αVal]; rw [hα_lin]; simp
  have hβVal_eq (t : K) : βVal t = r * t + s := by
    dsimp only [βVal]; rw [hβ_lin]; simp
  have hdet : p * s - q * r ≠ 0 := by
    intro h0
    have hps : p * s = q * r := sub_eq_zero.mp h0
    have hpr : p ≠ 0 ∨ r ≠ 0 := by
      rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
      · left; intro hp0
        rw [hα_lin, hp0, map_zero, zero_mul, zero_add, vars_C] at hv
        exact Finset.notMem_empty _ hv
      · right; intro hr0
        rw [hβ_lin, hr0, map_zero, zero_mul, zero_add, vars_C] at hv
        exact Finset.notMem_empty _ hv
    rcases hpr with hp | hr
    · have hdiv : α ∣ β := ⟨C (p⁻¹ * r), by
        rw [hα_lin, hβ_lin]
        have h1 : (C p * X wW + C q) * C (p⁻¹ * r) = C (p * (p⁻¹ * r)) * X wW + C (q * (p⁻¹ * r)) := by
          simp only [map_mul]; ring
        rw [h1, show p * (p⁻¹ * r) = r by field_simp [hp],
          show q * (p⁻¹ * r) = s by field_simp [hp]; linear_combination -hps]⟩
      have hc := eq_C_of_isUnit (hcop α dvd_rfl hdiv)
      have hpd := congrArg (pderiv wW) hc
      rw [pderiv_C, hα_lin, map_add, Derivation.leibniz, pderiv_C, pderiv_X_self, pderiv_C] at hpd
      simp only [smul_eq_mul, mul_one, zero_mul, add_zero] at hpd
      exact hp (by simpa using congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hpd)
    · have hdiv : β ∣ α := ⟨C (r⁻¹ * p), by
        rw [hα_lin, hβ_lin]
        have h1 : (C r * X wW + C s) * C (r⁻¹ * p) = C (r * (r⁻¹ * p)) * X wW + C (s * (r⁻¹ * p)) := by
          simp only [map_mul]; ring
        rw [h1, show r * (r⁻¹ * p) = p by field_simp [hr],
          show s * (r⁻¹ * p) = q by field_simp [hr]; linear_combination hps]⟩
      have hc := eq_C_of_isUnit (hcop β hdiv dvd_rfl)
      have hpd := congrArg (pderiv wW) hc
      rw [pderiv_C, hβ_lin, map_add, Derivation.leibniz, pderiv_C, pderiv_X_self, pderiv_C] at hpd
      simp only [smul_eq_mul, mul_one, zero_mul, add_zero] at hpd
      exact hr (by simpa using congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) hpd)
  have hα_inf : {t : K | αVal t ≠ 0}.Infinite := by
    classical
    have hpoly : Polynomial.C p * Polynomial.X + Polynomial.C q ≠ (0 : Polynomial K) := by
      intro h0
      have hp0 : p = 0 := by
        have := congrArg (fun f : Polynomial K ↦ f.coeff 1) h0
        simpa [Polynomial.coeff_C_mul] using this
      have hq0 : q = 0 := by
        have := congrArg (fun f : Polynomial K ↦ f.coeff 0) h0
        simpa [Polynomial.coeff_C_mul] using this
      exact hα (by rw [hα_lin, hp0, hq0, map_zero, zero_mul, add_zero])
    have hfin : {t : K | αVal t = 0}.Finite := by
      refine ((Polynomial.C p * Polynomial.X + Polynomial.C q).roots.toFinset.finite_toSet).subset
        fun t ht ↦ ?_
      rw [Set.mem_setOf_eq, hαVal_eq] at ht
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpoly).mpr
        (by simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ht]))
    exact hfin.infinite_compl
  -- Helper: `w1DiagProfile` is fixed by `diagCollapse`!
  have hdiag_prof (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
      w1DiagProfile x₀ x₁ w y ∘ diagCollapse = w1DiagProfile x₀ x₁ w y := by
    funext u
    have hcase : ∀ u : NonTop4,
        (Cube.weight u.1 = 1 ∧ Cube.weight (diagCollapse u).1 = 1) ∨ diagCollapse u = u := by decide
    rcases hcase u with ⟨hw1, hwd⟩ | heq
    · simp [comp_apply, w1DiagProfile, hw1, hwd]
    · simp [comp_apply, heq]
  -- Step 1: Eliminate `rename diagCollapse CA = 0` (which also eliminates `MA = 0`)!
  have hCA_D_ne : rename diagCollapse CA ≠ 0 := by
    intro hCA_D0
    have hCA_ev0 (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
        eval (w1DiagProfile x₀ x₁ w y) CA = 0 := by
      have := congrArg (MvPolynomial.eval (w1DiagProfile x₀ x₁ w y)) hCA_D0
      rwa [map_zero, eval_rename, hdiag_prof] at this
    have hCB_zero_block (S : Finset (Fin 6)) (w0 : Fin 6 → K) (w : K → Fin 6 → K)
        (hw : ∀ t i, w t i = if i ∈ S then t else w0 i)
        (hprop : ∀ x₀ x₁ t y, eval (w1DiagProfile x₀ x₁ (w t) y) CA * βVal t =
          eval (w1DiagProfile x₀ x₁ (w t) y) CB * αVal t)
        (x₀ x₁ t : K) (y : Fin 4 → K) :
        eval (w1DiagProfile x₀ x₁ (w t) y) CB = 0 := by
      let Q : Polynomial K := aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 0 then Polynomial.C x₀
        else if Cube.weight v.1 = 1 then Polynomial.C x₁
        else if Cube.weight v.1 = 2 then
          if lagW2Idx v.1 ∈ S then Polynomial.X else Polynomial.C (w0 (lagW2Idx v.1))
        else Polynomial.C (y (lagW3Idx v.1))) CB
      have hQ_ev (t' : K) : Q.eval t' = eval (w1DiagProfile x₀ x₁ (w t') y) CB := by
        dsimp only [Q]
        rw [eval_poly_aeval]
        refine congrArg (fun g ↦ MvPolynomial.eval g CB) (funext fun v ↦ ?_)
        dsimp only [w1DiagProfile]
        split_ifs with h0 h1 h2 hS'
        · simp
        · simp
        · simp [hw, hS']
        · simp [hw, hS']
        · simp
      have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q (hα_inf.mono fun t' ht' ↦ by
        show Q.eval t' = 0; rw [hQ_ev]
        have h1 := hprop x₀ x₁ t' y
        rw [hCA_ev0, zero_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right ht')
      have := congrArg (Polynomial.eval t) hQ0
      rwa [Polynomial.eval_zero, hQ_ev] at this
    exact classAnc_subcaseII_not_omega6_diag h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
      hCA_eq hCB_eq hCD_ne h5var hMA_t0
      (fun x₀ x₁ t w3 w4 w5 y ↦ hCA_ev0 x₀ x₁ _ y)
      (fun x₀ x₁ t w1 w2 w5 y ↦ hCA_ev0 x₀ x₁ _ y)
      (fun x₀ x₁ t w0 w2 w4 y ↦ hCA_ev0 x₀ x₁ _ y)
      (fun x₀ x₁ t w0 w1 w3 y ↦ hCA_ev0 x₀ x₁ _ y)
      (fun x₀ x₁ t w3 w4 w5 y ↦ (hC_B0 x₀ x₁ t w3 w4 w5 y).2)
      (fun x₀ x₁ t w1 w2 w5 y ↦ hCB_zero_block {0, 3, 4} ![0, w1, w2, 0, 0, w5]
        (fun t' ↦ ![t', w1, w2, t', t', w5])
        (fun t' i ↦ by fin_cases i <;> simp)
        (fun x₀' x₁' t' y' ↦ hC_B1 x₀' x₁' t' w1 w2 w5 y') x₀ x₁ t y)
      (fun x₀ x₁ t w0 w2 w4 y ↦ hCB_zero_block {1, 3, 5} ![w0, 0, w2, 0, w4, 0]
        (fun t' ↦ ![w0, t', w2, t', w4, t'])
        (fun t' i ↦ by fin_cases i <;> simp)
        (fun x₀' x₁' t' y' ↦ hC_B2 x₀' x₁' t' w0 w2 w4 y') x₀ x₁ t y)
      (fun x₀ x₁ t w0 w1 w3 y ↦ hCB_zero_block {2, 4, 5} ![w0, w1, 0, w3, 0, 0]
        (fun t' ↦ ![w0, w1, t', w3, t', t'])
        (fun t' i ↦ by fin_cases i <;> simp)
        (fun x₀' x₁' t' y' ↦ hC_B3 x₀' x₁' t' w0 w1 w3 y') x₀ x₁ t y)
  have hMA_ne : MA ≠ 0 := by
    intro hMA0
    rw [hMA0, map_zero] at hMA_t0
    have hCA0 : CA = 0 := (mul_eq_zero.mp hMA_t0.symm).resolve_left
      (mul_ne_zero (hQne _ (by decide)) (hQne _ (by decide)))
    exact hCA_D_ne (by rw [hCA0, map_zero])
  -- Step 2: Obtain the 5-variable factorization and pass to `D` (`diagCollapse`)
  obtain ⟨g, g', mA, mB, hg_ne, hg'_ne, hmA_ne, hMA_eq, hMB_eq, hCA_f, hCB_f, hm_cop,
    hmA_sub, hmB_sub, hm_deg, hg'_s1, hg'_D⟩ := h5var hMA_ne
  refine ⟨g, g', mA, mB, hMA_ne, hg_ne, hg'_ne, hmA_ne, hMA_eq, hMB_eq, hCA_f, hCB_f, hm_cop,
    hmA_sub, hmB_sub, hm_deg, hg'_s1, hg'_D, ?_⟩
  set CA_D := rename diagCollapse CA
  set CB_D := rename diagCollapse CB
  set mA_D := rename diagCollapse mA
  set mB_D := rename diagCollapse mB
  set g'_D := rename diagCollapse g'
  have hdt : diagCollapse ∘ tripleCollapse = diagCollapse := funext (by decide)
  have hCA_D_f : CA_D = g'_D * mA_D := by
    dsimp only [CA_D, g'_D, mA_D]; rw [hCA_f, map_mul, rename_rename, hdt]
  have hCB_D_f : CB_D = g'_D * mB_D := by
    dsimp only [CB_D, g'_D, mB_D]; rw [hCB_f, map_mul, rename_rename, hdt]
  have hmA_D_ne : mA_D ≠ 0 := right_ne_zero_of_mul (hCA_D_f ▸ hCA_D_ne)
  obtain ⟨Gm, nA, nB, hGm_ne, hnA_ne, hmA_D_eq, hmB_D_eq, hn_cop⟩ :=
    exists_coprime_factor mA_D mB_D hmA_D_ne
  set G := g'_D * Gm
  have hG_ne : G ≠ 0 := mul_ne_zero hg'_D hGm_ne
  have hCA_D_G : CA_D = G * nA := by rw [hCA_D_f, hmA_D_eq]; ring
  have hCB_D_G : CB_D = G * nB := by rw [hCB_D_f, hmB_D_eq]; ring
  -- Multiaffinity in all 6 weight-2 variables and disjointness of `G` vs `(nA, nB)`
  have hCA_D_deg2 (v : NonTop4) (hv : Cube.weight v.1 = 2) :
      CA_D.degreeOf v ≤ 1 ∧ CB_D.degreeOf v ≤ 1 := by
    have hfix : diagCollapse v = v :=
      (by decide : ∀ v : NonTop4, Cube.weight v.1 = 2 → diagCollapse v = v) v hv
    have hpre : ∀ x : NonTop4, diagCollapse x = diagCollapse v → x = v :=
      (by decide : ∀ v : NonTop4, Cube.weight v.1 = 2 →
        ∀ x : NonTop4, diagCollapse x = diagCollapse v → x = v) v hv
    constructor
    · have h1 := degreeOf_rename_le_of_unique_preimage diagCollapse CA v hpre
      rw [hfix] at h1; exact h1.trans (hC_deg v).1
    · have h1 := degreeOf_rename_le_of_unique_preimage diagCollapse CB v hpre
      rw [hfix] at h1; exact h1.trans (hC_deg v).2
  have hG_deg2 (v : NonTop4) (hv : Cube.weight v.1 = 2) : G.degreeOf v ≤ 1 :=
    (degreeOf_dvd_le hCA_D_ne ⟨nA, hCA_D_G⟩ v).trans (hCA_D_deg2 v hv).1
  have hm_D_deg2 (v : NonTop4) (hv : Cube.weight v.1 = 2) :
      mA_D.degreeOf v ≤ 1 ∧ mB_D.degreeOf v ≤ 1 := by
    have hfix : diagCollapse v = v :=
      (by decide : ∀ v : NonTop4, Cube.weight v.1 = 2 → diagCollapse v = v) v hv
    have hpre : ∀ x : NonTop4, diagCollapse x = diagCollapse v → x = v :=
      (by decide : ∀ v : NonTop4, Cube.weight v.1 = 2 →
        ∀ x : NonTop4, diagCollapse x = diagCollapse v → x = v) v hv
    constructor
    · have h1 := degreeOf_rename_le_of_unique_preimage diagCollapse mA v hpre
      rw [hfix] at h1; exact h1.trans (hm_deg v).1
    · have h1 := degreeOf_rename_le_of_unique_preimage diagCollapse mB v hpre
      rw [hfix] at h1; exact h1.trans (hm_deg v).2
  have hdisj_Gn (v : NonTop4) (hv : Cube.weight v.1 = 2) (hvG : v ∈ G.vars) :
      v ∉ nA.vars ∧ v ∉ nB.vars := by
    have hdG : G.degreeOf v = 1 := le_antisymm (hG_deg2 v hv)
      (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hvG))
    constructor
    · have hm := degreeOf_mul_eq (n := v) hG_ne hnA_ne
      rw [← hCA_D_G, hdG] at hm
      exact (degreeOf_eq_zero_iff' v nA).mp (by have := (hCA_D_deg2 v hv).1; omega)
    · by_cases hnB0 : nB = 0
      · rw [hnB0, vars_0]; exact Finset.notMem_empty _
      · have hm := degreeOf_mul_eq (n := v) hG_ne hnB0
        rw [← hCB_D_G, hdG] at hm
        exact (degreeOf_eq_zero_iff' v nB).mp (by have := (hCA_D_deg2 v hv).2; omega)
  have hm_D_sub : mA_D.vars ⊆ ({w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide),
        w2Sub 0 3 (by decide)} : Finset NonTop4) ∧
      mB_D.vars ⊆ ({w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide),
        w2Sub 0 3 (by decide)} : Finset NonTop4) := by
    have hmap (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
        (rename diagCollapse F).vars ⊆ ({w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide),
          w2Sub 0 3 (by decide)} : Finset NonTop4) := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename diagCollapse F hv)
      exact (by decide : ∀ u ∈ fiveSurvivingVars,
        diagCollapse u ∈ ({w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide),
          w2Sub 0 3 (by decide)} : Finset NonTop4)) u (hF hu)
    exact ⟨hmap mA hmA_sub, hmap mB hmB_sub⟩
  have hn_sub : nA.vars ⊆ ({w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide),
        w2Sub 0 3 (by decide)} : Finset NonTop4) ∧
      nB.vars ⊆ ({w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide),
        w2Sub 0 3 (by decide)} : Finset NonTop4) := by
    constructor
    · intro v hv
      by_contra hnot
      exact notMem_vars_of_dvd hmA_D_ne ⟨Gm, by rw [hmA_D_eq, mul_comm]⟩
        (fun h' ↦ hnot (hm_D_sub.1 h')) hv
    · intro v hv
      by_cases hmB0 : mB_D = 0
      · have hnB0 : nB = 0 := (mul_eq_zero.mp (hmB_D_eq.symm.trans hmB0)).resolve_left hGm_ne
        rw [hnB0, vars_0] at hv; exact False.elim (Finset.notMem_empty _ hv)
      · by_contra hnot
        exact notMem_vars_of_dvd hmB0 ⟨Gm, by rw [hmB_D_eq, mul_comm]⟩
          (fun h' ↦ hnot (hm_D_sub.2 h')) hv
  -- Link `eval g0 CA_D / CB_D` to `w1DiagProfile`
  have hCD_eval_diag (g0 : NonTop4 → K) :
      eval g0 CA_D = eval (w1DiagProfile (g0 bSub) (g0 (w1Sub 0))
        (fun i ↦ g0 (lagW2Sub i)) (fun _ ↦ 0)) CA ∧
      eval g0 CB_D = eval (w1DiagProfile (g0 bSub) (g0 (w1Sub 0))
        (fun i ↦ g0 (lagW2Sub i)) (fun _ ↦ 0)) CB := by
    have haux (F : MvPolynomial NonTop4 K)
        (hno : ∀ v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4), v ∉ F.vars) :
        eval g0 (rename diagCollapse F) = eval (w1DiagProfile (g0 bSub) (g0 (w1Sub 0))
          (fun i ↦ g0 (lagW2Sub i)) (fun _ ↦ 0)) F := by
      rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hv_ok : v ∉ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4) :=
        fun hm ↦ hno v hm hv
      have hcase : ∀ v : NonTop4,
          v ∉ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3, w1Sub 2, w1Sub 3} : Finset NonTop4) →
          (Cube.weight v.1 = 0 ∧ diagCollapse v = bSub) ∨
          (Cube.weight v.1 = 1 ∧ diagCollapse v = w1Sub 0) ∨
          (Cube.weight v.1 = 2 ∧ diagCollapse v = lagW2Sub (lagW2Idx v.1)) := by decide
      rcases hcase v hv_ok with ⟨hw, hd⟩ | ⟨hw, hd⟩ | ⟨hw, hd⟩
      · simp [comp_apply, hd, w1DiagProfile, hw]
      · simp [comp_apply, hd, w1DiagProfile, hw]
      · simp [comp_apply, hd, w1DiagProfile, hw]
    exact ⟨haux CA (fun v hv ↦ (hC_no6 v hv).1), haux CB (fun v hv ↦ (hC_no6 v hv).2)⟩
  -- `G` vanishes on `B₀`: `w₂₃ = w₁₃ = w₁₂`
  have hG_B0 (g0 : NonTop4 → K)
      (h1 : g0 (w2Sub 2 3 (by decide)) = g0 (w2Sub 1 3 (by decide)))
      (h2 : g0 (w2Sub 1 3 (by decide)) = g0 (w2Sub 1 2 (by decide))) :
      eval g0 G = 0 := by
    have hg'_0 : eval g0 g'_D = 0 := by
      dsimp only [g'_D]; rw [eval_rename]
      have hcomp : (g0 ∘ diagCollapse) ∘ s1Collapse4 = g0 ∘ diagCollapse := by
        funext u
        have hcase : ∀ u : NonTop4,
            (diagCollapse (s1Collapse4 u) = diagCollapse u) ∨
            (diagCollapse (s1Collapse4 u) = w2Sub 1 2 (by decide) ∧
              (diagCollapse u = w2Sub 1 2 (by decide) ∨ diagCollapse u = w2Sub 1 3 (by decide) ∨
               diagCollapse u = w2Sub 2 3 (by decide))) := by decide
        rcases hcase u with heq | ⟨hl, hr⟩
        · simp [comp_apply, heq]
        · rcases hr with hr | hr | hr
          · simp [comp_apply, hl, hr]
          · simp [comp_apply, hl, hr, h2]
          · simp [comp_apply, hl, hr, h1, h2]
      have hev := congrArg (MvPolynomial.eval (g0 ∘ diagCollapse)) hg'_s1
      rwa [map_zero, eval_rename, hcomp] at hev
    dsimp only [G]; rw [map_mul, hg'_0, zero_mul]
  -- Generic block dichotomy for `B₁, B₂, B₃`
  have hblock_dich (v_ext v_a v_b : NonTop4)
      (hv_a_w2 : Cube.weight v_a.1 = 2) (hv_b_w2 : Cube.weight v_b.1 = 2)
      (hdist_v : v_ext ≠ v_a ∧ v_ext ≠ v_b ∧ v_a ≠ v_b)
      (hno_ext : v_ext ∉ nA.vars ∧ v_ext ∉ nB.vars)
      (hC_Bi : ∀ g0 : NonTop4 → K, g0 v_ext = g0 v_a → g0 v_a = g0 v_b →
        eval g0 CA_D * βVal (g0 v_a) = eval g0 CB_D * αVal (g0 v_a)) :
      (∀ g0 : NonTop4 → K, g0 v_ext = g0 v_a → g0 v_a = g0 v_b → eval g0 G = 0) ∨
      ((∃ g0 : NonTop4 → K, g0 v_ext = g0 v_a ∧ g0 v_a = g0 v_b ∧ eval g0 G ≠ 0) ∧
       (∀ g0 : NonTop4 → K, g0 v_a = g0 v_b →
          eval g0 nA * βVal (g0 v_a) = eval g0 nB * αVal (g0 v_a)) ∧
       (v_a ∉ G.vars ∨ v_b ∉ G.vars) ∧
       (v_a ∈ nA.vars ∨ v_a ∈ nB.vars ∨ v_b ∈ nA.vars ∨ v_b ∈ nB.vars)) := by
    by_cases hZ : ∀ g0 : NonTop4 → K, g0 v_ext = g0 v_a → g0 v_a = g0 v_b → eval g0 G = 0
    · exact Or.inl hZ
    · right
      push Not at hZ
      obtain ⟨gStar, hgS1, hgS2, hgSG⟩ := hZ
      let coll : NonTop4 → NonTop4 := fun u ↦ if u = v_ext ∨ u = v_b then v_a else u
      have hcoll_G_ne : rename coll G ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval gStar) h0
        rw [map_zero, eval_rename] at hev
        apply hgSG; rw [← hev]
        refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
        dsimp only [comp_apply, coll]; split_ifs with h'
        · rcases h' with rfl | rfl
          · exact hgS1
          · exact hgS2.symm
        · rfl
      have hcoll_prod : rename coll G *
          rename coll (nA * (C r * X v_a + C s) - nB * (C p * X v_a + C q)) = 0 := by
        rw [← map_mul]
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
          one_ne_zero fun g0 _ ↦ ?_
        rw [eval_rename]
        have he1 : (g0 ∘ coll) v_ext = (g0 ∘ coll) v_a := by
          simp [comp_apply, coll, hdist_v.1.symm, hdist_v.2.2]
        have he2 : (g0 ∘ coll) v_a = (g0 ∘ coll) v_b := by
          simp [comp_apply, coll, hdist_v.1.symm, hdist_v.2.2]
        have h1 := hC_Bi (g0 ∘ coll) he1 he2
        rw [hCA_D_G, hCB_D_G, hαVal_eq, hβVal_eq] at h1
        simp only [map_mul] at h1
        simp only [map_mul, map_sub, map_add, eval_C, eval_X]
        linear_combination h1
      have hcoll_rel : rename coll (nA * (C r * X v_a + C s) - nB * (C p * X v_a + C q)) = 0 :=
        (mul_eq_zero.mp hcoll_prod).resolve_left hcoll_G_ne
      have hn_rel (g0 : NonTop4 → K) (hab : g0 v_a = g0 v_b) :
          eval g0 nA * βVal (g0 v_a) = eval g0 nB * αVal (g0 v_a) := by
        have hev := congrArg (MvPolynomial.eval g0) hcoll_rel
        rw [map_zero, eval_rename, map_sub, map_mul, map_mul, map_add, map_add,
          map_mul, map_mul, eval_C, eval_C, eval_C, eval_C, eval_X] at hev
        have hcoll_a : (g0 ∘ coll) v_a = g0 v_a := by
          simp [comp_apply, coll, hdist_v.1.symm, hdist_v.2.2]
        have hAeq' : eval (g0 ∘ coll) nA = eval g0 nA :=
          eval_eq_of_eq_on_vars fun u hu ↦ by
            have hu_ext : u ≠ v_ext := fun e ↦ hno_ext.1 (e ▸ hu)
            dsimp only [comp_apply, coll]; split_ifs with h'
            · rcases h' with rfl | rfl
              · exact absurd rfl hu_ext
              · exact hab
            · rfl
        have hBeq' : eval (g0 ∘ coll) nB = eval g0 nB :=
          eval_eq_of_eq_on_vars fun u hu ↦ by
            have hu_ext : u ≠ v_ext := fun e ↦ hno_ext.2 (e ▸ hu)
            dsimp only [comp_apply, coll]; split_ifs with h'
            · rcases h' with rfl | rfl
              · exact absurd rfl hu_ext
              · exact hab
            · rfl
        rw [hcoll_a, hAeq', hBeq'] at hev
        rw [hαVal_eq, hβVal_eq]; exact sub_eq_zero.mp hev
      have halive : v_a ∈ nA.vars ∨ v_a ∈ nB.vars ∨ v_b ∈ nA.vars ∨ v_b ∈ nB.vars := by
        by_contra hnone
        push Not at hnone
        obtain ⟨hnA_a, hnB_a, hnA_b, hnB_b⟩ := hnone
        obtain ⟨g0, hg0⟩ := CubeType.exists_eval_ne_zero_iff.mpr hnA_ne
        have h0 := hn_rel (update (update g0 v_a 0) v_b 0) (by simp [hdist_v.2.2])
        have h1 := hn_rel (update (update g0 v_a 1) v_b 1) (by simp [hdist_v.2.2])
        simp only [update_of_ne hdist_v.2.2, update_self,
          eval_update_of_notMem_vars hnA_b, eval_update_of_notMem_vars hnA_a,
          eval_update_of_notMem_vars hnB_b, eval_update_of_notMem_vars hnB_a,
          hαVal_eq, hβVal_eq] at h0 h1
        have hkill : (p * s - q * r) * eval g0 nA = 0 := by linear_combination p * h0 - q * (h1 - h0)
        exact hg0 ((mul_eq_zero.mp hkill).resolve_left hdet)
      have hmiss : v_a ∉ G.vars ∨ v_b ∉ G.vars := by
        rcases halive with h' | h' | h' | h'
        · exact Or.inl fun hvG ↦ (hdisj_Gn v_a hv_a_w2 hvG).1 h'
        · exact Or.inl fun hvG ↦ (hdisj_Gn v_a hv_a_w2 hvG).2 h'
        · exact Or.inr fun hvG ↦ (hdisj_Gn v_b hv_b_w2 hvG).1 h'
        · exact Or.inr fun hvG ↦ (hdisj_Gn v_b hv_b_w2 hvG).2 h'
      exact ⟨⟨gStar, hgS1, hgS2, hgSG⟩, hn_rel, hmiss, halive⟩
  -- Instantiate `hblock_dich` on `B₁, B₂, B₃`
  set w23 : NonTop4 := w2Sub 2 3 (by decide)
  set w13 : NonTop4 := w2Sub 1 3 (by decide)
  set w12 : NonTop4 := w2Sub 1 2 (by decide)
  set w03 : NonTop4 := w2Sub 0 3 (by decide)
  set w02 : NonTop4 := w2Sub 0 2 (by decide)
  set w01 : NonTop4 := w2Sub 0 1 (by decide)
  have hlag0 : lagW2Sub 0 = w23 := by decide
  have hlag1 : lagW2Sub 1 = w13 := by decide
  have hlag2 : lagW2Sub 2 = w12 := by decide
  have hlag3 : lagW2Sub 3 = w03 := by decide
  have hlag4 : lagW2Sub 4 = w02 := by decide
  have hlag5 : lagW2Sub 5 = w01 := by decide
  have hD1 := hblock_dich w23 w02 w03 (by decide) (by decide) (by decide)
    ⟨fun h' ↦ absurd (hn_sub.1 h') (by decide), fun h' ↦ absurd (hn_sub.2 h') (by decide)⟩
    (fun g0 h1 h2 ↦ by
      rw [(hCD_eval_diag g0).1, (hCD_eval_diag g0).2]
      have hw : (fun i : Fin 6 ↦ g0 (lagW2Sub i)) =
          ![g0 w02, g0 w13, g0 w12, g0 w02, g0 w02, g0 w01] := by
        funext i; fin_cases i
        · show g0 (lagW2Sub 0) = g0 w02; rw [hlag0]; exact h1
        · show g0 (lagW2Sub 1) = g0 w13; rw [hlag1]
        · show g0 (lagW2Sub 2) = g0 w12; rw [hlag2]
        · show g0 (lagW2Sub 3) = g0 w02; rw [hlag3]; exact h2.symm
        · show g0 (lagW2Sub 4) = g0 w02; rw [hlag4]
        · show g0 (lagW2Sub 5) = g0 w01; rw [hlag5]
      rw [hw]; exact hC_B1 _ _ _ _ _ _ _)
  have hD2 := hblock_dich w13 w01 w03 (by decide) (by decide) (by decide)
    ⟨fun h' ↦ absurd (hn_sub.1 h') (by decide), fun h' ↦ absurd (hn_sub.2 h') (by decide)⟩
    (fun g0 h1 h2 ↦ by
      rw [(hCD_eval_diag g0).1, (hCD_eval_diag g0).2]
      have hw : (fun i : Fin 6 ↦ g0 (lagW2Sub i)) =
          ![g0 w23, g0 w01, g0 w12, g0 w01, g0 w02, g0 w01] := by
        funext i; fin_cases i
        · show g0 (lagW2Sub 0) = g0 w23; rw [hlag0]
        · show g0 (lagW2Sub 1) = g0 w01; rw [hlag1]; exact h1
        · show g0 (lagW2Sub 2) = g0 w12; rw [hlag2]
        · show g0 (lagW2Sub 3) = g0 w01; rw [hlag3]; exact h2.symm
        · show g0 (lagW2Sub 4) = g0 w02; rw [hlag4]
        · show g0 (lagW2Sub 5) = g0 w01; rw [hlag5]
      rw [hw]; exact hC_B2 _ _ _ _ _ _ _)
  have hD3 := hblock_dich w12 w01 w02 (by decide) (by decide) (by decide)
    ⟨fun h' ↦ absurd (hn_sub.1 h') (by decide), fun h' ↦ absurd (hn_sub.2 h') (by decide)⟩
    (fun g0 h1 h2 ↦ by
      rw [(hCD_eval_diag g0).1, (hCD_eval_diag g0).2]
      have hw : (fun i : Fin 6 ↦ g0 (lagW2Sub i)) =
          ![g0 w23, g0 w13, g0 w01, g0 w03, g0 w01, g0 w01] := by
        funext i; fin_cases i
        · show g0 (lagW2Sub 0) = g0 w23; rw [hlag0]
        · show g0 (lagW2Sub 1) = g0 w13; rw [hlag1]
        · show g0 (lagW2Sub 2) = g0 w01; rw [hlag2]; exact h1
        · show g0 (lagW2Sub 3) = g0 w03; rw [hlag3]
        · show g0 (lagW2Sub 4) = g0 w01; rw [hlag4]; exact h2.symm
        · show g0 (lagW2Sub 5) = g0 w01; rw [hlag5]
      rw [hw]; exact hC_B3 _ _ _ _ _ _ _)
  -- Helper: from `Z_i` (`G` vanishes on `B_i`), one of the two `w₀`-vars of `B_i` lies in `G.vars`!
  have hG_has_var (v_ext v_a v_b : NonTop4) (hdist : v_ext ≠ v_a ∧ v_ext ≠ v_b ∧ v_a ≠ v_b)
      (hZ : ∀ g0 : NonTop4 → K, g0 v_ext = g0 v_a → g0 v_a = g0 v_b → eval g0 G = 0) :
      v_a ∈ G.vars ∨ v_b ∈ G.vars := by
    by_contra hnot
    push Not at hnot
    obtain ⟨ha, hb⟩ := hnot
    apply hG_ne
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g0 _ ↦ ?_
    have h1 := hZ (update (update g0 v_a (g0 v_ext)) v_b (g0 v_ext))
      (by simp [hdist.1, hdist.2.1, hdist.2.2]) (by simp [hdist.2.2])
    rwa [eval_update_of_notMem_vars hb, eval_update_of_notMem_vars ha] at h1
  -- Helper: lift pointwise `nA · β(v) = nB · α(v)` to `mA_D · rename sw β = mB_D · rename sw α`
  have hlift_case (sw : NonTop4 ≃ NonTop4) (v : NonTop4) (hsw : sw wW = v)
      (hpt : ∀ g0 : NonTop4 → K, eval g0 nA * βVal (g0 v) = eval g0 nB * αVal (g0 v)) :
      mA_D * rename sw β = mB_D * rename sw α := sub_eq_zero.mp <|
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g0 _ ↦ by
        have hsw_α : eval g0 (rename sw α) = αVal (g0 v) := by
          rw [hα_lin, map_add, map_mul, rename_C, rename_X, hsw, hαVal_eq]; simp
        have hsw_β : eval g0 (rename sw β) = βVal (g0 v) := by
          rw [hβ_lin, map_add, map_mul, rename_C, rename_X, hsw, hβVal_eq]; simp
        rw [map_sub, map_mul, map_mul, hsw_α, hsw_β, hmA_D_eq, hmB_D_eq, map_mul, map_mul]
        linear_combination eval g0 Gm * hpt g0
  -- Helper: from `Z_1` (`G` vanishes on `B₁`) + `NZ₂ + NZ₃`, deduce Case 1 (`v = w01`) etc.
  have hcase_of_two (v_ext v_a v_b v_c : NonTop4) (sw : NonTop4 ≃ NonTop4)
      (hsw : sw wW = v_c)
      (hva_w2 : Cube.weight v_a.1 = 2) (hvb_w2 : Cube.weight v_b.1 = 2)
      (hdist : v_ext ≠ v_a ∧ v_ext ≠ v_b ∧ v_a ≠ v_b ∧ v_c ≠ v_a ∧ v_c ≠ v_b)
      (hZ : ∀ g0 : NonTop4 → K, g0 v_ext = g0 v_a → g0 v_a = g0 v_b → eval g0 G = 0)
      (hrel_ac : ∀ g0 : NonTop4 → K, g0 v_c = g0 v_a →
        eval g0 nA * βVal (g0 v_c) = eval g0 nB * αVal (g0 v_c))
      (hrel_bc : ∀ g0 : NonTop4 → K, g0 v_c = g0 v_b →
        eval g0 nA * βVal (g0 v_c) = eval g0 nB * αVal (g0 v_c)) :
      mA_D * rename sw β = mB_D * rename sw α := by
    refine hlift_case sw v_c hsw fun g0 ↦ ?_
    rcases hG_has_var v_ext v_a v_b ⟨hdist.1, hdist.2.1, hdist.2.2.1⟩ hZ with haG | hbG
    · obtain ⟨hna, hnb⟩ := hdisj_Gn v_a hva_w2 haG
      have h1 := hrel_ac (update g0 v_a (g0 v_c)) (by simp [hdist.2.2.2.1])
      rwa [update_of_ne hdist.2.2.2.1, eval_update_of_notMem_vars hna,
        eval_update_of_notMem_vars hnb] at h1
    · obtain ⟨hna, hnb⟩ := hdisj_Gn v_b hvb_w2 hbG
      have h1 := hrel_bc (update g0 v_b (g0 v_c)) (by simp [hdist.2.2.2.2])
      rwa [update_of_ne hdist.2.2.2.2, eval_update_of_notMem_vars hna,
        eval_update_of_notMem_vars hnb] at h1
  -- 8-way case split on `hD1, hD2, hD3`!
  rcases hD1 with hZ1 | ⟨⟨g1, hg1_1, hg1_2, hg1_G⟩, hNZ1, hmiss1, halive1⟩
  · rcases hD2 with hZ2 | ⟨_, hNZ2, hmiss2, _⟩
    · rcases hD3 with hZ3 | ⟨_, _, hmiss3, _⟩
      · -- `nonZ = ∅`: `G` vanishes on all 4 blocks → `CA, CB` vanish on all 4 blocks → contradiction!
        exfalso
        have hC_indep_y (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K)
            (hG0 : eval (w1DiagProfile x₀ x₁ w y) G = 0) :
            eval (w1DiagProfile x₀ x₁ w y) CA = 0 ∧ eval (w1DiagProfile x₀ x₁ w y) CB = 0 := by
          have h1 := congrArg (MvPolynomial.eval (w1DiagProfile x₀ x₁ w y)) hCA_D_G
          have h2 := congrArg (MvPolynomial.eval (w1DiagProfile x₀ x₁ w y)) hCB_D_G
          rw [eval_rename, hdiag_prof, map_mul, hG0, zero_mul] at h1 h2
          exact ⟨h1, h2⟩
        exact classAnc_subcaseII_not_omega6_diag h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
          hCA_eq hCB_eq hCD_ne h5var hMA_t0
          (fun x₀ x₁ t w3 w4 w5 y ↦ (hC_B0 x₀ x₁ t w3 w4 w5 y).1)
          (fun x₀ x₁ t w1 w2 w5 y ↦ (hC_indep_y x₀ x₁ _ y (hZ1 _
            (by simp [w1DiagProfile, w23, w02, (by decide : Cube.weight w23.1 = 2),
              (by decide : Cube.weight w02.1 = 2), (by decide : lagW2Idx w23.1 = 0),
              (by decide : lagW2Idx w02.1 = 4)])
            (by simp [w1DiagProfile, w02, w03, (by decide : Cube.weight w02.1 = 2),
              (by decide : Cube.weight w03.1 = 2), (by decide : lagW2Idx w02.1 = 4),
              (by decide : lagW2Idx w03.1 = 3)]))).1)
          (fun x₀ x₁ t w0 w2 w4 y ↦ (hC_indep_y x₀ x₁ _ y (hZ2 _
            (by simp [w1DiagProfile, w13, w01, (by decide : Cube.weight w13.1 = 2),
              (by decide : Cube.weight w01.1 = 2), (by decide : lagW2Idx w13.1 = 1),
              (by decide : lagW2Idx w01.1 = 5)])
            (by simp [w1DiagProfile, w01, w03, (by decide : Cube.weight w01.1 = 2),
              (by decide : Cube.weight w03.1 = 2), (by decide : lagW2Idx w01.1 = 5),
              (by decide : lagW2Idx w03.1 = 3)]))).1)
          (fun x₀ x₁ t w0 w1 w3 y ↦ (hC_indep_y x₀ x₁ _ y (hZ3 _
            (by simp [w1DiagProfile, w12, w01, (by decide : Cube.weight w12.1 = 2),
              (by decide : Cube.weight w01.1 = 2), (by decide : lagW2Idx w12.1 = 2),
              (by decide : lagW2Idx w01.1 = 5)])
            (by simp [w1DiagProfile, w01, w02, (by decide : Cube.weight w01.1 = 2),
              (by decide : Cube.weight w02.1 = 2), (by decide : lagW2Idx w01.1 = 5),
              (by decide : lagW2Idx w02.1 = 4)]))).1)
          (fun x₀ x₁ t w3 w4 w5 y ↦ (hC_B0 x₀ x₁ t w3 w4 w5 y).2)
          (fun x₀ x₁ t w1 w2 w5 y ↦ (hC_indep_y x₀ x₁ _ y (hZ1 _
            (by simp [w1DiagProfile, w23, w02, (by decide : Cube.weight w23.1 = 2),
              (by decide : Cube.weight w02.1 = 2), (by decide : lagW2Idx w23.1 = 0),
              (by decide : lagW2Idx w02.1 = 4)])
            (by simp [w1DiagProfile, w02, w03, (by decide : Cube.weight w02.1 = 2),
              (by decide : Cube.weight w03.1 = 2), (by decide : lagW2Idx w02.1 = 4),
              (by decide : lagW2Idx w03.1 = 3)]))).2)
          (fun x₀ x₁ t w0 w2 w4 y ↦ (hC_indep_y x₀ x₁ _ y (hZ2 _
            (by simp [w1DiagProfile, w13, w01, (by decide : Cube.weight w13.1 = 2),
              (by decide : Cube.weight w01.1 = 2), (by decide : lagW2Idx w13.1 = 1),
              (by decide : lagW2Idx w01.1 = 5)])
            (by simp [w1DiagProfile, w01, w03, (by decide : Cube.weight w01.1 = 2),
              (by decide : Cube.weight w03.1 = 2), (by decide : lagW2Idx w01.1 = 5),
              (by decide : lagW2Idx w03.1 = 3)]))).2)
          (fun x₀ x₁ t w0 w1 w3 y ↦ (hC_indep_y x₀ x₁ _ y (hZ3 _
            (by simp [w1DiagProfile, w12, w01, (by decide : Cube.weight w12.1 = 2),
              (by decide : Cube.weight w01.1 = 2), (by decide : lagW2Idx w12.1 = 2),
              (by decide : lagW2Idx w01.1 = 5)])
            (by simp [w1DiagProfile, w01, w02, (by decide : Cube.weight w01.1 = 2),
              (by decide : Cube.weight w02.1 = 2), (by decide : lagW2Idx w01.1 = 5),
              (by decide : lagW2Idx w02.1 = 4)]))).2)
      · -- `nonZ = {3}` (`Z₁, Z₂, NZ₃`): `G = 0` by `multiaffine_w_zero_of_three_blocks`!
        exfalso; apply hG_ne
        rcases hmiss3 with hm01 | hm02
        · exact multiaffine_w_zero_of_three_blocks hG_deg2 (a := w01) (b := w02) (c := w03)
            (x := w12) (y := w13) (z := w23) (by decide)
            ⟨hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide),
             hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide)⟩
            hm01 (fun g0 h1 h2 ↦ hG_B0 g0 h2.symm h1.symm)
            (fun g0 h1 h2 ↦ hZ1 g0 (h1.trans h2).symm h1)
            (fun g0 h1 h2 ↦ hZ2 g0 (h1.trans h2).symm h1)
        · exact multiaffine_w_zero_of_three_blocks hG_deg2 (a := w02) (b := w01) (c := w03)
            (x := w12) (y := w23) (z := w13) (by decide)
            ⟨hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide),
             hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide)⟩
            hm02 (fun g0 h1 h2 ↦ hG_B0 g0 h2 (h1.trans h2).symm)
            (fun g0 h1 h2 ↦ hZ2 g0 (h1.trans h2).symm h1)
            (fun g0 h1 h2 ↦ hZ1 g0 (h1.trans h2).symm h1)
    · rcases hD3 with hZ3 | ⟨_, hNZ3, _, _⟩
      · -- `nonZ = {2}` (`Z₁, NZ₂, Z₃`): `G = 0`!
        exfalso; apply hG_ne
        rcases hmiss2 with hm01 | hm03
        · exact multiaffine_w_zero_of_three_blocks hG_deg2 (a := w01) (b := w03) (c := w02)
            (x := w13) (y := w12) (z := w23) (by decide)
            ⟨hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide),
             hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide)⟩
            hm01 (fun g0 h1 h2 ↦ hG_B0 g0 (h1.trans h2).symm h1)
            (fun g0 h1 h2 ↦ hZ1 g0 h2.symm h1.symm)
            (fun g0 h1 h2 ↦ hZ3 g0 (h1.trans h2).symm h1)
        · exact multiaffine_w_zero_of_three_blocks hG_deg2 (a := w03) (b := w01) (c := w02)
            (x := w13) (y := w23) (z := w12) (by decide)
            ⟨hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide),
             hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide)⟩
            hm03 (fun g0 h1 h2 ↦ hG_B0 g0 h1.symm (h1.trans h2))
            (fun g0 h1 h2 ↦ hZ3 g0 (h1.trans h2).symm h1)
            (fun g0 h1 h2 ↦ hZ1 g0 h2.symm h1.symm)
      · -- `nonZ = {2, 3}` (`Z₁, NZ₂, NZ₃`): **Case 1** (`w01`)!
        exact Or.inl (hcase_of_two w23 w02 w03 w01 swapW12W01Equiv (by decide)
          (by decide) (by decide) (by decide) hZ1 hNZ3 hNZ2)
  · rcases hD2 with hZ2 | ⟨_, hNZ2, _, _⟩
    · rcases hD3 with hZ3 | ⟨_, hNZ3, _, _⟩
      · -- `nonZ = {1}` (`NZ₁, Z₂, Z₃`): `G = 0`!
        exfalso; apply hG_ne
        rcases hmiss1 with hm02 | hm03
        · exact multiaffine_w_zero_of_three_blocks hG_deg2 (a := w02) (b := w03) (c := w01)
            (x := w23) (y := w12) (z := w13) (by decide)
            ⟨hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide),
             hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide)⟩
            hm02 (fun g0 h1 h2 ↦ hG_B0 g0 (h1.trans h2) h2.symm)
            (fun g0 h1 h2 ↦ hZ2 g0 h2.symm h1.symm)
            (fun g0 h1 h2 ↦ hZ3 g0 h2.symm h1.symm)
        · exact multiaffine_w_zero_of_three_blocks hG_deg2 (a := w03) (b := w02) (c := w01)
            (x := w23) (y := w13) (z := w12) (by decide)
            ⟨hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide),
             hG_deg2 _ (by decide), hG_deg2 _ (by decide), hG_deg2 _ (by decide)⟩
            hm03 (fun g0 h1 h2 ↦ hG_B0 g0 h1 h2)
            (fun g0 h1 h2 ↦ hZ3 g0 h2.symm h1.symm)
            (fun g0 h1 h2 ↦ hZ2 g0 h2.symm h1.symm)
      · -- `nonZ = {1, 3}` (`NZ₁, Z₂, NZ₃`): **Case 2** (`w02`)!
        exact Or.inr (Or.inl (hcase_of_two w13 w01 w03 w02 swapW12W02Equiv (by decide)
          (by decide) (by decide) (by decide) hZ2
          (fun g0 heq ↦ by have h1 := hNZ3 g0 heq.symm; rwa [← heq] at h1) hNZ1))
    · rcases hD3 with hZ3 | ⟨⟨g3, hg3_1, hg3_2, hg3_G⟩, hNZ3, _, _⟩
      · -- `nonZ = {1, 2}` (`NZ₁, NZ₂, Z₃`): **Case 3** (`w03`)!
        exact Or.inr (Or.inr (Or.inl (hcase_of_two w12 w01 w02 w03
          (Equiv.swap (w2Sub 1 2 (by decide)) (w2Sub 0 3 (by decide))) (by decide)
          (by decide) (by decide) (by decide) hZ3
          (fun g0 heq ↦ by have h1 := hNZ2 g0 heq.symm; rwa [← heq] at h1)
          (fun g0 heq ↦ by have h1 := hNZ1 g0 heq.symm; rwa [← heq] at h1))))
      · -- `nonZ = {1, 2, 3}` (`NZ₁, NZ₂, NZ₃`): **Case 4**!
        right; right; right
        -- Helper: 3-variable multiaffine expansion in `(w01, w02, w03)`
        have hexpand3 (F : MvPolynomial NonTop4 K)
            (h1 : F.degreeOf w01 ≤ 1) (h2 : F.degreeOf w02 ≤ 1) (h3 : F.degreeOf w03 ≤ 1)
            (g0 : NonTop4 → K) :
            ∃ C0 C1 C2 C3 C12 C13 C23 C123 : K, ∀ a b c : K,
              eval (update (update (update g0 w01 a) w02 b) w03 c) F =
                C0 + C1 * a + C2 * b + C3 * c + C12 * a * b + C13 * a * c + C23 * b * c + C123 * a * b * c := by
          set F0 := evalZeroVar w03 F
          set F1 := pderiv w03 F
          have hF0_d2 : F0.degreeOf w02 ≤ 1 := (degreeOf_evalZeroVar_le' w03 w02 F).trans h2
          have hF1_d2 : F1.degreeOf w02 ≤ 1 := (degreeOf_pderiv_le' w03 w02 F).trans h2
          set F00 := evalZeroVar w02 F0; set F01 := pderiv w02 F0
          set F10 := evalZeroVar w02 F1; set F11 := pderiv w02 F1
          have hF00_d1 : F00.degreeOf w01 ≤ 1 :=
            (degreeOf_evalZeroVar_le' w02 w01 F0).trans ((degreeOf_evalZeroVar_le' w03 w01 F).trans h1)
          have hF01_d1 : F01.degreeOf w01 ≤ 1 :=
            (degreeOf_pderiv_le' w02 w01 F0).trans ((degreeOf_evalZeroVar_le' w03 w01 F).trans h1)
          have hF10_d1 : F10.degreeOf w01 ≤ 1 :=
            (degreeOf_evalZeroVar_le' w02 w01 F1).trans ((degreeOf_pderiv_le' w03 w01 F).trans h1)
          have hF11_d1 : F11.degreeOf w01 ≤ 1 :=
            (degreeOf_pderiv_le' w02 w01 F1).trans ((degreeOf_pderiv_le' w03 w01 F).trans h1)
          have hdec (P : MvPolynomial NonTop4 K) (v : NonTop4) (hv : P.degreeOf v ≤ 1)
              (g' : NonTop4 → K) (x : K) :
              eval (update g' v x) P = eval g' (evalZeroVar v P) + x * eval g' (pderiv v P) := by
            rw [eval_update_of_degreeOf_le_one hv g' x, eval_evalZeroVar, add_comm]
          refine ⟨eval g0 (evalZeroVar w01 F00), eval g0 (pderiv w01 F00),
            eval g0 (evalZeroVar w01 F01), eval g0 (evalZeroVar w01 F10),
            eval g0 (pderiv w01 F01), eval g0 (pderiv w01 F10),
            eval g0 (evalZeroVar w01 F11), eval g0 (pderiv w01 F11), fun a b c ↦ ?_⟩
          rw [hdec F w03 h3, hdec F0 w02 hF0_d2, hdec F1 w02 hF1_d2,
            hdec F00 w01 hF00_d1, hdec F01 w01 hF01_d1,
            hdec F10 w01 hF10_d1, hdec F11 w01 hF11_d1]
          ring
        -- Helper: cubic polynomial vanishing for all `t : K` has all 4 coefficients zero
        have hcubic0 (c0 c1 c2 c3 : K)
            (hval : ∀ t : K, c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 = 0) :
            c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
          let Q : Polynomial K := Polynomial.C c0 + Polynomial.C c1 * Polynomial.X +
            Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c3 * Polynomial.X ^ 3
          have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
            (Set.infinite_univ.mono fun t _ ↦ by
              show Q.eval t = 0
              dsimp only [Q]; simp only [Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]; exact hval t)
          have hc (k : ℕ) : Q.coeff k = 0 := by rw [hQ0, Polynomial.coeff_zero]
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa [Q, Polynomial.coeff_X, Polynomial.coeff_X_pow] using hc 0
          · simpa [Q, Polynomial.coeff_X, Polynomial.coeff_X_pow] using hc 1
          · simpa [Q, Polynomial.coeff_X, Polynomial.coeff_X_pow] using hc 2
          · simpa [Q, Polynomial.coeff_X, Polynomial.coeff_X_pow] using hc 3
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- (1) `mA_D(t, t, t) = 0 ∧ mB_D(t, t, t) = 0` via `multiaffine_diag_zero_of_three_blocks_mobius`!
          intro g0 h12 h23
          obtain ⟨A0, Aa, Ab, Ac, Aab, Aac, Abc, Aabc, hAexp⟩ :=
            hexpand3 mA_D (hm_D_deg2 w01 (by decide)).1 (hm_D_deg2 w02 (by decide)).1
              (hm_D_deg2 w03 (by decide)).1 g0
          obtain ⟨B0, Ba, Bb, Bc, Bab, Bac, Bbc, Babc, hBexp⟩ :=
            hexpand3 mB_D (hm_D_deg2 w01 (by decide)).2 (hm_D_deg2 w02 (by decide)).2
              (hm_D_deg2 w03 (by decide)).2 g0
          have hm1 (a t : K) :
              (A0 + Aa * a + Ab * t + Ac * t + Aab * a * t + Aac * a * t + Abc * t * t + Aabc * a * t * t) *
                (r * t + s) =
              (B0 + Ba * a + Bb * t + Bc * t + Bab * a * t + Bac * a * t + Bbc * t * t + Babc * a * t * t) *
                (p * t + q) := by
            rw [← hAexp a t t, ← hBexp a t t, hmA_D_eq, hmB_D_eq, map_mul, map_mul]
            have h1 := hNZ1 (update (update (update g0 w01 a) w02 t) w03 t)
              (by simp [w02, w03, (by decide : w02 ≠ w03)])
            simp only [update_of_ne (by decide : w02 ≠ w03), update_self, hαVal_eq, hβVal_eq] at h1
            linear_combination eval (update (update (update g0 w01 a) w02 t) w03 t) Gm * h1
          have hm2 (b t : K) :
              (A0 + Aa * t + Ab * b + Ac * t + Aab * t * b + Aac * t * t + Abc * b * t + Aabc * t * b * t) *
                (r * t + s) =
              (B0 + Ba * t + Bb * b + Bc * t + Bab * t * b + Bac * t * t + Bbc * b * t + Babc * t * b * t) *
                (p * t + q) := by
            rw [← hAexp t b t, ← hBexp t b t, hmA_D_eq, hmB_D_eq, map_mul, map_mul]
            have h1 := hNZ2 (update (update (update g0 w01 t) w02 b) w03 t)
              (by simp [w01, w02, w03, (by decide : w01 ≠ w02), (by decide : w01 ≠ w03)])
            simp only [update_of_ne (by decide : w01 ≠ w03), update_of_ne (by decide : w01 ≠ w02),
              update_self, hαVal_eq, hβVal_eq] at h1
            linear_combination eval (update (update (update g0 w01 t) w02 b) w03 t) Gm * h1
          have hm3 (c t : K) :
              (A0 + Aa * t + Ab * t + Ac * c + Aab * t * t + Aac * t * c + Abc * t * c + Aabc * t * t * c) *
                (r * t + s) =
              (B0 + Ba * t + Bb * t + Bc * c + Bab * t * t + Bac * t * c + Bbc * t * c + Babc * t * t * c) *
                (p * t + q) := by
            rw [← hAexp t t c, ← hBexp t t c, hmA_D_eq, hmB_D_eq, map_mul, map_mul]
            have h1 := hNZ3 (update (update (update g0 w01 t) w02 t) w03 c)
              (by simp [w01, w02, w03, (by decide : w01 ≠ w02), (by decide : w01 ≠ w03),
                (by decide : w02 ≠ w03)])
            simp only [update_of_ne (by decide : w01 ≠ w03), update_of_ne (by decide : w01 ≠ w02),
              update_self, hαVal_eq, hβVal_eq] at h1
            linear_combination eval (update (update (update g0 w01 t) w02 t) w03 c) Gm * h1
          have hb1_0 := hcubic0 (s * A0 - q * B0) (r * A0 + s * (Ab + Ac) - (p * B0 + q * (Bb + Bc)))
            (r * (Ab + Ac) + s * Abc - (p * (Bb + Bc) + q * Bbc)) (r * Abc - p * Bbc)
            (fun t ↦ by linear_combination hm1 0 t)
          have hb1_1 := hcubic0 (s * Aa - q * Ba) (r * Aa + s * (Aab + Aac) - (p * Ba + q * (Bab + Bac)))
            (r * (Aab + Aac) + s * Aabc - (p * (Bab + Bac) + q * Babc)) (r * Aabc - p * Babc)
            (fun t ↦ by linear_combination hm1 1 t - hm1 0 t)
          have hb2_0 := hcubic0 (s * A0 - q * B0) (r * A0 + s * (Aa + Ac) - (p * B0 + q * (Ba + Bc)))
            (r * (Aa + Ac) + s * Aac - (p * (Ba + Bc) + q * Bac)) (r * Aac - p * Bac)
            (fun t ↦ by linear_combination hm2 0 t)
          have hb2_1 := hcubic0 (s * Ab - q * Bb) (r * Ab + s * (Aab + Abc) - (p * Bb + q * (Bab + Bbc)))
            (r * (Aab + Abc) + s * Aabc - (p * (Bab + Bbc) + q * Babc)) (r * Aabc - p * Babc)
            (fun t ↦ by linear_combination hm2 1 t - hm2 0 t)
          have hb3_0 := hcubic0 (s * A0 - q * B0) (r * A0 + s * (Aa + Ab) - (p * B0 + q * (Ba + Bb)))
            (r * (Aa + Ab) + s * Aab - (p * (Ba + Bb) + q * Bab)) (r * Aab - p * Bab)
            (fun t ↦ by linear_combination hm3 0 t)
          have hb3_1 := hcubic0 (s * Ac - q * Bc) (r * Ac + s * (Aac + Abc) - (p * Bc + q * (Bac + Bbc)))
            (r * (Aac + Abc) + s * Aabc - (p * (Bac + Bbc) + q * Babc)) (r * Aabc - p * Babc)
            (fun t ↦ by linear_combination hm3 1 t - hm3 0 t)
          obtain ⟨hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3⟩ :=
            multiaffine_diag_zero_of_three_blocks_mobius hdet
              A0 Aa Ab Ac Aab Aac Abc Aabc B0 Ba Bb Bc Bab Bac Bbc Babc
              (sub_eq_zero.mp hb1_0.1) (sub_eq_zero.mp hb1_0.2.1) (sub_eq_zero.mp hb1_0.2.2.1)
              (sub_eq_zero.mp hb1_0.2.2.2) (sub_eq_zero.mp hb1_1.1) (sub_eq_zero.mp hb1_1.2.1)
              (sub_eq_zero.mp hb1_1.2.2.1) (sub_eq_zero.mp hb1_1.2.2.2)
              (sub_eq_zero.mp hb2_0.2.2.1) (sub_eq_zero.mp hb2_0.2.2.2)
              (sub_eq_zero.mp hb2_1.1) (sub_eq_zero.mp hb2_1.2.1)
              (sub_eq_zero.mp hb3_0.2.2.1) (sub_eq_zero.mp hb3_0.2.2.2)
              (sub_eq_zero.mp hb3_1.1) (sub_eq_zero.mp hb3_1.2.1)
          have hg0_eq : g0 = update (update (update g0 w01 (g0 w01)) w02 (g0 w01)) w03 (g0 w01) := by
            funext u
            by_cases h3 : u = w03
            · subst h3; rw [update_self]; exact (h12.trans h23).symm
            · by_cases h2 : u = w02
              · subst h2; rw [update_of_ne h3, update_self]; exact h12.symm
              · by_cases h1 : u = w01
                · subst h1; rw [update_of_ne h3, update_of_ne h2, update_self]
                · rw [update_of_ne h3, update_of_ne h2, update_of_ne h1]
          set t := g0 w01
          constructor
          · conv_lhs => rw [hg0_eq]
            rw [hAexp t t t]; linear_combination hA0 + t * hA1 + t ^ 2 * hA2 + t ^ 3 * hA3
          · conv_lhs => rw [hg0_eq]
            rw [hBexp t t t]; linear_combination hB0 + t * hB1 + t ^ 2 * hB2 + t ^ 3 * hB3
        · -- (2) `∃ g, g w01 = g w02 ∧ (mA_D(g) ≠ 0 ∨ mB_D(g) ≠ 0)`
          let coll3 : NonTop4 → NonTop4 := fun u ↦ if u = w02 then w01 else u
          have hGm3_ne : rename coll3 Gm ≠ 0 := by
            intro h0
            have hev := congrArg (MvPolynomial.eval g3) h0
            rw [map_zero, eval_rename] at hev
            have heq : eval (g3 ∘ coll3) Gm = eval g3 Gm :=
              eval_eq_of_eq_on_vars fun u _ ↦ by
                dsimp only [comp_apply, coll3]; split_ifs with h'
                · subst h'; exact hg3_2
                · rfl
            rw [heq] at hev
            exact hg3_G (by dsimp only [G]; rw [map_mul, hev, mul_zero])
          have hn3_ne : rename coll3 nA ≠ 0 ∨ rename coll3 nB ≠ 0 := by
            by_contra hboth
            push Not at hboth
            obtain ⟨hA0, hB0⟩ := hboth
            have hdvd (F : MvPolynomial NonTop4 K) (hF1 : F.degreeOf w02 ≤ 1)
                (hF0 : rename coll3 F = 0) : (X w02 - X w01) ∣ F := by
              have hcl : clearOneSlot id w02 (1 : MvPolynomial NonTop4 K) (-X w01) F = 0 := by
                refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
                  (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g0 _ ↦ ?_
                rw [eval_clearOneSlot id w02 1 (-X w01) hF1 g0 (by simp), Function.comp_id]
                simp only [map_one, map_neg, eval_X, neg_neg, div_one, one_mul]
                have hev := congrArg (MvPolynomial.eval g0) hF0
                rw [map_zero, eval_rename] at hev
                have heq : g0 ∘ coll3 = update g0 w02 (g0 w01) := by
                  funext u; dsimp only [comp_apply, coll3]; split_ifs with h'
                  · subst h'; rw [update_self]
                  · rw [update_of_ne h']
                rwa [heq] at hev
              unfold clearOneSlot at hcl; simp only [rename_id, AlgHom.id_apply] at hcl
              have h1 := dvd_of_linear_graph_rel (one_ne_zero (α := MvPolynomial NonTop4 K))
                (fun q hq _ ↦ isUnit_of_dvd_one hq) hF1 (sub_eq_zero.mp hcl)
              simpa [one_mul, sub_eq_add_neg] using h1
            have hnA_deg2 : nA.degreeOf w02 ≤ 1 :=
              (degreeOf_dvd_le hmA_D_ne ⟨Gm, by rw [hmA_D_eq, mul_comm]⟩ w02).trans
                (hm_D_deg2 w02 (by decide)).1
            have hnB_deg2 : nB.degreeOf w02 ≤ 1 := by
              by_cases h0 : nB = 0
              · rw [h0, degreeOf_zero]; exact Nat.zero_le 1
              · exact (degreeOf_dvd_le (mul_ne_zero hGm_ne h0) ⟨Gm, by rw [mul_comm]⟩ w02).trans
                  (hmB_D_eq ▸ (hm_D_deg2 w02 (by decide)).2)
            have hunit := hn_cop (X w02 - X w01) (hdvd nA hnA_deg2 hA0) (hdvd nB hnB_deg2 hB0)
            have hc := eq_C_of_isUnit hunit
            have hpd := congrArg (pderiv w02) hc
            rw [pderiv_C, map_sub, pderiv_X_self, pderiv_X_of_ne (by decide : w01 ≠ w02), sub_zero] at hpd
            exact one_ne_zero hpd
          rcases hn3_ne with hA3 | hB3
          · obtain ⟨g0, hg0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hGm3_ne hA3)
            rw [← map_mul, ← hmA_D_eq, eval_rename] at hg0
            exact ⟨g0 ∘ coll3, by simp [comp_apply, coll3, (by decide : w01 ≠ w02)], Or.inl hg0⟩
          · obtain ⟨g0, hg0⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hGm3_ne hB3)
            rw [← map_mul, ← hmB_D_eq, eval_rename] at hg0
            exact ⟨g0 ∘ coll3, by simp [comp_apply, coll3, (by decide : w01 ≠ w02)], Or.inr hg0⟩
        · -- (3) `B₃` proportionality for `(mA_D, mB_D)`
          intro g0 heq
          have hsw_α : eval g0 (rename swapW12W01Equiv α) = αVal (g0 w01) := by
            rw [hα_lin, map_add, map_mul, rename_C, rename_X,
              (by decide : swapW12W01Equiv wW = w01), hαVal_eq]; simp
          have hsw_β : eval g0 (rename swapW12W01Equiv β) = βVal (g0 w01) := by
            rw [hβ_lin, map_add, map_mul, rename_C, rename_X,
              (by decide : swapW12W01Equiv wW = w01), hβVal_eq]; simp
          rw [hsw_α, hsw_β, hmA_D_eq, hmB_D_eq, map_mul, map_mul]
          linear_combination eval g0 Gm * hNZ3 g0 heq
        · -- (4) `w₀₂` or `w₀₃` alive in `(MA, MB)`!
          have hW_mul (v : NonTop4) :
              pderiv v MA * MB - MA * pderiv v MB = g ^ 2 * (pderiv v mA * mB - mA * pderiv v mB) := by
            rw [hMA_eq, hMB_eq, Derivation.leibniz, Derivation.leibniz]
            simp only [smul_eq_mul]; ring
          by_contra hboth
          push Not at hboth
          obtain ⟨hW2, hW3⟩ := hboth
          have hm_no (v : NonTop4) (hv_w2 : Cube.weight v.1 = 2)
              (hWv : pderiv v MA * MB - MA * pderiv v MB = 0) :
              v ∉ nA.vars ∧ v ∉ nB.vars := by
            rw [hW_mul] at hWv
            have hWm : mA * pderiv v mB = mB * pderiv v mA := by
              have h0 := (mul_eq_zero.mp hWv).resolve_left (pow_ne_zero 2 hg_ne)
              linear_combination -h0
            obtain ⟨hnotA, hnotB⟩ := notMem_vars_of_coprime_wron_zero hmA_ne hm_cop
              (hm_deg v).1 (hm_deg v).2 hWm
            have hnot_mAD : v ∉ mA_D.vars := by
              intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename diagCollapse mA hm)
              have hu_eq : u = v :=
                (by decide : ∀ v : NonTop4, Cube.weight v.1 = 2 →
                  ∀ u : NonTop4, diagCollapse u = v → u = v) v hv_w2 u heq
              exact hnotA (hu_eq ▸ hu)
            have hnot_mBD : v ∉ mB_D.vars := by
              intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename diagCollapse mB hm)
              have hu_eq : u = v :=
                (by decide : ∀ v : NonTop4, Cube.weight v.1 = 2 →
                  ∀ u : NonTop4, diagCollapse u = v → u = v) v hv_w2 u heq
              exact hnotB (hu_eq ▸ hu)
            refine ⟨notMem_vars_of_dvd hmA_D_ne ⟨Gm, by rw [hmA_D_eq, mul_comm]⟩ hnot_mAD, ?_⟩
            by_cases hmB0 : mB_D = 0
            · have hnB0 : nB = 0 := (mul_eq_zero.mp (hmB_D_eq.symm.trans hmB0)).resolve_left hGm_ne
              rw [hnB0, vars_0]; exact Finset.notMem_empty _
            · exact notMem_vars_of_dvd hmB0 ⟨Gm, by rw [hmB_D_eq, mul_comm]⟩ hnot_mBD
          obtain ⟨h2A, h2B⟩ := hm_no w02 (by decide) hW2
          obtain ⟨h3A, h3B⟩ := hm_no w03 (by decide) hW3
          rcases halive1 with h | h | h | h
          · exact h2A h
          · exact h2B h
          · exact h3A h
          · exact h3B h

end LeafBetaH2OmegaKillSubII

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
