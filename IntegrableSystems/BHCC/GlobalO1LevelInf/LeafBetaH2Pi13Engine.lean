module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2OmegaKillSubII

/-!
# Leaf `(β)` `H₂` Class `(A-nc)` Subcase-II: `H₁₃`/`H₁₂` Factorizations and `π₂₃`/`π₁₃` Branch-1A Engine

Provides the two pure-kernel geometric engines over any infinite field `K` of arbitrary
characteristic needed to close all four cases of `classAnc_subcaseII_four_case_dichotomy`:

1. **`classAnc_h13_lambdaPrime_factor` & `classAnc_h12_lambdaPrime_factor`:**
   Exact `Λ₁₃'` and `Λ₁₂'` factorizations `(M13A, M13B)` and `(M12A, M12B)` together with
   their exact projections to `T₀` (`rename tripleCollapse (M13A, M13B) = Q₁ Q₃ (CA, CB)` and
   `rename tripleCollapse (M12A, M12B) = Q₁ Q₂ (CA, CB)`).
2. **`notMem_vars_u2_of_two_slot_locus`:**
   25-line resultant/coprimality elimination lemma (arbitrary characteristic): if `(A, B)` vanish
   on a 2-slot rational graph `{σ₁ = F(map₁, u), σ₂ = F(map₂, u)}` parameterized by `u`, then
   `w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars` (otherwise eliminating `u` produces a common non-unit
   factor of `topASub P` and `topBSub P`, contradicting `coprime_topABSub`).
3. **`pi23_branch1A_locus_of_w02_or_w03_alive`:**
   On `π₂₃(μ)`, if `w₀₂` or `w₀₃` is alive in `(MA, MB)`, kills Branch 1B (`U₀` nondegenerate)
   via `U₁`, proves `w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars`, and returns the exact vanishing
   locus `J_F^{(23)}` (`y₀ = F(b, u₁, u₂, u₃), y₁ = F(b, u₀, u₂, u₃)`).
4. **`pi13_branch1A_locus_of_alive`:**
   On `π₁₃(μ)` (`a₂ = a₄ = u`, `a₂₃₄ = a₁₂₄ = μ(u)`), if either `w₀₁` or `w₀₃` is alive in
   `(M13A, M13B)` (comparison `U₃`) OR `w₀₂` or `w₀₃` is alive in `(MA, MB)` (comparison `U₁`),
   kills Branch 1B, proves `w1Sub 2` is dead in `(M13A, M13B)` (hence `M13` shares the exact
   ratio of `rename tripleCollapse (mA, mB)`), proves `w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars`,
   and returns the exact vanishing locus `J_F^{(13)}` (`y₀ = F(b, u₁, u₂, u₃), y₂ = F(b, u₀, u₁, u₃)`).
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

section LeafBetaH2Pi13Engine

variable {K : Type*} [Field K]

/-! ## 1. Cleared rational-profile and injective-ratio helpers -/

private theorem degreeOf_eq_zero_iff' {σ : Type*} [DecidableEq σ] (v : σ)
    (F : MvPolynomial σ K) : F.degreeOf v = 0 ↔ v ∉ F.vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]

private def clearRatProf3 (d : ℕ) (num den : NonTop4 → MvPolynomial (InitialVertex 4) K)
    (R : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  ∑ m ∈ R.support, C (R.coeff m) *
    ∏ v : NonTop4, (num v) ^ (m v) * (den v) ^ (d - m v)

private theorem eval_clearRatProf3 (d : ℕ) (num den : NonTop4 → MvPolynomial (InitialVertex 4) K)
    {R : MvPolynomial NonTop4 K} (hR : ∀ v, R.degreeOf v ≤ d)
    (a : InitialData 4 K) (hden : ∀ v, eval a (den v) ≠ 0) :
    eval a (clearRatProf3 d num den R) =
      (∏ v : NonTop4, (eval a (den v)) ^ d) *
        eval (fun v ↦ eval a (num v) / eval a (den v)) R := by
  classical
  unfold clearRatProf3
  rw [map_sum]
  conv_rhs => rw [R.as_sum, map_sum]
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
    have hmv : m v ≤ d := (monomial_le_degreeOf v hm).trans (hR v)
    rw [div_pow]
    have hpow : (eval a (den v)) ^ d = (eval a (den v)) ^ (m v) * (eval a (den v)) ^ (d - m v) := by
      rw [← pow_add, Nat.add_sub_cancel' hmv]
    rw [hpow]
    field_simp [pow_ne_zero (m v) (hden v)]
  calc R.coeff m * ∏ v : NonTop4, eval a (num v) ^ m v * eval a (den v) ^ (d - m v)
      = R.coeff m * ∏ v : NonTop4, (eval a (den v) ^ d * (eval a (num v) / eval a (den v)) ^ m v) := by
        congr 1; refine Finset.prod_congr rfl fun v _ ↦ (hterm v).symm
    _ = R.coeff m * ((∏ v : NonTop4, eval a (den v) ^ d) *
          ∏ v : NonTop4, (eval a (num v) / eval a (den v)) ^ m v) := by
        rw [Finset.prod_mul_distrib]
    _ = (∏ v : NonTop4, eval a (den v) ^ d) *
          (R.coeff m * ∏ v : NonTop4, (eval a (num v) / eval a (den v)) ^ m v) := by
        ring

private theorem rat_ratio_inj3 {D N : MvPolynomial (InitialVertex 4) K} {e : InitialVertex 4}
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
    intro h0; apply hW
    rw [hDa, hNa]; linear_combination h0
  have hfac : (t₂ - t₁) * (eval a (pderiv e D) * eval (update a e 0) N -
      eval (update a e 0) D * eval a (pderiv e N)) = 0 := by
    rw [hD1, hD2, hN1, hN2] at hcr; linear_combination hcr
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hW0)).symm

private theorem pderiv_rename_unique3 {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {u : σ} (huniq : ∀ x : σ, f x = f u ↔ x = u) (F : MvPolynomial σ K) :
    pderiv (f u) (rename f F) = rename f (pderiv u F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p w hp =>
    rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, rename_X, hp]
    by_cases hw : w = u
    · subst hw; simp [pderiv_X_self]
    · have hne : f w ≠ f u := fun h' ↦ hw ((huniq w).mp h')
      simp [pderiv_X_of_ne hw, pderiv_X_of_ne hne]

private theorem wronskianSub_notMem_vars [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (σ : NonTop4) : σ ∉ (wronskianSub P σ).vars := by
  have hW_deg (g : NonTop4 → K) (t : K) :
      eval (update g σ t) (wronskianSub P σ) = eval g (wronskianSub P σ) := by
    rw [eval_wronskianSub_two_point hMA σ, eval_wronskianSub_two_point hMA σ]
    simp only [update_idem]
  have hsub : wronskianSub P σ = evalZeroVar σ (wronskianSub P σ) := sub_eq_zero.mp <|
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ by
        rw [map_sub, eval_evalZeroVar, hW_deg g 0, sub_self]
  rw [hsub]; exact notMem_vars_evalZeroVar σ _

private theorem wronskianSub_degreeOf_le_two {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (σ u : NonTop4) : (wronskianSub P σ).degreeOf u ≤ 2 := by
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  rw [wronskianSub]
  refine (degreeOf_sub_le u _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le u _ _).trans
      (Nat.add_le_add ((degreeOf_pderiv_le' σ u _).trans (hAdeg u)) (hBdeg u))
  · exact (degreeOf_mul_le u _ _).trans
      (Nat.add_le_add (hAdeg u) ((degreeOf_pderiv_le' σ u _).trans (hBdeg u)))

private theorem degreeOf_evalZeroVar_le'' {σ : Type*} [DecidableEq σ] (w₀ v : σ)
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

/-! ## 2. Exact `Λ₁₃'` and `Λ₁₂'` factorizations and `H₁₃`/`H₁₂ → T₀` projections -/

private theorem classAnc_hPair_lambdaPrime_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (coll : NonTop4 → NonTop4) (σ_dead u_dead : NonTop4)
    (hσ_ne0 : σ_dead ≠ w3Sub 0) (hσ_ne1 : σ_dead ≠ w1Sub 1)
    (hu_ne1 : u_dead ≠ w1Sub 1) (hu_ne0 : u_dead ≠ w3Sub 0) (hu_neσ : u_dead ≠ σ_dead)
    (hcoll_0 : ∀ x : NonTop4, coll x = w3Sub 0 ↔ x = w3Sub 0)
    (hcoll_σ : ∀ x : NonTop4, coll x = σ_dead ↔ x = σ_dead)
    (hcoll_no_u : ∀ x : NonTop4, coll x ≠ u_dead)
    (hcoll_fix_other : ∀ v : NonTop4, v ≠ w1Sub 1 → v ≠ u_dead →
      coll v = v ∧ ∀ x : NonTop4, coll x = v → x = v)
    (hcoll_tr : tripleCollapse ∘ coll = tripleCollapse)
    (htr_σ : tripleCollapse σ_dead = σ_dead)
    {α β CA CB : MvPolynomial NonTop4 K} (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hΛA : clearTwoSlots coll (w3Sub 0) σ_dead
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0)
    (hΛB : clearTwoSlots coll (w3Sub 0) σ_dead
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0)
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
    ∃ MA MB : MvPolynomial NonTop4 K,
      w3Sub 0 ∉ MA.vars ∧ w3Sub 0 ∉ MB.vars ∧
      σ_dead ∉ MA.vars ∧ σ_dead ∉ MB.vars ∧
      u_dead ∉ MA.vars ∧ u_dead ∉ MB.vars ∧
      (∀ v : NonTop4, v ≠ w1Sub 1 → MA.degreeOf v ≤ 1 ∧ MB.degreeOf v ≤ 1) ∧
      clearOneSlot coll (w3Sub 0)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) =
          (rename shiftS1ToH13 α * X σ_dead + rename shiftS1ToH13 β) * MA ∧
      clearOneSlot coll (w3Sub 0)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) =
          (rename shiftS1ToH13 α * X σ_dead + rename shiftS1ToH13 β) * MB ∧
      (rename shiftS1GraphEquiv α * X σ_dead + rename shiftS1GraphEquiv β) *
          rename tripleCollapse MA =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA ∧
      (rename shiftS1GraphEquiv α * X σ_dead + rename shiftS1GraphEquiv β) *
          rename tripleCollapse MB =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB := by
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  have hα_eq : rename shiftS1ToH13 α = α₀ :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
      subst hvW; decide
  have hβ_eq : rename shiftS1ToH13 β = β₀ :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
      subst hvW; decide
  rw [hα_eq, hβ_eq] at hΛA hΛB ⊢
  have hα₀_ne : α₀ ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hcop₀ : ∀ q, q ∣ α₀ → q ∣ β₀ → IsUnit q := coprime_rename_of_equiv shiftS1GraphEquiv hcop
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
  have hQne : α₀ * X σ_dead + β₀ ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv σ_dead) h0
    rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hα₀_sub h'))),
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hβ₀_sub h')))] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    exact hα₀_ne hpd
  -- Factor `clearOneSlot coll y₀ α₀ β₀ R` by `Q_σ = α₀ * X σ_dead + β₀`
  have hfac (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
      (hΛ : clearTwoSlots coll (w3Sub 0) σ_dead α₀ β₀ R = 0) :
      ∃ M : MvPolynomial NonTop4 K,
        w3Sub 0 ∉ M.vars ∧ σ_dead ∉ M.vars ∧ u_dead ∉ M.vars ∧
        (∀ v : NonTop4, v ≠ w1Sub 1 → M.degreeOf v ≤ 1) ∧
        clearOneSlot coll (w3Sub 0) α₀ β₀ R = (α₀ * X σ_dead + β₀) * M := by
    set C1 := clearOneSlot coll (w3Sub 0) α₀ β₀ R
    have hC1_deg_σ : C1.degreeOf σ_dead ≤ 1 := by
      unfold C1 clearOneSlot
      have hα_d : α₀.degreeOf σ_dead = 0 :=
        (degreeOf_eq_zero_iff' σ_dead α₀).mpr fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hα₀_sub h'))
      have hβ_d : β₀.degreeOf σ_dead = 0 :=
        (degreeOf_eq_zero_iff' σ_dead β₀).mpr fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hβ₀_sub h'))
      have hpre : ∀ x, coll x = coll σ_dead → x = σ_dead := fun x hx ↦
        (hcoll_σ x).mp (hx.trans ((hcoll_σ σ_dead).mpr rfl))
      have h1 : (rename coll (aeval (fun w ↦ if w = w3Sub 0 then (0 : MvPolynomial NonTop4 K) else X w) R)).degreeOf σ_dead ≤ 1 := by
        have ht := degreeOf_rename_le_of_unique_preimage coll
          (aeval (fun w ↦ if w = w3Sub 0 then (0 : MvPolynomial NonTop4 K) else X w) R) σ_dead hpre
        rw [(hcoll_σ σ_dead).mpr rfl] at ht
        exact ht.trans ((degreeOf_evalZeroVar_le'' (w3Sub 0) σ_dead R).trans (hR σ_dead))
      have h2 : (rename coll (pderiv (w3Sub 0) R)).degreeOf σ_dead ≤ 1 := by
        have ht := degreeOf_rename_le_of_unique_preimage coll (pderiv (w3Sub 0) R) σ_dead hpre
        rw [(hcoll_σ σ_dead).mpr rfl] at ht
        exact ht.trans ((degreeOf_pderiv_le' (w3Sub 0) σ_dead R).trans (hR σ_dead))
      refine (degreeOf_sub_le σ_dead _ _).trans (max_le ?_ ?_)
      · exact (degreeOf_mul_le σ_dead _ _).trans (by omega)
      · exact (degreeOf_mul_le σ_dead _ _).trans (by omega)
    have hcl_C1 : clearOneSlot id σ_dead α₀ β₀ C1 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα₀_ne fun g hg ↦ ?_
      rw [eval_clearOneSlot id σ_dead α₀ β₀ hC1_deg_σ g hg, Function.comp_id]
      have hαu : eval (update g σ_dead (-eval g β₀ / eval g α₀)) α₀ = eval g α₀ :=
        eval_update_of_notMem_vars (fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hα₀_sub h'))) g _
      have hβu : eval (update g σ_dead (-eval g β₀ / eval g α₀)) β₀ = eval g β₀ :=
        eval_update_of_notMem_vars (fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hβ₀_sub h'))) g _
      rw [eval_clearOneSlot coll (w3Sub 0) α₀ β₀ (hR _) _ (hαu.symm ▸ hg), hαu, hβu]
      have h2 := congrArg (MvPolynomial.eval g) hΛ
      rw [map_zero, eval_clearTwoSlots coll hσ_ne0.symm α₀ β₀
        (hR _) (hR _) g hg] at h2
      have hcomp_eq : update (update g σ_dead (-eval g β₀ / eval g α₀) ∘ coll)
          (w3Sub 0) (-eval g β₀ / eval g α₀) =
          update (update (g ∘ coll) (w3Sub 0) (-eval g β₀ / eval g α₀))
            σ_dead (-eval g β₀ / eval g α₀) := by
        funext x
        by_cases hx0 : x = w3Sub 0
        · subst hx0; rw [update_self, update_of_ne hσ_ne0.symm, update_self]
        · by_cases hxσ : x = σ_dead
          · subst hxσ; rw [update_of_ne hσ_ne0, update_self, comp_apply,
              (hcoll_σ x).mpr rfl, update_self]
          · rw [update_of_ne hx0, update_of_ne hxσ, update_of_ne hx0, comp_apply, comp_apply,
              update_of_ne (fun h' ↦ hxσ ((hcoll_σ x).mp h'))]
      rw [hcomp_eq]
      have hR0 : eval (update (update (g ∘ coll) (w3Sub 0) (-eval g β₀ / eval g α₀))
          σ_dead (-eval g β₀ / eval g α₀)) R = 0 :=
        (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hg)
      rw [hR0, mul_zero, mul_zero]
    unfold clearOneSlot at hcl_C1; simp only [rename_id, AlgHom.id_apply] at hcl_C1
    obtain ⟨M, hM⟩ := dvd_of_linear_graph_rel hα₀_ne hcop₀ hC1_deg_σ (sub_eq_zero.mp hcl_C1)
    have hno0 : w3Sub 0 ∉ C1.vars := by
      intro hv; unfold C1 clearOneSlot at hv
      rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hr
        · exact (by decide : w3Sub 0 ≠ w1Sub 1) (Finset.mem_singleton.mp (hα₀_sub ha))
        · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (vars_rename coll _ hr)
          exact notMem_vars_evalZeroVar (w3Sub 0) R ((hcoll_0 x).mp heq ▸ hx)
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with hb | hr
        · exact (by decide : w3Sub 0 ≠ w1Sub 1) (Finset.mem_singleton.mp (hβ₀_sub hb))
        · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp (vars_rename coll _ hr)
          exact notMem_vars_pderiv_of_degreeOf_le_one (hR (w3Sub 0)) ((hcoll_0 x).mp heq ▸ hx)
    have hnou : u_dead ∉ C1.vars := by
      intro hv; unfold C1 clearOneSlot at hv
      rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hr
        · exact hu_ne1 (Finset.mem_singleton.mp (hα₀_sub ha))
        · obtain ⟨x, _, heq⟩ := Finset.mem_image.mp (vars_rename coll _ hr)
          exact hcoll_no_u x heq
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with hb | hr
        · exact hu_ne1 (Finset.mem_singleton.mp (hβ₀_sub hb))
        · obtain ⟨x, _, heq⟩ := Finset.mem_image.mp (vars_rename coll _ hr)
          exact hcoll_no_u x heq
    refine ⟨M, ?_, ?_, ?_, ?_, hM⟩
    · by_cases hM0 : M = 0
      · rw [hM0, vars_0]; exact Finset.notMem_empty _
      · exact notMem_vars_of_dvd (hM ▸ mul_ne_zero hQne hM0) ⟨_, by rw [hM, mul_comm]⟩ hno0
    · by_cases hM0 : M = 0
      · rw [hM0, vars_0]; exact Finset.notMem_empty _
      · have hd := degreeOf_mul_eq (n := σ_dead) hQne hM0
        rw [← hM] at hd
        have hdQ : (α₀ * X σ_dead + β₀).degreeOf σ_dead = 1 := by
          apply le_antisymm
          · refine (degreeOf_add_le σ_dead _ _).trans (max_le ?_ ?_)
            · refine (degreeOf_mul_le σ_dead _ _).trans ?_
              rw [(degreeOf_eq_zero_iff' σ_dead α₀).mpr (fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hα₀_sub h'))),
                degreeOf_X_self]
            · rw [(degreeOf_eq_zero_iff' σ_dead β₀).mpr (fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hβ₀_sub h')))]
              exact Nat.zero_le 1
          · have hpd : pderiv σ_dead (α₀ * X σ_dead + β₀) ≠ 0 := by
              rw [map_add, Derivation.leibniz, pderiv_X_self,
                pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hα₀_sub h'))),
                pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ_ne1 (Finset.mem_singleton.mp (hβ₀_sub h')))]
              simpa [smul_eq_mul] using hα₀_ne
            exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp (by
              by_contra hnot; exact hpd (pderiv_eq_zero_of_notMem_vars hnot)))
        rw [hdQ] at hd
        exact (degreeOf_eq_zero_iff' σ_dead M).mp (by omega)
    · by_cases hM0 : M = 0
      · rw [hM0, vars_0]; exact Finset.notMem_empty _
      · exact notMem_vars_of_dvd (hM ▸ mul_ne_zero hQne hM0) ⟨α₀ * X σ_dead + β₀, by rw [hM, mul_comm]⟩ hnou
    · intro v hv1
      by_cases hM0 : M = 0
      · rw [hM0, degreeOf_zero]; exact Nat.zero_le 1
      · by_cases hvu : v = u_dead
        · subst hvu
          rw [(degreeOf_eq_zero_iff' v M).mpr
            (notMem_vars_of_dvd (hM ▸ mul_ne_zero hQne hM0) ⟨α₀ * X σ_dead + β₀, by rw [hM, mul_comm]⟩ hnou)]
          exact Nat.zero_le 1
        · refine (degreeOf_dvd_le (hM ▸ mul_ne_zero hQne hM0) ⟨α₀ * X σ_dead + β₀, by rw [hM, mul_comm]⟩ v).trans ?_
          unfold C1 clearOneSlot
          have hα_d : α₀.degreeOf v = 0 :=
            (degreeOf_eq_zero_iff' v α₀).mpr fun h' ↦ hv1 (Finset.mem_singleton.mp (hα₀_sub h'))
          have hβ_d : β₀.degreeOf v = 0 :=
            (degreeOf_eq_zero_iff' v β₀).mpr fun h' ↦ hv1 (Finset.mem_singleton.mp (hβ₀_sub h'))
          obtain ⟨hfix, hpre⟩ := hcoll_fix_other v hv1 hvu
          have h1 : (rename coll (aeval (fun w ↦ if w = w3Sub 0 then (0 : MvPolynomial NonTop4 K) else X w) R)).degreeOf v ≤ 1 := by
            have ht := degreeOf_rename_le_of_unique_preimage coll
              (aeval (fun w ↦ if w = w3Sub 0 then (0 : MvPolynomial NonTop4 K) else X w) R) v
              (fun x hx ↦ hpre x (hx.trans hfix))
            rw [hfix] at ht
            exact ht.trans ((degreeOf_evalZeroVar_le'' (w3Sub 0) v R).trans (hR v))
          have h2 : (rename coll (pderiv (w3Sub 0) R)).degreeOf v ≤ 1 := by
            have ht := degreeOf_rename_le_of_unique_preimage coll (pderiv (w3Sub 0) R) v
              (fun x hx ↦ hpre x (hx.trans hfix))
            rw [hfix] at ht
            exact ht.trans ((degreeOf_pderiv_le' (w3Sub 0) v R).trans (hR v))
          refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
          · exact (degreeOf_mul_le v _ _).trans (by omega)
          · exact (degreeOf_mul_le v _ _).trans (by omega)
  obtain ⟨MA, hMA0, hMAσ, hMAu, hMAd, hMAeq⟩ := hfac (topASub P) hAdeg hΛA
  obtain ⟨MB, hMB0, hMBσ, hMBu, hMBd, hMBeq⟩ := hfac (topBSub P) hBdeg hΛB
  -- Project `hMAeq, hMBeq` via `rename tripleCollapse`
  have htr_α₀ : rename tripleCollapse α₀ = α₀ := by
    have h1 : rename tripleCollapse α₀ = rename id α₀ :=
      rename_eq_of_eq_on_vars fun v hv ↦ by
        have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hα₀_sub hv)
        subst hv1; decide
    rwa [rename_id, AlgHom.id_apply] at h1
  have htr_β₀ : rename tripleCollapse β₀ = β₀ := by
    have h1 : rename tripleCollapse β₀ = rename id β₀ :=
      rename_eq_of_eq_on_vars fun v hv ↦ by
        have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hβ₀_sub hv)
        subst hv1; decide
    rwa [rename_id, AlgHom.id_apply] at h1
  have hproj (R M C_R : MvPolynomial NonTop4 K)
      (hMeq : clearOneSlot coll (w3Sub 0) α₀ β₀ R = (α₀ * X σ_dead + β₀) * M)
      (hCeq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) =
        (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R) :
      (α₀ * X σ_dead + β₀) * rename tripleCollapse M =
        (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R := by
    have h1 := congrArg (rename tripleCollapse) hMeq
    have hrc : rename tripleCollapse (clearOneSlot coll (w3Sub 0) α₀ β₀ R) =
        clearOneSlot (tripleCollapse ∘ coll) (w3Sub 0)
          (rename tripleCollapse α₀) (rename tripleCollapse β₀) R := by
      unfold clearOneSlot; simp only [map_sub, map_mul, rename_rename]
    rw [hrc, hcoll_tr, htr_α₀, htr_β₀] at h1
    have hcomp := clearOneSlot_comp_coll tripleCollapse id (w3Sub 0) (by decide) α₀ β₀ R
    rw [Function.id_comp] at hcomp
    rw [hcomp, hCeq, map_mul, map_add, map_mul, rename_X, htr_α₀, htr_β₀, htr_σ] at h1
    exact h1.symm
  exact ⟨MA, MB, hMA0, hMB0, hMAσ, hMBσ, hMAu, hMBu, fun v hv ↦ ⟨hMAd v hv, hMBd v hv⟩,
    hMAeq, hMBeq, hproj (topASub P) MA CA hMAeq hCA_eq, hproj (topBSub P) MB CB hMBeq hCB_eq⟩

/-- Exact `Λ₁₃'` factorization on `H₁₃ ∩ {y₀ = μ(u₁)}` and projection to `T₀`. -/
theorem classAnc_h13_lambdaPrime_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {α β CA CB : MvPolynomial NonTop4 K} (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hΛ13A : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0)
    (hΛ13B : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0)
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
    ∃ M13A M13B : MvPolynomial NonTop4 K,
      w3Sub 0 ∉ M13A.vars ∧ w3Sub 0 ∉ M13B.vars ∧
      w3Sub 2 ∉ M13A.vars ∧ w3Sub 2 ∉ M13B.vars ∧
      w1Sub 3 ∉ M13A.vars ∧ w1Sub 3 ∉ M13B.vars ∧
      (∀ v : NonTop4, v ≠ w1Sub 1 → M13A.degreeOf v ≤ 1 ∧ M13B.degreeOf v ≤ 1) ∧
      clearOneSlot h13Collapse (w3Sub 0)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) =
          (rename shiftS1ToH13 α * X (w3Sub 2) + rename shiftS1ToH13 β) * M13A ∧
      clearOneSlot h13Collapse (w3Sub 0)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) =
          (rename shiftS1ToH13 α * X (w3Sub 2) + rename shiftS1ToH13 β) * M13B ∧
      rename tripleCollapse M13A =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA ∧
      rename tripleCollapse M13B =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB := by
  obtain ⟨MA, MB, h0A, h0B, h2A, h2B, h3A, h3B, hdeg, hMA, hMB, htrA, htrB⟩ :=
    classAnc_hPair_lambdaPrime_factor h h13Collapse (w3Sub 2) (w1Sub 3)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (funext (by decide)) (by decide)
      hα hcop hα_subW hβ_subW hΛ13A hΛ13B hCA_eq hCB_eq
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  have hQ2_ne : α₀ * X (w3Sub 2) + β₀ ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv (w3Sub 2)) h0
    have hα₀_sub : α₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
      rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
    have hβ₀_sub : β₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
      rw [Finset.mem_singleton.mp (hβ_subW hu)]; decide
    rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hα₀_sub h') (by decide)),
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hβ₀_sub h') (by decide))] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    exact ((map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα) hpd
  refine ⟨MA, MB, h0A, h0B, h2A, h2B, h3A, h3B, hdeg, hMA, hMB, ?_, ?_⟩
  · exact mul_left_cancel₀ hQ2_ne (by linear_combination htrA)
  · exact mul_left_cancel₀ hQ2_ne (by linear_combination htrB)

/-- Exact `Λ₁₂'` factorization on `H₁₂ ∩ {y₀ = μ(u₁)}` and projection to `T₀`. -/
theorem classAnc_h12_lambdaPrime_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {α β CA CB : MvPolynomial NonTop4 K} (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hΛ12A : clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0)
    (hΛ12B : clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0)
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
    ∃ M12A M12B : MvPolynomial NonTop4 K,
      w3Sub 0 ∉ M12A.vars ∧ w3Sub 0 ∉ M12B.vars ∧
      w3Sub 3 ∉ M12A.vars ∧ w3Sub 3 ∉ M12B.vars ∧
      w1Sub 2 ∉ M12A.vars ∧ w1Sub 2 ∉ M12B.vars ∧
      (∀ v : NonTop4, v ≠ w1Sub 1 → M12A.degreeOf v ≤ 1 ∧ M12B.degreeOf v ≤ 1) ∧
      clearOneSlot h12Collapse (w3Sub 0)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) =
          (rename shiftS1ToH13 α * X (w3Sub 3) + rename shiftS1ToH13 β) * M12A ∧
      clearOneSlot h12Collapse (w3Sub 0)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) =
          (rename shiftS1ToH13 α * X (w3Sub 3) + rename shiftS1ToH13 β) * M12B ∧
      rename tripleCollapse M12A =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) * CA ∧
      rename tripleCollapse M12B =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) * CB := by
  obtain ⟨MA, MB, h0A, h0B, h3A, h3B, h2A, h2B, hdeg, hMA, hMB, htrA, htrB⟩ :=
    classAnc_hPair_lambdaPrime_factor h h12Collapse (w3Sub 3) (w1Sub 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (funext (by decide)) (by decide)
      hα hcop hα_subW hβ_subW hΛ12A hΛ12B hCA_eq hCB_eq
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  have hQ3_ne : α₀ * X (w3Sub 3) + β₀ ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv (w3Sub 3)) h0
    have hα₀_sub : α₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
      rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
    have hβ₀_sub : β₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
      rw [Finset.mem_singleton.mp (hβ_subW hu)]; decide
    rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hα₀_sub h') (by decide)),
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hβ₀_sub h') (by decide))] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    exact ((map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα) hpd
  refine ⟨MA, MB, h0A, h0B, h3A, h3B, h2A, h2B, hdeg, hMA, hMB, ?_, ?_⟩
  · exact mul_left_cancel₀ hQ3_ne (by linear_combination htrA)
  · exact mul_left_cancel₀ hQ3_ne (by linear_combination htrB)

/-! ## 3. Resultant/coprimality elimination of `u₂` on a 2-slot rational locus -/

/-- **25-line `u₂`-elimination lemma (arbitrary characteristic):**
If `(topASub P, topBSub P)` vanish on the 2-slot rational graph
`{σ₁ = -mB(map₁, u)/mA(map₁, u), σ₂ = -mB(map₂, u)/mA(map₂, u)}` parameterized by `u`, where
`(mA, mB)` is coprime multiaffine in `fiveSurvivingVars`, then `w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars`
(otherwise eliminating `u` produces a common non-unit factor of `topASub P` and `topBSub P`). -/
theorem notMem_vars_u2_of_two_slot_locus [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {mA mB : MvPolynomial NonTop4 K} (hmA_ne : mA ≠ 0)
    (hm_cop : ∀ q, q ∣ mA → q ∣ mB → IsUnit q)
    (hmA_sub : mA.vars ⊆ fiveSurvivingVars) (hmB_sub : mB.vars ⊆ fiveSurvivingVars)
    (hm_deg : ∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1)
    (σ₁ σ₂ : NonTop4) (hσ12 : σ₁ ≠ σ₂)
    (map₁ map₂ : NonTop4 → NonTop4)
    (hinj₁ : Set.InjOn map₁ (fiveSurvivingVars.erase (w1Sub 2) : Set NonTop4))
    (hinj₂ : Set.InjOn map₂ (fiveSurvivingVars.erase (w1Sub 2) : Set NonTop4))
    (hdisj₁ : ∀ v ∈ fiveSurvivingVars.erase (w1Sub 2), map₁ v ≠ σ₁ ∧ map₁ v ≠ σ₂)
    (hdisj₂ : ∀ v ∈ fiveSurvivingVars.erase (w1Sub 2), map₂ v ≠ σ₁ ∧ map₂ v ≠ σ₂)
    (hlocus : ∀ (g : NonTop4 → K) (u : K),
      eval (update (g ∘ map₁) (w1Sub 2) u) mA ≠ 0 →
      eval (update (g ∘ map₂) (w1Sub 2) u) mA ≠ 0 →
      eval (update (update g σ₁ (-eval (update (g ∘ map₁) (w1Sub 2) u) mB /
            eval (update (g ∘ map₁) (w1Sub 2) u) mA))
          σ₂ (-eval (update (g ∘ map₂) (w1Sub 2) u) mB /
            eval (update (g ∘ map₂) (w1Sub 2) u) mA)) (topASub P) = 0 ∧
      eval (update (update g σ₁ (-eval (update (g ∘ map₁) (w1Sub 2) u) mB /
            eval (update (g ∘ map₁) (w1Sub 2) u) mA))
          σ₂ (-eval (update (g ∘ map₂) (w1Sub 2) u) mB /
            eval (update (g ∘ map₂) (w1Sub 2) u) mA)) (topBSub P) = 0) :
    w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars := by
  have hMA_P := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA_P w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA_P v
  by_contra hnot
  -- By contrapositive of `notMem_vars_of_coprime_wron_zero`, `W := pderiv u₂ mA * mB - mA * pderiv u₂ mB ≠ 0`
  have hW_ne : pderiv (w1Sub 2) mA * evalZeroVar (w1Sub 2) mB -
      evalZeroVar (w1Sub 2) mA * pderiv (w1Sub 2) mB ≠ 0 := by
    intro h0
    have hdecA := eq_X_mul_pderiv_add_evalZeroVar (hm_deg (w1Sub 2)).1
    have hdecB := eq_X_mul_pderiv_add_evalZeroVar (hm_deg (w1Sub 2)).2
    have hwm : mA * pderiv (w1Sub 2) mB = mB * pderiv (w1Sub 2) mA := by
      conv_lhs => rw [hdecA]
      conv_rhs => rw [hdecB]
      linear_combination -h0
    exact hnot (notMem_vars_of_coprime_wron_zero hmA_ne hm_cop (hm_deg _).1 (hm_deg _).2 hwm)
  -- Linear coefficients of `mA = p u + q`, `mB = r u + s` (vars `⊆ fiveSurvivingVars.erase u₂`)
  set p0 := pderiv (w1Sub 2) mA
  set q0 := evalZeroVar (w1Sub 2) mA
  set r0 := pderiv (w1Sub 2) mB
  set s0 := evalZeroVar (w1Sub 2) mB
  have hsub4 (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars)
      (hFd : F.degreeOf (w1Sub 2) ≤ 1) :
      (pderiv (w1Sub 2) F).vars ⊆ fiveSurvivingVars.erase (w1Sub 2) ∧
      (evalZeroVar (w1Sub 2) F).vars ⊆ fiveSurvivingVars.erase (w1Sub 2) := by
    constructor
    · intro v hv
      refine Finset.mem_erase.mpr ⟨fun e ↦ notMem_vars_pderiv_of_degreeOf_le_one hFd (e ▸ hv),
        hF (vars_pderiv_subset _ _ hv)⟩
    · intro v hv
      refine Finset.mem_erase.mpr ⟨fun e ↦ notMem_vars_evalZeroVar (w1Sub 2) F (e ▸ hv),
        hF (by
          rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
          have := degreeOf_evalZeroVar_le'' (w1Sub 2) v F; omega)⟩
  obtain ⟨hp0_sub, hq0_sub⟩ := hsub4 mA hmA_sub (hm_deg _).1
  obtain ⟨hr0_sub, hs0_sub⟩ := hsub4 mB hmB_sub (hm_deg _).2
  set W0 := p0 * s0 - q0 * r0
  have hW0_sub : W0.vars ⊆ fiveSurvivingVars.erase (w1Sub 2) := by
    intro v hv
    rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h' | h'
      · exact hp0_sub h'
      · exact hs0_sub h'
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h' | h'
      · exact hq0_sub h'
      · exact hr0_sub h'
  set p₁ := rename map₁ p0; set q₁ := rename map₁ q0
  set r₁ := rename map₁ r0; set s₁ := rename map₁ s0
  set p₂ := rename map₂ p0; set q₂ := rename map₂ q0
  set r₂ := rename map₂ r0; set s₂ := rename map₂ s0
  set W₁ := rename map₁ W0; set W₂ := rename map₂ W0
  have hW₁_eq : W₁ = p₁ * s₁ - q₁ * r₁ := by simp [W₁, W0, p₁, q₁, r₁, s₁]
  have hW₂_eq : W₂ = p₂ * s₂ - q₂ * r₂ := by simp [W₂, W0, p₂, q₂, r₂, s₂]
  have hW₁_ne : W₁ ≠ 0 := fun h0 ↦ hW_ne <|
    rename_eq_zero_of_injOn_vars hW0_sub hinj₁ h0
  have hW₂_ne : W₂ ≠ 0 := fun h0 ↦ hW_ne <|
    rename_eq_zero_of_injOn_vars hW0_sub hinj₂ h0
  have hno_σ₁ (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars.erase (w1Sub 2)) :
      σ₁ ∉ (rename map₁ F).vars ∧ σ₂ ∉ (rename map₁ F).vars ∧
      σ₁ ∉ (rename map₂ F).vars ∧ σ₂ ∉ (rename map₂ F).vars := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hv; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename map₁ F hv)
      exact (hdisj₁ u (hF hu)).1 heq
    · intro hv; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename map₁ F hv)
      exact (hdisj₁ u (hF hu)).2 heq
    · intro hv; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename map₂ F hv)
      exact (hdisj₂ u (hF hu)).1 heq
    · intro hv; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename map₂ F hv)
      exact (hdisj₂ u (hF hu)).2 heq
  set αR := p₁ * (q₂ * X σ₂ + s₂) - q₁ * (p₂ * X σ₂ + r₂)
  set βR := r₁ * (q₂ * X σ₂ + s₂) - s₁ * (p₂ * X σ₂ + r₂)
  have hden2_ne : p₂ * X σ₂ + r₂ ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv σ₂) h0
    rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (hno_σ₁ p0 hp0_sub).2.2.2,
      pderiv_eq_zero_of_notMem_vars (hno_σ₁ r0 hr0_sub).2.2.2] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    have hr20 : r₂ = 0 := by rwa [hpd, zero_mul, zero_add] at h0
    exact hW₂_ne (by rw [hW₂_eq, hpd, hr20]; ring)
  have hαR_ne : αR ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv σ₂) h0
    rw [map_zero, map_sub, Derivation.leibniz, Derivation.leibniz, map_add, map_add,
      Derivation.leibniz, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (hno_σ₁ p0 hp0_sub).2.1,
      pderiv_eq_zero_of_notMem_vars (hno_σ₁ q0 hq0_sub).2.1,
      pderiv_eq_zero_of_notMem_vars (hno_σ₁ q0 hq0_sub).2.2.2,
      pderiv_eq_zero_of_notMem_vars (hno_σ₁ s0 hs0_sub).2.2.2,
      pderiv_eq_zero_of_notMem_vars (hno_σ₁ p0 hp0_sub).2.2.2,
      pderiv_eq_zero_of_notMem_vars (hno_σ₁ r0 hr0_sub).2.2.2] at hpd
    simp only [smul_eq_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add] at hpd
    have hconst : p₁ * s₂ - q₁ * r₂ = 0 := by
      have h1 : αR = (p₁ * q₂ - q₁ * p₂) * X σ₂ + (p₁ * s₂ - q₁ * r₂) := by dsimp only [αR]; ring
      rw [h0, hpd, zero_mul, zero_add] at h1; exact h1.symm
    have hp10 : p₁ = 0 := (mul_eq_zero.mp (show W₂ * p₁ = 0 by
      rw [hW₂_eq]; linear_combination p₂ * hconst - r₂ * hpd)).resolve_left hW₂_ne
    have hq10 : q₁ = 0 := (mul_eq_zero.mp (show W₂ * q₁ = 0 by
      rw [hW₂_eq]; linear_combination q₂ * hconst - s₂ * hpd)).resolve_left hW₂_ne
    exact hW₁_ne (by rw [hW₁_eq, hp10, hq10]; ring)
  have hαR_no1 : σ₁ ∉ αR.vars := by
    intro hv; dsimp only [αR] at hv
    rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h' | h'
      · exact (hno_σ₁ p0 hp0_sub).1 h'
      · rcases Finset.mem_union.mp (vars_add_subset _ _ h') with h'' | h''
        · rcases Finset.mem_union.mp (vars_mul _ _ h'') with h3 | h3
          · exact (hno_σ₁ q0 hq0_sub).2.2.1 h3
          · rw [vars_X] at h3; exact hσ12 (Finset.mem_singleton.mp h3)
        · exact (hno_σ₁ s0 hs0_sub).2.2.1 h''
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h' | h'
      · exact (hno_σ₁ q0 hq0_sub).1 h'
      · rcases Finset.mem_union.mp (vars_add_subset _ _ h') with h'' | h''
        · rcases Finset.mem_union.mp (vars_mul _ _ h'') with h3 | h3
          · exact (hno_σ₁ p0 hp0_sub).2.2.1 h3
          · rw [vars_X] at h3; exact hσ12 (Finset.mem_singleton.mp h3)
        · exact (hno_σ₁ r0 hr0_sub).2.2.1 h''
  have hβR_no1 : σ₁ ∉ βR.vars := by
    intro hv; dsimp only [βR] at hv
    rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h' | h'
      · exact (hno_σ₁ r0 hr0_sub).1 h'
      · rcases Finset.mem_union.mp (vars_add_subset _ _ h') with h'' | h''
        · rcases Finset.mem_union.mp (vars_mul _ _ h'') with h3 | h3
          · exact (hno_σ₁ q0 hq0_sub).2.2.1 h3
          · rw [vars_X] at h3; exact hσ12 (Finset.mem_singleton.mp h3)
        · exact (hno_σ₁ s0 hs0_sub).2.2.1 h''
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h' | h'
      · exact (hno_σ₁ s0 hs0_sub).1 h'
      · rcases Finset.mem_union.mp (vars_add_subset _ _ h') with h'' | h''
        · rcases Finset.mem_union.mp (vars_mul _ _ h'') with h3 | h3
          · exact (hno_σ₁ p0 hp0_sub).2.2.1 h3
          · rw [vars_X] at h3; exact hσ12 (Finset.mem_singleton.mp h3)
        · exact (hno_σ₁ r0 hr0_sub).2.2.1 h''
  -- On the Zariski-open `αR * (p₂ * X σ₂ + r₂) * W₂ ≠ 0`, `clearOneSlot id σ₁ αR βR (A, B) = (0, 0)`!
  have hcl_AB (R : MvPolynomial NonTop4 K) (hR : R.degreeOf σ₁ ≤ 1)
      (hRloc : ∀ (g : NonTop4 → K) (u : K),
        eval (update (g ∘ map₁) (w1Sub 2) u) mA ≠ 0 →
        eval (update (g ∘ map₂) (w1Sub 2) u) mA ≠ 0 →
        eval (update (update g σ₁ (-eval (update (g ∘ map₁) (w1Sub 2) u) mB /
              eval (update (g ∘ map₁) (w1Sub 2) u) mA))
            σ₂ (-eval (update (g ∘ map₂) (w1Sub 2) u) mB /
              eval (update (g ∘ map₂) (w1Sub 2) u) mA)) R = 0) :
      clearOneSlot id σ₁ αR βR R = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero hαR_ne hden2_ne) hW₂_ne) fun g hg ↦ ?_
    rw [map_mul, map_mul] at hg
    have hαg := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg).1).1
    have hdeng := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg).1).2
    have hW2g := (mul_ne_zero_iff.mp hg).2
    rw [eval_clearOneSlot id σ₁ αR βR hR g hαg, Function.comp_id]
    have hden_val : eval g p₂ * g σ₂ + eval g r₂ ≠ 0 := by
      simpa [map_add, map_mul, eval_X] using hdeng
    set u : K := -(eval g q₂ * g σ₂ + eval g s₂) / (eval g p₂ * g σ₂ + eval g r₂)
    have hev_lin (F : MvPolynomial NonTop4 K) (hFd : F.degreeOf (w1Sub 2) ≤ 1)
        (mp : NonTop4 → NonTop4) :
        eval (update (g ∘ mp) (w1Sub 2) u) F =
          eval g (rename mp (pderiv (w1Sub 2) F)) * u + eval g (rename mp (evalZeroVar (w1Sub 2) F)) := by
      rw [eval_update_of_degreeOf_le_one hFd (g ∘ mp) u, eval_rename, eval_rename, eval_evalZeroVar]
      ring
    have ha₁ : eval (update (g ∘ map₁) (w1Sub 2) u) mA =
        -eval g αR / (eval g p₂ * g σ₂ + eval g r₂) := by
      have hlin : eval (update (g ∘ map₁) (w1Sub 2) u) mA = eval g p₁ * u + eval g q₁ :=
        hev_lin mA (hm_deg _).1 map₁
      rw [hlin, eq_div_iff hden_val]; dsimp only [u, αR]
      simp only [map_sub, map_mul, map_add, eval_X]
      rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hden_val]; ring
    have hb₁ : eval (update (g ∘ map₁) (w1Sub 2) u) mB =
        -eval g βR / (eval g p₂ * g σ₂ + eval g r₂) := by
      have hlin : eval (update (g ∘ map₁) (w1Sub 2) u) mB = eval g r₁ * u + eval g s₁ :=
        hev_lin mB (hm_deg _).2 map₁
      rw [hlin, eq_div_iff hden_val]; dsimp only [u, βR]
      simp only [map_sub, map_mul, map_add, eval_X]
      rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hden_val]; ring
    have ha₂ : eval (update (g ∘ map₂) (w1Sub 2) u) mA =
        -eval g W₂ / (eval g p₂ * g σ₂ + eval g r₂) := by
      have hlin : eval (update (g ∘ map₂) (w1Sub 2) u) mA = eval g p₂ * u + eval g q₂ :=
        hev_lin mA (hm_deg _).1 map₂
      rw [hlin, eq_div_iff hden_val]; dsimp only [u]; rw [hW₂_eq]; simp only [map_sub, map_mul]
      rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hden_val]; ring
    have hb₂ : eval (update (g ∘ map₂) (w1Sub 2) u) mB =
        g σ₂ * eval g W₂ / (eval g p₂ * g σ₂ + eval g r₂) := by
      have hlin : eval (update (g ∘ map₂) (w1Sub 2) u) mB = eval g r₂ * u + eval g s₂ :=
        hev_lin mB (hm_deg _).2 map₂
      rw [hlin, eq_div_iff hden_val]; dsimp only [u]; rw [hW₂_eq]; simp only [map_sub, map_mul]
      rw [add_mul, mul_div_assoc', div_mul_cancel₀ _ hden_val]; ring
    have ha₁_ne : eval (update (g ∘ map₁) (w1Sub 2) u) mA ≠ 0 := by
      rw [ha₁]; exact div_ne_zero (neg_ne_zero.mpr hαg) hden_val
    have ha₂_ne : eval (update (g ∘ map₂) (w1Sub 2) u) mA ≠ 0 := by
      rw [ha₂]; exact div_ne_zero (neg_ne_zero.mpr hW2g) hden_val
    have hrat₁ : -eval (update (g ∘ map₁) (w1Sub 2) u) mB /
        eval (update (g ∘ map₁) (w1Sub 2) u) mA = -eval g βR / eval g αR := by
      rw [ha₁, hb₁]; field_simp [hαg, hden_val]
    have hrat₂ : -eval (update (g ∘ map₂) (w1Sub 2) u) mB /
        eval (update (g ∘ map₂) (w1Sub 2) u) mA = g σ₂ := by
      rw [ha₂, hb₂, div_eq_iff (div_ne_zero (neg_ne_zero.mpr hW2g) hden_val)]
      ring
    have hpt := hRloc g u ha₁_ne ha₂_ne
    rw [hrat₁, hrat₂] at hpt
    have hupd : update (update g σ₁ (-eval g βR / eval g αR)) σ₂ (g σ₂) =
        update g σ₁ (-eval g βR / eval g αR) := by
      funext v
      by_cases hv : v = σ₂
      · subst hv; rw [update_self, update_of_ne hσ12.symm]
      · rw [update_of_ne hv]
    rw [hupd] at hpt
    rw [hpt, mul_zero]
  have hclA := hcl_AB (topASub P) (hAdeg _) fun g u h1 h2 ↦ (hlocus g u h1 h2).1
  have hclB := hcl_AB (topBSub P) (hBdeg _) fun g u h1 h2 ↦ (hlocus g u h1 h2).2
  obtain ⟨d, pA, pB, hd_ne, hpA_ne, hαR_eq, hβR_eq, hp_cop⟩ := exists_coprime_factor αR βR hαR_ne
  have hpA_no1 : σ₁ ∉ pA.vars := notMem_vars_of_dvd hαR_ne ⟨d, by rw [hαR_eq, mul_comm]⟩ hαR_no1
  have hpB_no1 : σ₁ ∉ pB.vars := by
    by_cases h0 : pB = 0
    · rw [h0, vars_0]; exact Finset.notMem_empty _
    · exact notMem_vars_of_dvd (hβR_eq ▸ mul_ne_zero hd_ne h0) ⟨d, by rw [hβR_eq, mul_comm]⟩ hβR_no1
  have hcl_p (R : MvPolynomial NonTop4 K) (hcl : clearOneSlot id σ₁ αR βR R = 0) :
      clearOneSlot id σ₁ pA pB R = 0 := by
    have hfac : clearOneSlot id σ₁ αR βR R = d * clearOneSlot id σ₁ pA pB R := by
      unfold clearOneSlot; rw [hαR_eq, hβR_eq]; ring
    exact (mul_eq_zero.mp (hfac.symm.trans hcl)).resolve_left hd_ne
  have hclA' := hcl_p (topASub P) hclA
  have hclB' := hcl_p (topBSub P) hclB
  unfold clearOneSlot at hclA' hclB'; simp only [rename_id, AlgHom.id_apply] at hclA' hclB'
  have hdvdA := dvd_of_linear_graph_rel hpA_ne hp_cop (hAdeg σ₁) (sub_eq_zero.mp hclA')
  have hdvdB := dvd_of_linear_graph_rel hpA_ne hp_cop (hBdeg σ₁) (sub_eq_zero.mp hclB')
  have hunit := (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).2.2 (pA * X σ₁ + pB) hdvdA hdvdB
  have hc := eq_C_of_isUnit hunit
  have hpd := congrArg (pderiv σ₁) hc
  rw [pderiv_C, map_add, Derivation.leibniz, pderiv_X_self,
    pderiv_eq_zero_of_notMem_vars hpA_no1, pderiv_eq_zero_of_notMem_vars hpB_no1] at hpd
  simp only [smul_eq_mul, mul_one, zero_mul, mul_zero, add_zero] at hpd
  exact hpA_ne hpd

/-! ## 4. `π₂₃(μ)` Branch-1A Locus Theorem (when `w₀₂` or `w₀₃` is alive in `(MA, MB)`) -/

private abbrev w234 : InitialVertex 4 := edgeY5 0 1 (by decide)
private abbrev w134 : InitialVertex 4 := edgeY5 0 2 (by decide)
private abbrev w124 : InitialVertex 4 := edgeY5 0 3 (by decide)
private abbrev w034 : InitialVertex 4 := edgeY5 1 2 (by decide)
private abbrev w024 : InitialVertex 4 := edgeY5 1 3 (by decide)

private def pi23Base (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 4 then w1Init 3 else w

private def inclPi23U0 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
    pi23Base ⟨Fin.insertNth 0 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 1
  else if u = w3Sub 2 then w1Init 2
  else w1Init 4

private theorem inclPi23U0_injective : Injective inclPi23U0 := by decide

private def inclPi23U1 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
    pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 0
  else if u = w3Sub 2 then w1Init 2
  else w1Init 4

private theorem inclPi23U1_injective : Injective inclPi23U1 := by decide

private theorem pi23_lower_fac23 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 → ∀ u : NonTop4,
    pi23Base (lowerInitSub k u) = collEmb pi23Base pairCollapse23 k (pairCollapse23 u) := by decide

private theorem collEmb_pi23_23_injective : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 →
    Injective (collEmb pi23Base pairCollapse23 k) := by decide

private theorem pi23_lower_free_inj : ∀ k : Fin 5, k = 3 ∨ k = 4 →
    Injective (pi23Base ∘ lowerInitSub k) := by decide

set_option maxHeartbeats 2400000 in
/-- **Theorem A (`π₂₃(μ)` Branch-1A Locus):**
If `w₀₂` or `w₀₃` is alive in `(MA, MB)`, then on `π₂₃(μ)` upper `0` is degenerate,
`w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars`, and `(topASub P, topBSub P)` vanish identically on
`J_F^{(23)} = {y₀ = -mB(b, u₁, u₂, u₃)/mA(...), y₁ = -mB(b, u₀, u₂, u₃)/mA(...)}`. -/
theorem pi23_branch1A_locus_of_w02_or_w03_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {α β MA MB g mA mB : MvPolynomial NonTop4 K}
    (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hα_W : α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1)
    (hβ_W : β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hΛ23A : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0)
    (hΛ23B : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0)
    (hg_ne : g ≠ 0) (hmA_ne : mA ≠ 0)
    (hMA_eq_gm : MA = g * mA) (hMB_eq_gm : MB = g * mB)
    (hm_cop : ∀ q, q ∣ mA → q ∣ mB → IsUnit q)
    (hmA_sub : mA.vars ⊆ fiveSurvivingVars) (hmB_sub : mB.vars ⊆ fiveSurvivingVars)
    (hm_deg : ∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1)
    (hMA_cl : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MA)
    (hMB_cl : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MB)
    (halive : pderiv (w2Sub 0 2 (by decide)) MA * MB - MA * pderiv (w2Sub 0 2 (by decide)) MB ≠ 0 ∨
              pderiv (w2Sub 0 3 (by decide)) MA * MB - MA * pderiv (w2Sub 0 3 (by decide)) MB ≠ 0) :
    (w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars) ∧
    (∀ (gp : NonTop4 → K),
      let map1 : NonTop4 → NonTop4 := fun v ↦
        if v = w1Sub 0 then bSub
        else if v = w2Sub 0 1 (by decide) then w1Sub 1
        else if v = w2Sub 0 2 (by decide) then w1Sub 2
        else if v = w2Sub 0 3 (by decide) then w1Sub 3
        else v
      let map2 : NonTop4 → NonTop4 := fun v ↦
        if v = w1Sub 0 then bSub
        else if v = w2Sub 0 1 (by decide) then w1Sub 0
        else if v = w2Sub 0 2 (by decide) then w1Sub 2
        else if v = w2Sub 0 3 (by decide) then w1Sub 3
        else v
      eval (gp ∘ map1) mA ≠ 0 → eval (gp ∘ map2) mA ≠ 0 →
      eval (update (update gp (w3Sub 0) (-eval (gp ∘ map1) mB / eval (gp ∘ map1) mA))
          (w3Sub 1) (-eval (gp ∘ map2) mB / eval (gp ∘ map2) mA)) (topASub P) = 0 ∧
      eval (update (update gp (w3Sub 0) (-eval (gp ∘ map1) mB / eval (gp ∘ map1) mA))
          (w3Sub 1) (-eval (gp ∘ map2) mB / eval (gp ∘ map2) mA)) (topBSub P) = 0) := by
  have hMA_P := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA_P w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA_P v
  set α₂₃ := rename shiftS1ToH23 α
  set β₂₃ := rename shiftS1ToH23 β
  have hα₂₃_eq : α₂₃ = rename swapW12U2Equiv α :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      rw [Finset.mem_singleton.mp (hα_subW hv)]; decide
  have hβ₂₃_eq : β₂₃ = rename swapW12U2Equiv β :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      rw [Finset.mem_singleton.mp (hβ_subW hv)]; decide
  have hα₂₃_ne : α₂₃ ≠ 0 := by
    rw [hα₂₃_eq]; exact (map_ne_zero_iff _ (rename_injective _ swapW12U2Equiv.injective)).mpr hα
  have hcop₂₃ : ∀ q, q ∣ α₂₃ → q ∣ β₂₃ → IsUnit q := by
    rw [hα₂₃_eq, hβ₂₃_eq]; exact coprime_rename_of_equiv swapW12U2Equiv hcop
  have hα₂₃_sub : α₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv; rw [hα₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv α hv)
    rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
  have hβ₂₃_sub : β₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv; rw [hβ₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv β hv)
    rw [Finset.mem_singleton.mp (hβ_subW hu)]; decide
  have hα₂₃_d : α₂₃.degreeOf (w1Sub 2) ≤ 1 := by
    rw [hα₂₃_eq]
    have h1 := degreeOf_rename_le_of_unique_preimage swapW12U2Equiv α (w2Sub 1 2 (by decide))
      (fun x hx ↦ swapW12U2Equiv.injective hx)
    have hs : swapW12U2Equiv (w2Sub 1 2 (by decide)) = w1Sub 2 := by decide
    rw [hs] at h1; exact h1.trans hα_W
  have hβ₂₃_d : β₂₃.degreeOf (w1Sub 2) ≤ 1 := by
    rw [hβ₂₃_eq]
    have h1 := degreeOf_rename_le_of_unique_preimage swapW12U2Equiv β (w2Sub 1 2 (by decide))
      (fun x hx ↦ swapW12U2Equiv.injective hx)
    have hs : swapW12U2Equiv (w2Sub 1 2 (by decide)) = w1Sub 2 := by decide
    rw [hs] at h1; exact h1.trans hβ_W
  have hW_μ₂₃ : pderiv (w1Sub 2) α₂₃ * β₂₃ - α₂₃ * pderiv (w1Sub 2) β₂₃ ≠ 0 := by
    intro h0
    have ⟨h1, h2⟩ := notMem_vars_of_coprime_wron_zero hα₂₃_ne hcop₂₃ hα₂₃_d hβ₂₃_d (by linear_combination -h0)
    rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
      subst hvW
      have hm := (mem_vars_rename_of_injective swapW12U2Equiv.injective α _).mpr hv
      rw [← hα₂₃_eq] at hm; exact h1 ((by decide : swapW12U2Equiv (w2Sub 1 2 (by decide)) = w1Sub 2) ▸ hm)
    · have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
      subst hvW
      have hm := (mem_vars_rename_of_injective swapW12U2Equiv.injective β _).mpr hv
      rw [← hβ₂₃_eq] at hm; exact h2 ((by decide : swapW12U2Equiv (w2Sub 1 2 (by decide)) = w1Sub 2) ▸ hm)
  -- Renamings on `π₂₃`
  set αu : MvPolynomial (InitialVertex 4) K := rename (pi23Base ∘ lowerInitSub 1) α₂₃
  set βu : MvPolynomial (InitialVertex 4) K := rename (pi23Base ∘ lowerInitSub 1) β₂₃
  set M1A := rename (pi23Base ∘ lowerInitSub 1) MA
  set M1B := rename (pi23Base ∘ lowerInitSub 1) MB
  set M2A := rename (pi23Base ∘ lowerInitSub 2) MA
  set M2B := rename (pi23Base ∘ lowerInitSub 2) MB
  set m1A := rename (pi23Base ∘ lowerInitSub 1) mA
  set m1B := rename (pi23Base ∘ lowerInitSub 1) mB
  set m2A := rename (pi23Base ∘ lowerInitSub 2) mA
  set m2B := rename (pi23Base ∘ lowerInitSub 2) mB
  set A3 := rename (pi23Base ∘ lowerInitSub 3) (topASub P)
  set B3 := rename (pi23Base ∘ lowerInitSub 3) (topBSub P)
  set A4 := rename (pi23Base ∘ lowerInitSub 4) (topASub P)
  set B4 := rename (pi23Base ∘ lowerInitSub 4) (topBSub P)
  have hαu_sub : αu.vars ⊆ ({w1Init 3} : Finset (InitialVertex 4)) := by
    intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hw)
    rw [Finset.mem_singleton.mp (hα₂₃_sub hv)]; decide
  have hβu_sub : βu.vars ⊆ ({w1Init 3} : Finset (InitialVertex 4)) := by
    intro w hw; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hw)
    rw [Finset.mem_singleton.mp (hβ₂₃_sub hv)]; decide
  have hαu_eq : αu = rename (lowerInitSub 1) α₂₃ :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      rw [Finset.mem_singleton.mp (hα₂₃_sub hv)]; decide
  have hβu_eq : βu = rename (lowerInitSub 1) β₂₃ :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      rw [Finset.mem_singleton.mp (hβ₂₃_sub hv)]; decide
  have hαu_ne : αu ≠ 0 := by
    rw [hαu_eq]; exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 1))).mpr hα₂₃_ne
  have hαu_d : αu.degreeOf (w1Init 3) ≤ 1 := by
    rw [hαu_eq]
    have h1 := degreeOf_rename_le_of_unique_preimage (lowerInitSub 1) α₂₃ (w1Sub 2)
      (fun x hx ↦ lowerInitSub_injective 1 hx)
    have hs : lowerInitSub 1 (w1Sub 2) = w1Init 3 := by decide
    rw [hs] at h1; exact h1.trans hα₂₃_d
  have hβu_d : βu.degreeOf (w1Init 3) ≤ 1 := by
    rw [hβu_eq]
    have h1 := degreeOf_rename_le_of_unique_preimage (lowerInitSub 1) β₂₃ (w1Sub 2)
      (fun x hx ↦ lowerInitSub_injective 1 hx)
    have hs : lowerInitSub 1 (w1Sub 2) = w1Init 3 := by decide
    rw [hs] at h1; exact h1.trans hβ₂₃_d
  have hW_μu : pderiv (w1Init 3) αu * βu - αu * pderiv (w1Init 3) βu ≠ 0 := by
    rw [hαu_eq, hβu_eq]
    have hs : lowerInitSub 1 (w1Sub 2) = w1Init 3 := by decide
    have hu : ∀ x : NonTop4, lowerInitSub 1 x = lowerInitSub 1 (w1Sub 2) ↔ x = w1Sub 2 :=
      fun x ↦ ⟨fun hx ↦ lowerInitSub_injective 1 hx, fun hx ↦ hx ▸ rfl⟩
    rw [← hs, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, ← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 1))).mpr hW_μ₂₃
  -- Use `(mA, mB)` directly! Notice `mA, mB` avoid `w1Sub 3` and have `degreeOf ≤ 1` in ALL variables!
  have hm_alive : pderiv (w2Sub 0 2 (by decide)) mA * mB - mA * pderiv (w2Sub 0 2 (by decide)) mB ≠ 0 ∨
      pderiv (w2Sub 0 3 (by decide)) mA * mB - mA * pderiv (w2Sub 0 3 (by decide)) mB ≠ 0 := by
    have hW (v : NonTop4) :
        pderiv v MA * MB - MA * pderiv v MB = g ^ 2 * (pderiv v mA * mB - mA * pderiv v mB) := by
      rw [hMA_eq_gm, hMB_eq_gm, Derivation.leibniz, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rcases halive with h2 | h3
    · left; rw [hW] at h2; exact right_ne_zero_of_mul h2
    · right; rw [hW] at h3; exact right_ne_zero_of_mul h3
  have hm1_eq (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
      rename (pi23Base ∘ lowerInitSub 1) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      exact (by decide : ∀ v ∈ fiveSurvivingVars,
        pi23Base (lowerInitSub 1 v) = lowerInitSub 1 v) v (hF hv)
  have hm2_eq (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
      rename (pi23Base ∘ lowerInitSub 2) F = rename (lowerInitSub 2) F :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      exact (by decide : ∀ v ∈ fiveSurvivingVars,
        pi23Base (lowerInitSub 2 v) = lowerInitSub 2 v) v (hF hv)
  have hm1A_ne : m1A ≠ 0 := by
    dsimp only [m1A]; rw [hm1_eq mA hmA_sub]
    exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 1))).mpr hmA_ne
  have hm2A_ne : m2A ≠ 0 := by
    dsimp only [m2A]; rw [hm2_eq mA hmA_sub]
    exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 2))).mpr hmA_ne
  have hMA_ne : MA ≠ 0 := hMA_eq_gm ▸ mul_ne_zero hg_ne hmA_ne
  have hg_no3 : w1Sub 3 ∉ g.vars := by
    -- Wait: we only need `g₁, g₂ ≠ 0`, i.e., `M1A ≠ 0` and `M2A ≠ 0`!
    -- Since `pairCollapse23` maps `w1Sub 3 ↦ w1Sub 2`, check `w1Sub 3 ∉ MA.vars` directly from `hMA_cl`:
    have hno3_cl : w1Sub 3 ∉ (clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ (topASub P)).vars := by
      intro hv; unfold clearOneSlot at hv
      rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hr
        · exact (by decide : w1Sub 3 ≠ w1Sub 2) (Finset.mem_singleton.mp (hα₂₃_sub ha))
        · obtain ⟨x, _, heq⟩ := Finset.mem_image.mp (vars_rename pairCollapse23 _ hr)
          exact (by decide : ∀ x : NonTop4, pairCollapse23 x ≠ w1Sub 3) x heq
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with hb | hr
        · exact (by decide : w1Sub 3 ≠ w1Sub 2) (Finset.mem_singleton.mp (hβ₂₃_sub hb))
        · obtain ⟨x, _, heq⟩ := Finset.mem_image.mp (vars_rename pairCollapse23 _ hr)
          exact (by decide : ∀ x : NonTop4, pairCollapse23 x ≠ w1Sub 3) x heq
    have hQ1_ne : α₂₃ * X (w3Sub 1) + β₂₃ ≠ 0 := by
      intro h0; have hpd := congrArg (pderiv (w3Sub 1)) h0
      rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hα₂₃_sub h') (by decide)),
        pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hβ₂₃_sub h') (by decide))] at hpd
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
      exact hα₂₃_ne hpd
    have hMA_no3 : w1Sub 3 ∉ MA.vars :=
      notMem_vars_of_dvd (hMA_cl ▸ mul_ne_zero hQ1_ne hMA_ne)
        ⟨α₂₃ * X (w3Sub 1) + β₂₃, by rw [hMA_cl, mul_comm]⟩ hno3_cl
    exact notMem_vars_of_dvd hMA_ne ⟨mA, hMA_eq_gm⟩ hMA_no3
  have hM1A_ne : M1A ≠ 0 := by
    have h1 : M1A = rename (lowerInitSub 1) MA :=
      rename_eq_of_eq_on_vars fun v hv ↦ by
        have hv3 : v ≠ w1Sub 3 := fun e ↦ by
          have hm : w1Sub 3 ∉ MA.vars := by
            rw [hMA_eq_gm]; intro hm
            rcases Finset.mem_union.mp (vars_mul _ _ hm) with h' | h'
            · exact hg_no3 h'
            · exact absurd (hmA_sub h') (by decide)
          exact hm (e ▸ hv)
        exact (by decide : ∀ v : NonTop4, v ≠ w1Sub 3 → pi23Base (lowerInitSub 1 v) = lowerInitSub 1 v) v hv3
    rw [h1]; exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 1))).mpr hMA_ne
  have hM2A_ne : M2A ≠ 0 := by
    have h1 : M2A = rename (lowerInitSub 2) MA :=
      rename_eq_of_eq_on_vars fun v hv ↦ by
        have hv3 : v ≠ w1Sub 3 := fun e ↦ by
          have hm : w1Sub 3 ∉ MA.vars := by
            rw [hMA_eq_gm]; intro hm
            rcases Finset.mem_union.mp (vars_mul _ _ hm) with h' | h'
            · exact hg_no3 h'
            · exact absurd (hmA_sub h') (by decide)
          exact hm (e ▸ hv)
        exact (by decide : ∀ v : NonTop4, v ≠ w1Sub 3 → pi23Base (lowerInitSub 2 v) = lowerInitSub 2 v) v hv3
    rw [h1]; exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 2))).mpr hMA_ne
  have htopA_ne : topASub P ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P (w3Sub 0) (by simp [wronskianSub, h0])
  have hA3_ne : A3 ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (pi23_lower_free_inj 3 (Or.inl rfl)))).mpr htopA_ne
  have hA4_ne : A4 ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (pi23_lower_free_inj 4 (Or.inr rfl)))).mpr htopA_ne
  have hW_free (k : Fin 5) (hk : k = 3 ∨ k = 4) (σ : NonTop4) :
      rename (pi23Base ∘ lowerInitSub k) (wronskianSub P σ) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (pi23_lower_free_inj k hk))).mpr
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P σ)
  -- Evaluation on `π₂₃(μ)`: `dπ a` sets `w234 = w134 = -βu/αu`
  let dπ (a : InitialData 4 K) : InitialData 4 K :=
    update (update (a ∘ pi23Base) w234 (-eval a βu / eval a αu)) w134 (-eval a βu / eval a αu)
  have hdπ_at (a : InitialData 4 K) (v : InitialVertex 4) (h1 : v ≠ w234) (h2 : v ≠ w134) :
      dπ a v = a (pi23Base v) := by
    simp only [dπ, update_of_ne h2, update_of_ne h1, comp_apply]
  -- Lower `0` is degenerate on `dπ a` (`L₀ ∈ Λ₂₃`)
  have hL0_deg (a : InitialData 4 K) (hαa : eval a αu ≠ 0) :
      eval (dπ a) (lowerA4 (polyFn P) 0) = 0 ∧ eval (dπ a) (lowerB4 (polyFn P) 0) = 0 := by
    have hα_0 : eval (a ∘ pi23Base ∘ lowerInitSub 0) α₂₃ = eval a αu := by
      dsimp only [αu]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hα₂₃_sub hv)]; exact congrArg a (by decide)
    have hβ_0 : eval (a ∘ pi23Base ∘ lowerInitSub 0) β₂₃ = eval a βu := by
      dsimp only [βu]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hβ₂₃_sub hv)]; exact congrArg a (by decide)
    have hcomp0 : dπ a ∘ lowerInitSub 0 =
        update (update ((a ∘ pi23Base ∘ lowerInitSub 0) ∘ pairCollapse23)
          (w3Sub 0) (-eval a βu / eval a αu)) (w3Sub 1) (-eval a βu / eval a αu) := by
      funext u
      by_cases hu0 : u = w3Sub 0
      · subst hu0
        have h1 : lowerInitSub 0 (w3Sub 0) = w234 := by decide
        rw [comp_apply, h1, show dπ a w234 = -eval a βu / eval a αu by
          simp [dπ, (by decide : w234 ≠ w134)], update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), update_self]
      · by_cases hu1 : u = w3Sub 1
        · subst hu1
          have h1 : lowerInitSub 0 (w3Sub 1) = w134 := by decide
          rw [comp_apply, h1, show dπ a w134 = -eval a βu / eval a αu by simp [dπ], update_self]
        · have hne1 : lowerInitSub 0 u ≠ w234 :=
            (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → lowerInitSub 0 u ≠ w234) u hu0
          have hne2 : lowerInitSub 0 u ≠ w134 :=
            (by decide : ∀ u : NonTop4, u ≠ w3Sub 1 → lowerInitSub 0 u ≠ w134) u hu1
          have hpc : pi23Base (lowerInitSub 0 u) = pi23Base (lowerInitSub 0 (pairCollapse23 u)) :=
            (by decide : ∀ u : NonTop4, pi23Base (lowerInitSub 0 u) = pi23Base (lowerInitSub 0 (pairCollapse23 u))) u
          rw [comp_apply, hdπ_at a _ hne1 hne2, update_of_ne hu1, update_of_ne hu0, comp_apply,
            comp_apply, comp_apply, hpc]
    have hvan (R : MvPolynomial NonTop4 K) (hR0 : R.degreeOf (w3Sub 0) ≤ 1) (hR1 : R.degreeOf (w3Sub 1) ≤ 1)
        (hΛ : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1) α₂₃ β₂₃ R = 0) :
        eval (dπ a ∘ lowerInitSub 0) R = 0 := by
      have hev := congrArg (MvPolynomial.eval (a ∘ pi23Base ∘ lowerInitSub 0)) hΛ
      rw [map_zero, eval_clearTwoSlots pairCollapse23 (by decide) α₂₃ β₂₃
        hR0 hR1 _ (hα_0.symm ▸ hαa), hα_0, hβ_0, ← hcomp0] at hev
      exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 hαa)
    rw [lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename, eval_rename]
    exact ⟨hvan _ (hAdeg _) (hAdeg _) hΛ23A, hvan _ (hBdeg _) (hBdeg _) hΛ23B⟩
  -- Lowers `1, 2` on `dπ a`: `αu · (A_k, B_k) = Q₁(u, w034) · (M_kA, M_kB)`!
  set Q1u : MvPolynomial (InitialVertex 4) K := αu * X w034 + βu
  have hQ1u_ne : Q1u ≠ 0 := by
    intro h0; have hpd := congrArg (pderiv w034) h0
    rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide)),
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hβu_sub h') (by decide))] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    exact hαu_ne hpd
  have hL12_eval (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (k : Fin 5) (hk : k = 1 ∨ k = 2) :
      eval a αu * eval (dπ a) (lowerA4 (polyFn P) k) =
        eval a Q1u * eval a (rename (pi23Base ∘ lowerInitSub k) MA) ∧
      eval a αu * eval (dπ a) (lowerB4 (polyFn P) k) =
        eval a Q1u * eval a (rename (pi23Base ∘ lowerInitSub k) MB) := by
    have hα_k : eval (a ∘ pi23Base ∘ lowerInitSub k) α₂₃ = eval a αu := by
      dsimp only [αu]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hα₂₃_sub hv)]
        rcases hk with rfl | rfl <;> exact congrArg a (by decide)
    have hβ_k : eval (a ∘ pi23Base ∘ lowerInitSub k) β₂₃ = eval a βu := by
      dsimp only [βu]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hβ₂₃_sub hv)]
        rcases hk with rfl | rfl <;> exact congrArg a (by decide)
    have hcompk : dπ a ∘ lowerInitSub k =
        update ((a ∘ pi23Base ∘ lowerInitSub k) ∘ pairCollapse23)
          (w3Sub 0) (-eval a βu / eval a αu) := by
      funext u
      by_cases hu0 : u = w3Sub 0
      · subst hu0; rw [update_self, comp_apply]
        rcases hk with rfl | rfl
        · have h1 : lowerInitSub 1 (w3Sub 0) = w234 := by decide
          rw [h1]; simp [dπ, (by decide : w234 ≠ w134)]
        · have h1 : lowerInitSub 2 (w3Sub 0) = w134 := by decide
          rw [h1]; simp [dπ]
      · have hne1 : lowerInitSub k u ≠ w234 :=
          (by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 → ∀ u : NonTop4, u ≠ w3Sub 0 →
            lowerInitSub k u ≠ w234) k hk u hu0
        have hne2 : lowerInitSub k u ≠ w134 :=
          (by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 → ∀ u : NonTop4, u ≠ w3Sub 0 →
            lowerInitSub k u ≠ w134) k hk u hu0
        have hpc : pi23Base (lowerInitSub k u) = pi23Base (lowerInitSub k (pairCollapse23 u)) :=
          (by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 → ∀ u : NonTop4,
            pi23Base (lowerInitSub k u) = pi23Base (lowerInitSub k (pairCollapse23 u))) k hk u
        rw [comp_apply, hdπ_at a _ hne1 hne2, update_of_ne hu0, comp_apply, comp_apply, comp_apply, hpc]
    have hy1_k : (a ∘ pi23Base ∘ lowerInitSub k) (w3Sub 1) = a w034 := by
      rcases hk with rfl | rfl
      · have h1 : pi23Base (lowerInitSub 1 (w3Sub 1)) = w034 := by decide
        simp [comp_apply, h1]
      · have h1 : pi23Base (lowerInitSub 2 (w3Sub 1)) = w034 := by decide
        simp [comp_apply, h1]
    have haux (R M : MvPolynomial NonTop4 K) (hR0 : R.degreeOf (w3Sub 0) ≤ 1)
        (hcl : clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ R = (α₂₃ * X (w3Sub 1) + β₂₃) * M) :
        eval a αu * eval (dπ a ∘ lowerInitSub k) R =
          eval a Q1u * eval a (rename (pi23Base ∘ lowerInitSub k) M) := by
      have hev := congrArg (MvPolynomial.eval (a ∘ pi23Base ∘ lowerInitSub k)) hcl
      rw [eval_clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ hR0 _ (hα_k.symm ▸ hαa),
        hα_k, hβ_k, ← hcompk] at hev
      simp only [map_mul, map_add, eval_X, hα_k, hβ_k, hy1_k] at hev
      rw [hev, eval_rename (p := M)]; dsimp only [Q1u]; rw [map_add, map_mul, eval_X]
    rw [lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
      eval_rename (p := topASub P), eval_rename (p := topBSub P)]
    exact ⟨haux _ MA (hAdeg _) hMA_cl, haux _ MB (hBdeg _) hMB_cl⟩
  -- Lowers `3, 4` on `dπ a` equal `eval a (rename (pi23Base ∘ lowerInitSub k) R)`
  have hL34_eval (a : InitialData 4 K) (k : Fin 5) (hk : k = 3 ∨ k = 4) (R : MvPolynomial NonTop4 K) :
      eval (dπ a ∘ lowerInitSub k) R = eval a (rename (pi23Base ∘ lowerInitSub k) R) := by
    rw [eval_rename]
    refine eval_eq_of_eq_on_vars fun v _ ↦ by
      have h1 : lowerInitSub k v ≠ w234 :=
        (by decide : ∀ k : Fin 5, k = 3 ∨ k = 4 → ∀ v : NonTop4, lowerInitSub k v ≠ w234) k hk v
      have h2 : lowerInitSub k v ≠ w134 :=
        (by decide : ∀ k : Fin 5, k = 3 ∨ k = 4 → ∀ v : NonTop4, lowerInitSub k v ≠ w134) k hk v
      rw [comp_apply, hdπ_at a _ h1 h2, comp_apply, comp_apply]
  -- Rational profiles for `U₀` (using `m1A, m1B, m2A, m2B, A3, B3, A4, B4`) and `U₁` (using `m2A, m2B, A3, B3, A4, B4, αu, βu`)
  let num0 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
      X (pi23Base ⟨Fin.insertNth 0 true v.1, hw⟩)
    else if v = w3Sub 0 then -m1B
    else if v = w3Sub 1 then -m2B
    else if v = w3Sub 2 then -B3
    else -B4
  let den0 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then 1
    else if v = w3Sub 0 then m1A
    else if v = w3Sub 1 then m2A
    else if v = w3Sub 2 then A3
    else A4
  let prof0 (a : InitialData 4 K) : NonTop4 → K := fun v ↦ eval a (num0 v) / eval a (den0 v)
  have hprof0_lt (a : InitialData 4 K) (v : NonTop4)
      (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4) :
      prof0 a v = a (pi23Base ⟨Fin.insertNth 0 true v.1, hw⟩) := by
    dsimp only [prof0, num0, den0]; simp only [hw, ↓reduceDIte, ↓reduceIte, eval_X, map_one, div_one]
  have hprof0_y0 (a : InitialData 4 K) : prof0 a (w3Sub 0) = -eval a m1B / eval a m1A := by
    have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) < 4 := by decide
    dsimp only [prof0, num0, den0]; simp only [hn, ↓reduceDIte, ↓reduceIte, map_neg]
  have hprof0_y1 (a : InitialData 4 K) : prof0 a (w3Sub 1) = -eval a m2B / eval a m2A := by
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
  have hden0_ne (a : InitialData 4 K) (h1 : eval a m1A ≠ 0) (h2 : eval a m2A ≠ 0)
      (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0) (v : NonTop4) : eval a (den0 v) ≠ 0 := by
    dsimp only [den0]; split_ifs <;> simp [h1, h2, h3, h4]
  let num1 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then
      if (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) = w134 then -βu
      else X (pi23Base ⟨Fin.insertNth 1 true v.1, hw⟩)
    else if v = w3Sub 0 then 0
    else if v = w3Sub 1 then -m2B
    else if v = w3Sub 2 then -B3
    else -B4
  let den1 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then
      if (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) = w134 then αu else 1
    else if v = w3Sub 0 then 1
    else if v = w3Sub 1 then m2A
    else if v = w3Sub 2 then A3
    else A4
  let prof1 (a : InitialData 4 K) : NonTop4 → K := fun v ↦ eval a (num1 v) / eval a (den1 v)
  have hprof1_w23 (a : InitialData 4 K) : prof1 a (w2Sub 2 3 (by decide)) = -eval a βu / eval a αu := by
    have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2Sub 2 3 (by decide)).1) < 4 := by decide
    have heq : (⟨Fin.insertNth 1 true (w2Sub 2 3 (by decide)).1, hw⟩ : InitialVertex 4) = w134 :=
      Subtype.ext (show Fin.insertNth (1 : Fin 5) true (w2Sub 2 3 (by decide)).1 = w134.1 by decide)
    dsimp only [prof1, num1, den1]; simp only [hw, ↓reduceDIte, heq, ↓reduceIte, map_neg]
  have hprof1_lt (a : InitialData 4 K) (v : NonTop4)
      (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4)
      (hne : v ≠ w2Sub 2 3 (by decide)) :
      prof1 a v = a (pi23Base ⟨Fin.insertNth 1 true v.1, hw⟩) := by
    have hne' : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w134 :=
      (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
        v ≠ w2Sub 2 3 (by decide) → (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w134) v hw hne
    dsimp only [prof1, num1, den1]; simp only [hw, ↓reduceDIte, hne', ↓reduceIte, eval_X, map_one, div_one]
  have hprof1_y1 (a : InitialData 4 K) : prof1 a (w3Sub 1) = -eval a m2B / eval a m2A := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 1 ≠ w3Sub 0), map_neg]
  have hprof1_y2 (a : InitialData 4 K) : prof1 a (w3Sub 2) = -eval a B3 / eval a A3 := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 2 ≠ w3Sub 0),
      (by decide : w3Sub 2 ≠ w3Sub 1), map_neg]
  have hprof1_y3 (a : InitialData 4 K) : prof1 a (w3Sub 3) = -eval a B4 / eval a A4 := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 3 ≠ w3Sub 0),
      (by decide : w3Sub 3 ≠ w3Sub 1), (by decide : w3Sub 3 ≠ w3Sub 2), map_neg]
  have hden1_ne (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a m2A ≠ 0)
      (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0) (v : NonTop4) : eval a (den1 v) ≠ 0 := by
    dsimp only [den1]; split_ifs <;> simp [hαa, h2, h3, h4]
  -- Step 1: Prove `U₀` is DEGENERATE (`U0A = 0 ∧ U0B = 0`)!
  set U0A := clearRatProf3 1 num0 den0 (topASub P)
  set U0B := clearRatProf3 1 num0 den0 (topBSub P)
  have hU0_deg : U0A = 0 ∧ U0B = 0 := by
    by_contra hnot
    have hU0_ne : U0A ≠ 0 ∨ U0B ≠ 0 := not_and_or.mp hnot
    -- Pick nonzero `G0 ∈ {U0A, U0B}`
    obtain ⟨G0, hG0_ne, hG0_pt⟩ : ∃ G0 : MvPolynomial (InitialVertex 4) K, G0 ≠ 0 ∧
        ∀ a : InitialData 4 K, eval a G0 ≠ 0 → eval a m1A ≠ 0 → eval a m2A ≠ 0 →
          eval a A3 ≠ 0 → eval a A4 ≠ 0 →
          eval (prof0 a) (topASub P) ≠ 0 ∨ eval (prof0 a) (topBSub P) ≠ 0 := by
      rcases hU0_ne with hA | hB
      · refine ⟨U0A, hA, fun a ha h1 h2 h3 h4 ↦ Or.inl ?_⟩
        rw [eval_clearRatProf3 1 num0 den0 hAdeg a (hden0_ne a h1 h2 h3 h4)] at ha
        exact right_ne_zero_of_mul ha
      · refine ⟨U0B, hB, fun a ha h1 h2 h3 h4 ↦ Or.inr ?_⟩
        rw [eval_clearRatProf3 1 num0 den0 hBdeg a (hden0_ne a h1 h2 h3 h4)] at ha
        exact right_ne_zero_of_mul ha
    -- By `h.bhcc 0 1`, `W0 := wronskianSub P (w3Sub 0)` vanishes on `prof1 a`!
    set W0 := wronskianSub P (w3Sub 0)
    have hW0_no0 : w3Sub 0 ∉ W0.vars := wronskianSub_notMem_vars hMA_P (w3Sub 0)
    have hW0_deg : ∀ v, W0.degreeOf v ≤ 2 := wronskianSub_degreeOf_le_two hMA_P (w3Sub 0)
    have hcl_W0 : clearRatProf3 2 num1 den1 W0 = 0 := by
      set Gopen := G0 * αu * Q1u * M1A * M2A * A3 * A4
      have hGopen_ne : Gopen ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          hG0_ne hαu_ne) hQ1u_ne) hM1A_ne) hM2A_ne) hA3_ne) hA4_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
      dsimp only [Gopen] at ha
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
      have hG0a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).1
      have hαa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).2
      have hQa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
      have hM1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp ha).1).1).1).2
      have hM2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
      have h3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have h4a := (mul_ne_zero_iff.mp ha).2
      have hg1_m1 : eval a (rename (pi23Base ∘ lowerInitSub 1) g) ≠ 0 ∧ eval a m1A ≠ 0 := by
        have h1 : M1A = rename (pi23Base ∘ lowerInitSub 1) g * m1A := by
          dsimp only [M1A, m1A]; rw [hMA_eq_gm, map_mul]
        rw [h1, map_mul] at hM1a; exact mul_ne_zero_iff.mp hM1a
      have hg2_m2 : eval a (rename (pi23Base ∘ lowerInitSub 2) g) ≠ 0 ∧ eval a m2A ≠ 0 := by
        have h1 : M2A = rename (pi23Base ∘ lowerInitSub 2) g * m2A := by
          dsimp only [M2A, m2A]; rw [hMA_eq_gm, map_mul]
        rw [h1, map_mul] at hM2a; exact mul_ne_zero_iff.mp hM2a
      have hlow_ne (k : Fin 5) (hk0 : k ≠ 0) : eval (dπ a) (lowerA4 (polyFn P) k) ≠ 0 := by
        fin_cases k
        · exact absurd rfl hk0
        · change eval (dπ a) (lowerA4 (polyFn P) 1) ≠ 0
          have h1 := (hL12_eval a hαa 1 (Or.inl rfl)).1
          intro h0; rw [h0, mul_zero] at h1; exact mul_ne_zero hQa hM1a h1.symm
        · change eval (dπ a) (lowerA4 (polyFn P) 2) ≠ 0
          have h1 := (hL12_eval a hαa 2 (Or.inr rfl)).1
          intro h0; rw [h0, mul_zero] at h1; exact mul_ne_zero hQa hM2a h1.symm
        · change eval (dπ a) (lowerA4 (polyFn P) 3) ≠ 0
          rw [lowerA4_eq_rename_topASub hMA_P, eval_rename, hL34_eval a 3 (Or.inl rfl)]; exact h3a
        · change eval (dπ a) (lowerA4 (polyFn P) 4) ≠ 0
          rw [lowerA4_eq_rename_topASub hMA_P, eval_rename, hL34_eval a 4 (Or.inr rfl)]; exact h4a
      have hrat1 : -eval (dπ a) (lowerB4 (polyFn P) 1) / eval (dπ a) (lowerA4 (polyFn P) 1) =
          -eval a m1B / eval a m1A := by
        obtain ⟨hA1, hB1⟩ := hL12_eval a hαa 1 (Or.inl rfl)
        have hMA1 : eval a (rename (pi23Base ∘ lowerInitSub 1) MA) =
            eval a (rename (pi23Base ∘ lowerInitSub 1) g) * eval a m1A := by
          rw [hMA_eq_gm, map_mul, map_mul]
        have hMB1 : eval a (rename (pi23Base ∘ lowerInitSub 1) MB) =
            eval a (rename (pi23Base ∘ lowerInitSub 1) g) * eval a m1B := by
          rw [hMB_eq_gm, map_mul, map_mul]
        rw [hMA1] at hA1; rw [hMB1] at hB1
        have hA1_ne := hlow_ne 1 (by decide)
        rw [div_eq_div_iff hA1_ne hg1_m1.2]
        have hmul : eval a αu * (-eval (dπ a) (lowerB4 (polyFn P) 1) * eval a m1A -
            -eval a m1B * eval (dπ a) (lowerA4 (polyFn P) 1)) = 0 := by
          linear_combination -eval a m1A * hB1 + eval a m1B * hA1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hαa)
      have hrat2 : -eval (dπ a) (lowerB4 (polyFn P) 2) / eval (dπ a) (lowerA4 (polyFn P) 2) =
          -eval a m2B / eval a m2A := by
        obtain ⟨hA2, hB2⟩ := hL12_eval a hαa 2 (Or.inr rfl)
        have hMA2 : eval a (rename (pi23Base ∘ lowerInitSub 2) MA) =
            eval a (rename (pi23Base ∘ lowerInitSub 2) g) * eval a m2A := by
          rw [hMA_eq_gm, map_mul, map_mul]
        have hMB2 : eval a (rename (pi23Base ∘ lowerInitSub 2) MB) =
            eval a (rename (pi23Base ∘ lowerInitSub 2) g) * eval a m2B := by
          rw [hMB_eq_gm, map_mul, map_mul]
        rw [hMA2] at hA2; rw [hMB2] at hB2
        have hA2_ne := hlow_ne 2 (by decide)
        rw [div_eq_div_iff hA2_ne hg2_m2.2]
        have hmul : eval a αu * (-eval (dπ a) (lowerB4 (polyFn P) 2) * eval a m2A -
            -eval a m2B * eval (dπ a) (lowerA4 (polyFn P) 2)) = 0 := by
          linear_combination -eval a m2A * hB2 + eval a m2B * hA2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hαa)
      -- Cross-relation from `indet_elim_pointwise` (`j₀ = 0, i = 1`) at `dπ a` for any `c₀`
      have hcr (c₀ : K) :
          eval (prof0 a) (topASub P) * eval (update (prof1 a) (w3Sub 0) c₀) (topBSub P) =
            eval (prof0 a) (topBSub P) * eval (update (prof1 a) (w3Sub 0) c₀) (topASub P) := by
        have hL0 := hL0_deg a hαa
        have hc := indet_elim_pointwise h (by decide : (0 : Fin 5) ≠ 1) c₀ (dπ a)
          (by rw [hL0.1, hL0.2, mul_zero, add_zero])
        rw [crossSubst4, map_sub, map_mul, map_mul,
          eval_upperB4Subst_of_lowerA4_ne_zero hMA_P (dπ a) (by decide : (0 : Fin 5) ≠ 1) c₀
            (fun j hj0 _ ↦ hlow_ne j hj0),
          eval_upperA4Subst_of_lowerA4_ne_zero hMA_P (dπ a) (by decide : (0 : Fin 5) ≠ 1) c₀
            (fun j hj0 _ ↦ hlow_ne j hj0),
          eval_upperA4_of_lowerA4_ne_zero hMA_P (dπ a) 0 hlow_ne,
          eval_upperB4_of_lowerA4_ne_zero hMA_P (dπ a) 0 hlow_ne] at hc
        have hA3d : eval (dπ a) (lowerA4 (polyFn P) 3) = eval a A3 := by
          rw [lowerA4_eq_rename_topASub hMA_P, eval_rename]; exact hL34_eval a 3 (Or.inl rfl) _
        have hB3d : eval (dπ a) (lowerB4 (polyFn P) 3) = eval a B3 := by
          rw [lowerB4_eq_rename_topBSub hMA_P, eval_rename]; exact hL34_eval a 3 (Or.inl rfl) _
        have hA4d : eval (dπ a) (lowerA4 (polyFn P) 4) = eval a A4 := by
          rw [lowerA4_eq_rename_topASub hMA_P, eval_rename]; exact hL34_eval a 4 (Or.inr rfl) _
        have hB4d : eval (dπ a) (lowerB4 (polyFn P) 4) = eval a B4 := by
          rw [lowerB4_eq_rename_topBSub hMA_P, eval_rename]; exact hL34_eval a 4 (Or.inr rfl) _
        have hf0 : (fun v : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then dπ a ⟨_, hw⟩
            else -eval (dπ a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth 0 true v.1))) /
                  eval (dπ a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth 0 true v.1)))) = prof0 a := by
          funext v
          by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4
          · have h1 : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w234 :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
                (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w234) v hw
            have h2 : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w134 :=
              (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
                (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w134) v hw
            rw [dif_pos hw, hprof0_lt a v hw, hdπ_at a _ h1 h2]
          · simp only [hw, ↓reduceDIte]
            have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 :=
              (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 →
                v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) v hw
            rcases hcases with rfl | rfl | rfl | rfl
            · rw [(by decide : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1), hprof0_y0]
              exact hrat1
            · rw [(by decide : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2), hprof0_y1]
              exact hrat2
            · rw [(by decide : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 3),
                hprof0_y2, hA3d, hB3d]
            · rw [(by decide : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) = 4),
                hprof0_y3, hA4d, hB4d]
        have hf1 : (fun v : NonTop4 ↦
            if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then dπ a ⟨_, hw⟩
            else if missCoord (Fin.insertNth 1 true v.1) = 0 then c₀
            else -eval (dπ a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1))) /
                  eval (dπ a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1)))) =
            update (prof1 a) (w3Sub 0) c₀ := by
          funext v
          by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4
          · simp only [hw, ↓reduceDIte]
            have hv0 : v ≠ w3Sub 0 :=
              (by decide : ∀ v : NonTop4, Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
                v ≠ w3Sub 0) v hw
            rw [update_of_ne hv0]
            by_cases h23 : v = w2Sub 2 3 (by decide)
            · subst h23
              have heq : (⟨Fin.insertNth (1 : Fin 5) true (w2Sub 2 3 (by decide)).1, hw⟩ : InitialVertex 4) = w134 :=
                Subtype.ext (show Fin.insertNth (1 : Fin 5) true (w2Sub 2 3 (by decide)).1 = w134.1 by decide)
              rw [hprof1_w23, heq]
              simp [dπ]
            · have h1 : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w234 :=
                (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                  (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w234) v hw
              have h2 : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w134 :=
                (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                  v ≠ w2Sub 2 3 (by decide) → (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w134) v hw h23
              rw [hprof1_lt a v hw h23, hdπ_at a _ h1 h2]
          · simp only [hw, ↓reduceDIte]
            have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 :=
              (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
                v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) v hw
            rcases hcases with rfl | rfl | rfl | rfl
            · rw [(by decide : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0)]
              simp [update_self]
            · simp only [(by decide : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2),
                show ¬ ((2 : Fin 5) = 0) by decide, ↓reduceIte,
                update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), hprof1_y1]
              exact hrat2
            · simp only [(by decide : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3),
                show ¬ ((3 : Fin 5) = 0) by decide, ↓reduceIte,
                update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), hprof1_y2, hA3d, hB3d]
            · simp only [(by decide : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4),
                show ¬ ((4 : Fin 5) = 0) by decide, ↓reduceIte,
                update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0), hprof1_y3, hA4d, hB4d]
        rw [hf0, hf1] at hc
        have hpr0 : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval (dπ a) (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_ne k (Finset.mem_erase.mp hk).1
        have hpr1 : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0, eval (dπ a) (lowerA4 (polyFn P) k)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_ne k (Finset.mem_erase.mp hk).1
        exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hc)).resolve_left (mul_ne_zero hpr0 hpr1))
      have hW0_eq : eval (prof1 a) W0 = 0 := by
        have hc0 := hcr 0; have hc1 := hcr 1
        dsimp only [W0]; rw [eval_wronskianSub_two_point hMA_P (w3Sub 0) (prof1 a)]
        rcases hG0_pt a hG0a hg1_m1.2 hg2_m2.2 h3a h4a with hA0 | hB0
        · refine (mul_eq_zero.mp (?_ : eval (prof0 a) (topASub P) * _ = 0)).resolve_left hA0
          linear_combination eval (update (prof1 a) (w3Sub 0) 1) (topASub P) * hc0 -
            eval (update (prof1 a) (w3Sub 0) 0) (topASub P) * hc1
        · refine (mul_eq_zero.mp (?_ : eval (prof0 a) (topBSub P) * _ = 0)).resolve_left hB0
          linear_combination eval (update (prof1 a) (w3Sub 0) 1) (topBSub P) * hc0 -
            eval (update (prof1 a) (w3Sub 0) 0) (topBSub P) * hc1
      rw [eval_clearRatProf3 2 num1 den1 hW0_deg a (hden1_ne a hαa hg2_m2.2 h3a h4a), hW0_eq, mul_zero]
    -- Sweep `y₃` (`w023 = y₁` of `L₄`), `y₂` (`w024 = y₁` of `L₃`), `y₁` (`w03` or `w04` of `L₂`), `w₂₃` (`u = w3`)!
    have hW0_at (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a m2A ≠ 0)
        (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0) : eval (prof1 a) W0 = 0 := by
      have hev := congrArg (MvPolynomial.eval a) hcl_W0
      rw [map_zero, eval_clearRatProf3 2 num1 den1 hW0_deg a (hden1_ne a hαa h2 h3 h4)] at hev
      exact (mul_eq_zero.mp hev).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 2 (hden1_ne a hαa h2 h3 h4 v))
    have hsw4 (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a m2A ≠ 0)
        (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0)
        (hW4 : eval a (rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0)
        (z₃ : K) : eval (update (prof1 a) (w3Sub 3) z₃) W0 = 0 := by
      set e4 : InitialVertex 4 := edgeY5 1 4 (by decide)
      set T : Set K := {t : K | eval (update a e4 t) A4 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line A4 a e4 h4).infinite_compl
      have huniq4 : ∀ u : NonTop4, (pi23Base ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 1 := by
        dsimp only [e4]; decide
      have he4_eq : (pi23Base ∘ lowerInitSub 4) (w3Sub 1) = e4 := (huniq4 _).mpr rfl
      have hA4_d : A4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 1)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
      have hB4_d : B4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 1)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
      have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
          rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1)) := by
        have hu : ∀ u, (pi23Base ∘ lowerInitSub 4) u = (pi23Base ∘ lowerInitSub 4) (w3Sub 1) ↔
            u = w3Sub 1 := fun u ↦ by rw [he4_eq]; exact huniq4 u
        rw [← he4_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have hinj : Set.InjOn (fun t : K ↦ -eval (update a e4 t) B4 / eval (update a e4 t) A4) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA4_d hB4_d a (hW4_eq.symm ▸ hW4) ht₁ ht₂ heq
      have hnot_m2 (F : MvPolynomial NonTop4 K) : e4 ∉ (rename (pi23Base ∘ lowerInitSub 2) F).vars := by
        intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact (by decide : ∀ v : NonTop4, pi23Base (lowerInitSub 2 v) ≠ edgeY5 1 4 (by decide)) v hv
      have hnot_L3 (F : MvPolynomial NonTop4 K) : e4 ∉ (rename (pi23Base ∘ lowerInitSub 3) F).vars := by
        intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact (by decide : ∀ v : NonTop4, pi23Base (lowerInitSub 3 v) ≠ edgeY5 1 4 (by decide)) v hv
      have hQ0 : uniSlice (w3Sub 3) (prof1 a) W0 = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 3) _ _).eval _ = 0; rw [uniSlice_eval]
        have hαt : eval (update a e4 t) αu ≠ 0 := by
          rwa [eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide))]
        have h2t : eval (update a e4 t) m2A ≠ 0 := by rwa [eval_update_of_notMem_vars (hnot_m2 mA)]
        have h3t : eval (update a e4 t) A3 ≠ 0 := by rwa [eval_update_of_notMem_vars (hnot_L3 _)]
        have hW := hW0_at (update a e4 t) hαt h2t h3t ht
        rw [← hW]
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
        by_cases hu3 : u = w3Sub 3
        · subst hu3; rw [update_self, hprof1_y3]
        · rw [update_of_ne hu3]
          by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
          · by_cases h23 : u = w2Sub 2 3 (by decide)
            · subst h23
              rw [hprof1_w23, hprof1_w23,
                eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide)),
                eval_update_of_notMem_vars (fun h' ↦ absurd (hβu_sub h') (by decide))]
            · have hne : pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ e4 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                  pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 4 (by decide)) u hw
              rw [hprof1_lt _ _ hw h23, hprof1_lt _ _ hw h23, update_of_ne hne]
          · have hcases : u = w3Sub 1 ∨ u = w3Sub 2 :=
              (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
                u ≠ w3Sub 0 → u ≠ w3Sub 3 → u = w3Sub 1 ∨ u = w3Sub 2) u hw hu0 hu3
            rcases hcases with rfl | rfl
            · rw [hprof1_y1, hprof1_y1, eval_update_of_notMem_vars (hnot_m2 _),
                eval_update_of_notMem_vars (hnot_m2 _)]
            · rw [hprof1_y2, hprof1_y2, eval_update_of_notMem_vars (hnot_L3 _),
                eval_update_of_notMem_vars (hnot_L3 _)]
      have := congrArg (Polynomial.eval z₃) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval] at this
    have hsw34 (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a m2A ≠ 0)
        (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0)
        (hW3 : eval a (rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) ≠ 0)
        (hW4 : eval a (rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0)
        (z₂ z₃ : K) : eval (update (update (prof1 a) (w3Sub 2) z₂) (w3Sub 3) z₃) W0 = 0 := by
      set e3 : InitialVertex 4 := edgeY5 1 3 (by decide)
      set G3 := A3 * A4 * rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
      have hG3a : eval a G3 ≠ 0 := by
        dsimp only [G3]; rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h3 h4) hW4
      set T : Set K := {t : K | eval (update a e3 t) G3 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line G3 a e3 hG3a).infinite_compl
      have huniq3 : ∀ u : NonTop4, (pi23Base ∘ lowerInitSub 3) u = e3 ↔ u = w3Sub 1 := by
        dsimp only [e3]; decide
      have he3_eq : (pi23Base ∘ lowerInitSub 3) (w3Sub 1) = e3 := (huniq3 _).mpr rfl
      have hA3_d : A3.degreeOf e3 ≤ 1 := by
        rw [← he3_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 1)
          (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hAdeg _)
      have hB3_d : B3.degreeOf e3 ≤ 1 := by
        rw [← he3_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 1)
          (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hBdeg _)
      have hW3_eq : pderiv e3 A3 * B3 - A3 * pderiv e3 B3 =
          rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1)) := by
        have hu : ∀ u, (pi23Base ∘ lowerInitSub 3) u = (pi23Base ∘ lowerInitSub 3) (w3Sub 1) ↔
            u = w3Sub 1 := fun u ↦ by rw [he3_eq]; exact huniq3 u
        rw [← he3_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have ht_all (t : K) (ht : t ∈ T) :
          eval (update a e3 t) A3 ≠ 0 ∧ eval (update a e3 t) A4 ≠ 0 ∧
          eval (update a e3 t) (rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at ht; rw [map_mul, map_mul] at ht
        exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
      have hinj : Set.InjOn (fun t : K ↦ -eval (update a e3 t) B3 / eval (update a e3 t) A3) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA3_d hB3_d a (hW3_eq.symm ▸ hW3)
          (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
      have hnot_m2 (F : MvPolynomial NonTop4 K) : e3 ∉ (rename (pi23Base ∘ lowerInitSub 2) F).vars := by
        intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact (by decide : ∀ v : NonTop4, pi23Base (lowerInitSub 2 v) ≠ edgeY5 1 3 (by decide)) v hv
      have hQ0 : uniSlice (w3Sub 2) (update (prof1 a) (w3Sub 3) z₃) W0 = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 2) _ _).eval _ = 0; rw [uniSlice_eval]
        have hta := ht_all t ht
        have hαt : eval (update a e3 t) αu ≠ 0 := by
          rwa [eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide))]
        have h2t : eval (update a e3 t) m2A ≠ 0 := by rwa [eval_update_of_notMem_vars (hnot_m2 mA)]
        have hW := hsw4 (update a e3 t) hαt h2t hta.1 hta.2.1 hta.2.2 z₃
        rw [← hW]
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
        by_cases hu3 : u = w3Sub 3
        · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), update_self, update_self]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2; rw [update_self, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), hprof1_y2]
          · simp only [update_of_ne hu2, update_of_ne hu3]
            by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
            · by_cases h23 : u = w2Sub 2 3 (by decide)
              · subst h23
                rw [hprof1_w23, hprof1_w23,
                  eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide)),
                  eval_update_of_notMem_vars (fun h' ↦ absurd (hβu_sub h') (by decide))]
              · have hne : pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ e3 :=
                  (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                    pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 3 (by decide)) u hw
                rw [hprof1_lt _ _ hw h23, hprof1_lt _ _ hw h23, update_of_ne hne]
            · have hu1 : u = w3Sub 1 :=
                (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
                  u ≠ w3Sub 0 → u ≠ w3Sub 2 → u ≠ w3Sub 3 → u = w3Sub 1) u hw hu0 hu2 hu3
              subst hu1
              rw [hprof1_y1, hprof1_y1, eval_update_of_notMem_vars (hnot_m2 _),
                eval_update_of_notMem_vars (hnot_m2 _)]
      have := congrArg (Polynomial.eval z₂) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
    -- Sweep `y₁ = Z₂` using `s ∈ {w₀₂, w₀₃}` (`e2 = w03` or `w04`, both outside `U₁` and `≠ w3`)
    obtain ⟨s, hs_mem, hWs_ne⟩ : ∃ s : NonTop4, (s = w2Sub 0 2 (by decide) ∨ s = w2Sub 0 3 (by decide)) ∧
        pderiv s mA * mB - mA * pderiv s mB ≠ 0 := by
      rcases hm_alive with h2 | h3
      · exact ⟨w2Sub 0 2 (by decide), Or.inl rfl, h2⟩
      · exact ⟨w2Sub 0 3 (by decide), Or.inr rfl, h3⟩
    set es : InitialVertex 4 := pi23Base (lowerInitSub 2 s)
    have hes_eq : lowerInitSub 2 s = es := by
      rcases hs_mem with rfl | rfl <;> decide
    have hm2A_ds : m2A.degreeOf es ≤ 1 := by
      dsimp only [m2A]; rw [hm2_eq mA hmA_sub, ← hes_eq]
      exact (degreeOf_rename_le_of_unique_preimage (lowerInitSub 2) mA s
        (fun x hx ↦ lowerInitSub_injective 2 hx)).trans (hm_deg s).1
    have hm2B_ds : m2B.degreeOf es ≤ 1 := by
      dsimp only [m2B]; rw [hm2_eq mB hmB_sub, ← hes_eq]
      exact (degreeOf_rename_le_of_unique_preimage (lowerInitSub 2) mB s
        (fun x hx ↦ lowerInitSub_injective 2 hx)).trans (hm_deg s).2
    have hW2s_ne : pderiv es m2A * m2B - m2A * pderiv es m2B ≠ 0 := by
      dsimp only [m2A, m2B]; rw [hm2_eq mA hmA_sub, hm2_eq mB hmB_sub, ← hes_eq]
      have hu : ∀ x : NonTop4, lowerInitSub 2 x = lowerInitSub 2 s ↔ x = s :=
        fun x ↦ ⟨fun hx ↦ lowerInitSub_injective 2 hx, fun hx ↦ hx ▸ rfl⟩
      rw [pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, ← map_mul, ← map_mul, ← map_sub]
      exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 2))).mpr hWs_ne
    have hsw234 (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a m2A ≠ 0)
        (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0)
        (hW2 : eval a (pderiv es m2A * m2B - m2A * pderiv es m2B) ≠ 0)
        (hW3 : eval a (rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) ≠ 0)
        (hW4 : eval a (rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0)
        (z₁ z₂ z₃ : K) :
        eval (update (update (update (prof1 a) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) z₃) W0 = 0 := by
      set Gs := m2A * A3 * A4 *
        rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1)) *
        rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
      have hGsa : eval a Gs ≠ 0 := by
        dsimp only [Gs]; rw [map_mul, map_mul, map_mul, map_mul]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h3) h4) hW3) hW4
      set T : Set K := {t : K | eval (update a es t) Gs = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line Gs a es hGsa).infinite_compl
      have ht_all (t : K) (ht : t ∈ T) :
          eval (update a es t) m2A ≠ 0 ∧ eval (update a es t) A3 ≠ 0 ∧ eval (update a es t) A4 ≠ 0 ∧
          eval (update a es t) (rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) ≠ 0 ∧
          eval (update a es t) (rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Gs] at ht
        rw [map_mul, map_mul, map_mul, map_mul] at ht
        exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
      have hinj : Set.InjOn (fun t : K ↦ -eval (update a es t) m2B / eval (update a es t) m2A) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hm2A_ds hm2B_ds a hW2
          (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
      have hes_ne_u : es ≠ w1Init 3 := by rcases hs_mem with rfl | rfl <;> decide
      have hQ0 : uniSlice (w3Sub 1) (update (update (prof1 a) (w3Sub 2) z₂) (w3Sub 3) z₃) W0 = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 1) _ _).eval _ = 0; rw [uniSlice_eval]
        have hta := ht_all t ht
        have hαt : eval (update a es t) αu ≠ 0 := by
          rwa [eval_update_of_notMem_vars (fun h' ↦ hes_ne_u (Finset.mem_singleton.mp (hαu_sub h')))]
        have hW := hsw34 (update a es t) hαt hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1 hta.2.2.2.2 z₂ z₃
        rw [← hW]
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
        by_cases hu3 : u = w3Sub 3
        · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1)]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2; simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
              update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3)]
          · by_cases hu1 : u = w3Sub 1
            · subst hu1; simp [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
                update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), hprof1_y1]
            · simp only [update_of_ne hu1, update_of_ne hu2, update_of_ne hu3]
              have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
                (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
                  Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
              by_cases h23 : u = w2Sub 2 3 (by decide)
              · subst h23
                rw [hprof1_w23, hprof1_w23,
                  eval_update_of_notMem_vars (fun h' ↦ hes_ne_u (Finset.mem_singleton.mp (hαu_sub h'))),
                  eval_update_of_notMem_vars (fun h' ↦ hes_ne_u (Finset.mem_singleton.mp (hβu_sub h')))]
              · have hne : pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ es := by
                  rcases hs_mem with rfl | rfl
                  · exact (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                      pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ pi23Base (lowerInitSub 2 (w2Sub 0 2 (by decide)))) u hw
                  · exact (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                      pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ pi23Base (lowerInitSub 2 (w2Sub 0 3 (by decide)))) u hw
                rw [hprof1_lt _ _ hw h23, hprof1_lt _ _ hw h23, update_of_ne hne]
      have := congrArg (Polynomial.eval z₁) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval,
        update_comm (by decide : w3Sub 3 ≠ w3Sub 1), update_comm (by decide : w3Sub 2 ≠ w3Sub 1)] at this
    -- Final sweep `w₂₃ = -βu/αu` using `u = w1Init 3` (outside `U₁`) → `rename inclPi23U1 W0 = 0`!
    have hren1 : rename inclPi23U1 W0 = 0 := by
      set Gall := αu * m2A * A3 * A4 * (pderiv es m2A * m2B - m2A * pderiv es m2B) *
        rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1)) *
        rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1)) *
        (pderiv (w1Init 3) αu * βu - αu * pderiv (w1Init 3) βu)
      have hGall_ne : Gall ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero hαu_ne hm2A_ne) hA3_ne) hA4_ne) hW2s_ne)
          (hW_free 3 (Or.inl rfl) (w3Sub 1))) (hW_free 4 (Or.inr rfl) (w3Sub 1))) hW_μu
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGall_ne fun a ha ↦ ?_
      set G7 := αu * m2A * A3 * A4 * (pderiv es m2A * m2B - m2A * pderiv es m2B) *
        rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1)) *
        rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
      have hG7a : eval a G7 ≠ 0 := by
        dsimp only [Gall] at ha; rw [map_mul] at ha; exact (mul_ne_zero_iff.mp ha).1
      have hWμa : eval a (pderiv (w1Init 3) αu * βu - αu * pderiv (w1Init 3) βu) ≠ 0 := by
        dsimp only [Gall] at ha; rw [map_mul] at ha; exact (mul_ne_zero_iff.mp ha).2
      set T : Set K := {t : K | eval (update a (w1Init 3) t) G7 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line G7 a (w1Init 3) hG7a).infinite_compl
      have ht_all (t : K) (ht : t ∈ T) :
          eval (update a (w1Init 3) t) αu ≠ 0 ∧ eval (update a (w1Init 3) t) m2A ≠ 0 ∧
          eval (update a (w1Init 3) t) A3 ≠ 0 ∧ eval (update a (w1Init 3) t) A4 ≠ 0 ∧
          eval (update a (w1Init 3) t) (pderiv es m2A * m2B - m2A * pderiv es m2B) ≠ 0 ∧
          eval (update a (w1Init 3) t) (rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) ≠ 0 ∧
          eval (update a (w1Init 3) t) (rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G7] at ht
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ht
        exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp ht).1).1).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
      have hinj : Set.InjOn (fun t : K ↦ -eval (update a (w1Init 3) t) βu / eval (update a (w1Init 3) t) αu) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hαu_d hβu_d a hWμa (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
      have hQ0 : uniSlice (w2Sub 2 3 (by decide)) (a ∘ inclPi23U1) W0 = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w2Sub 2 3 (by decide)) _ _).eval _ = 0
        rw [uniSlice_eval]
        have hta := ht_all t ht
        have hW := hsw234 (update a (w1Init 3) t) hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1
          hta.2.2.2.2.1 hta.2.2.2.2.2.1 hta.2.2.2.2.2.2
          (a (inclPi23U1 (w3Sub 1))) (a (inclPi23U1 (w3Sub 2))) (a (inclPi23U1 (w3Sub 3)))
        rw [← hW]
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
        by_cases h23 : u = w2Sub 2 3 (by decide)
        · subst h23
          rw [update_self, update_of_ne (by decide), update_of_ne (by decide),
            update_of_ne (by decide), hprof1_w23]
        · rw [update_of_ne h23]
          by_cases hu3 : u = w3Sub 3
          · subst hu3; rw [update_self]; rfl
          · by_cases hu2 : u = w3Sub 2
            · subst hu2; rw [update_of_ne (by decide), update_self]; rfl
            · by_cases hu1 : u = w3Sub 1
              · subst hu1; rw [update_of_ne (by decide), update_of_ne (by decide), update_self]; rfl
              · simp only [update_of_ne hu1, update_of_ne hu2, update_of_ne hu3]
                have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
                  (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
                    Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
                have hne : pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ w1Init 3 :=
                  (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                    pi23Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ w1Init 3) u hw
                rw [hprof1_lt _ _ hw h23, update_of_ne hne, comp_apply]
                dsimp only [inclPi23U1]; rw [dif_pos hw]
      have := congrArg (Polynomial.eval (a (inclPi23U1 (w2Sub 2 3 (by decide))))) hQ0
      rw [Polynomial.eval_zero, uniSlice_eval,
        show a (inclPi23U1 (w2Sub 2 3 (by decide))) = (a ∘ inclPi23U1) (w2Sub 2 3 (by decide)) from rfl,
        update_eq_self, ← eval_rename] at this
      exact this
    exact wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P (w3Sub 0)
      (rename_injective _ inclPi23U1_injective (by rwa [map_zero]))
  -- Step 2: From `U0A = 0 ∧ U0B = 0`, sweep `y₃` (`w123 = y₀` of `L₄`) and `y₂` (`w124 = y₀` of `L₃`)!
  let map1 : NonTop4 → NonTop4 := fun v ↦
    if v = w1Sub 0 then bSub
    else if v = w2Sub 0 1 (by decide) then w1Sub 1
    else if v = w2Sub 0 2 (by decide) then w1Sub 2
    else if v = w2Sub 0 3 (by decide) then w1Sub 3
    else v
  let map2 : NonTop4 → NonTop4 := fun v ↦
    if v = w1Sub 0 then bSub
    else if v = w2Sub 0 1 (by decide) then w1Sub 0
    else if v = w2Sub 0 2 (by decide) then w1Sub 2
    else if v = w2Sub 0 3 (by decide) then w1Sub 3
    else v
  have hlocus_u (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
      (hU0 : clearRatProf3 1 num0 den0 R = 0) :
      ∀ (gp : NonTop4 → K) (u : K),
        eval (update (gp ∘ map1) (w1Sub 2) u) mA ≠ 0 →
        eval (update (gp ∘ map2) (w1Sub 2) u) mA ≠ 0 →
        eval (update (update gp (w3Sub 0) (-eval (update (gp ∘ map1) (w1Sub 2) u) mB /
              eval (update (gp ∘ map1) (w1Sub 2) u) mA))
            (w3Sub 1) (-eval (update (gp ∘ map2) (w1Sub 2) u) mB /
              eval (update (gp ∘ map2) (w1Sub 2) u) mA)) R = 0 := by
    have hR_at (a : InitialData 4 K) (h1 : eval a m1A ≠ 0) (h2 : eval a m2A ≠ 0)
        (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0) : eval (prof0 a) R = 0 := by
      have hev := congrArg (MvPolynomial.eval a) hU0
      rw [map_zero, eval_clearRatProf3 1 num0 den0 hR a (hden0_ne a h1 h2 h3 h4)] at hev
      exact (mul_eq_zero.mp hev).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden0_ne a h1 h2 h3 h4 v))
    have hsw4 (a : InitialData 4 K) (h1 : eval a m1A ≠ 0) (h2 : eval a m2A ≠ 0)
        (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0)
        (hW4 : eval a (rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0)
        (z₃ : K) : eval (update (prof0 a) (w3Sub 3) z₃) R = 0 := by
      set e4 : InitialVertex 4 := edgeY5 0 4 (by decide)
      set T : Set K := {t : K | eval (update a e4 t) A4 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line A4 a e4 h4).infinite_compl
      have huniq4 : ∀ u : NonTop4, (pi23Base ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 0 := by
        dsimp only [e4]; decide
      have he4_eq : (pi23Base ∘ lowerInitSub 4) (w3Sub 0) = e4 := (huniq4 _).mpr rfl
      have hA4_d : A4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
      have hB4_d : B4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
      have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
          rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) := by
        have hu : ∀ u, (pi23Base ∘ lowerInitSub 4) u = (pi23Base ∘ lowerInitSub 4) (w3Sub 0) ↔
            u = w3Sub 0 := fun u ↦ by rw [he4_eq]; exact huniq4 u
        rw [← he4_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have hinj : Set.InjOn (fun t : K ↦ -eval (update a e4 t) B4 / eval (update a e4 t) A4) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA4_d hB4_d a (hW4_eq.symm ▸ hW4) ht₁ ht₂ heq
      have hnot_k (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3) (F : MvPolynomial NonTop4 K) :
          e4 ∉ (rename (pi23Base ∘ lowerInitSub k) F).vars := by
        intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact (by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 → ∀ v : NonTop4,
          pi23Base (lowerInitSub k v) ≠ edgeY5 0 4 (by decide)) k hk v hv
      have hQ0 : uniSlice (w3Sub 3) (prof0 a) R = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 3) _ _).eval _ = 0; rw [uniSlice_eval]
        have hW := hR_at (update a e4 t)
          (by rwa [eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) mA)])
          (by rwa [eval_update_of_notMem_vars (hnot_k 2 (Or.inr (Or.inl rfl)) mA)])
          (by rwa [eval_update_of_notMem_vars (hnot_k 3 (Or.inr (Or.inr rfl)) _)]) ht
        rw [← hW]
        refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
        by_cases hu3 : u = w3Sub 3
        · subst hu3; rw [update_self, hprof0_y3]
        · rw [update_of_ne hu3]
          by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
          · have hne : pi23Base ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e4 :=
              (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                pi23Base ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 4 (by decide)) u hw
            rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
          · have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 :=
              (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                u ≠ w3Sub 3 → u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2) u hw hu3
            rcases hcases with rfl | rfl | rfl
            · rw [hprof0_y0, hprof0_y0, eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) _),
                eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) _)]
            · rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot_k 2 (Or.inr (Or.inl rfl)) _),
                eval_update_of_notMem_vars (hnot_k 2 (Or.inr (Or.inl rfl)) _)]
            · rw [hprof0_y2, hprof0_y2, eval_update_of_notMem_vars (hnot_k 3 (Or.inr (Or.inr rfl)) _),
                eval_update_of_notMem_vars (hnot_k 3 (Or.inr (Or.inr rfl)) _)]
      have := congrArg (Polynomial.eval z₃) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval] at this
    -- Sweep `y₂` (`e3 = edgeY5 0 3`) → `clearRatProf3 1 num0_s den0_s R = 0` (independent of `L₃, L₄`)!
    let num0_s (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
      if v = w3Sub 0 then -m1B else if v = w3Sub 1 then -m2B else X (inclPi23U0 v)
    let den0_s (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
      if v = w3Sub 0 then m1A else if v = w3Sub 1 then m2A else 1
    have hcl_s : clearRatProf3 1 num0_s den0_s R = 0 := by
      set Gs := m1A * m2A * A3 * A4 *
        rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) *
        rename (pi23Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
      have hGs_ne : Gs ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm1A_ne hm2A_ne) hA3_ne) hA4_ne)
          (hW_free 3 (Or.inl rfl) (w3Sub 0))) (hW_free 4 (Or.inr rfl) (w3Sub 0))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGs_ne fun a ha ↦ ?_
      dsimp only [Gs] at ha; rw [map_mul, map_mul, map_mul, map_mul, map_mul] at ha
      have h1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1
      have h2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
      have h3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp ha).1).1).1).2
      have h4a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
      have hW3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have hW4a := (mul_ne_zero_iff.mp ha).2
      set e3 : InitialVertex 4 := edgeY5 0 3 (by decide)
      set T : Set K := {t : K | eval (update a e3 t) A3 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line A3 a e3 h3a).infinite_compl
      have huniq3 : ∀ u : NonTop4, (pi23Base ∘ lowerInitSub 3) u = e3 ↔ u = w3Sub 0 := by
        dsimp only [e3]; decide
      have he3_eq : (pi23Base ∘ lowerInitSub 3) (w3Sub 0) = e3 := (huniq3 _).mpr rfl
      have hA3_d : A3.degreeOf e3 ≤ 1 := by
        rw [← he3_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
          (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hAdeg _)
      have hB3_d : B3.degreeOf e3 ≤ 1 := by
        rw [← he3_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
          (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hBdeg _)
      have hW3_eq : pderiv e3 A3 * B3 - A3 * pderiv e3 B3 =
          rename (pi23Base ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) := by
        have hu : ∀ u, (pi23Base ∘ lowerInitSub 3) u = (pi23Base ∘ lowerInitSub 3) (w3Sub 0) ↔
            u = w3Sub 0 := fun u ↦ by rw [he3_eq]; exact huniq3 u
        rw [← he3_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have hinj : Set.InjOn (fun t : K ↦ -eval (update a e3 t) B3 / eval (update a e3 t) A3) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA3_d hB3_d a (hW3_eq.symm ▸ hW3a) ht₁ ht₂ heq
      have hnot_k (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 4) (F : MvPolynomial NonTop4 K) :
          e3 ∉ (rename (pi23Base ∘ lowerInitSub k) F).vars := by
        intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact (by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 4 → ∀ v : NonTop4,
          pi23Base (lowerInitSub k v) ≠ edgeY5 0 3 (by decide)) k hk v hv
      have hQ0 : uniSlice (w3Sub 2) (update (prof0 a) (w3Sub 3) (a (inclPi23U0 (w3Sub 3)))) R = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 2) _ _).eval _ = 0; rw [uniSlice_eval]
        have hW := hsw4 (update a e3 t)
          (by rwa [eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) mA)])
          (by rwa [eval_update_of_notMem_vars (hnot_k 2 (Or.inr (Or.inl rfl)) mA)])
          ht (by rwa [eval_update_of_notMem_vars (hnot_k 4 (Or.inr (Or.inr rfl)) _)])
          (by rwa [eval_update_of_notMem_vars (hnot_k 4 (Or.inr (Or.inr rfl)) _)])
          (a (inclPi23U0 (w3Sub 3)))
        rw [← hW]
        refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
        by_cases hu3 : u = w3Sub 3
        · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), update_self, update_self]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2; rw [update_self, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), hprof0_y2]
          · simp only [update_of_ne hu2, update_of_ne hu3]
            by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
            · have hne : pi23Base ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e3 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                  pi23Base ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 3 (by decide)) u hw
              rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
            · have hcases : u = w3Sub 0 ∨ u = w3Sub 1 :=
                (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                  u ≠ w3Sub 2 → u ≠ w3Sub 3 → u = w3Sub 0 ∨ u = w3Sub 1) u hw hu2 hu3
              rcases hcases with rfl | rfl
              · rw [hprof0_y0, hprof0_y0, eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) _),
                  eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) _)]
              · rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot_k 2 (Or.inr (Or.inl rfl)) _),
                  eval_update_of_notMem_vars (hnot_k 2 (Or.inr (Or.inl rfl)) _)]
      have hpt := congrArg (Polynomial.eval (a (inclPi23U0 (w3Sub 2)))) hQ0
      rw [Polynomial.eval_zero, uniSlice_eval] at hpt
      have hden_s : ∀ v : NonTop4, eval a (den0_s v) ≠ 0 := by
        intro v; dsimp only [den0_s]; split_ifs <;> simp [h1a, h2a]
      rw [eval_clearRatProf3 1 num0_s den0_s hR a hden_s]
      have hpeq : (fun v ↦ eval a (num0_s v) / eval a (den0_s v)) =
          update (update (prof0 a) (w3Sub 3) (a (inclPi23U0 (w3Sub 3)))) (w3Sub 2)
            (a (inclPi23U0 (w3Sub 2))) := by
        funext v
        by_cases hv2 : v = w3Sub 2
        · subst hv2; dsimp only [num0_s, den0_s]
          simp [update_self, (by decide : w3Sub 2 ≠ w3Sub 0), (by decide : w3Sub 2 ≠ w3Sub 1)]
        · by_cases hv3 : v = w3Sub 3
          · subst hv3; dsimp only [num0_s, den0_s]
            simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2),
              (by decide : w3Sub 3 ≠ w3Sub 0), (by decide : w3Sub 3 ≠ w3Sub 1)]
          · rw [update_of_ne hv2, update_of_ne hv3]
            by_cases hv0 : v = w3Sub 0
            · subst hv0; dsimp only [num0_s, den0_s]; simp [hprof0_y0]
            · by_cases hv1 : v = w3Sub 1
              · subst hv1; dsimp only [num0_s, den0_s]
                simp [hprof0_y1, (by decide : w3Sub 1 ≠ w3Sub 0)]
              · have hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 :=
                  (by decide : ∀ v : NonTop4, v ≠ w3Sub 0 → v ≠ w3Sub 1 → v ≠ w3Sub 2 → v ≠ w3Sub 3 →
                    Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4) v hv0 hv1 hv2 hv3
                dsimp only [num0_s, den0_s]
                simp only [hv0, hv1, ↓reduceIte, eval_X, map_one, div_one, hprof0_lt _ _ hw]
                dsimp only [inclPi23U0]; rw [dif_pos hw]
      rw [hpeq, hpt, mul_zero]
    -- Evaluate `hcl_s` at any `(gp, u)` by lifting `gp` via `inclPi23U0` and setting `w1Init 3 := u`!
    intro gp u h1u h2u
    let a : InitialData 4 K := fun w ↦
      if w = w1Init 3 then u
      else if hw : ∃ v : NonTop4, inclPi23U0 v = w then gp (Classical.choose hw) else 0
    have ha_u : a (w1Init 3) = u := by simp [a]
    have ha_incl (v : NonTop4) : a (inclPi23U0 v) = gp v := by
      have hne : inclPi23U0 v ≠ w1Init 3 :=
        (by decide : ∀ v : NonTop4, inclPi23U0 v ≠ w1Init 3) v
      have hex : ∃ v' : NonTop4, inclPi23U0 v' = inclPi23U0 v := ⟨v, rfl⟩
      dsimp only [a]; rw [if_neg hne, dif_pos hex]
      exact congrArg gp (inclPi23U0_injective (Classical.choose_spec hex))
    have hm1_ev (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
        eval a (rename (pi23Base ∘ lowerInitSub 1) F) = eval (update (gp ∘ map1) (w1Sub 2) u) F := by
      rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hmem := hF hv
      simp only [fiveSurvivingVars, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi23Base (lowerInitSub 1 (w1Sub 0)) = inclPi23U0 bSub by decide, ha_incl]; rfl
      · rw [update_self, comp_apply, comp_apply,
          show pi23Base (lowerInitSub 1 (w1Sub 2)) = w1Init 3 by decide, ha_u]
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi23Base (lowerInitSub 1 (w2Sub 0 1 (by decide))) = inclPi23U0 (w1Sub 1) by decide, ha_incl]; rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi23Base (lowerInitSub 1 (w2Sub 0 2 (by decide))) = inclPi23U0 (w1Sub 2) by decide, ha_incl]; rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi23Base (lowerInitSub 1 (w2Sub 0 3 (by decide))) = inclPi23U0 (w1Sub 3) by decide, ha_incl]; rfl
    have hm2_ev (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
        eval a (rename (pi23Base ∘ lowerInitSub 2) F) = eval (update (gp ∘ map2) (w1Sub 2) u) F := by
      rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hmem := hF hv
      simp only [fiveSurvivingVars, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi23Base (lowerInitSub 2 (w1Sub 0)) = inclPi23U0 bSub by decide, ha_incl]; rfl
      · rw [update_self, comp_apply, comp_apply,
          show pi23Base (lowerInitSub 2 (w1Sub 2)) = w1Init 3 by decide, ha_u]
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi23Base (lowerInitSub 2 (w2Sub 0 1 (by decide))) = inclPi23U0 (w1Sub 0) by decide, ha_incl]; rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi23Base (lowerInitSub 2 (w2Sub 0 2 (by decide))) = inclPi23U0 (w1Sub 2) by decide, ha_incl]; rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi23Base (lowerInitSub 2 (w2Sub 0 3 (by decide))) = inclPi23U0 (w1Sub 3) by decide, ha_incl]; rfl
    have hden_s : ∀ v : NonTop4, eval a (den0_s v) ≠ 0 := by
      intro v; dsimp only [den0_s]; split_ifs
      · rwa [hm1_ev mA hmA_sub]
      · rwa [hm2_ev mA hmA_sub]
      · simp
    have hev := congrArg (MvPolynomial.eval a) hcl_s
    rw [map_zero, eval_clearRatProf3 1 num0_s den0_s hR a hden_s] at hev
    have h0 := (mul_eq_zero.mp hev).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden_s v))
    rw [← h0]
    refine eval_eq_of_eq_on_vars fun v _ ↦ ?_
    by_cases hv1 : v = w3Sub 1
    · subst hv1; dsimp only [num0_s, den0_s, m2A, m2B]
      simp only [update_self, (by decide : w3Sub 1 ≠ w3Sub 0), ↓reduceIte, map_neg,
        hm2_ev mA hmA_sub, hm2_ev mB hmB_sub]
    · by_cases hv0 : v = w3Sub 0
      · subst hv0; dsimp only [num0_s, den0_s, m1A, m1B]
        simp only [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), update_self, ↓reduceIte, map_neg,
          hm1_ev mA hmA_sub, hm1_ev mB hmB_sub]
      · dsimp only [num0_s, den0_s]
        simp only [update_of_ne hv1, update_of_ne hv0, hv0, hv1, ↓reduceIte, eval_X, map_one,
          div_one, ha_incl]
  -- Step 3: Eliminate `w1Sub 2` via `notMem_vars_u2_of_two_slot_locus`!
  have hno_u2 : w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars :=
    notMem_vars_u2_of_two_slot_locus h hmA_ne hm_cop hmA_sub hmB_sub hm_deg (w3Sub 0) (w3Sub 1)
      (by decide) map1 map2
      (fun x hx y hy hxy ↦ by
        rw [Finset.mem_coe] at hx hy; dsimp only [map1] at hxy; revert x hx y hy hxy; decide)
      (fun x hx y hy hxy ↦ by
        rw [Finset.mem_coe] at hx hy; dsimp only [map2] at hxy; revert x hx y hy hxy; decide)
      (by dsimp only [map1]; decide) (by dsimp only [map2]; decide)
      fun gp u h1 h2 ↦ ⟨hlocus_u (topASub P) hAdeg hU0_deg.1 gp u h1 h2,
        hlocus_u (topBSub P) hBdeg hU0_deg.2 gp u h1 h2⟩
  refine ⟨hno_u2, fun gp h1 h2 ↦ ?_⟩
  have h1' : eval (update (gp ∘ map1) (w1Sub 2) 0) mA ≠ 0 := by
    rwa [eval_update_of_notMem_vars hno_u2.1]
  have h2' : eval (update (gp ∘ map2) (w1Sub 2) 0) mA ≠ 0 := by
    rwa [eval_update_of_notMem_vars hno_u2.1]
  have hA := hlocus_u (topASub P) hAdeg hU0_deg.1 gp 0 h1' h2'
  have hB := hlocus_u (topBSub P) hBdeg hU0_deg.2 gp 0 h1' h2'
  rw [eval_update_of_notMem_vars hno_u2.1, eval_update_of_notMem_vars hno_u2.2,
    eval_update_of_notMem_vars hno_u2.1, eval_update_of_notMem_vars hno_u2.2] at hA hB
  exact ⟨hA, hB⟩

/-! ## 5. `π₁₃(μ)` Branch-1A Locus Theorem (comparisons `U₃` and `U₁`) -/

private def pi13Base (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 4 then w1Init 2 else w

private def inclPi13U0 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
    pi13Base ⟨Fin.insertNth 0 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 1
  else if u = w3Sub 2 then w1Init 4
  else w2Init 1 2 (by decide)

private theorem inclPi13U0_injective : Injective inclPi13U0 := by decide

private def inclPi13U1 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
    pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 0
  else if u = w3Sub 2 then w1Init 3
  else w1Init 4

private theorem inclPi13U1_injective : Injective inclPi13U1 := by decide

private def inclPi13U3 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4 then
    pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 0
  else if u = w3Sub 2 then w1Init 1
  else w1Init 4

private theorem inclPi13U3_injective : Injective inclPi13U3 := by decide

private theorem pi13_lower_free_inj : ∀ k : Fin 5, k = 2 ∨ k = 4 →
    Injective (pi13Base ∘ lowerInitSub k) := by decide

set_option maxHeartbeats 3200000 in
/-- **Theorem B (`π₁₃(μ)` Branch-1A Locus):**
If EITHER (`w₀₁` or `w₀₃` is alive in `(M13A, M13B)`) OR (`w₀₂` or `w₀₃` is alive in `(MA, MB)`),
then on `π₁₃(μ)` upper `0` is degenerate, `w1Sub 2` is dead in `(M13A, M13B)` (so `M13` shares the
ratio of `rename tripleCollapse (mA, mB)`), `w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars`, and
`(topASub P, topBSub P)` vanish identically on
`J_F^{(13)} = {y₀ = -mB(b, u₁, u₂, u₃)/mA(...), y₂ = -mB(b, u₀, u₁, u₃)/mA(...)}`. -/
theorem pi13_branch1A_locus_of_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {α β CA CB MA MB M13A M13B g g' mA mB : MvPolynomial NonTop4 K}
    (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hα_W : α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1)
    (hβ_W : β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hΛ13A : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0)
    (hΛ13B : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0)
    (hg_ne : g ≠ 0) (hg'_ne : g' ≠ 0) (hmA_ne : mA ≠ 0)
    (hMA_eq_gm : MA = g * mA) (hMB_eq_gm : MB = g * mB)
    (hCA_f : CA = g' * rename tripleCollapse mA) (hCB_f : CB = g' * rename tripleCollapse mB)
    (hm_cop : ∀ q, q ∣ mA → q ∣ mB → IsUnit q)
    (hmA_sub : mA.vars ⊆ fiveSurvivingVars) (hmB_sub : mB.vars ⊆ fiveSurvivingVars)
    (hm_deg : ∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1)
    (hMA_cl : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MA)
    (hMB_cl : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MB)
    (hM13A_ne : M13A ≠ 0)
    (hM13_no3 : w1Sub 3 ∉ M13A.vars ∧ w1Sub 3 ∉ M13B.vars)
    (hM13_deg : ∀ v : NonTop4, v ≠ w1Sub 1 → M13A.degreeOf v ≤ 1 ∧ M13B.degreeOf v ≤ 1)
    (hM13A_cl : clearOneSlot h13Collapse (w3Sub 0)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) =
        (rename shiftS1ToH13 α * X (w3Sub 2) + rename shiftS1ToH13 β) * M13A)
    (hM13B_cl : clearOneSlot h13Collapse (w3Sub 0)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) =
        (rename shiftS1ToH13 α * X (w3Sub 2) + rename shiftS1ToH13 β) * M13B)
    (hM13A_t0 : rename tripleCollapse M13A =
      (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
      (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    (hM13B_t0 : rename tripleCollapse M13B =
      (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
      (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB)
    (halive : (pderiv (w2Sub 0 1 (by decide)) M13A * M13B - M13A * pderiv (w2Sub 0 1 (by decide)) M13B ≠ 0 ∨
               pderiv (w2Sub 0 3 (by decide)) M13A * M13B - M13A * pderiv (w2Sub 0 3 (by decide)) M13B ≠ 0) ∨
              (pderiv (w2Sub 0 2 (by decide)) MA * MB - MA * pderiv (w2Sub 0 2 (by decide)) MB ≠ 0 ∨
               pderiv (w2Sub 0 3 (by decide)) MA * MB - MA * pderiv (w2Sub 0 3 (by decide)) MB ≠ 0)) :
    (w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars) ∧
    (∀ (gp : NonTop4 → K),
      let map1 : NonTop4 → NonTop4 := fun v ↦
        if v = w1Sub 0 then bSub
        else if v = w2Sub 0 1 (by decide) then w1Sub 1
        else if v = w2Sub 0 2 (by decide) then w1Sub 2
        else if v = w2Sub 0 3 (by decide) then w1Sub 3
        else v
      let map2 : NonTop4 → NonTop4 := fun v ↦
        if v = w1Sub 0 then bSub
        else if v = w2Sub 0 1 (by decide) then w1Sub 0
        else if v = w2Sub 0 2 (by decide) then w1Sub 1
        else if v = w2Sub 0 3 (by decide) then w1Sub 3
        else v
      eval (gp ∘ map1) mA ≠ 0 → eval (gp ∘ map2) mA ≠ 0 →
      eval (update (update gp (w3Sub 0) (-eval (gp ∘ map1) mB / eval (gp ∘ map1) mA))
          (w3Sub 2) (-eval (gp ∘ map2) mB / eval (gp ∘ map2) mA)) (topASub P) = 0 ∧
      eval (update (update gp (w3Sub 0) (-eval (gp ∘ map1) mB / eval (gp ∘ map1) mA))
          (w3Sub 2) (-eval (gp ∘ map2) mB / eval (gp ∘ map2) mA)) (topBSub P) = 0) := by
  have hMA_P := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA_P w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA_P v
  set α₁₃ := rename shiftS1ToH13 α
  set β₁₃ := rename shiftS1ToH13 β
  set α₂₃ := rename shiftS1ToH23 α
  set β₂₃ := rename shiftS1ToH23 β
  have hα₁₃_eq : α₁₃ = rename shiftS1GraphEquiv α :=
    rename_eq_of_eq_on_vars fun v hv ↦ by rw [Finset.mem_singleton.mp (hα_subW hv)]; decide
  have hβ₁₃_eq : β₁₃ = rename shiftS1GraphEquiv β :=
    rename_eq_of_eq_on_vars fun v hv ↦ by rw [Finset.mem_singleton.mp (hβ_subW hv)]; decide
  have hα₂₃_eq : α₂₃ = rename swapW12U2Equiv α :=
    rename_eq_of_eq_on_vars fun v hv ↦ by rw [Finset.mem_singleton.mp (hα_subW hv)]; decide
  have hβ₂₃_eq : β₂₃ = rename swapW12U2Equiv β :=
    rename_eq_of_eq_on_vars fun v hv ↦ by rw [Finset.mem_singleton.mp (hβ_subW hv)]; decide
  have hα₁₃_ne : α₁₃ ≠ 0 := by
    rw [hα₁₃_eq]; exact (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hcop₁₃ : ∀ q, q ∣ α₁₃ → q ∣ β₁₃ → IsUnit q := by
    rw [hα₁₃_eq, hβ₁₃_eq]; exact coprime_rename_of_equiv shiftS1GraphEquiv hcop
  have hα₁₃_sub : α₁₃.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv; rw [hα₁₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
  have hβ₁₃_sub : β₁₃.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv; rw [hβ₁₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    rw [Finset.mem_singleton.mp (hβ_subW hu)]; decide
  have hα₂₃_sub : α₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv; rw [hα₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv α hv)
    rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
  have hβ₂₃_sub : β₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv; rw [hβ₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv β hv)
    rw [Finset.mem_singleton.mp (hβ_subW hu)]; decide
  have hα₁₃_d : α₁₃.degreeOf (w1Sub 1) ≤ 1 := by
    rw [hα₁₃_eq]
    have h1 := degreeOf_rename_le_of_unique_preimage shiftS1GraphEquiv α (w2Sub 1 2 (by decide))
      (fun x hx ↦ shiftS1GraphEquiv.injective hx)
    have hs : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
    rw [hs] at h1; exact h1.trans hα_W
  have hβ₁₃_d : β₁₃.degreeOf (w1Sub 1) ≤ 1 := by
    rw [hβ₁₃_eq]
    have h1 := degreeOf_rename_le_of_unique_preimage shiftS1GraphEquiv β (w2Sub 1 2 (by decide))
      (fun x hx ↦ shiftS1GraphEquiv.injective hx)
    have hs : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
    rw [hs] at h1; exact h1.trans hβ_W
  have hW_μ₁₃ : pderiv (w1Sub 1) α₁₃ * β₁₃ - α₁₃ * pderiv (w1Sub 1) β₁₃ ≠ 0 := by
    intro h0
    have ⟨h1, h2⟩ := notMem_vars_of_coprime_wron_zero hα₁₃_ne hcop₁₃ hα₁₃_d hβ₁₃_d (by linear_combination -h0)
    rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
    · have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
      subst hvW
      have hm := (mem_vars_rename_of_injective shiftS1GraphEquiv.injective α _).mpr hv
      rw [← hα₁₃_eq] at hm; exact h1 ((by decide : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1) ▸ hm)
    · have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
      subst hvW
      have hm := (mem_vars_rename_of_injective shiftS1GraphEquiv.injective β _).mpr hv
      rw [← hβ₁₃_eq] at hm; exact h2 ((by decide : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1) ▸ hm)
  -- Renamings on `π₁₃` (`u = w1Init 2`)
  set αu : MvPolynomial (InitialVertex 4) K := rename (pi13Base ∘ lowerInitSub 1) α₁₃
  set βu : MvPolynomial (InitialVertex 4) K := rename (pi13Base ∘ lowerInitSub 1) β₁₃
  set M1A := rename (pi13Base ∘ lowerInitSub 1) M13A
  set M1B := rename (pi13Base ∘ lowerInitSub 1) M13B
  set M3A := rename (pi13Base ∘ lowerInitSub 3) MA
  set M3B := rename (pi13Base ∘ lowerInitSub 3) MB
  set m3A := rename (pi13Base ∘ lowerInitSub 3) mA
  set m3B := rename (pi13Base ∘ lowerInitSub 3) mB
  set A2 := rename (pi13Base ∘ lowerInitSub 2) (topASub P)
  set B2 := rename (pi13Base ∘ lowerInitSub 2) (topBSub P)
  set A4 := rename (pi13Base ∘ lowerInitSub 4) (topASub P)
  set B4 := rename (pi13Base ∘ lowerInitSub 4) (topBSub P)
  have hαu_eq : αu = rename (lowerInitSub 1) α₁₃ :=
    rename_eq_of_eq_on_vars fun v hv ↦ by rw [Finset.mem_singleton.mp (hα₁₃_sub hv)]; decide
  have hβu_eq : βu = rename (lowerInitSub 1) β₁₃ :=
    rename_eq_of_eq_on_vars fun v hv ↦ by rw [Finset.mem_singleton.mp (hβ₁₃_sub hv)]; decide
  have hαu_sub : αu.vars ⊆ ({w1Init 2} : Finset (InitialVertex 4)) := by
    intro w hw; rw [hαu_eq] at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hw)
    rw [Finset.mem_singleton.mp (hα₁₃_sub hv)]; decide
  have hβu_sub : βu.vars ⊆ ({w1Init 2} : Finset (InitialVertex 4)) := by
    intro w hw; rw [hβu_eq] at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hw)
    rw [Finset.mem_singleton.mp (hβ₁₃_sub hv)]; decide
  have hαu_ne : αu ≠ 0 := by
    rw [hαu_eq]; exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 1))).mpr hα₁₃_ne
  have hαu_d : αu.degreeOf (w1Init 2) ≤ 1 := by
    rw [hαu_eq]
    have h1 := degreeOf_rename_le_of_unique_preimage (lowerInitSub 1) α₁₃ (w1Sub 1)
      (fun x hx ↦ lowerInitSub_injective 1 hx)
    have hs : lowerInitSub 1 (w1Sub 1) = w1Init 2 := by decide
    rw [hs] at h1; exact h1.trans hα₁₃_d
  have hβu_d : βu.degreeOf (w1Init 2) ≤ 1 := by
    rw [hβu_eq]
    have h1 := degreeOf_rename_le_of_unique_preimage (lowerInitSub 1) β₁₃ (w1Sub 1)
      (fun x hx ↦ lowerInitSub_injective 1 hx)
    have hs : lowerInitSub 1 (w1Sub 1) = w1Init 2 := by decide
    rw [hs] at h1; exact h1.trans hβ₁₃_d
  have hW_μu : pderiv (w1Init 2) αu * βu - αu * pderiv (w1Init 2) βu ≠ 0 := by
    rw [hαu_eq, hβu_eq]
    have hs : lowerInitSub 1 (w1Sub 1) = w1Init 2 := by decide
    have hu : ∀ x : NonTop4, lowerInitSub 1 x = lowerInitSub 1 (w1Sub 1) ↔ x = w1Sub 1 :=
      fun x ↦ ⟨fun hx ↦ lowerInitSub_injective 1 hx, fun hx ↦ hx ▸ rfl⟩
    rw [← hs, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, ← map_mul, ← map_mul, ← map_sub]
    exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 1))).mpr hW_μ₁₃
  -- Clean injective renamings for `M1A, M1B` (since `w1Sub 3 ∉ M13A, M13B`) and `m3A, m3B, M3A`
  have hM1_eq (F : MvPolynomial NonTop4 K) (hF3 : w1Sub 3 ∉ F.vars) :
      rename (pi13Base ∘ lowerInitSub 1) F = rename (lowerInitSub 1) F :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ v : NonTop4, v ≠ w1Sub 3 → pi13Base (lowerInitSub 1 v) = lowerInitSub 1 v) v
        (fun e ↦ hF3 (e ▸ hv))
  have hm3_eq (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
      rename (pi13Base ∘ lowerInitSub 3) F = rename (lowerInitSub 3) F :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ v ∈ fiveSurvivingVars, pi13Base (lowerInitSub 3 v) = lowerInitSub 3 v) v (hF hv)
  have hM1A_ne : M1A ≠ 0 := by
    dsimp only [M1A]; rw [hM1_eq M13A hM13_no3.1]
    exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 1))).mpr hM13A_ne
  have hm3A_ne : m3A ≠ 0 := by
    dsimp only [m3A]; rw [hm3_eq mA hmA_sub]
    exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 3))).mpr hmA_ne
  have hMA_ne : MA ≠ 0 := hMA_eq_gm ▸ mul_ne_zero hg_ne hmA_ne
  have hMA_no3 : w1Sub 3 ∉ MA.vars := by
    have hno3_cl : w1Sub 3 ∉ (clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ (topASub P)).vars := by
      intro hv; unfold clearOneSlot at hv
      rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hr
        · exact (by decide : w1Sub 3 ≠ w1Sub 2) (Finset.mem_singleton.mp (hα₂₃_sub ha))
        · obtain ⟨x, _, heq⟩ := Finset.mem_image.mp (vars_rename pairCollapse23 _ hr)
          exact (by decide : ∀ x : NonTop4, pairCollapse23 x ≠ w1Sub 3) x heq
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with hb | hr
        · exact (by decide : w1Sub 3 ≠ w1Sub 2) (Finset.mem_singleton.mp (hβ₂₃_sub hb))
        · obtain ⟨x, _, heq⟩ := Finset.mem_image.mp (vars_rename pairCollapse23 _ hr)
          exact (by decide : ∀ x : NonTop4, pairCollapse23 x ≠ w1Sub 3) x heq
    have hα₂₃_ne : α₂₃ ≠ 0 := by
      rw [hα₂₃_eq]; exact (map_ne_zero_iff _ (rename_injective _ swapW12U2Equiv.injective)).mpr hα
    have hQ1_ne : α₂₃ * X (w3Sub 1) + β₂₃ ≠ 0 := by
      intro h0; have hpd := congrArg (pderiv (w3Sub 1)) h0
      rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hα₂₃_sub h') (by decide)),
        pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hβ₂₃_sub h') (by decide))] at hpd
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
      exact hα₂₃_ne hpd
    exact notMem_vars_of_dvd (hMA_cl ▸ mul_ne_zero hQ1_ne hMA_ne)
      ⟨α₂₃ * X (w3Sub 1) + β₂₃, by rw [hMA_cl, mul_comm]⟩ hno3_cl
  have hM3A_ne : M3A ≠ 0 := by
    have h1 : M3A = rename (lowerInitSub 3) MA :=
      rename_eq_of_eq_on_vars fun v hv ↦
        (by decide : ∀ v : NonTop4, v ≠ w1Sub 3 → pi13Base (lowerInitSub 3 v) = lowerInitSub 3 v) v
          (fun e ↦ hMA_no3 (e ▸ hv))
    rw [h1]; exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 3))).mpr hMA_ne
  have htopA_ne : topASub P ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P (w3Sub 0) (by simp [wronskianSub, h0])
  have hA2_ne : A2 ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (pi13_lower_free_inj 2 (Or.inl rfl)))).mpr htopA_ne
  have hA4_ne : A4 ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (pi13_lower_free_inj 4 (Or.inr rfl)))).mpr htopA_ne
  have hW_free (k : Fin 5) (hk : k = 2 ∨ k = 4) (σ : NonTop4) :
      rename (pi13Base ∘ lowerInitSub k) (wronskianSub P σ) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ (pi13_lower_free_inj k hk))).mpr
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P σ)
  -- Evaluation on `π₁₃(μ)`: `dπ a` sets `w234 = w124 = -βu/αu`
  set Q2u : MvPolynomial (InitialVertex 4) K := αu * X w024 + βu
  have hQ2u_ne : Q2u ≠ 0 := by
    intro h0; have hpd := congrArg (pderiv w024) h0
    rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide)),
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hβu_sub h') (by decide))] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    exact hαu_ne hpd
  let dπ (a : InitialData 4 K) : InitialData 4 K :=
    update (update (a ∘ pi13Base) w234 (-eval a βu / eval a αu)) w124 (-eval a βu / eval a αu)
  have hdπ_at (a : InitialData 4 K) (v : InitialVertex 4) (h1 : v ≠ w234) (h2 : v ≠ w124) :
      dπ a v = a (pi13Base v) := by
    simp only [dπ, update_of_ne h2, update_of_ne h1, comp_apply]
  -- Lower `0` is degenerate (`L₀ ∈ Λ₁₃`)
  have hL0_deg (a : InitialData 4 K) (hαa : eval a αu ≠ 0) :
      eval (dπ a) (lowerA4 (polyFn P) 0) = 0 ∧ eval (dπ a) (lowerB4 (polyFn P) 0) = 0 := by
    have hα_0 : eval (a ∘ pi13Base ∘ lowerInitSub 0) α₁₃ = eval a αu := by
      dsimp only [αu]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hα₁₃_sub hv)]; exact congrArg a (by decide)
    have hβ_0 : eval (a ∘ pi13Base ∘ lowerInitSub 0) β₁₃ = eval a βu := by
      dsimp only [βu]; conv_rhs => rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hβ₁₃_sub hv)]; exact congrArg a (by decide)
    have hcomp0 : dπ a ∘ lowerInitSub 0 =
        update (update ((a ∘ pi13Base ∘ lowerInitSub 0) ∘ h13Collapse)
          (w3Sub 0) (-eval a βu / eval a αu)) (w3Sub 2) (-eval a βu / eval a αu) := by
      funext u
      by_cases hu0 : u = w3Sub 0
      · subst hu0
        rw [comp_apply, show lowerInitSub 0 (w3Sub 0) = w234 by decide,
          show dπ a w234 = -eval a βu / eval a αu by simp [dπ, (by decide : w234 ≠ w124)],
          update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), update_self]
      · by_cases hu2 : u = w3Sub 2
        · subst hu2
          rw [comp_apply, show lowerInitSub 0 (w3Sub 2) = w124 by decide,
            show dπ a w124 = -eval a βu / eval a αu by simp [dπ], update_self]
        · have hne1 : lowerInitSub 0 u ≠ w234 :=
            (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → lowerInitSub 0 u ≠ w234) u hu0
          have hne2 : lowerInitSub 0 u ≠ w124 :=
            (by decide : ∀ u : NonTop4, u ≠ w3Sub 2 → lowerInitSub 0 u ≠ w124) u hu2
          have hpc : pi13Base (lowerInitSub 0 u) = pi13Base (lowerInitSub 0 (h13Collapse u)) :=
            (by decide : ∀ u : NonTop4, pi13Base (lowerInitSub 0 u) = pi13Base (lowerInitSub 0 (h13Collapse u))) u
          rw [comp_apply, hdπ_at a _ hne1 hne2, update_of_ne hu2, update_of_ne hu0, comp_apply,
            comp_apply, comp_apply, hpc]
    have hvan (R : MvPolynomial NonTop4 K) (hR0 : R.degreeOf (w3Sub 0) ≤ 1) (hR2 : R.degreeOf (w3Sub 2) ≤ 1)
        (hΛ : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2) α₁₃ β₁₃ R = 0) :
        eval (dπ a ∘ lowerInitSub 0) R = 0 := by
      have hev := congrArg (MvPolynomial.eval (a ∘ pi13Base ∘ lowerInitSub 0)) hΛ
      rw [map_zero, eval_clearTwoSlots h13Collapse (by decide) α₁₃ β₁₃
        hR0 hR2 _ (hα_0.symm ▸ hαa), hα_0, hβ_0, ← hcomp0] at hev
      exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 hαa)
    rw [lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename, eval_rename]
    exact ⟨hvan _ (hAdeg _) (hAdeg _) hΛ13A, hvan _ (hBdeg _) (hBdeg _) hΛ13B⟩
  -- Lower `1` on `dπ a`: `αu · (A₁, B₁) = Q2u · (M1A, M1B)`
  have hL1_eval (a : InitialData 4 K) (hαa : eval a αu ≠ 0) :
      eval a αu * eval (dπ a) (lowerA4 (polyFn P) 1) = eval a Q2u * eval a M1A ∧
      eval a αu * eval (dπ a) (lowerB4 (polyFn P) 1) = eval a Q2u * eval a M1B := by
    have hα_1 : eval (a ∘ pi13Base ∘ lowerInitSub 1) α₁₃ = eval a αu := by
      dsimp only [αu]; conv_rhs => rw [eval_rename]
    have hβ_1 : eval (a ∘ pi13Base ∘ lowerInitSub 1) β₁₃ = eval a βu := by
      dsimp only [βu]; conv_rhs => rw [eval_rename]
    have hcomp1 : dπ a ∘ lowerInitSub 1 =
        update ((a ∘ pi13Base ∘ lowerInitSub 1) ∘ h13Collapse)
          (w3Sub 0) (-eval a βu / eval a αu) := by
      funext u
      by_cases hu0 : u = w3Sub 0
      · subst hu0
        rw [update_self, comp_apply, show lowerInitSub 1 (w3Sub 0) = w234 by decide]
        simp [dπ, (by decide : w234 ≠ w124)]
      · have hne1 : lowerInitSub 1 u ≠ w234 :=
          (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → lowerInitSub 1 u ≠ w234) u hu0
        have hne2 : lowerInitSub 1 u ≠ w124 :=
          (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → lowerInitSub 1 u ≠ w124) u hu0
        have hpc : pi13Base (lowerInitSub 1 u) = pi13Base (lowerInitSub 1 (h13Collapse u)) :=
          (by decide : ∀ u : NonTop4, pi13Base (lowerInitSub 1 u) = pi13Base (lowerInitSub 1 (h13Collapse u))) u
        rw [comp_apply, hdπ_at a _ hne1 hne2, update_of_ne hu0, comp_apply, comp_apply, comp_apply, hpc]
    have hy2_1 : (a ∘ pi13Base ∘ lowerInitSub 1) (w3Sub 2) = a w024 := by
      have h1 : pi13Base (lowerInitSub 1 (w3Sub 2)) = w024 := by decide
      simp [comp_apply, h1]
    have haux (R M : MvPolynomial NonTop4 K) (hR0 : R.degreeOf (w3Sub 0) ≤ 1)
        (hcl : clearOneSlot h13Collapse (w3Sub 0) α₁₃ β₁₃ R = (α₁₃ * X (w3Sub 2) + β₁₃) * M) :
        eval a αu * eval (dπ a ∘ lowerInitSub 1) R =
          eval a Q2u * eval a (rename (pi13Base ∘ lowerInitSub 1) M) := by
      have hev := congrArg (MvPolynomial.eval (a ∘ pi13Base ∘ lowerInitSub 1)) hcl
      rw [eval_clearOneSlot h13Collapse (w3Sub 0) α₁₃ β₁₃ hR0 _ (hα_1.symm ▸ hαa),
        hα_1, hβ_1, ← hcomp1] at hev
      simp only [map_mul, map_add, eval_X, hα_1, hβ_1, hy2_1] at hev
      rw [hev, eval_rename (p := M)]; dsimp only [Q2u]; rw [map_add, map_mul, eval_X]
    rw [lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
      eval_rename (p := topASub P), eval_rename (p := topBSub P)]
    exact ⟨haux _ M13A (hAdeg _) hM13A_cl, haux _ M13B (hBdeg _) hM13B_cl⟩
  -- Lower `3` on `dπ a`: `αu · (A₃, B₃) = Q2u · (M3A, M3B)`
  have hL3_eval (a : InitialData 4 K) (hαa : eval a αu ≠ 0) :
      eval a αu * eval (dπ a) (lowerA4 (polyFn P) 3) = eval a Q2u * eval a M3A ∧
      eval a αu * eval (dπ a) (lowerB4 (polyFn P) 3) = eval a Q2u * eval a M3B := by
    have hα_3 : eval (a ∘ pi13Base ∘ lowerInitSub 3) α₂₃ = eval a αu := by
      rw [hα₂₃_eq]; dsimp only [αu]; rw [hα₁₃_eq, eval_rename, eval_rename, eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hα_subW hv)]
        have h1 : swapW12U2Equiv (w2Sub 1 2 (by decide)) = w1Sub 2 := by decide
        have h2 : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
        have h3 : pi13Base (lowerInitSub 3 (w1Sub 2)) = w1Init 2 := by decide
        have h4 : pi13Base (lowerInitSub 1 (w1Sub 1)) = w1Init 2 := by decide
        simp [comp_apply, h1, h2, h3, h4]
    have hβ_3 : eval (a ∘ pi13Base ∘ lowerInitSub 3) β₂₃ = eval a βu := by
      rw [hβ₂₃_eq]; dsimp only [βu]; rw [hβ₁₃_eq, eval_rename, eval_rename, eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ by
        rw [Finset.mem_singleton.mp (hβ_subW hv)]
        have h1 : swapW12U2Equiv (w2Sub 1 2 (by decide)) = w1Sub 2 := by decide
        have h2 : shiftS1GraphEquiv (w2Sub 1 2 (by decide)) = w1Sub 1 := by decide
        have h3 : pi13Base (lowerInitSub 3 (w1Sub 2)) = w1Init 2 := by decide
        have h4 : pi13Base (lowerInitSub 1 (w1Sub 1)) = w1Init 2 := by decide
        simp [comp_apply, h1, h2, h3, h4]
    have hcomp3 : dπ a ∘ lowerInitSub 3 =
        update ((a ∘ pi13Base ∘ lowerInitSub 3) ∘ pairCollapse23)
          (w3Sub 0) (-eval a βu / eval a αu) := by
      funext u
      by_cases hu0 : u = w3Sub 0
      · subst hu0
        rw [update_self, comp_apply, show lowerInitSub 3 (w3Sub 0) = w124 by decide]; simp [dπ]
      · have hne1 : lowerInitSub 3 u ≠ w234 :=
          (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → lowerInitSub 3 u ≠ w234) u hu0
        have hne2 : lowerInitSub 3 u ≠ w124 :=
          (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → lowerInitSub 3 u ≠ w124) u hu0
        have hpc : pi13Base (lowerInitSub 3 u) = pi13Base (lowerInitSub 3 (pairCollapse23 u)) :=
          (by decide : ∀ u : NonTop4, pi13Base (lowerInitSub 3 u) = pi13Base (lowerInitSub 3 (pairCollapse23 u))) u
        rw [comp_apply, hdπ_at a _ hne1 hne2, update_of_ne hu0, comp_apply, comp_apply, comp_apply, hpc]
    have hy1_3 : (a ∘ pi13Base ∘ lowerInitSub 3) (w3Sub 1) = a w024 := by
      have h1 : pi13Base (lowerInitSub 3 (w3Sub 1)) = w024 := by decide
      simp [comp_apply, h1]
    have haux (R M : MvPolynomial NonTop4 K) (hR0 : R.degreeOf (w3Sub 0) ≤ 1)
        (hcl : clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ R = (α₂₃ * X (w3Sub 1) + β₂₃) * M) :
        eval a αu * eval (dπ a ∘ lowerInitSub 3) R =
          eval a Q2u * eval a (rename (pi13Base ∘ lowerInitSub 3) M) := by
      have hev := congrArg (MvPolynomial.eval (a ∘ pi13Base ∘ lowerInitSub 3)) hcl
      rw [eval_clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ hR0 _ (hα_3.symm ▸ hαa),
        hα_3, hβ_3, ← hcomp3] at hev
      simp only [map_mul, map_add, eval_X, hα_3, hβ_3, hy1_3] at hev
      rw [hev, eval_rename (p := M)]; dsimp only [Q2u]; rw [map_add, map_mul, eval_X]
    rw [lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P,
      eval_rename (p := topASub P), eval_rename (p := topBSub P)]
    exact ⟨haux _ MA (hAdeg _) hMA_cl, haux _ MB (hBdeg _) hMB_cl⟩
  -- Lowers `2, 4` on `dπ a`
  have hL24_eval (a : InitialData 4 K) (k : Fin 5) (hk : k = 2 ∨ k = 4) (R : MvPolynomial NonTop4 K) :
      eval (dπ a ∘ lowerInitSub k) R = eval a (rename (pi13Base ∘ lowerInitSub k) R) := by
    rw [eval_rename]
    refine eval_eq_of_eq_on_vars fun v _ ↦ by
      have h1 : lowerInitSub k v ≠ w234 :=
        (by decide : ∀ k : Fin 5, k = 2 ∨ k = 4 → ∀ v : NonTop4, lowerInitSub k v ≠ w234) k hk v
      have h2 : lowerInitSub k v ≠ w124 :=
        (by decide : ∀ k : Fin 5, k = 2 ∨ k = 4 → ∀ v : NonTop4, lowerInitSub k v ≠ w124) k hk v
      rw [comp_apply, hdπ_at a _ h1 h2, comp_apply, comp_apply]
  -- Rational profile `prof0` for `U₀` (uses `M1A, M1B, A2, B2, m3A, m3B, A4, B4`)
  let num0 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
      X (pi13Base ⟨Fin.insertNth 0 true v.1, hw⟩)
    else if v = w3Sub 0 then -M1B
    else if v = w3Sub 1 then -B2
    else if v = w3Sub 2 then -m3B
    else -B4
  let den0 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then 1
    else if v = w3Sub 0 then M1A
    else if v = w3Sub 1 then A2
    else if v = w3Sub 2 then m3A
    else A4
  let prof0 (a : InitialData 4 K) : NonTop4 → K := fun v ↦ eval a (num0 v) / eval a (den0 v)
  have hprof0_lt (a : InitialData 4 K) (v : NonTop4)
      (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4) :
      prof0 a v = a (pi13Base ⟨Fin.insertNth 0 true v.1, hw⟩) := by
    dsimp only [prof0, num0, den0]; simp only [hw, ↓reduceDIte, ↓reduceIte, eval_X, map_one, div_one]
  have hprof0_y0 (a : InitialData 4 K) : prof0 a (w3Sub 0) = -eval a M1B / eval a M1A := by
    have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) < 4 := by decide
    dsimp only [prof0, num0, den0]; simp only [hn, ↓reduceDIte, ↓reduceIte, map_neg]
  have hprof0_y1 (a : InitialData 4 K) : prof0 a (w3Sub 1) = -eval a B2 / eval a A2 := by
    have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) < 4 := by decide
    dsimp only [prof0, num0, den0]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 1 ≠ w3Sub 0), map_neg]
  have hprof0_y2 (a : InitialData 4 K) : prof0 a (w3Sub 2) = -eval a m3B / eval a m3A := by
    have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) < 4 := by decide
    dsimp only [prof0, num0, den0]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 2 ≠ w3Sub 0),
      (by decide : w3Sub 2 ≠ w3Sub 1), map_neg]
  have hprof0_y3 (a : InitialData 4 K) : prof0 a (w3Sub 3) = -eval a B4 / eval a A4 := by
    have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) < 4 := by decide
    dsimp only [prof0, num0, den0]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 3 ≠ w3Sub 0),
      (by decide : w3Sub 3 ≠ w3Sub 1), (by decide : w3Sub 3 ≠ w3Sub 2), map_neg]
  have hden0_ne (a : InitialData 4 K) (h1 : eval a M1A ≠ 0) (h2 : eval a A2 ≠ 0)
      (h3 : eval a m3A ≠ 0) (h4 : eval a A4 ≠ 0) (v : NonTop4) : eval a (den0 v) ≠ 0 := by
    dsimp only [den0]; split_ifs <;> simp [h1, h2, h3, h4]
  -- Step 1: Prove `U₀` is DEGENERATE (`U0A = 0 ∧ U0B = 0`) using `U₃` (branch left) or `U₁` (branch right)!
  set U0A := clearRatProf3 1 num0 den0 (topASub P)
  set U0B := clearRatProf3 1 num0 den0 (topBSub P)
  have hU0_deg : U0A = 0 ∧ U0B = 0 := by
    by_contra hnot
    have hU0_ne : U0A ≠ 0 ∨ U0B ≠ 0 := not_and_or.mp hnot
    obtain ⟨G0, hG0_ne, hG0_pt⟩ : ∃ G0 : MvPolynomial (InitialVertex 4) K, G0 ≠ 0 ∧
        ∀ a : InitialData 4 K, eval a G0 ≠ 0 → eval a M1A ≠ 0 → eval a A2 ≠ 0 →
          eval a m3A ≠ 0 → eval a A4 ≠ 0 →
          eval (prof0 a) (topASub P) ≠ 0 ∨ eval (prof0 a) (topBSub P) ≠ 0 := by
      rcases hU0_ne with hA | hB
      · refine ⟨U0A, hA, fun a ha h1 h2 h3 h4 ↦ Or.inl ?_⟩
        rw [eval_clearRatProf3 1 num0 den0 hAdeg a (hden0_ne a h1 h2 h3 h4)] at ha
        exact right_ne_zero_of_mul ha
      · refine ⟨U0B, hB, fun a ha h1 h2 h3 h4 ↦ Or.inr ?_⟩
        rw [eval_clearRatProf3 1 num0 den0 hBdeg a (hden0_ne a h1 h2 h3 h4)] at ha
        exact right_ne_zero_of_mul ha
    set W0 := wronskianSub P (w3Sub 0)
    have hW0_no0 : w3Sub 0 ∉ W0.vars := wronskianSub_notMem_vars hMA_P (w3Sub 0)
    have hW0_deg : ∀ v, W0.degreeOf v ≤ 2 := wronskianSub_degreeOf_le_two hMA_P (w3Sub 0)
    -- Helper: at any generic `a`, `low_ne` and ratios on `dπ a`
    have hgen_low (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (hQa : eval a Q2u ≠ 0)
        (h1a : eval a M1A ≠ 0) (h2a : eval a A2 ≠ 0) (hM3a : eval a M3A ≠ 0) (h4a : eval a A4 ≠ 0) :
        (∀ k : Fin 5, k ≠ 0 → eval (dπ a) (lowerA4 (polyFn P) k) ≠ 0) ∧
        eval a m3A ≠ 0 ∧
        (-eval (dπ a) (lowerB4 (polyFn P) 1) / eval (dπ a) (lowerA4 (polyFn P) 1) = -eval a M1B / eval a M1A) ∧
        (-eval (dπ a) (lowerB4 (polyFn P) 3) / eval (dπ a) (lowerA4 (polyFn P) 3) = -eval a m3B / eval a m3A) ∧
        eval (dπ a) (lowerA4 (polyFn P) 2) = eval a A2 ∧
        eval (dπ a) (lowerB4 (polyFn P) 2) = eval a B2 ∧
        eval (dπ a) (lowerA4 (polyFn P) 4) = eval a A4 ∧
        eval (dπ a) (lowerB4 (polyFn P) 4) = eval a B4 := by
      have hg3_m3 : eval a (rename (pi13Base ∘ lowerInitSub 3) g) ≠ 0 ∧ eval a m3A ≠ 0 := by
        have h1 : M3A = rename (pi13Base ∘ lowerInitSub 3) g * m3A := by
          dsimp only [M3A, m3A]; rw [hMA_eq_gm, map_mul]
        rw [h1, map_mul] at hM3a; exact mul_ne_zero_iff.mp hM3a
      have hA2d : eval (dπ a) (lowerA4 (polyFn P) 2) = eval a A2 := by
        rw [lowerA4_eq_rename_topASub hMA_P, eval_rename]; exact hL24_eval a 2 (Or.inl rfl) _
      have hB2d : eval (dπ a) (lowerB4 (polyFn P) 2) = eval a B2 := by
        rw [lowerB4_eq_rename_topBSub hMA_P, eval_rename]; exact hL24_eval a 2 (Or.inl rfl) _
      have hA4d : eval (dπ a) (lowerA4 (polyFn P) 4) = eval a A4 := by
        rw [lowerA4_eq_rename_topASub hMA_P, eval_rename]; exact hL24_eval a 4 (Or.inr rfl) _
      have hB4d : eval (dπ a) (lowerB4 (polyFn P) 4) = eval a B4 := by
        rw [lowerB4_eq_rename_topBSub hMA_P, eval_rename]; exact hL24_eval a 4 (Or.inr rfl) _
      have hlow_ne (k : Fin 5) (hk0 : k ≠ 0) : eval (dπ a) (lowerA4 (polyFn P) k) ≠ 0 := by
        fin_cases k
        · exact absurd rfl hk0
        · change eval (dπ a) (lowerA4 (polyFn P) 1) ≠ 0
          have h1 := (hL1_eval a hαa).1
          intro h0; rw [h0, mul_zero] at h1; exact mul_ne_zero hQa h1a h1.symm
        · change eval (dπ a) (lowerA4 (polyFn P) 2) ≠ 0; rw [hA2d]; exact h2a
        · change eval (dπ a) (lowerA4 (polyFn P) 3) ≠ 0
          have h1 := (hL3_eval a hαa).1
          intro h0; rw [h0, mul_zero] at h1; exact mul_ne_zero hQa hM3a h1.symm
        · change eval (dπ a) (lowerA4 (polyFn P) 4) ≠ 0; rw [hA4d]; exact h4a
      have hrat1 : -eval (dπ a) (lowerB4 (polyFn P) 1) / eval (dπ a) (lowerA4 (polyFn P) 1) =
          -eval a M1B / eval a M1A := by
        obtain ⟨hA1, hB1⟩ := hL1_eval a hαa
        rw [div_eq_div_iff (hlow_ne 1 (by decide)) h1a]
        have hmul : eval a αu * (-eval (dπ a) (lowerB4 (polyFn P) 1) * eval a M1A -
            -eval a M1B * eval (dπ a) (lowerA4 (polyFn P) 1)) = 0 := by
          linear_combination -eval a M1A * hB1 + eval a M1B * hA1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hαa)
      have hrat3 : -eval (dπ a) (lowerB4 (polyFn P) 3) / eval (dπ a) (lowerA4 (polyFn P) 3) =
          -eval a m3B / eval a m3A := by
        obtain ⟨hA3, hB3⟩ := hL3_eval a hαa
        have hMA3 : eval a M3A = eval a (rename (pi13Base ∘ lowerInitSub 3) g) * eval a m3A := by
          dsimp only [M3A, m3A]; rw [hMA_eq_gm, map_mul, map_mul]
        have hMB3 : eval a M3B = eval a (rename (pi13Base ∘ lowerInitSub 3) g) * eval a m3B := by
          dsimp only [M3B, m3B]; rw [hMB_eq_gm, map_mul, map_mul]
        rw [hMA3] at hA3; rw [hMB3] at hB3
        rw [div_eq_div_iff (hlow_ne 3 (by decide)) hg3_m3.2]
        have hmul : eval a αu * (-eval (dπ a) (lowerB4 (polyFn P) 3) * eval a m3A -
            -eval a m3B * eval (dπ a) (lowerA4 (polyFn P) 3)) = 0 := by
          linear_combination -eval a m3A * hB3 + eval a m3B * hA3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hαa)
      exact ⟨hlow_ne, hg3_m3.2, hrat1, hrat3, hA2d, hB2d, hA4d, hB4d⟩
    have hf0_match (a : InitialData 4 K)
        (hr1 : -eval (dπ a) (lowerB4 (polyFn P) 1) / eval (dπ a) (lowerA4 (polyFn P) 1) = -eval a M1B / eval a M1A)
        (hr3 : -eval (dπ a) (lowerB4 (polyFn P) 3) / eval (dπ a) (lowerA4 (polyFn P) 3) = -eval a m3B / eval a m3A)
        (hA2d : eval (dπ a) (lowerA4 (polyFn P) 2) = eval a A2)
        (hB2d : eval (dπ a) (lowerB4 (polyFn P) 2) = eval a B2)
        (hA4d : eval (dπ a) (lowerA4 (polyFn P) 4) = eval a A4)
        (hB4d : eval (dπ a) (lowerB4 (polyFn P) 4) = eval a B4) :
        (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then dπ a ⟨_, hw⟩
          else -eval (dπ a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth 0 true v.1))) /
                eval (dπ a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth 0 true v.1)))) = prof0 a := by
      funext v
      by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4
      · have h1 : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w234 :=
          (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
            (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w234) v hw
        have h2 : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w124 :=
          (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
            (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ w124) v hw
        rw [dif_pos hw, hprof0_lt a v hw, hdπ_at a _ h1 h2]
      · simp only [hw, ↓reduceDIte]
        have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 :=
          (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 →
            v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) v hw
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [(by decide : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1), hprof0_y0]; exact hr1
        · rw [(by decide : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2), hprof0_y1, hA2d, hB2d]
        · rw [(by decide : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 3), hprof0_y2]; exact hr3
        · rw [(by decide : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) = 4), hprof0_y3, hA4d, hB4d]
    rcases halive with hM13_al | hM23_al
    · -- **Comparison `i = 3` (`U₃`):** `w₀₁` or `w₀₃` alive in `(M13A, M13B)`!
      let num3 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
        if hw : Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4 then
          if (⟨Fin.insertNth 3 true v.1, hw⟩ : InitialVertex 4) = w234 then -βu
          else X (pi13Base ⟨Fin.insertNth 3 true v.1, hw⟩)
        else if v = w3Sub 0 then 0
        else if v = w3Sub 1 then -M1B
        else if v = w3Sub 2 then -B2
        else -B4
      let den3 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
        if hw : Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4 then
          if (⟨Fin.insertNth 3 true v.1, hw⟩ : InitialVertex 4) = w234 then αu else 1
        else if v = w3Sub 0 then 1
        else if v = w3Sub 1 then M1A
        else if v = w3Sub 2 then A2
        else A4
      let prof3 (a : InitialData 4 K) : NonTop4 → K := fun v ↦ eval a (num3 v) / eval a (den3 v)
      have hprof3_w23 (a : InitialData 4 K) : prof3 a (w2Sub 2 3 (by decide)) = -eval a βu / eval a αu := by
        have hw : Cube.weight (Fin.insertNth (3 : Fin 5) true (w2Sub 2 3 (by decide)).1) < 4 := by decide
        have heq : (⟨Fin.insertNth 3 true (w2Sub 2 3 (by decide)).1, hw⟩ : InitialVertex 4) = w234 :=
          Subtype.ext (show Fin.insertNth (3 : Fin 5) true (w2Sub 2 3 (by decide)).1 = w234.1 by decide)
        dsimp only [prof3, num3, den3]; simp only [hw, ↓reduceDIte, heq, ↓reduceIte, map_neg]
      have hprof3_lt (a : InitialData 4 K) (v : NonTop4)
          (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4)
          (hne : v ≠ w2Sub 2 3 (by decide)) :
          prof3 a v = a (pi13Base ⟨Fin.insertNth 3 true v.1, hw⟩) := by
        have hne' : (⟨Fin.insertNth 3 true v.1, hw⟩ : InitialVertex 4) ≠ w234 :=
          (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4),
            v ≠ w2Sub 2 3 (by decide) → (⟨Fin.insertNth 3 true v.1, hw⟩ : InitialVertex 4) ≠ w234) v hw hne
        dsimp only [prof3, num3, den3]; simp only [hw, ↓reduceDIte, hne', ↓reduceIte, eval_X, map_one, div_one]
      have hprof3_y1 (a : InitialData 4 K) : prof3 a (w3Sub 1) = -eval a M1B / eval a M1A := by
        have hn : ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true (w3Sub 1).1) < 4 := by decide
        dsimp only [prof3, num3, den3]
        simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 1 ≠ w3Sub 0), map_neg]
      have hprof3_y2 (a : InitialData 4 K) : prof3 a (w3Sub 2) = -eval a B2 / eval a A2 := by
        have hn : ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true (w3Sub 2).1) < 4 := by decide
        dsimp only [prof3, num3, den3]
        simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 2 ≠ w3Sub 0),
          (by decide : w3Sub 2 ≠ w3Sub 1), map_neg]
      have hprof3_y3 (a : InitialData 4 K) : prof3 a (w3Sub 3) = -eval a B4 / eval a A4 := by
        have hn : ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true (w3Sub 3).1) < 4 := by decide
        dsimp only [prof3, num3, den3]
        simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 3 ≠ w3Sub 0),
          (by decide : w3Sub 3 ≠ w3Sub 1), (by decide : w3Sub 3 ≠ w3Sub 2), map_neg]
      have hden3_ne (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h1 : eval a M1A ≠ 0)
          (h2 : eval a A2 ≠ 0) (h4 : eval a A4 ≠ 0) (v : NonTop4) : eval a (den3 v) ≠ 0 := by
        dsimp only [den3]; split_ifs <;> simp [hαa, h1, h2, h4]
      have hcl_W0 : clearRatProf3 2 num3 den3 W0 = 0 := by
        set Gopen := G0 * αu * Q2u * M1A * A2 * M3A * A4
        have hGopen_ne : Gopen ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            hG0_ne hαu_ne) hQ2u_ne) hM1A_ne) hA2_ne) hM3A_ne) hA4_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
        dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
        have hG0a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).1
        have hαa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).2
        have hQa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
        have h1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp ha).1).1).1).2
        have h2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
        have hM3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
        have h4a := (mul_ne_zero_iff.mp ha).2
        obtain ⟨hlow_ne, hm3a, hr1, hr3, hA2d, hB2d, hA4d, hB4d⟩ :=
          hgen_low a hαa hQa h1a h2a hM3a h4a
        have hcr (c₀ : K) :
            eval (prof0 a) (topASub P) * eval (update (prof3 a) (w3Sub 0) c₀) (topBSub P) =
              eval (prof0 a) (topBSub P) * eval (update (prof3 a) (w3Sub 0) c₀) (topASub P) := by
          have hL0 := hL0_deg a hαa
          have hc := indet_elim_pointwise h (by decide : (0 : Fin 5) ≠ 3) c₀ (dπ a)
            (by rw [hL0.1, hL0.2, mul_zero, add_zero])
          rw [crossSubst4, map_sub, map_mul, map_mul,
            eval_upperB4Subst_of_lowerA4_ne_zero hMA_P (dπ a) (by decide : (0 : Fin 5) ≠ 3) c₀
              (fun j hj0 _ ↦ hlow_ne j hj0),
            eval_upperA4Subst_of_lowerA4_ne_zero hMA_P (dπ a) (by decide : (0 : Fin 5) ≠ 3) c₀
              (fun j hj0 _ ↦ hlow_ne j hj0),
            eval_upperA4_of_lowerA4_ne_zero hMA_P (dπ a) 0 hlow_ne,
            eval_upperB4_of_lowerA4_ne_zero hMA_P (dπ a) 0 hlow_ne] at hc
          have hf3 : (fun v : NonTop4 ↦
              if hw : Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4 then dπ a ⟨_, hw⟩
              else if missCoord (Fin.insertNth 3 true v.1) = 0 then c₀
              else -eval (dπ a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth 3 true v.1))) /
                    eval (dπ a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth 3 true v.1)))) =
              update (prof3 a) (w3Sub 0) c₀ := by
            funext v
            by_cases hw : Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4
            · simp only [hw, ↓reduceDIte]
              have hv0 : v ≠ w3Sub 0 :=
                (by decide : ∀ v : NonTop4, Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4 →
                  v ≠ w3Sub 0) v hw
              rw [update_of_ne hv0]
              by_cases h23 : v = w2Sub 2 3 (by decide)
              · subst h23
                have heq : (⟨Fin.insertNth (3 : Fin 5) true (w2Sub 2 3 (by decide)).1, hw⟩ : InitialVertex 4) = w234 :=
                  Subtype.ext (show Fin.insertNth (3 : Fin 5) true (w2Sub 2 3 (by decide)).1 = w234.1 by decide)
                rw [hprof3_w23, heq]
                simp [dπ, (by decide : w234 ≠ w124)]
              · have h1 : (⟨Fin.insertNth 3 true v.1, hw⟩ : InitialVertex 4) ≠ w234 :=
                  (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4),
                    v ≠ w2Sub 2 3 (by decide) → (⟨Fin.insertNth 3 true v.1, hw⟩ : InitialVertex 4) ≠ w234) v hw h23
                have h2 : (⟨Fin.insertNth 3 true v.1, hw⟩ : InitialVertex 4) ≠ w124 :=
                  (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4),
                    (⟨Fin.insertNth 3 true v.1, hw⟩ : InitialVertex 4) ≠ w124) v hw
                rw [hprof3_lt a v hw h23, hdπ_at a _ h1 h2]
            · simp only [hw, ↓reduceDIte]
              have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 :=
                (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true v.1) < 4 →
                  v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) v hw
              rcases hcases with rfl | rfl | rfl | rfl
              · rw [(by decide : missCoord (Fin.insertNth (3 : Fin 5) true (w3Sub 0).1) = 0)]
                simp [update_self]
              · simp only [(by decide : missCoord (Fin.insertNth (3 : Fin 5) true (w3Sub 1).1) = 1),
                  show ¬ ((1 : Fin 5) = 0) by decide, ↓reduceIte,
                  update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), hprof3_y1]; exact hr1
              · simp only [(by decide : missCoord (Fin.insertNth (3 : Fin 5) true (w3Sub 2).1) = 2),
                  show ¬ ((2 : Fin 5) = 0) by decide, ↓reduceIte,
                  update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), hprof3_y2, hA2d, hB2d]
              · simp only [(by decide : missCoord (Fin.insertNth (3 : Fin 5) true (w3Sub 3).1) = 4),
                  show ¬ ((4 : Fin 5) = 0) by decide, ↓reduceIte,
                  update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0), hprof3_y3, hA4d, hB4d]
          rw [hf0_match a hr1 hr3 hA2d hB2d hA4d hB4d, hf3] at hc
          have hpr0 : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval (dπ a) (lowerA4 (polyFn P) k)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_ne k (Finset.mem_erase.mp hk).1
          have hpr3 : (∏ k ∈ (Finset.univ.erase (3 : Fin 5)).erase 0, eval (dπ a) (lowerA4 (polyFn P) k)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_ne k (Finset.mem_erase.mp hk).1
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hc)).resolve_left (mul_ne_zero hpr0 hpr3))
        have hW0_eq : eval (prof3 a) W0 = 0 := by
          have hc0 := hcr 0; have hc1 := hcr 1
          dsimp only [W0]; rw [eval_wronskianSub_two_point hMA_P (w3Sub 0) (prof3 a)]
          rcases hG0_pt a hG0a h1a h2a hm3a h4a with hA0 | hB0
          · refine (mul_eq_zero.mp (?_ : eval (prof0 a) (topASub P) * _ = 0)).resolve_left hA0
            linear_combination eval (update (prof3 a) (w3Sub 0) 1) (topASub P) * hc0 -
              eval (update (prof3 a) (w3Sub 0) 0) (topASub P) * hc1
          · refine (mul_eq_zero.mp (?_ : eval (prof0 a) (topBSub P) * _ = 0)).resolve_left hB0
            linear_combination eval (update (prof3 a) (w3Sub 0) 1) (topBSub P) * hc0 -
              eval (update (prof3 a) (w3Sub 0) 0) (topBSub P) * hc1
        rw [eval_clearRatProf3 2 num3 den3 hW0_deg a (hden3_ne a hαa h1a h2a h4a), hW0_eq, mul_zero]
      -- Sweep `y₃` (`edgeY5 3 4 = w012`, `y₃` of `L₄`), `y₂` (`edgeY5 2 3 = w014`, `y₂` of `L₂`),
      -- `y₁` (`s ∈ {w₀₁, w₀₃}` of `L₁`: `w02` or `w04`), `w₂₃` (`u = w1Init 2`)!
      have hW0_at (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h1 : eval a M1A ≠ 0)
          (h2 : eval a A2 ≠ 0) (h4 : eval a A4 ≠ 0) : eval (prof3 a) W0 = 0 := by
        have hev := congrArg (MvPolynomial.eval a) hcl_W0
        rw [map_zero, eval_clearRatProf3 2 num3 den3 hW0_deg a (hden3_ne a hαa h1 h2 h4)] at hev
        exact (mul_eq_zero.mp hev).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 2 (hden3_ne a hαa h1 h2 h4 v))
      have hsw4 (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h1 : eval a M1A ≠ 0)
          (h2 : eval a A2 ≠ 0) (h4 : eval a A4 ≠ 0)
          (hW4 : eval a (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 3))) ≠ 0)
          (z₃ : K) : eval (update (prof3 a) (w3Sub 3) z₃) W0 = 0 := by
        set e4 : InitialVertex 4 := edgeY5 3 4 (by decide)
        set T : Set K := {t : K | eval (update a e4 t) A4 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line A4 a e4 h4).infinite_compl
        have huniq4 : ∀ u : NonTop4, (pi13Base ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 3 := by
          dsimp only [e4]; decide
        have he4_eq : (pi13Base ∘ lowerInitSub 4) (w3Sub 3) = e4 := (huniq4 _).mpr rfl
        have hA4_d : A4.degreeOf e4 ≤ 1 := by
          rw [← he4_eq]
          exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 3)
            (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
        have hB4_d : B4.degreeOf e4 ≤ 1 := by
          rw [← he4_eq]
          exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 3)
            (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
        have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
            rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 3)) := by
          have hu : ∀ u, (pi13Base ∘ lowerInitSub 4) u = (pi13Base ∘ lowerInitSub 4) (w3Sub 3) ↔
              u = w3Sub 3 := fun u ↦ by rw [he4_eq]; exact huniq4 u
          rw [← he4_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
            map_sub, map_mul, map_mul]
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a e4 t) B4 / eval (update a e4 t) A4) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA4_d hB4_d a (hW4_eq.symm ▸ hW4) ht₁ ht₂ heq
        have hnot_12 (k : Fin 5) (hk : k = 1 ∨ k = 2) (F : MvPolynomial NonTop4 K) :
            e4 ∉ (rename (pi13Base ∘ lowerInitSub k) F).vars := by
          intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
          exact (by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 → ∀ v : NonTop4,
            pi13Base (lowerInitSub k v) ≠ edgeY5 3 4 (by decide)) k hk v hv
        have hQ0 : uniSlice (w3Sub 3) (prof3 a) W0 = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 3) _ _).eval _ = 0; rw [uniSlice_eval]
          have hW := hW0_at (update a e4 t)
            (by rwa [eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide))])
            (by rwa [eval_update_of_notMem_vars (hnot_12 1 (Or.inl rfl) M13A)])
            (by rwa [eval_update_of_notMem_vars (hnot_12 2 (Or.inr rfl) _)]) ht
          rw [← hW]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
          by_cases hu3 : u = w3Sub 3
          · subst hu3; rw [update_self, hprof3_y3]
          · rw [update_of_ne hu3]
            by_cases hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4
            · by_cases h23 : u = w2Sub 2 3 (by decide)
              · subst h23
                rw [hprof3_w23, hprof3_w23,
                  eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide)),
                  eval_update_of_notMem_vars (fun h' ↦ absurd (hβu_sub h') (by decide))]
              · have hne : pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ e4 :=
                  (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4),
                    pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ edgeY5 3 4 (by decide)) u hw
                rw [hprof3_lt _ _ hw h23, hprof3_lt _ _ hw h23, update_of_ne hne]
            · have hcases : u = w3Sub 1 ∨ u = w3Sub 2 :=
                (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4 →
                  u ≠ w3Sub 0 → u ≠ w3Sub 3 → u = w3Sub 1 ∨ u = w3Sub 2) u hw hu0 hu3
              rcases hcases with rfl | rfl
              · rw [hprof3_y1, hprof3_y1, eval_update_of_notMem_vars (hnot_12 1 (Or.inl rfl) _),
                  eval_update_of_notMem_vars (hnot_12 1 (Or.inl rfl) _)]
              · rw [hprof3_y2, hprof3_y2, eval_update_of_notMem_vars (hnot_12 2 (Or.inr rfl) _),
                  eval_update_of_notMem_vars (hnot_12 2 (Or.inr rfl) _)]
        have := congrArg (Polynomial.eval z₃) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval] at this
      have hsw24 (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h1 : eval a M1A ≠ 0)
          (h2 : eval a A2 ≠ 0) (h4 : eval a A4 ≠ 0)
          (hW2 : eval a (rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 2))) ≠ 0)
          (hW4 : eval a (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 3))) ≠ 0)
          (z₂ z₃ : K) : eval (update (update (prof3 a) (w3Sub 2) z₂) (w3Sub 3) z₃) W0 = 0 := by
        set e2 : InitialVertex 4 := edgeY5 2 3 (by decide)
        set T : Set K := {t : K | eval (update a e2 t) A2 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line A2 a e2 h2).infinite_compl
        have huniq2 : ∀ u : NonTop4, (pi13Base ∘ lowerInitSub 2) u = e2 ↔ u = w3Sub 2 := by
          dsimp only [e2]; decide
        have he2_eq : (pi13Base ∘ lowerInitSub 2) (w3Sub 2) = e2 := (huniq2 _).mpr rfl
        have hA2_d : A2.degreeOf e2 ≤ 1 := by
          rw [← he2_eq]
          exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 2)
            (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hAdeg _)
        have hB2_d : B2.degreeOf e2 ≤ 1 := by
          rw [← he2_eq]
          exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 2)
            (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hBdeg _)
        have hW2_eq : pderiv e2 A2 * B2 - A2 * pderiv e2 B2 =
            rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 2)) := by
          have hu : ∀ u, (pi13Base ∘ lowerInitSub 2) u = (pi13Base ∘ lowerInitSub 2) (w3Sub 2) ↔
              u = w3Sub 2 := fun u ↦ by rw [he2_eq]; exact huniq2 u
          rw [← he2_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
            map_sub, map_mul, map_mul]
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a e2 t) B2 / eval (update a e2 t) A2) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA2_d hB2_d a (hW2_eq.symm ▸ hW2) ht₁ ht₂ heq
        have hnot_14 (k : Fin 5) (hk : k = 1 ∨ k = 4) (F : MvPolynomial NonTop4 K) :
            e2 ∉ (rename (pi13Base ∘ lowerInitSub k) F).vars := by
          intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
          exact (by decide : ∀ k : Fin 5, k = 1 ∨ k = 4 → ∀ v : NonTop4,
            pi13Base (lowerInitSub k v) ≠ edgeY5 2 3 (by decide)) k hk v hv
        have hQ0 : uniSlice (w3Sub 2) (update (prof3 a) (w3Sub 3) z₃) W0 = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 2) _ _).eval _ = 0; rw [uniSlice_eval]
          have hW := hsw4 (update a e2 t)
            (by rwa [eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide))])
            (by rwa [eval_update_of_notMem_vars (hnot_14 1 (Or.inl rfl) M13A)]) ht
            (by rwa [eval_update_of_notMem_vars (hnot_14 4 (Or.inr rfl) _)])
            (by rwa [eval_update_of_notMem_vars (hnot_14 4 (Or.inr rfl) _)]) z₃
          rw [← hW]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
          by_cases hu3 : u = w3Sub 3
          · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), update_self, update_self]
          · by_cases hu2 : u = w3Sub 2
            · subst hu2; rw [update_self, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), hprof3_y2]
            · simp only [update_of_ne hu2, update_of_ne hu3]
              by_cases hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4
              · by_cases h23 : u = w2Sub 2 3 (by decide)
                · subst h23
                  rw [hprof3_w23, hprof3_w23,
                    eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide)),
                    eval_update_of_notMem_vars (fun h' ↦ absurd (hβu_sub h') (by decide))]
                · have hne : pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ e2 :=
                    (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4),
                      pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ edgeY5 2 3 (by decide)) u hw
                  rw [hprof3_lt _ _ hw h23, hprof3_lt _ _ hw h23, update_of_ne hne]
              · have hu1 : u = w3Sub 1 :=
                  (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4 →
                    u ≠ w3Sub 0 → u ≠ w3Sub 2 → u ≠ w3Sub 3 → u = w3Sub 1) u hw hu0 hu2 hu3
                subst hu1
                rw [hprof3_y1, hprof3_y1, eval_update_of_notMem_vars (hnot_14 1 (Or.inl rfl) _),
                  eval_update_of_notMem_vars (hnot_14 1 (Or.inl rfl) _)]
        have := congrArg (Polynomial.eval z₂) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
      -- Sweep `y₁ = Z₁` via `s ∈ {w₀₁, w₀₃}` (`es = w02` or `w04`, outside `U₃` and `≠ w1Init 2`)!
      obtain ⟨s, hs_mem, hWs_ne⟩ : ∃ s : NonTop4, (s = w2Sub 0 1 (by decide) ∨ s = w2Sub 0 3 (by decide)) ∧
          pderiv s M13A * M13B - M13A * pderiv s M13B ≠ 0 := by
        rcases hM13_al with h1 | h3
        · exact ⟨w2Sub 0 1 (by decide), Or.inl rfl, h1⟩
        · exact ⟨w2Sub 0 3 (by decide), Or.inr rfl, h3⟩
      set es : InitialVertex 4 := pi13Base (lowerInitSub 1 s)
      have hes_eq : lowerInitSub 1 s = es := by rcases hs_mem with rfl | rfl <;> decide
      have hs_ne1 : s ≠ w1Sub 1 := by rcases hs_mem with rfl | rfl <;> decide
      have hM1A_ds : M1A.degreeOf es ≤ 1 := by
        dsimp only [M1A]; rw [hM1_eq M13A hM13_no3.1, ← hes_eq]
        exact (degreeOf_rename_le_of_unique_preimage (lowerInitSub 1) M13A s
          (fun x hx ↦ lowerInitSub_injective 1 hx)).trans (hM13_deg s hs_ne1).1
      have hM1B_ds : M1B.degreeOf es ≤ 1 := by
        dsimp only [M1B]; rw [hM1_eq M13B hM13_no3.2, ← hes_eq]
        exact (degreeOf_rename_le_of_unique_preimage (lowerInitSub 1) M13B s
          (fun x hx ↦ lowerInitSub_injective 1 hx)).trans (hM13_deg s hs_ne1).2
      have hW1s_ne : pderiv es M1A * M1B - M1A * pderiv es M1B ≠ 0 := by
        dsimp only [M1A, M1B]; rw [hM1_eq M13A hM13_no3.1, hM1_eq M13B hM13_no3.2, ← hes_eq]
        have hu : ∀ x : NonTop4, lowerInitSub 1 x = lowerInitSub 1 s ↔ x = s :=
          fun x ↦ ⟨fun hx ↦ lowerInitSub_injective 1 hx, fun hx ↦ hx ▸ rfl⟩
        rw [pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, ← map_mul, ← map_mul, ← map_sub]
        exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 1))).mpr hWs_ne
      have hsw124 (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h1 : eval a M1A ≠ 0)
          (h2 : eval a A2 ≠ 0) (h4 : eval a A4 ≠ 0)
          (hW1 : eval a (pderiv es M1A * M1B - M1A * pderiv es M1B) ≠ 0)
          (hW2 : eval a (rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 2))) ≠ 0)
          (hW4 : eval a (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 3))) ≠ 0)
          (z₁ z₂ z₃ : K) :
          eval (update (update (update (prof3 a) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) z₃) W0 = 0 := by
        set Gs := M1A * A2 * A4 *
          rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 2)) *
          rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 3))
        have hGsa : eval a Gs ≠ 0 := by
          dsimp only [Gs]; rw [map_mul, map_mul, map_mul, map_mul]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h4) hW2) hW4
        set T : Set K := {t : K | eval (update a es t) Gs = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line Gs a es hGsa).infinite_compl
        have ht_all (t : K) (ht : t ∈ T) :
            eval (update a es t) M1A ≠ 0 ∧ eval (update a es t) A2 ≠ 0 ∧ eval (update a es t) A4 ≠ 0 ∧
            eval (update a es t) (rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 2))) ≠ 0 ∧
            eval (update a es t) (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 3))) ≠ 0 := by
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Gs] at ht
          rw [map_mul, map_mul, map_mul, map_mul] at ht
          exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a es t) M1B / eval (update a es t) M1A) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hM1A_ds hM1B_ds a hW1
            (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
        have hes_ne_u : es ≠ w1Init 2 := by rcases hs_mem with rfl | rfl <;> decide
        have hQ0 : uniSlice (w3Sub 1) (update (update (prof3 a) (w3Sub 2) z₂) (w3Sub 3) z₃) W0 = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 1) _ _).eval _ = 0; rw [uniSlice_eval]
          have hta := ht_all t ht
          have hαt : eval (update a es t) αu ≠ 0 := by
            rwa [eval_update_of_notMem_vars (fun h' ↦ hes_ne_u (Finset.mem_singleton.mp (hαu_sub h')))]
          have hW := hsw24 (update a es t) hαt hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1 hta.2.2.2.2 z₂ z₃
          rw [← hW]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
          by_cases hu3 : u = w3Sub 3
          · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1)]
          · by_cases hu2 : u = w3Sub 2
            · subst hu2; simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
                update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3)]
            · by_cases hu1 : u = w3Sub 1
              · subst hu1; simp [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
                  update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), hprof3_y1]
              · simp only [update_of_ne hu1, update_of_ne hu2, update_of_ne hu3]
                have hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4 :=
                  (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
                    Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
                by_cases h23 : u = w2Sub 2 3 (by decide)
                · subst h23
                  rw [hprof3_w23, hprof3_w23,
                    eval_update_of_notMem_vars (fun h' ↦ hes_ne_u (Finset.mem_singleton.mp (hαu_sub h'))),
                    eval_update_of_notMem_vars (fun h' ↦ hes_ne_u (Finset.mem_singleton.mp (hβu_sub h')))]
                · have hne : pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ es := by
                    rcases hs_mem with rfl | rfl
                    · exact (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4),
                        pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ pi13Base (lowerInitSub 1 (w2Sub 0 1 (by decide)))) u hw
                    · exact (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4),
                        pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ pi13Base (lowerInitSub 1 (w2Sub 0 3 (by decide)))) u hw
                  rw [hprof3_lt _ _ hw h23, hprof3_lt _ _ hw h23, update_of_ne hne]
        have := congrArg (Polynomial.eval z₁) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval,
          update_comm (by decide : w3Sub 3 ≠ w3Sub 1), update_comm (by decide : w3Sub 2 ≠ w3Sub 1)] at this
      -- Final sweep `w₂₃ = -βu/αu` using `u = w1Init 2` → `rename inclPi13U3 W0 = 0`!
      have hren3 : rename inclPi13U3 W0 = 0 := by
        set G7 := αu * M1A * A2 * A4 * (pderiv es M1A * M1B - M1A * pderiv es M1B) *
          rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 2)) *
          rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 3))
        have hG7_ne : G7 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            hαu_ne hM1A_ne) hA2_ne) hA4_ne) hW1s_ne)
            (hW_free 2 (Or.inl rfl) (w3Sub 2))) (hW_free 4 (Or.inr rfl) (w3Sub 3))
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hG7_ne hW_μu) fun a ha ↦ ?_
        rw [map_mul] at ha
        have hG7a := (mul_ne_zero_iff.mp ha).1; have hWμa := (mul_ne_zero_iff.mp ha).2
        set T : Set K := {t : K | eval (update a (w1Init 2) t) G7 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line G7 a (w1Init 2) hG7a).infinite_compl
        have ht_all (t : K) (ht : t ∈ T) :
            eval (update a (w1Init 2) t) αu ≠ 0 ∧ eval (update a (w1Init 2) t) M1A ≠ 0 ∧
            eval (update a (w1Init 2) t) A2 ≠ 0 ∧ eval (update a (w1Init 2) t) A4 ≠ 0 ∧
            eval (update a (w1Init 2) t) (pderiv es M1A * M1B - M1A * pderiv es M1B) ≠ 0 ∧
            eval (update a (w1Init 2) t) (rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 2))) ≠ 0 ∧
            eval (update a (w1Init 2) t) (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 3))) ≠ 0 := by
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G7] at ht
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ht
          exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).1).1,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp ht).1).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a (w1Init 2) t) βu / eval (update a (w1Init 2) t) αu) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hαu_d hβu_d a hWμa (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
        have hQ0 : uniSlice (w2Sub 2 3 (by decide)) (a ∘ inclPi13U3) W0 = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w2Sub 2 3 (by decide)) _ _).eval _ = 0
          rw [uniSlice_eval]
          have hta := ht_all t ht
          have hW := hsw124 (update a (w1Init 2) t) hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1
            hta.2.2.2.2.1 hta.2.2.2.2.2.1 hta.2.2.2.2.2.2
            (a (inclPi13U3 (w3Sub 1))) (a (inclPi13U3 (w3Sub 2))) (a (inclPi13U3 (w3Sub 3)))
          rw [← hW]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
          by_cases h23 : u = w2Sub 2 3 (by decide)
          · subst h23
            rw [update_self, update_of_ne (by decide), update_of_ne (by decide),
              update_of_ne (by decide), hprof3_w23]
          · rw [update_of_ne h23]
            by_cases hu3 : u = w3Sub 3
            · subst hu3; rw [update_self]; rfl
            · by_cases hu2 : u = w3Sub 2
              · subst hu2; rw [update_of_ne (by decide), update_self]; rfl
              · by_cases hu1 : u = w3Sub 1
                · subst hu1; rw [update_of_ne (by decide), update_of_ne (by decide), update_self]; rfl
                · simp only [update_of_ne hu1, update_of_ne hu2, update_of_ne hu3]
                  have hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4 :=
                    (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
                      Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
                  have hne : pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ w1Init 2 :=
                    (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4),
                      pi13Base ⟨Fin.insertNth 3 true u.1, hw⟩ ≠ w1Init 2) u hw
                  rw [hprof3_lt _ _ hw h23, update_of_ne hne, comp_apply]
                  dsimp only [inclPi13U3]; rw [dif_pos hw]
        have := congrArg (Polynomial.eval (a (inclPi13U3 (w2Sub 2 3 (by decide))))) hQ0
        rw [Polynomial.eval_zero, uniSlice_eval,
          show a (inclPi13U3 (w2Sub 2 3 (by decide))) = (a ∘ inclPi13U3) (w2Sub 2 3 (by decide)) from rfl,
          update_eq_self, ← eval_rename] at this
        exact this
      exact wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P (w3Sub 0)
        (rename_injective _ inclPi13U3_injective (by rwa [map_zero]))
    · -- **Comparison `i = 1` (`U₁`):** `w₀₂` or `w₀₃` alive in `(MA, MB)` (hence in `(mA, mB)`)!
      have hm_alive : pderiv (w2Sub 0 2 (by decide)) mA * mB - mA * pderiv (w2Sub 0 2 (by decide)) mB ≠ 0 ∨
          pderiv (w2Sub 0 3 (by decide)) mA * mB - mA * pderiv (w2Sub 0 3 (by decide)) mB ≠ 0 := by
        have hW (v : NonTop4) :
            pderiv v MA * MB - MA * pderiv v MB = g ^ 2 * (pderiv v mA * mB - mA * pderiv v mB) := by
          rw [hMA_eq_gm, hMB_eq_gm, Derivation.leibniz, Derivation.leibniz]; simp only [smul_eq_mul]; ring
        rcases hM23_al with h2 | h3
        · left; rw [hW] at h2; exact right_ne_zero_of_mul h2
        · right; rw [hW] at h3; exact right_ne_zero_of_mul h3
      let num1 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
        if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then
          if (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) = w124 then -βu
          else X (pi13Base ⟨Fin.insertNth 1 true v.1, hw⟩)
        else if v = w3Sub 0 then 0
        else if v = w3Sub 1 then -B2
        else if v = w3Sub 2 then -m3B
        else -B4
      let den1 (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
        if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then
          if (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) = w124 then αu else 1
        else if v = w3Sub 0 then 1
        else if v = w3Sub 1 then A2
        else if v = w3Sub 2 then m3A
        else A4
      let prof1 (a : InitialData 4 K) : NonTop4 → K := fun v ↦ eval a (num1 v) / eval a (den1 v)
      have hprof1_w13 (a : InitialData 4 K) : prof1 a (w2Sub 1 3 (by decide)) = -eval a βu / eval a αu := by
        have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2Sub 1 3 (by decide)).1) < 4 := by decide
        have heq : (⟨Fin.insertNth 1 true (w2Sub 1 3 (by decide)).1, hw⟩ : InitialVertex 4) = w124 :=
          Subtype.ext (show Fin.insertNth (1 : Fin 5) true (w2Sub 1 3 (by decide)).1 = w124.1 by decide)
        dsimp only [prof1, num1, den1]; simp only [hw, ↓reduceDIte, heq, ↓reduceIte, map_neg]
      have hprof1_lt (a : InitialData 4 K) (v : NonTop4)
          (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4)
          (hne : v ≠ w2Sub 1 3 (by decide)) :
          prof1 a v = a (pi13Base ⟨Fin.insertNth 1 true v.1, hw⟩) := by
        have hne' : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w124 :=
          (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
            v ≠ w2Sub 1 3 (by decide) → (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w124) v hw hne
        dsimp only [prof1, num1, den1]; simp only [hw, ↓reduceDIte, hne', ↓reduceIte, eval_X, map_one, div_one]
      have hprof1_y1 (a : InitialData 4 K) : prof1 a (w3Sub 1) = -eval a B2 / eval a A2 := by
        have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) < 4 := by decide
        dsimp only [prof1, num1, den1]
        simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 1 ≠ w3Sub 0), map_neg]
      have hprof1_y2 (a : InitialData 4 K) : prof1 a (w3Sub 2) = -eval a m3B / eval a m3A := by
        have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) < 4 := by decide
        dsimp only [prof1, num1, den1]
        simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 2 ≠ w3Sub 0),
          (by decide : w3Sub 2 ≠ w3Sub 1), map_neg]
      have hprof1_y3 (a : InitialData 4 K) : prof1 a (w3Sub 3) = -eval a B4 / eval a A4 := by
        have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4 := by decide
        dsimp only [prof1, num1, den1]
        simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 3 ≠ w3Sub 0),
          (by decide : w3Sub 3 ≠ w3Sub 1), (by decide : w3Sub 3 ≠ w3Sub 2), map_neg]
      have hden1_ne (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a A2 ≠ 0)
          (h3 : eval a m3A ≠ 0) (h4 : eval a A4 ≠ 0) (v : NonTop4) : eval a (den1 v) ≠ 0 := by
        dsimp only [den1]; split_ifs <;> simp [hαa, h2, h3, h4]
      have hcl_W0 : clearRatProf3 2 num1 den1 W0 = 0 := by
        set Gopen := G0 * αu * Q2u * M1A * A2 * M3A * A4
        have hGopen_ne : Gopen ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            hG0_ne hαu_ne) hQ2u_ne) hM1A_ne) hA2_ne) hM3A_ne) hA4_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
        dsimp only [Gopen] at ha; rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
        have hG0a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).1
        have hαa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).2
        have hQa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
        have h1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp ha).1).1).1).2
        have h2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
        have hM3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
        have h4a := (mul_ne_zero_iff.mp ha).2
        obtain ⟨hlow_ne, hm3a, hr1, hr3, hA2d, hB2d, hA4d, hB4d⟩ :=
          hgen_low a hαa hQa h1a h2a hM3a h4a
        have hcr (c₀ : K) :
            eval (prof0 a) (topASub P) * eval (update (prof1 a) (w3Sub 0) c₀) (topBSub P) =
              eval (prof0 a) (topBSub P) * eval (update (prof1 a) (w3Sub 0) c₀) (topASub P) := by
          have hL0 := hL0_deg a hαa
          have hc := indet_elim_pointwise h (by decide : (0 : Fin 5) ≠ 1) c₀ (dπ a)
            (by rw [hL0.1, hL0.2, mul_zero, add_zero])
          rw [crossSubst4, map_sub, map_mul, map_mul,
            eval_upperB4Subst_of_lowerA4_ne_zero hMA_P (dπ a) (by decide : (0 : Fin 5) ≠ 1) c₀
              (fun j hj0 _ ↦ hlow_ne j hj0),
            eval_upperA4Subst_of_lowerA4_ne_zero hMA_P (dπ a) (by decide : (0 : Fin 5) ≠ 1) c₀
              (fun j hj0 _ ↦ hlow_ne j hj0),
            eval_upperA4_of_lowerA4_ne_zero hMA_P (dπ a) 0 hlow_ne,
            eval_upperB4_of_lowerA4_ne_zero hMA_P (dπ a) 0 hlow_ne] at hc
          have hf1 : (fun v : NonTop4 ↦
              if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then dπ a ⟨_, hw⟩
              else if missCoord (Fin.insertNth 1 true v.1) = 0 then c₀
              else -eval (dπ a) (lowerB4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1))) /
                    eval (dπ a) (lowerA4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1)))) =
              update (prof1 a) (w3Sub 0) c₀ := by
            funext v
            by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4
            · simp only [hw, ↓reduceDIte]
              have hv0 : v ≠ w3Sub 0 :=
                (by decide : ∀ v : NonTop4, Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
                  v ≠ w3Sub 0) v hw
              rw [update_of_ne hv0]
              by_cases h13 : v = w2Sub 1 3 (by decide)
              · subst h13
                have heq : (⟨Fin.insertNth (1 : Fin 5) true (w2Sub 1 3 (by decide)).1, hw⟩ : InitialVertex 4) = w124 :=
                  Subtype.ext (show Fin.insertNth (1 : Fin 5) true (w2Sub 1 3 (by decide)).1 = w124.1 by decide)
                rw [hprof1_w13, heq]
                simp [dπ]
              · have h1 : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w234 :=
                  (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                    (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w234) v hw
                have h2 : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w124 :=
                  (by decide : ∀ (v : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4),
                    v ≠ w2Sub 1 3 (by decide) → (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ w124) v hw h13
                rw [hprof1_lt a v hw h13, hdπ_at a _ h1 h2]
            · simp only [hw, ↓reduceDIte]
              have hcases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 :=
                (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
                  v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3) v hw
              rcases hcases with rfl | rfl | rfl | rfl
              · rw [(by decide : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0)]
                simp [update_self]
              · simp only [(by decide : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2),
                  show ¬ ((2 : Fin 5) = 0) by decide, ↓reduceIte,
                  update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), hprof1_y1, hA2d, hB2d]
              · simp only [(by decide : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3),
                  show ¬ ((3 : Fin 5) = 0) by decide, ↓reduceIte,
                  update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), hprof1_y2]; exact hr3
              · simp only [(by decide : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4),
                  show ¬ ((4 : Fin 5) = 0) by decide, ↓reduceIte,
                  update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0), hprof1_y3, hA4d, hB4d]
          rw [hf0_match a hr1 hr3 hA2d hB2d hA4d hB4d, hf1] at hc
          have hpr0 : (∏ k ∈ Finset.univ.erase (0 : Fin 5), eval (dπ a) (lowerA4 (polyFn P) k)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_ne k (Finset.mem_erase.mp hk).1
          have hpr1 : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0, eval (dπ a) (lowerA4 (polyFn P) k)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_ne k (Finset.mem_erase.mp hk).1
          exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hc)).resolve_left (mul_ne_zero hpr0 hpr1))
        have hW0_eq : eval (prof1 a) W0 = 0 := by
          have hc0 := hcr 0; have hc1 := hcr 1
          dsimp only [W0]; rw [eval_wronskianSub_two_point hMA_P (w3Sub 0) (prof1 a)]
          rcases hG0_pt a hG0a h1a h2a hm3a h4a with hA0 | hB0
          · refine (mul_eq_zero.mp (?_ : eval (prof0 a) (topASub P) * _ = 0)).resolve_left hA0
            linear_combination eval (update (prof1 a) (w3Sub 0) 1) (topASub P) * hc0 -
              eval (update (prof1 a) (w3Sub 0) 0) (topASub P) * hc1
          · refine (mul_eq_zero.mp (?_ : eval (prof0 a) (topBSub P) * _ = 0)).resolve_left hB0
            linear_combination eval (update (prof1 a) (w3Sub 0) 1) (topBSub P) * hc0 -
              eval (update (prof1 a) (w3Sub 0) 0) (topBSub P) * hc1
        rw [eval_clearRatProf3 2 num1 den1 hW0_deg a (hden1_ne a hαa h2a hm3a h4a), hW0_eq, mul_zero]
      -- Sweep `y₃` (`edgeY5 1 4 = w023`, `y₁` of `L₄`), `y₁` (`edgeY5 1 2 = w034`, `y₁` of `L₂`),
      -- `y₂` (`s ∈ {w₀₂, w₀₃}` of `L₃`: `w02` or `w04`), `w₁₃` (`u = w1Init 2`)!
      have hW0_at (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a A2 ≠ 0)
          (h3 : eval a m3A ≠ 0) (h4 : eval a A4 ≠ 0) : eval (prof1 a) W0 = 0 := by
        have hev := congrArg (MvPolynomial.eval a) hcl_W0
        rw [map_zero, eval_clearRatProf3 2 num1 den1 hW0_deg a (hden1_ne a hαa h2 h3 h4)] at hev
        exact (mul_eq_zero.mp hev).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 2 (hden1_ne a hαa h2 h3 h4 v))
      have hsw4 (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a A2 ≠ 0)
          (h3 : eval a m3A ≠ 0) (h4 : eval a A4 ≠ 0)
          (hW4 : eval a (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0)
          (z₃ : K) : eval (update (prof1 a) (w3Sub 3) z₃) W0 = 0 := by
        set e4 : InitialVertex 4 := edgeY5 1 4 (by decide)
        set T : Set K := {t : K | eval (update a e4 t) A4 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line A4 a e4 h4).infinite_compl
        have huniq4 : ∀ u : NonTop4, (pi13Base ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 1 := by
          dsimp only [e4]; decide
        have he4_eq : (pi13Base ∘ lowerInitSub 4) (w3Sub 1) = e4 := (huniq4 _).mpr rfl
        have hA4_d : A4.degreeOf e4 ≤ 1 := by
          rw [← he4_eq]
          exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 1)
            (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
        have hB4_d : B4.degreeOf e4 ≤ 1 := by
          rw [← he4_eq]
          exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 1)
            (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
        have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
            rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1)) := by
          have hu : ∀ u, (pi13Base ∘ lowerInitSub 4) u = (pi13Base ∘ lowerInitSub 4) (w3Sub 1) ↔
              u = w3Sub 1 := fun u ↦ by rw [he4_eq]; exact huniq4 u
          rw [← he4_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
            map_sub, map_mul, map_mul]
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a e4 t) B4 / eval (update a e4 t) A4) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA4_d hB4_d a (hW4_eq.symm ▸ hW4) ht₁ ht₂ heq
        have hnot_23 (k : Fin 5) (hk : k = 2 ∨ k = 3) (F : MvPolynomial NonTop4 K) :
            e4 ∉ (rename (pi13Base ∘ lowerInitSub k) F).vars := by
          intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
          exact (by decide : ∀ k : Fin 5, k = 2 ∨ k = 3 → ∀ v : NonTop4,
            pi13Base (lowerInitSub k v) ≠ edgeY5 1 4 (by decide)) k hk v hv
        have hQ0 : uniSlice (w3Sub 3) (prof1 a) W0 = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 3) _ _).eval _ = 0; rw [uniSlice_eval]
          have hW := hW0_at (update a e4 t)
            (by rwa [eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide))])
            (by rwa [eval_update_of_notMem_vars (hnot_23 2 (Or.inl rfl) _)])
            (by rwa [eval_update_of_notMem_vars (hnot_23 3 (Or.inr rfl) mA)]) ht
          rw [← hW]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
          by_cases hu3 : u = w3Sub 3
          · subst hu3; rw [update_self, hprof1_y3]
          · rw [update_of_ne hu3]
            by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
            · by_cases h13 : u = w2Sub 1 3 (by decide)
              · subst h13
                rw [hprof1_w13, hprof1_w13,
                  eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide)),
                  eval_update_of_notMem_vars (fun h' ↦ absurd (hβu_sub h') (by decide))]
              · have hne : pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ e4 :=
                  (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                    pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 4 (by decide)) u hw
                rw [hprof1_lt _ _ hw h13, hprof1_lt _ _ hw h13, update_of_ne hne]
            · have hcases : u = w3Sub 1 ∨ u = w3Sub 2 :=
                (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
                  u ≠ w3Sub 0 → u ≠ w3Sub 3 → u = w3Sub 1 ∨ u = w3Sub 2) u hw hu0 hu3
              rcases hcases with rfl | rfl
              · rw [hprof1_y1, hprof1_y1, eval_update_of_notMem_vars (hnot_23 2 (Or.inl rfl) _),
                  eval_update_of_notMem_vars (hnot_23 2 (Or.inl rfl) _)]
              · rw [hprof1_y2, hprof1_y2, eval_update_of_notMem_vars (hnot_23 3 (Or.inr rfl) _),
                  eval_update_of_notMem_vars (hnot_23 3 (Or.inr rfl) _)]
        have := congrArg (Polynomial.eval z₃) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval] at this
      have hsw14 (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a A2 ≠ 0)
          (h3 : eval a m3A ≠ 0) (h4 : eval a A4 ≠ 0)
          (hW2 : eval a (rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1))) ≠ 0)
          (hW4 : eval a (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0)
          (z₁ z₃ : K) : eval (update (update (prof1 a) (w3Sub 1) z₁) (w3Sub 3) z₃) W0 = 0 := by
        set e2 : InitialVertex 4 := edgeY5 1 2 (by decide)
        set T : Set K := {t : K | eval (update a e2 t) A2 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line A2 a e2 h2).infinite_compl
        have huniq2 : ∀ u : NonTop4, (pi13Base ∘ lowerInitSub 2) u = e2 ↔ u = w3Sub 1 := by
          dsimp only [e2]; decide
        have he2_eq : (pi13Base ∘ lowerInitSub 2) (w3Sub 1) = e2 := (huniq2 _).mpr rfl
        have hA2_d : A2.degreeOf e2 ≤ 1 := by
          rw [← he2_eq]
          exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 1)
            (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hAdeg _)
        have hB2_d : B2.degreeOf e2 ≤ 1 := by
          rw [← he2_eq]
          exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 1)
            (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hBdeg _)
        have hW2_eq : pderiv e2 A2 * B2 - A2 * pderiv e2 B2 =
            rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1)) := by
          have hu : ∀ u, (pi13Base ∘ lowerInitSub 2) u = (pi13Base ∘ lowerInitSub 2) (w3Sub 1) ↔
              u = w3Sub 1 := fun u ↦ by rw [he2_eq]; exact huniq2 u
          rw [← he2_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
            map_sub, map_mul, map_mul]
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a e2 t) B2 / eval (update a e2 t) A2) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA2_d hB2_d a (hW2_eq.symm ▸ hW2) ht₁ ht₂ heq
        have hnot_34 (k : Fin 5) (hk : k = 3 ∨ k = 4) (F : MvPolynomial NonTop4 K) :
            e2 ∉ (rename (pi13Base ∘ lowerInitSub k) F).vars := by
          intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
          exact (by decide : ∀ k : Fin 5, k = 3 ∨ k = 4 → ∀ v : NonTop4,
            pi13Base (lowerInitSub k v) ≠ edgeY5 1 2 (by decide)) k hk v hv
        have hQ0 : uniSlice (w3Sub 1) (update (prof1 a) (w3Sub 3) z₃) W0 = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 1) _ _).eval _ = 0; rw [uniSlice_eval]
          have hW := hsw4 (update a e2 t)
            (by rwa [eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide))]) ht
            (by rwa [eval_update_of_notMem_vars (hnot_34 3 (Or.inl rfl) mA)])
            (by rwa [eval_update_of_notMem_vars (hnot_34 4 (Or.inr rfl) _)])
            (by rwa [eval_update_of_notMem_vars (hnot_34 4 (Or.inr rfl) _)]) z₃
          rw [← hW]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
          by_cases hu3 : u = w3Sub 3
          · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1), update_self, update_self]
          · by_cases hu1 : u = w3Sub 1
            · subst hu1; rw [update_self, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), hprof1_y1]
            · simp only [update_of_ne hu1, update_of_ne hu3]
              by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
              · by_cases h13 : u = w2Sub 1 3 (by decide)
                · subst h13
                  rw [hprof1_w13, hprof1_w13,
                    eval_update_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide)),
                    eval_update_of_notMem_vars (fun h' ↦ absurd (hβu_sub h') (by decide))]
                · have hne : pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ e2 :=
                    (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                      pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 2 (by decide)) u hw
                  rw [hprof1_lt _ _ hw h13, hprof1_lt _ _ hw h13, update_of_ne hne]
              · have hu2 : u = w3Sub 2 :=
                  (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
                    u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 3 → u = w3Sub 2) u hw hu0 hu1 hu3
                subst hu2
                rw [hprof1_y2, hprof1_y2, eval_update_of_notMem_vars (hnot_34 3 (Or.inl rfl) _),
                  eval_update_of_notMem_vars (hnot_34 3 (Or.inl rfl) _)]
        have := congrArg (Polynomial.eval z₁) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 1)] at this
      -- Sweep `y₂ = Z₃` via `s ∈ {w₀₂, w₀₃}` (`es = w02` or `w04`, outside `U₁` and `≠ w1Init 2`)!
      obtain ⟨s, hs_mem, hWs_ne⟩ : ∃ s : NonTop4, (s = w2Sub 0 2 (by decide) ∨ s = w2Sub 0 3 (by decide)) ∧
          pderiv s mA * mB - mA * pderiv s mB ≠ 0 := by
        rcases hm_alive with h2 | h3
        · exact ⟨w2Sub 0 2 (by decide), Or.inl rfl, h2⟩
        · exact ⟨w2Sub 0 3 (by decide), Or.inr rfl, h3⟩
      set es : InitialVertex 4 := pi13Base (lowerInitSub 3 s)
      have hes_eq : lowerInitSub 3 s = es := by rcases hs_mem with rfl | rfl <;> decide
      have hm3A_ds : m3A.degreeOf es ≤ 1 := by
        dsimp only [m3A]; rw [hm3_eq mA hmA_sub, ← hes_eq]
        exact (degreeOf_rename_le_of_unique_preimage (lowerInitSub 3) mA s
          (fun x hx ↦ lowerInitSub_injective 3 hx)).trans (hm_deg s).1
      have hm3B_ds : m3B.degreeOf es ≤ 1 := by
        dsimp only [m3B]; rw [hm3_eq mB hmB_sub, ← hes_eq]
        exact (degreeOf_rename_le_of_unique_preimage (lowerInitSub 3) mB s
          (fun x hx ↦ lowerInitSub_injective 3 hx)).trans (hm_deg s).2
      have hW3s_ne : pderiv es m3A * m3B - m3A * pderiv es m3B ≠ 0 := by
        dsimp only [m3A, m3B]; rw [hm3_eq mA hmA_sub, hm3_eq mB hmB_sub, ← hes_eq]
        have hu : ∀ x : NonTop4, lowerInitSub 3 x = lowerInitSub 3 s ↔ x = s :=
          fun x ↦ ⟨fun hx ↦ lowerInitSub_injective 3 hx, fun hx ↦ hx ▸ rfl⟩
        rw [pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, ← map_mul, ← map_mul, ← map_sub]
        exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 3))).mpr hWs_ne
      have hsw124 (a : InitialData 4 K) (hαa : eval a αu ≠ 0) (h2 : eval a A2 ≠ 0)
          (h3 : eval a m3A ≠ 0) (h4 : eval a A4 ≠ 0)
          (hW3 : eval a (pderiv es m3A * m3B - m3A * pderiv es m3B) ≠ 0)
          (hW2 : eval a (rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1))) ≠ 0)
          (hW4 : eval a (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0)
          (z₁ z₂ z₃ : K) :
          eval (update (update (update (prof1 a) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) z₃) W0 = 0 := by
        set Gs := m3A * A2 * A4 *
          rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1)) *
          rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
        have hGsa : eval a Gs ≠ 0 := by
          dsimp only [Gs]; rw [map_mul, map_mul, map_mul, map_mul]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h2) h4) hW2) hW4
        set T : Set K := {t : K | eval (update a es t) Gs = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line Gs a es hGsa).infinite_compl
        have ht_all (t : K) (ht : t ∈ T) :
            eval (update a es t) m3A ≠ 0 ∧ eval (update a es t) A2 ≠ 0 ∧ eval (update a es t) A4 ≠ 0 ∧
            eval (update a es t) (rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1))) ≠ 0 ∧
            eval (update a es t) (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Gs] at ht
          rw [map_mul, map_mul, map_mul, map_mul] at ht
          exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a es t) m3B / eval (update a es t) m3A) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hm3A_ds hm3B_ds a hW3
            (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
        have hes_ne_u : es ≠ w1Init 2 := by rcases hs_mem with rfl | rfl <;> decide
        have hQ0 : uniSlice (w3Sub 2) (update (update (prof1 a) (w3Sub 1) z₁) (w3Sub 3) z₃) W0 = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 2) _ _).eval _ = 0; rw [uniSlice_eval]
          have hta := ht_all t ht
          have hαt : eval (update a es t) αu ≠ 0 := by
            rwa [eval_update_of_notMem_vars (fun h' ↦ hes_ne_u (Finset.mem_singleton.mp (hαu_sub h')))]
          have hW := hsw14 (update a es t) hαt hta.2.1 hta.1 hta.2.2.1 hta.2.2.2.1 hta.2.2.2.2 z₁ z₃
          rw [← hW]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
          by_cases hu3 : u = w3Sub 3
          · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2)]
          · by_cases hu1 : u = w3Sub 1
            · subst hu1; simp [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2),
                update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3)]
            · by_cases hu2 : u = w3Sub 2
              · subst hu2; simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
                  update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), hprof1_y2]
              · simp only [update_of_ne hu1, update_of_ne hu2, update_of_ne hu3]
                have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
                  (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
                    Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
                by_cases h13 : u = w2Sub 1 3 (by decide)
                · subst h13
                  rw [hprof1_w13, hprof1_w13,
                    eval_update_of_notMem_vars (fun h' ↦ hes_ne_u (Finset.mem_singleton.mp (hαu_sub h'))),
                    eval_update_of_notMem_vars (fun h' ↦ hes_ne_u (Finset.mem_singleton.mp (hβu_sub h')))]
                · have hne : pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ es := by
                    rcases hs_mem with rfl | rfl
                    · exact (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                        pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ pi13Base (lowerInitSub 3 (w2Sub 0 2 (by decide)))) u hw
                    · exact (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                        pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ pi13Base (lowerInitSub 3 (w2Sub 0 3 (by decide)))) u hw
                  rw [hprof1_lt _ _ hw h13, hprof1_lt _ _ hw h13, update_of_ne hne]
        have := congrArg (Polynomial.eval z₂) hQ0
        rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
      -- Final sweep `w₁₃ = -βu/αu` using `u = w1Init 2` → `rename inclPi13U1 W0 = 0`!
      have hren1 : rename inclPi13U1 W0 = 0 := by
        set G7 := αu * A2 * m3A * A4 * (pderiv es m3A * m3B - m3A * pderiv es m3B) *
          rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1)) *
          rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
        have hG7_ne : G7 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            hαu_ne hA2_ne) hm3A_ne) hA4_ne) hW3s_ne)
            (hW_free 2 (Or.inl rfl) (w3Sub 1))) (hW_free 4 (Or.inr rfl) (w3Sub 1))
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hG7_ne hW_μu) fun a ha ↦ ?_
        rw [map_mul] at ha
        have hG7a := (mul_ne_zero_iff.mp ha).1; have hWμa := (mul_ne_zero_iff.mp ha).2
        set T : Set K := {t : K | eval (update a (w1Init 2) t) G7 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line G7 a (w1Init 2) hG7a).infinite_compl
        have ht_all (t : K) (ht : t ∈ T) :
            eval (update a (w1Init 2) t) αu ≠ 0 ∧ eval (update a (w1Init 2) t) A2 ≠ 0 ∧
            eval (update a (w1Init 2) t) m3A ≠ 0 ∧ eval (update a (w1Init 2) t) A4 ≠ 0 ∧
            eval (update a (w1Init 2) t) (pderiv es m3A * m3B - m3A * pderiv es m3B) ≠ 0 ∧
            eval (update a (w1Init 2) t) (rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 1))) ≠ 0 ∧
            eval (update a (w1Init 2) t) (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G7] at ht
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ht
          exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).1).1,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
              (mul_ne_zero_iff.mp ht).1).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2, (mul_ne_zero_iff.mp ht).2⟩
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a (w1Init 2) t) βu / eval (update a (w1Init 2) t) αu) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hαu_d hβu_d a hWμa (ht_all t₁ ht₁).1 (ht_all t₂ ht₂).1 heq
        have hQ0 : uniSlice (w2Sub 1 3 (by decide)) (a ∘ inclPi13U1) W0 = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w2Sub 1 3 (by decide)) _ _).eval _ = 0
          rw [uniSlice_eval]
          have hta := ht_all t ht
          have hW := hsw124 (update a (w1Init 2) t) hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1
            hta.2.2.2.2.1 hta.2.2.2.2.2.1 hta.2.2.2.2.2.2
            (a (inclPi13U1 (w3Sub 1))) (a (inclPi13U1 (w3Sub 2))) (a (inclPi13U1 (w3Sub 3)))
          rw [← hW]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun e ↦ hW0_no0 (e ▸ hu)
          by_cases h13 : u = w2Sub 1 3 (by decide)
          · subst h13
            rw [update_self, update_of_ne (by decide), update_of_ne (by decide),
              update_of_ne (by decide), hprof1_w13]
          · rw [update_of_ne h13]
            by_cases hu3 : u = w3Sub 3
            · subst hu3; rw [update_self]; rfl
            · by_cases hu2 : u = w3Sub 2
              · subst hu2; rw [update_of_ne (by decide), update_self]; rfl
              · by_cases hu1 : u = w3Sub 1
                · subst hu1; rw [update_of_ne (by decide), update_of_ne (by decide), update_self]; rfl
                · simp only [update_of_ne hu1, update_of_ne hu2, update_of_ne hu3]
                  have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
                    (by decide : ∀ u : NonTop4, u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
                      Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) u hu0 hu1 hu2 hu3
                  have hne : pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ w1Init 2 :=
                    (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                      pi13Base ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ w1Init 2) u hw
                  rw [hprof1_lt _ _ hw h13, update_of_ne hne, comp_apply]
                  dsimp only [inclPi13U1]; rw [dif_pos hw]
        have := congrArg (Polynomial.eval (a (inclPi13U1 (w2Sub 1 3 (by decide))))) hQ0
        rw [Polynomial.eval_zero, uniSlice_eval,
          show a (inclPi13U1 (w2Sub 1 3 (by decide))) = (a ∘ inclPi13U1) (w2Sub 1 3 (by decide)) from rfl,
          update_eq_self, ← eval_rename] at this
        exact this
      exact wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P (w3Sub 0)
        (rename_injective _ inclPi13U1_injective (by rwa [map_zero]))
  -- Step 2: From `U0A = 0 ∧ U0B = 0`, sweep `y₃ = Z₄` (`edgeY5 0 4`) and `y₁ = Z₂` (`edgeY5 0 2`)!
  let num0_s (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if v = w3Sub 0 then -M1B else if v = w3Sub 2 then -m3B else X (inclPi13U0 v)
  let den0_s (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if v = w3Sub 0 then M1A else if v = w3Sub 2 then m3A else 1
  have hcl_s_fn (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
      (hU0 : clearRatProf3 1 num0 den0 R = 0) : clearRatProf3 1 num0_s den0_s R = 0 := by
    have hR_at (a : InitialData 4 K) (h1 : eval a M1A ≠ 0) (h2 : eval a A2 ≠ 0)
        (h3 : eval a m3A ≠ 0) (h4 : eval a A4 ≠ 0) : eval (prof0 a) R = 0 := by
      have hev := congrArg (MvPolynomial.eval a) hU0
      rw [map_zero, eval_clearRatProf3 1 num0 den0 hR a (hden0_ne a h1 h2 h3 h4)] at hev
      exact (mul_eq_zero.mp hev).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden0_ne a h1 h2 h3 h4 v))
    have hsw4 (a : InitialData 4 K) (h1 : eval a M1A ≠ 0) (h2 : eval a A2 ≠ 0)
        (h3 : eval a m3A ≠ 0) (h4 : eval a A4 ≠ 0)
        (hW4 : eval a (rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0)
        (z₃ : K) : eval (update (prof0 a) (w3Sub 3) z₃) R = 0 := by
      set e4 : InitialVertex 4 := edgeY5 0 4 (by decide)
      set T : Set K := {t : K | eval (update a e4 t) A4 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line A4 a e4 h4).infinite_compl
      have huniq4 : ∀ u : NonTop4, (pi13Base ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 0 := by
        dsimp only [e4]; decide
      have he4_eq : (pi13Base ∘ lowerInitSub 4) (w3Sub 0) = e4 := (huniq4 _).mpr rfl
      have hA4_d : A4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
      have hB4_d : B4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
      have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
          rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) := by
        have hu : ∀ u, (pi13Base ∘ lowerInitSub 4) u = (pi13Base ∘ lowerInitSub 4) (w3Sub 0) ↔
            u = w3Sub 0 := fun u ↦ by rw [he4_eq]; exact huniq4 u
        rw [← he4_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have hinj : Set.InjOn (fun t : K ↦ -eval (update a e4 t) B4 / eval (update a e4 t) A4) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA4_d hB4_d a (hW4_eq.symm ▸ hW4) ht₁ ht₂ heq
      have hnot_k (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3) (F : MvPolynomial NonTop4 K) :
          e4 ∉ (rename (pi13Base ∘ lowerInitSub k) F).vars := by
        intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
        exact (by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 → ∀ v : NonTop4,
          pi13Base (lowerInitSub k v) ≠ edgeY5 0 4 (by decide)) k hk v hv
      have hQ0 : uniSlice (w3Sub 3) (prof0 a) R = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 3) _ _).eval _ = 0; rw [uniSlice_eval]
        have hW := hR_at (update a e4 t)
          (by rwa [eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) M13A)])
          (by rwa [eval_update_of_notMem_vars (hnot_k 2 (Or.inr (Or.inl rfl)) _)])
          (by rwa [eval_update_of_notMem_vars (hnot_k 3 (Or.inr (Or.inr rfl)) mA)]) ht
        rw [← hW]
        refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
        by_cases hu3 : u = w3Sub 3
        · subst hu3; rw [update_self, hprof0_y3]
        · rw [update_of_ne hu3]
          by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
          · have hne : pi13Base ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e4 :=
              (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                pi13Base ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 4 (by decide)) u hw
            rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
          · have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 :=
              (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                u ≠ w3Sub 3 → u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2) u hw hu3
            rcases hcases with rfl | rfl | rfl
            · rw [hprof0_y0, hprof0_y0, eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) _),
                eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) _)]
            · rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot_k 2 (Or.inr (Or.inl rfl)) _),
                eval_update_of_notMem_vars (hnot_k 2 (Or.inr (Or.inl rfl)) _)]
            · rw [hprof0_y2, hprof0_y2, eval_update_of_notMem_vars (hnot_k 3 (Or.inr (Or.inr rfl)) _),
                eval_update_of_notMem_vars (hnot_k 3 (Or.inr (Or.inr rfl)) _)]
      have := congrArg (Polynomial.eval z₃) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval] at this
    set Gs := M1A * A2 * m3A * A4 *
      rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) *
      rename (pi13Base ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
    have hGs_ne : Gs ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hM1A_ne hA2_ne) hm3A_ne) hA4_ne)
        (hW_free 2 (Or.inl rfl) (w3Sub 0))) (hW_free 4 (Or.inr rfl) (w3Sub 0))
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGs_ne fun a ha ↦ ?_
    dsimp only [Gs] at ha; rw [map_mul, map_mul, map_mul, map_mul, map_mul] at ha
    have h1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1
    have h2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
    have h3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp ha).1).1).1).2
    have h4a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
    have hW2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hW4a := (mul_ne_zero_iff.mp ha).2
    set e2 : InitialVertex 4 := edgeY5 0 2 (by decide)
    set T : Set K := {t : K | eval (update a e2 t) A2 = 0}ᶜ
    have hTinf : T.Infinite := (finite_bad_line A2 a e2 h2a).infinite_compl
    have huniq2 : ∀ u : NonTop4, (pi13Base ∘ lowerInitSub 2) u = e2 ↔ u = w3Sub 0 := by
      dsimp only [e2]; decide
    have he2_eq : (pi13Base ∘ lowerInitSub 2) (w3Sub 0) = e2 := (huniq2 _).mpr rfl
    have hA2_d : A2.degreeOf e2 ≤ 1 := by
      rw [← he2_eq]
      exact (degreeOf_rename_le_of_unique_preimage _ (topASub P) (w3Sub 0)
        (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hAdeg _)
    have hB2_d : B2.degreeOf e2 ≤ 1 := by
      rw [← he2_eq]
      exact (degreeOf_rename_le_of_unique_preimage _ (topBSub P) (w3Sub 0)
        (fun x hx ↦ (huniq2 x).mp (hx.trans he2_eq))).trans (hBdeg _)
    have hW2_eq : pderiv e2 A2 * B2 - A2 * pderiv e2 B2 =
        rename (pi13Base ∘ lowerInitSub 2) (wronskianSub P (w3Sub 0)) := by
      have hu : ∀ u, (pi13Base ∘ lowerInitSub 2) u = (pi13Base ∘ lowerInitSub 2) (w3Sub 0) ↔
          u = w3Sub 0 := fun u ↦ by rw [he2_eq]; exact huniq2 u
      rw [← he2_eq, pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, wronskianSub,
        map_sub, map_mul, map_mul]
    have hinj : Set.InjOn (fun t : K ↦ -eval (update a e2 t) B2 / eval (update a e2 t) A2) T :=
      fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hA2_d hB2_d a (hW2_eq.symm ▸ hW2a) ht₁ ht₂ heq
    have hnot_k (k : Fin 5) (hk : k = 1 ∨ k = 3 ∨ k = 4) (F : MvPolynomial NonTop4 K) :
        e2 ∉ (rename (pi13Base ∘ lowerInitSub k) F).vars := by
      intro hm; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
      exact (by decide : ∀ k : Fin 5, k = 1 ∨ k = 3 ∨ k = 4 → ∀ v : NonTop4,
        pi13Base (lowerInitSub k v) ≠ edgeY5 0 2 (by decide)) k hk v hv
    have hQ0 : uniSlice (w3Sub 1) (update (prof0 a) (w3Sub 3) (a (inclPi13U0 (w3Sub 3)))) R = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
      obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 1) _ _).eval _ = 0; rw [uniSlice_eval]
      have hW := hsw4 (update a e2 t)
        (by rwa [eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) M13A)]) ht
        (by rwa [eval_update_of_notMem_vars (hnot_k 3 (Or.inr (Or.inl rfl)) mA)])
        (by rwa [eval_update_of_notMem_vars (hnot_k 4 (Or.inr (Or.inr rfl)) _)])
        (by rwa [eval_update_of_notMem_vars (hnot_k 4 (Or.inr (Or.inr rfl)) _)])
        (a (inclPi13U0 (w3Sub 3)))
      rw [← hW]
      refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
      by_cases hu3 : u = w3Sub 3
      · subst hu3; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1), update_self, update_self]
      · by_cases hu1 : u = w3Sub 1
        · subst hu1; rw [update_self, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3), hprof0_y1]
        · simp only [update_of_ne hu1, update_of_ne hu3]
          by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
          · have hne : pi13Base ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e2 :=
              (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                pi13Base ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 2 (by decide)) u hw
            rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
          · have hcases : u = w3Sub 0 ∨ u = w3Sub 2 :=
              (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                u ≠ w3Sub 1 → u ≠ w3Sub 3 → u = w3Sub 0 ∨ u = w3Sub 2) u hw hu1 hu3
            rcases hcases with rfl | rfl
            · rw [hprof0_y0, hprof0_y0, eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) _),
                eval_update_of_notMem_vars (hnot_k 1 (Or.inl rfl) _)]
            · rw [hprof0_y2, hprof0_y2, eval_update_of_notMem_vars (hnot_k 3 (Or.inr (Or.inl rfl)) _),
                eval_update_of_notMem_vars (hnot_k 3 (Or.inr (Or.inl rfl)) _)]
    have hpt := congrArg (Polynomial.eval (a (inclPi13U0 (w3Sub 1)))) hQ0
    rw [Polynomial.eval_zero, uniSlice_eval] at hpt
    have hden_s : ∀ v : NonTop4, eval a (den0_s v) ≠ 0 := by
      intro v; dsimp only [den0_s]; split_ifs <;> simp [h1a, h3a]
    rw [eval_clearRatProf3 1 num0_s den0_s hR a hden_s]
    have hpeq : (fun v ↦ eval a (num0_s v) / eval a (den0_s v)) =
        update (update (prof0 a) (w3Sub 3) (a (inclPi13U0 (w3Sub 3)))) (w3Sub 1)
          (a (inclPi13U0 (w3Sub 1))) := by
      funext v
      by_cases hv1 : v = w3Sub 1
      · subst hv1; dsimp only [num0_s, den0_s]
        simp [update_self, (by decide : w3Sub 1 ≠ w3Sub 0), (by decide : w3Sub 1 ≠ w3Sub 2)]
      · by_cases hv3 : v = w3Sub 3
        · subst hv3; dsimp only [num0_s, den0_s]
          simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1),
            (by decide : w3Sub 3 ≠ w3Sub 0), (by decide : w3Sub 3 ≠ w3Sub 2)]
        · rw [update_of_ne hv1, update_of_ne hv3]
          by_cases hv0 : v = w3Sub 0
          · subst hv0; dsimp only [num0_s, den0_s]; simp [hprof0_y0]
          · by_cases hv2 : v = w3Sub 2
            · subst hv2; dsimp only [num0_s, den0_s]
              simp [hprof0_y2, (by decide : w3Sub 2 ≠ w3Sub 0)]
            · have hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 :=
                (by decide : ∀ v : NonTop4, v ≠ w3Sub 0 → v ≠ w3Sub 1 → v ≠ w3Sub 2 → v ≠ w3Sub 3 →
                  Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4) v hv0 hv1 hv2 hv3
              dsimp only [num0_s, den0_s]
              simp only [hv0, hv2, ↓reduceIte, eval_X, map_one, div_one, hprof0_lt _ _ hw]
              dsimp only [inclPi13U0]; rw [dif_pos hw]
    rw [hpeq, hpt, mul_zero]
  have hcl_sA := hcl_s_fn (topASub P) hAdeg hU0_deg.1
  have hcl_sB := hcl_s_fn (topBSub P) hBdeg hU0_deg.2
  -- Step 3: Prove `w1Sub 2` is DEAD in `(M13A, M13B)` (varying `w1Init 3` sweeps `y₀` off `U₀` and `m3`!)
  have hM13_u2_dead : pderiv (w1Sub 2) M13A * M13B - M13A * pderiv (w1Sub 2) M13B = 0 := by
    by_contra hWu2_ne
    set e3 : InitialVertex 4 := w1Init 3
    have he3_eq : lowerInitSub 1 (w1Sub 2) = e3 := by dsimp only [e3]; decide
    have hM1A_d3 : M1A.degreeOf e3 ≤ 1 := by
      dsimp only [M1A]; rw [hM1_eq M13A hM13_no3.1, ← he3_eq]
      exact (degreeOf_rename_le_of_unique_preimage (lowerInitSub 1) M13A (w1Sub 2)
        (fun x hx ↦ lowerInitSub_injective 1 hx)).trans (hM13_deg (w1Sub 2) (by decide)).1
    have hM1B_d3 : M1B.degreeOf e3 ≤ 1 := by
      dsimp only [M1B]; rw [hM1_eq M13B hM13_no3.2, ← he3_eq]
      exact (degreeOf_rename_le_of_unique_preimage (lowerInitSub 1) M13B (w1Sub 2)
        (fun x hx ↦ lowerInitSub_injective 1 hx)).trans (hM13_deg (w1Sub 2) (by decide)).2
    have hW1_3_ne : pderiv e3 M1A * M1B - M1A * pderiv e3 M1B ≠ 0 := by
      dsimp only [M1A, M1B]; rw [hM1_eq M13A hM13_no3.1, hM1_eq M13B hM13_no3.2, ← he3_eq]
      have hu : ∀ x : NonTop4, lowerInitSub 1 x = lowerInitSub 1 (w1Sub 2) ↔ x = w1Sub 2 :=
        fun x ↦ ⟨fun hx ↦ lowerInitSub_injective 1 hx, fun hx ↦ hx ▸ rfl⟩
      rw [pderiv_rename_unique3 hu, pderiv_rename_unique3 hu, ← map_mul, ← map_mul, ← map_sub]
      exact (map_ne_zero_iff _ (rename_injective _ (lowerInitSub_injective 1))).mpr hWu2_ne
    have he3_no_m3 (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
        e3 ∉ (rename (pi13Base ∘ lowerInitSub 3) F).vars := by
      intro hm; obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
      exact (by decide : ∀ v ∈ fiveSurvivingVars, pi13Base (lowerInitSub 3 v) ≠ w1Init 3) v (hF hv) heq
    have he3_no_incl : ∀ v : NonTop4, inclPi13U0 v ≠ e3 := by dsimp only [e3]; decide
    -- Sweep `y₀` via `e3` → `clearOneSlot inclPi13U0 y₂ m3A m3B (A, B) = (0, 0)`!
    have hcl_y2 (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
        (hcs : clearRatProf3 1 num0_s den0_s R = 0) :
        clearOneSlot inclPi13U0 (w3Sub 2) m3A m3B R = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (mul_ne_zero hM1A_ne hm3A_ne) hW1_3_ne) fun a ha ↦ ?_
      rw [map_mul, map_mul] at ha
      have h1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
      have h3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have hWa := (mul_ne_zero_iff.mp ha).2
      set T : Set K := {t : K | eval (update a e3 t) M1A = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line M1A a e3 h1a).infinite_compl
      have hinj : Set.InjOn (fun t : K ↦ -eval (update a e3 t) M1B / eval (update a e3 t) M1A) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ rat_ratio_inj3 hM1A_d3 hM1B_d3 a hWa ht₁ ht₂ heq
      have hQ0 : uniSlice (w3Sub 0) (update (a ∘ inclPi13U0) (w3Sub 2) (-eval a m3B / eval a m3A)) R = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY; show (uniSlice (w3Sub 0) _ _).eval _ = 0; rw [uniSlice_eval]
        have h1t : eval (update a e3 t) M1A ≠ 0 := ht
        have h3t : eval (update a e3 t) m3A ≠ 0 := by
          rwa [eval_update_of_notMem_vars (he3_no_m3 mA hmA_sub)]
        have hden : ∀ v : NonTop4, eval (update a e3 t) (den0_s v) ≠ 0 := by
          intro v; dsimp only [den0_s]; split_ifs <;> simp [h1t, h3t]
        have hev := congrArg (MvPolynomial.eval (update a e3 t)) hcs
        rw [map_zero, eval_clearRatProf3 1 num0_s den0_s hR _ hden] at hev
        have h0 := (mul_eq_zero.mp hev).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden v))
        rw [← h0]
        refine eval_eq_of_eq_on_vars fun v _ ↦ ?_
        by_cases hv0 : v = w3Sub 0
        · subst hv0; dsimp only [num0_s, den0_s]; simp [update_self]
        · by_cases hv2 : v = w3Sub 2
          · subst hv2; dsimp only [num0_s, den0_s]
            simp only [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0), update_self,
              (by decide : w3Sub 2 ≠ w3Sub 0), ↓reduceIte, map_neg]
            dsimp only [m3A, m3B]
            rw [eval_update_of_notMem_vars (he3_no_m3 mA hmA_sub),
              eval_update_of_notMem_vars (he3_no_m3 mB hmB_sub)]
          · dsimp only [num0_s, den0_s]
            simp only [update_of_ne hv0, update_of_ne hv2, hv0, hv2, ↓reduceIte, eval_X, map_one,
              div_one, comp_apply, update_of_ne (he3_no_incl v)]
      have hpt := congrArg (Polynomial.eval (a (inclPi13U0 (w3Sub 0)))) hQ0
      rw [Polynomial.eval_zero, uniSlice_eval,
        show update (update (a ∘ inclPi13U0) (w3Sub 2) (-eval a m3B / eval a m3A)) (w3Sub 0)
            (a (inclPi13U0 (w3Sub 0))) = update (a ∘ inclPi13U0) (w3Sub 2) (-eval a m3B / eval a m3A) by
          funext v; by_cases hv : v = w3Sub 0
          · subst hv; rw [update_self, update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2)]; rfl
          · rw [update_of_ne hv]] at hpt
      rw [eval_clearOneSlot inclPi13U0 (w3Sub 2) m3A m3B (hR _) a h3a, hpt, mul_zero]
    -- Specialize `w1Init 2 := u₀` (outside `inclPi13U0`!) to get common non-unit divisor of `(topASub P, topBSub P)`!
    obtain ⟨p0, hp0⟩ := CubeType.exists_eval_ne_zero_iff.mpr hmA_ne
    set u₀ : K := p0 (w1Sub 2)
    let evalU (F : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
      aeval (fun v : NonTop4 ↦
        if v = w1Sub 0 then X bSub
        else if v = w1Sub 2 then C u₀
        else if v = w2Sub 0 1 (by decide) then X (w1Sub 0)
        else if v = w2Sub 0 2 (by decide) then X (w1Sub 1)
        else if v = w2Sub 0 3 (by decide) then X (w1Sub 3)
        else 0) F
    set qA := evalU mA; set qB := evalU mB
    have hqA_ne : qA ≠ 0 := by
      intro h0
      let g0 : NonTop4 → K := fun v ↦
        if v = bSub then p0 (w1Sub 0)
        else if v = w1Sub 0 then p0 (w2Sub 0 1 (by decide))
        else if v = w1Sub 1 then p0 (w2Sub 0 2 (by decide))
        else if v = w1Sub 3 then p0 (w2Sub 0 3 (by decide))
        else 0
      have hev := congrArg (MvPolynomial.eval g0) h0
      rw [map_zero] at hev
      have heq : eval g0 qA = eval p0 mA := by
        dsimp only [qA, evalU]; rw [eval_aeval_eq]
        refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
        have hmem := hmA_sub hv
        simp only [fiveSurvivingVars, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl
        · simp [g0]
        · simp [g0, u₀, (by decide : w1Sub 2 ≠ w1Sub 0)]
        · simp [g0, (by decide : w2Sub 0 1 (by decide) ≠ w1Sub 0),
            (by decide : w2Sub 0 1 (by decide) ≠ w1Sub 2),
            (by decide : w1Sub 0 ≠ bSub)]
        · simp [g0, (by decide : w2Sub 0 2 (by decide) ≠ w1Sub 0),
            (by decide : w2Sub 0 2 (by decide) ≠ w1Sub 2),
            (by decide : w2Sub 0 2 (by decide) ≠ w2Sub 0 1 (by decide)),
            (by decide : w1Sub 1 ≠ bSub), (by decide : w1Sub 1 ≠ w1Sub 0)]
        · simp [g0, (by decide : w2Sub 0 3 (by decide) ≠ w1Sub 0),
            (by decide : w2Sub 0 3 (by decide) ≠ w1Sub 2),
            (by decide : w2Sub 0 3 (by decide) ≠ w2Sub 0 1 (by decide)),
            (by decide : w2Sub 0 3 (by decide) ≠ w2Sub 0 2 (by decide)),
            (by decide : w1Sub 3 ≠ bSub), (by decide : w1Sub 3 ≠ w1Sub 0),
            (by decide : w1Sub 3 ≠ w1Sub 1)]
      exact hp0 (heq ▸ hev)
    have hq_no2 (F : MvPolynomial NonTop4 K) : w3Sub 2 ∉ (evalU F).vars := by
      induction F using MvPolynomial.induction_on with
      | C c => simp [evalU]
      | add p q hp hq =>
        dsimp only [evalU]; rw [map_add]; intro hm
        exact (Finset.mem_union.mp (vars_add_subset _ _ hm)).elim hp hq
      | mul_X p u hp =>
        dsimp only [evalU]; rw [map_mul]; intro hm
        refine (Finset.mem_union.mp (vars_mul _ _ hm)).elim hp fun hu ↦ ?_
        rw [aeval_X] at hu
        split_ifs at hu
        · rw [vars_X] at hu; exact absurd (Finset.mem_singleton.mp hu) (by decide)
        · rw [vars_C] at hu; exact Finset.notMem_empty _ hu
        · rw [vars_X] at hu; exact absurd (Finset.mem_singleton.mp hu) (by decide)
        · rw [vars_X] at hu; exact absurd (Finset.mem_singleton.mp hu) (by decide)
        · rw [vars_X] at hu; exact absurd (Finset.mem_singleton.mp hu) (by decide)
        · rw [vars_0] at hu; exact Finset.notMem_empty _ hu
    have hcl_q (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
        (hcs : clearRatProf3 1 num0_s den0_s R = 0) : clearOneSlot id (w3Sub 2) qA qB R = 0 := by
      have hinit := hcl_y2 R hR hcs
      have hren0 : rename inclPi13U0 (clearOneSlot id (w3Sub 2) qA qB R) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (InitialVertex 4) K))
          one_ne_zero fun a _ ↦ ?_
        have hev := congrArg (MvPolynomial.eval (update a (w1Init 2) u₀)) hinit
        rw [map_zero] at hev
        have hmv (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
            eval (update a (w1Init 2) u₀) (rename (pi13Base ∘ lowerInitSub 3) F) =
              eval a (rename inclPi13U0 (evalU F)) := by
          rw [eval_rename, eval_rename]; dsimp only [evalU]; rw [eval_aeval_eq]
          refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
          have hmem := hF hv
          simp only [fiveSurvivingVars, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl
          · have h1 : pi13Base (lowerInitSub 3 (w1Sub 0)) = w1Init 0 := by decide
            have h2 : inclPi13U0 bSub = w1Init 0 := by decide
            simp [comp_apply, h1, h2, update_of_ne (by decide : w1Init 0 ≠ w1Init 2)]
          · have h1 : pi13Base (lowerInitSub 3 (w1Sub 2)) = w1Init 2 := by decide
            simp [comp_apply, h1, (by decide : w1Sub 2 ≠ w1Sub 0)]
          · have h1 : pi13Base (lowerInitSub 3 (w2Sub 0 1 (by decide))) = w2Init 0 1 (by decide) := by decide
            have h2 : inclPi13U0 (w1Sub 0) = w2Init 0 1 (by decide) := by decide
            simp [comp_apply, h1, h2, update_of_ne (by decide : w2Init 0 1 (by decide) ≠ w1Init 2),
              (by decide : w2Sub 0 1 (by decide) ≠ w1Sub 0),
              (by decide : w2Sub 0 1 (by decide) ≠ w1Sub 2)]
          · have h1 : pi13Base (lowerInitSub 3 (w2Sub 0 2 (by decide))) = w2Init 0 2 (by decide) := by decide
            have h2 : inclPi13U0 (w1Sub 1) = w2Init 0 2 (by decide) := by decide
            simp [comp_apply, h1, h2, update_of_ne (by decide : w2Init 0 2 (by decide) ≠ w1Init 2),
              (by decide : w2Sub 0 2 (by decide) ≠ w1Sub 0),
              (by decide : w2Sub 0 2 (by decide) ≠ w1Sub 2),
              (by decide : w2Sub 0 2 (by decide) ≠ w2Sub 0 1 (by decide))]
          · have h1 : pi13Base (lowerInitSub 3 (w2Sub 0 3 (by decide))) = w2Init 0 4 (by decide) := by decide
            have h2 : inclPi13U0 (w1Sub 3) = w2Init 0 4 (by decide) := by decide
            simp [comp_apply, h1, h2, update_of_ne (by decide : w2Init 0 4 (by decide) ≠ w1Init 2),
              (by decide : w2Sub 0 3 (by decide) ≠ w1Sub 0),
              (by decide : w2Sub 0 3 (by decide) ≠ w1Sub 2),
              (by decide : w2Sub 0 3 (by decide) ≠ w2Sub 0 1 (by decide)),
              (by decide : w2Sub 0 3 (by decide) ≠ w2Sub 0 2 (by decide))]
        have hren_upd (G : MvPolynomial NonTop4 K) :
            eval (update a (w1Init 2) u₀) (rename inclPi13U0 G) = eval a (rename inclPi13U0 G) := by
          rw [eval_rename, eval_rename]
          refine eval_eq_of_eq_on_vars fun u _ ↦ by
            simp only [comp_apply]
            exact update_of_ne ((by decide : ∀ u : NonTop4, inclPi13U0 u ≠ w1Init 2) u) u₀ a
        unfold clearOneSlot at hev ⊢
        simp only [rename_id, AlgHom.id_apply, map_sub, map_mul, rename_rename, Function.comp_id] at hev ⊢
        rw [hmv mA hmA_sub, hmv mB hmB_sub, hren_upd, hren_upd] at hev
        exact hev
      exact (map_eq_zero_iff _ (rename_injective _ inclPi13U0_injective)).mp hren0
    obtain ⟨d, pA, pB, hd_ne, hpA_ne, hqA_f, hqB_f, hp_cop⟩ := exists_coprime_factor qA qB hqA_ne
    have hcl_p (R : MvPolynomial NonTop4 K) (hcl : clearOneSlot id (w3Sub 2) qA qB R = 0) :
        clearOneSlot id (w3Sub 2) pA pB R = 0 := by
      have hfac : clearOneSlot id (w3Sub 2) qA qB R = d * clearOneSlot id (w3Sub 2) pA pB R := by
        unfold clearOneSlot; rw [hqA_f, hqB_f]; ring
      exact (mul_eq_zero.mp (hfac.symm.trans hcl)).resolve_left hd_ne
    have hclA' := hcl_p (topASub P) (hcl_q (topASub P) hAdeg hcl_sA)
    have hclB' := hcl_p (topBSub P) (hcl_q (topBSub P) hBdeg hcl_sB)
    unfold clearOneSlot at hclA' hclB'; simp only [rename_id, AlgHom.id_apply] at hclA' hclB'
    have hunit := (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).2.2 (pA * X (w3Sub 2) + pB)
      (dvd_of_linear_graph_rel hpA_ne hp_cop (hAdeg _) (sub_eq_zero.mp hclA'))
      (dvd_of_linear_graph_rel hpA_ne hp_cop (hBdeg _) (sub_eq_zero.mp hclB'))
    have hpA_no2 : w3Sub 2 ∉ pA.vars := notMem_vars_of_dvd hqA_ne ⟨d, by rw [hqA_f, mul_comm]⟩ (hq_no2 mA)
    have hpB_no2 : w3Sub 2 ∉ pB.vars := by
      by_cases h0 : pB = 0
      · rw [h0, vars_0]; exact Finset.notMem_empty _
      · have hqB_ne : qB ≠ 0 := hqB_f ▸ mul_ne_zero hd_ne h0
        exact notMem_vars_of_dvd hqB_ne ⟨d, by rw [hqB_f, mul_comm]⟩ (hq_no2 mB)
    have hpd := congrArg (pderiv (w3Sub 2)) (eq_C_of_isUnit hunit)
    rw [pderiv_C, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars hpA_no2, pderiv_eq_zero_of_notMem_vars hpB_no2] at hpd
    simp only [smul_eq_mul, mul_one, zero_mul, mul_zero, add_zero] at hpd
    exact hpA_ne hpd
  -- Step 4: Since `w1Sub 2` is dead in `(M13A, M13B)` and `w1Sub 3 ∉ vars(M13A, M13B)`,
  -- `(M13A, M13B)` has the EXACT SAME ratio as `rename tripleCollapse (mA, mB)`!
  have hM13_ratio : M13A * rename tripleCollapse mB = M13B * rename tripleCollapse mA := by
    obtain ⟨g13, nA, nB, hg13_ne, hnA_ne, hM13A_f, hM13B_f, hn_cop⟩ :=
      exists_coprime_factor M13A M13B hM13A_ne
    have hW_n : nA * pderiv (w1Sub 2) nB = nB * pderiv (w1Sub 2) nA := by
      have h1 : pderiv (w1Sub 2) M13A * M13B - M13A * pderiv (w1Sub 2) M13B =
          g13 ^ 2 * (pderiv (w1Sub 2) nA * nB - nA * pderiv (w1Sub 2) nB) := by
        rw [hM13A_f, hM13B_f, Derivation.leibniz, Derivation.leibniz]; simp only [smul_eq_mul]; ring
      rw [h1] at hM13_u2_dead
      have h0 := (mul_eq_zero.mp hM13_u2_dead).resolve_left (pow_ne_zero 2 hg13_ne)
      linear_combination -h0
    have hnA_d2 : nA.degreeOf (w1Sub 2) ≤ 1 :=
      (degreeOf_dvd_le hM13A_ne ⟨g13, by rw [hM13A_f, mul_comm]⟩ _).trans (hM13_deg _ (by decide)).1
    have hnB_d2 : nB.degreeOf (w1Sub 2) ≤ 1 := by
      by_cases h0 : nB = 0
      · rw [h0, degreeOf_zero]; exact Nat.zero_le 1
      · exact (degreeOf_dvd_le (hM13B_f ▸ mul_ne_zero hg13_ne h0) ⟨g13, by rw [hM13B_f, mul_comm]⟩ _).trans
          (hM13_deg _ (by decide)).2
    obtain ⟨hnA_no2, hnB_no2⟩ := notMem_vars_of_coprime_wron_zero hnA_ne hn_cop hnA_d2 hnB_d2 hW_n
    have hnA_no3 : w1Sub 3 ∉ nA.vars :=
      notMem_vars_of_dvd hM13A_ne ⟨g13, by rw [hM13A_f, mul_comm]⟩ hM13_no3.1
    have hnB_no3 : w1Sub 3 ∉ nB.vars := by
      by_cases h0 : nB = 0
      · rw [h0, vars_0]; exact Finset.notMem_empty _
      · exact notMem_vars_of_dvd (hM13B_f ▸ mul_ne_zero hg13_ne h0) ⟨g13, by rw [hM13B_f, mul_comm]⟩ hM13_no3.2
    have htr_fix (F : MvPolynomial NonTop4 K) (h2 : w1Sub 2 ∉ F.vars) (h3 : w1Sub 3 ∉ F.vars) :
        rename tripleCollapse F = F := by
      have h1 : rename tripleCollapse F = rename id F :=
        rename_eq_of_eq_on_vars fun v hv ↦
          (by decide : ∀ v : NonTop4, v ≠ w1Sub 2 → v ≠ w1Sub 3 → tripleCollapse v = v) v
            (fun e ↦ h2 (e ▸ hv)) (fun e ↦ h3 (e ▸ hv))
      rwa [rename_id, AlgHom.id_apply] at h1
    have htrA : rename tripleCollapse M13A = rename tripleCollapse g13 * nA := by
      rw [hM13A_f, map_mul, htr_fix nA hnA_no2 hnA_no3]
    have htrB : rename tripleCollapse M13B = rename tripleCollapse g13 * nB := by
      rw [hM13B_f, map_mul, htr_fix nB hnB_no2 hnB_no3]
    have htr_g13_ne : rename tripleCollapse g13 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at htrA
      rw [htrA, hCA_f] at hM13A_t0
      have hQne (σ : NonTop4) (hσ : σ ≠ w1Sub 1) : α₁₃ * X σ + β₁₃ ≠ 0 := by
        intro hq; have hpd := congrArg (pderiv σ) hq
        rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ (Finset.mem_singleton.mp (hα₁₃_sub h'))),
          pderiv_eq_zero_of_notMem_vars (fun h' ↦ hσ (Finset.mem_singleton.mp (hβ₁₃_sub h')))] at hpd
        simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
        exact hα₁₃_ne hpd
      have hmA_tr_ne : rename tripleCollapse mA ≠ 0 := fun hz ↦ hmA_ne <|
        rename_eq_zero_of_injOn_vars hmA_sub
          (fun x hx y hy hxy ↦ (by decide : ∀ x ∈ fiveSurvivingVars, ∀ y ∈ fiveSurvivingVars,
            tripleCollapse x = tripleCollapse y → x = y) x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy) hz
      rw [← hα₁₃_eq, ← hβ₁₃_eq] at hM13A_t0
      exact mul_ne_zero (mul_ne_zero (hQne _ (by decide)) (hQne _ (by decide)))
        (mul_ne_zero hg'_ne hmA_tr_ne) hM13A_t0.symm
    have hcr_tr : rename tripleCollapse M13A * rename tripleCollapse mB =
        rename tripleCollapse M13B * rename tripleCollapse mA := by
      rw [hM13A_t0, hM13B_t0, hCA_f, hCB_f]; ring
    rw [htrA, htrB] at hcr_tr
    have hn_rel : nA * rename tripleCollapse mB = nB * rename tripleCollapse mA :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show rename tripleCollapse g13 *
        (nA * rename tripleCollapse mB - nB * rename tripleCollapse mA) = 0 by
          linear_combination hcr_tr)).resolve_left htr_g13_ne)
    rw [hM13A_f, hM13B_f]; linear_combination g13 * hn_rel
  -- Step 5: Rewrite `hcl_sA, hcl_sB` with `m1A, m1B := rename (pi13Base ∘ lowerInitSub 1) (rename tripleCollapse (mA, mB))`
  -- and eliminate `w1Sub 2` via `notMem_vars_u2_of_two_slot_locus`!
  set m1A := rename (pi13Base ∘ lowerInitSub 1) (rename tripleCollapse mA)
  set m1B := rename (pi13Base ∘ lowerInitSub 1) (rename tripleCollapse mB)
  have hm1A_ne : m1A ≠ 0 := by
    dsimp only [m1A]; rw [rename_rename]
    exact fun h0 ↦ hmA_ne <| rename_eq_zero_of_injOn_vars hmA_sub
      (fun x hx y hy hxy ↦ (by decide : ∀ x ∈ fiveSurvivingVars, ∀ y ∈ fiveSurvivingVars,
        pi13Base (lowerInitSub 1 (tripleCollapse x)) = pi13Base (lowerInitSub 1 (tripleCollapse y)) →
          x = y) x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy) h0
  let num0_m (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if v = w3Sub 0 then -m1B else if v = w3Sub 2 then -m3B else X (inclPi13U0 v)
  let den0_m (v : NonTop4) : MvPolynomial (InitialVertex 4) K :=
    if v = w3Sub 0 then m1A else if v = w3Sub 2 then m3A else 1
  have hcl_m (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
      (hcs : clearRatProf3 1 num0_s den0_s R = 0) : clearRatProf3 1 num0_m den0_m R = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (mul_ne_zero (mul_ne_zero hM1A_ne hm1A_ne) hm3A_ne) fun a ha ↦ ?_
    rw [map_mul, map_mul] at ha
    have hM1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hm1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hm3a := (mul_ne_zero_iff.mp ha).2
    have hden_s : ∀ v : NonTop4, eval a (den0_s v) ≠ 0 := by
      intro v; dsimp only [den0_s]; split_ifs <;> simp [hM1a, hm3a]
    have hden_m : ∀ v : NonTop4, eval a (den0_m v) ≠ 0 := by
      intro v; dsimp only [den0_m]; split_ifs <;> simp [hm1a, hm3a]
    have hrat_eq : -eval a M1B / eval a M1A = -eval a m1B / eval a m1A := by
      have h1 := congrArg (MvPolynomial.eval a ∘ rename (pi13Base ∘ lowerInitSub 1)) hM13_ratio
      simp only [comp_apply, map_mul] at h1
      rw [div_eq_div_iff hM1a hm1a]; dsimp only [M1A, M1B, m1A, m1B]; linear_combination h1
    have hev := congrArg (MvPolynomial.eval a) hcs
    rw [map_zero, eval_clearRatProf3 1 num0_s den0_s hR a hden_s] at hev
    have h0 := (mul_eq_zero.mp hev).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden_s v))
    rw [eval_clearRatProf3 1 num0_m den0_m hR a hden_m]
    have hpeq : (fun v ↦ eval a (num0_m v) / eval a (den0_m v)) =
        (fun v ↦ eval a (num0_s v) / eval a (den0_s v)) := by
      funext v; dsimp only [num0_m, den0_m, num0_s, den0_s]
      split_ifs
      · simp only [map_neg]; exact hrat_eq.symm
      · rfl
      · rfl
    rw [hpeq, h0, mul_zero]
  have hcl_mA := hcl_m (topASub P) hAdeg hcl_sA
  have hcl_mB := hcl_m (topBSub P) hBdeg hcl_sB
  let map1 : NonTop4 → NonTop4 := fun v ↦
    if v = w1Sub 0 then bSub
    else if v = w2Sub 0 1 (by decide) then w1Sub 1
    else if v = w2Sub 0 2 (by decide) then w1Sub 2
    else if v = w2Sub 0 3 (by decide) then w1Sub 3
    else v
  let map2 : NonTop4 → NonTop4 := fun v ↦
    if v = w1Sub 0 then bSub
    else if v = w2Sub 0 1 (by decide) then w1Sub 0
    else if v = w2Sub 0 2 (by decide) then w1Sub 1
    else if v = w2Sub 0 3 (by decide) then w1Sub 3
    else v
  have hlocus_u (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
      (hcm : clearRatProf3 1 num0_m den0_m R = 0) :
      ∀ (gp : NonTop4 → K) (u : K),
        eval (update (gp ∘ map1) (w1Sub 2) u) mA ≠ 0 →
        eval (update (gp ∘ map2) (w1Sub 2) u) mA ≠ 0 →
        eval (update (update gp (w3Sub 0) (-eval (update (gp ∘ map1) (w1Sub 2) u) mB /
              eval (update (gp ∘ map1) (w1Sub 2) u) mA))
            (w3Sub 2) (-eval (update (gp ∘ map2) (w1Sub 2) u) mB /
              eval (update (gp ∘ map2) (w1Sub 2) u) mA)) R = 0 := by
    intro gp u h1u h2u
    let a : InitialData 4 K := fun w ↦
      if w = w1Init 2 then u
      else if hw : ∃ v : NonTop4, inclPi13U0 v = w then gp (Classical.choose hw) else 0
    have ha_u : a (w1Init 2) = u := by simp [a]
    have ha_incl (v : NonTop4) : a (inclPi13U0 v) = gp v := by
      have hne : inclPi13U0 v ≠ w1Init 2 := (by decide : ∀ v : NonTop4, inclPi13U0 v ≠ w1Init 2) v
      have hex : ∃ v' : NonTop4, inclPi13U0 v' = inclPi13U0 v := ⟨v, rfl⟩
      dsimp only [a]; rw [if_neg hne, dif_pos hex]
      exact congrArg gp (inclPi13U0_injective (Classical.choose_spec hex))
    have hm1_ev (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
        eval a (rename (pi13Base ∘ lowerInitSub 1) (rename tripleCollapse F)) =
          eval (update (gp ∘ map1) (w1Sub 2) u) F := by
      rw [rename_rename, eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hmem := hF hv
      simp only [fiveSurvivingVars, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply, comp_apply,
          show pi13Base (lowerInitSub 1 (tripleCollapse (w1Sub 0))) = inclPi13U0 bSub by decide, ha_incl]; rfl
      · rw [update_self, comp_apply, comp_apply, comp_apply,
          show pi13Base (lowerInitSub 1 (tripleCollapse (w1Sub 2))) = w1Init 2 by decide, ha_u]
      · rw [update_of_ne (by decide), comp_apply, comp_apply, comp_apply,
          show pi13Base (lowerInitSub 1 (tripleCollapse (w2Sub 0 1 (by decide)))) = inclPi13U0 (w1Sub 1) by decide,
          ha_incl]; rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply, comp_apply,
          show pi13Base (lowerInitSub 1 (tripleCollapse (w2Sub 0 2 (by decide)))) = inclPi13U0 (w1Sub 2) by decide,
          ha_incl]; rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply, comp_apply,
          show pi13Base (lowerInitSub 1 (tripleCollapse (w2Sub 0 3 (by decide)))) = inclPi13U0 (w1Sub 3) by decide,
          ha_incl]; rfl
    have hm3_ev (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
        eval a (rename (pi13Base ∘ lowerInitSub 3) F) = eval (update (gp ∘ map2) (w1Sub 2) u) F := by
      rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
      have hmem := hF hv
      simp only [fiveSurvivingVars, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi13Base (lowerInitSub 3 (w1Sub 0)) = inclPi13U0 bSub by decide, ha_incl]; rfl
      · rw [update_self, comp_apply, comp_apply,
          show pi13Base (lowerInitSub 3 (w1Sub 2)) = w1Init 2 by decide, ha_u]
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi13Base (lowerInitSub 3 (w2Sub 0 1 (by decide))) = inclPi13U0 (w1Sub 0) by decide, ha_incl]; rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi13Base (lowerInitSub 3 (w2Sub 0 2 (by decide))) = inclPi13U0 (w1Sub 1) by decide, ha_incl]; rfl
      · rw [update_of_ne (by decide), comp_apply, comp_apply,
          show pi13Base (lowerInitSub 3 (w2Sub 0 3 (by decide))) = inclPi13U0 (w1Sub 3) by decide, ha_incl]; rfl
    have hden_m : ∀ v : NonTop4, eval a (den0_m v) ≠ 0 := by
      intro v; dsimp only [den0_m]; split_ifs
      · rwa [hm1_ev mA hmA_sub]
      · rwa [hm3_ev mA hmA_sub]
      · simp
    have hev := congrArg (MvPolynomial.eval a) hcm
    rw [map_zero, eval_clearRatProf3 1 num0_m den0_m hR a hden_m] at hev
    have h0 := (mul_eq_zero.mp hev).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden_m v))
    rw [← h0]
    refine eval_eq_of_eq_on_vars fun v _ ↦ ?_
    by_cases hv2 : v = w3Sub 2
    · subst hv2; dsimp only [num0_m, den0_m, m3A, m3B]
      simp only [update_self, (by decide : w3Sub 2 ≠ w3Sub 0), ↓reduceIte, map_neg,
        hm3_ev mA hmA_sub, hm3_ev mB hmB_sub]
    · by_cases hv0 : v = w3Sub 0
      · subst hv0; dsimp only [num0_m, den0_m, m1A, m1B]
        simp only [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), update_self, ↓reduceIte, map_neg,
          hm1_ev mA hmA_sub, hm1_ev mB hmB_sub]
      · dsimp only [num0_m, den0_m]
        simp only [update_of_ne hv2, update_of_ne hv0, hv0, hv2, ↓reduceIte, eval_X, map_one,
          div_one, ha_incl]
  have hno_u2 : w1Sub 2 ∉ mA.vars ∧ w1Sub 2 ∉ mB.vars :=
    notMem_vars_u2_of_two_slot_locus h hmA_ne hm_cop hmA_sub hmB_sub hm_deg (w3Sub 0) (w3Sub 2)
      (by decide) map1 map2
      (fun x hx y hy hxy ↦ by
        rw [Finset.mem_coe] at hx hy; dsimp only [map1] at hxy; revert x hx y hy hxy; decide)
      (fun x hx y hy hxy ↦ by
        rw [Finset.mem_coe] at hx hy; dsimp only [map2] at hxy; revert x hx y hy hxy; decide)
      (by dsimp only [map1]; decide) (by dsimp only [map2]; decide)
      fun gp u h1 h2 ↦ ⟨hlocus_u (topASub P) hAdeg hcl_mA gp u h1 h2,
        hlocus_u (topBSub P) hBdeg hcl_mB gp u h1 h2⟩
  refine ⟨hno_u2, fun gp h1 h2 ↦ ?_⟩
  have h1' : eval (update (gp ∘ map1) (w1Sub 2) 0) mA ≠ 0 := by
    rwa [eval_update_of_notMem_vars hno_u2.1]
  have h2' : eval (update (gp ∘ map2) (w1Sub 2) 0) mA ≠ 0 := by
    rwa [eval_update_of_notMem_vars hno_u2.1]
  have hA := hlocus_u (topASub P) hAdeg hcl_mA gp 0 h1' h2'
  have hB := hlocus_u (topBSub P) hBdeg hcl_mB gp 0 h1' h2'
  rw [eval_update_of_notMem_vars hno_u2.1, eval_update_of_notMem_vars hno_u2.2,
    eval_update_of_notMem_vars hno_u2.1, eval_update_of_notMem_vars hno_u2.2] at hA hB
  exact ⟨hA, hB⟩

end LeafBetaH2Pi13Engine

end

end IntegrableSystems.BHCC.GlobalO1LevelInf



