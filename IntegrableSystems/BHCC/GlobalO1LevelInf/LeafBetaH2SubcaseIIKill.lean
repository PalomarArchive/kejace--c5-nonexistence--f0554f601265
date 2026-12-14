module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2Pi13Engine

/-!
# Complete Pure-Kernel Kill of `GapLeafBetaClassAncSubcaseIINarrow K` and `GapLeafBetaClassAnc K`

This module closes all four surviving cases of `classAnc_subcaseII_four_case_dichotomy`
over ANY infinite field `K` of arbitrary characteristic (`[Field K] [Infinite K]`), using
`pi23_branch1A_locus_of_w02_or_w03_alive`, `pi13_branch1A_locus_of_alive`,
`classAnc_h13_lambdaPrime_factor`, `classAnc_h12_lambdaPrime_factor`, and the already
kernel-checked `h13Alive_y2` and `h12Alive_y3`:

* **Case 1 (`mA|_D · β(w₀₁) = mB|_D · α(w₀₁)`):** `w₀₁` is alive in `(M13A, M13B)` →
  `π₁₃(μ)` gives `u₂ ∉ vars(mA, mB)` and `A = B = 0` on `{y₀ = μ(u₁), y₂ = μ(u₀)}` →
  restricting to `T₀` kills `CA`, contradicting `rename diagCollapse CA ≠ 0`.
* **Case 2 (`mA|_D · β(w₀₂) = mB|_D · α(w₀₂)`):** `w₀₂` is alive in `(MA, MB)` →
  `π₁₃(μ)` gives `u₂ ∉ vars(mA, mB)` and `A = B = 0` on `{y₀ = μ(u₂), y₂ = μ(u₁)}` →
  combined with `Λ₁₃` (`y₀ = y₂ = μ(u₁)`) on `H₁₃`, `(A, B)` vanish for ALL `y₀` on
  `H₁₃ ∩ {y₂ = μ(u₁)}` → `W_{y₂} = 0` on `H₁₃`, contradicting `h13Alive_y2`.
* **Case 3 (`mA|_D · β(w₀₃) = mB|_D · α(w₀₃)`):** `w₀₃` is alive in `(MA, MB)` →
  BOTH `π₂₃(μ)` and `π₁₃(μ)` give `u₂ ∉ vars(mA, mB)` and `A = B = 0` on
  `{y₀ = y₁ = μ(u₃)}` and `{y₀ = y₂ = μ(u₃)}` → `Q₁(u₃, y₁) Q₂(u₃, y₂)` divides
  `clearOneSlot id y₀ α(u₃) β(u₃) (A, B)` with quotient `(K_A, K_B)` independent of `u₃`
  (by `deg_{u₃} ≤ 2` vs `deg_{u₃}(Q₁ Q₂) = 2`) → `rename h12Collapse K = rename tripleCollapse K
  = Q₃(u₁, y₃) C` → on `H₁₂ ∩ {y₃ = μ(u₁)}`, `(A, B)` vanish at both `y₀ = μ(u₃)` and
  `y₀ = μ(u₁)` → `W_{y₃} = 0` on `H₁₂`, contradicting `h12Alive_y3`.
* **Case 4 (3-block cross-ratio):** `π₂₃(μ)` gives `u₂ ∉ vars(mA, mB)` and `J_F^{(23)}` →
  restricting to `H₁₂` sends `map1` onto `B₃` (`y₀ = μ(u₁)`) and `map2` injectively via
  `phiH12Map2Equiv` → coprime `(qA, qB)` give `(qA * X y₁ + qB) ∣ (M12A, M12B)` →
  `rename diagCollapse` kills `qA, qB` (by Case 4 diagonal vanishing), hence kills
  `rename diagCollapse (M12A, M12B) = Q₁|_D Q₂|_D (CA|_D, CB|_D)`, contradicting `hCD_ne`.

Main exports (pure kernel `[propext, Classical.choice, Quot.sound]`, arbitrary characteristic):
* `gapLeafBetaClassAncSubcaseIINarrow [Infinite K] : GapLeafBetaClassAncSubcaseIINarrow K`
* `gapLeafBetaClassAncSubcaseII [Infinite K] : GapLeafBetaClassAncSubcaseII K`
* `gapLeafBetaClassAncNarrow [Infinite K] : GapLeafBetaClassAncNarrow K`
* `gapLeafBetaClassAnc [Infinite K] : GapLeafBetaClassAnc K`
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

section LeafBetaH2SubcaseIIKill

variable {K : Type*} [Field K]

/-! ## 1. Auxiliary variable abbreviations, equivalences, and algebraic helpers -/

private abbrev wW : NonTop4 := w2Sub 1 2 (by decide)
private abbrev w01 : NonTop4 := w2Sub 0 1 (by decide)
private abbrev w02 : NonTop4 := w2Sub 0 2 (by decide)
private abbrev w03 : NonTop4 := w2Sub 0 3 (by decide)

private abbrev swapW12W03Equiv : NonTop4 ≃ NonTop4 := Equiv.swap wW w03
private abbrev shiftToU0Equiv : NonTop4 ≃ NonTop4 := Equiv.swap wW (w1Sub 0)
private abbrev shiftToU2Equiv : NonTop4 ≃ NonTop4 := Equiv.swap wW (w1Sub 2)
private abbrev shiftToU3Equiv : NonTop4 ≃ NonTop4 := Equiv.swap wW (w1Sub 3)

private def collB3Map (v : NonTop4) : NonTop4 :=
  if v = w02 then w01 else v

private def phiH12Map1 (v : NonTop4) : NonTop4 :=
  if v = w1Sub 0 then bSub
  else if v = w01 then w1Sub 1
  else if v = w02 then w1Sub 1
  else if v = w03 then w1Sub 3
  else v

private def phiH12Map2Fun (v : NonTop4) : NonTop4 :=
  if v = w1Sub 0 then bSub
  else if v = w01 then w1Sub 0
  else if v = bSub then w01
  else if v = w02 then w1Sub 1
  else if v = w1Sub 1 then w02
  else if v = w03 then w1Sub 3
  else if v = w1Sub 3 then w03
  else v

private def phiH12Map2Inv (v : NonTop4) : NonTop4 :=
  if v = bSub then w1Sub 0
  else if v = w1Sub 0 then w01
  else if v = w01 then bSub
  else if v = w1Sub 1 then w02
  else if v = w02 then w1Sub 1
  else if v = w1Sub 3 then w03
  else if v = w03 then w1Sub 3
  else v

private def phiH12Map2Equiv : NonTop4 ≃ NonTop4 where
  toFun := phiH12Map2Fun
  invFun := phiH12Map2Inv
  left_inv := by decide
  right_inv := by decide

private theorem degreeOf_eq_zero_iff'' {σ : Type*} [DecidableEq σ] (v : σ)
    (F : MvPolynomial σ K) : F.degreeOf v = 0 ↔ v ∉ F.vars := by
  simpa [not_not] using (mem_vars_iff_degreeOf_ne_zero (p := F) (i := v)).not.symm

private theorem degreeOf_pderiv_le'' {σ : Type*} [DecidableEq σ] (u v : σ)
    (F : MvPolynomial σ K) : (pderiv u F).degreeOf v ≤ F.degreeOf v := by
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have h1 := mem_support_iff.mp hm
  rw [coeff_pderiv] at h1
  have hmem : m + Finsupp.single u 1 ∈ F.support :=
    mem_support_iff.mpr fun h0 ↦ h1 (by rw [h0, zero_mul])
  have hle : (m + (Finsupp.single u 1 : σ →₀ ℕ)) v ≤ F.degreeOf v := monomial_le_degreeOf v hmem
  have : m v ≤ (m + (Finsupp.single u 1 : σ →₀ ℕ)) v := by
    rw [Finsupp.add_apply]; exact Nat.le_add_right _ _
  exact this.trans hle

private theorem degreeOf_evalZeroVar_le''' {σ : Type*} [DecidableEq σ] (w₀ v : σ)
    (F : MvPolynomial σ K) :
    (aeval (fun w ↦ if w = w₀ then (0 : MvPolynomial σ K) else X w) F).degreeOf v ≤ F.degreeOf v := by
  by_cases hvw : v = w₀
  · subst hvw
    have h0 : (aeval (fun w ↦ if w = v then (0 : MvPolynomial σ K) else X w) F).degreeOf v = 0 :=
      (degreeOf_eq_zero_iff'' v _).mpr (notMem_vars_evalZeroVar v F)
    omega
  · rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hc := mem_support_iff.mp hm
    rw [F.as_sum, map_sum, coeff_sum] at hc
    obtain ⟨d, hd, hdm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have hdm' : d = m := by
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
          Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdw) (by simp [zero_pow hdw])
        rw [h0, mul_zero, MvPolynomial.coeff_zero] at hdm
        exact absurd rfl hdm
    rw [← hdm']; exact monomial_le_degreeOf v hd

private theorem pderiv_rename_unique4 {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} {v : σ} (hf : ∀ x, f x = f v ↔ x = v) (F : MvPolynomial σ K) :
    pderiv (f v) (rename f F) = rename f (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, rename_X, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, rename_X, hp]
    by_cases huv : u = v
    · subst huv; simp [pderiv_X_self]
    · have hne : f u ≠ f v := fun h ↦ huv ((hf u).mp h)
      simp [pderiv_X_of_ne huv, pderiv_X_of_ne hne]

private theorem vars_subset_of_coprime_mul_eq {σ : Type*} [DecidableEq σ]
    {mA mB α₁ β₁ : MvPolynomial σ K} (hmA : mA ≠ 0) (hα₁ : α₁ ≠ 0)
    (hcop : ∀ q, q ∣ mA → q ∣ mB → IsUnit q) (hrel : mA * β₁ = mB * α₁) :
    mA.vars ⊆ α₁.vars := by
  intro v hv
  by_contra hnot
  obtain ⟨q, hq_irr, hqmA, hqv⟩ := exists_irred_dvd_mem_vars hmA hv
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  have hq_dvd : q ∣ mB * α₁ := hrel ▸ dvd_mul_of_dvd_left hqmA _
  have hq_not_α : ¬ q ∣ α₁ := fun hqα ↦ notMem_vars_of_dvd hα₁ hqα hnot hqv
  exact hq_irr.not_isUnit (hcop q hqmA ((hq_prime.dvd_or_dvd hq_dvd).resolve_right hq_not_α))

/-- A polynomial of degree `≤ 1` in `v` that vanishes at two distinct values `r₁ ≠ r₂` of `v`
vanishes for every value of `v`. -/
private theorem eval_eq_zero_of_two_roots_deg_le_one [Infinite K] {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {v : σ} (hF : F.degreeOf v ≤ 1)
    {g : σ → K} {r₁ r₂ : K} (hne : r₁ ≠ r₂)
    (h1 : eval (update g v r₁) F = 0) (h2 : eval (update g v r₂) F = 0) :
    eval g F = 0 := by
  have hd : F = evalZeroVar v F + X v * pderiv v F := eq_add_X_mul_pderiv_of_degreeOf_le_one hF
  have he (x : K) : eval (update g v x) F =
      eval g (evalZeroVar v F) + x * eval g (pderiv v F) := by
    have h := congrArg (MvPolynomial.eval (update g v x)) hd
    rw [map_add, map_mul, eval_X, update_self,
      eval_update_of_notMem_vars (notMem_vars_evalZeroVar v F),
      eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hF)] at h
    exact h
  have hr1 : eval g (evalZeroVar v F) + r₁ * eval g (pderiv v F) = 0 := (he r₁).symm.trans h1
  have hr2 : eval g (evalZeroVar v F) + r₂ * eval g (pderiv v F) = 0 := (he r₂).symm.trans h2
  have hb : eval g (pderiv v F) = 0 :=
    (mul_eq_zero.mp (show (r₁ - r₂) * eval g (pderiv v F) = 0 by linear_combination hr1 - hr2)).resolve_left
      (sub_ne_zero.mpr hne)
  have ha : eval g (evalZeroVar v F) = 0 := by linear_combination hr1 - r₁ * hb
  have hg := congrArg (MvPolynomial.eval g) hd
  rw [map_add, map_mul, eval_X, ha, hb, mul_zero, add_zero] at hg
  exact hg

/-- The Wronskian of a coprime nonconstant linear Möbius pair `(rename sw α, rename sw β)`
with respect to `sw wW` is nonzero. -/
private theorem wron_mobius_ne_zero [Infinite K]
    {α β : MvPolynomial NonTop4 K} (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({wW} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({wW} : Finset NonTop4))
    (hα_W : α.degreeOf wW ≤ 1) (hβ_W : β.degreeOf wW ≤ 1)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (sw : NonTop4 ≃ NonTop4) :
    pderiv (sw wW) (rename sw α) * rename sw β -
      rename sw α * pderiv (sw wW) (rename sw β) ≠ 0 := by
  intro h0
  have hαw_ne : rename sw α ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ sw.injective)).mpr hα
  have hcopw := coprime_rename_of_equiv sw hcop
  have hαw_d : (rename sw α).degreeOf (sw wW) ≤ 1 :=
    (degreeOf_rename_le_of_unique_preimage sw α wW (fun x hx ↦ sw.injective hx)).trans hα_W
  have hβw_d : (rename sw β).degreeOf (sw wW) ≤ 1 :=
    (degreeOf_rename_le_of_unique_preimage sw β wW (fun x hx ↦ sw.injective hx)).trans hβ_W
  obtain ⟨hnα, hnβ⟩ := notMem_vars_of_coprime_wron_zero hαw_ne hcopw hαw_d hβw_d
    (by linear_combination -h0)
  have hnotW_α : wW ∉ α.vars := fun hw ↦ hnα ((mem_vars_rename_of_injective sw.injective α wW).mpr hw)
  have hnotW_β : wW ∉ β.vars := fun hw ↦ hnβ ((mem_vars_rename_of_injective sw.injective β wW).mpr hw)
  rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact hnotW_α (Finset.mem_singleton.mp (hα_subW hv) ▸ hv)
  · exact hnotW_β (Finset.mem_singleton.mp (hβ_subW hv) ▸ hv)

/-- If `mA_D ≠ 0` satisfies `mA_D · βw = mB_D · αw` where `(αw, βw) = rename sw (α, β)` is
a nonconstant Möbius pair in `w = sw wW`, then `w` is alive in `(mA_D, mB_D)`. -/
private theorem wron_ne_zero_of_mobius_rel [Infinite K]
    {α β mA_D mB_D : MvPolynomial NonTop4 K} (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({wW} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({wW} : Finset NonTop4))
    (hα_W : α.degreeOf wW ≤ 1) (hβ_W : β.degreeOf wW ≤ 1)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (sw : NonTop4 ≃ NonTop4) (hmA_ne : mA_D ≠ 0)
    (hrel : mA_D * rename sw β = mB_D * rename sw α) :
    pderiv (sw wW) mA_D * mB_D - mA_D * pderiv (sw wW) mB_D ≠ 0 := by
  intro hW0
  set w := sw wW
  set αw := rename sw α
  set βw := rename sw β
  have hpd := congrArg (pderiv w) hrel
  rw [Derivation.leibniz, Derivation.leibniz] at hpd
  simp only [smul_eq_mul] at hpd
  have hmul : mA_D ^ 2 * (pderiv w αw * βw - αw * pderiv w βw) = 0 := by
    linear_combination -mA_D * αw * hpd + αw ^ 2 * hW0 +
      (mA_D * pderiv w αw + αw * pderiv w mA_D) * hrel
  exact wron_mobius_ne_zero hα hcop hα_subW hβ_subW hα_W hβ_W hnc sw
    ((mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hmA_ne))

/-- Nonconstant Möbius function `t ↦ -β(t)/α(t)` is injective where `α(t) ≠ 0`. -/
private theorem mobius_val_ne_of_ne [Infinite K]
    {α β : MvPolynomial NonTop4 K} (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({wW} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({wW} : Finset NonTop4))
    (hα_W : α.degreeOf wW ≤ 1) (hβ_W : β.degreeOf wW ≤ 1)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    {t₁ t₂ : K} (hne : t₁ ≠ t₂)
    (h1 : eval (fun _ ↦ t₁) α ≠ 0) (h2 : eval (fun _ ↦ t₂) α ≠ 0) :
    -eval (fun _ ↦ t₁) β / eval (fun _ ↦ t₁) α ≠
      -eval (fun _ ↦ t₂) β / eval (fun _ ↦ t₂) α := by
  have hlin (F : MvPolynomial NonTop4 K) (hsub : F.vars ⊆ ({wW} : Finset NonTop4))
      (hdeg : F.degreeOf wW ≤ 1) : ∃ p q : K, F = C p * X wW + C q := by
    have hdecomp : F = evalZeroVar wW F + X wW * pderiv wW F :=
      eq_add_X_mul_pderiv_of_degreeOf_le_one hdeg
    have hp_empty : (pderiv wW F).vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have hv' : v ∈ F.vars := vars_pderiv_subset wW F hv
      have hvw : v = wW := Finset.mem_singleton.mp (hsub hv')
      exact notMem_vars_pderiv_of_degreeOf_le_one hdeg (hvw ▸ hv)
    have hq_empty : (evalZeroVar wW F).vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have hvw : v = wW := Finset.mem_singleton.mp (hsub (by
        have hle : (evalZeroVar wW F).degreeOf v ≤ F.degreeOf v := degreeOf_evalZeroVar_le''' wW v F
        have hpos : (evalZeroVar wW F).degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
        exact mem_vars_iff_degreeOf_ne_zero.mpr (by omega)))
      exact notMem_vars_evalZeroVar wW F (hvw ▸ hv)
    obtain ⟨p, hp⟩ := exists_C_of_vars_empty hp_empty
    obtain ⟨q, hq⟩ := exists_C_of_vars_empty hq_empty
    exact ⟨p, q, by rw [hdecomp, hp, hq]; ring⟩
  obtain ⟨p, q, hα_eq⟩ := hlin α hα_subW hα_W
  obtain ⟨r, s, hβ_eq⟩ := hlin β hβ_subW hβ_W
  have hdet : p * s - q * r ≠ 0 := by
    have hW := wron_mobius_ne_zero hα hcop hα_subW hβ_subW hα_W hβ_W hnc (Equiv.refl NonTop4)
    simp only [Equiv.coe_refl, Equiv.refl_apply, rename_id, AlgHom.id_apply] at hW
    rw [hα_eq, hβ_eq] at hW
    have hpd (a b : K) : pderiv wW (C a * X wW + C b : MvPolynomial NonTop4 K) = C a := by
      rw [map_add, Derivation.leibniz, pderiv_C, pderiv_C, pderiv_X_self]
      simp [smul_eq_mul]
    rw [hpd p q, hpd r s] at hW
    intro h0; apply hW
    have : C p * (C r * X wW + C s) - (C p * X wW + C q) * C r = C (p * s - q * r) := by
      rw [map_sub, map_mul, map_mul]; ring
    rw [this, h0, map_zero]
  intro heq
  rw [div_eq_div_iff h1 h2] at heq
  rw [hα_eq, hβ_eq] at heq
  simp only [map_add, map_mul, eval_C, eval_X] at heq
  have hmul : (p * s - q * r) * (t₁ - t₂) = 0 := by linear_combination heq
  exact sub_ne_zero.mpr hne ((mul_eq_zero.mp hmul).resolve_left hdet)

/-- If `clearOneSlot coll σ α₀ β₀` kills both `topASub P` and `topBSub P` (where `coll` fixes
`σ` uniquely and `σ ∉ α₀.vars, β₀.vars`), then `rename coll (wronskianSub P σ) = 0`. -/
private theorem wronskian_rename_eq_zero_of_clearOneSlot_pair [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    {coll : NonTop4 → NonTop4} {σ : NonTop4}
    (hfix : coll σ = σ) (huniq : ∀ x, coll x = σ ↔ x = σ)
    {α₀ β₀ : MvPolynomial NonTop4 K} (hα₀_ne : α₀ ≠ 0)
    (hclA : clearOneSlot coll σ α₀ β₀ (topASub P) = 0)
    (hclB : clearOneSlot coll σ α₀ β₀ (topBSub P) = 0) :
    rename coll (wronskianSub P σ) = 0 := by
  have hMA_P := h.multiAffine
  have hAdeg : (topASub P).degreeOf σ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le'' top4V w P).trans (hMA_P w)) σ
  have hBdeg : (topBSub P).degreeOf σ ≤ 1 := degreeOf_restrictNonTop_le hMA_P σ
  set Ac := rename coll (topASub P)
  set Bc := rename coll (topBSub P)
  have hAc_deg : Ac.degreeOf σ ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage coll (topASub P) σ
      (fun x hx ↦ (huniq x).mp (hx.trans hfix))
    rw [hfix] at h1; exact h1.trans hAdeg
  have hBc_deg : Bc.degreeOf σ ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage coll (topBSub P) σ
      (fun x hx ↦ (huniq x).mp (hx.trans hfix))
    rw [hfix] at h1; exact h1.trans hBdeg
  have hW_eq : rename coll (wronskianSub P σ) = pderiv σ Ac * Bc - Ac * pderiv σ Bc := by
    unfold wronskianSub
    rw [map_sub, map_mul, map_mul]
    have hu : ∀ x, coll x = coll σ ↔ x = σ := fun x ↦ by rw [hfix]; exact huniq x
    rw [← pderiv_rename_unique4 hu (topASub P), ← pderiv_rename_unique4 hu (topBSub P), hfix]
  rw [hW_eq]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα₀_ne fun g hg ↦ ?_
  set r := -eval g β₀ / eval g α₀
  have hupd_comp (x : NonTop4) : update (g ∘ coll) σ r x = (update g σ r ∘ coll) x := by
    by_cases hx : x = σ
    · subst hx; simp [comp_apply, hfix]
    · have hne : coll x ≠ σ := fun h' ↦ hx ((huniq x).mp h')
      simp [comp_apply, update_of_ne hx, update_of_ne hne]
  have hvan (R : MvPolynomial NonTop4 K) (hR : R.degreeOf σ ≤ 1)
      (hcl : clearOneSlot coll σ α₀ β₀ R = 0) :
      eval (update g σ r) (rename coll R) = 0 := by
    have hev := congrArg (MvPolynomial.eval g) hcl
    rw [map_zero, eval_clearOneSlot coll σ α₀ β₀ hR g hg] at hev
    rw [eval_rename]
    have h0 := (mul_eq_zero.mp hev).resolve_left hg
    rwa [show update (g ∘ coll) σ r = update g σ r ∘ coll from funext hupd_comp] at h0
  have hA0 := hvan (topASub P) hAdeg hclA
  have hB0 := hvan (topBSub P) hBdeg hclB
  have hlin_ev (F : MvPolynomial NonTop4 K) (hFd : F.degreeOf σ ≤ 1)
      (hFr : eval (update g σ r) F = 0) :
      eval g F = (g σ - r) * eval g (pderiv σ F) := by
    have hd : F = evalZeroVar σ F + X σ * pderiv σ F := eq_add_X_mul_pderiv_of_degreeOf_le_one hFd
    have h1 := congrArg (MvPolynomial.eval g) hd
    have h2 := congrArg (MvPolynomial.eval (update g σ r)) hd
    rw [hFr, map_add, map_mul, eval_X, update_self,
      eval_update_of_notMem_vars (notMem_vars_evalZeroVar σ F),
      eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hFd)] at h2
    rw [map_add, map_mul, eval_X] at h1
    linear_combination h1 - h2
  have hAe := hlin_ev Ac hAc_deg hA0
  have hBe := hlin_ev Bc hBc_deg hB0
  rw [map_sub, map_mul, map_mul, hAe, hBe]; ring

/-- Helper: if `F.vars ⊆ fiveSurvivingVars` and `w1Sub 2 ∉ F.vars`, then `rename diagCollapse F = F`. -/
private theorem rename_diagCollapse_eq_self_of_notMem_u2 {F : MvPolynomial NonTop4 K}
    (hsub : F.vars ⊆ fiveSurvivingVars) (hno2 : w1Sub 2 ∉ F.vars) :
    rename diagCollapse F = F := by
  have h1 : rename diagCollapse F = rename id F :=
    rename_eq_of_eq_on_vars fun v hv ↦
      (by decide : ∀ v ∈ fiveSurvivingVars, v ≠ w1Sub 2 → diagCollapse v = v) v
        (hsub hv) (fun e ↦ hno2 (e ▸ hv))
  rwa [rename_id, AlgHom.id_apply] at h1

/-! ## 2. Closing `GapLeafBetaClassAncSubcaseIINarrow K` and `GapLeafBetaClassAnc K` -/

set_option maxHeartbeats 3200000 in
/-- **Tag-free core kill of `GapLeafBetaClassAncSubcaseIINarrow`:**
identical to `gapLeafBetaClassAncSubcaseIINarrow` with the unused `LevelInfStratum5c`,
`¬ InRegimeI1`, `¬ VanishFourS1Blocks`, and `hy0` hypotheses omitted. -/
private theorem classAnc_subcaseIINarrow_false_core [Infinite K]
    (P : MvPolynomial (Vertex 4) K) (h : AllDegCandidate P)
    (hS α β : MvPolynomial NonTop4 K)
    (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q : MvPolynomial NonTop4 K, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hα_W : α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1)
    (hβ_W : β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hQ0_dvd : (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS)
    (hL23A : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0)
    (hL23B : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0)
    (hL13A : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0)
    (hL13B : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0)
    (hL12A : clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0)
    (hL12B : clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
      (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0)
    (CA CB MA MB : MvPolynomial NonTop4 K)
    (hCAB_ne : CA ≠ 0 ∨ CB ≠ 0)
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
    (hMAB_ne : MA ≠ 0 ∨ MB ≠ 0)
    (hMA_cl : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MA)
    (hMB_cl : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MB)
    (hMA_t0 : rename tripleCollapse MA =
      (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
      (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    (hMB_t0 : rename tripleCollapse MB =
      (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
      (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB)
    (hCD_ne : rename diagCollapse CA ≠ 0 ∨ rename diagCollapse CB ≠ 0)
    (hdead5 : MA ≠ 0 → ∀ v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4),
      pderiv v MA * MB - MA * pderiv v MB = 0)
    (hdead4 : ∀ v ∈ ({bSub, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide), w2Sub 2 3 (by decide)} :
        Finset NonTop4),
      pderiv v CA * CB - CA * pderiv v CB = 0)
    (h5var : MA ≠ 0 → ∃ g g' mA mB : MvPolynomial NonTop4 K,
      g ≠ 0 ∧ g' ≠ 0 ∧ mA ≠ 0 ∧
      MA = g * mA ∧ MB = g * mB ∧
      CA = g' * rename tripleCollapse mA ∧ CB = g' * rename tripleCollapse mB ∧
      (∀ q, q ∣ mA → q ∣ mB → IsUnit q) ∧
      mA.vars ⊆ fiveSurvivingVars ∧ mB.vars ⊆ fiveSurvivingVars ∧
      (∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1) ∧
      rename s1Collapse4 g' = 0 ∧ rename diagCollapse g' ≠ 0)
    (hS1 hS2 hS3 : MvPolynomial NonTop4 K)
    (hhS1 : hS1 ≠ 0)
    (hS1A : rename s1Collapse1 (topASub P) = hS1 * rename swapW12W02Equiv α)
    (hS1B : rename s1Collapse1 (topBSub P) = hS1 * rename swapW12W02Equiv β)
    (hhS2 : hS2 ≠ 0)
    (hS2A : rename s1Collapse2 (topASub P) = hS2 * rename swapW12W01Equiv α)
    (hS2B : rename s1Collapse2 (topBSub P) = hS2 * rename swapW12W01Equiv β)
    (hhS3 : hS3 ≠ 0)
    (hS3A : rename s1Collapse3 (topASub P) = hS3 * rename swapW12W01Equiv α)
    (hS3B : rename s1Collapse3 (topBSub P) = hS3 * rename swapW12W01Equiv β) :
    False := by
  have hMA_P := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le'' top4V w P).trans (hMA_P w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA_P v
  -- Obtain the 4-case dichotomy from Module 1
  obtain ⟨g, g', mA, mB, hMA_ne, hg_ne, hg'_ne, hmA_ne, hMA_gm, hMB_gm, hCA_f, hCB_f,
      hm_cop, hmA_sub, hmB_sub, hm_deg, hg'_s1, hg'_D, h4cases⟩ :=
    classAnc_subcaseII_four_case_dichotomy h hhS hα hcop hα_subW hβ_subW hα_W hβ_W hnc
      hAeq hBeq hQ0_dvd hCA_eq hCB_eq hMA_t0 hCD_ne h5var hS1A hS1B hS2A hS2B hS3A hS3B
  -- Obtain `M13` and `M12` factorizations from Module 2
  obtain ⟨M13A, M13B, _, _, _, _, hM13A_no3, hM13B_no3, hM13_deg, hM13A_cl, hM13B_cl,
      hM13A_t0, hM13B_t0⟩ :=
    classAnc_h13_lambdaPrime_factor h hα hcop hα_subW hβ_subW hL13A hL13B hCA_eq hCB_eq
  obtain ⟨M12A, M12B, _, _, _, _, _, _, hM12_deg, hM12A_cl, hM12B_cl, hM12A_t0, hM12B_t0⟩ :=
    classAnc_h12_lambdaPrime_factor h hα hcop hα_subW hβ_subW hL12A hL12B hCA_eq hCB_eq
  -- Common `α₀, β₀` on `T₀ / H₁₃ / H₁₂` and diagonal `α_D, β_D`
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  have hα₀_eq_13 : rename shiftS1ToH13 α = α₀ := by
    dsimp only [α₀]
    exact rename_eq_of_eq_on_vars fun v hv ↦ by
      rw [Finset.mem_singleton.mp (hα_subW hv)]; decide
  have hβ₀_eq_13 : rename shiftS1ToH13 β = β₀ := by
    dsimp only [β₀]
    exact rename_eq_of_eq_on_vars fun v hv ↦ by
      rw [Finset.mem_singleton.mp (hβ_subW hv)]; decide
  have hα₀_ne : α₀ ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hα₀_sub : α₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
  have hβ₀_sub : β₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    rw [Finset.mem_singleton.mp (hβ_subW hu)]; decide
  have hα₀_ev (gp : NonTop4 → K) : eval gp α₀ = eval (fun _ ↦ gp (w1Sub 1)) α := by
    dsimp only [α₀]; rw [eval_rename]
    refine eval_eq_of_eq_on_vars fun v hv ↦ by
      rw [Finset.mem_singleton.mp (hα_subW hv)]; simp [comp_apply]; rfl
  have hβ₀_ev (gp : NonTop4 → K) : eval gp β₀ = eval (fun _ ↦ gp (w1Sub 1)) β := by
    dsimp only [β₀]; rw [eval_rename]
    refine eval_eq_of_eq_on_vars fun v hv ↦ by
      rw [Finset.mem_singleton.mp (hβ_subW hv)]; simp [comp_apply]; rfl
  -- Helper: `Q_σ = A_v * X σ + B_v ≠ 0` whenever `σ ∉ A_v.vars, B_v.vars`
  have hQ_ne (A_v B_v : MvPolynomial NonTop4 K) (σ : NonTop4) (hA : A_v ≠ 0)
      (hAσ : σ ∉ A_v.vars) (hBσ : σ ∉ B_v.vars) : A_v * X σ + B_v ≠ 0 := by
    intro h0; have hpd := congrArg (pderiv σ) h0
    rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars hAσ, pderiv_eq_zero_of_notMem_vars hBσ] at hpd
    simp only [smul_eq_mul, mul_one, zero_mul, mul_zero, add_zero] at hpd
    exact hA hpd
  -- Diagonal `α_D, β_D`
  set α_D := rename diagCollapse α₀
  set β_D := rename diagCollapse β₀
  have hα_D_sub : α_D.vars ⊆ ({w1Sub 0} : Finset NonTop4) := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename diagCollapse α₀ hv)
    rw [Finset.mem_singleton.mp (hα₀_sub hu)]; decide
  have hβ_D_sub : β_D.vars ⊆ ({w1Sub 0} : Finset NonTop4) := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename diagCollapse β₀ hv)
    rw [Finset.mem_singleton.mp (hβ₀_sub hu)]; decide
  have hα_D_ne : α_D ≠ 0 := fun h0 ↦ hα₀_ne <| rename_eq_zero_of_injOn_vars hα₀_sub
    (fun x hx y hy _ ↦ (Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).trans
      (Finset.mem_singleton.mp (Finset.mem_coe.mp hy)).symm) h0
  have hQD_ne (σ : NonTop4) (hσ : σ ≠ w1Sub 0) : α_D * X σ + β_D ≠ 0 :=
    hQ_ne α_D β_D σ hα_D_ne (fun hm ↦ hσ (Finset.mem_singleton.mp (hα_D_sub hm)))
      (fun hm ↦ hσ (Finset.mem_singleton.mp (hβ_D_sub hm)))
  -- Helper for Cases 1–3: from `mA_D * βw = mB_D * αw`, deduce `mA_D ≠ 0`, `CA_D ≠ 0`, `M13A ≠ 0`
  have hnonzero_of_mobius (sw : NonTop4 ≃ NonTop4)
      (hrel : rename diagCollapse mA * rename sw β = rename diagCollapse mB * rename sw α) :
      rename diagCollapse mA ≠ 0 ∧ rename diagCollapse CA ≠ 0 ∧ M13A ≠ 0 := by
    have hαw_ne : rename sw α ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ sw.injective)).mpr hα
    have hmAD_ne : rename diagCollapse mA ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hrel
      have hmBD0 : rename diagCollapse mB = 0 :=
        (mul_eq_zero.mp hrel.symm).resolve_right hαw_ne
      have hCA_D0 : rename diagCollapse CA = 0 := by
        rw [hCA_f, map_mul, rename_rename,
          (funext (by decide) : diagCollapse ∘ tripleCollapse = diagCollapse), h0, mul_zero]
      have hCB_D0 : rename diagCollapse CB = 0 := by
        rw [hCB_f, map_mul, rename_rename,
          (funext (by decide) : diagCollapse ∘ tripleCollapse = diagCollapse), hmBD0, mul_zero]
      exact hCD_ne.elim (· hCA_D0) (· hCB_D0)
    have hCAD_ne : rename diagCollapse CA ≠ 0 := by
      rw [hCA_f, map_mul, rename_rename,
        (funext (by decide) : diagCollapse ∘ tripleCollapse = diagCollapse)]
      exact mul_ne_zero hg'_D hmAD_ne
    have hM13A_ne : M13A ≠ 0 := by
      intro h0
      have hd := congrArg (rename diagCollapse) hM13A_t0
      rw [rename_rename, (funext (by decide) : diagCollapse ∘ tripleCollapse = diagCollapse),
        h0, map_zero, map_mul, map_mul, map_add, map_add, map_mul, map_mul, rename_X, rename_X,
        (by decide : diagCollapse (w3Sub 1) = w3Sub 1),
        (by decide : diagCollapse (w3Sub 3) = w3Sub 3)] at hd
      exact mul_ne_zero (mul_ne_zero (hQD_ne _ (by decide)) (hQD_ne _ (by decide))) hCAD_ne hd.symm
    exact ⟨hmAD_ne, hCAD_ne, hM13A_ne⟩
  -- Helper for Cases 2–3: from `mA_D * βw = mB_D * αw` (`w = sw wW ∈ {w02, w03}`), `w` is alive in `(MA, MB)`
  have hMA_alive_of_mobius (sw : NonTop4 ≃ NonTop4) (hsw_w2 : Cube.weight (sw wW).1 = 2)
      (hmAD_ne : rename diagCollapse mA ≠ 0)
      (hrel : rename diagCollapse mA * rename sw β = rename diagCollapse mB * rename sw α) :
      pderiv (sw wW) MA * MB - MA * pderiv (sw wW) MB ≠ 0 := by
    intro h0
    have hmul : pderiv (sw wW) MA * MB - MA * pderiv (sw wW) MB =
        g ^ 2 * (pderiv (sw wW) mA * mB - mA * pderiv (sw wW) mB) := by
      rw [hMA_gm, hMB_gm, Derivation.leibniz, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [hmul] at h0
    have hWm0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hg_ne)
    have hD_uniq : ∀ x : NonTop4, diagCollapse x = diagCollapse (sw wW) ↔ x = sw wW := fun x ↦ by
      have hfix : diagCollapse (sw wW) = sw wW :=
        (by decide : ∀ v : NonTop4, Cube.weight v.1 = 2 → diagCollapse v = v) (sw wW) hsw_w2
      rw [hfix]
      exact ⟨fun hx ↦ (by decide : ∀ v : NonTop4, Cube.weight v.1 = 2 →
          ∀ x : NonTop4, diagCollapse x = v → x = v) (sw wW) hsw_w2 x hx,
        fun hx ↦ hx ▸ hfix⟩
    have hD_fix : diagCollapse (sw wW) = sw wW :=
      (by decide : ∀ v : NonTop4, Cube.weight v.1 = 2 → diagCollapse v = v) (sw wW) hsw_w2
    have hWD := congrArg (rename diagCollapse) hWm0
    rw [map_zero, map_sub, map_mul, map_mul,
      ← pderiv_rename_unique4 hD_uniq mA, ← pderiv_rename_unique4 hD_uniq mB, hD_fix] at hWD
    exact wron_ne_zero_of_mobius_rel hα hcop hα_subW hβ_subW hα_W hβ_W hnc sw hmAD_ne hrel hWD
  -- Helper: evaluate `rename sw (α, β)` at `gp` as `eval (fun _ ↦ gp (sw wW)) (α, β)`
  have hsw_ev (sw : NonTop4 ≃ NonTop4) (F : MvPolynomial NonTop4 K)
      (hsub : F.vars ⊆ ({wW} : Finset NonTop4)) (gp : NonTop4 → K) :
      eval gp (rename sw F) = eval (fun _ ↦ gp (sw wW)) F := by
    rw [eval_rename]
    refine eval_eq_of_eq_on_vars fun v hv ↦ by
      rw [Finset.mem_singleton.mp (hsub hv)]; rfl
  -- Now dispatch the 4 cases!
  rcases h4cases with hCase1 | hCase2 | hCase3 | hCase4
  · -- ========================================================================
    -- CASE 1: `mA|_D · β(w₀₁) = mB|_D · α(w₀₁)`
    -- ========================================================================
    obtain ⟨hmAD_ne, hCAD_ne, hM13A_ne⟩ := hnonzero_of_mobius swapW12W01Equiv hCase1
    -- `w₀₁` is alive in `(M13A, M13B)`
    have hw01_M13 : pderiv w01 M13A * M13B - M13A * pderiv w01 M13B ≠ 0 := by
      intro h0
      have hD_uniq : ∀ x : NonTop4, diagCollapse x = diagCollapse w01 ↔ x = w01 := by decide
      have hD_fix : diagCollapse w01 = w01 := by decide
      have hWD := congrArg (rename diagCollapse) h0
      rw [map_zero, map_sub, map_mul, map_mul,
        ← pderiv_rename_unique4 hD_uniq M13A, ← pderiv_rename_unique4 hD_uniq M13B, hD_fix] at hWD
      set G13 := (α_D * X (w3Sub 1) + β_D) * (α_D * X (w3Sub 3) + β_D) * rename diagCollapse g'
      have hG13_ne : G13 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (hQD_ne _ (by decide)) (hQD_ne _ (by decide))) hg'_D
      have hM13D_A : rename diagCollapse M13A = G13 * rename diagCollapse mA := by
        have h1 := congrArg (rename diagCollapse) hM13A_t0
        rw [rename_rename, (funext (by decide) : diagCollapse ∘ tripleCollapse = diagCollapse),
          hCA_f, map_mul, map_mul, map_mul, rename_rename,
          (funext (by decide) : diagCollapse ∘ tripleCollapse = diagCollapse),
          map_add, map_add, map_mul, map_mul, rename_X, rename_X,
          (by decide : diagCollapse (w3Sub 1) = w3Sub 1),
          (by decide : diagCollapse (w3Sub 3) = w3Sub 3)] at h1
        dsimp only [G13]; rw [h1]; ring
      have hM13D_B : rename diagCollapse M13B = G13 * rename diagCollapse mB := by
        have h1 := congrArg (rename diagCollapse) hM13B_t0
        rw [rename_rename, (funext (by decide) : diagCollapse ∘ tripleCollapse = diagCollapse),
          hCB_f, map_mul, map_mul, map_mul, rename_rename,
          (funext (by decide) : diagCollapse ∘ tripleCollapse = diagCollapse),
          map_add, map_add, map_mul, map_mul, rename_X, rename_X,
          (by decide : diagCollapse (w3Sub 1) = w3Sub 1),
          (by decide : diagCollapse (w3Sub 3) = w3Sub 3)] at h1
        dsimp only [G13]; rw [h1]; ring
      clear_value G13
      rw [hM13D_A, hM13D_B, Derivation.leibniz, Derivation.leibniz] at hWD
      simp only [smul_eq_mul] at hWD
      have hfact : G13 ^ 2 * (pderiv w01 (rename diagCollapse mA) * rename diagCollapse mB -
          rename diagCollapse mA * pderiv w01 (rename diagCollapse mB)) = 0 := by
        linear_combination hWD
      have hWm0 := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero 2 hG13_ne)
      have hsw_eq : swapW12W01Equiv wW = w01 := by decide
      exact wron_ne_zero_of_mobius_rel hα hcop hα_subW hβ_subW hα_W hβ_W hnc swapW12W01Equiv
        hmAD_ne hCase1 (hsw_eq.symm ▸ hWm0)
    -- Apply `pi13_branch1A_locus_of_alive` (left branch)
    obtain ⟨hno_u2, hlocus13⟩ := pi13_branch1A_locus_of_alive h hα hcop hα_subW hβ_subW hα_W hβ_W
      hnc hL13A hL13B hg_ne hg'_ne hmA_ne hMA_gm hMB_gm hCA_f hCB_f hm_cop hmA_sub hmB_sub hm_deg
      hMA_cl hMB_cl hM13A_ne ⟨hM13A_no3, hM13B_no3⟩ hM13_deg hM13A_cl hM13B_cl hM13A_t0 hM13B_t0
      (Or.inl (Or.inl hw01_M13))
    -- `rename diagCollapse (mA, mB) = (mA, mB)`, so `mA · β(w₀₁) = mB · α(w₀₁)` everywhere!
    have hmA_eq_D := rename_diagCollapse_eq_self_of_notMem_u2 hmA_sub hno_u2.1
    have hmB_eq_D := rename_diagCollapse_eq_self_of_notMem_u2 hmB_sub hno_u2.2
    rw [hmA_eq_D, hmB_eq_D] at hCase1
    have hmA_sub01 : mA.vars ⊆ ({w01} : Finset NonTop4) := by
      have hsub := vars_subset_of_coprime_mul_eq hmA_ne
        ((map_ne_zero_iff _ (rename_injective _ swapW12W01Equiv.injective)).mpr hα) hm_cop hCase1
      intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12W01Equiv α (hsub hv))
      rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
    -- `w3Sub 2 ∉ CA.vars` from `hCA_eq` (`deg_{y₂}(LHS) ≤ 1` vs `deg_{y₂}(Q₂) = 1`)
    have hCA_no2 : w3Sub 2 ∉ CA.vars := by
      have hQ1_ne : α₀ * X (w3Sub 1) + β₀ ≠ 0 :=
        hQ_ne α₀ β₀ (w3Sub 1) hα₀_ne (fun hm ↦ absurd (hα₀_sub hm) (by decide))
          (fun hm ↦ absurd (hβ₀_sub hm) (by decide))
      have hQ2_ne : α₀ * X (w3Sub 2) + β₀ ≠ 0 :=
        hQ_ne α₀ β₀ (w3Sub 2) hα₀_ne (fun hm ↦ absurd (hα₀_sub hm) (by decide))
          (fun hm ↦ absurd (hβ₀_sub hm) (by decide))
      have hQ3_ne : α₀ * X (w3Sub 3) + β₀ ≠ 0 :=
        hQ_ne α₀ β₀ (w3Sub 3) hα₀_ne (fun hm ↦ absurd (hα₀_sub hm) (by decide))
          (fun hm ↦ absurd (hβ₀_sub hm) (by decide))
      have hCA_ne : CA ≠ 0 := fun h0 ↦ hCAD_ne (by rw [h0, map_zero])
      have hdeg_lhs : (clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse (topASub P))).degreeOf (w3Sub 2) ≤ 1 := by
        unfold clearOneSlot
        simp only [rename_id, AlgHom.id_apply]
        have hα2 : α₀.degreeOf (w3Sub 2) = 0 :=
          (degreeOf_eq_zero_iff'' _ _).mpr fun hm ↦ absurd (hα₀_sub hm) (by decide)
        have hβ2 : β₀.degreeOf (w3Sub 2) = 0 :=
          (degreeOf_eq_zero_iff'' _ _).mpr fun hm ↦ absurd (hβ₀_sub hm) (by decide)
        have htr2 : (rename tripleCollapse (topASub P)).degreeOf (w3Sub 2) ≤ 1 := by
          have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse (topASub P) (w3Sub 2) (by decide)
          rw [(by decide : tripleCollapse (w3Sub 2) = w3Sub 2)] at h1
          exact h1.trans (hAdeg _)
        refine (degreeOf_sub_le (w3Sub 2) _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le (w3Sub 2) _ _).trans
            (by have := (degreeOf_evalZeroVar_le''' (w3Sub 0) (w3Sub 2) _).trans htr2; omega)
        · exact (degreeOf_mul_le (w3Sub 2) _ _).trans
            (by have := (degreeOf_pderiv_le'' (w3Sub 0) (w3Sub 2) _).trans htr2; omega)
      have hdeg_Q2 : (α₀ * X (w3Sub 2) + β₀).degreeOf (w3Sub 2) = 1 := by
        apply le_antisymm
        · refine (degreeOf_add_le (w3Sub 2) _ _).trans (max_le ?_ ?_)
          · exact (degreeOf_mul_le (w3Sub 2) _ _).trans (by
              rw [(degreeOf_eq_zero_iff'' _ _).mpr (fun hm ↦ absurd (hα₀_sub hm) (by decide)),
                degreeOf_X_self])
          · rw [(degreeOf_eq_zero_iff'' _ _).mpr (fun hm ↦ absurd (hβ₀_sub hm) (by decide))]
            exact Nat.zero_le 1
        · have hpd : pderiv (w3Sub 2) (α₀ * X (w3Sub 2) + β₀) ≠ 0 := by
            rw [map_add, Derivation.leibniz, pderiv_X_self,
              pderiv_eq_zero_of_notMem_vars (fun hm ↦ absurd (hα₀_sub hm) (by decide)),
              pderiv_eq_zero_of_notMem_vars (fun hm ↦ absurd (hβ₀_sub hm) (by decide))]
            simpa [smul_eq_mul] using hα₀_ne
          exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp (by
            by_contra hnot; exact hpd (pderiv_eq_zero_of_notMem_vars hnot)))
      have hdvd : (α₀ * X (w3Sub 2) + β₀) * CA ∣
          clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse (topASub P)) :=
        ⟨(α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 3) + β₀), by rw [hCA_eq]; ring⟩
      have hne_lhs : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse (topASub P)) ≠ 0 := by
        rw [hCA_eq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hQ1_ne hQ2_ne) hQ3_ne) hCA_ne
      have hle := (degreeOf_dvd_le hne_lhs hdvd (w3Sub 2)).trans hdeg_lhs
      rw [degreeOf_mul_eq (n := w3Sub 2) hQ2_ne hCA_ne, hdeg_Q2] at hle
      exact (degreeOf_eq_zero_iff'' (w3Sub 2) CA).mp (by omega)
    -- Restrict `hlocus13` to `T₀` (`gp = g0 ∘ tripleCollapse`) to kill `CA`!
    set α_u0 := rename shiftToU0Equiv α
    set β_u0 := rename shiftToU0Equiv β
    have hα_u0_ne : α_u0 ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ shiftToU0Equiv.injective)).mpr hα
    let map1 : NonTop4 → NonTop4 := fun v ↦
      if v = w1Sub 0 then bSub
      else if v = w01 then w1Sub 1
      else if v = w02 then w1Sub 2
      else if v = w03 then w1Sub 3
      else v
    let map2 : NonTop4 → NonTop4 := fun v ↦
      if v = w1Sub 0 then bSub
      else if v = w01 then w1Sub 0
      else if v = w02 then w1Sub 1
      else if v = w03 then w1Sub 3
      else v
    have hmA1_ne : rename (tripleCollapse ∘ map1) mA ≠ 0 := fun h0 ↦ hmA_ne <|
      rename_eq_zero_of_injOn_vars hmA_sub01
        (fun x hx y hy _ ↦ (Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).trans
          (Finset.mem_singleton.mp (Finset.mem_coe.mp hy)).symm) h0
    have hmA2_ne : rename (tripleCollapse ∘ map2) mA ≠ 0 := fun h0 ↦ hmA_ne <|
      rename_eq_zero_of_injOn_vars hmA_sub01
        (fun x hx y hy _ ↦ (Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).trans
          (Finset.mem_singleton.mp (Finset.mem_coe.mp hy)).symm) h0
    have hQ1_ne : α₀ * X (w3Sub 1) + β₀ ≠ 0 :=
      hQ_ne α₀ β₀ (w3Sub 1) hα₀_ne (fun hm ↦ absurd (hα₀_sub hm) (by decide))
        (fun hm ↦ absurd (hβ₀_sub hm) (by decide))
    have hQ3_ne : α₀ * X (w3Sub 3) + β₀ ≠ 0 :=
      hQ_ne α₀ β₀ (w3Sub 3) hα₀_ne (fun hm ↦ absurd (hα₀_sub hm) (by decide))
        (fun hm ↦ absurd (hβ₀_sub hm) (by decide))
    have hu10_ne : (X (w1Sub 1) - X (w1Sub 0) : MvPolynomial NonTop4 K) ≠ 0 :=
      sub_ne_zero.mpr fun h0 ↦ (by decide : w1Sub 1 ≠ w1Sub 0) (X_injective h0)
    have hCA0 : CA = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hα₀_ne hα_u0_ne) (mul_ne_zero hmA1_ne hmA2_ne))
          (mul_ne_zero (mul_ne_zero hQ1_ne hQ3_ne) hu10_ne)) fun g0 hg0 ↦ ?_
      simp only [map_mul] at hg0
      have hα1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).1).1
      have hα0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).1).2
      have hm1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).2).1
      have hm2 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).2).2
      have hq1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).2).1).1
      have hq3 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).2).1).2
      have hu10 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).2).2
      rw [map_sub, eval_X, eval_X] at hu10
      rw [eval_rename] at hm1 hm2
      have hm1' : eval ((g0 ∘ tripleCollapse) ∘ map1) mA ≠ 0 := hm1
      have hm2' : eval ((g0 ∘ tripleCollapse) ∘ map2) mA ≠ 0 := hm2
      have hloc := (hlocus13 (g0 ∘ tripleCollapse) hm1' hm2').1
      have hα0_eq : eval g0 α_u0 = eval (fun _ ↦ g0 (w1Sub 0)) α := by
        rw [hsw_ev shiftToU0Equiv α hα_subW]; simp
      have hβ0_eq : eval g0 β_u0 = eval (fun _ ↦ g0 (w1Sub 0)) β := by
        rw [hsw_ev shiftToU0Equiv β hβ_subW]; simp
      have hrat1 : -eval ((g0 ∘ tripleCollapse) ∘ map1) mB /
          eval ((g0 ∘ tripleCollapse) ∘ map1) mA = -eval g0 β₀ / eval g0 α₀ := by
        have h1 := congrArg (MvPolynomial.eval ((g0 ∘ tripleCollapse) ∘ map1)) hCase1
        rw [map_mul, map_mul, hsw_ev swapW12W01Equiv β hβ_subW, hsw_ev swapW12W01Equiv α hα_subW] at h1
        have hv1 : ((g0 ∘ tripleCollapse) ∘ map1) (swapW12W01Equiv wW) = g0 (w1Sub 1) := by
          simp [comp_apply, map1, (by decide : swapW12W01Equiv wW = w01),
            (by decide : w01 ≠ w1Sub 0), (by decide : tripleCollapse (w1Sub 1) = w1Sub 1)]
        rw [hv1] at h1
        rw [hα₀_ev g0, hβ₀_ev g0]
        rw [hα₀_ev g0] at hα1
        rw [div_eq_div_iff hm1' hα1]; linear_combination h1
      have hrat2 : -eval ((g0 ∘ tripleCollapse) ∘ map2) mB /
          eval ((g0 ∘ tripleCollapse) ∘ map2) mA = -eval g0 β_u0 / eval g0 α_u0 := by
        have h1 := congrArg (MvPolynomial.eval ((g0 ∘ tripleCollapse) ∘ map2)) hCase1
        rw [map_mul, map_mul, hsw_ev swapW12W01Equiv β hβ_subW, hsw_ev swapW12W01Equiv α hα_subW] at h1
        have hv0 : ((g0 ∘ tripleCollapse) ∘ map2) (swapW12W01Equiv wW) = g0 (w1Sub 0) := by
          simp [comp_apply, map2, (by decide : swapW12W01Equiv wW = w01),
            (by decide : w01 ≠ w1Sub 0), (by decide : tripleCollapse (w1Sub 0) = w1Sub 0)]
        rw [hv0] at h1
        rw [hα0_eq, hβ0_eq]
        rw [hα0_eq] at hα0
        rw [div_eq_div_iff hm2' hα0]; linear_combination h1
      rw [hrat1, hrat2] at hloc
      set r0 := -eval g0 β_u0 / eval g0 α_u0
      set g1 := update g0 (w3Sub 2) r0
      have hα₀_g1 : eval g1 α₀ = eval g0 α₀ :=
        eval_update_of_notMem_vars (fun hm ↦ absurd (hα₀_sub hm) (by decide)) g0 r0
      have hβ₀_g1 : eval g1 β₀ = eval g0 β₀ :=
        eval_update_of_notMem_vars (fun hm ↦ absurd (hβ₀_sub hm) (by decide)) g0 r0
      have htrA_deg : (rename tripleCollapse (topASub P)).degreeOf (w3Sub 0) ≤ 1 := by
        have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse (topASub P) (w3Sub 0) (by decide)
        rw [(by decide : tripleCollapse (w3Sub 0) = w3Sub 0)] at h1
        exact h1.trans (hAdeg _)
      have hev := congrArg (MvPolynomial.eval g1) hCA_eq
      rw [eval_clearOneSlot id (w3Sub 0) α₀ β₀ htrA_deg g1 (hα₀_g1.symm ▸ hα1),
        Function.comp_id, hα₀_g1, hβ₀_g1, eval_rename (p := topASub P)] at hev
      have hpt_eq : update g1 (w3Sub 0) (-eval g0 β₀ / eval g0 α₀) ∘ tripleCollapse =
          update (update (g0 ∘ tripleCollapse) (w3Sub 0) (-eval g0 β₀ / eval g0 α₀)) (w3Sub 2) r0 := by
        funext x
        by_cases hx2 : x = w3Sub 2
        · subst hx2
          simp [comp_apply, g1, (by decide : tripleCollapse (w3Sub 2) = w3Sub 2),
            (by decide : w3Sub 2 ≠ w3Sub 0)]
        · by_cases hx0 : x = w3Sub 0
          · subst hx0
            simp [comp_apply, (by decide : tripleCollapse (w3Sub 0) = w3Sub 0),
              (by decide : w3Sub 0 ≠ w3Sub 2)]
          · have hne0 : tripleCollapse x ≠ w3Sub 0 :=
              (by decide : ∀ x : NonTop4, x ≠ w3Sub 0 → tripleCollapse x ≠ w3Sub 0) x hx0
            have hne2 : tripleCollapse x ≠ w3Sub 2 :=
              (by decide : ∀ x : NonTop4, x ≠ w3Sub 2 → tripleCollapse x ≠ w3Sub 2) x hx2
            simp [comp_apply, g1, update_of_ne hx2, update_of_ne hx0,
              update_of_ne hne0, update_of_ne hne2]
      rw [hpt_eq, hloc, mul_zero] at hev
      have hCA_g1 : eval g1 CA = eval g0 CA := eval_update_of_notMem_vars hCA_no2 g0 r0
      simp only [map_mul, map_add, eval_X, hα₀_g1, hβ₀_g1, hCA_g1] at hev
      have hq1' : eval g0 α₀ * g1 (w3Sub 1) + eval g0 β₀ ≠ 0 := by
        simpa [g1, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), map_add, map_mul, eval_X] using hq1
      have hq3' : eval g0 α₀ * g1 (w3Sub 3) + eval g0 β₀ ≠ 0 := by
        simpa [g1, update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), map_add, map_mul, eval_X] using hq3
      have hq2' : eval g0 α₀ * g1 (w3Sub 2) + eval g0 β₀ ≠ 0 := by
        simp only [g1, update_self, r0]
        intro h0
        have hmu : -eval g0 β_u0 / eval g0 α_u0 = -eval g0 β₀ / eval g0 α₀ := by
          rw [eq_div_iff hα1]; linear_combination h0
        rw [hα0_eq, hβ0_eq, hα₀_ev g0, hβ₀_ev g0] at hmu
        exact mobius_val_ne_of_ne hα hcop hα_subW hβ_subW hα_W hβ_W hnc
          (sub_ne_zero.mp hu10).symm (hα0_eq ▸ hα0) (hα₀_ev g0 ▸ hα1) hmu
      exact (mul_eq_zero.mp hev.symm).resolve_left (mul_ne_zero (mul_ne_zero hq1' hq2') hq3')
    exact hCAD_ne (by rw [hCA0, map_zero])
  · -- ========================================================================
    -- CASE 2: `mA|_D · β(w₀₂) = mB|_D · α(w₀₂)`
    -- ========================================================================
    obtain ⟨hmAD_ne, _, hM13A_ne⟩ := hnonzero_of_mobius swapW12W02Equiv hCase2
    have hw02_MA : pderiv w02 MA * MB - MA * pderiv w02 MB ≠ 0 := by
      have hsw : swapW12W02Equiv wW = w02 := by decide
      exact hsw ▸ hMA_alive_of_mobius swapW12W02Equiv (by rw [hsw]; decide) hmAD_ne hCase2
    obtain ⟨hno_u2, hlocus13⟩ := pi13_branch1A_locus_of_alive h hα hcop hα_subW hβ_subW hα_W hβ_W
      hnc hL13A hL13B hg_ne hg'_ne hmA_ne hMA_gm hMB_gm hCA_f hCB_f hm_cop hmA_sub hmB_sub hm_deg
      hMA_cl hMB_cl hM13A_ne ⟨hM13A_no3, hM13B_no3⟩ hM13_deg hM13A_cl hM13B_cl hM13A_t0 hM13B_t0
      (Or.inr (Or.inl hw02_MA))
    have hmA_eq_D := rename_diagCollapse_eq_self_of_notMem_u2 hmA_sub hno_u2.1
    have hmB_eq_D := rename_diagCollapse_eq_self_of_notMem_u2 hmB_sub hno_u2.2
    rw [hmA_eq_D, hmB_eq_D] at hCase2
    have hmA_sub02 : mA.vars ⊆ ({w02} : Finset NonTop4) := by
      have hsub := vars_subset_of_coprime_mul_eq hmA_ne
        ((map_ne_zero_iff _ (rename_injective _ swapW12W02Equiv.injective)).mpr hα) hm_cop hCase2
      intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12W02Equiv α (hsub hv))
      rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
    -- Show `clearOneSlot h13Collapse (w3Sub 2) α₀ β₀ (topASub P, topBSub P) = (0, 0)`!
    set α_u2 := rename shiftToU2Equiv α
    set β_u2 := rename shiftToU2Equiv β
    have hα_u2_ne : α_u2 ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ shiftToU2Equiv.injective)).mpr hα
    let map1 : NonTop4 → NonTop4 := fun v ↦
      if v = w1Sub 0 then bSub
      else if v = w01 then w1Sub 1
      else if v = w02 then w1Sub 2
      else if v = w03 then w1Sub 3
      else v
    let map2 : NonTop4 → NonTop4 := fun v ↦
      if v = w1Sub 0 then bSub
      else if v = w01 then w1Sub 0
      else if v = w02 then w1Sub 1
      else if v = w03 then w1Sub 3
      else v
    have hmA1_ne : rename (h13Collapse ∘ map1) mA ≠ 0 := fun h0 ↦ hmA_ne <|
      rename_eq_zero_of_injOn_vars hmA_sub02
        (fun x hx y hy _ ↦ (Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).trans
          (Finset.mem_singleton.mp (Finset.mem_coe.mp hy)).symm) h0
    have hmA2_ne : rename (h13Collapse ∘ map2) mA ≠ 0 := fun h0 ↦ hmA_ne <|
      rename_eq_zero_of_injOn_vars hmA_sub02
        (fun x hx y hy _ ↦ (Finset.mem_singleton.mp (Finset.mem_coe.mp hx)).trans
          (Finset.mem_singleton.mp (Finset.mem_coe.mp hy)).symm) h0
    have hu21_ne : (X (w1Sub 2) - X (w1Sub 1) : MvPolynomial NonTop4 K) ≠ 0 :=
      sub_ne_zero.mpr fun h0 ↦ (by decide : w1Sub 2 ≠ w1Sub 1) (X_injective h0)
    have hcl_H13 (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
        (hΛ : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
          (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) R = 0)
        (hloc_R : ∀ gp, eval (gp ∘ map1) mA ≠ 0 → eval (gp ∘ map2) mA ≠ 0 →
          eval (update (update gp (w3Sub 0) (-eval (gp ∘ map1) mB / eval (gp ∘ map1) mA))
            (w3Sub 2) (-eval (gp ∘ map2) mB / eval (gp ∘ map2) mA)) R = 0) :
        clearOneSlot h13Collapse (w3Sub 2) α₀ β₀ R = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (mul_ne_zero hα₀_ne hα_u2_ne) (mul_ne_zero (mul_ne_zero hmA1_ne hmA2_ne) hu21_ne))
        fun g0 hg0 ↦ ?_
      simp only [map_mul] at hg0
      have hα1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).1
      have hα2 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).2
      have hm1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).2).1).1
      have hm2 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).2).1).2
      have hu21 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).2).2
      rw [map_sub, eval_X, eval_X] at hu21
      rw [eval_rename] at hm1 hm2
      rw [eval_clearOneSlot h13Collapse (w3Sub 2) α₀ β₀ (hR _) g0 hα1]
      have hα2_eq : eval g0 α_u2 = eval (fun _ ↦ g0 (w1Sub 2)) α := by
        rw [hsw_ev shiftToU2Equiv α hα_subW]; simp
      have hβ2_eq : eval g0 β_u2 = eval (fun _ ↦ g0 (w1Sub 2)) β := by
        rw [hsw_ev shiftToU2Equiv β hβ_subW]; simp
      have hm1' : eval ((g0 ∘ h13Collapse) ∘ map1) mA ≠ 0 := hm1
      have hm2' : eval ((g0 ∘ h13Collapse) ∘ map2) mA ≠ 0 := hm2
      have hrat1 : -eval ((g0 ∘ h13Collapse) ∘ map1) mB /
          eval ((g0 ∘ h13Collapse) ∘ map1) mA = -eval g0 β_u2 / eval g0 α_u2 := by
        have h1 := congrArg (MvPolynomial.eval ((g0 ∘ h13Collapse) ∘ map1)) hCase2
        rw [map_mul, map_mul, hsw_ev swapW12W02Equiv β hβ_subW, hsw_ev swapW12W02Equiv α hα_subW] at h1
        have hv2 : ((g0 ∘ h13Collapse) ∘ map1) (swapW12W02Equiv wW) = g0 (w1Sub 2) := by
          simp [comp_apply, map1, (by decide : swapW12W02Equiv wW = w02),
            (by decide : w02 ≠ w1Sub 0), (by decide : w02 ≠ w01),
            (by decide : h13Collapse (w1Sub 2) = w1Sub 2)]
        rw [hv2] at h1
        rw [hα2_eq, hβ2_eq]
        rw [hα2_eq] at hα2
        rw [div_eq_div_iff hm1' hα2]; linear_combination h1
      have hrat2 : -eval ((g0 ∘ h13Collapse) ∘ map2) mB /
          eval ((g0 ∘ h13Collapse) ∘ map2) mA = -eval g0 β₀ / eval g0 α₀ := by
        have h1 := congrArg (MvPolynomial.eval ((g0 ∘ h13Collapse) ∘ map2)) hCase2
        rw [map_mul, map_mul, hsw_ev swapW12W02Equiv β hβ_subW, hsw_ev swapW12W02Equiv α hα_subW] at h1
        have hv1 : ((g0 ∘ h13Collapse) ∘ map2) (swapW12W02Equiv wW) = g0 (w1Sub 1) := by
          simp [comp_apply, map2, (by decide : swapW12W02Equiv wW = w02),
            (by decide : w02 ≠ w1Sub 0), (by decide : w02 ≠ w01),
            (by decide : h13Collapse (w1Sub 1) = w1Sub 1)]
        rw [hv1] at h1
        rw [hα₀_ev g0, hβ₀_ev g0]
        rw [hα₀_ev g0] at hα1
        rw [div_eq_div_iff hm2' hα1]; linear_combination h1
      set r1 := -eval g0 β₀ / eval g0 α₀
      set r2 := -eval g0 β_u2 / eval g0 α_u2
      have hroot2 : eval (update (update (g0 ∘ h13Collapse) (w3Sub 2) r1) (w3Sub 0) r2) R = 0 := by
        have h1 := hloc_R (g0 ∘ h13Collapse) hm1 hm2
        rw [hrat1, hrat2] at h1
        rwa [update_comm (by decide : w3Sub 0 ≠ w3Sub 2)] at h1
      have hroot1 : eval (update (update (g0 ∘ h13Collapse) (w3Sub 2) r1) (w3Sub 0) r1) R = 0 := by
        rw [hα₀_eq_13, hβ₀_eq_13] at hΛ
        have hev := congrArg (MvPolynomial.eval g0) hΛ
        rw [map_zero, eval_clearTwoSlots h13Collapse (by decide) α₀ β₀
          (hR _) (hR _) g0 hα1] at hev
        have h0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 hα1)
        rwa [update_comm (by decide : w3Sub 0 ≠ w3Sub 2)] at h0
      have hr21 : r2 ≠ r1 := by
        dsimp only [r1, r2]; rw [hα2_eq, hβ2_eq, hα₀_ev g0, hβ₀_ev g0]
        exact mobius_val_ne_of_ne hα hcop hα_subW hβ_subW hα_W hβ_W hnc
          (sub_ne_zero.mp hu21) (hα2_eq ▸ hα2) (hα₀_ev g0 ▸ hα1)
      rw [eval_eq_zero_of_two_roots_deg_le_one (hR (w3Sub 0)) hr21 hroot2 hroot1, mul_zero]
    have hW13_0 : rename h13Collapse (wronskianSub P (w3Sub 2)) = 0 :=
      wronskian_rename_eq_zero_of_clearOneSlot_pair h (by decide) (by decide) hα₀_ne
        (hcl_H13 (topASub P) hAdeg hL13A fun gp h1 h2 ↦ (hlocus13 gp h1 h2).1)
        (hcl_H13 (topBSub P) hBdeg hL13B fun gp h1 h2 ↦ (hlocus13 gp h1 h2).2)
    exact h13Alive_y2 h hW13_0
  · -- ========================================================================
    -- CASE 3: `mA|_D · β(w₀₃) = mB|_D · α(w₀₃)`
    -- ========================================================================
    obtain ⟨hmAD_ne, _, hM13A_ne⟩ := hnonzero_of_mobius swapW12W03Equiv hCase3
    have hw03_MA : pderiv w03 MA * MB - MA * pderiv w03 MB ≠ 0 := by
      have hsw : swapW12W03Equiv wW = w03 := by decide
      exact hsw ▸ hMA_alive_of_mobius swapW12W03Equiv (by rw [hsw]; decide) hmAD_ne hCase3
    obtain ⟨hno_u2, hlocus23⟩ := pi23_branch1A_locus_of_w02_or_w03_alive h hα hcop hα_subW hβ_subW
      hα_W hβ_W hnc hL23A hL23B hg_ne hmA_ne hMA_gm hMB_gm hm_cop hmA_sub hmB_sub hm_deg
      hMA_cl hMB_cl (Or.inr hw03_MA)
    obtain ⟨_, hlocus13⟩ := pi13_branch1A_locus_of_alive h hα hcop hα_subW hβ_subW hα_W hβ_W
      hnc hL13A hL13B hg_ne hg'_ne hmA_ne hMA_gm hMB_gm hCA_f hCB_f hm_cop hmA_sub hmB_sub hm_deg
      hMA_cl hMB_cl hM13A_ne ⟨hM13A_no3, hM13B_no3⟩ hM13_deg hM13A_cl hM13B_cl hM13A_t0 hM13B_t0
      (Or.inr (Or.inr hw03_MA))
    have hmA_eq_D := rename_diagCollapse_eq_self_of_notMem_u2 hmA_sub hno_u2.1
    have hmB_eq_D := rename_diagCollapse_eq_self_of_notMem_u2 hmB_sub hno_u2.2
    rw [hmA_eq_D, hmB_eq_D] at hCase3
    have hmA_sub03 : mA.vars ⊆ ({w03} : Finset NonTop4) := by
      have hsub := vars_subset_of_coprime_mul_eq hmA_ne
        ((map_ne_zero_iff _ (rename_injective _ swapW12W03Equiv.injective)).mpr hα) hm_cop hCase3
      intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12W03Equiv α (hsub hv))
      rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
    set α_u3 := rename shiftToU3Equiv α
    set β_u3 := rename shiftToU3Equiv β
    have hα_u3_ne : α_u3 ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ shiftToU3Equiv.injective)).mpr hα
    have hcop_u3 := coprime_rename_of_equiv shiftToU3Equiv hcop
    have hα_u3_sub : α_u3.vars ⊆ ({w1Sub 3} : Finset NonTop4) := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftToU3Equiv α hv)
      rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
    have hβ_u3_sub : β_u3.vars ⊆ ({w1Sub 3} : Finset NonTop4) := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftToU3Equiv β hv)
      rw [Finset.mem_singleton.mp (hβ_subW hu)]; decide
    have hα_u3_d : α_u3.degreeOf (w1Sub 3) ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage shiftToU3Equiv α wW
        (fun x hx ↦ shiftToU3Equiv.injective hx)
      rw [(by decide : shiftToU3Equiv wW = w1Sub 3)] at h1; exact h1.trans hα_W
    have hβ_u3_d : β_u3.degreeOf (w1Sub 3) ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage shiftToU3Equiv β wW
        (fun x hx ↦ shiftToU3Equiv.injective hx)
      rw [(by decide : shiftToU3Equiv wW = w1Sub 3)] at h1; exact h1.trans hβ_W
    -- `deg_{u₃}(α_u3 * X σ + β_u3) = 1` for `σ ∈ {w3Sub 1, w3Sub 2}`
    have hQ_u3_deg (σ : NonTop4) (hσ : σ ≠ w1Sub 3) :
        (α_u3 * X σ + β_u3).degreeOf (w1Sub 3) = 1 := by
      apply le_antisymm
      · refine (degreeOf_add_le (w1Sub 3) _ _).trans (max_le ?_ hβ_u3_d)
        exact (degreeOf_mul_le (w1Sub 3) _ _).trans
          (by rw [MvPolynomial.degreeOf_X_of_ne hσ.symm]; omega)
      · have hpd_ne : pderiv (w1Sub 3) (α_u3 * X σ + β_u3) ≠ 0 := by
          intro h0
          rw [map_add, Derivation.leibniz, pderiv_X_of_ne hσ] at h0
          simp only [smul_eq_mul, mul_zero, zero_add, add_zero] at h0
          have hpdσ := congrArg (pderiv σ) h0
          rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
            pderiv_eq_zero_of_notMem_vars (fun hm ↦ hσ (Finset.mem_singleton.mp
              (hα_u3_sub (vars_pderiv_subset _ _ hm)))),
            pderiv_eq_zero_of_notMem_vars (fun hm ↦ hσ (Finset.mem_singleton.mp
              (hβ_u3_sub (vars_pderiv_subset _ _ hm))))] at hpdσ
          simp only [smul_eq_mul, mul_one, zero_mul, mul_zero, zero_add, add_zero] at hpdσ
          rw [hpdσ, mul_zero, zero_add] at h0
          have hnα : w1Sub 3 ∉ α_u3.vars := notMem_vars_of_pderiv_eq_zero_of_deg_le_one hα_u3_d hpdσ
          have hnβ : w1Sub 3 ∉ β_u3.vars := notMem_vars_of_pderiv_eq_zero_of_deg_le_one hβ_u3_d h0
          rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
          · have hvW : v = wW := Finset.mem_singleton.mp (hα_subW hv)
            subst hvW
            exact hnα (show w1Sub 3 ∈ (rename shiftToU3Equiv α).vars by
              rw [show w1Sub 3 = shiftToU3Equiv wW by decide]
              exact (mem_vars_rename_of_injective shiftToU3Equiv.injective α wW).mpr hv)
          · have hvW : v = wW := Finset.mem_singleton.mp (hβ_subW hv)
            subst hvW
            exact hnβ (show w1Sub 3 ∈ (rename shiftToU3Equiv β).vars by
              rw [show w1Sub 3 = shiftToU3Equiv wW by decide]
              exact (mem_vars_rename_of_injective shiftToU3Equiv.injective β wW).mpr hv)
        exact Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp (by
          by_contra hnot; exact hpd_ne (pderiv_eq_zero_of_notMem_vars hnot)))
    have hQ1_3_ne : α_u3 * X (w3Sub 1) + β_u3 ≠ 0 :=
      hQ_ne α_u3 β_u3 (w3Sub 1) hα_u3_ne (fun hm ↦ absurd (hα_u3_sub hm) (by decide))
        (fun hm ↦ absurd (hβ_u3_sub hm) (by decide))
    have hQ2_3_ne : α_u3 * X (w3Sub 2) + β_u3 ≠ 0 :=
      hQ_ne α_u3 β_u3 (w3Sub 2) hα_u3_ne (fun hm ↦ absurd (hα_u3_sub hm) (by decide))
        (fun hm ↦ absurd (hβ_u3_sub hm) (by decide))
    -- Factor `clearOneSlot id (w3Sub 0) α_u3 β_u3 R = Q₁(u₃, y₁) * Q₂(u₃, y₂) * K_R` with `w1Sub 3 ∉ K_R.vars`,
    -- then push to `H₁₂` to get `clearOneSlot h12Collapse (w3Sub 3) α₀ β₀ R = 0`!
    have hcl_H12 (R C_t0 : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
        (hCeq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) =
          (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_t0)
        (hΛ12 : clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
          (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) R = 0)
        (hloc1 : ∀ gp : NonTop4 → K,
          let m1 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 1
            else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
          let m2 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 0
            else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
          eval (gp ∘ m1) mA ≠ 0 → eval (gp ∘ m2) mA ≠ 0 →
          eval (update (update gp (w3Sub 0) (-eval (gp ∘ m1) mB / eval (gp ∘ m1) mA))
            (w3Sub 1) (-eval (gp ∘ m2) mB / eval (gp ∘ m2) mA)) R = 0)
        (hloc2 : ∀ gp : NonTop4 → K,
          let m1 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 1
            else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
          let m2 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 0
            else if v = w02 then w1Sub 1 else if v = w03 then w1Sub 3 else v
          eval (gp ∘ m1) mA ≠ 0 → eval (gp ∘ m2) mA ≠ 0 →
          eval (update (update gp (w3Sub 0) (-eval (gp ∘ m1) mB / eval (gp ∘ m1) mA))
            (w3Sub 2) (-eval (gp ∘ m2) mB / eval (gp ∘ m2) mA)) R = 0) :
        clearOneSlot h12Collapse (w3Sub 3) α₀ β₀ R = 0 := by
      set CR := clearOneSlot id (w3Sub 0) α_u3 β_u3 R
      have hCR_deg (σ : NonTop4) (hσ : σ ≠ w1Sub 3) : CR.degreeOf σ ≤ 1 := by
        unfold CR clearOneSlot; simp only [rename_id, AlgHom.id_apply]
        have ha : α_u3.degreeOf σ = 0 :=
          (degreeOf_eq_zero_iff'' _ _).mpr fun hm ↦ hσ (Finset.mem_singleton.mp (hα_u3_sub hm))
        have hb : β_u3.degreeOf σ = 0 :=
          (degreeOf_eq_zero_iff'' _ _).mpr fun hm ↦ hσ (Finset.mem_singleton.mp (hβ_u3_sub hm))
        refine (degreeOf_sub_le σ _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le σ _ _).trans
            (by have := (degreeOf_evalZeroVar_le''' (w3Sub 0) σ R).trans (hR σ); omega)
        · exact (degreeOf_mul_le σ _ _).trans
            (by have := (degreeOf_pderiv_le'' (w3Sub 0) σ R).trans (hR σ); omega)
      have hCR_deg_u3 : CR.degreeOf (w1Sub 3) ≤ 2 := by
        unfold CR clearOneSlot; simp only [rename_id, AlgHom.id_apply]
        refine (degreeOf_sub_le (w1Sub 3) _ _).trans (max_le ?_ ?_)
        · exact (degreeOf_mul_le (w1Sub 3) _ _).trans
            (by have := (degreeOf_evalZeroVar_le''' (w3Sub 0) (w1Sub 3) R).trans (hR (w1Sub 3)); omega)
        · exact (degreeOf_mul_le (w1Sub 3) _ _).trans
            (by have := (degreeOf_pderiv_le'' (w3Sub 0) (w1Sub 3) R).trans (hR (w1Sub 3)); omega)
      have hmA_u3_ne : rename (Equiv.swap w03 (w1Sub 3)) mA ≠ 0 :=
        (map_ne_zero_iff _ (rename_injective _ (Equiv.swap w03 (w1Sub 3)).injective)).mpr hmA_ne
      have hcl_CR (σ : NonTop4) (hσ0 : σ ≠ w3Sub 0) (hσ3 : σ ≠ w1Sub 3)
          (hvan_σ : ∀ gp : NonTop4 → K, eval gp α_u3 ≠ 0 →
            eval gp (rename (Equiv.swap w03 (w1Sub 3)) mA) ≠ 0 →
            eval (update (update gp (w3Sub 0) (-eval gp β_u3 / eval gp α_u3))
              σ (-eval gp β_u3 / eval gp α_u3)) R = 0) :
          clearOneSlot id σ α_u3 β_u3 CR = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (mul_ne_zero hα_u3_ne hmA_u3_ne) fun gp hgp ↦ ?_
        rw [map_mul] at hgp
        have hαg := (mul_ne_zero_iff.mp hgp).1
        have hmg := (mul_ne_zero_iff.mp hgp).2
        rw [eval_clearOneSlot id σ α_u3 β_u3 (hCR_deg σ hσ3) gp hαg, Function.comp_id]
        set r3 := -eval gp β_u3 / eval gp α_u3
        have hαu : eval (update gp σ r3) α_u3 = eval gp α_u3 :=
          eval_update_of_notMem_vars (fun hm ↦ hσ3 (Finset.mem_singleton.mp (hα_u3_sub hm))) gp r3
        have hβu : eval (update gp σ r3) β_u3 = eval gp β_u3 :=
          eval_update_of_notMem_vars (fun hm ↦ hσ3 (Finset.mem_singleton.mp (hβ_u3_sub hm))) gp r3
        rw [eval_clearOneSlot id (w3Sub 0) α_u3 β_u3 (hR _) _ (hαu.symm ▸ hαg), Function.comp_id,
          hαu, hβu, update_comm hσ0]; dsimp only [r3]; rw [hvan_σ gp hαg hmg, mul_zero, mul_zero]
      have hrat_u3 (gp : NonTop4 → K) (mf : NonTop4 → NonTop4) (hmf : mf w03 = w1Sub 3)
          (hαg : eval gp α_u3 ≠ 0) (hmg : eval gp (rename (Equiv.swap w03 (w1Sub 3)) mA) ≠ 0) :
          eval (gp ∘ mf) mA ≠ 0 ∧ -eval (gp ∘ mf) mB / eval (gp ∘ mf) mA = -eval gp β_u3 / eval gp α_u3 := by
        have hmeq : eval (gp ∘ mf) mA = eval gp (rename (Equiv.swap w03 (w1Sub 3)) mA) := by
          rw [eval_rename]
          refine eval_eq_of_eq_on_vars fun v hv ↦ by
            rw [Finset.mem_singleton.mp (hmA_sub03 hv)]; simp [comp_apply, hmf]
        have hne : eval (gp ∘ mf) mA ≠ 0 := hmeq ▸ hmg
        refine ⟨hne, ?_⟩
        have h1 := congrArg (MvPolynomial.eval (gp ∘ mf)) hCase3
        rw [map_mul, map_mul, hsw_ev swapW12W03Equiv β hβ_subW, hsw_ev swapW12W03Equiv α hα_subW] at h1
        have hv : (gp ∘ mf) (swapW12W03Equiv wW) = gp (w1Sub 3) := by
          simp [comp_apply, (by decide : swapW12W03Equiv wW = w03), hmf]
        rw [hv] at h1
        have hα3 : eval gp α_u3 = eval (fun _ ↦ gp (w1Sub 3)) α := by
          rw [hsw_ev shiftToU3Equiv α hα_subW]; simp
        have hβ3 : eval gp β_u3 = eval (fun _ ↦ gp (w1Sub 3)) β := by
          rw [hsw_ev shiftToU3Equiv β hβ_subW]; simp
        rw [hα3, hβ3]; rw [hα3] at hαg
        rw [div_eq_div_iff hne hαg]; linear_combination h1
      have hcl1 : clearOneSlot id (w3Sub 1) α_u3 β_u3 CR = 0 :=
        hcl_CR (w3Sub 1) (by decide) (by decide) fun gp hαg hmg ↦ by
          let m1 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 1
            else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
          let m2 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 0
            else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
          obtain ⟨h1, hr1⟩ := hrat_u3 gp m1 (by dsimp only [m1]; decide) hαg hmg
          obtain ⟨h2, hr2⟩ := hrat_u3 gp m2 (by dsimp only [m2]; decide) hαg hmg
          have h := hloc1 gp h1 h2; rwa [hr1, hr2] at h
      have hcl2 : clearOneSlot id (w3Sub 2) α_u3 β_u3 CR = 0 :=
        hcl_CR (w3Sub 2) (by decide) (by decide) fun gp hαg hmg ↦ by
          let m1 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 1
            else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
          let m2 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 0
            else if v = w02 then w1Sub 1 else if v = w03 then w1Sub 3 else v
          obtain ⟨h1, hr1⟩ := hrat_u3 gp m1 (by dsimp only [m1]; decide) hαg hmg
          obtain ⟨h2, hr2⟩ := hrat_u3 gp m2 (by dsimp only [m2]; decide) hαg hmg
          have h := hloc2 gp h1 h2; rwa [hr1, hr2] at h
      -- Divide `CR` by `Q₁(u₃, y₁)` then `Q₂(u₃, y₂)`!
      unfold clearOneSlot at hcl1; simp only [rename_id, AlgHom.id_apply] at hcl1
      obtain ⟨LR, hLR⟩ := dvd_of_linear_graph_rel hα_u3_ne hcop_u3 (hCR_deg (w3Sub 1) (by decide))
        (sub_eq_zero.mp hcl1)
      have hQ1_no2 : w3Sub 2 ∉ (α_u3 * X (w3Sub 1) + β_u3).vars := by
        intro hv
        rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hx
          · exact absurd (hα_u3_sub ha) (by decide)
          · rw [vars_X] at hx; exact (by decide : w3Sub 2 ≠ w3Sub 1) (Finset.mem_singleton.mp hx)
        · exact absurd (hβ_u3_sub h2) (by decide)
      have hLR_deg2 : LR.degreeOf (w3Sub 2) ≤ 1 := by
        by_cases h0 : LR = 0
        · rw [h0, degreeOf_zero]; exact Nat.zero_le 1
        · exact (degreeOf_dvd_le (hLR ▸ mul_ne_zero hQ1_3_ne h0)
            ⟨α_u3 * X (w3Sub 1) + β_u3, by rw [hLR, mul_comm]⟩ _).trans (hCR_deg (w3Sub 2) (by decide))
      have hcl2_LR : clearOneSlot id (w3Sub 2) α_u3 β_u3 LR = 0 := by
        have hfac : clearOneSlot id (w3Sub 2) α_u3 β_u3 CR =
            (α_u3 * X (w3Sub 1) + β_u3) * clearOneSlot id (w3Sub 2) α_u3 β_u3 LR := by
          have hae : aeval (fun w ↦ if w = w3Sub 2 then (0 : MvPolynomial NonTop4 K) else X w)
              (α_u3 * X (w3Sub 1) + β_u3) = α_u3 * X (w3Sub 1) + β_u3 := by
            have ha : aeval (X : NonTop4 → MvPolynomial NonTop4 K) (α_u3 * X (w3Sub 1) + β_u3) =
                α_u3 * X (w3Sub 1) + β_u3 := by simp
            conv_rhs => rw [← ha]
            refine aeval_eq_of_eq_on_vars fun w hw ↦ ?_
            have hne : w ≠ w3Sub 2 := fun e ↦ hQ1_no2 (e ▸ hw); simp [hne]
          unfold clearOneSlot
          rw [hLR, map_mul, Derivation.leibniz, hae,
            pderiv_eq_zero_of_notMem_vars hQ1_no2]
          simp only [rename_id, AlgHom.id_apply, smul_eq_mul, mul_zero, add_zero]
          dsimp only [β_u3]; ring
        exact (mul_eq_zero.mp (hfac.symm.trans hcl2)).resolve_left hQ1_3_ne
      unfold clearOneSlot at hcl2_LR; simp only [rename_id, AlgHom.id_apply] at hcl2_LR
      obtain ⟨KR, hKR⟩ := dvd_of_linear_graph_rel hα_u3_ne hcop_u3 hLR_deg2 (sub_eq_zero.mp hcl2_LR)
      have hCR_fac : CR = (α_u3 * X (w3Sub 1) + β_u3) * (α_u3 * X (w3Sub 2) + β_u3) * KR := by
        rw [hLR, hKR]; ring
      -- Degree in `w1Sub 3`: `2 + deg_{u₃}(KR) ≤ 2`, hence `w1Sub 3 ∉ KR.vars`!
      have hKR_no_u3 : w1Sub 3 ∉ KR.vars := by
        by_cases h0 : KR = 0
        · rw [h0, vars_0]; exact Finset.notMem_empty _
        · have h12_ne := mul_ne_zero hQ1_3_ne hQ2_3_ne
          have hd := degreeOf_mul_eq (n := w1Sub 3) h12_ne h0
          rw [← hCR_fac, degreeOf_mul_eq (n := w1Sub 3) hQ1_3_ne hQ2_3_ne,
            hQ_u3_deg (w3Sub 1) (by decide), hQ_u3_deg (w3Sub 2) (by decide)] at hd
          exact (degreeOf_eq_zero_iff'' (w1Sub 3) KR).mp (by omega)
      -- Push to `T₀` to get `rename tripleCollapse KR = Q₃(u₁, y₃) * C_t0`, hence same on `H₁₂`!
      have htr_α3 : rename tripleCollapse α_u3 = α₀ := by
        dsimp only [α_u3, α₀]; rw [rename_rename]
        exact rename_eq_of_eq_on_vars fun v hv ↦ by
          rw [Finset.mem_singleton.mp (hα_subW hv)]; decide
      have htr_β3 : rename tripleCollapse β_u3 = β₀ := by
        dsimp only [β_u3, β₀]; rw [rename_rename]
        exact rename_eq_of_eq_on_vars fun v hv ↦ by
          rw [Finset.mem_singleton.mp (hβ_subW hv)]; decide
      have hKR_tr : rename tripleCollapse KR = (α₀ * X (w3Sub 3) + β₀) * C_t0 := by
        have h1 := congrArg (rename tripleCollapse) hCR_fac
        have hrc : rename tripleCollapse CR =
            clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) := by
          have hcomp := clearOneSlot_comp_coll tripleCollapse id (w3Sub 0) (by decide) α₀ β₀ R
          rw [Function.id_comp] at hcomp
          rw [← hcomp]
          unfold CR clearOneSlot
          simp only [map_sub, map_mul, rename_id, AlgHom.id_apply, htr_α3, htr_β3]
        rw [hrc, hCeq] at h1
        simp only [map_mul, map_add, rename_X, htr_α3, htr_β3,
          (by decide : tripleCollapse (w3Sub 1) = w3Sub 1),
          (by decide : tripleCollapse (w3Sub 2) = w3Sub 2)] at h1
        have hQ1_ne : α₀ * X (w3Sub 1) + β₀ ≠ 0 :=
          hQ_ne α₀ β₀ (w3Sub 1) hα₀_ne (fun hm ↦ absurd (hα₀_sub hm) (by decide))
            (fun hm ↦ absurd (hβ₀_sub hm) (by decide))
        have hQ2_ne : α₀ * X (w3Sub 2) + β₀ ≠ 0 :=
          hQ_ne α₀ β₀ (w3Sub 2) hα₀_ne (fun hm ↦ absurd (hα₀_sub hm) (by decide))
            (fun hm ↦ absurd (hβ₀_sub hm) (by decide))
        exact mul_left_cancel₀ (mul_ne_zero hQ1_ne hQ2_ne) (by linear_combination -h1)
      have hKR_h12 : rename h12Collapse KR = (α₀ * X (w3Sub 3) + β₀) * C_t0 := by
        rw [← hKR_tr]
        exact rename_eq_of_eq_on_vars fun v hv ↦
          (by decide : ∀ v : NonTop4, v ≠ w1Sub 3 → h12Collapse v = tripleCollapse v) v
            (fun e ↦ hKR_no_u3 (e ▸ hv))
      -- Push `hCR_fac` via `rename h12Collapse`!
      have hh12_α3 : rename h12Collapse α_u3 = α_u3 := by
        have h1 : rename h12Collapse α_u3 = rename id α_u3 :=
          rename_eq_of_eq_on_vars fun v hv ↦ by
            rw [Finset.mem_singleton.mp (hα_u3_sub hv)]; decide
        rwa [rename_id, AlgHom.id_apply] at h1
      have hh12_β3 : rename h12Collapse β_u3 = β_u3 := by
        have h1 : rename h12Collapse β_u3 = rename id β_u3 :=
          rename_eq_of_eq_on_vars fun v hv ↦ by
            rw [Finset.mem_singleton.mp (hβ_u3_sub hv)]; decide
        rwa [rename_id, AlgHom.id_apply] at h1
      have hh12_CR : clearOneSlot h12Collapse (w3Sub 0) α_u3 β_u3 R =
          (α_u3 * X (w3Sub 1) + β_u3) * (α_u3 * X (w3Sub 2) + β_u3) *
          (α₀ * X (w3Sub 3) + β₀) * C_t0 := by
        have h1 := congrArg (rename h12Collapse) hCR_fac
        have hrc : rename h12Collapse CR = clearOneSlot h12Collapse (w3Sub 0) α_u3 β_u3 R := by
          unfold CR clearOneSlot
          simp only [map_sub, map_mul, rename_id, AlgHom.id_apply, hh12_α3, hh12_β3]
        rw [hrc] at h1
        simp only [map_mul, map_add, rename_X, hh12_α3, hh12_β3, hKR_h12,
          (by decide : h12Collapse (w3Sub 1) = w3Sub 1),
          (by decide : h12Collapse (w3Sub 2) = w3Sub 2)] at h1
        rw [h1]; ring
      -- Conclude `clearOneSlot h12Collapse (w3Sub 3) α₀ β₀ R = 0` via two roots `μ(u₃) ≠ μ(u₁)`!
      have hu31_ne : (X (w1Sub 3) - X (w1Sub 1) : MvPolynomial NonTop4 K) ≠ 0 :=
        sub_ne_zero.mpr fun h0 ↦ (by decide : w1Sub 3 ≠ w1Sub 1) (X_injective h0)
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (mul_ne_zero hα₀_ne hα_u3_ne) hu31_ne) fun g0 hg0 ↦ ?_
      simp only [map_mul] at hg0
      have hα1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).1
      have hα3 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).2
      have hu31 := (mul_ne_zero_iff.mp hg0).2
      rw [map_sub, eval_X, eval_X] at hu31
      rw [eval_clearOneSlot h12Collapse (w3Sub 3) α₀ β₀ (hR _) g0 hα1]
      set r1 := -eval g0 β₀ / eval g0 α₀
      set r3 := -eval g0 β_u3 / eval g0 α_u3
      have hroot3 : eval (update (update (g0 ∘ h12Collapse) (w3Sub 3) r1) (w3Sub 0) r3) R = 0 := by
        set g1 := update g0 (w3Sub 3) r1
        have hα3_g1 : eval g1 α_u3 = eval g0 α_u3 :=
          eval_update_of_notMem_vars (fun hm ↦ absurd (hα_u3_sub hm) (by decide)) g0 r1
        have hβ3_g1 : eval g1 β_u3 = eval g0 β_u3 :=
          eval_update_of_notMem_vars (fun hm ↦ absurd (hβ_u3_sub hm) (by decide)) g0 r1
        have hα0_g1 : eval g1 α₀ = eval g0 α₀ :=
          eval_update_of_notMem_vars (fun hm ↦ absurd (hα₀_sub hm) (by decide)) g0 r1
        have hβ0_g1 : eval g1 β₀ = eval g0 β₀ :=
          eval_update_of_notMem_vars (fun hm ↦ absurd (hβ₀_sub hm) (by decide)) g0 r1
        have hev := congrArg (MvPolynomial.eval g1) hh12_CR
        rw [eval_clearOneSlot h12Collapse (w3Sub 0) α_u3 β_u3 (hR _) g1 (hα3_g1.symm ▸ hα3),
          hα3_g1, hβ3_g1] at hev
        have hQ3_0 : eval g1 (α₀ * X (w3Sub 3) + β₀) = 0 := by
          rw [map_add, map_mul, eval_X, hα0_g1, hβ0_g1]
          simp only [g1, update_self, r1]; field_simp [hα1]; ring
        rw [map_mul, map_mul, hQ3_0, mul_zero, zero_mul] at hev
        have h0 := (mul_eq_zero.mp hev).resolve_left hα3
        have hpt : update (g1 ∘ h12Collapse) (w3Sub 0) r3 =
            update (update (g0 ∘ h12Collapse) (w3Sub 3) r1) (w3Sub 0) r3 := by
          funext x
          by_cases hx0 : x = w3Sub 0
          · subst hx0; simp
          · by_cases hx3 : x = w3Sub 3
            · subst hx3; simp [comp_apply, g1, (by decide : h12Collapse (w3Sub 3) = w3Sub 3),
                (by decide : w3Sub 3 ≠ w3Sub 0)]
            · have hne3 : h12Collapse x ≠ w3Sub 3 :=
                (by decide : ∀ x : NonTop4, x ≠ w3Sub 3 → h12Collapse x ≠ w3Sub 3) x hx3
              simp [comp_apply, g1, update_of_ne hx0, update_of_ne hx3, update_of_ne hne3]
        rwa [hpt] at h0
      have hroot1 : eval (update (update (g0 ∘ h12Collapse) (w3Sub 3) r1) (w3Sub 0) r1) R = 0 := by
        rw [hα₀_eq_13, hβ₀_eq_13] at hΛ12
        have hev := congrArg (MvPolynomial.eval g0) hΛ12
        rw [map_zero, eval_clearTwoSlots h12Collapse (by decide) α₀ β₀
          (hR _) (hR _) g0 hα1] at hev
        have h0 := (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 hα1)
        rwa [update_comm (by decide : w3Sub 0 ≠ w3Sub 3)] at h0
      have hr31 : r3 ≠ r1 := by
        have hα3_eq : eval g0 α_u3 = eval (fun _ ↦ g0 (w1Sub 3)) α := by
          rw [hsw_ev shiftToU3Equiv α hα_subW]; simp
        have hβ3_eq : eval g0 β_u3 = eval (fun _ ↦ g0 (w1Sub 3)) β := by
          rw [hsw_ev shiftToU3Equiv β hβ_subW]; simp
        dsimp only [r1, r3]; rw [hα3_eq, hβ3_eq, hα₀_ev g0, hβ₀_ev g0]
        exact mobius_val_ne_of_ne hα hcop hα_subW hβ_subW hα_W hβ_W hnc
          (sub_ne_zero.mp hu31) (hα3_eq ▸ hα3) (hα₀_ev g0 ▸ hα1)
      rw [eval_eq_zero_of_two_roots_deg_le_one (hR (w3Sub 0)) hr31 hroot3 hroot1, mul_zero]
    have hW12_0 : rename h12Collapse (wronskianSub P (w3Sub 3)) = 0 :=
      wronskian_rename_eq_zero_of_clearOneSlot_pair h (by decide) (by decide) hα₀_ne
        (hcl_H12 (topASub P) CA hAdeg hCA_eq hL12A
          (fun gp h1 h2 ↦ (hlocus23 gp h1 h2).1) (fun gp h1 h2 ↦ (hlocus13 gp h1 h2).1))
        (hcl_H12 (topBSub P) CB hBdeg hCB_eq hL12B
          (fun gp h1 h2 ↦ (hlocus23 gp h1 h2).2) (fun gp h1 h2 ↦ (hlocus13 gp h1 h2).2))
    exact h12Alive_y3 h hW12_0
  · -- ========================================================================
    -- CASE 4: 3-block cross-ratio (`mA_D(t,t,t) = mB_D(t,t,t) = 0`, `B₃` nonzero & proportional)
    -- ========================================================================
    obtain ⟨hdiag0, hB3_ne, hB3_prop, halive23⟩ := hCase4
    obtain ⟨hno_u2, hlocus23⟩ := pi23_branch1A_locus_of_w02_or_w03_alive h hα hcop hα_subW hβ_subW
      hα_W hβ_W hnc hL23A hL23B hg_ne hmA_ne hMA_gm hMB_gm hm_cop hmA_sub hmB_sub hm_deg
      hMA_cl hMB_cl halive23
    have hmA_eq_D := rename_diagCollapse_eq_self_of_notMem_u2 hmA_sub hno_u2.1
    have hmB_eq_D := rename_diagCollapse_eq_self_of_notMem_u2 hmB_sub hno_u2.2
    rw [hmA_eq_D, hmB_eq_D] at hdiag0 hB3_ne hB3_prop
    -- Step 4a: `rename collB3Map mA ≠ 0` (otherwise `mB|_{B₃} = 0` too by `hB3_prop`)
    have hmA_B3_ne : rename collB3Map mA ≠ 0 := by
      intro h0
      have hα1_ne : rename swapW12W01Equiv α ≠ 0 :=
        (map_ne_zero_iff _ (rename_injective _ swapW12W01Equiv.injective)).mpr hα
      have hB0 : rename collB3Map mB = 0 := by
        have hprod : rename collB3Map mB * rename swapW12W01Equiv α = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g0 _ ↦ ?_
          rw [map_mul, eval_rename]
          have heq : (g0 ∘ collB3Map) w01 = (g0 ∘ collB3Map) w02 := by
            simp [comp_apply, collB3Map, (by decide : w01 ≠ w02)]
          have hp := hB3_prop (g0 ∘ collB3Map) heq
          have hA0' : eval (g0 ∘ collB3Map) mA = 0 := by
            have := congrArg (MvPolynomial.eval g0) h0; rwa [map_zero, eval_rename] at this
          rw [hA0', zero_mul] at hp
          have hαc : eval (g0 ∘ collB3Map) (rename swapW12W01Equiv α) =
              eval g0 (rename swapW12W01Equiv α) := by
            rw [hsw_ev swapW12W01Equiv α hα_subW, hsw_ev swapW12W01Equiv α hα_subW]
            simp [comp_apply, collB3Map, (by decide : swapW12W01Equiv wW = w01),
              (by decide : w01 ≠ w02)]
          rw [← hαc]; exact hp.symm
        exact (mul_eq_zero.mp hprod).resolve_right hα1_ne
      obtain ⟨g0, hge, hne⟩ := hB3_ne
      have hg_coll : g0 ∘ collB3Map = g0 := funext fun v ↦ by
        dsimp only [comp_apply, collB3Map]; split_ifs with h'
        · subst h'; exact hge
        · rfl
      rcases hne with hA | hB
      · exact hA (by have := congrArg (MvPolynomial.eval g0) h0; rwa [map_zero, eval_rename, hg_coll] at this)
      · exact hB (by have := congrArg (MvPolynomial.eval g0) hB0; rwa [map_zero, eval_rename, hg_coll] at this)
    -- Step 4b: `q1A := rename phiH12Map1 mA ≠ 0` and coprime `(qA, qB) := rename phiH12Map2Equiv (mA, mB)`
    set q1A := rename phiH12Map1 mA
    have hq1A_ne : q1A ≠ 0 := by
      have hfac : q1A = rename phiH12Map1 (rename collB3Map mA) := by
        dsimp only [q1A]; rw [rename_rename]
        exact rename_eq_of_eq_on_vars fun v hv ↦
          (by decide : ∀ v ∈ fiveSurvivingVars, v ≠ w1Sub 2 →
            phiH12Map1 v = phiH12Map1 (collB3Map v)) v (hmA_sub hv) (fun e ↦ hno_u2.1 (e ▸ hv))
      rw [hfac]
      have hsub3 : (rename collB3Map mA).vars ⊆ ({w1Sub 0, w01, w03} : Finset NonTop4) := by
        intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename collB3Map mA hv)
        exact (by decide : ∀ u ∈ fiveSurvivingVars, u ≠ w1Sub 2 →
          collB3Map u ∈ ({w1Sub 0, w01, w03} : Finset NonTop4)) u (hmA_sub hu) (fun e ↦ hno_u2.1 (e ▸ hu))
      exact fun h0 ↦ hmA_B3_ne <| rename_eq_zero_of_injOn_vars hsub3
        (fun x hx y hy hxy ↦ by
          rw [Finset.mem_coe] at hx hy; revert x hx y hy hxy; decide) h0
    set qA := rename phiH12Map2Equiv mA
    set qB := rename phiH12Map2Equiv mB
    have hqA_ne : qA ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ phiH12Map2Equiv.injective)).mpr hmA_ne
    have hq_cop := coprime_rename_of_equiv phiH12Map2Equiv hm_cop
    -- Step 4c: Restrict `hlocus23` to `H₁₂` (`gp = g0 ∘ h12Collapse`) → `clearOneSlot id (w3Sub 1) qA qB (M12A, M12B) = (0, 0)`!
    have hQ3_ne : α₀ * X (w3Sub 3) + β₀ ≠ 0 :=
      hQ_ne α₀ β₀ (w3Sub 3) hα₀_ne (fun hm ↦ absurd (hα₀_sub hm) (by decide))
        (fun hm ↦ absurd (hβ₀_sub hm) (by decide))
    have hcl_M12 (R M12 : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
        (hM12_d1 : M12.degreeOf (w3Sub 1) ≤ 1)
        (hM12_cl : clearOneSlot h12Collapse (w3Sub 0)
          (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) R =
            (rename shiftS1ToH13 α * X (w3Sub 3) + rename shiftS1ToH13 β) * M12)
        (hloc_R : ∀ gp : NonTop4 → K,
          let m1 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 1
            else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
          let m2 : NonTop4 → NonTop4 := fun v ↦
            if v = w1Sub 0 then bSub else if v = w01 then w1Sub 0
            else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
          eval (gp ∘ m1) mA ≠ 0 → eval (gp ∘ m2) mA ≠ 0 →
          eval (update (update gp (w3Sub 0) (-eval (gp ∘ m1) mB / eval (gp ∘ m1) mA))
            (w3Sub 1) (-eval (gp ∘ m2) mB / eval (gp ∘ m2) mA)) R = 0) :
        clearOneSlot id (w3Sub 1) qA qB M12 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (mul_ne_zero hα₀_ne hQ3_ne) (mul_ne_zero hq1A_ne hqA_ne)) fun g0 hg0 ↦ ?_
      simp only [map_mul] at hg0
      have hα1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).1
      have hq3 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).1).2
      have hq1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).2).1
      have hqa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hg0).2).2
      rw [eval_clearOneSlot id (w3Sub 1) qA qB hM12_d1 g0 hqa, Function.comp_id]
      let m1 : NonTop4 → NonTop4 := fun v ↦
        if v = w1Sub 0 then bSub else if v = w01 then w1Sub 1
        else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
      let m2 : NonTop4 → NonTop4 := fun v ↦
        if v = w1Sub 0 then bSub else if v = w01 then w1Sub 0
        else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v
      have hm1_ev (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) (h2 : w1Sub 2 ∉ F.vars) :
          eval ((g0 ∘ h12Collapse) ∘ m1) F = eval g0 (rename phiH12Map1 F) := by
        rw [eval_rename]
        refine eval_eq_of_eq_on_vars fun v hv ↦ by
          have heq : h12Collapse (m1 v) = phiH12Map1 v :=
            (by decide : ∀ v ∈ fiveSurvivingVars, v ≠ w1Sub 2 →
              h12Collapse (if v = w1Sub 0 then bSub else if v = w01 then w1Sub 1
                else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v) =
                phiH12Map1 v) v (hF hv) (fun e ↦ h2 (e ▸ hv))
          simp [comp_apply, heq]
      have hm2_ev (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) (h2 : w1Sub 2 ∉ F.vars) :
          eval ((g0 ∘ h12Collapse) ∘ m2) F = eval g0 (rename phiH12Map2Equiv F) := by
        rw [eval_rename]
        refine eval_eq_of_eq_on_vars fun v hv ↦ by
          have heq : h12Collapse (m2 v) = phiH12Map2Equiv v :=
            (by decide : ∀ v ∈ fiveSurvivingVars, v ≠ w1Sub 2 →
              h12Collapse (if v = w1Sub 0 then bSub else if v = w01 then w1Sub 0
                else if v = w02 then w1Sub 2 else if v = w03 then w1Sub 3 else v) =
                phiH12Map2Equiv v) v (hF hv) (fun e ↦ h2 (e ▸ hv))
          simp [comp_apply, heq]
      have hm1_ne : eval ((g0 ∘ h12Collapse) ∘ m1) mA ≠ 0 := by rwa [hm1_ev mA hmA_sub hno_u2.1]
      have hm2_ne : eval ((g0 ∘ h12Collapse) ∘ m2) mA ≠ 0 := by rwa [hm2_ev mA hmA_sub hno_u2.1]
      have hrat1 : -eval ((g0 ∘ h12Collapse) ∘ m1) mB / eval ((g0 ∘ h12Collapse) ∘ m1) mA =
          -eval g0 β₀ / eval g0 α₀ := by
        have heq : ((g0 ∘ h12Collapse) ∘ m1) w01 = ((g0 ∘ h12Collapse) ∘ m1) w02 := by
          have h1 : h12Collapse (m1 w01) = w1Sub 1 := by dsimp only [m1]; decide
          have h2 : h12Collapse (m1 w02) = w1Sub 1 := by dsimp only [m1]; decide
          simp [comp_apply, h1, h2]
        have hp := hB3_prop ((g0 ∘ h12Collapse) ∘ m1) heq
        rw [hsw_ev swapW12W01Equiv β hβ_subW, hsw_ev swapW12W01Equiv α hα_subW] at hp
        have hv1 : ((g0 ∘ h12Collapse) ∘ m1) (swapW12W01Equiv wW) = g0 (w1Sub 1) := by
          have h1 : h12Collapse (m1 (swapW12W01Equiv wW)) = w1Sub 1 := by dsimp only [m1]; decide
          simp [comp_apply, h1]
        rw [hv1] at hp
        rw [hα₀_ev g0, hβ₀_ev g0]; rw [hα₀_ev g0] at hα1
        rw [div_eq_div_iff hm1_ne hα1]; linear_combination hp
      have hrat2 : -eval ((g0 ∘ h12Collapse) ∘ m2) mB / eval ((g0 ∘ h12Collapse) ∘ m2) mA =
          -eval g0 qB / eval g0 qA := by
        rw [hm2_ev mA hmA_sub hno_u2.1, hm2_ev mB hmB_sub hno_u2.2]
      have hloc := hloc_R (g0 ∘ h12Collapse) hm1_ne hm2_ne
      rw [hrat1, hrat2] at hloc
      -- Evaluate `hM12_cl` at `g1 := update g0 (w3Sub 1) (-eval g0 qB / eval g0 qA)`!
      set r1 := -eval g0 qB / eval g0 qA
      set g1 := update g0 (w3Sub 1) r1
      have hα0_g1 : eval g1 α₀ = eval g0 α₀ :=
        eval_update_of_notMem_vars (fun hm ↦ absurd (hα₀_sub hm) (by decide)) g0 r1
      have hβ0_g1 : eval g1 β₀ = eval g0 β₀ :=
        eval_update_of_notMem_vars (fun hm ↦ absurd (hβ₀_sub hm) (by decide)) g0 r1
      rw [hα₀_eq_13, hβ₀_eq_13] at hM12_cl
      have hev := congrArg (MvPolynomial.eval g1) hM12_cl
      rw [eval_clearOneSlot h12Collapse (w3Sub 0) α₀ β₀ (hR _) g1 (hα0_g1.symm ▸ hα1),
        hα0_g1, hβ0_g1, map_mul] at hev
      have hpt : update (g1 ∘ h12Collapse) (w3Sub 0) (-eval g0 β₀ / eval g0 α₀) =
          update (update (g0 ∘ h12Collapse) (w3Sub 0) (-eval g0 β₀ / eval g0 α₀)) (w3Sub 1) r1 := by
        funext x
        by_cases hx1 : x = w3Sub 1
        · subst hx1
          simp [comp_apply, g1, (by decide : h12Collapse (w3Sub 1) = w3Sub 1),
            (by decide : w3Sub 1 ≠ w3Sub 0)]
        · by_cases hx0 : x = w3Sub 0
          · subst hx0; simp [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1)]
          · have hne1 : h12Collapse x ≠ w3Sub 1 :=
              (by decide : ∀ x : NonTop4, x ≠ w3Sub 1 → h12Collapse x ≠ w3Sub 1) x hx1
            simp [comp_apply, g1, update_of_ne hx1, update_of_ne hx0, update_of_ne hne1]
      rw [hpt, hloc, mul_zero] at hev
      have hq3_g1 : eval g1 (α₀ * X (w3Sub 3) + β₀) = eval g0 (α₀ * X (w3Sub 3) + β₀) := by
        simp only [map_add, map_mul, eval_X, hα0_g1, hβ0_g1, g1,
          update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1)]
      rw [hq3_g1] at hev
      have hM0 := (mul_eq_zero.mp hev.symm).resolve_left hq3
      rw [hM0, mul_zero]
    have hcl_M12A := hcl_M12 (topASub P) M12A hAdeg (hM12_deg _ (by decide)).1 hM12A_cl
      fun gp h1 h2 ↦ (hlocus23 gp h1 h2).1
    have hcl_M12B := hcl_M12 (topBSub P) M12B hBdeg (hM12_deg _ (by decide)).2 hM12B_cl
      fun gp h1 h2 ↦ (hlocus23 gp h1 h2).2
    unfold clearOneSlot at hcl_M12A hcl_M12B
    simp only [rename_id, AlgHom.id_apply] at hcl_M12A hcl_M12B
    have hdvdA := dvd_of_linear_graph_rel hqA_ne hq_cop (hM12_deg _ (by decide)).1 (sub_eq_zero.mp hcl_M12A)
    have hdvdB := dvd_of_linear_graph_rel hqA_ne hq_cop (hM12_deg _ (by decide)).2 (sub_eq_zero.mp hcl_M12B)
    -- Step 4d: `rename diagCollapse (qA * X (w3Sub 1) + qB) = 0` by `hdiag0`!
    have hqD_zero : rename diagCollapse (qA * X (w3Sub 1) + qB) = 0 := by
      have hqD (F : MvPolynomial NonTop4 K) (hF : ∀ g0 : NonTop4 → K,
          g0 w01 = g0 w02 → g0 w02 = g0 w03 → eval g0 F = 0) :
          rename diagCollapse (rename phiH12Map2Equiv F) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
          (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g0 _ ↦ ?_
        rw [rename_rename, eval_rename]
        exact hF (g0 ∘ diagCollapse ∘ phiH12Map2Equiv)
          (by have h1 : diagCollapse (phiH12Map2Equiv w01) = w1Sub 0 := by decide
              have h2 : diagCollapse (phiH12Map2Equiv w02) = w1Sub 0 := by decide
              simp [comp_apply, h1, h2])
          (by have h2 : diagCollapse (phiH12Map2Equiv w02) = w1Sub 0 := by decide
              have h3 : diagCollapse (phiH12Map2Equiv w03) = w1Sub 0 := by decide
              simp [comp_apply, h2, h3])
      rw [map_add, map_mul, hqD mA (fun g0 h1 h2 ↦ (hdiag0 g0 h1 h2).1),
        hqD mB (fun g0 h1 h2 ↦ (hdiag0 g0 h1 h2).2), zero_mul, add_zero]
    -- Hence `rename diagCollapse (M12A, M12B) = (0, 0)`, killing `rename diagCollapse (CA, CB)`!
    have hkill_D (M12 C_t0 : MvPolynomial NonTop4 K) (hdvd : (qA * X (w3Sub 1) + qB) ∣ M12)
        (ht0 : rename tripleCollapse M12 = (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * C_t0) :
        rename diagCollapse C_t0 = 0 := by
      obtain ⟨r, hr⟩ := hdvd
      have hM0 : rename diagCollapse M12 = 0 := by rw [hr, map_mul, hqD_zero, zero_mul]
      have h1 := congrArg (rename diagCollapse) ht0
      rw [rename_rename, (funext (by decide) : diagCollapse ∘ tripleCollapse = diagCollapse),
        hM0, map_mul, map_mul, map_add, map_add, map_mul, map_mul, rename_X, rename_X,
        (by decide : diagCollapse (w3Sub 1) = w3Sub 1),
        (by decide : diagCollapse (w3Sub 2) = w3Sub 2)] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left
        (mul_ne_zero (hQD_ne _ (by decide)) (hQD_ne _ (by decide)))
    exact hCD_ne.elim
      (· (hkill_D M12A CA hdvdA hM12A_t0))
      (· (hkill_D M12B CB hdvdB hM12B_t0))

/-- **Complete pure-kernel closure of `GapLeafBetaClassAncSubcaseIINarrow K`**
over ANY infinite field `K` of arbitrary characteristic. -/
theorem gapLeafBetaClassAncSubcaseIINarrow [Infinite K] :
    GapLeafBetaClassAncSubcaseIINarrow K := by
  intro P h _ _ _ _ hS α β hhS hα hcop hα_subW hβ_subW hα_W hβ_W hnc hAeq hBeq
    hQ0_dvd hL23A hL23B hL13A hL13B hL12A hL12B CA CB MA MB hCAB_ne hCA_eq hCB_eq hMAB_ne
    hMA_cl hMB_cl hMA_t0 hMB_t0 hCD_ne hdead5 hdead4 h5var hS1 hS2 hS3 hhS1 hS1A hS1B
    hhS2 hS2A hS2B hhS3 hS3A hS3B
  exact classAnc_subcaseIINarrow_false_core P h hS α β hhS hα hcop hα_subW hβ_subW hα_W hβ_W
    hnc hAeq hBeq hQ0_dvd hL23A hL23B hL13A hL13B hL12A hL12B CA CB MA MB hCAB_ne hCA_eq hCB_eq
    hMAB_ne hMA_cl hMB_cl hMA_t0 hMB_t0 hCD_ne hdead5 hdead4 h5var hS1 hS2 hS3 hhS1 hS1A hS1B
    hhS2 hS2A hS2B hhS3 hS3A hS3B

/-- **Tag-free pure-kernel Class `(A-nc)` kill (`AllDegCandidate` ONLY — zero stratum tags!):**
Over ANY infinite field `K` of arbitrary characteristic, no `AllDegCandidate P` can factor on `S₁`
as `(A|_{S₁}, B|_{S₁}) = hS · (α, β)` with `hS ≠ 0`, `α ≠ 0`, coprime `(α, β)` supported in
`s1ClassAVars = {w1Sub 1, w2Sub 1 2}`, and at least one of `α, β` non-constant. -/
theorem classAnc_false_of_allDegCandidate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {hS α β : MvPolynomial NonTop4 K}
    (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q : MvPolynomial NonTop4 K, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β) :
    False := by
  obtain ⟨hL23A, hL23B⟩ :=
    s1_lambda23_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨hL13A, hL13B⟩ :=
    s1_lambda13_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨hL12A, hL12B⟩ :=
    s1_lambda12_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨hα_subW, hβ_subW, hα_W, hβ_W, CA, CB, hCAB_ne, _, _, _, hCA_eq, hCB_eq⟩ :=
    classAnc_mobius_and_t0_factor h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨MA, MB, hMAB_ne, hy0_MA, hy0_MB, hy1_MA, hy1_MB, hu3_MA, hu3_MB, hM_deg, hMA_eq, hMB_eq⟩ :=
    classAnc_h23_lambdaPrime_factor h hα hcop hα_subW hβ_subW hL23A hL23B
  have hH₀_zero : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α)
      (rename shiftS1GraphEquiv β) hS = 0 := by
    by_contra hne
    exact classAnc_subcaseI_false h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc hne
  have hQ0_dvd : (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS := by
    have hα₀_ne : rename shiftS1GraphEquiv α ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
    have hcop₀ := coprime_rename_of_equiv shiftS1GraphEquiv hcop
    have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
    have hAdeg : (topASub P).degreeOf (w3Sub 0) ≤ 1 :=
      degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le'' top4V w P).trans (h.multiAffine w)) _
    have hs1_deg : (rename s1Collapse4 (topASub P)).degreeOf (w3Sub 0) ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub P) (w3Sub 0) (by decide)
      have hfix : s1Collapse4 (w3Sub 0) = w3Sub 0 := by decide
      rw [hfix] at h1; exact h1.trans hAdeg
    have hhS_deg : hS.degreeOf (w3Sub 0) ≤ 1 :=
      (degreeOf_dvd_le hAS ⟨α, hAeq⟩ (w3Sub 0)).trans hs1_deg
    unfold clearOneSlot at hH₀_zero
    simp only [rename_id, AlgHom.id_apply] at hH₀_zero
    exact dvd_of_linear_graph_rel hα₀_ne hcop₀ hhS_deg (sub_eq_zero.mp hH₀_zero)
  have hdead5 : MA ≠ 0 → ∀ v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
      w2Sub 2 3 (by decide)} : Finset NonTop4), pderiv v MA * MB - MA * pderiv v MB = 0 := by
    intro hMA_ne v hv
    by_contra hWv
    set α₂₃ := rename shiftS1ToH23 α
    set β₂₃ := rename shiftS1ToH23 β
    have hα₂₃_eq : α₂₃ = rename swapW12U2Equiv α :=
      rename_eq_of_eq_on_vars fun u hu ↦ by
        rw [Finset.mem_singleton.mp (hα_subW hu)]; decide
    have hβ₂₃_eq : β₂₃ = rename swapW12U2Equiv β :=
      rename_eq_of_eq_on_vars fun u hu ↦ by
        rw [Finset.mem_singleton.mp (hβ_subW hu)]; decide
    have hα₂₃_ne : α₂₃ ≠ 0 := by
      rw [hα₂₃_eq]; exact (map_ne_zero_iff _ (rename_injective _ swapW12U2Equiv.injective)).mpr hα
    have hcop₂₃ : ∀ q, q ∣ α₂₃ → q ∣ β₂₃ → IsUnit q := by
      rw [hα₂₃_eq, hβ₂₃_eq]; exact coprime_rename_of_equiv swapW12U2Equiv hcop
    have hα₂₃_sub : α₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
      intro u hu; rw [hα₂₃_eq] at hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv α hu)
      rw [Finset.mem_singleton.mp (hα_subW hw)]; decide
    have hβ₂₃_sub : β₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
      intro u hu; rw [hβ₂₃_eq] at hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv β hu)
      rw [Finset.mem_singleton.mp (hβ_subW hw)]; decide
    have hnc₂₃ : α₂₃.vars.Nonempty ∨ β₂₃.vars.Nonempty := by
      rw [hα₂₃_eq, hβ₂₃_eq]
      rcases hnc with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact Or.inl ⟨swapW12U2Equiv u, (mem_vars_rename_of_injective swapW12U2Equiv.injective α u).mpr hu⟩
      · exact Or.inr ⟨swapW12U2Equiv u, (mem_vars_rename_of_injective swapW12U2Equiv.injective β u).mpr hu⟩
    exact piMu_false_of_slot_alive h hα₂₃_ne hcop₂₃ hα₂₃_sub hβ₂₃_sub hnc₂₃
      hL23A hL23B hMA_ne hy0_MA hy0_MB hy1_MA hy1_MB hu3_MA hu3_MB hM_deg hMA_eq hMB_eq hv hWv
  obtain ⟨hMA_t0, hMB_t0, hCD_ne⟩ :=
    classAnc_subcaseII_h23_to_t0 h hα hα_subW hβ_subW hCA_eq hCB_eq hMA_eq hMB_eq
  have hdead4 := classAnc_subcaseII_t0_dead4 h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
    hQ0_dvd hL23A hL23B hCAB_ne hCA_eq hCB_eq hMA_eq hMB_eq hdead5
  have h5var : MA ≠ 0 → ∃ g g' mA mB : MvPolynomial NonTop4 K,
      g ≠ 0 ∧ g' ≠ 0 ∧ mA ≠ 0 ∧
      MA = g * mA ∧ MB = g * mB ∧
      CA = g' * rename tripleCollapse mA ∧ CB = g' * rename tripleCollapse mB ∧
      (∀ q, q ∣ mA → q ∣ mB → IsUnit q) ∧
      mA.vars ⊆ fiveSurvivingVars ∧ mB.vars ⊆ fiveSurvivingVars ∧
      (∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1) ∧
      rename s1Collapse4 g' = 0 ∧ rename diagCollapse g' ≠ 0 :=
    fun hMA_ne ↦ classAnc_subcaseII_five_var_factor h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
      hQ0_dvd hL23A hL23B hCAB_ne hCA_eq hCB_eq hMA_eq hMB_eq hMA_ne (hdead5 hMA_ne)
  obtain ⟨hS1, hhS1_ne, hS1A, hS1B⟩ :=
    exists_s1dir1_factor_of_classAnc h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
  obtain ⟨hS2, hhS2_ne, hS2A, hS2B⟩ :=
    exists_s1dir2_factor_of_classAnc h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
  obtain ⟨hS3, hhS3_ne, hS3A, hS3B⟩ :=
    exists_s1dir3_factor_of_classAnc h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
  exact classAnc_subcaseIINarrow_false_core P h hS α β hhS hα hcop hα_subW hβ_subW hα_W hβ_W
    hnc hAeq hBeq hQ0_dvd hL23A hL23B hL13A hL13B hL12A hL12B CA CB MA MB hCAB_ne hCA_eq hCB_eq
    hMAB_ne hMA_eq hMB_eq hMA_t0 hMB_t0 hCD_ne hdead5 hdead4 h5var hS1 hS2 hS3 hhS1_ne hS1A hS1B
    hhS2_ne hS2A hS2B hhS3_ne hS3A hS3B

/-- **Complete pure-kernel closure of `GapLeafBetaClassAncSubcaseII K`** (arbitrary characteristic). -/
theorem gapLeafBetaClassAncSubcaseII [Infinite K] : GapLeafBetaClassAncSubcaseII K :=
  gapLeafBetaClassAncSubcaseII_of_narrow gapLeafBetaClassAncSubcaseIINarrow

/-- **Complete pure-kernel closure of `GapLeafBetaClassAncNarrow K`** (arbitrary characteristic). -/
theorem gapLeafBetaClassAncNarrow [Infinite K] : GapLeafBetaClassAncNarrow K :=
  gapLeafBetaClassAncNarrow_of_subcaseII gapLeafBetaClassAncSubcaseII

/-- **Complete pure-kernel closure of `GapLeafBetaClassAnc K` (Class (A-nc) of Leaf beta H2)**
over ANY infinite field `K` of arbitrary characteristic (`[propext, Classical.choice, Quot.sound]`). -/
theorem gapLeafBetaClassAnc [Infinite K] : GapLeafBetaClassAnc K :=
  gapLeafBetaClassAnc_of_narrow gapLeafBetaClassAncNarrow

end LeafBetaH2SubcaseIIKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
