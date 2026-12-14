module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaPhi2Proj

/-!
# UFD, variable-elimination, and cleared-graph tools (`LeafBetaUFD`)

Shared algebraic engine for Lemmas 9, 10, 11, 12, 13 of `draft-1.md` of round
`o1-leaf-beta-caseb-empty-20261201`:

* `eval_eq_of_eq_on_vars`, `rename_eq_of_eq_on_vars`, `aeval_eq_of_eq_on_vars`,
  `rename_eq_zero_of_injOn_vars`, `mem_vars_rename_of_injective`;
* `exists_coprime_factor`, `notMem_vars_of_coprime_wron_zero`,
  `irreducible_linear_graph`, `dvd_of_linear_graph_rel`;
* `clearTwoSlots`, `clearOneSlot`, `eval_clearTwoSlots`, `eval_clearOneSlot`,
  `clearTwoSlots_mul_of_disjoint`, `clearOneSlot_pair_ne_zero`;
* `exists_s1_coprime_pair`: on `S₁`, `A|_{S₁} = hS * α`, `B|_{S₁} = hS * β` with `(α, β)` coprime,
  `α.vars, β.vars ⊆ s1Alive4 = {b, U, W, y₀}`, `y₀ ∉ hS.vars`, and `W_{y₀}(α, β) ≠ 0`.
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

section LeafBetaUFD

variable {K : Type*} [Field K]

/-! ## 1. Variable-support and renaming lemmas -/

theorem eval_eq_of_eq_on_vars {σ : Type*} {f : MvPolynomial σ K} {g₁ g₂ : σ → K}
    (h : ∀ v ∈ f.vars, g₁ v = g₂ v) : eval g₁ f = eval g₂ f := by
  classical
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  rw [h v ((mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)]

theorem rename_eq_of_eq_on_vars {σ τ : Type*} {f : MvPolynomial σ K} {g₁ g₂ : σ → τ}
    (h : ∀ v ∈ f.vars, g₁ v = g₂ v) : rename g₁ f = rename g₂ f := by
  classical
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [rename_monomial, rename_monomial]
  refine congrArg (fun m ↦ monomial m (f.coeff d)) ?_
  simp only [Finsupp.mapDomain]
  refine Finsupp.sum_congr fun v hv ↦ ?_
  rw [h v ((mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)]

theorem aeval_eq_of_eq_on_vars {σ τ : Type*} {f : MvPolynomial σ K}
    {g₁ g₂ : σ → MvPolynomial τ K} (h : ∀ v ∈ f.vars, g₁ v = g₂ v) :
    aeval g₁ f = aeval g₂ f := by
  classical
  rw [f.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [aeval_monomial, aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun v hv ↦ ?_
  rw [h v ((mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)]

theorem rename_eq_zero_of_injOn_vars {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] [Infinite K]
    {s : Finset σ} {f : σ → τ} {p : MvPolynomial σ K}
    (hp : p.vars ⊆ s) (hinj : Set.InjOn f (s : Set σ)) (h0 : rename f p = 0) : p = 0 := by
  classical
  by_contra hne
  obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
  let q : τ → K := fun t ↦ if h : ∃ u ∈ s, f u = t then g (Classical.choose h) else 0
  have hq0 := congrArg (MvPolynomial.eval q) h0
  rw [eval_rename, map_zero] at hq0
  apply hg
  rw [← hq0]
  refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
  have hex : ∃ u' ∈ s, f u' = f u := ⟨u, hp hu, rfl⟩
  simp only [comp_apply, q, dif_pos hex]
  exact congrArg g (hinj (Classical.choose_spec hex).1 (hp hu) (Classical.choose_spec hex).2).symm

theorem mem_vars_rename_of_injective {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → τ} (hf : Injective f) (p : MvPolynomial σ K) (v : σ) :
    f v ∈ (rename f p).vars ↔ v ∈ p.vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_degreeOf_ne_zero,
    degreeOf_rename_of_injective hf]

theorem pderiv_eq_zero_of_notMem_vars {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {v : σ} (hv : v ∉ f.vars) : pderiv v f = 0 := by
  have h0 : f.degreeOf v = 0 := by
    by_contra hne; exact hv (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  rw [f.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hd0 : d v = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hd).trans (le_of_eq h0))
  rw [pderiv_monomial, hd0, Nat.cast_zero, mul_zero, monomial_zero]

theorem notMem_vars_of_pderiv_eq_zero_of_deg_le_one {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {v : σ} (hdeg : f.degreeOf v ≤ 1) (hp : pderiv v f = 0) :
    v ∉ f.vars := by
  intro hv
  have h1 : f.degreeOf v = 1 := by
    have := mem_vars_iff_degreeOf_ne_zero.mp hv; omega
  obtain ⟨d, hd, hdv⟩ : ∃ d ∈ f.support, d v = 1 := by
    rw [degreeOf_eq_sup] at h1
    have hne : f.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sup_empty] at h1; exact one_ne_zero h1.symm
    obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup f.support hne (fun m ↦ m v)
    exact ⟨d, hd, hmax.symm.trans h1⟩
  have hc : (pderiv v f).coeff (d - Finsupp.single v 1) = f.coeff d := by
    rw [coeff_pderiv]
    have hadd : d - Finsupp.single v 1 + Finsupp.single v 1 = d := by
      ext w
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hw : v = w
      · subst hw; simp [hdv]
      · simp [hw]
    rw [hadd]
    have hs : (d - Finsupp.single v 1 : σ →₀ ℕ) v = 0 := by simp [Finsupp.tsub_apply, hdv]
    rw [hs, Nat.cast_zero, zero_add, mul_one]
  rw [hp] at hc
  simp only [AddMonoidAlgebra.coeff_zero] at hc
  exact (mem_support_iff.mp hd) hc.symm

theorem eq_add_X_mul_pderiv_of_degreeOf_le_one {σ : Type*} [DecidableEq σ] [Infinite K]
    {f : MvPolynomial σ K} {v : σ} (hdeg : f.degreeOf v ≤ 1) :
    f = aeval (fun w ↦ if w = v then (0 : MvPolynomial σ K) else X w) f + X v * pderiv v f := by
  classical
  refine MvPolynomial.funext fun g ↦ ?_
  rw [map_add, map_mul, eval_X, eval_aeval_eq]
  have hup : (fun w ↦ eval g (if w = v then (0 : MvPolynomial σ K) else X w)) = update g v 0 := by
    funext w; by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  rw [hup]
  have hlin := eval_update_of_degreeOf_le_one hdeg g (g v)
  rw [update_eq_self] at hlin
  linear_combination hlin

theorem degreeOf_dvd_le {σ : Type*} [DecidableEq σ] {a b : MvPolynomial σ K}
    (hb : b ≠ 0) (hdvd : a ∣ b) (v : σ) : a.degreeOf v ≤ b.degreeOf v := by
  obtain ⟨c, rfl⟩ := hdvd
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [degreeOf_mul_eq ha hc]
  exact Nat.le_add_right _ _

theorem notMem_vars_of_dvd {σ : Type*} [DecidableEq σ] {a b : MvPolynomial σ K}
    (hb : b ≠ 0) (hdvd : a ∣ b) {v : σ} (hv : v ∉ b.vars) : v ∉ a.vars := by
  intro hva
  have h1 := mem_vars_iff_degreeOf_ne_zero.mp hva
  have h2 := degreeOf_dvd_le hb hdvd v
  have h3 : b.degreeOf v = 0 := by
    by_contra hne; exact hv (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  omega

theorem eq_C_of_isUnit {σ : Type*} {f : MvPolynomial σ K} (hu : IsUnit f) :
    f = C (f.coeff 0) := by
  classical
  ext d
  rw [coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hd]
    exact ((MvPolynomial.isUnit_iff.mp hu).2 d hd).eq_zero

theorem exists_C_of_vars_empty {σ : Type*} [DecidableEq σ] {f : MvPolynomial σ K}
    (h : f.vars = ∅) : ∃ c : K, f = C c := by
  have htot : f.totalDegree = 0 := by
    rw [totalDegree]
    refine le_antisymm (Finset.sup_le fun d hd ↦ ?_) (Nat.zero_le _)
    rw [Finsupp.sum]
    have h0 : ∑ v ∈ d.support, d v = 0 := Finset.sum_eq_zero fun v hv ↦ by
      exfalso
      have hvm : v ∈ f.vars := (mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩
      rw [h] at hvm; exact Finset.notMem_empty v hvm
    exact le_of_eq h0
  exact ⟨f.coeff 0, totalDegree_eq_zero_iff_eq_C.mp htot⟩

/-- If `v ∈ a.vars`, then `a` has an irreducible factor containing `v`. -/
theorem exists_irred_dvd_mem_vars {σ : Type*} [DecidableEq σ] {a : MvPolynomial σ K} {v : σ}
    (ha : a ≠ 0) (hv : v ∈ a.vars) :
    ∃ q : MvPolynomial σ K, Irreducible q ∧ q ∣ a ∧ v ∈ q.vars := by
  classical
  obtain ⟨s, hs_irr, hs_ass⟩ := UniqueFactorizationMonoid.exists_prime_factors a ha
  obtain ⟨u, hu⟩ := hs_ass
  by_contra hnone
  push Not at hnone
  have hprod_ne : s.prod ≠ 0 := fun h0 ↦ ha (by rw [← hu, h0, zero_mul])
  have hprod_deg : s.prod.degreeOf v = 0 := by
    have hmem : ∀ q ∈ s, q.degreeOf v = 0 := by
      intro q hq
      have hq_irr := (hs_irr q hq).irreducible
      have hq_dvd : q ∣ a := by
        rw [← hu]
        exact dvd_mul_of_dvd_left (Multiset.dvd_prod hq) _
      by_contra hne
      exact hnone q hq_irr hq_dvd (mem_vars_iff_degreeOf_ne_zero.mpr hne)
    clear hu ha hnone hv hs_irr
    induction s using Multiset.induction with
    | empty => simp
    | cons q t ih =>
      rw [Multiset.prod_cons] at hprod_ne ⊢
      rw [degreeOf_mul_eq (left_ne_zero_of_mul hprod_ne) (right_ne_zero_of_mul hprod_ne),
        hmem q (Multiset.mem_cons_self q t),
        ih (right_ne_zero_of_mul hprod_ne) (fun r hr ↦ hmem r (Multiset.mem_cons_of_mem hr)),
        add_zero]
  have huC : (u : MvPolynomial σ K) = C ((u : MvPolynomial σ K).coeff 0) :=
    eq_C_of_isUnit u.isUnit
  have ha_deg : a.degreeOf v = 0 := by
    rw [← hu, huC, degreeOf_mul_eq hprod_ne (by rw [← huC]; exact u.ne_zero),
      hprod_deg, degreeOf_C, add_zero]
  exact mem_vars_iff_degreeOf_ne_zero.mp hv ha_deg

/-! ## 2. Coprime pairs and linear graph polynomials -/

theorem notMem_vars_of_coprime_wron_zero {σ : Type*} [DecidableEq σ] [Infinite K]
    {α β : MvPolynomial σ K} {v : σ} (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hαdeg : α.degreeOf v ≤ 1) (hβdeg : β.degreeOf v ≤ 1)
    (hw : α * pderiv v β = β * pderiv v α) :
    v ∉ α.vars ∧ v ∉ β.vars := by
  have hα_not : v ∉ α.vars := by
    intro hv
    obtain ⟨q, hq_irr, hqα, hqv⟩ := exists_irred_dvd_mem_vars hα hv
    have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hq_dvd_prod : q ∣ β * pderiv v α := by
      rw [← hw]; exact dvd_mul_of_dvd_left hqα _
    have hq_not_pd : ¬ q ∣ pderiv v α := by
      intro hpd
      by_cases hp0 : pderiv v α = 0
      · exact notMem_vars_of_pderiv_eq_zero_of_deg_le_one hαdeg hp0 hv
      · exact notMem_vars_of_dvd hp0 hpd (notMem_vars_pderiv_of_degreeOf_le_one hαdeg) hqv
    exact hq_irr.not_isUnit (hcop q hqα ((hq_prime.dvd_or_dvd hq_dvd_prod).resolve_right hq_not_pd))
  refine ⟨hα_not, ?_⟩
  have hpα : pderiv v α = 0 := pderiv_eq_zero_of_notMem_vars hα_not
  rw [hpα, mul_zero] at hw
  have hpβ : pderiv v β = 0 := (mul_eq_zero.mp hw).resolve_left hα
  exact notMem_vars_of_pderiv_eq_zero_of_deg_le_one hβdeg hpβ

theorem exists_coprime_factor {σ : Type*} [DecidableEq σ] (A B : MvPolynomial σ K) (hA : A ≠ 0) :
    ∃ h α β : MvPolynomial σ K, h ≠ 0 ∧ α ≠ 0 ∧ A = h * α ∧ B = h * β ∧
      ∀ q, q ∣ α → q ∣ β → IsUnit q := by
  classical
  let _ : GCDMonoid (MvPolynomial σ K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ K)
  set h := gcd A B
  have hh_ne : h ≠ 0 := fun h0 ↦ hA (by
    obtain ⟨c, hc⟩ := gcd_dvd_left A B
    rw [hc, show gcd A B = h from rfl, h0, zero_mul])
  obtain ⟨α, hα⟩ := gcd_dvd_left A B
  obtain ⟨β, hβ⟩ := gcd_dvd_right A B
  have hα_ne : α ≠ 0 := right_ne_zero_of_mul (hα ▸ hA)
  refine ⟨h, α, β, hh_ne, hα_ne, hα, hβ, fun q hqα hqβ ↦ ?_⟩
  have hhq : h * q ∣ h := dvd_gcd (hα ▸ mul_dvd_mul_left h hqα) (hβ ▸ mul_dvd_mul_left h hqβ)
  obtain ⟨r, hr⟩ := hhq
  have hqr : q * r = 1 := mul_left_cancel₀ hh_ne (by linear_combination -hr)
  exact isUnit_iff_exists_inv.mpr ⟨r, hqr⟩

theorem irreducible_linear_graph {σ : Type*} [DecidableEq σ] {α β : MvPolynomial σ K} {v : σ}
    (hα : α ≠ 0) (hαv : v ∉ α.vars) (hβv : v ∉ β.vars)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q) :
    Irreducible (α * X v + β) := by
  have hα0 : α.degreeOf v = 0 := by
    by_contra hne; exact hαv (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  have hβ0 : β.degreeOf v = 0 := by
    by_contra hne; exact hβv (mem_vars_iff_degreeOf_ne_zero.mpr hne)
  have hpd_self : pderiv v (α * X v + β) = α := by
    rw [map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hαv,
      pderiv_eq_zero_of_notMem_vars hβv]; simp
  have hdeg1 : (α * X v + β).degreeOf v = 1 := by
    have h1 : (α * X v).degreeOf v = 1 := by
      rw [degreeOf_mul_eq hα (X_ne_zero v), hα0, degreeOf_X]; simp
    have hle : (α * X v + β).degreeOf v ≤ 1 :=
      (degreeOf_add_le v _ _).trans (max_le (le_of_eq h1) (by omega))
    have hge : 1 ≤ (α * X v + β).degreeOf v := by
      by_contra hlt
      have h0' : (α * X v + β).degreeOf v = 0 := by omega
      have hnot : v ∉ (α * X v + β).vars := fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) h0'
      rw [pderiv_eq_zero_of_notMem_vars hnot] at hpd_self
      exact hα hpd_self.symm
    omega
  constructor
  · intro hu
    have hC := eq_C_of_isUnit hu
    rw [hC, degreeOf_C] at hdeg1; exact zero_ne_one hdeg1
  · intro a b hab
    have hne : α * X v + β ≠ 0 := fun h0 ↦ by rw [h0, degreeOf_zero] at hdeg1; exact zero_ne_one hdeg1
    have ha : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hne)
    have hb : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hne)
    have hdab : a.degreeOf v + b.degreeOf v = 1 := by
      rw [← degreeOf_mul_eq ha hb, ← hab, hdeg1]
    have hstep : ∀ c d : MvPolynomial σ K, α * X v + β = c * d → c.degreeOf v = 0 → IsUnit c := by
      intro c d hcd hc0
      have hc_not : v ∉ c.vars := fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hc0
      have hp := congrArg (pderiv v) hcd
      rw [hpd_self, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hc_not] at hp
      simp only [smul_eq_mul, mul_zero, add_zero] at hp
      have hcα : c ∣ α := ⟨pderiv v d, hp⟩
      let sub0 : σ → MvPolynomial σ K := fun w ↦ if w = v then 0 else X w
      have hev := congrArg (aeval sub0) hcd
      have hfix (f : MvPolynomial σ K) (hfv : v ∉ f.vars) : aeval sub0 f = f := by
        have h1 : aeval (X : σ → MvPolynomial σ K) f = f := by simp
        conv_rhs => rw [← h1]
        refine aeval_eq_of_eq_on_vars fun w hw ↦ ?_
        dsimp only [sub0]
        by_cases hwv : w = v
        · subst hwv; exact absurd hw hfv
        · simp [hwv]
      rw [map_add, map_mul, map_mul, hfix α hαv, hfix β hβv, hfix c hc_not] at hev
      have hxv : aeval sub0 (X v : MvPolynomial σ K) = 0 := by simp [sub0]
      rw [hxv, mul_zero, zero_add] at hev
      have hcβ : c ∣ β := ⟨aeval sub0 d, hev⟩
      exact hcop c hcα hcβ
    by_cases ha0 : a.degreeOf v = 0
    · exact Or.inl (hstep a b hab ha0)
    · have hb0 : b.degreeOf v = 0 := by omega
      exact Or.inr (hstep b a (hab.trans (mul_comm a b)) hb0)

theorem dvd_of_linear_graph_rel {σ : Type*} [DecidableEq σ] [Infinite K]
    {h α β : MvPolynomial σ K} {v : σ} (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q) (hhdeg : h.degreeOf v ≤ 1)
    (hrel : α * aeval (fun w ↦ if w = v then (0 : MvPolynomial σ K) else X w) h =
      β * pderiv v h) :
    (α * X v + β) ∣ h := by
  classical
  set h₀ := aeval (fun w ↦ if w = v then (0 : MvPolynomial σ K) else X w) h
  set h₁ := pderiv v h
  have hrelp : IsRelPrime α β := fun d hdα hdβ ↦ hcop d hdα hdβ
  have hα_dvd_h1 : α ∣ h₁ := hrelp.dvd_of_dvd_mul_left ⟨h₀, hrel.symm⟩
  obtain ⟨q, hq⟩ := hα_dvd_h1
  have hh0 : h₀ = β * q := mul_left_cancel₀ hα (by rw [hrel, hq]; ring)
  refine ⟨q, ?_⟩
  rw [eq_add_X_mul_pderiv_of_degreeOf_le_one hhdeg]
  show h₀ + X v * h₁ = (α * X v + β) * q
  rw [hh0, hq]; ring

/-- Preserving coprimeness under an `Equiv` (bijective `rename`). -/
theorem coprime_rename_of_equiv {σ : Type*} [DecidableEq σ] (e : σ ≃ σ)
    {α β : MvPolynomial σ K} (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q) :
    ∀ q, q ∣ rename e α → q ∣ rename e β → IsUnit q := by
  intro q hqα hqβ
  have h1 : rename e.symm q ∣ α := by
    have := map_dvd (rename e.symm) hqα
    rwa [rename_rename, Equiv.symm_comp_self, rename_id] at this
  have h2 : rename e.symm q ∣ β := by
    have := map_dvd (rename e.symm) hqβ
    rwa [rename_rename, Equiv.symm_comp_self, rename_id] at this
  have hu := hcop (rename e.symm q) h1 h2
  have hq : rename e (rename e.symm q) = q := by
    rw [rename_rename, Equiv.self_comp_symm, rename_id]; rfl
  rw [← hq]; exact hu.map (rename e)

/-! ## 3. Cleared two-slot and one-slot graph substitution -/

def clearTwoSlots {τ : Type*} [DecidableEq τ] (incl : NonTop4 → τ) (σ₁ σ₂ : NonTop4)
    (αg βg : MvPolynomial τ K) (R : MvPolynomial NonTop4 K) : MvPolynomial τ K :=
  let s1 : NonTop4 → MvPolynomial NonTop4 K := fun w ↦ if w = σ₁ then 0 else X w
  let s2 : NonTop4 → MvPolynomial NonTop4 K := fun w ↦ if w = σ₂ then 0 else X w
  let R00 := rename incl (aeval s1 (aeval s2 R))
  let R10 := rename incl (aeval s2 (pderiv σ₁ R))
  let R01 := rename incl (aeval s1 (pderiv σ₂ R))
  let R11 := rename incl (pderiv σ₁ (pderiv σ₂ R))
  αg ^ 2 * R00 - αg * βg * (R10 + R01) + βg ^ 2 * R11

theorem eval_clearTwoSlots {τ : Type*} [DecidableEq τ] (incl : NonTop4 → τ) {σ₁ σ₂ : NonTop4}
    (hne : σ₁ ≠ σ₂) (αg βg : MvPolynomial τ K) {R : MvPolynomial NonTop4 K}
    (h1 : R.degreeOf σ₁ ≤ 1) (h2 : R.degreeOf σ₂ ≤ 1) (g : τ → K) (ha : eval g αg ≠ 0) :
    eval g (clearTwoSlots incl σ₁ σ₂ αg βg R) =
      (eval g αg) ^ 2 *
        eval (update (update (g ∘ incl) σ₁ (-eval g βg / eval g αg)) σ₂ (-eval g βg / eval g αg)) R := by
  classical
  set z := -eval g βg / eval g αg
  set g0 := g ∘ incl
  have hlin2 := eval_update_of_degreeOf_le_one h2 (update g0 σ₁ z) z
  have hlin1_0 := eval_update_of_degreeOf_le_one h1 (update g0 σ₂ 0) z
  have hdeg_p2 : (pderiv σ₂ R).degreeOf σ₁ ≤ 1 := (degreeOf_pderiv_le' σ₂ σ₁ R).trans h1
  have hlin1_1 := eval_update_of_degreeOf_le_one hdeg_p2 g0 z
  have hupd_comm : update (update g0 σ₁ z) σ₂ 0 = update (update g0 σ₂ 0) σ₁ z :=
    update_comm hne z 0 g0
  have hR : eval (update (update g0 σ₁ z) σ₂ z) R =
      eval (update (update g0 σ₂ 0) σ₁ 0) R +
        z * (eval (update g0 σ₂ 0) (pderiv σ₁ R) + eval (update g0 σ₁ 0) (pderiv σ₂ R)) +
        z ^ 2 * eval g0 (pderiv σ₁ (pderiv σ₂ R)) := by
    rw [hlin2, hupd_comm, hlin1_0, hlin1_1]; ring
  rw [hR]
  unfold clearTwoSlots
  simp only [map_add, map_sub, map_mul, map_pow, eval_rename, eval_aeval_eq]
  have hfn1 (h : NonTop4 → K) :
      (fun w ↦ eval h (if w = σ₁ then (0 : MvPolynomial NonTop4 K) else X w)) = update h σ₁ 0 := by
    funext w; by_cases hw : w = σ₁
    · subst hw; simp
    · simp [hw]
  have hfn2 (h : NonTop4 → K) :
      (fun w ↦ eval h (if w = σ₂ then (0 : MvPolynomial NonTop4 K) else X w)) = update h σ₂ 0 := by
    funext w; by_cases hw : w = σ₂
    · subst hw; simp
    · simp [hw]
  rw [hfn2, hfn1, hfn2, update_comm hne]
  have hz : eval g αg * z = -eval g βg := mul_div_cancel₀ _ ha
  have hz2 : (eval g αg) ^ 2 * z ^ 2 = (eval g βg) ^ 2 := by
    calc (eval g αg) ^ 2 * z ^ 2 = (eval g αg * z) ^ 2 := by ring
      _ = (-eval g βg) ^ 2 := by rw [hz]
      _ = (eval g βg) ^ 2 := by ring
  calc eval g αg ^ 2 * eval (update (update g0 σ₂ 0) σ₁ 0) R -
        eval g αg * eval g βg * (eval (update g0 σ₂ 0) (pderiv σ₁ R) +
          eval (update g0 σ₁ 0) (pderiv σ₂ R)) +
        eval g βg ^ 2 * eval g0 (pderiv σ₁ (pderiv σ₂ R))
      = eval g αg ^ 2 * eval (update (update g0 σ₂ 0) σ₁ 0) R +
        eval g αg * (eval g αg * z) * (eval (update g0 σ₂ 0) (pderiv σ₁ R) +
          eval (update g0 σ₁ 0) (pderiv σ₂ R)) +
        (eval g αg ^ 2 * z ^ 2) * eval g0 (pderiv σ₁ (pderiv σ₂ R)) := by rw [hz, hz2]; ring
    _ = _ := by ring

def clearOneSlot {τ : Type*} [DecidableEq τ] (incl : NonTop4 → τ) (σ : NonTop4)
    (αg βg : MvPolynomial τ K) (f : MvPolynomial NonTop4 K) : MvPolynomial τ K :=
  αg * rename incl (aeval (fun w ↦ if w = σ then 0 else X w) f) -
    βg * rename incl (pderiv σ f)

theorem eval_clearOneSlot {τ : Type*} [DecidableEq τ] (incl : NonTop4 → τ) (σ : NonTop4)
    (αg βg : MvPolynomial τ K) {f : MvPolynomial NonTop4 K} (hdeg : f.degreeOf σ ≤ 1)
    (g : τ → K) (ha : eval g αg ≠ 0) :
    eval g (clearOneSlot incl σ αg βg f) =
      eval g αg * eval (update (g ∘ incl) σ (-eval g βg / eval g αg)) f := by
  classical
  have hlin := eval_update_of_degreeOf_le_one hdeg (g ∘ incl) (-eval g βg / eval g αg)
  rw [hlin]
  unfold clearOneSlot
  simp only [map_sub, map_mul, eval_rename, eval_aeval_eq]
  have hev : eval (fun w ↦ eval (g ∘ incl) (if w = σ then (0 : MvPolynomial NonTop4 K) else X w)) f =
      eval (update (g ∘ incl) σ 0) f := by
    refine congrArg (fun x ↦ eval x f) (funext fun w ↦ ?_)
    by_cases hw : w = σ
    · subst hw; simp
    · simp [hw]
  rw [hev]
  have hz : eval g αg * (-eval g βg / eval g αg) = -eval g βg := mul_div_cancel₀ _ ha
  linear_combination -eval (g ∘ incl) (pderiv σ f) * hz

theorem clearTwoSlots_mul_of_disjoint [Infinite K] {τ : Type*} [DecidableEq τ]
    (incl : NonTop4 → τ) {σ₁ σ₂ : NonTop4} (hne : σ₁ ≠ σ₂)
    {αg βg : MvPolynomial τ K} (hαg : αg ≠ 0)
    {h f : MvPolynomial NonTop4 K}
    (hh1 : σ₁ ∉ h.vars) (hh2 : h.degreeOf σ₂ ≤ 1)
    (hf1 : f.degreeOf σ₁ ≤ 1) (hf2 : σ₂ ∉ f.vars) :
    clearTwoSlots incl σ₁ σ₂ αg βg (h * f) =
      clearOneSlot incl σ₂ αg βg h * clearOneSlot incl σ₁ αg βg f := by
  have hdeg1 : (h * f).degreeOf σ₁ ≤ 1 := by
    by_cases h0 : h * f = 0
    · rw [h0, degreeOf_zero]; exact Nat.zero_le 1
    · rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
      have : h.degreeOf σ₁ = 0 := by by_contra hne'; exact hh1 (mem_vars_iff_degreeOf_ne_zero.mpr hne')
      omega
  have hdeg2 : (h * f).degreeOf σ₂ ≤ 1 := by
    by_cases h0 : h * f = 0
    · rw [h0, degreeOf_zero]; exact Nat.zero_le 1
    · rw [degreeOf_mul_eq (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)]
      have : f.degreeOf σ₂ = 0 := by by_contra hne'; exact hf2 (mem_vars_iff_degreeOf_ne_zero.mpr hne')
      omega
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hαg fun g hg ↦ ?_)
  rw [map_sub, map_mul, eval_clearTwoSlots incl hne αg βg hdeg1 hdeg2 g hg,
    eval_clearOneSlot incl σ₂ αg βg hh2 g hg, eval_clearOneSlot incl σ₁ αg βg hf1 g hg,
    map_mul]
  have hh_eq : eval (update (update (g ∘ incl) σ₁ (-eval g βg / eval g αg)) σ₂
      (-eval g βg / eval g αg)) h = eval (update (g ∘ incl) σ₂ (-eval g βg / eval g αg)) h := by
    rw [update_comm hne]
    exact eval_update_of_notMem_vars hh1 _ _
  have hf_eq : eval (update (update (g ∘ incl) σ₁ (-eval g βg / eval g αg)) σ₂
      (-eval g βg / eval g αg)) f = eval (update (g ∘ incl) σ₁ (-eval g βg / eval g αg)) f :=
    eval_update_of_notMem_vars hf2 _ _
  rw [hh_eq, hf_eq]; ring

theorem clearOneSlot_pair_ne_zero [Infinite K] {τ : Type*} [DecidableEq τ] (incl : NonTop4 → τ)
    (σ₁ : NonTop4) {αg βg : MvPolynomial τ K} (hαg : αg ≠ 0)
    {α β : MvPolynomial NonTop4 K} (hα1 : α.degreeOf σ₁ ≤ 1) (hβ1 : β.degreeOf σ₁ ≤ 1)
    (hw : rename incl (α * pderiv σ₁ β - β * pderiv σ₁ α) ≠ 0) :
    clearOneSlot incl σ₁ αg βg α ≠ 0 ∨ clearOneSlot incl σ₁ αg βg β ≠ 0 := by
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  apply hw
  set α0 := rename incl (aeval (fun w ↦ if w = σ₁ then (0 : MvPolynomial NonTop4 K) else X w) α)
  set α1 := rename incl (pderiv σ₁ α)
  set β0 := rename incl (aeval (fun w ↦ if w = σ₁ then (0 : MvPolynomial NonTop4 K) else X w) β)
  set β1 := rename incl (pderiv σ₁ β)
  have h1' : αg * α0 - βg * α1 = 0 := h1
  have h2' : αg * β0 - βg * β1 = 0 := h2
  have hW : rename incl (α * pderiv σ₁ β - β * pderiv σ₁ α) = α0 * β1 - β0 * α1 := by
    have hαeq := eq_add_X_mul_pderiv_of_degreeOf_le_one hα1
    have hβeq := eq_add_X_mul_pderiv_of_degreeOf_le_one hβ1
    have hsub : α * pderiv σ₁ β - β * pderiv σ₁ α =
        aeval (fun w ↦ if w = σ₁ then (0 : MvPolynomial NonTop4 K) else X w) α * pderiv σ₁ β -
          aeval (fun w ↦ if w = σ₁ then (0 : MvPolynomial NonTop4 K) else X w) β * pderiv σ₁ α := by
      calc α * pderiv σ₁ β - β * pderiv σ₁ α
          = (aeval (fun w ↦ if w = σ₁ then (0 : MvPolynomial NonTop4 K) else X w) α +
              X σ₁ * pderiv σ₁ α) * pderiv σ₁ β -
            (aeval (fun w ↦ if w = σ₁ then (0 : MvPolynomial NonTop4 K) else X w) β +
              X σ₁ * pderiv σ₁ β) * pderiv σ₁ α := by rw [← hαeq, ← hβeq]
        _ = _ := by ring
    rw [hsub, map_sub, map_mul, map_mul]
  rw [hW]
  refine (mul_eq_zero.mp (?_ : αg * (α0 * β1 - β0 * α1) = 0)).resolve_left hαg
  linear_combination β1 * h1' - α1 * h2'

/-! ## 4. The `S₁` coprime pair `(α, β)` -/

def s1Alive4 : Finset NonTop4 := {bSub, w1Sub 1, w2Sub 1 2 (by decide), w3Sub 0}

private theorem s1_uncollapsed_all : ∀ v : NonTop4, v ∈ s1Alive4 ∨
    v ∉ Set.range s1Collapse4 ∨
    (v ∈ ({w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide), w2Sub 0 3 (by decide),
      w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) ∧ ∀ y, s1Collapse4 y = v ↔ y = v) := by
  decide

private theorem rename_wronskianSub_eq_s1 {P : MvPolynomial (Vertex 4) K}
    {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
    rename s1Collapse4 (wronskianSub P v) =
      pderiv v (rename s1Collapse4 (topASub P)) * rename s1Collapse4 (topBSub P) -
        rename s1Collapse4 (topASub P) * pderiv v (rename s1Collapse4 (topBSub P)) := by
  have hpd (R : MvPolynomial NonTop4 K) :
      rename s1Collapse4 (pderiv v R) = pderiv v (rename s1Collapse4 R) := by
    have hcvv : s1Collapse4 v = v := (hcv v).mpr rfl
    conv_lhs => rw [R.as_sum, map_sum, map_sum]
    conv_rhs => rw [R.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [pderiv_monomial, rename_monomial, rename_monomial, pderiv_monomial]
    have hdv : (Finsupp.mapDomain s1Collapse4 d) v = d v := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v]
      · simp [hcvv]
      · intro x _ hxv; rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ absurd ((hcv x).mp h) hxv)]
      · intro hv'; simp [Finsupp.notMem_support_iff.mp hv']
    rw [hdv]
    by_cases h0 : d v = 0
    · simp [h0]
    · congr 1
      refine congrArg monomial ?_
      have hadd : (d - Finsupp.single v 1) + Finsupp.single v 1 = d := by
        ext w
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hw : v = w
        · subst hw; simp only [ite_true]; omega
        · simp [hw]
      have hmd : Finsupp.mapDomain s1Collapse4 d =
          Finsupp.mapDomain s1Collapse4 (d - Finsupp.single v 1) + Finsupp.single v 1 := by
        conv_lhs => rw [← hadd]
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hcvv]
      rw [hmd, add_tsub_cancel_right]
  rw [wronskianSub, map_sub, map_mul, map_mul, hpd, hpd]

theorem exists_s1_coprime_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    ∃ hS α β : MvPolynomial NonTop4 K,
      hS ≠ 0 ∧ α ≠ 0 ∧
      rename s1Collapse4 (topASub P) = hS * α ∧
      rename s1Collapse4 (topBSub P) = hS * β ∧
      (∀ q, q ∣ α → q ∣ β → IsUnit q) ∧
      α.vars ⊆ s1Alive4 ∧ β.vars ⊆ s1Alive4 ∧
      w3Sub 0 ∉ hS.vars ∧
      α * pderiv (w3Sub 0) β - β * pderiv (w3Sub 0) α ≠ 0 := by
  classical
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  obtain ⟨hS, α, β, hhS, hα, hAeq, hBeq, hcop⟩ :=
    exists_coprime_factor (rename s1Collapse4 (topASub P)) (rename s1Collapse4 (topBSub P)) hAS
  have hdead_7 : ∀ v ∈ ({w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide),
      w2Sub 0 3 (by decide), w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4),
      rename s1Collapse4 (wronskianSub P v) = 0 := by
    have hu0 := stratum5c_u0_dead_of_y0_alive h h5c hy0S
    have hw01 := stratum5c_w01_dead_of_y0_alive h h5c hy0S
    have hw02 := stratum5c_w02_dead_of_y0_alive h h5c hy0S
    have hw03 := stratum5c_w03_dead_of_y0_alive h h5c hy0S
    obtain ⟨hy1, hy2, hy3⟩ := stratum5c_y_dead_of_nvS1_zero h h5c
      ((nvS1_iff_rename_s1Collapse4 P 0).mpr hy0S)
    rw [nvS1_iff_rename_s1Collapse4, not_not] at hy1 hy2 hy3
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hu0
    · exact hw01
    · exact hw02
    · exact hw03
    · exact hy1
    · exact hy2
    · exact hy3
  have hwron_fac {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      rename s1Collapse4 (wronskianSub P v) = -(hS ^ 2 * (α * pderiv v β - β * pderiv v α)) := by
    rw [rename_wronskianSub_eq_s1 hcv, hAeq, hBeq, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul]; ring
  have hdeg_uncoll {v : NonTop4} (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      (rename s1Collapse4 (topASub P)).degreeOf v ≤ 1 ∧
        (rename s1Collapse4 (topBSub P)).degreeOf v ≤ 1 := by
    have hcvv : s1Collapse4 v = v := (hcv v).mpr rfl
    constructor
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub P) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1
      exact h1.trans (degreeOf_restrictNonTop_le
        (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v)
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topBSub P) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1
      exact h1.trans (degreeOf_restrictNonTop_le hMA v)
  have hαβ_sub : α.vars ⊆ s1Alive4 ∧ β.vars ⊆ s1Alive4 := by
    have hall (v : NonTop4) (hv : v ∉ s1Alive4) : v ∉ α.vars ∧ v ∉ β.vars := by
      rcases s1_uncollapsed_all v with h1 | h2 | ⟨hmem, hcv⟩
      · exact absurd h1 hv
      · have hnotA : v ∉ (rename s1Collapse4 (topASub P)).vars := fun hmem ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 _ hmem)
          exact h2 ⟨u, rfl⟩
        have hnotB : v ∉ (rename s1Collapse4 (topBSub P)).vars := fun hmem ↦ by
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 _ hmem)
          exact h2 ⟨u, rfl⟩
        refine ⟨notMem_vars_of_dvd hAS ⟨hS, by rw [hAeq, mul_comm]⟩ hnotA, ?_⟩
        by_cases hB0 : rename s1Collapse4 (topBSub P) = 0
        · have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq ▸ hB0)).resolve_left hhS
          rw [hβ0]; simp
        · exact notMem_vars_of_dvd hB0 ⟨hS, by rw [hBeq, mul_comm]⟩ hnotB
      · have hw0 := hdead_7 v hmem
        rw [hwron_fac hcv, neg_eq_zero] at hw0
        have hw' : α * pderiv v β = β * pderiv v α :=
          sub_eq_zero.mp ((mul_eq_zero.mp hw0).resolve_left (pow_ne_zero 2 hhS))
        obtain ⟨hdA, hdB⟩ := hdeg_uncoll hcv
        have hαdeg : α.degreeOf v ≤ 1 := (degreeOf_dvd_le hAS ⟨hS, by rw [hAeq, mul_comm]⟩ v).trans hdA
        have hβdeg : β.degreeOf v ≤ 1 := by
          by_cases hB0 : rename s1Collapse4 (topBSub P) = 0
          · have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq ▸ hB0)).resolve_left hhS
            rw [hβ0, degreeOf_zero]; exact Nat.zero_le 1
          · exact (degreeOf_dvd_le hB0 ⟨hS, by rw [hBeq, mul_comm]⟩ v).trans hdB
        exact notMem_vars_of_coprime_wron_zero hα hcop hαdeg hβdeg hw'
    exact ⟨fun v hv ↦ by by_contra h'; exact (hall v h').1 hv,
      fun v hv ↦ by by_contra h'; exact (hall v h').2 hv⟩
  have hcv0 : ∀ y, s1Collapse4 y = w3Sub 0 ↔ y = w3Sub 0 := by decide
  have hw0_ne : α * pderiv (w3Sub 0) β - β * pderiv (w3Sub 0) α ≠ 0 := by
    intro h0; apply hy0S; rw [hwron_fac hcv0, h0, mul_zero, neg_zero]
  have hy0_not_h : w3Sub 0 ∉ hS.vars := by
    intro hv
    have hh1 : 1 ≤ hS.degreeOf (w3Sub 0) :=
      Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hv)
    obtain ⟨hdA, hdB⟩ := hdeg_uncoll hcv0
    have hα0 : α.degreeOf (w3Sub 0) = 0 := by
      have h1 := degreeOf_mul_eq hhS hα (n := w3Sub 0)
      rw [← hAeq] at h1; omega
    have hβ0 : β.degreeOf (w3Sub 0) = 0 := by
      by_cases hβ : β = 0
      · rw [hβ, degreeOf_zero]
      · have h1 := degreeOf_mul_eq hhS hβ (n := w3Sub 0)
        rw [← hBeq] at h1; omega
    have hpα : pderiv (w3Sub 0) α = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ (mem_vars_iff_degreeOf_ne_zero.mp h') hα0)
    have hpβ : pderiv (w3Sub 0) β = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun h' ↦ (mem_vars_iff_degreeOf_ne_zero.mp h') hβ0)
    apply hw0_ne; rw [hpα, hpβ]; ring
  exact ⟨hS, α, β, hhS, hα, hAeq, hBeq, hcop, hαβ_sub.1, hαβ_sub.2, hy0_not_h, hw0_ne⟩

end LeafBetaUFD

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
