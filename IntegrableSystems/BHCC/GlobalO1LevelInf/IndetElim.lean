module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.LevelIdealMain
public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve

/-!
# Pure-Algebraic Single Indeterminacy Elimination for Stratum 5c (`(∞, ∞)`, All Degrees `d ≤ 16`)

This module builds the foundational pure-algebraic elimination engine for arbitrary-degree
(`d ≤ 16`) `AllDegCandidate` polynomials in Stratum 5c (`topA P ≡ 0 ∧ topB P ≡ 0`, i.e., `P ∈ I_{1,2}`)
over ANY infinite field `K` (no `[IsAlgClosed K]`, no Nullstellensatz, no `ε`-Taylor expansions!):

1. **Elementary multiaffine prime divisibility (`dvd_of_irred_degreeOf_eq_one_of_eval_zero`):**
   Via 15-line inductive pseudo-division in a degree-1 variable `w₀`, if `q : MvPolynomial σ K`
   is irreducible with `q.degreeOf w₀ = 1` and `F` vanishes at every zero of `q`, then `q ∣ F`.
2. **Coprimality & Full-Support Wronskian Nonvanishing (`wronskian4_ne_zero`):**
   For every irreducible, full-support, multiaffine `P`, `A = pderiv top4V P` and
   `B = evalZeroVar top4V P` share no non-unit common factor, and for every `v ≠ top4V`,
   `wronskian4 P v = (pderiv v A) * B - A * (pderiv v B) ≠ 0`.
3. **Universal Single Indeterminacy Elimination (`indet_elim_of_collapse`):**
   For EVERY `AllDegCandidate P` and EVERY coordinate-equality subspace `S_φ ⊂ K^{15}` on which
   both `A` and `B` vanish identically, for EVERY `j₀ ≠ i` in `Fin 5`, EVERY `c₀ : K`, and EVERY
   `a : InitialData 4 K` with `lower4 a j₀ ∈ S_φ`:
   ```
   eval a (crossSubst4 (polyFn P) j₀ c₀ i) = 0
   ```
   where `crossSubst4` replaces the `(j₀)`-th lower solve slot `(-lowerB4 j₀, lowerA4 j₀)` in
   upper face `i` by `(C c₀, 1)`.
4. **Möbius Surjectivity & Unconditional Exclusions:**
   - `not_leaf11_of_levelInf`: unconditionally kills the generic Stratum 5c regime (`A|_{S₁} ≠ 0`,
     `W₀|_{S₁} ≠ 0`, and some upper face `i ≠ 0` nonzero on `Σ₀(S₀)`), forcing every Stratum 5c
     candidate into the sharp 4-direction collapse `(α) ∨ (β) ∨ (γ)`!
   - `vanish_S_W2_3of6_of_vanish_REV_U2`: unconditionally proves that any `AllDegCandidate Q`
     vanishing on `REV(U₂) = {X_{1011} = X_{1101} = X_{1110}}` must also vanish on
     `S_{W₂, 3of6} = {X_{0011} = X_{0101} = X_{0110}}`!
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

/-! ## Section 1: Multiaffine pseudo-division & prime divisibility over any infinite field -/

section PrimeDivisibility

variable {K : Type*} [Field K]

/-- Set variable `w₀` to `0` in `MvPolynomial σ K`. -/
noncomputable def evalZeroVar {σ : Type*} [DecidableEq σ] (w₀ : σ) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun w ↦ if w = w₀ then 0 else X w

theorem eval_evalZeroVar {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (p : MvPolynomial σ K) (a : σ → K) :
    eval a (evalZeroVar w₀ p) = eval (update a w₀ 0) p := by
  unfold evalZeroVar
  rw [eval_aeval_eq]
  congr 2; funext w
  by_cases hw : w = w₀
  · subst hw; simp
  · simp [hw]

theorem notMem_vars_evalZeroVar {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (p : MvPolynomial σ K) : w₀ ∉ (evalZeroVar w₀ p).vars := by
  classical
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalZeroVar]
  | add f g hf hg =>
    rw [map_add]
    have hle := degreeOf_add_le w₀ (evalZeroVar w₀ f) (evalZeroVar w₀ g)
    omega
  | mul_X f w ih =>
    rw [map_mul]
    have hle := degreeOf_mul_le w₀ (evalZeroVar w₀ f) (evalZeroVar w₀ (X w))
    have hx : (evalZeroVar w₀ (X w : MvPolynomial σ K)).degreeOf w₀ = 0 := by
      unfold evalZeroVar; rw [aeval_X]
      split_ifs with hw
      · simp
      · exact degreeOf_X_of_ne (Ne.symm hw)
    omega

theorem notMem_vars_pderiv_of_degreeOf_le_one {σ : Type*} [DecidableEq σ] {w₀ : σ}
    {p : MvPolynomial σ K} (h : p.degreeOf w₀ ≤ 1) : w₀ ∉ (pderiv w₀ p).vars := by
  classical
  rw [mem_vars_iff_degreeOf_ne_zero, not_not]
  rw [degreeOf_eq_sup]
  refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) (Nat.zero_le _)
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single w₀ 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hle := (monomial_le_degreeOf w₀ hm').trans h
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

/-- Exact linear decomposition `p = X w₀ * pderiv w₀ p + evalZeroVar w₀ p` when `degreeOf w₀ p ≤ 1`. -/
theorem eq_X_mul_pderiv_add_evalZeroVar [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {w₀ : σ} {p : MvPolynomial σ K} (h : p.degreeOf w₀ ≤ 1) :
    p = X w₀ * pderiv w₀ p + evalZeroVar w₀ p := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial σ K)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub, map_add, map_mul, eval_X, eval_evalZeroVar]
  have h1 := eval_update_of_degreeOf_le_one h a (a w₀)
  rw [update_eq_self] at h1
  linear_combination h1

/-- Two evaluations of `p` agree whenever they agree on `p.vars`. -/
theorem eval_congr_vars {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ K}
    {a b : σ → K} (h : ∀ w ∈ p.vars, a w = b w) : eval a p = eval b p := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun w hw ↦ ?_
  dsimp only
  rw [h w ((mem_vars_iff_mem_support w).mpr ⟨d, hd, hw⟩)]

theorem eval_update_of_notMem_vars {σ : Type*} [DecidableEq σ] {w₀ : σ}
    {p : MvPolynomial σ K} (hw : w₀ ∉ p.vars) (a : σ → K) (t : K) :
    eval (update a w₀ t) p = eval a p := by
  refine eval_congr_vars fun w hmem ↦ ?_
  have hne : w ≠ w₀ := fun heq ↦ hw (heq ▸ hmem)
  exact update_of_ne hne t a

/-- Elementary inductive pseudo-division by `q = X w₀ * q₁ + q₀` in `MvPolynomial σ K`. -/
theorem pseudo_div_linear {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (q q₁ q₀ F : MvPolynomial σ K)
    (hq : q = X w₀ * q₁ + q₀) (hq₀ : w₀ ∉ q₀.vars) (hq₁ : w₀ ∉ q₁.vars) :
    ∃ (d : ℕ) (Q r : MvPolynomial σ K), w₀ ∉ r.vars ∧ q₁ ^ d * F = q * Q + r := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, 0, C c, ?_, by simp⟩
    simp [vars_C]
  | add f g ihf ihg =>
    obtain ⟨d₁, Q₁, r₁, hr₁, heq₁⟩ := ihf
    obtain ⟨d₂, Q₂, r₂, hr₂, heq₂⟩ := ihg
    refine ⟨d₁ + d₂, q₁ ^ d₂ * Q₁ + q₁ ^ d₁ * Q₂, q₁ ^ d₂ * r₁ + q₁ ^ d₁ * r₂, ?_, ?_⟩
    · intro hmem
      have hpow (k : ℕ) : w₀ ∉ (q₁ ^ k).vars := by
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [pow_succ]; intro hm
          rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
          · exact ihk h1
          · exact hq₁ h2
      rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with h1 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
        · exact hpow d₂ ha
        · exact hr₁ hb
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
        · exact hpow d₁ ha
        · exact hr₂ hb
    · rw [pow_add, mul_add]
      linear_combination q₁ ^ d₂ * heq₁ + q₁ ^ d₁ * heq₂
  | mul_X f w ih =>
    obtain ⟨d, Q, r, hr, heq⟩ := ih
    by_cases hww : w = w₀
    · rw [hww]
      refine ⟨d + 1, q₁ * Q * X w₀ + r, -(r * q₀), ?_, ?_⟩
      · intro hmem
        have hm' : w₀ ∈ (r * q₀).vars := by simpa [vars_neg] using hmem
        rcases Finset.mem_union.mp (vars_mul _ _ hm') with ha | hb
        · exact hr ha
        · exact hq₀ hb
      · rw [pow_succ]
        linear_combination q₁ * X w₀ * heq - r * hq
    · refine ⟨d, Q * X w, r * X w, ?_, ?_⟩
      · intro hmem
        rcases Finset.mem_union.mp (vars_mul _ _ hmem) with ha | hb
        · exact hr ha
        · rw [vars_X, Finset.mem_singleton] at hb
          exact hww hb.symm
      · linear_combination X w * heq

/-- **Elementary Multiaffine Prime Divisibility (No Nullstellensatz, No `IsAlgClosed`):**
Over ANY infinite field `K`, if `q : MvPolynomial σ K` is irreducible with `q.degreeOf w₀ = 1`
and `F` vanishes at every zero of `q`, then `q ∣ F`. -/
theorem dvd_of_irred_degreeOf_eq_one_of_eval_zero [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {q F : MvPolynomial σ K} {w₀ : σ}
    (hq_irr : Irreducible q) (hq_deg : q.degreeOf w₀ = 1)
    (hvan : ∀ a : σ → K, eval a q = 0 → eval a F = 0) :
    q ∣ F := by
  classical
  set q₁ := pderiv w₀ q
  set q₀ := evalZeroVar w₀ q
  have hq_le : q.degreeOf w₀ ≤ 1 := le_of_eq hq_deg
  have hq_eq : q = X w₀ * q₁ + q₀ := eq_X_mul_pderiv_add_evalZeroVar hq_le
  have hq₁_not : w₀ ∉ q₁.vars := notMem_vars_pderiv_of_degreeOf_le_one hq_le
  have hq₀_not : w₀ ∉ q₀.vars := notMem_vars_evalZeroVar w₀ q
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    have hq_eq' : q = q₀ := by rw [hq_eq, h0, mul_zero, zero_add]
    have hdeg0 : q.degreeOf w₀ = 0 := by
      rw [hq_eq', ← not_ne_iff, ← mem_vars_iff_degreeOf_ne_zero]
      exact hq₀_not
    omega
  obtain ⟨d, Q, r, hr_not, hdiv⟩ := pseudo_div_linear w₀ q q₁ q₀ F hq_eq hq₀_not hq₁_not
  have hr0 : r = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hq₁_ne fun a ha ↦ ?_
    let t : K := -(eval a q₀) / eval a q₁
    let a' : σ → K := update a w₀ t
    have hq1_a' : eval a' q₁ = eval a q₁ := eval_update_of_notMem_vars hq₁_not a t
    have hq0_a' : eval a' q₀ = eval a q₀ := eval_update_of_notMem_vars hq₀_not a t
    have hr_a' : eval a' r = eval a r := eval_update_of_notMem_vars hr_not a t
    have hqa' : eval a' q = 0 := by
      rw [hq_eq, map_add, map_mul, eval_X, hq1_a', hq0_a']
      simp only [a', update_self, t]
      field_simp [ha]
      ring
    have hFa' : eval a' F = 0 := hvan a' hqa'
    have hev := congrArg (MvPolynomial.eval a') hdiv
    simp only [map_mul, map_pow, map_add, hFa', hqa', zero_mul, mul_zero, zero_add, hr_a'] at hev
    exact hev.symm
  have hdvd_prod : q ∣ q₁ ^ d * F := ⟨Q, by rw [hdiv, hr0, add_zero]⟩
  have hprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  rcases hprime.dvd_or_dvd hdvd_prod with h1 | h2
  · exfalso
    have hqq1 : q ∣ q₁ := hprime.dvd_of_dvd_pow h1
    obtain ⟨u, hu⟩ := hqq1
    have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hq₁_ne)
    have hdeg_q1 : q₁.degreeOf w₀ = 0 := by
      rw [← not_ne_iff, ← mem_vars_iff_degreeOf_ne_zero]; exact hq₁_not
    have hdeg_mul := degreeOf_mul_eq hq_irr.ne_zero hu_ne (n := w₀)
    rw [← hu, hdeg_q1, hq_deg] at hdeg_mul
    omega
  · exact h2

/-- Retraction of a polynomial whose variables all lie in the range of an injection `e : σ → τ`. -/
theorem exists_rename_eq_of_vars_subset {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {e : σ → τ} (_he : Function.Injective e) {p : MvPolynomial τ K}
    (hsub : ∀ w ∈ p.vars, ∃ v : σ, e v = w) :
    ∃ p' : MvPolynomial σ K, rename e p' = p := by
  classical
  let g : τ → MvPolynomial σ K := fun w ↦
    if h : ∃ v : σ, e v = w then X (Classical.choose h) else 0
  refine ⟨aeval g p, ?_⟩
  have hcomp : ∀ q : MvPolynomial τ K, (∀ w ∈ q.vars, ∃ v : σ, e v = w) →
      rename e (aeval g q) = q := by
    intro q hq
    rw [q.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [monomial_eq, map_mul, map_mul, aeval_C, algebraMap_eq, rename_C]
    congr 1
    rw [Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    rw [map_pow, map_pow, aeval_X]
    have hmem : w ∈ q.vars := (mem_vars_iff_mem_support w).mpr ⟨d, hd, hw⟩
    have hex := hq w hmem
    simp only [g, hex, ↓reduceDIte, rename_X]
    rw [Classical.choose_spec hex]
  exact hcomp p hsub

/-- An injective variable renaming preserves irreducibility. -/
theorem irreducible_rename_of_injective {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {e : σ → τ} (he : Function.Injective e) {q : MvPolynomial σ K} (hq : Irreducible q) :
    Irreducible (rename e q) := by
  classical
  refine ⟨?_, ?_⟩
  · intro hu
    have hdeg0 : (rename e q).totalDegree = 0 := by
      obtain ⟨u, hu'⟩ := hu
      have hne : rename e q ≠ 0 := by rw [← hu']; exact Units.ne_zero u
      have hmul : rename e q * ((u⁻¹ : (MvPolynomial τ K)ˣ) : MvPolynomial τ K) = 1 := by
        rw [← hu']; exact Units.mul_inv u
      have hinv_ne : ((u⁻¹ : (MvPolynomial τ K)ˣ) : MvPolynomial τ K) ≠ 0 := Units.ne_zero u⁻¹
      by_contra hpos
      have hgt : 0 < (rename e q).totalDegree := Nat.pos_of_ne_zero hpos
      rw [totalDegree] at hgt
      obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ (rename e q).support, 0 < m.sum (fun _ k ↦ k) := by
        by_contra hall; push Not at hall
        have hle := Finset.sup_le fun m hm ↦ hall m hm
        omega
      obtain ⟨w, hwm⟩ : ∃ w, w ∈ m.support := by
        by_contra hempty
        have hm0 : m = 0 := Finsupp.support_eq_empty.mp
          (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hempty ⟨w, hw⟩)
        simp [hm0] at hmpos
      have hdpos : 0 < (rename e q).degreeOf w :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm))
          (monomial_le_degreeOf w hm)
      have hmd := degreeOf_mul_eq hne hinv_ne (n := w)
      rw [hmul, degreeOf_one] at hmd; omega
    have hq0 : q.totalDegree = 0 := by
      have := totalDegree_rename_le e q
      by_contra hqpos
      have hgt : 0 < q.totalDegree := Nat.pos_of_ne_zero hqpos
      rw [totalDegree] at hgt
      obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ q.support, 0 < m.sum (fun _ k ↦ k) := by
        by_contra hall; push Not at hall
        have hle := Finset.sup_le fun m hm ↦ hall m hm; omega
      obtain ⟨v, hvm⟩ : ∃ v, v ∈ m.support := by
        by_contra hempty
        have hm0 : m = 0 := Finsupp.support_eq_empty.mp
          (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hempty ⟨v, hv⟩)
        simp [hm0] at hmpos
      have hdpos : 0 < q.degreeOf v :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm))
          (monomial_le_degreeOf v hm)
      have hren_pos : 0 < (rename e q).degreeOf (e v) := by
        rw [degreeOf_rename_of_injective he]; exact hdpos
      have hle_tot : (rename e q).degreeOf (e v) ≤ (rename e q).totalDegree :=
        degreeOf_le_totalDegree (rename e q) (e v)
      omega
    have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hq0
    have hc_ne : q.coeff 0 ≠ 0 := fun h0 ↦ hq.ne_zero (by rw [hqC, h0, map_zero])
    exact hq.not_isUnit (by rw [hqC]; exact (IsUnit.mk0 (q.coeff 0) hc_ne).map C)
  · intro a b hab
    have hq_ne : rename e q ≠ 0 := fun h0 ↦
      hq.ne_zero (MvPolynomial.rename_injective e he (by simpa using h0))
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hq_ne)
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hq_ne)
    have hvars_sub (f : MvPolynomial τ K) (hf_ne : f ≠ 0) (hf_dvd : f ∣ rename e q) :
        ∀ w ∈ f.vars, ∃ v : σ, e v = w := by
      obtain ⟨g, hg⟩ := hf_dvd
      have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hg ▸ hq_ne)
      intro w hw
      have hpos : 0 < f.degreeOf w :=
        Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hw)
      have hren_pos : 0 < (rename e q).degreeOf w := by
        rw [hg, degreeOf_mul_eq hf_ne hg_ne]; omega
      have hw_mem : w ∈ (rename e q).vars :=
        mem_vars_iff_degreeOf_ne_zero.mpr (Nat.ne_of_gt hren_pos)
      have hsub := vars_rename e q hw_mem
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hsub
      exact ⟨v, hv⟩
    obtain ⟨a', ha'⟩ := exists_rename_eq_of_vars_subset he (hvars_sub a ha_ne ⟨b, hab⟩)
    obtain ⟨b', hb'⟩ := exists_rename_eq_of_vars_subset he (hvars_sub b hb_ne ⟨a, by rw [mul_comm]; exact hab⟩)
    have hq_fac : q = a' * b' :=
      MvPolynomial.rename_injective e he (by rw [map_mul, ha', hb', hab])
    rcases hq.isUnit_or_isUnit hq_fac with hu | hu
    · exact Or.inl (ha' ▸ hu.map (rename e))
    · exact Or.inr (hb' ▸ hu.map (rename e))

/-- An injective variable renaming preserves non-divisibility. -/
theorem not_dvd_rename_of_not_dvd {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {e : σ → τ} (he : Function.Injective e) {q p : MvPolynomial σ K}
    (hp : p ≠ 0) (hndvd : ¬ q ∣ p) : ¬ rename e q ∣ rename e p := by
  classical
  rintro ⟨r, hr⟩
  have hp' : rename e p ≠ 0 := fun h0 ↦ hp (MvPolynomial.rename_injective e he (by simpa using h0))
  have hq' : rename e q ≠ 0 := left_ne_zero_of_mul (hr ▸ hp')
  have hr' : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hp')
  have hr_sub : ∀ w ∈ r.vars, ∃ v : σ, e v = w := by
    intro w hw
    have hpos : 0 < r.degreeOf w := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hw)
    have hren_pos : 0 < (rename e p).degreeOf w := by
      rw [hr, degreeOf_mul_eq hq' hr']; omega
    have hw_mem : w ∈ (rename e p).vars :=
      mem_vars_iff_degreeOf_ne_zero.mpr (Nat.ne_of_gt hren_pos)
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename e p hw_mem)
    exact ⟨v, hv⟩
  obtain ⟨r', hr''⟩ := exists_rename_eq_of_vars_subset he hr_sub
  exact hndvd ⟨r', MvPolynomial.rename_injective e he (by rw [map_mul, hr'', hr])⟩

end PrimeDivisibility

/-! ## Section 2: Coprimality of `A`, `B` and Full-Support Wronskian Nonvanishing -/

section CoprimalityAndWronskian

variable {K : Type*} [Field K]

/-- The 15 non-top vertices of the 4-cube. -/
abbrev NonTop4 := {v : Vertex 4 // v ≠ top4V}

/-- Evaluate a polynomial in `Vertex 4` with `top4V = 0` inside `MvPolynomial NonTop4 K`. -/
noncomputable def restrictNonTop (Q : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  aeval (fun v : Vertex 4 ↦ if h : v = top4V then 0 else X ⟨v, h⟩) Q

/-- The top-slope polynomial `A_sub = ∂_{1111} P` in the 15 variables `NonTop4`. -/
noncomputable def topASub (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  restrictNonTop (pderiv top4V P)

/-- The top-free polynomial `B_sub = P|_{X_{1111}=0}` in the 15 variables `NonTop4`. -/
noncomputable def topBSub (P : MvPolynomial (Vertex 4) K) : MvPolynomial NonTop4 K :=
  restrictNonTop P

/-- Extend `x : NonTop4 → K` to `Vertex 4 → K` with value `z` at `top4V`. -/
def extTop4 (x : NonTop4 → K) (z : K) (v : Vertex 4) : K :=
  if h : v = top4V then z else x ⟨v, h⟩

theorem eval_restrictNonTop (Q : MvPolynomial (Vertex 4) K) (x : NonTop4 → K) :
    eval x (restrictNonTop Q) = eval (extTop4 x 0) Q := by
  unfold restrictNonTop
  rw [eval_aeval_eq]
  congr 2; funext v; unfold extTop4; split_ifs <;> simp

theorem rename_val_restrictNonTop (Q : MvPolynomial (Vertex 4) K) :
    rename (Subtype.val : NonTop4 → Vertex 4) (restrictNonTop Q) = evalZeroVar top4V Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [restrictNonTop, evalZeroVar]
  | add f g hf hg =>
    rw [restrictNonTop, map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hf hg
  | mul_X f v ih =>
    rw [restrictNonTop, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ih ?_
    unfold evalZeroVar
    simp only [aeval_X]
    by_cases hv : v = top4V
    · subst hv; simp
    · simp [hv]

theorem degreeOf_restrictNonTop_le {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (v : NonTop4) : (restrictNonTop Q).degreeOf v ≤ 1 := by
  have h1 : (rename (Subtype.val : NonTop4 → Vertex 4) (restrictNonTop Q)).degreeOf v.1 =
      (restrictNonTop Q).degreeOf v :=
    degreeOf_rename_of_injective Subtype.val_injective v
  rw [rename_val_restrictNonTop] at h1
  rw [← h1]
  classical
  have hle : (evalZeroVar top4V Q).degreeOf v.1 ≤ Q.degreeOf v.1 := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
    refine (degreeOf_sum_le v.1 _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    rw [monomial_eq, map_mul, evalZeroVar, aeval_C, algebraMap_eq]
    refine (degreeOf_C_mul_le _ _ _).trans ?_
    rw [Finsupp.prod, map_prod]
    have hrew : (∏ u ∈ d.support, (aeval (fun w : Vertex 4 ↦ if w = top4V then (0 : MvPolynomial (Vertex 4) K) else X w))
          ((X u : MvPolynomial (Vertex 4) K) ^ d u)) =
        ∏ u ∈ d.support, (if u = top4V then (0 : MvPolynomial (Vertex 4) K) else X u) ^ d u :=
      Finset.prod_congr rfl fun u _ ↦ by simp
    rw [hrew]
    have hprod : ∀ s : Finset (Vertex 4),
        (∏ u ∈ s, (if u = top4V then (0 : MvPolynomial (Vertex 4) K) else X u) ^ d u).degreeOf v.1 ≤
          if v.1 ∈ s then d v.1 else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        refine (degreeOf_mul_le v.1 _ _).trans ?_
        by_cases hav : a = v.1
        · subst hav
          have hne : v.1 ≠ top4V := v.2
          simp only [hne, ↓reduceIte, Finset.mem_insert_self]
          have hpx : ((X v.1 : MvPolynomial (Vertex 4) K) ^ d v.1).degreeOf v.1 ≤ d v.1 := by
            have hdp := degreeOf_pow_le v.1 (X v.1 : MvPolynomial (Vertex 4) K) (d v.1)
            rw [degreeOf_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one] at hdp
            exact hdp
          simp only [ha, ↓reduceIte] at ih
          omega
        · have h0 : ((if a = top4V then (0 : MvPolynomial (Vertex 4) K) else X a) ^ d a).degreeOf v.1 = 0 := by
            split_ifs with hat
            · cases hd0 : d a with
              | zero => simp
              | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
            · have := degreeOf_pow_le v.1 (X a : MvPolynomial (Vertex 4) K) (d a)
              rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hav), mul_zero] at this
              omega
          rw [h0, zero_add]
          have hva : v.1 ≠ a := Ne.symm hav
          simp only [Finset.mem_insert, hva, false_or]
          exact ih
    refine (hprod d.support).trans ?_
    split_ifs with hmem
    · exact monomial_le_degreeOf v.1 hd
    · exact Nat.zero_le _
  exact hle.trans (hMA v.1)

theorem topASub_eq_rename_inv [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    P = X top4V * rename Subtype.val (topASub P) + rename Subtype.val (topBSub P) := by
  have h1 := eq_X_mul_pderiv_add_evalZeroVar (h := hMA top4V)
  have hA : evalZeroVar top4V (pderiv top4V P) = pderiv top4V P := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun a _ ↦ ?_)
    rw [map_sub, eval_evalZeroVar, eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (hMA top4V))]
    ring
  rw [topASub, topBSub, rename_val_restrictNonTop, rename_val_restrictNonTop, hA]
  exact h1

/-- For an irreducible, full-support, multiaffine `P`, `topASub P` and `topBSub P` are both nonzero
and share no non-unit common divisor in `MvPolynomial NonTop4 K`. -/
theorem coprime_topABSub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) :
    topASub P ≠ 0 ∧ topBSub P ≠ 0 ∧
    ∀ q : MvPolynomial NonTop4 K, q ∣ topASub P → q ∣ topBSub P → IsUnit q := by
  have hP := topASub_eq_rename_inv hMA
  have hAne : topASub P ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero, zero_add] at hP
    have hnot : top4V ∉ P.vars := by
      rw [hP, topBSub, rename_val_restrictNonTop]
      exact notMem_vars_evalZeroVar top4V P
    exact hnot (hFS top4V)
  have hBne : topBSub P ≠ 0 := by
    intro h0
    rw [h0, map_zero, add_zero] at hP
    exact not_X_dvd_of_irreducible_fullSupport hIrr hFS top4V ⟨rename Subtype.val (topASub P), hP⟩
  refine ⟨hAne, hBne, fun q hqA hqB ↦ ?_⟩
  obtain ⟨A', hA'⟩ := hqA
  obtain ⟨B', hB'⟩ := hqB
  have hfac : P = rename Subtype.val q * (X top4V * rename Subtype.val A' + rename Subtype.val B') := by
    rw [hP, hA', hB', map_mul, map_mul]; ring
  have htop_not : top4V ∉ (rename Subtype.val q).vars := by
    intro hmem
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename Subtype.val q hmem)
    exact v.2 hv
  have hsecond_nu : ¬ IsUnit (X top4V * rename Subtype.val A' + rename Subtype.val B') := by
    intro hu
    have hdeg_pos : 0 < (X top4V * rename Subtype.val A' + rename Subtype.val B').degreeOf top4V := by
      have hne_q : rename Subtype.val q ≠ 0 := left_ne_zero_of_mul (hfac ▸ hIrr.ne_zero)
      have hne_s : X top4V * rename Subtype.val A' + rename Subtype.val B' ≠ 0 :=
        right_ne_zero_of_mul (hfac ▸ hIrr.ne_zero)
      have hdegP : 0 < P.degreeOf top4V :=
        Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp (hFS top4V))
      have hdegq : (rename Subtype.val q).degreeOf top4V = 0 := by
        rw [← not_ne_iff, ← mem_vars_iff_degreeOf_ne_zero]; exact htop_not
      have hmd := degreeOf_mul_eq hne_q hne_s (n := top4V)
      rw [← hfac, hdegq, zero_add] at hmd; omega
    obtain ⟨u, hu'⟩ := hu
    have hne_s : X top4V * rename Subtype.val A' + rename Subtype.val B' ≠ 0 := by
      rw [← hu']; exact Units.ne_zero u
    have hmul : (X top4V * rename Subtype.val A' + rename Subtype.val B') *
        ((u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) : MvPolynomial (Vertex 4) K) = 1 := by
      rw [← hu']; exact Units.mul_inv u
    have h1 := degreeOf_mul_eq hne_s (Units.ne_zero u⁻¹) (n := top4V)
    rw [hmul, degreeOf_one] at h1; omega
  have hu_ren : IsUnit (rename Subtype.val q) := (hIrr.isUnit_or_isUnit hfac).resolve_right hsecond_nu
  -- Pull back unit status via totalDegree = 0
  have hdeg0 : q.totalDegree = 0 := by
    by_contra hpos
    have hgt : 0 < q.totalDegree := Nat.pos_of_ne_zero hpos
    rw [totalDegree] at hgt
    obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ q.support, 0 < m.sum (fun _ k ↦ k) := by
      by_contra hall; push Not at hall
      have hle := Finset.sup_le fun m hm ↦ hall m hm; omega
    obtain ⟨v, hvm⟩ : ∃ v, v ∈ m.support := by
      by_contra hempty
      have hm0 : m = 0 := Finsupp.support_eq_empty.mp
        (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hempty ⟨v, hv⟩)
      simp [hm0] at hmpos
    have hdpos : 0 < (rename Subtype.val q).degreeOf v.1 := by
      rw [degreeOf_rename_of_injective Subtype.val_injective]
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm))
        (monomial_le_degreeOf v hm)
    obtain ⟨u, hu'⟩ := hu_ren
    have hne_rq : rename Subtype.val q ≠ 0 := by rw [← hu']; exact Units.ne_zero u
    have hmul : rename Subtype.val q * ((u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) : MvPolynomial (Vertex 4) K) = 1 := by
      rw [← hu']; exact Units.mul_inv u
    have h1 := degreeOf_mul_eq hne_rq (Units.ne_zero u⁻¹) (n := v.1)
    rw [hmul, degreeOf_one] at h1; omega
  have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg0
  have hqne : q ≠ 0 := fun h0 ↦ hAne (by rw [hA', h0, zero_mul])
  have hcne : q.coeff 0 ≠ 0 := fun h0 ↦ hqne (by rw [hqC, h0, map_zero])
  rw [hqC]; exact (IsUnit.mk0 (q.coeff 0) hcne).map C

/-- For every `c : K`, `H_c = topBSub P + C c * topASub P` is nonzero and coprime to `topASub P`. -/
theorem coprime_Hc_topASub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) (c : K) :
    let H := topBSub P + C c * topASub P
    H ≠ 0 ∧ (∀ v : NonTop4, H.degreeOf v ≤ 1) ∧
    (∀ q : MvPolynomial NonTop4 K, q ∣ H → q ∣ topASub P → IsUnit q) := by
  obtain ⟨hAne, hBne, hcop⟩ := coprime_topABSub hIrr hFS hMA
  dsimp only
  have hHne : topBSub P + C c * topASub P ≠ 0 := by
    intro h0
    have hBeq : topBSub P = C (-c) * topASub P := by
      have : topBSub P = -(C c * topASub P) := eq_neg_of_add_eq_zero_left h0
      rw [this, map_neg]; ring
    have huA : IsUnit (topASub P) := hcop (topASub P) dvd_rfl ⟨C (-c), by rw [hBeq, mul_comm]⟩
    have hdegA0 : (topASub P).totalDegree = 0 := by
      by_contra hpos
      have hgt : 0 < (topASub P).totalDegree := Nat.pos_of_ne_zero hpos
      rw [totalDegree] at hgt
      obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ (topASub P).support, 0 < m.sum (fun _ k ↦ k) := by
        by_contra hall; push Not at hall
        have hle := Finset.sup_le fun m hm ↦ hall m hm; omega
      obtain ⟨v, hvm⟩ : ∃ v, v ∈ m.support := by
        by_contra hempty
        have hm0 : m = 0 := Finsupp.support_eq_empty.mp
          (Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hempty ⟨v, hv⟩)
        simp [hm0] at hmpos
      have hdpos : 0 < (topASub P).degreeOf v :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hvm))
          (monomial_le_degreeOf v hm)
      obtain ⟨u, hu'⟩ := huA
      have hne_u : topASub P ≠ 0 := by rw [← hu']; exact Units.ne_zero u
      have hmul : topASub P * ((u⁻¹ : (MvPolynomial NonTop4 K)ˣ) : MvPolynomial NonTop4 K) = 1 := by
        rw [← hu']; exact Units.mul_inv u
      have h1 := degreeOf_mul_eq hne_u (Units.ne_zero u⁻¹) (n := v)
      rw [hmul, degreeOf_one] at h1; omega
    let cA : K := (topASub P).coeff 0
    have hAC : topASub P = C cA := totalDegree_eq_zero_iff_eq_C.mp hdegA0
    have hPeq : P = (X top4V - C c) * C cA := by
      have h1 := topASub_eq_rename_inv hMA
      rw [hBeq, map_mul, rename_C, hAC, rename_C, map_neg] at h1
      linear_combination h1
    have hdeg0 : P.degreeOf bot4V = 0 := by
      rw [hPeq]
      have h1 := degreeOf_mul_le bot4V (X top4V - C c : MvPolynomial (Vertex 4) K) (C cA)
      have h2 := degreeOf_sub_le bot4V (X top4V : MvPolynomial (Vertex 4) K) (C c)
      have h3 : (X top4V : MvPolynomial (Vertex 4) K).degreeOf bot4V = 0 :=
        MvPolynomial.degreeOf_X_of_ne (by decide)
      rw [h3, degreeOf_C] at h2
      rw [degreeOf_C] at h1
      omega
    exact mem_vars_iff_degreeOf_ne_zero.mp (hFS bot4V) hdeg0
  refine ⟨hHne, fun v ↦ ?_, fun q hqH hqA ↦ ?_⟩
  · have hA1 : (topASub P).degreeOf v ≤ 1 :=
      degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) v
    have hB1 : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
    exact (degreeOf_add_le v (topBSub P) (C c * topASub P)).trans
      (max_le hB1 ((degreeOf_mul_le v (C c) (topASub P)).trans (by rw [degreeOf_C, zero_add]; exact hA1)))
  · have hqB : q ∣ topBSub P := by
      have hsub : topBSub P = (topBSub P + C c * topASub P) - C c * topASub P := by ring
      rw [hsub]
      exact dvd_sub hqH (dvd_mul_of_dvd_right hqA _)
    exact hcop q hqA hqB

/-- In a UFD, if every common divisor of `A` and `B` is a unit and `A ∣ B * C`, then `A ∣ C`. -/
theorem dvd_of_dvd_mul_of_no_common_factor {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {A B C : R}
    (hcop : ∀ q : R, q ∣ A → q ∣ B → IsUnit q) (hdvd : A ∣ B * C) : A ∣ C := by
  classical
  let _ : NormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  by_cases hA0 : A = 0
  · subst hA0
    have hBne : B ≠ 0 := by
      intro hB0; subst hB0
      exact absurd (hcop 0 dvd_rfl dvd_rfl) not_isUnit_zero
    have hBC : B * C = 0 := zero_dvd_iff.mp hdvd
    rw [(mul_eq_zero.mp hBC).resolve_left hBne]
  · by_cases hC0 : C = 0
    · rw [hC0]; exact dvd_zero A
    · have hgen : ∀ (n : ℕ) (a c : R), a ≠ 0 →
          (UniqueFactorizationMonoid.normalizedFactors a).card = n →
          (∀ q : R, q ∣ a → q ∣ B → IsUnit q) → a ∣ B * c → a ∣ c := by
        intro n
        induction n with
        | zero =>
          intro a c ha0 hcard _ _
          have hemp : UniqueFactorizationMonoid.normalizedFactors a = 0 :=
            Multiset.card_eq_zero.mp hcard
          have hua : IsUnit a :=
            (UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff ha0).mp hemp
          exact hua.dvd
        | succ n ih =>
          intro a c ha0 hcard hcopa hd
          have hne_nf : UniqueFactorizationMonoid.normalizedFactors a ≠ 0 := by
            intro h0; rw [h0, Multiset.card_zero] at hcard; omega
          obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne_nf
          have hpirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
          have hpprime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
          have hpa : p ∣ a := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
          obtain ⟨a', ha'⟩ := hpa
          have ha'ne : a' ≠ 0 := right_ne_zero_of_mul (ha' ▸ ha0)
          have hp_not_B : ¬ p ∣ B := fun hpB ↦ hpirr.not_isUnit (hcopa p ⟨a', ha'⟩ hpB)
          have hpc : p ∣ c := (hpprime.dvd_or_dvd (dvd_trans ⟨a', ha'⟩ hd)).resolve_left hp_not_B
          obtain ⟨c', hc'⟩ := hpc
          have hd' : a' ∣ B * c' := by
            obtain ⟨k, hk⟩ := hd
            refine ⟨k, mul_left_cancel₀ hpprime.ne_zero ?_⟩
            calc p * (B * c') = B * (p * c') := by ring
              _ = B * c := by rw [← hc']
              _ = a * k := hk
              _ = p * (a' * k) := by rw [ha', mul_assoc]
          have hcard' : (UniqueFactorizationMonoid.normalizedFactors a').card = n := by
            have hmul_nf := UniqueFactorizationMonoid.normalizedFactors_mul hpprime.ne_zero ha'ne
            rw [← ha'] at hmul_nf
            have hcard_eq := congrArg Multiset.card hmul_nf
            have hcard_p : (UniqueFactorizationMonoid.normalizedFactors p).card = 1 := by
              rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hpirr, Multiset.card_singleton]
            rw [Multiset.card_add, hcard_p] at hcard_eq
            omega
          have hcopa' : ∀ q : R, q ∣ a' → q ∣ B → IsUnit q :=
            fun q hqa' hqB ↦ hcopa q (dvd_trans hqa' ⟨p, by rw [ha', mul_comm]⟩) hqB
          have ha'c' : a' ∣ c' := ih a' c' ha'ne hcard' hcopa' hd'
          obtain ⟨k, hk⟩ := ha'c'
          exact ⟨k, by rw [hc', hk, ha', mul_assoc]⟩
      exact hgen _ A C hA0 rfl hcop hdvd

/-- The Wronskian `W_v(P) = (∂_v A) B - A (∂_v B)` in `MvPolynomial NonTop4 K`. -/
noncomputable def wronskianSub (P : MvPolynomial (Vertex 4) K) (v : NonTop4) :
    MvPolynomial NonTop4 K :=
  pderiv v (topASub P) * topBSub P - topASub P * pderiv v (topBSub P)

/-- **Full-Support Wronskian Nonvanishing:**
For every irreducible, full-support, multiaffine `P` over an infinite field `K`,
`wronskianSub P v ≠ 0` for EVERY `v : NonTop4`! -/
theorem wronskianSub_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P) (v : NonTop4) :
    wronskianSub P v ≠ 0 := by
  intro hW0
  obtain ⟨hAne, hBne, hcop⟩ := coprime_topABSub hIrr hFS hMA
  set A := topASub P
  set B := topBSub P
  have hA1 : A.degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) v
  have hB1 : B.degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  set A₁ := pderiv v A
  set A₀ := evalZeroVar v A
  set B₁ := pderiv v B
  set B₀ := evalZeroVar v B
  have hA_eq : A = X v * A₁ + A₀ := eq_X_mul_pderiv_add_evalZeroVar hA1
  have hB_eq : B = X v * B₁ + B₀ := eq_X_mul_pderiv_add_evalZeroVar hB1
  have hmul_eq : A₁ * B = A * B₁ := by
    have h0 : A₁ * B - A * B₁ = 0 := hW0
    exact sub_eq_zero.mp h0
  have hA₁_zero : A₁ = 0 := by
    by_contra hA₁_ne
    have hAdvd : A ∣ A₁ := dvd_of_dvd_mul_of_no_common_factor hcop ⟨B₁, by rw [mul_comm, hmul_eq]⟩
    obtain ⟨u, hu⟩ := hAdvd
    have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hA₁_ne)
    have hdeg_A1 : A₁.degreeOf v = 0 := by
      rw [← not_ne_iff, ← mem_vars_iff_degreeOf_ne_zero]
      exact notMem_vars_pderiv_of_degreeOf_le_one hA1
    have hdeg_A : A.degreeOf v = 1 := by
      have hpos : 0 < A.degreeOf v := by
        by_contra hle0
        have hd0 : A.degreeOf v = 0 := by omega
        have hvnot : v ∉ A.vars := by rw [mem_vars_iff_degreeOf_ne_zero]; simp [hd0]
        exact hA₁_ne (pderiv_eq_zero_of_notMem_vars hvnot)
      omega
    have hmd := degreeOf_mul_eq hAne hu_ne (n := v)
    rw [← hu, hdeg_A1, hdeg_A] at hmd; omega
  have hB₁_zero : B₁ = 0 := by
    by_contra hB₁_ne
    have hcop' : ∀ q, q ∣ B → q ∣ A → IsUnit q := fun q hqB hqA ↦ hcop q hqA hqB
    have hBdvd : B ∣ B₁ := dvd_of_dvd_mul_of_no_common_factor hcop' ⟨A₁, by linear_combination -hmul_eq⟩
    obtain ⟨u, hu⟩ := hBdvd
    have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hB₁_ne)
    have hdeg_B1 : B₁.degreeOf v = 0 := by
      rw [← not_ne_iff, ← mem_vars_iff_degreeOf_ne_zero]
      exact notMem_vars_pderiv_of_degreeOf_le_one hB1
    have hdeg_B : B.degreeOf v = 1 := by
      have hpos : 0 < B.degreeOf v := by
        by_contra hle0
        have hd0 : B.degreeOf v = 0 := by omega
        have hvnot : v ∉ B.vars := by rw [mem_vars_iff_degreeOf_ne_zero]; simp [hd0]
        exact hB₁_ne (pderiv_eq_zero_of_notMem_vars hvnot)
      omega
    have hmd := degreeOf_mul_eq hBne hu_ne (n := v)
    rw [← hu, hdeg_B1, hdeg_B] at hmd; omega
  -- Now both `v ∉ A.vars` and `v ∉ B.vars`, so `v.1 ∉ P.vars`, contradicting `hFS v.1`!
  have hvA : v ∉ A.vars := by
    rw [hA_eq, hA₁_zero, mul_zero, zero_add]; exact notMem_vars_evalZeroVar v A
  have hvB : v ∉ B.vars := by
    rw [hB_eq, hB₁_zero, mul_zero, zero_add]; exact notMem_vars_evalZeroVar v B
  have hvP : v.1 ∉ P.vars := by
    rw [topASub_eq_rename_inv hMA]
    intro hm
    rcases Finset.mem_union.mp (vars_add_subset _ _ hm) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul (X top4V) (rename Subtype.val (topASub P)) h1) with ha | hb
      · rw [vars_X, Finset.mem_singleton] at ha; exact v.2 ha
      · obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp (vars_rename Subtype.val A hb)
        exact hvA (Subtype.ext huv ▸ hu)
    · obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp (vars_rename Subtype.val B h2)
      exact hvB (Subtype.ext huv ▸ hu)
  exact hvP (hFS v.1)

end CoprimalityAndWronskian

/-! ## Section 3: Universal Single Indeterminacy Elimination (`indet_elim_of_collapse`) -/

section IndetElimination

variable {K : Type*} [Field K]

local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

/-- Embedding `NonTop4 → InitialVertex 4` via lower face `j₀`. -/
def lowerInitSub (j₀ : Fin 5) (v : NonTop4) : InitialVertex 4 :=
  lowerInit j₀ v.1 v.2

theorem lowerInitSub_injective (j₀ : Fin 5) : Function.Injective (lowerInitSub j₀) := by
  intro u v h
  exact Subtype.ext (lowerInit_injective j₀ u.2 v.2 h)

theorem eval_rename_lowerInitSub (j₀ : Fin 5) (p : MvPolynomial NonTop4 K) (a : InitialData 4 K) :
    eval a (rename (lowerInitSub j₀) p) = eval (fun v : NonTop4 ↦ lower4 a j₀ v.1) p := by
  rw [eval_rename]
  congr 2; funext v
  simp [lowerInitSub, lowerInit, lower4, ext0, lower4_of_ne_top j₀ v.2]

theorem lowerA4_eq_rename_topASub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (j₀ : Fin 5) :
    lowerA4 (polyFn P) j₀ = rename (lowerInitSub j₀) (topASub P) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : 𝓡)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub, eval_lowerA4 (multiAffine4_polyFn hMA), eval_rename_lowerInitSub,
    topASub, eval_restrictNonTop]
  have h1 : extTop4 (fun v : NonTop4 ↦ lower4 a j₀ v.1) 0 = lower4 a j₀ := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [extTop4, lower4, ext0, weight_insertNth_false_top]
    · simp [extTop4, hv]
  rw [h1]
  have hslope : slope4 (polyFn P) (lower4 a j₀) = eval (lower4 a j₀) (pderiv top4V P) := by
    unfold slope4 polyFn
    have hlow0 : update (lower4 a j₀) top4V 0 = lower4 a j₀ := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [lower4, ext0, weight_insertNth_false_top]
      · simp [hv]
    have h2 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 a j₀) 1
    rw [hlow0] at h2 ⊢
    linear_combination h2
  rw [hslope, sub_self]

theorem lowerB4_eq_rename_topBSub [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (j₀ : Fin 5) :
    lowerB4 (polyFn P) j₀ = rename (lowerInitSub j₀) (topBSub P) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : 𝓡)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub, eval_lowerB4 (multiAffine4_polyFn hMA), eval_rename_lowerInitSub,
    topBSub, eval_restrictNonTop]
  have h1 : extTop4 (fun v : NonTop4 ↦ lower4 a j₀ v.1) 0 = lower4 a j₀ := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [extTop4, lower4, ext0, weight_insertNth_false_top]
    · simp [extTop4, hv]
  rw [h1]; exact sub_self _

/-- Upper-face numerator vector with the `j₀`-th lower solve slot replaced by `C c₀`. -/
noncomputable def upperN4Subst (Q : (Vertex 4 → K) → K) (c_top : 𝓡)
    (j₀ : Fin 5) (c₀ : K) (i : Fin 5) (v : Vertex 4) : 𝓡 :=
  if h : Cube.weight (Fin.insertNth i true v) < 4 then X ⟨_, h⟩
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    if missCoord (Fin.insertNth i true v) = j₀ then C c₀
    else -lowerB4 Q (missCoord (Fin.insertNth i true v))
  else c_top

/-- Upper-face denominator vector with the `j₀`-th lower solve slot replaced by `1`. -/
noncomputable def upperD4Subst (Q : (Vertex 4 → K) → K) (c_top : 𝓡)
    (j₀ : Fin 5) (i : Fin 5) (v : Vertex 4) : 𝓡 :=
  if Cube.weight (Fin.insertNth i true v) < 4 then 1
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    if missCoord (Fin.insertNth i true v) = j₀ then 1
    else lowerA4 Q (missCoord (Fin.insertNth i true v))
  else c_top

/-- Substituted cleared upper-face constant term `B̃'_i(z_{j₀} := c₀)`. -/
noncomputable def upperB4Subst (Q : (Vertex 4 → K) → K) (j₀ : Fin 5) (c₀ : K) (i : Fin 5) : 𝓡 :=
  homog4 Q (upperN4Subst Q 0 j₀ c₀ i) (upperD4Subst Q 1 j₀ i)

/-- Substituted cleared upper-face slope `Ã'_i(z_{j₀} := c₀)`. -/
noncomputable def upperA4Subst (Q : (Vertex 4 → K) → K) (j₀ : Fin 5) (c₀ : K) (i : Fin 5) : 𝓡 :=
  homog4 Q (upperN4Subst Q 1 j₀ c₀ i) (upperD4Subst Q 0 j₀ i)

/-- Substituted cross polynomial `F_{c₀, i} = B̃'_i(z_{j₀} := c₀) A'_{j₀} - B'_{j₀} Ã'_i(z_{j₀} := c₀)`. -/
noncomputable def crossSubst4 (Q : (Vertex 4 → K) → K) (j₀ : Fin 5) (c₀ : K) (i : Fin 5) : 𝓡 :=
  upperB4Subst Q j₀ c₀ i * upperA4 Q j₀ - upperB4 Q j₀ * upperA4Subst Q j₀ c₀ i

private theorem missCoord_insertNth_true_eq_iff {i j₀ : Fin 5} (hij : j₀ ≠ i) (v : Vertex 4) :
    (Cube.weight (Fin.insertNth i true v) = 4 ∧ missCoord (Fin.insertNth i true v) = j₀) ↔
      v = lagW3 (dIdx i j₀) := by
  revert i j₀ hij v; decide

theorem eval_upperB4_eq_mul_subst (Q : (Vertex 4 → K) → K) {j₀ i : Fin 5} (hij : j₀ ≠ i)
    (c₀ : K) (a : InitialData 4 K)
    (hrel : eval a (lowerB4 Q j₀) + c₀ * eval a (lowerA4 Q j₀) = 0) :
    eval a (upperB4 Q i) = eval a (lowerA4 Q j₀) * eval a (upperB4Subst Q j₀ c₀ i) := by
  rw [upperB4, upperB4Subst, eval_homog4, eval_homog4]
  let s : Vertex 4 → K := fun v ↦ if v = lagW3 (dIdx i j₀) then eval a (lowerA4 Q j₀) else 1
  have hprod : (∏ v : Vertex 4, s v) = eval a (lowerA4 Q j₀) := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ (lagW3 (dIdx i j₀)))]
    have hrest : ∏ v ∈ Finset.univ.erase (lagW3 (dIdx i j₀)), s v = 1 :=
      Finset.prod_eq_one fun v hv ↦ by simp [s, (Finset.mem_erase.mp hv).1]
    simp [s, hrest]
  rw [← hprod, ← homog4_mul]
  congr 1
  · funext v
    dsimp only [upperN4, upperN4Subst, s]
    by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
    · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ by
        have h4 := ((missCoord_insertNth_true_eq_iff hij v).mpr hv).1; omega
      simp [hlt, hne]
    · by_cases hw4 : Cube.weight (Fin.insertNth i true v) = 4
      · by_cases hm : missCoord (Fin.insertNth i true v) = j₀
        · have hv : v = lagW3 (dIdx i j₀) := (missCoord_insertNth_true_eq_iff hij v).mp ⟨hw4, hm⟩
          rw [dif_neg hlt, if_pos hw4, dif_neg hlt, if_pos hw4, if_pos hm, if_pos hv, hm]
          simp only [map_neg, eval_C]
          linear_combination -hrel
        · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ hm ((missCoord_insertNth_true_eq_iff hij v).mpr hv).2
          rw [dif_neg hlt, if_pos hw4, dif_neg hlt, if_pos hw4, if_neg hm, if_neg hne, one_mul]
      · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ hw4 ((missCoord_insertNth_true_eq_iff hij v).mpr hv).1
        rw [dif_neg hlt, if_neg hw4, dif_neg hlt, if_neg hw4, if_neg hne, one_mul]
  · funext v
    dsimp only [upperD4, upperD4Subst, s]
    by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
    · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ by
        have h4 := ((missCoord_insertNth_true_eq_iff hij v).mpr hv).1; omega
      simp [hlt, hne]
    · by_cases hw4 : Cube.weight (Fin.insertNth i true v) = 4
      · by_cases hm : missCoord (Fin.insertNth i true v) = j₀
        · have hv : v = lagW3 (dIdx i j₀) := (missCoord_insertNth_true_eq_iff hij v).mp ⟨hw4, hm⟩
          rw [if_neg hlt, if_pos hw4, if_neg hlt, if_pos hw4, if_pos hm, if_pos hv, hm]
          simp
        · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ hm ((missCoord_insertNth_true_eq_iff hij v).mpr hv).2
          rw [if_neg hlt, if_pos hw4, if_neg hlt, if_pos hw4, if_neg hm, if_neg hne, one_mul]
      · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ hw4 ((missCoord_insertNth_true_eq_iff hij v).mpr hv).1
        rw [if_neg hlt, if_neg hw4, if_neg hlt, if_neg hw4, if_neg hne, one_mul]

theorem eval_upperA4_eq_mul_subst (Q : (Vertex 4 → K) → K) {j₀ i : Fin 5} (hij : j₀ ≠ i)
    (c₀ : K) (a : InitialData 4 K)
    (hrel : eval a (lowerB4 Q j₀) + c₀ * eval a (lowerA4 Q j₀) = 0) :
    eval a (upperA4 Q i) = eval a (lowerA4 Q j₀) * eval a (upperA4Subst Q j₀ c₀ i) := by
  rw [upperA4, upperA4Subst, eval_homog4, eval_homog4]
  let s : Vertex 4 → K := fun v ↦ if v = lagW3 (dIdx i j₀) then eval a (lowerA4 Q j₀) else 1
  have hprod : (∏ v : Vertex 4, s v) = eval a (lowerA4 Q j₀) := by
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ (lagW3 (dIdx i j₀)))]
    have hrest : ∏ v ∈ Finset.univ.erase (lagW3 (dIdx i j₀)), s v = 1 :=
      Finset.prod_eq_one fun v hv ↦ by simp [s, (Finset.mem_erase.mp hv).1]
    simp [s, hrest]
  rw [← hprod, ← homog4_mul]
  congr 1
  · funext v
    dsimp only [upperN4, upperN4Subst, s]
    by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
    · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ by
        have h4 := ((missCoord_insertNth_true_eq_iff hij v).mpr hv).1; omega
      simp [hlt, hne]
    · by_cases hw4 : Cube.weight (Fin.insertNth i true v) = 4
      · by_cases hm : missCoord (Fin.insertNth i true v) = j₀
        · have hv : v = lagW3 (dIdx i j₀) := (missCoord_insertNth_true_eq_iff hij v).mp ⟨hw4, hm⟩
          rw [dif_neg hlt, if_pos hw4, dif_neg hlt, if_pos hw4, if_pos hm, if_pos hv, hm]
          simp only [map_neg, eval_C]
          linear_combination -hrel
        · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ hm ((missCoord_insertNth_true_eq_iff hij v).mpr hv).2
          rw [dif_neg hlt, if_pos hw4, dif_neg hlt, if_pos hw4, if_neg hm, if_neg hne, one_mul]
      · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ hw4 ((missCoord_insertNth_true_eq_iff hij v).mpr hv).1
        rw [dif_neg hlt, if_neg hw4, dif_neg hlt, if_neg hw4, if_neg hne, one_mul]
  · funext v
    dsimp only [upperD4, upperD4Subst, s]
    by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
    · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ by
        have h4 := ((missCoord_insertNth_true_eq_iff hij v).mpr hv).1; omega
      simp [hlt, hne]
    · by_cases hw4 : Cube.weight (Fin.insertNth i true v) = 4
      · by_cases hm : missCoord (Fin.insertNth i true v) = j₀
        · have hv : v = lagW3 (dIdx i j₀) := (missCoord_insertNth_true_eq_iff hij v).mp ⟨hw4, hm⟩
          rw [if_neg hlt, if_pos hw4, if_neg hlt, if_pos hw4, if_pos hm, if_pos hv, hm]
          simp
        · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ hm ((missCoord_insertNth_true_eq_iff hij v).mpr hv).2
          rw [if_neg hlt, if_pos hw4, if_neg hlt, if_pos hw4, if_neg hm, if_neg hne, one_mul]
      · have hne : v ≠ lagW3 (dIdx i j₀) := fun hv ↦ hw4 ((missCoord_insertNth_true_eq_iff hij v).mpr hv).1
        rw [if_neg hlt, if_neg hw4, if_neg hlt, if_neg hw4, if_neg hne, one_mul]

/-- Every nonzero polynomial `H` mapped to `0` by a ring hom into a domain has an irreducible
factor mapped to `0`. -/
theorem exists_irred_factor_map_eq_zero {R S : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing S] [IsDomain S]
    (φ : R →+* S) {H : R} (hHne : H ≠ 0) (hmap : φ H = 0) :
    ∃ q : R, Irreducible q ∧ q ∣ H ∧ φ q = 0 := by
  classical
  let _ : NormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  have hgen : ∀ (n : ℕ) (h : R), h ≠ 0 →
      (UniqueFactorizationMonoid.normalizedFactors h).card = n → φ h = 0 →
      ∃ q : R, Irreducible q ∧ q ∣ h ∧ φ q = 0 := by
    intro n
    induction n with
    | zero =>
      intro h hne hcard h0
      have hemp : UniqueFactorizationMonoid.normalizedFactors h = 0 := Multiset.card_eq_zero.mp hcard
      have hu : IsUnit h := (UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff hne).mp hemp
      have h1 : IsUnit (φ h) := hu.map φ
      rw [h0] at h1
      exact absurd h1 not_isUnit_zero
    | succ n ih =>
      intro h hne hcard h0
      have hne_nf : UniqueFactorizationMonoid.normalizedFactors h ≠ 0 := by
        intro hz; rw [hz, Multiset.card_zero] at hcard; omega
      obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne_nf
      have hpirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
      obtain ⟨h', hh'⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp
      have hh'ne : h' ≠ 0 := right_ne_zero_of_mul (hh' ▸ hne)
      rw [hh', map_mul] at h0
      rcases mul_eq_zero.mp h0 with hp0 | hh'0
      · exact ⟨p, hpirr, ⟨h', hh'⟩, hp0⟩
      · have hcard' : (UniqueFactorizationMonoid.normalizedFactors h').card = n := by
          have hmul_nf := UniqueFactorizationMonoid.normalizedFactors_mul hpirr.ne_zero hh'ne
          rw [← hh'] at hmul_nf
          have hceq := congrArg Multiset.card hmul_nf
          have hcp : (UniqueFactorizationMonoid.normalizedFactors p).card = 1 := by
            rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hpirr, Multiset.card_singleton]
          rw [Multiset.card_add, hcp] at hceq; omega
        obtain ⟨q, hqirr, hqdvd, hq0⟩ := ih h' hh'ne hcard' hh'0
        exact ⟨q, hqirr, dvd_trans hqdvd ⟨p, by rw [hh', mul_comm]⟩, hq0⟩
  exact hgen _ H hHne rfl hmap

/-- **Universal Single Indeterminacy Elimination Theorem (`d ≤ 16`, arbitrary infinite field `K`):**
For ANY `AllDegCandidate P` and ANY coordinate-collapse map `φ : NonTop4 → τ` on whose image
subspace `S_φ` both `A = ∂_{1111} P` and `B = P|_{X_{1111}=0}` vanish identically:
for EVERY `j₀ ≠ i` in `Fin 5`, EVERY `c₀ : K`, and EVERY `a : InitialData 4 K` whose lower face `j₀`
lies in `S_φ`, `eval a (crossSubst4 (polyFn P) j₀ c₀ i) = 0`! -/
theorem indet_elim_of_collapse [Infinite K] {τ : Type*} [Fintype τ] [DecidableEq τ]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (φ : NonTop4 → τ)
    (hA0 : ∀ y : τ → K, eval (fun v : NonTop4 ↦ y (φ v)) (topASub P) = 0)
    (hB0 : ∀ y : τ → K, eval (fun v : NonTop4 ↦ y (φ v)) (topBSub P) = 0)
    {j₀ i : Fin 5} (hij : j₀ ≠ i) (c₀ : K) :
    ∀ a : InitialData 4 K,
      (∃ y : τ → K, ∀ v : NonTop4, lower4 a j₀ v.1 = y (φ v)) →
      eval a (crossSubst4 (polyFn P) j₀ c₀ i) = 0 := by
  classical
  have hcross : crossPoly4 (polyFn P) i j₀ = 0 :=
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i j₀
  obtain ⟨hHne, hHma, hHcop⟩ := coprime_Hc_topASub h.irreducible h.fullSupport h.multiAffine c₀
  set H : MvPolynomial NonTop4 K := topBSub P + C c₀ * topASub P
  have hrenH0 : rename φ H = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial τ K)) one_ne_zero fun y _ ↦ ?_
    rw [eval_rename]
    simp only [H, map_add, map_mul, eval_C]
    change eval (fun v ↦ y (φ v)) (topBSub P) + c₀ * eval (fun v ↦ y (φ v)) (topASub P) = 0
    rw [hB0 y, hA0 y, mul_zero, add_zero]
  obtain ⟨q, hq_irr, hqH, hqφ0⟩ := exists_irred_factor_map_eq_zero (rename φ).toRingHom hHne hrenH0
  have hq_not_A : ¬ q ∣ topASub P := fun hqA ↦ hq_irr.not_isUnit (hHcop q hqH hqA)
  -- `q` is nonconstant and multiaffine, so `q.degreeOf v₀ = 1` for some `v₀ : NonTop4`
  have hq_ma (v : NonTop4) : q.degreeOf v ≤ 1 := by
    obtain ⟨u, hu⟩ := hqH
    have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hHne)
    have hmd := degreeOf_mul_eq hq_irr.ne_zero hu_ne (n := v)
    have hle := hHma v
    rw [hu, hmd] at hle; omega
  have hex_v0 : ∃ v₀ : NonTop4, q.degreeOf v₀ = 1 := by
    by_contra hall; push Not at hall
    have hdeg0 : ∀ v : NonTop4, q.degreeOf v = 0 := fun v ↦ by
      have h1 := hq_ma v; have h2 := hall v; omega
    have htot0 : q.totalDegree = 0 := by
      rw [totalDegree]
      refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) (Nat.zero_le _)
      rw [Finsupp.sum]
      refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) ?_
      have hz : ∀ v : NonTop4, m v = 0 := fun v ↦ by
        have := (monomial_le_degreeOf v hm).trans (le_of_eq (hdeg0 v)); omega
      simp [hz]
    have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htot0
    have hcne : q.coeff 0 ≠ 0 := fun h0 ↦ hq_irr.ne_zero (by rw [hqC, h0, map_zero])
    exact hq_irr.not_isUnit (by rw [hqC]; exact (IsUnit.mk0 (q.coeff 0) hcne).map C)
  obtain ⟨v₀, hv₀⟩ := hex_v0
  -- Lift `q` to `q₀` on lower face `j₀`
  let q₀ : 𝓡 := rename (lowerInitSub j₀) q
  have hq₀_irr : Irreducible q₀ := irreducible_rename_of_injective (lowerInitSub_injective j₀) hq_irr
  have hq₀_deg : q₀.degreeOf (lowerInitSub j₀ v₀) = 1 := by
    rw [degreeOf_rename_of_injective (lowerInitSub_injective j₀), hv₀]
  have hq₀_not_A : ¬ q₀ ∣ lowerA4 (polyFn P) j₀ := by
    rw [lowerA4_eq_rename_topASub h.multiAffine j₀]
    exact not_dvd_rename_of_not_dvd (lowerInitSub_injective j₀)
      (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1 hq_not_A
  -- On every `a` with `eval a q₀ = 0`, `eval a (lowerA4 j₀ * crossSubst4 j₀ c₀ i) = 0`!
  have hvan : ∀ a : InitialData 4 K, eval a q₀ = 0 →
      eval a (lowerA4 (polyFn P) j₀ * crossSubst4 (polyFn P) j₀ c₀ i) = 0 := by
    intro a haq
    have hrel : eval a (lowerB4 (polyFn P) j₀) + c₀ * eval a (lowerA4 (polyFn P) j₀) = 0 := by
      rw [lowerA4_eq_rename_topASub h.multiAffine j₀, lowerB4_eq_rename_topBSub h.multiAffine j₀]
      obtain ⟨u, hu⟩ := hqH
      have hrenH : rename (lowerInitSub j₀) H = q₀ * rename (lowerInitSub j₀) u := by
        rw [hu, map_mul]
      have hev := congrArg (MvPolynomial.eval a) hrenH
      simp only [H, map_add, map_mul, rename_C, eval_C, haq, zero_mul] at hev
      exact hev
    have hB_sc := eval_upperB4_eq_mul_subst (polyFn P) hij c₀ a hrel
    have hA_sc := eval_upperA4_eq_mul_subst (polyFn P) hij c₀ a hrel
    have hc0 : eval a (crossPoly4 (polyFn P) i j₀) = 0 := by rw [hcross, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hB_sc, hA_sc] at hc0
    simp only [crossSubst4, map_mul, map_sub]
    linear_combination hc0
  have hdvd_prod : q₀ ∣ lowerA4 (polyFn P) j₀ * crossSubst4 (polyFn P) j₀ c₀ i :=
    dvd_of_irred_degreeOf_eq_one_of_eval_zero hq₀_irr hq₀_deg hvan
  have hprime : Prime q₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
  have hq₀_dvd : q₀ ∣ crossSubst4 (polyFn P) j₀ c₀ i :=
    (hprime.dvd_or_dvd hdvd_prod).resolve_left hq₀_not_A
  -- Restrict to `lower4 a j₀ ∈ S_φ`!
  intro a ⟨y, hy⟩
  obtain ⟨R, hR⟩ := hq₀_dvd
  rw [hR, map_mul]
  have hq₀_a : eval a q₀ = 0 := by
    rw [show eval a q₀ = eval (fun v : NonTop4 ↦ lower4 a j₀ v.1) q from eval_rename_lowerInitSub j₀ q a]
    have hfun : (fun v : NonTop4 ↦ lower4 a j₀ v.1) = fun v ↦ y (φ v) := funext hy
    rw [hfun]
    have h1 := congrArg (MvPolynomial.eval y) hqφ0
    simpa [eval_rename, Function.comp_def] using h1
  rw [hq₀_a, zero_mul]

end IndetElimination

/-! ## Section 4: Möbius Surjectivity, `S₀`/`S₁` Collapse, and `c₀`-Miracle -/

section MobiusAndApplications

private theorem weight_insertNth_true_top4V_s4 (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by revert k; decide

private theorem weight_eq_three_of_insertNth_true_eq_four (k : Fin 5) (v : Vertex 4)
    (hw4 : Cube.weight (Fin.insertNth k true v) = 4) : Cube.weight v = 3 := by
  revert k v hw4; decide

private theorem weight_le_two_of_insertNth_true_lt_four (k : Fin 5) (v : Vertex 4)
    (hlt : Cube.weight (Fin.insertNth k true v) < 4) : Cube.weight v ≤ 2 := by
  revert k v hlt; decide

private theorem eq_top4V_of_insertNth_true_eq_five (k : Fin 5) (v : Vertex 4)
    (hw5 : Cube.weight (Fin.insertNth k true v) = 5) : v = top4V := by
  revert k v hw5; decide

private theorem weight_insertNth_true_lagW3_s4 (k : Fin 5) (m : Fin 4) :
    Cube.weight (Fin.insertNth k true (lagW3 m)) = 4 := by revert k m; decide

private theorem missCoord_insertNth_true_lagW3_s4 (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by revert k m; decide

variable {K : Type*} [Field K]

/-- **Elementary Möbius Surjectivity:**
Whenever `a₁ * b₀ - a₀ * b₁ ≠ 0`, for EVERY `z : K` with `a₁ * z + b₁ ≠ 0`, there exists `t : K`
such that `a₁ * t + a₀ ≠ 0` and `-(b₁ * t + b₀) / (a₁ * t + a₀) = z`. -/
theorem mobius_surj {a₁ a₀ b₁ b₀ z : K}
    (hdet : a₁ * b₀ - a₀ * b₁ ≠ 0) (hz : a₁ * z + b₁ ≠ 0) :
    ∃ t : K, a₁ * t + a₀ ≠ 0 ∧ -(b₁ * t + b₀) / (a₁ * t + a₀) = z := by
  let t : K := -(a₀ * z + b₀) / (a₁ * z + b₁)
  have hden : a₁ * t + a₀ = -(a₁ * b₀ - a₀ * b₁) / (a₁ * z + b₁) := by
    dsimp only [t]; field_simp [hz]; ring
  have hden_ne : a₁ * t + a₀ ≠ 0 := by
    rw [hden]; exact div_ne_zero (neg_ne_zero.mpr hdet) hz
  refine ⟨t, hden_ne, ?_⟩
  rw [div_eq_iff hden_ne]
  have ht : t * (a₁ * z + b₁) = -(a₀ * z + b₀) := div_mul_cancel₀ _ hz
  apply mul_right_cancel₀ hz
  linear_combination -(b₁ + a₁ * z) * ht

/-- Helper: exact evaluation of `upperA4`, `upperB4`, `upperA4Subst`, `upperB4Subst` in terms of
`topASub` and `topBSub` when lower slopes are nonzero! -/
theorem eval_upperB4_of_lowerA4_ne_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : InitialData 4 K) (k : Fin 5) (hA : ∀ j : Fin 5, j ≠ k → eval a (lowerA4 (polyFn P) j) ≠ 0) :
    let f : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then a ⟨_, hw⟩
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth k true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth k true v.1)))
    eval a (upperB4 (polyFn P) k) =
      (∏ j ∈ Finset.univ.erase k, eval a (lowerA4 (polyFn P) j)) * eval f (topBSub P) := by
  dsimp only
  set Q := polyFn P
  have hQ := multiAffine4_polyFn hMA
  let f : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then a ⟨_, hw⟩
    else -eval a (lowerB4 Q (missCoord (Fin.insertNth k true v.1))) /
          eval a (lowerA4 Q (missCoord (Fin.insertNth k true v.1)))
  rw [upperB4, eval_homog4]
  have hsc := homog4_scaled hQ (n := fun v ↦ eval a (upperN4 Q 0 k v))
    (d := fun v ↦ eval a (upperD4 Q 1 k v)) (f := extTop4 f 0) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv
        have hw5 := weight_insertNth_true_top4V_s4 k
        simp [upperN4, upperD4, extTop4, hw5]
      · dsimp only [upperN4, upperD4, extTop4, f]
        simp only [hv, ↓reduceDIte]
        by_cases hlt : Cube.weight (Fin.insertNth k true v) < 4
        · simp [hlt]
        · have hw4 : Cube.weight (Fin.insertNth k true v) = 4 := by
            have := weight_cases (Fin.insertNth k true v)
            rcases this with h1 | h2 | h3
            · exact absurd h1 hlt
            · exact h2
            · exact absurd ((insertNth_eq_top5_iff k true v).mp h3).2 hv
          have hne : missCoord (Fin.insertNth k true v) ≠ k := by
            intro heq
            have hv3 := weight_eq_three_of_insertNth_true_eq_four k v hw4
            obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp hv3
            rw [missCoord_insertNth_true_lagW3_s4] at heq
            exact Fin.succAbove_ne k m heq
          rw [dif_neg hlt, if_neg hlt, dif_neg hlt, if_pos hw4, if_pos hw4, map_neg]
          rw [mul_div_cancel₀ _ (hA _ hne)])
  rw [hsc, topBSub, eval_restrictNonTop]
  congr 1
  -- Compute `∏ v : Vertex 4, eval a (upperD4 Q 1 k v) = ∏ j ∈ univ.erase k, eval a (lowerA4 Q j)`
  have hpart : (∏ v : Vertex 4, eval a (upperD4 Q 1 k v)) =
      ∏ m : Fin 4, eval a (upperD4 Q 1 k (lagW3 m)) := by
    rw [← Finset.prod_subset (s₁ := Finset.univ.image lagW3) (Finset.subset_univ _)]
    · rw [Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
    · intro v _ hvnot
      have hne3 : Cube.weight v ≠ 3 := fun h3 ↦ by
        obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp h3
        exact hvnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)
      dsimp only [upperD4]
      by_cases hlt : Cube.weight (Fin.insertNth k true v) < 4
      · simp [hlt]
      · have hne4 : Cube.weight (Fin.insertNth k true v) ≠ 4 := fun h4 ↦
          hne3 (weight_eq_three_of_insertNth_true_eq_four k v h4)
        simp [hlt, hne4]
  rw [hpart]
  have hbij : (Finset.univ.erase k : Finset (Fin 5)) = Finset.univ.image k.succAbove := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    constructor
    · intro hjk; exact ⟨dIdx k j, succAbove_dIdx hjk⟩
    · rintro ⟨m, rfl⟩; exact Fin.succAbove_ne k m
  rw [hbij, Finset.prod_image (fun a _ b _ h ↦ Fin.succAbove_right_injective h)]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hw4 := weight_insertNth_true_lagW3_s4 k m
  have hmc := missCoord_insertNth_true_lagW3_s4 k m
  simp [upperD4, hw4, hmc]

theorem eval_upperA4_of_lowerA4_ne_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : InitialData 4 K) (k : Fin 5) (hA : ∀ j : Fin 5, j ≠ k → eval a (lowerA4 (polyFn P) j) ≠ 0) :
    let f : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then a ⟨_, hw⟩
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth k true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth k true v.1)))
    eval a (upperA4 (polyFn P) k) =
      (∏ j ∈ Finset.univ.erase k, eval a (lowerA4 (polyFn P) j)) * eval f (topASub P) := by
  dsimp only
  set Q := polyFn P
  have hQ := multiAffine4_polyFn hMA
  let f : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth k true v.1) < 4 then a ⟨_, hw⟩
    else -eval a (lowerB4 Q (missCoord (Fin.insertNth k true v.1))) /
          eval a (lowerA4 Q (missCoord (Fin.insertNth k true v.1)))
  rw [upperA4, eval_homog4]
  have hnd : ∀ v : Vertex 4, v ≠ top4V →
      eval a (upperN4 Q 1 k v) = eval a (upperD4 Q 0 k v) * extTop4 f 0 v := fun v hv ↦ by
    dsimp only [upperN4, upperD4, extTop4, f]
    simp only [hv, ↓reduceDIte]
    by_cases hlt : Cube.weight (Fin.insertNth k true v) < 4
    · simp [hlt]
    · have hw4 : Cube.weight (Fin.insertNth k true v) = 4 := by
        rcases weight_cases (Fin.insertNth k true v) with h1 | h2 | h3
        · exact absurd h1 hlt
        · exact h2
        · exact absurd ((insertNth_eq_top5_iff k true v).mp h3).2 hv
      have hne : missCoord (Fin.insertNth k true v) ≠ k := by
        intro heq
        have hv3 := weight_eq_three_of_insertNth_true_eq_four k v hw4
        obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp hv3
        rw [missCoord_insertNth_true_lagW3_s4] at heq; exact Fin.succAbove_ne k m heq
      rw [dif_neg hlt, if_neg hlt, dif_neg hlt, if_pos hw4, if_pos hw4, map_neg]
      rw [mul_div_cancel₀ _ (hA _ hne)]
  have htopN : eval a (upperN4 Q 1 k top4V) = 1 := by
    have hw5 := weight_insertNth_true_top4V_s4 k
    simp [upperN4, hw5]
  have htopD : eval a (upperD4 Q 0 k top4V) = 0 := by
    have hw5 := weight_insertNth_true_top4V_s4 k
    simp [upperD4, hw5]
  -- Use `homog4_update_top`!
  have hupd : homog4 Q (fun v ↦ eval a (upperN4 Q 1 k v)) (fun v ↦ eval a (upperD4 Q 0 k v)) =
      homog4 Q (update (fun v ↦ eval a (upperN4 Q 1 k v)) top4V 1)
        (update (fun v ↦ eval a (upperD4 Q 0 k v)) top4V 0) := by
    congr 1 <;> funext v <;> by_cases hv : v = top4V
    · subst hv; simp [htopN]
    · simp [hv]
    · subst hv; simp [htopD]
    · simp [hv]
  rw [hupd, homog4_update_top, one_mul, zero_sub, neg_one_mul]
  have h1 := homog4_scaled hQ (n := update (fun v ↦ eval a (upperN4 Q 1 k v)) top4V 1)
    (d := update (fun v ↦ eval a (upperD4 Q 0 k v)) top4V 1) (f := extTop4 f 1) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp [extTop4]
      · simp only [update_of_ne hv, extTop4, hv, ↓reduceDIte]
        have := hnd v hv; simpa [extTop4, hv] using this)
  have h0 := homog4_scaled hQ (n := update (fun v ↦ eval a (upperN4 Q 1 k v)) top4V 0)
    (d := update (fun v ↦ eval a (upperD4 Q 0 k v)) top4V 1) (f := extTop4 f 0) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp [extTop4]
      · simp only [update_of_ne hv, extTop4, hv, ↓reduceDIte]
        have := hnd v hv; simpa [extTop4, hv] using this)
  rw [h1, h0, ← sub_eq_add_neg, ← mul_sub]
  have hdiff : Q (extTop4 f 1) - Q (extTop4 f 0) = eval f (topASub P) := by
    rw [topASub, eval_restrictNonTop]
    have he1 : update (extTop4 f 0) top4V 1 = extTop4 f 1 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, extTop4]
    have he0 : update (extTop4 f 0) top4V 0 = extTop4 f 0 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, extTop4]
    have hlin := eval_update_of_degreeOf_le_one (hMA top4V) (extTop4 f 0) 1
    rw [he1, he0] at hlin
    change eval (extTop4 f 1) P - eval (extTop4 f 0) P = eval (extTop4 f 0) (pderiv top4V P)
    linear_combination hlin
  rw [hdiff]
  congr 1
  -- Product of denominators equals `∏ j ∈ univ.erase k, eval a (lowerA4 Q j)`
  have hpart : (∏ v : Vertex 4, update (fun v ↦ eval a (upperD4 Q 0 k v)) top4V 1 v) =
      ∏ m : Fin 4, eval a (upperD4 Q 0 k (lagW3 m)) := by
    rw [← Finset.prod_subset (s₁ := Finset.univ.image lagW3) (Finset.subset_univ _)]
    · rw [Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
      refine Finset.prod_congr rfl fun m _ ↦ ?_
      exact update_of_ne (lagW3_ne_top4V m) _ _
    · intro v _ hvnot
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [update_of_ne hv]
        have hne3 : Cube.weight v ≠ 3 := fun h3 ↦ by
          obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp h3
          exact hvnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)
        dsimp only [upperD4]
        by_cases hlt : Cube.weight (Fin.insertNth k true v) < 4
        · simp [hlt]
        · have hne4 : Cube.weight (Fin.insertNth k true v) ≠ 4 := fun h4 ↦
            hne3 (weight_eq_three_of_insertNth_true_eq_four k v h4)
          have hne5 : Cube.weight (Fin.insertNth k true v) ≠ 5 := fun h5 ↦
            hv (eq_top4V_of_insertNth_true_eq_five k v h5)
          have : False := by
            have hle := Cube.CountingCompletion.weight_le (Fin.insertNth k true v)
            omega
          exact False.elim this
  rw [hpart]
  have hbij : (Finset.univ.erase k : Finset (Fin 5)) = Finset.univ.image k.succAbove := by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    constructor
    · intro hjk; exact ⟨dIdx k j, succAbove_dIdx hjk⟩
    · rintro ⟨m, rfl⟩; exact Fin.succAbove_ne k m
  rw [hbij, Finset.prod_image (fun a _ b _ h ↦ Fin.succAbove_right_injective h)]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hw4 := weight_insertNth_true_lagW3_s4 k m
  have hmc := missCoord_insertNth_true_lagW3_s4 k m
  simp [upperD4, hw4, hmc]

/-- Coordinate-collapse map `collapseS0 : NonTop4 → Fin 3 ⊕ Fin 4` defining `S₀ = S'_{1,2}`
(`W₁` collapsed to `inl 1`, `W₂` collapsed to `inl 2`). -/
def collapseS0 (v : NonTop4) : Fin 3 ⊕ Fin 4 :=
  if Cube.weight v.1 = 0 then Sum.inl 0
  else if Cube.weight v.1 = 1 then Sum.inl 1
  else if Cube.weight v.1 = 2 then Sum.inl 2
  else Sum.inr (lagW3Idx v.1)

/-- Coordinate-collapse map `collapseS1 : NonTop4 → Vertex 4` defining `S₁`
(`v 0 = false ∧ weight v = 1` collapsed to `![false,false,false,true]`,
 `v 0 = false ∧ weight v = 2` collapsed to `![false,false,true,true]`). -/
def collapseS1 (v : NonTop4) : Vertex 4 :=
  if Cube.weight v.1 = 1 ∧ v.1 0 = false then ![false, false, false, true]
  else if Cube.weight v.1 = 2 ∧ v.1 0 = false then ![false, false, true, true]
  else v.1

theorem eval_topASub_collapseS0_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hA : ∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0) (y : Fin 3 ⊕ Fin 4 → K) :
    eval (fun v : NonTop4 ↦ y (collapseS0 v)) (topASub P) = 0 := by
  rw [topASub, eval_restrictNonTop]
  have hprof : extTop4 (fun v : NonTop4 ↦ y (collapseS0 v)) 0 =
      topProfile (y (Sum.inl 0)) (y (Sum.inl 1)) (y (Sum.inl 2)) (fun m ↦ y (Sum.inr m)) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [extTop4, topProfile_top4V]
    · simp only [extTop4, hv, ↓reduceDIte, collapseS0, topProfile]
      have hle : Cube.weight v ≤ 3 := by
        have := Cube.CountingCompletion.weight_le v
        have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
        omega
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3]
  rw [hprof, ← eval_topA, hA, map_zero]

theorem eval_topBSub_collapseS0_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hB : ∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0) (y : Fin 3 ⊕ Fin 4 → K) :
    eval (fun v : NonTop4 ↦ y (collapseS0 v)) (topBSub P) = 0 := by
  rw [topBSub, eval_restrictNonTop]
  have hprof : extTop4 (fun v : NonTop4 ↦ y (collapseS0 v)) 0 =
      topProfile (y (Sum.inl 0)) (y (Sum.inl 1)) (y (Sum.inl 2)) (fun m ↦ y (Sum.inr m)) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [extTop4, topProfile_top4V]
    · simp only [extTop4, hv, ↓reduceDIte, collapseS0, topProfile]
      have hle : Cube.weight v ≤ 3 := by
        have := Cube.CountingCompletion.weight_le v
        have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
        omega
      have hc : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
      rcases hc with h0 | h1 | h2 | h3
      · simp [h0]
      · simp [h1]
      · simp [h2]
      · simp [h3]
  rw [hprof, ← eval_topB, hB, map_zero]

/-- **Unconditional Stratum 5c Elimination on `Σ₀(S₀)` (`indet_elim_S0`):**
For EVERY `AllDegCandidate P` with `topA P ≡ 0 ∧ topB P ≡ 0`, for EVERY `i ≠ 0`, `c₀ : K`,
and EVERY `a : InitialData 4 K` whose lower face `0` lies in `S₀`:
`eval a (crossSubst4 (polyFn P) 0 c₀ i) = 0`! -/
theorem indet_elim_S0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA : ∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0)
    (hB : ∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0)
    {i : Fin 5} (hi : (0 : Fin 5) ≠ i) (c₀ : K)
    (a : InitialData 4 K) (ha : ∃ y : Fin 3 ⊕ Fin 4 → K, ∀ v : NonTop4, lower4 a 0 v.1 = y (collapseS0 v)) :
    eval a (crossSubst4 (polyFn P) 0 c₀ i) = 0 :=
  indet_elim_of_collapse h collapseS0 (eval_topASub_collapseS0_eq_zero hA)
    (eval_topBSub_collapseS0_eq_zero hB) hi c₀ a ha

/-- **The 4 private variables `y_{0, j}` (`j ∈ {1, 2, 3, 4}`) on the 5-cube:**
`privY0 j` is the weight-3 vertex of `InitialVertex 4` missing coordinates `0` and `j`. -/
def privY0 (j : Fin 5) : InitialVertex 4 :=
  lowerInit j (lagW3 0) (lagW3_ne_top4V 0)

theorem privY0_val_zero {j : Fin 5} (hj : j ≠ 0) : (privY0 j).1 0 = false := by
  revert j hj; decide

theorem privY0_val_self (j : Fin 5) : (privY0 j).1 j = false := by
  revert j; decide

theorem privY0_val_other {j k : Fin 5} (hj : j ≠ 0) (hk0 : k ≠ 0) (hkj : k ≠ j) :
    (privY0 j).1 k = true := by
  revert j k hj hk0 hkj; decide

theorem privY0_not_in_lower {j₁ j₂ : Fin 5} (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0) (hne : j₁ ≠ j₂)
    (v : NonTop4) : lowerInitSub j₂ v ≠ privY0 j₁ := by
  intro heq
  have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 j₂) heq
  simp only [lowerInitSub, lowerInit_val_self] at h1
  rw [privY0_val_other hj₁ hj₂ hne.symm] at h1
  exact Bool.false_ne_true h1

theorem privY0_not_in_upper0 {j : Fin 5} (hj : j ≠ 0) {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    upperInit 0 v hv ≠ privY0 j := by
  intro heq
  have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 0) heq
  simp only [upperInit_val_self, privY0_val_zero hj] at h1
  exact Bool.false_ne_true h1.symm

theorem privY0_not_in_upper_self {i : Fin 5} (hi : i ≠ 0) {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    upperInit i v hv ≠ privY0 i := by
  intro heq
  have h1 := congrArg (fun w : InitialVertex 4 ↦ w.1 i) heq
  simp only [upperInit_val_self, privY0_val_self i] at h1
  exact Bool.false_ne_true h1.symm

/-- Updating `a` at `privY0 i` (`i ≠ 0`) does NOT change `upperA4Subst Q 0 c₀ i` or `upperB4Subst Q 0 c₀ i`! -/
theorem eval_upperSubst_update_privY0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {i : Fin 5} (hi : i ≠ 0) (c₀ : K) (a : InitialData 4 K) (t : K) :
    eval (update a (privY0 i) t) (upperA4Subst (polyFn P) 0 c₀ i) =
      eval a (upperA4Subst (polyFn P) 0 c₀ i) ∧
    eval (update a (privY0 i) t) (upperB4Subst (polyFn P) 0 c₀ i) =
      eval a (upperB4Subst (polyFn P) 0 c₀ i) := by
  have hlow (j : Fin 5) (hj0 : j ≠ 0) (hji : j ≠ i) :
      eval (update a (privY0 i) t) (lowerA4 (polyFn P) j) = eval a (lowerA4 (polyFn P) j) ∧
      eval (update a (privY0 i) t) (lowerB4 (polyFn P) j) = eval a (lowerB4 (polyFn P) j) := by
    rw [lowerA4_eq_rename_topASub hMA j, lowerB4_eq_rename_topBSub hMA j,
      eval_rename_lowerInitSub, eval_rename_lowerInitSub,
      eval_rename_lowerInitSub, eval_rename_lowerInitSub]
    have hfn : (fun v : NonTop4 ↦ lower4 (update a (privY0 i) t) j v.1) =
        fun v : NonTop4 ↦ lower4 a j v.1 := by
      funext v
      have hlt := lower4_of_ne_top j v.2
      simp only [lower4, ext0, hlt, dite_true]
      exact update_of_ne (privY0_not_in_lower hi hj0 hji.symm v) t a
    rw [hfn]; exact ⟨rfl, rfl⟩
  have hslotA (v : Vertex 4) :
      eval (update a (privY0 i) t) (upperN4Subst (polyFn P) 1 0 c₀ i v) =
        eval a (upperN4Subst (polyFn P) 1 0 c₀ i v) ∧
      eval (update a (privY0 i) t) (upperD4Subst (polyFn P) 0 0 i v) =
        eval a (upperD4Subst (polyFn P) 0 0 i v) := by
    dsimp only [upperN4Subst, upperD4Subst]
    by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
    · have hv2 := weight_le_two_of_insertNth_true_lt_four i v hlt
      have hne : (⟨Fin.insertNth i true v, hlt⟩ : InitialVertex 4) ≠ privY0 i :=
        privY0_not_in_upper_self hi hv2
      simp [hlt, hne]
    · by_cases hw4 : Cube.weight (Fin.insertNth i true v) = 4
      · by_cases hm0 : missCoord (Fin.insertNth i true v) = 0
        · simp [hlt, hw4, hm0]
        · have hmi : missCoord (Fin.insertNth i true v) ≠ i := by
            have hv3 := weight_eq_three_of_insertNth_true_eq_four i v hw4
            obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp hv3
            rw [missCoord_insertNth_true_lagW3_s4]; exact Fin.succAbove_ne i m
          obtain ⟨hA, hB⟩ := hlow _ hm0 hmi
          simp [hlt, hw4, hm0, hA, hB]
      · simp [hlt, hw4]
  have hslotB (v : Vertex 4) :
      eval (update a (privY0 i) t) (upperN4Subst (polyFn P) 0 0 c₀ i v) =
        eval a (upperN4Subst (polyFn P) 0 0 c₀ i v) ∧
      eval (update a (privY0 i) t) (upperD4Subst (polyFn P) 1 0 i v) =
        eval a (upperD4Subst (polyFn P) 1 0 i v) := by
    dsimp only [upperN4Subst, upperD4Subst]
    by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
    · have hv2 := weight_le_two_of_insertNth_true_lt_four i v hlt
      have hne : (⟨Fin.insertNth i true v, hlt⟩ : InitialVertex 4) ≠ privY0 i :=
        privY0_not_in_upper_self hi hv2
      simp [hlt, hne]
    · by_cases hw4 : Cube.weight (Fin.insertNth i true v) = 4
      · by_cases hm0 : missCoord (Fin.insertNth i true v) = 0
        · simp [hlt, hw4, hm0]
        · have hmi : missCoord (Fin.insertNth i true v) ≠ i := by
            have hv3 := weight_eq_three_of_insertNth_true_eq_four i v hw4
            obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp hv3
            rw [missCoord_insertNth_true_lagW3_s4]; exact Fin.succAbove_ne i m
          obtain ⟨hA, hB⟩ := hlow _ hm0 hmi
          simp [hlt, hw4, hm0, hA, hB]
      · simp [hlt, hw4]
  constructor
  · rw [upperA4Subst, eval_homog4, eval_homog4]
    congr 1 <;> funext v
    · exact (hslotA v).1
    · exact (hslotA v).2
  · rw [upperB4Subst, eval_homog4, eval_homog4]
    congr 1 <;> funext v
    · exact (hslotB v).1
    · exact (hslotB v).2

/-- Exact evaluation of `upperB4Subst (polyFn P) j₀ c₀ i` in terms of `topBSub P` when all
lower slopes `j ≠ j₀, j ≠ i` are nonzero. -/
theorem eval_upperB4Subst_of_lowerA4_ne_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : InitialData 4 K) {j₀ i : Fin 5} (hij : j₀ ≠ i) (c₀ : K)
    (hA : ∀ j : Fin 5, j ≠ j₀ → j ≠ i → eval a (lowerA4 (polyFn P) j) ≠ 0) :
    let f : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
      else if missCoord (Fin.insertNth i true v.1) = j₀ then c₀
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))
    eval a (upperB4Subst (polyFn P) j₀ c₀ i) =
      (∏ j ∈ (Finset.univ.erase i).erase j₀, eval a (lowerA4 (polyFn P) j)) * eval f (topBSub P) := by
  dsimp only
  set Q := polyFn P
  have hQ := multiAffine4_polyFn hMA
  let f : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
    else if missCoord (Fin.insertNth i true v.1) = j₀ then c₀
    else -eval a (lowerB4 Q (missCoord (Fin.insertNth i true v.1))) /
          eval a (lowerA4 Q (missCoord (Fin.insertNth i true v.1)))
  rw [upperB4Subst, eval_homog4]
  have hsc := homog4_scaled hQ (n := fun v ↦ eval a (upperN4Subst Q 0 j₀ c₀ i v))
    (d := fun v ↦ eval a (upperD4Subst Q 1 j₀ i v)) (f := extTop4 f 0) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv
        have hw5 := weight_insertNth_true_top4V_s4 i
        simp [upperN4Subst, upperD4Subst, extTop4, hw5]
      · dsimp only [upperN4Subst, upperD4Subst, extTop4, f]
        simp only [hv, ↓reduceDIte]
        by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
        · simp [hlt]
        · have hw4 : Cube.weight (Fin.insertNth i true v) = 4 := by
            rcases weight_cases (Fin.insertNth i true v) with h1 | h2 | h3
            · exact absurd h1 hlt
            · exact h2
            · exact absurd ((insertNth_eq_top5_iff i true v).mp h3).2 hv
          by_cases hm : missCoord (Fin.insertNth i true v) = j₀
          · rw [dif_neg hlt, if_neg hlt, dif_neg hlt, if_pos hw4, if_pos hw4, if_pos hm, if_pos hm, if_pos hm]
            simp
          · have hne : missCoord (Fin.insertNth i true v) ≠ i := by
              intro heq
              have hv3 := weight_eq_three_of_insertNth_true_eq_four i v hw4
              obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp hv3
              rw [missCoord_insertNth_true_lagW3_s4] at heq; exact Fin.succAbove_ne i m heq
            rw [dif_neg hlt, if_neg hlt, dif_neg hlt, if_pos hw4, if_pos hw4, if_neg hm, if_neg hm, if_neg hm, map_neg]
            rw [mul_div_cancel₀ _ (hA _ hm hne)])
  rw [hsc, topBSub, eval_restrictNonTop]
  congr 1
  have hpart : (∏ v : Vertex 4, eval a (upperD4Subst Q 1 j₀ i v)) =
      ∏ m ∈ Finset.univ.erase (dIdx i j₀), eval a (upperD4Subst Q 1 j₀ i (lagW3 m)) := by
    rw [← Finset.prod_subset (s₁ := (Finset.univ.erase (dIdx i j₀)).image lagW3) (Finset.subset_univ _)]
    · rw [Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
    · intro v _ hvnot
      dsimp only [upperD4Subst]
      by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
      · simp [hlt]
      · by_cases hw4 : Cube.weight (Fin.insertNth i true v) = 4
        · have hv3 := weight_eq_three_of_insertNth_true_eq_four i v hw4
          obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp hv3
          have hmd : m = dIdx i j₀ := by
            by_contra hne
            exact hvnot (Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m⟩, rfl⟩)
          subst hmd
          have hmc : missCoord (Fin.insertNth i true (lagW3 (dIdx i j₀))) = j₀ :=
            ((missCoord_insertNth_true_eq_iff hij (lagW3 (dIdx i j₀))).mpr rfl).2
          rw [if_neg hlt, if_pos hw4, if_pos hmc, map_one]
        · rw [if_neg hlt, if_neg hw4, map_one]
  rw [hpart]
  have hbij : ((Finset.univ.erase i).erase j₀ : Finset (Fin 5)) =
      (Finset.univ.erase (dIdx i j₀)).image i.succAbove := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    constructor
    · rintro ⟨hjj₀, hji⟩
      refine ⟨dIdx i j, ?_, succAbove_dIdx hji⟩
      intro heq
      have h1 := congrArg i.succAbove heq
      rw [succAbove_dIdx hji, succAbove_dIdx hij] at h1
      exact hjj₀ h1
    · rintro ⟨m, hm, rfl⟩
      refine ⟨?_, Fin.succAbove_ne i m⟩
      intro heq
      apply hm
      have h1 : i.succAbove m = i.succAbove (dIdx i j₀) := by rw [heq, succAbove_dIdx hij]
      exact Fin.succAbove_right_injective h1
  rw [hbij, Finset.prod_image (fun a _ b _ h ↦ Fin.succAbove_right_injective h)]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hw4 := weight_insertNth_true_lagW3_s4 i m
  have hmc := missCoord_insertNth_true_lagW3_s4 i m
  have hne : i.succAbove m ≠ j₀ := by
    intro heq
    apply (Finset.mem_erase.mp hm).1
    exact Fin.succAbove_right_injective (by rw [heq, succAbove_dIdx hij])
  simp [upperD4Subst, hw4, hmc, hne]

/-- Exact evaluation of `upperA4Subst (polyFn P) j₀ c₀ i` in terms of `topASub P` when all
lower slopes `j ≠ j₀, j ≠ i` are nonzero. -/
theorem eval_upperA4Subst_of_lowerA4_ne_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (a : InitialData 4 K) {j₀ i : Fin 5} (hij : j₀ ≠ i) (c₀ : K)
    (hA : ∀ j : Fin 5, j ≠ j₀ → j ≠ i → eval a (lowerA4 (polyFn P) j) ≠ 0) :
    let f : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
      else if missCoord (Fin.insertNth i true v.1) = j₀ then c₀
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))
    eval a (upperA4Subst (polyFn P) j₀ c₀ i) =
      (∏ j ∈ (Finset.univ.erase i).erase j₀, eval a (lowerA4 (polyFn P) j)) * eval f (topASub P) := by
  dsimp only
  set Q := polyFn P
  have hQ := multiAffine4_polyFn hMA
  let f : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
    else if missCoord (Fin.insertNth i true v.1) = j₀ then c₀
    else -eval a (lowerB4 Q (missCoord (Fin.insertNth i true v.1))) /
          eval a (lowerA4 Q (missCoord (Fin.insertNth i true v.1)))
  rw [upperA4Subst, eval_homog4]
  have hnd : ∀ v : Vertex 4, v ≠ top4V →
      eval a (upperN4Subst Q 1 j₀ c₀ i v) = eval a (upperD4Subst Q 0 j₀ i v) * extTop4 f 0 v := fun v hv ↦ by
    dsimp only [upperN4Subst, upperD4Subst, extTop4, f]
    simp only [hv, ↓reduceDIte]
    by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
    · simp [hlt]
    · have hw4 : Cube.weight (Fin.insertNth i true v) = 4 := by
        rcases weight_cases (Fin.insertNth i true v) with h1 | h2 | h3
        · exact absurd h1 hlt
        · exact h2
        · exact absurd ((insertNth_eq_top5_iff i true v).mp h3).2 hv
      by_cases hm : missCoord (Fin.insertNth i true v) = j₀
      · rw [dif_neg hlt, if_neg hlt, dif_neg hlt, if_pos hw4, if_pos hw4, if_pos hm, if_pos hm, if_pos hm]
        simp
      · have hne : missCoord (Fin.insertNth i true v) ≠ i := by
          intro heq
          have hv3 := weight_eq_three_of_insertNth_true_eq_four i v hw4
          obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp hv3
          rw [missCoord_insertNth_true_lagW3_s4] at heq; exact Fin.succAbove_ne i m heq
        rw [dif_neg hlt, if_neg hlt, dif_neg hlt, if_pos hw4, if_pos hw4, if_neg hm, if_neg hm, if_neg hm, map_neg]
        rw [mul_div_cancel₀ _ (hA _ hm hne)]
  have htopN : eval a (upperN4Subst Q 1 j₀ c₀ i top4V) = 1 := by
    have hw5 := weight_insertNth_true_top4V_s4 i
    simp [upperN4Subst, hw5]
  have htopD : eval a (upperD4Subst Q 0 j₀ i top4V) = 0 := by
    have hw5 := weight_insertNth_true_top4V_s4 i
    simp [upperD4Subst, hw5]
  have hupd : homog4 Q (fun v ↦ eval a (upperN4Subst Q 1 j₀ c₀ i v)) (fun v ↦ eval a (upperD4Subst Q 0 j₀ i v)) =
      homog4 Q (update (fun v ↦ eval a (upperN4Subst Q 1 j₀ c₀ i v)) top4V 1)
        (update (fun v ↦ eval a (upperD4Subst Q 0 j₀ i v)) top4V 0) := by
    congr 1 <;> funext v <;> by_cases hv : v = top4V
    · subst hv; simp [htopN]
    · simp [hv]
    · subst hv; simp [htopD]
    · simp [hv]
  rw [hupd, homog4_update_top, one_mul, zero_sub, neg_one_mul]
  have h1 := homog4_scaled hQ (n := update (fun v ↦ eval a (upperN4Subst Q 1 j₀ c₀ i v)) top4V 1)
    (d := update (fun v ↦ eval a (upperD4Subst Q 0 j₀ i v)) top4V 1) (f := extTop4 f 1) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp [extTop4]
      · simp only [update_of_ne hv, extTop4, hv, ↓reduceDIte]
        have := hnd v hv; simpa [extTop4, hv] using this)
  have h0 := homog4_scaled hQ (n := update (fun v ↦ eval a (upperN4Subst Q 1 j₀ c₀ i v)) top4V 0)
    (d := update (fun v ↦ eval a (upperD4Subst Q 0 j₀ i v)) top4V 1) (f := extTop4 f 0) (fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simp [extTop4]
      · simp only [update_of_ne hv, extTop4, hv, ↓reduceDIte]
        have := hnd v hv; simpa [extTop4, hv] using this)
  rw [h1, h0, ← sub_eq_add_neg, ← mul_sub]
  have hdiff : Q (extTop4 f 1) - Q (extTop4 f 0) = eval f (topASub P) := by
    rw [topASub, eval_restrictNonTop]
    have he1 : update (extTop4 f 0) top4V 1 = extTop4 f 1 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, extTop4]
    have he0 : update (extTop4 f 0) top4V 0 = extTop4 f 0 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, extTop4]
    have hlin := eval_update_of_degreeOf_le_one (hMA top4V) (extTop4 f 0) 1
    rw [he1, he0] at hlin
    change eval (extTop4 f 1) P - eval (extTop4 f 0) P = eval (extTop4 f 0) (pderiv top4V P)
    linear_combination hlin
  rw [hdiff]
  congr 1
  have hpart : (∏ v : Vertex 4, update (fun v ↦ eval a (upperD4Subst Q 0 j₀ i v)) top4V 1 v) =
      ∏ m ∈ Finset.univ.erase (dIdx i j₀), eval a (upperD4Subst Q 0 j₀ i (lagW3 m)) := by
    rw [← Finset.prod_subset (s₁ := (Finset.univ.erase (dIdx i j₀)).image lagW3) (Finset.subset_univ _)]
    · rw [Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
      refine Finset.prod_congr rfl fun m _ ↦ update_of_ne (lagW3_ne_top4V m) _ _
    · intro v _ hvnot
      by_cases hv : v = top4V
      · subst hv; simp
      · rw [update_of_ne hv]
        dsimp only [upperD4Subst]
        by_cases hlt : Cube.weight (Fin.insertNth i true v) < 4
        · simp [hlt]
        · by_cases hw4 : Cube.weight (Fin.insertNth i true v) = 4
          · have hv3 := weight_eq_three_of_insertNth_true_eq_four i v hw4
            obtain ⟨m, rfl⟩ := (weight_eq_three_iff v).mp hv3
            have hmd : m = dIdx i j₀ := by
              by_contra hne
              exact hvnot (Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m⟩, rfl⟩)
            subst hmd
            have hmc : missCoord (Fin.insertNth i true (lagW3 (dIdx i j₀))) = j₀ :=
              ((missCoord_insertNth_true_eq_iff hij (lagW3 (dIdx i j₀))).mpr rfl).2
            rw [if_neg hlt, if_pos hw4, if_pos hmc, map_one]
          · have hne5 : Cube.weight (Fin.insertNth i true v) ≠ 5 := fun h5 ↦
              hv (eq_top4V_of_insertNth_true_eq_five i v h5)
            have hle := Cube.CountingCompletion.weight_le (Fin.insertNth i true v)
            omega
  rw [hpart]
  have hbij : ((Finset.univ.erase i).erase j₀ : Finset (Fin 5)) =
      (Finset.univ.erase (dIdx i j₀)).image i.succAbove := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image]
    constructor
    · rintro ⟨hjj₀, hji⟩
      refine ⟨dIdx i j, ?_, succAbove_dIdx hji⟩
      intro heq
      have h1 := congrArg i.succAbove heq
      rw [succAbove_dIdx hji, succAbove_dIdx hij] at h1
      exact hjj₀ h1
    · rintro ⟨m, hm, rfl⟩
      refine ⟨?_, Fin.succAbove_ne i m⟩
      intro heq
      apply hm
      exact Fin.succAbove_right_injective (by rw [heq, succAbove_dIdx hij])
  rw [hbij, Finset.prod_image (fun a _ b _ h ↦ Fin.succAbove_right_injective h)]
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hw4 := weight_insertNth_true_lagW3_s4 i m
  have hmc := missCoord_insertNth_true_lagW3_s4 i m
  have hne : i.succAbove m ≠ j₀ := by
    intro heq
    apply (Finset.mem_erase.mp hm).1
    exact Fin.succAbove_right_injective (by rw [heq, succAbove_dIdx hij])
  simp [upperD4Subst, hw4, hmc, hne]

/-- **The Universal `c₀`-Miracle Theorem (`wronskian_upperSubst_eq_zero_of_collapse`):**
For ANY `AllDegCandidate P` vanishing on a coordinate-collapse subspace `S_φ`, for ANY `j₀ ≠ i`,
and ANY `a : InitialData 4 K` with `lower4 a j₀ ∈ S_φ`:
whenever all lower slopes `j ≠ j₀, i` are nonzero and `(upperA4 j₀, upperB4 j₀) ≠ (0, 0)` at `a`,
the Wronskian `wronskianSub P ⟨lagW3 (dIdx i j₀), _⟩` VANISHES at the `upper i` profile `f`! -/
theorem wronskian_upperSubst_eq_zero_of_collapse [Infinite K] {τ : Type*} [Fintype τ] [DecidableEq τ]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (φ : NonTop4 → τ)
    (hA0 : ∀ y : τ → K, eval (fun v : NonTop4 ↦ y (φ v)) (topASub P) = 0)
    (hB0 : ∀ y : τ → K, eval (fun v : NonTop4 ↦ y (φ v)) (topBSub P) = 0)
    {j₀ i : Fin 5} (hij : j₀ ≠ i) (a : InitialData 4 K)
    (ha : ∃ y : τ → K, ∀ v : NonTop4, lower4 a j₀ v.1 = y (φ v))
    (hlowA : ∀ j : Fin 5, j ≠ j₀ → j ≠ i → eval a (lowerA4 (polyFn P) j) ≠ 0)
    (hup0 : eval a (upperA4 (polyFn P) j₀) ≠ 0 ∨ eval a (upperB4 (polyFn P) j₀) ≠ 0) :
    let f : NonTop4 → K := fun v ↦
      if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
      else if missCoord (Fin.insertNth i true v.1) = j₀ then 0
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))
    eval f (wronskianSub P ⟨lagW3 (dIdx i j₀), lagW3_ne_top4V _⟩) = 0 := by
  dsimp only
  let w₀ : NonTop4 := ⟨lagW3 (dIdx i j₀), lagW3_ne_top4V _⟩
  let f : NonTop4 → K := fun v ↦
    if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
    else if missCoord (Fin.insertNth i true v.1) = j₀ then 0
    else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
          eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))
  have hf_upd (c₀ : K) :
      (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
        else if missCoord (Fin.insertNth i true v.1) = j₀ then c₀
        else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
              eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) =
      update f w₀ c₀ := by
    funext v
    by_cases hv : v = w₀
    · subst hv
      have h4 := ((missCoord_insertNth_true_eq_iff hij (lagW3 (dIdx i j₀))).mpr rfl)
      have hnotlt : ¬ Cube.weight (Fin.insertNth i true w₀.1) < 4 := by
        change ¬ Cube.weight (Fin.insertNth i true (lagW3 (dIdx i j₀))) < 4; omega
      have hmc : missCoord (Fin.insertNth i true w₀.1) = j₀ := h4.2
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnotlt, if_pos hmc, update_self]
    · rw [update_of_ne hv]
      dsimp only [f]
      by_cases hlt : Cube.weight (Fin.insertNth i true v.1) < 4
      · simp [hlt]
      · have hw4 : Cube.weight (Fin.insertNth i true v.1) = 4 := by
          rcases weight_cases (Fin.insertNth i true v.1) with h1 | h2 | h3
          · exact absurd h1 hlt
          · exact h2
          · exact absurd ((insertNth_eq_top5_iff i true v.1).mp h3).2 v.2
        have hne : missCoord (Fin.insertNth i true v.1) ≠ j₀ := fun hm ↦
          hv (Subtype.ext ((missCoord_insertNth_true_eq_iff hij v.1).mp ⟨hw4, hm⟩))
        simp [hlt, hne]
  have hprod_ne : (∏ j ∈ (Finset.univ.erase i).erase j₀, eval a (lowerA4 (polyFn P) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      have h1 := Finset.mem_erase.mp hj
      have h2 := Finset.mem_erase.mp h1.2
      exact hlowA j h1.1 h2.1
  have hrel (c₀ : K) :
      eval (update f w₀ c₀) (topBSub P) * eval a (upperA4 (polyFn P) j₀) =
      eval a (upperB4 (polyFn P) j₀) * eval (update f w₀ c₀) (topASub P) := by
    have hc := indet_elim_of_collapse h φ hA0 hB0 hij c₀ a ha
    rw [crossSubst4, map_sub, map_mul, map_mul,
      eval_upperB4Subst_of_lowerA4_ne_zero h.multiAffine a hij c₀ hlowA,
      eval_upperA4Subst_of_lowerA4_ne_zero h.multiAffine a hij c₀ hlowA,
      hf_upd c₀] at hc
    have hfac : (∏ j ∈ (Finset.univ.erase i).erase j₀, eval a (lowerA4 (polyFn P) j)) *
        (eval (update f w₀ c₀) (topBSub P) * eval a (upperA4 (polyFn P) j₀) -
         eval a (upperB4 (polyFn P) j₀) * eval (update f w₀ c₀) (topASub P)) = 0 := by
      linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hprod_ne)
  have hfw0 : f w₀ = 0 := by
    have h4 := ((missCoord_insertNth_true_eq_iff hij (lagW3 (dIdx i j₀))).mpr rfl)
    have hnotlt : ¬ Cube.weight (Fin.insertNth i true w₀.1) < 4 := by
      change ¬ Cube.weight (Fin.insertNth i true (lagW3 (dIdx i j₀))) < 4; omega
    have hmc : missCoord (Fin.insertNth i true w₀.1) = j₀ := h4.2
    dsimp only [f]
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnotlt, if_pos hmc]
  have hf0 : update f w₀ 0 = f := by rw [← hfw0, update_eq_self]
  have hA1 : (topASub P).degreeOf w₀ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) w₀
  have hB1 : (topBSub P).degreeOf w₀ ≤ 1 := degreeOf_restrictNonTop_le h.multiAffine w₀
  have hlinA := eval_update_of_degreeOf_le_one hA1 f 1
  have hlinB := eval_update_of_degreeOf_le_one hB1 f 1
  rw [hf0] at hlinA hlinB
  have hr0 := hrel 0
  have hr1 := hrel 1
  rw [hf0] at hr0
  rw [hlinA, hlinB] at hr1
  have hderiv : eval f (pderiv w₀ (topBSub P)) * eval a (upperA4 (polyFn P) j₀) =
      eval a (upperB4 (polyFn P) j₀) * eval f (pderiv w₀ (topASub P)) := by
    linear_combination hr1 - hr0
  rw [wronskianSub, map_sub, map_mul, map_mul]
  rcases hup0 with hA_ne | hB_ne
  · have hmul0 : eval a (upperA4 (polyFn P) j₀) *
        (eval f (pderiv w₀ (topASub P)) * eval f (topBSub P) -
         eval f (topASub P) * eval f (pderiv w₀ (topBSub P))) = 0 := by
      linear_combination eval f (pderiv w₀ (topASub P)) * hr0 - eval f (topASub P) * hderiv
    exact (mul_eq_zero.mp hmul0).resolve_left hA_ne
  · have hmul0 : eval a (upperB4 (polyFn P) j₀) *
        (eval f (pderiv w₀ (topASub P)) * eval f (topBSub P) -
         eval f (topASub P) * eval f (pderiv w₀ (topBSub P))) = 0 := by
      linear_combination eval f (pderiv w₀ (topBSub P)) * hr0 - eval f (topBSub P) * hderiv
    exact (mul_eq_zero.mp hmul0).resolve_left hB_ne

end MobiusAndApplications

end IntegrableSystems.BHCC.GlobalO1LevelInf
